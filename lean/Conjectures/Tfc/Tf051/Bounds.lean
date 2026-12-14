import Mathlib
import Conjectures.Tfc.Tf039.CriticalProfileCenteredSequence
import Conjectures.Tfc.Tf039.CriticalProfileMomentRecovery

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof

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

abbrev params (N : ℕ) (α p n : ℝ) : Parameters := ⟨N, α, p, p*n⟩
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

structure Data {N : ℕ} (p α s : ℝ) (u : Profile N) (y : Space N) : Prop where
  ha : 0 < α
  ha' : α < min (N : ℝ) ((N : ℝ)*(p-1))
  hs : 0 ≤ s
  hu : target N α p (p*(2+α*s)) u
  hc : centered (fun x => u (y+x))

variable {N : ℕ} {p α s : ℝ} {u : Profile N} {y : Space N}

theorem Data.n_ge (h : Data p α s u y) : 2 ≤ 2 + α*s :=
  le_add_of_nonneg_right (mul_nonneg h.ha.le h.hs)

theorem Data.adm (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    (params N α p (2+α*s)).IsAdmissible := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp' : 0 < p := by linarith
  have ha := h.ha
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h.ha'
  refine ⟨by change 1 ≤ N; omega,ha,h1,?_,?_⟩
  · change ((N:ℝ)+α)/N < p
    rw [div_lt_iff₀ hN']
    nlinarith
  · change 2*(N:ℝ)*p/((N:ℝ)+α) < p*(2+α*s)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h.n_ge hp'.le)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ha hp']

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {v : Profile m.N}
    (hu : target m.N m.alpha m.p m.q v) : IsGroundState m v := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem Data.ground (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    IsGroundState (params N α p (2+α*s)) u :=
  ground_from_target (h.adm hN hp) h.hu

theorem Data.q_ge (h : Data p α s u y) (hp : 1 < p) :
    2*p ≤ p*(2+α*s) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h.n_ge (by linarith)

theorem Data.pos (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    0 < massL2 u ∧ 0 < localLq (2*p) u := by
  have hg := h.ground hN hp
  have hn := hg.isSolution.2.2.1
  have hu := hg.isSolution.1
  have h2 := density_memLp_two hg.isAdmissible hu (h.q_ge hp)
  have had : AdmissibleFunction ⟨N,1,1,2⟩ (absPow p u) := by
    refine ⟨h2,?_⟩
    change MemLp _ (ENNReal.ofReal 2) (lebesgue N)
    simpa using h2
  refine ⟨hu.massL2_pos hn,?_⟩
  rw [← density_massL2]
  apply had.massL2_pos
  intro hz
  apply hn
  filter_upwards [hz] with x hx
  change |u x| ^ p = 0 at hx
  change u x = 0
  by_contra hc
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne' hx

theorem Data.scale (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    0 < amp p u ∧ 0 < rad p u ∧
    amp p u ^ (2/p) * massL2 u = amp p u ^ 2 * localLq (2*p) u ∧
    rad p u ^ N = 1/(amp p u ^ 2 * localLq (2*p) u) := by
  obtain ⟨ha,hb⟩ := h.pos hN hp
  have hp0 : 0 < p := by linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hc : 0 < amp p u := Real.rpow_pos_of_pos (div_pos ha hb) _
  have hd := one_div_pos.mpr (mul_pos (sq_pos_of_pos hc) hb)
  refine ⟨hc,Real.rpow_pos_of_pos hd _,?_,?_⟩
  · have hpow : amp p u ^ (2-2/p) = massL2 u / localLq (2*p) u := by
      unfold amp
      rw [one_div]
      exact Real.rpow_inv_rpow (div_pos ha hb).le (sub_pos.mpr hm).ne'
    rw [Real.rpow_sub hc,Real.rpow_two,div_eq_div_iff (Real.rpow_pos_of_pos hc _).ne' hb.ne'] at hpow
    exact (mul_comm _ _).trans hpow.symm
  · unfold rad
    rw [← Real.rpow_natCast, one_div (N:ℝ)]
    exact Real.rpow_inv_rpow hd.le hn.ne'

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof

variable {N : ℕ} {p α s : ℝ} {u : Profile N} {y : Space N}

theorem profile_eq (p : ℝ) (u : Profile N) (y : Space N) :
    profile p u y = P2Mass.amplitude (amp p u) (dilate (rad p u)
      (absPow p (TfcTf000.translate (-y) u))) := by
  funext x
  simp [profile, P2Mass.amplitude, dilate, absPow, TfcTf000.translate,add_comm]

theorem Data.moments (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    localLq (2/p) (profile p u y) = 1 ∧ massL2 (profile p u y) = 1 := by
  obtain ⟨hc,hd,hc',hd'⟩ := h.scale hN hp
  have hb := (h.pos hN hp).2
  have hp' : 0 < p := by linarith
  rw [profile_eq, P2Mass.localLq_amplitude _ _ hc.le, localLq_dilate _ _ hd,
    density_m_moment hp',massL2_translate,P2Mass.massL2_amplitude,massL2_dilate _ hd,
    density_massL2,localLq_translate,hd']
  constructor
  · rw [mul_left_comm, hc']
    field_simp
  · field_simp

theorem Data.shift (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    IsGroundState (params N α p (2+α*s)) (TfcTf000.translate (-y) u) :=
  (isGroundState_translate_iff _ _ _).mpr (h.ground hN hp)

theorem Data.witness (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    let P := params N α p (2+α*s)
    ∃ v : Profile N, AdmissibleFunction P v ∧ NonzeroAE v ∧
      profile p u y = absPow p v ∧
      quotient P v = quotient P (TfcTf000.translate (-y) u) := by
  have hg := h.shift hN hp
  have hv := hg.isSolution.1
  have hn := hg.isSolution.2.2.1
  obtain ⟨hc,hd,_⟩ := h.scale hN hp
  have hp' : 0 < p := by linarith
  let c := amp p u ^ p⁻¹
  have hcp : 0 < c := Real.rpow_pos_of_pos hc _
  refine ⟨P2Mass.amplitude c (dilate (rad p u) (TfcTf000.translate (-y) u)),
    P2Mass.amplitude_admissible (hv.dilate hd) _,
    P2Mass.amplitude_nonzero (hn.dilate hd) hcp.ne',?_,
    quotient_amplitude_dilate hg.isAdmissible hv hn hcp hd⟩
  rw [profile_eq]
  funext x
  rw [P2Mass.absPow_amplitude _ _ hcp.le, show c^p = amp p u from
    Real.rpow_inv_rpow hc.le hp'.ne']
  rfl

theorem Data.regular (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    MemLp (profile p u y) (ENNReal.ofReal (2/p)) volume ∧
    MemLp (profile p u y) 2 volume ∧
    MemLp (profile p u y) (ENNReal.ofReal (2+α*s)) volume ∧
    (∀ x, 0 ≤ profile p u y x) := by
  obtain ⟨v,hv,_,heq,_⟩ := h.witness hN hp
  have hg := h.adm hN hp
  have hp' : 0 < p := by linarith
  have hx : p*(2/p) = 2 := by field_simp
  have hn := h.n_ge
  rw [heq]
  refine ⟨hv.density_memLp hg (by positivity : 0 < 2/p) hx.ge (hx.le.trans hg.q_gt_two.le),
    density_memLp_two hg hv (h.q_ge hp),
    hv.density_memLp hg (by linarith : 0 < 2+α*s) hg.q_gt_two.le le_rfl,
    fun x => Real.rpow_nonneg (abs_nonneg _) _⟩

theorem Data.center (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    centered (profile p u y) := by
  obtain ⟨hc,hd,_⟩ := h.scale hN hp
  have hp' : 0 < p := by linarith
  obtain ⟨g,hg,hg'⟩ := h.hc
  have ht := Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) (inv_pos.mpr hd).ne'
  have hn' : ∀ᵐ x ∂volume, 0 ≤ u (y+x) := by
    have hn'' := (h.shift hN hp).isSolution.2.1
    simpa only [NonnegativeAE,lebesgue,TfcTf000.translate,sub_neg_eq_add,add_comm] using hn''
  refine ⟨fun r => amp p u * (max (g ((rad p u)⁻¹*r)) 0)^p,?_,?_⟩
  · intro a ha b hb hab
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (hg (mul_nonneg (inv_pos.mpr hd).le ha)
        (mul_nonneg (inv_pos.mpr hd).le hb)
        (mul_le_mul_of_nonneg_left hab (inv_pos.mpr hd).le)) le_rfl) hp'.le) hc.le
  · filter_upwards [ht.ae hg', ht.ae hn'] with x hx hx'
    change u (y+(rad p u)⁻¹ • x) = g ‖(rad p u)⁻¹ • x‖ at hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)] at hx
    rw [profile, ← hx, abs_of_nonneg hx',max_eq_left hx']

theorem Data.frozen_normalization (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    0 < (∫ x, |u x|^2) ∧ 0 < (∫ x, |u x|^(2*p)) ∧ M (2/p) (profile p u y) := by
  obtain ⟨ha,hb⟩ := h.pos hN hp
  obtain ⟨_,hm,_,hn⟩ := h.regular hN hp
  obtain ⟨hx,hy⟩ := h.moments hN hp
  exact ⟨ha,hb,hm.aemeasurable,.of_forall hn,hx,hy⟩

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof

def intK {N : ℕ} (α : ℝ) (h : Profile N) :=
  ∫ x, (∫ y, (if x = y then 0 else rieszConstant N α * ‖x-y‖^(α-(N:ℝ)))*h y)*h x

def aExp (N : ℕ) (m α n : ℝ) := (n*(1+α/(N:ℝ))-2)/(n-m)
def bExp (N : ℕ) (m α n : ℝ) := (2-m*(1+α/(N:ℝ)))/(n-m)

def ratio {N : ℕ} (m α n : ℝ) (h : Profile N) :=
  intK α h / (localLq m h ^ aExp N m α n * localLq n h ^ bExp N m α n)

def cls {N : ℕ} (m n : ℝ) (h : Profile N) :=
  (∀ᵐ x ∂volume, 0 ≤ h x) ∧ MemLp h (ENNReal.ofReal m) volume ∧
  MemLp h (ENNReal.ofReal n) volume ∧ ¬ (h =ᵐ[volume] (fun _ => 0))

def sharp (N : ℕ) (m α n : ℝ) :=
  sSup {r : ℝ | ∃ h : Profile N, cls m n h ∧ r = ratio m α n h}

variable {N : ℕ} {p α n s : ℝ} {u : Profile N} {y : Space N}

theorem intK_abs (α p n : ℝ) (v : Profile N) :
    intK α (absPow p v) = interaction (params N α p n) v := by
  simp only [intK,interaction,potential,rieszKernel,rieszKernelWithOrigin,params,lebesgue]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [sub_eq_zero]

theorem ratio_abs (hN : 2 ≤ N) (hp : 1 < p) (hn : 2 ≤ n) (v : Profile N) :
    ratio (2/p) α n (absPow p v) = quotient (params N α p n) v := by
  have hp' : 0 < p := by linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 2 < p*n := by nlinarith
  have hm : 2/p < n := (div_lt_iff₀ hp').mpr (by nlinarith)
  have ha : aExp N (2/p) α n = massExponent (params N α p n) := by
    simp only [aExp,massExponent]
    rw [div_eq_div_iff (sub_pos.mpr hm).ne'
      (mul_pos hN' (sub_pos.mpr hq)).ne']
    field_simp
  have hb : bExp N (2/p) α n = localExponent (params N α p n) := by
    simp only [bExp,localExponent]
    rw [div_eq_div_iff (sub_pos.mpr hm).ne'
      (mul_pos hN' (sub_pos.mpr hq)).ne']
    field_simp
    ring
  have hB : localLq n (absPow p v) = localLq (p*n) v := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
  unfold ratio quotient momentProduct
  rw [ha,hb,intK_abs α p n v,density_m_moment hp',hB]

theorem ratio_congr {m : ℝ} {g h : Profile N} (heq : g =ᵐ[volume] h) :
    ratio m α n g = ratio m α n h := by
  have hi : intK α g = intK α h := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
    congr 1
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]
  have he (t : ℝ) : localLq t g = localLq t h := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    simp only [absPow,hx]
  rw [ratio,ratio,hi,he,he]

theorem root_lp {t : ℝ} (hp : 0 < p) (_ht : 0 ≤ t) {f : Profile N}
    (hf : MemLp f (ENNReal.ofReal t) volume) :
    MemLp (absPow p⁻¹ f) (ENNReal.ofReal (p*t)) volume := by
  have h := hf.norm_rpow_div (ENNReal.ofReal p⁻¹)
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
    ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hp),div_inv_eq_mul,mul_comm] at h
  simp only [Real.norm_eq_abs] at h
  exact h

theorem cls_witness (hp : 1 < p) (hn : 2 ≤ n) {f : Profile N} (hf : cls (2/p) n f) :
    ∃ v : Profile N, AdmissibleFunction (params N α p n) v ∧ NonzeroAE v ∧
      f =ᵐ[volume] absPow p v := by
  have hp' : 0 < p := by linarith
  obtain ⟨hnn,hm,hq,hz⟩ := hf
  refine ⟨absPow p⁻¹ f,⟨?_,root_lp hp' (by linarith) hq⟩,?_,?_⟩
  · have h2 := root_lp hp' (by positivity) hm
    rw [show p*(2/p) = 2 by field_simp] at h2
    rw [ENNReal.ofReal_ofNat] at h2
    exact h2
  · intro h0
    apply hz
    filter_upwards [h0] with x hx
    change |f x| ^ p⁻¹ = 0 at hx
    by_contra hc
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne' hx
  · filter_upwards [hnn] with x hx
    simp only [absPow,abs_of_nonneg (Real.rpow_nonneg hx _),
      Real.rpow_inv_rpow hx hp'.ne', abs_of_nonneg hx]

theorem Data.cls (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    cls (2/p) (2+α*s) (profile p u y) := by
  obtain ⟨hm,_,hn,hnn⟩ := h.regular hN hp
  refine ⟨.of_forall hnn,hm,hn,?_⟩
  intro hz
  have he : massL2 (profile p u y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  exact zero_ne_one (he.symm.trans (h.moments hN hp).2)

theorem Data.sharp_eq (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    sharp N (2/p) α (2+α*s) = ratio (2/p) α (2+α*s) (profile p u y) ∧
    0 < ratio (2/p) α (2+α*s) (profile p u y) := by
  have hg := h.shift hN hp
  obtain ⟨v,_,_,heq,hq⟩ := h.witness hN hp
  have he : ratio (2/p) α (2+α*s) (profile p u y) =
      quotient (params N α p (2+α*s)) (TfcTf000.translate (-y) u) := by
    rw [heq,ratio_abs hN hp h.n_ge,hq]
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨profile p u y,h.cls hN hp,rfl⟩,?_⟩
    rintro r ⟨f,hf,rfl⟩
    obtain ⟨w,hw,hz,hw'⟩ := cls_witness (α := α) hp h.n_ge hf
    rw [he,ratio_congr hw',ratio_abs hN hp h.n_ge]
    exact (div_le_iff₀ (momentProduct_pos hw hg.isAdmissible.q_pos hz)).mpr
      (ground_quotient_bound_nonzero hg hw hz)
  · rw [he]
    exact div_pos (hg.isPohozaevCompetitor.interaction_pos hg.isAdmissible)
      (momentProduct_pos hg.isSolution.1 hg.isAdmissible.q_pos hg.isSolution.2.2.1)

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof

def frozenSharp (N : ℕ) (m α n : ℝ) :=
  sSup {r : ℝ | ∃ h : Profile N, (∀ᵐ x ∂volume, 0 ≤ h x) ∧ MemLp h (ENNReal.ofReal m) volume ∧
    MemLp h (ENNReal.ofReal n) volume ∧ ¬(h =ᵐ[volume] (fun _ => 0)) ∧ r=ratio m α n h}

theorem frozenSharp_eq (N : ℕ) (m α n : ℝ) : frozenSharp N m α n = sharp N m α n := by
  unfold frozenSharp sharp cls
  congr 1
  ext
  simp only [mem_ofPred_eq,and_assoc]

variable {N : ℕ} {p α n s : ℝ} {u : Profile N} {y : Space N}

def score (N : ℕ) (p α s : ℝ) := sharp N (2/p) α (2+α*s)
def ballScore (N : ℕ) (α : ℝ) :=
  pairEnergy (rieszKernel N α) (ballTrial N) (ballTrial N)

theorem Data.score_positive (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    0 < score N p α s := by
  obtain ⟨he,hp'⟩ := h.sharp_eq hN hp
  rw [score,he]
  exact hp'

theorem Data.score_ge (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p)
    {g : Profile N} (hcls : Tf051Proof.cls (2/p) (2+α*s) g) :
    ratio (2/p) α (2+α*s) g ≤ score N p α s := by
  have hg := h.shift hN hp
  obtain ⟨v,_,_,heq,hq⟩ := h.witness hN hp
  obtain ⟨w,hw,hz,hw'⟩ := cls_witness (α := α) hp h.n_ge hcls
  rw [score,(h.sharp_eq hN hp).1,heq,ratio_abs hN hp h.n_ge,hq,
    ratio_congr hw',ratio_abs hN hp h.n_ge]
  exact (div_le_iff₀ (momentProduct_pos hw hg.isAdmissible.q_pos hz)).mpr
    (ground_quotient_bound_nonzero hg hw hz)

theorem Data.ball_le (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    ballScore N α ≤ score N p α s := by
  have hn : 1 ≤ N := by omega
  have hc : Tf051Proof.cls (2/p) (2+α*s) (ballTrial N) :=
    ⟨.of_forall (fun x => (ballTrial_bounds N x).1),ballTrial_memLp _ _,
      ballTrial_memLp _ _,ballTrial_nonzero hn⟩
  have hp' : 0 < p := by linarith
  have he : intK α (ballTrial N) = ballScore N α := by
    have heq := (intK_abs α p (2+α*s) (ballTrial N)).trans
      (interaction_eq_pairEnergy (h.adm hN hp) (ballTrial_admissible _))
    change intK α (absPow p (ballTrial N)) =
      pairEnergy (rieszKernel N α) (absPow p (ballTrial N)) (absPow p (ballTrial N)) at heq
    rw [ballTrial_absPow hp'] at heq
    exact heq
  have hx := h.score_ge hN hp hc
  rw [ratio,he,ballTrial_localLq hn (by positivity : 0 < 2/p),
    ballTrial_localLq hn (by linarith [h.n_ge] : 0 < 2+α*s), Real.one_rpow,Real.one_rpow,
    one_mul,div_one] at hx
  exact hx

theorem Data.upperMoment (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    1 ≤ localLq (2+α*s) (profile p u y) := by
  have hg := h.adm hN hp
  obtain ⟨v,hv,_,heq,_⟩ := h.witness hN hp
  have hp' : 0 < p := by linarith
  have hq : 2 < p*(2+α*s) := hg.q_gt_two
  obtain ⟨ha,hb⟩ := h.moments hN hp
  rw [heq,density_m_moment hp'] at ha
  rw [heq,density_massL2] at hb
  have hi := power_moment_interpolation hg hv (by linarith : 2 ≤ 2*p) (h.q_ge hp)
  change localLq (2*p) v ≤ interpolationWeight (p*(2+α*s)) (2*p)*massL2 v +
    (1-interpolationWeight (p*(2+α*s)) (2*p))*localLq (p*(2+α*s)) v at hi
  rw [ha,hb] at hi
  have hx : interpolationWeight (p*(2+α*s)) (2*p) < 1 := by
    rw [interpolationWeight,div_lt_one (sub_pos.mpr hq)]
    linarith
  have he : localLq (2+α*s) (profile p u y) = localLq (p*(2+α*s)) v := by
    rw [heq]
    apply integral_congr_ae
    filter_upwards with x
    simp only [absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
  rw [he]
  by_contra! hlt
  nlinarith only [hi,mul_pos (sub_pos.mpr hx) (sub_pos.mpr hlt)]

theorem Data.b_pos (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    0 < bExp N (2/p) α (2+α*s) := by
  have hp' : 0 < p := by linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht := (lt_min_iff.mp h.ha').2
  have hu : 1+α/N < p := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hN']
    nlinarith
  apply div_pos (sub_pos.mpr _) (sub_pos.mpr (lt_of_lt_of_le _ h.n_ge))
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hp']
    linarith
  · exact (div_lt_iff₀ hp').mpr (by linarith)

theorem Data.factor (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    score N p α s * localLq (2+α*s) (profile p u y) ^ bExp N (2/p) α (2+α*s) =
      intK α (profile p u y) := by
  have hm := h.upperMoment hN hp
  rw [score,(h.sharp_eq hN hp).1,ratio,(h.moments hN hp).1,Real.one_rpow,one_mul]
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne'

theorem Data.score_le (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    score N p α s ≤ intK α (profile p u y) := by
  rw [← h.factor hN hp]
  exact le_mul_of_one_le_right (h.score_positive hN hp).le
    (Real.one_le_rpow (h.upperMoment hN hp) (h.b_pos hN hp).le)

theorem Data.identity (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    let f := profile p u y
    (intK α f - 1)/α = (kernelMassFactor N α - 1)/α +
      (rieszConstant N α/α)*(farCorrelationIntegral α f - nearTranslationIntegral α f/2) := by
  have hg := h.adm hN hp
  obtain ⟨v,hv,_,heq,_⟩ := h.witness hN hp
  have hpair : Integrable (pairIntegrand (rieszKernel N α) (profile p u y) (profile p u y))
      ((lebesgue N).prod (lebesgue N)) := by
    rw [heq]
    exact (hv.coulomb_integrable hg).congr (.of_forall fun z => by
      simp only [pairIntegrand,mul_assoc])
  have hpair' : intK α (profile p u y) =
      pairEnergy (rieszKernel N α) (profile p u y) (profile p u y) := by
    rw [heq]
    exact (intK_abs α p (2+α*s) v).trans (interaction_eq_pairEnergy hg hv)
  have hid := (pairEnergy_first_order_identity hg.1 h.ha hg.alpha_lt_N
    (h.regular hN hp).2.1 hpair).2
  rw [← hpair',(h.moments hN hp).2] at hid
  dsimp only
  rw [hid]
  ring

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p α s : ℝ} {u : Profile N} {y : Space N}

abbrev tailBound (N : ℕ) (p : ℝ) := criticalTailCost N p (alphaZeroWindow N p)

theorem tailBound_tendsto (hN : 2 ≤ N) (hp : 1 < p) :
    Tendsto (tailBound N p) atTop (𝓝 0) := by
  have hn : 1 ≤ N := by omega
  exact criticalTailCost_tendsto hn hp (alphaZeroWindow_pos hn hp)
    (alphaZeroWindow_lt_N hn hp) (alphaZeroWindow_lt_critical hn hp)

theorem tailBound_upper (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : MemLp f (ENNReal.ofReal (2/p)) volume) (hm : localLq (2/p) f = 1)
    (ha : α ≤ alphaZeroWindow N p) (R : ℝ) :
    Integrable (fun z => criticalTailKernel N α R z * correlation f z) (lebesgue N) ∧
    |∫ z, criticalTailKernel N α R z * correlation f z ∂lebesgue N| ≤ tailBound N p R := by
  have hn : 1 ≤ N := by omega
  have hp' : 0 < p := by linarith
  have hd := sub_pos.mpr hp2
  have ht : 1 < farExponent p := by
    rw [farExponent, lt_div_iff₀ hd]
    linarith
  have hb : 2/(2/p) + 1/farExponent p = 2 := by
    rw [farExponent]
    field_simp
    ring
  have hc : (N:ℝ) < ((N:ℝ) - alphaZeroWindow N p) * farExponent p := by
    rw [farExponent,mul_one_div,lt_div_iff₀ hd]
    nlinarith [alphaZeroWindow_lt_critical hn hp]
  have hk := criticalFarKernel_memLp hn (alphaZeroWindow_pos hn hp)
    (alphaZeroWindow_lt_N hn hp) (zero_lt_one.trans ht) hc
  have h' := critical_far_tail_small_p (by positivity : 0 < 2/p) ht hb hf hk hm ha (R := R)
  simpa only [tailBound,criticalTailCost,ite_eq_left hp2] using h'

theorem farBound_upper (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : MemLp f (ENNReal.ofReal (2/p)) volume) (hm : localLq (2/p) f = 1)
    (ha : α ≤ alphaZeroWindow N p) :
    |farCorrelationIntegral α f| ≤ tailBound N p 1 := by
  have he : criticalTailKernel N α 1 = criticalFarKernel N α := by
    funext z
    by_cases hz : z ∈ (Metric.ball (0:Space N) 1)ᶜ
    · rw [criticalTailKernel,indicator_of_mem hz]
    · rw [criticalTailKernel,indicator_of_notMem hz,criticalFarKernel,indicator_of_notMem hz]
  have h := (tailBound_upper hN hp hp2 hf hm ha 1).2
  rw [he] at h
  exact h

theorem Data.far_upper (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (ha : α ≤ alphaZeroWindow N p) :
    |farCorrelationIntegral α (profile p u y)| ≤ tailBound N p 1 :=
  farBound_upper hN hp hp2 (h.regular hN hp).1 (h.moments hN hp).1 ha

theorem Data.log_factor (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    Real.log (score N p α s)/α = Real.log (intK α (profile p u y))/α -
      bExp N (2/p) α (2+α*s) * Real.log (localLq (2+α*s) (profile p u y))/α := by
  have hm := zero_lt_one.trans_le (h.upperMoment hN hp)
  rw [← h.factor hN hp,Real.log_mul (h.score_positive hN hp).ne'
    (Real.rpow_pos_of_pos hm _).ne',Real.log_rpow hm]
  ring

theorem Data.expansion_upper (h : Data p α s u y) (hN : 2 ≤ N) (hp : 1 < p) :
    let f := profile p u y
    Real.log (score N p α s)/α ≤ (kernelMassFactor N α - 1)/α +
      (rieszConstant N α/α)*(farCorrelationIntegral α f - nearTranslationIntegral α f/2) -
      bExp N (2/p) α (2+α*s) * Real.log (localLq (2+α*s) f)/α := by
  have hk := (h.score_positive hN hp).trans_le (h.score_le hN hp)
  dsimp only
  rw [h.log_factor hN hp,← h.identity hN hp]
  exact sub_le_sub (div_le_div_of_nonneg_right
    (Real.log_le_sub_one_of_pos hk) h.ha.le) le_rfl

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof


theorem scalar_budget {S I L H α B r : ℝ}
    (hB : 0 < B) (hr : 0 < r) (ha : 0 < α) (ha' : α ≤ 1/(2*B))
    (hs : 0 < S) (hi : S ≤ I) (hl : -B ≤ (S-1)/α)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hu : (I-1)/α ≤ B-r*H) (he : Real.log S/α = Real.log I/α - L) :
    |(S-1)/α| ≤ B ∧ |(I-1)/α| ≤ B ∧ |Real.log S/α| ≤ 2*B ∧
      L ≤ 3*B ∧ H ≤ 2*B/r := by
  have h₁ := div_le_div_of_nonneg_right (sub_le_sub hi (le_refl 1)) ha.le
  have h₂ : (I-1)/α ≤ B := hu.trans (sub_le_self _ (mul_nonneg hr.le hH))
  have h₃ := (le_div_iff₀ ha).mp hl
  have h₄ := (le_div_iff₀ (show 0 < 2*B by positivity)).mp ha'
  have h₅ : 1/2 ≤ S := by linarith only [h₃,h₄]
  have h₆ : (1:ℝ)/S ≤ 1+2*B*α := by
    rw [div_le_iff₀ hs]
    have hx := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*B*α by positivity)
    linarith only [h₃,hx]
  rw [one_div] at h₆
  have hlo : -(2*B) ≤ Real.log S/α := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at hx
    rw [le_div_iff₀ ha]
    linarith only [h₆,hx]
  have hhi : Real.log I/α ≤ B :=
    (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (hs.trans_le hi)) ha.le).trans h₂
  refine ⟨abs_le.mpr ⟨hl,h₁.trans h₂⟩,abs_le.mpr ⟨hl.trans h₁,h₂⟩,
    abs_le.mpr ⟨hlo,?_⟩,?_,?_⟩
  · linarith only [he,hhi,hL,hB]
  · linarith only [he,hhi,hlo]
  · rw [le_div_iff₀ hr]
    linarith only [hl,h₁,hu]

def budget (N : ℕ) (p : ℝ) :=
  |criticalForm (ballTrial N)| + 1 + |firstCoefficient N| + 1 +
    (1/sphereCoefficient N + 1) * |tailBound N p 1|

def penalty {N : ℕ} (p α s : ℝ) (f : Profile N) :=
  bExp N (2/p) α (2+α*s) * Real.log (localLq (2+α*s) f)/α

theorem budget_pos {N : ℕ} (hN : 2 ≤ N) (p : ℝ) : 0 < budget N p := by
  have hσ := sphereCoefficient_pos (N := N) (by omega)
  unfold budget
  positivity

structure Bounds {N : ℕ} (p α s : ℝ) (f : Profile N) : Prop where
  sharp_bound : |(score N p α s-1)/α| ≤ budget N p
  interaction_bound : |(intK α f-1)/α| ≤ budget N p
  log_bound : |Real.log (score N p α s)/α| ≤ 2*budget N p
  penalty_bound : penalty p α s f ≤ 3*budget N p
  near_bound : nearTranslationIntegral α f ≤ 2*budget N p/(1/sphereCoefficient N/4)
  far_bound : |farCorrelationIntegral α f| ≤ tailBound N p 1

theorem uniform_bounds {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ (s : ℝ) (u : Profile N) (y : Space N),
      Data p α s u y → Bounds p α s (profile p u y) := by
  have hn : 1 ≤ N := by omega
  have hσ := sphereCoefficient_pos hn
  have hB := budget_pos hN p
  have hleft := (ballTrial_pairEnergy_first_order_tendsto hn).eventually_const_lt
    (show -budget N p < criticalForm (ballTrial N) by
      unfold budget
      have hx : 0 ≤ (1/sphereCoefficient N+1)*|tailBound N p 1| := by positivity
      linarith only [hx,neg_abs_le (criticalForm (ballTrial N)),abs_nonneg (firstCoefficient N)])
  have hright := (kernelMassFactor_first_order hn).eventually_lt_const
    (show firstCoefficient N < |firstCoefficient N|+1 by linarith [le_abs_self (firstCoefficient N)])
  have hlo := (rieszConstant_div_alpha_tendsto hn).eventually_const_lt
    (show 1/sphereCoefficient N/2 < 1/sphereCoefficient N from half_lt_self (by positivity))
  have hhi := (rieszConstant_div_alpha_tendsto hn).eventually_lt_const
    (show 1/sphereCoefficient N < 1/sphereCoefficient N + 1 by linarith)
  have small {b : ℝ} (hb : 0 < b) : ∀ᶠ α in 𝓝[>] (0:ℝ), α ≤ b :=
    (eventually_le_nhds hb).filter_mono nhdsWithin_le_nhds
  filter_upwards [hleft,hright,hlo,hhi,small (alphaZeroWindow_pos hn hp),
    small (by positivity : 0 < 1/(2*budget N p))] with α hball hmass hrlo hrhi hα hα'
  intro s u y h
  let f := profile p u y
  have hfar := h.far_upper hN hp hp2 hα
  have hnear := nearTranslationIntegral_nonneg α f
  have hpen : 0 ≤ penalty p α s f :=
    div_nonneg (mul_nonneg (h.b_pos hN hp).le (Real.log_nonneg (h.upperMoment hN hp))) h.ha.le
  have hl : -budget N p ≤ (score N p α s-1)/α :=
    hball.le.trans (div_le_div_of_nonneg_right (sub_le_sub (h.ball_le hN hp) le_rfl) h.ha.le)
  have hu : (intK α f-1)/α ≤ budget N p -
      (1/sphereCoefficient N/4)*nearTranslationIntegral α f := by
    have hρ : 0 ≤ rieszConstant N α/α := le_trans (by positivity) hrlo.le
    have hF : farCorrelationIntegral α f ≤ |tailBound N p 1| :=
      (le_abs_self _).trans (hfar.trans (le_abs_self _))
    have hx := (mul_le_mul_of_nonneg_left hF hρ).trans
      (mul_le_mul_of_nonneg_right hrhi.le (abs_nonneg (tailBound N p 1)))
    have hy := mul_le_mul_of_nonneg_right hrlo.le hnear
    have he : (intK α f - 1)/α = (kernelMassFactor N α - 1)/α +
      (rieszConstant N α/α)*(farCorrelationIntegral α f - nearTranslationIntegral α f/2) :=
        h.identity hN hp
    rw [he]
    unfold budget
    linarith only [hx,hy,hmass,abs_nonneg (criticalForm (ballTrial N))]
  obtain ⟨a,b,c,d,e⟩ := scalar_budget hB (by positivity : 0 < 1/sphereCoefficient N/4)
    h.ha hα' (h.score_positive hN hp) (h.score_le hN hp) hl hnear hpen hu (h.log_factor hN hp)
  exact ⟨a,b,c,d,e,hfar⟩

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof


theorem small_mul {f g : ℕ → ℝ} {B : ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ j in atTop, |g j| ≤ B) : Tendsto (fun j => f j * g j) atTop (𝓝 0) := by
  apply hf.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := B)
  simpa only [Function.comp_apply,Real.norm_eq_abs] using hg

theorem unit_limit {α I : ℕ → ℝ} {B : ℝ} (ha : Tendsto α atTop (𝓝 0))
    (hp : ∀ j, 0 < α j) (hb : ∀ᶠ j in atTop, |(I j-1)/α j| ≤ B) :
    Tendsto I atTop (𝓝 1) := by
  have hx := (small_mul ha hb).add_const 1
  rw [zero_add] at hx
  apply hx.congr'
  filter_upwards with j
  rw [mul_div_cancel₀ _ (hp j).ne',sub_add_cancel]

theorem log_remainder {α I : ℕ → ℝ} {B : ℝ} (ha : Tendsto α atTop (𝓝 0))
    (hp : ∀ j, 0 < α j) (hb : ∀ᶠ j in atTop, |(I j-1)/α j| ≤ B) :
    Tendsto (fun j => Real.log (I j)/α j - (I j-1)/α j) atTop (𝓝 0) := by
  let D := Function.update (fun x => (Real.log x - Real.log 1)/(x-1)) 1 (1:ℝ)⁻¹
  have hD : ContinuousAt D 1 :=
    (Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).continuousAt_div
  have hD1 : D 1 = 1 := by simp [D]
  have hlim := (hD.tendsto.comp (unit_limit ha hp hb)).sub_const 1
  rw [hD1,sub_self] at hlim
  apply (small_mul hlim hb).congr'
  filter_upwards with j
  have he : D (I j) * (I j-1) = Real.log (I j) := by
    by_cases h : I j = 1
    · simp [h]
    · simp only [D,Function.update_of_ne h,Real.log_one,sub_zero]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  change (D (I j)-1)*((I j-1)/α j) = _
  rw [← mul_div_assoc,sub_mul,he]
  ring

theorem exp_remainder {α I b : ℕ → ℝ} {B : ℝ} (ha : Tendsto α atTop (𝓝 0))
    (hp : ∀ j, 0 < α j) (hi : ∀ j, 1 ≤ I j)
    (hb : Tendsto b atTop (𝓝 1))
    (hbound : ∀ᶠ j in atTop, b j * Real.log (I j)/α j ≤ B) :
    Tendsto I atTop (𝓝 1) ∧
    Tendsto (fun j => b j * Real.log (I j)/α j - (I j-1)/α j) atTop (𝓝 0) := by
  have hL : ∀ᶠ j in atTop, |Real.log (I j)/α j| ≤ 2*B := by
    filter_upwards [hbound,hb.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with j hj hbj
    have hn := div_nonneg (Real.log_nonneg (hi j)) (hp j).le
    rw [abs_of_nonneg hn]
    rw [mul_div_assoc] at hj
    linarith only [hj,mul_le_mul_of_nonneg_right hbj.le hn]
  have hl : Tendsto (fun j => Real.log (I j)) atTop (𝓝 0) := by
    apply (small_mul ha hL).congr'
    filter_upwards with j
    exact mul_div_cancel₀ _ (hp j).ne'
  have hI : Tendsto I atTop (𝓝 1) := by
    have h := hl.rexp
    rw [Real.exp_zero] at h
    exact h.congr' (.of_forall fun j => Real.exp_log (zero_lt_one.trans_le (hi j)))
  let D := Function.update (fun x => (Real.exp x - Real.exp 0)/(x-0)) 0 (Real.exp 0)
  have hD : ContinuousAt D 0 := (Real.hasDerivAt_exp 0).continuousAt_div
  have hD0 : D 0 = 1 := by simp [D]
  have hlim := hb.sub (hD.tendsto.comp hl)
  rw [hD0,sub_self] at hlim
  refine ⟨hI, (small_mul hlim hL).congr' ?_⟩
  filter_upwards with j
  have he : D (Real.log (I j)) * Real.log (I j) = I j-1 := by
    by_cases h : Real.log (I j) = 0
    · have hj := (Real.exp_log (zero_lt_one.trans_le (hi j))).symm
      rw [h,Real.exp_zero] at hj
      simp [hj]
    · simp only [D,Function.update_of_ne h,Real.exp_zero,sub_zero,
        Real.exp_log (zero_lt_one.trans_le (hi j))]
      exact div_mul_cancel₀ _ h
  change (b j-D (Real.log (I j)))*(Real.log (I j)/α j) = _
  rw [← mul_div_assoc,sub_mul,he]
  ring

theorem b_tendsto {N : ℕ} {p t : ℝ} {α s : ℕ → ℝ}
    (hp : 1 < p) (ha : Tendsto α atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun j => bExp N (2/p) (α j) (2+α j*s j)) atTop (𝓝 1) := by
  have hp' : 0 < p := by linarith
  have hm : 2 - 2/p ≠ 0 := (sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))).ne'
  have hn := ((ha.div_const (N:ℝ)).const_add 1).const_mul (2/p)
  have hd := ((ha.mul hs).const_add 2).sub_const (2/p)
  have h := (hn.const_sub 2).div hd (by simpa using hm)
  simp only [zero_div,zero_mul,add_zero,mul_one,div_self hm] at h
  exact h

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
noncomputable section
namespace Tf051Proof


structure Series {N : ℕ} (p t : ℝ) (a s : ℕ → ℝ) (u : ℕ → Profile N) (y : ℕ → Space N) : Prop where
  hN : 2 ≤ N
  hp : 1 < p
  hp2 : p < 2
  ha : Tendsto a atTop (𝓝 0)
  hs : Tendsto s atTop (𝓝 t)
  data : ∀ j, Data p (a j) (s j) (u j) (y j)

def family {N : ℕ} (p : ℝ) (u : ℕ → Profile N) (y : ℕ → Space N) :=
  fun j => profile p (u j) (y j)

def valSeq (N : ℕ) (p : ℝ) (a s : ℕ → ℝ) :=
  fun j => Real.log (score N p (a j) (s j))/a j

def denJet {N : ℕ} (α s : ℝ) (f : Profile N) :=
  (localLq (2+α*s) f-1)/α

variable {N : ℕ} {p t : ℝ} {a s : ℕ → ℝ} {u : ℕ → Profile N} {y : ℕ → Space N}

theorem Series.restrict (z : Series p t a s u y) {j : ℕ → ℕ} (hj : StrictMono j) :
    Series p t (a ∘ j) (s ∘ j) (u ∘ j) (y ∘ j) :=
  ⟨z.hN,z.hp,z.hp2,z.ha.comp hj.tendsto_atTop,z.hs.comp hj.tendsto_atTop,fun n => z.data (j n)⟩

theorem Series.right (z : Series p t a s u y) : Tendsto a atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨z.ha,.of_forall (fun n => (z.data n).ha)⟩

theorem Series.bounds (z : Series p t a s u y) :
    ∀ᶠ j in atTop, Bounds p (a j) (s j) (family p u y j) := by
  filter_upwards [z.right.eventually (uniform_bounds z.hN z.hp z.hp2)] with j hj
  exact hj _ _ _ (z.data j)

theorem Series.limits (z : Series p t a s u y) :
    let f := family p u y
    Tendsto (fun j => score N p (a j) (s j)) atTop (𝓝 1) ∧
    Tendsto (fun j => intK (a j) (f j)) atTop (𝓝 1) ∧
    Tendsto (fun j => localLq (2+a j*s j) (f j)) atTop (𝓝 1) ∧
    Tendsto (fun j => valSeq N p a s j - ((intK (a j) (f j)-1)/a j -
      denJet (a j) (s j) (f j))) atTop (𝓝 0) := by
  have hp := fun j => (z.data j).ha
  have hI := z.bounds.mono fun _ hj => hj.interaction_bound
  obtain ⟨hU,hU'⟩ := exp_remainder z.ha hp
    (fun j => (z.data j).upperMoment z.hN z.hp) (b_tendsto (N := N) z.hp z.ha z.hs)
    (z.bounds.mono fun _ hj => hj.penalty_bound)
  refine ⟨unit_limit z.ha hp (z.bounds.mono fun _ hj => hj.sharp_bound),
    unit_limit z.ha hp hI,hU,?_⟩
  have hlim := (log_remainder z.ha hp hI).sub hU'
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with j
  simp only [denJet,valSeq,family,(z.data j).log_factor z.hN z.hp]
  ring

theorem Series.den_bound (z : Series p t a s u y) :
    ∀ᶠ j in atTop, denJet (a j) (s j) (family p u y j) ≤ 3*budget N p+1 := by
  have hp := fun j => (z.data j).ha
  have hE := (exp_remainder z.ha hp
    (fun j => (z.data j).upperMoment z.hN z.hp) (b_tendsto (N := N) z.hp z.ha z.hs)
    (z.bounds.mono fun _ hj => hj.penalty_bound)).2
  filter_upwards [z.bounds,hE.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with j hj he
  have h := hj.penalty_bound
  change -1 < penalty p (a j) (s j) (family p u y j) -
    denJet (a j) (s j) (family p u y j) at he
  linarith only [he,h]

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof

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

structure Partial {N : ℕ} (p : ℝ) (f : ℕ → Profile N) (g : Profile N) : Prop
    extends Base p g where
  rad : CenteredRadial g
  mass_le : localLq (2/p) g ≤ 1
  point : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => f j x) atTop (𝓝 (g x))
  sq : Tendsto (fun j => massL2 (f j-g)) atTop (𝓝 0)

def strong {N : ℕ} (r : ℝ) (f : ℕ → Profile N) (g : Profile N) :=
  Tendsto (fun j => eLpNorm (fun x => f j x - g x) (ENNReal.ofReal r) volume) atTop (𝓝 0)

variable {N : ℕ} {p t α : ℝ} {a s : ℕ → ℝ} {u : ℕ → Profile N} {y : ℕ → Space N}
    {f : ℕ → Profile N} {g : Profile N}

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

theorem Series.classicalData (z : Series p t a s u y) (j : ℕ) :
    DensityClass N (2/p) (family p u y j) := by
  obtain ⟨hm,h2,_,hn⟩ := (z.data j).regular z.hN z.hp
  obtain ⟨hA,hB⟩ := (z.data j).moments z.hN z.hp
  exact ⟨.of_forall hn,hm,h2,hA,hB⟩

theorem Series.critical (z : Series p t a s u y) (j : ℕ) :
    (zeroParameters N p (2*p) (a j)).IsAdmissible := by
  have h := (z.data j).adm z.hN z.hp
  have hα := (z.data j).ha
  have hN : (0:ℝ) < N := h.N_pos_real
  have hp : 0 < p := h.p_pos
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  change 2*(N:ℝ)*p/((N:ℝ)+a j) < 2*p
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos hα hp]

theorem compact_extraction (hN : 2 ≤ N) (hp : 1 < p)
    (ha : Tendsto a atTop (𝓝 0)) (hp' : ∀ j, 0 < a j) (haN : ∀ j, a j < N)
    (hc : ∀ j, DensityClass N (2/p) (f j)) (hr : ∀ j, CenteredRadial (f j))
    {C : ℝ} (hb : ∀ᶠ j in atTop, nearTranslationIntegral (a j) (f j) ≤ C) :
    ∃ (j : ℕ → ℕ) (g : Profile N), StrictMono j ∧ Partial p (f ∘ j) g := by
  have hn : 1 ≤ N := by omega
  have hp0 : 0 < p := by linarith
  have hm : 0 < 2/p := by positivity
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  obtain ⟨j,hj,g,hg,hnn,_,hpoint,hlm,hmass,hl2,hmass',hex⟩ :=
    centered_density_sequence_exterior_subsequence hn hm hm' hc hr
  obtain ⟨h2,hsq,hfinite,_⟩ := unit_density_no_concentration hn (ha.comp hj.tendsto_atTop)
    (fun n => hp' (j n)) (fun n => haN (j n)) (fun n => (hc (j n)).memLp_two)
    (fun n => (hc (j n)).moment_two) hl2 hmass' hex (hj.tendsto_atTop.eventually hb)
  exact ⟨j,g,hj,⟨⟨hnn,hlm,hl2,h2,hfinite⟩,hg,hmass,hpoint,hsq⟩⟩

theorem Series.extract (z : Series p t a s u y) :
    ∃ (j : ℕ → ℕ) (g : Profile N), StrictMono j ∧ Partial p (family p u y ∘ j) g := by
  exact compact_extraction z.hN z.hp z.ha (fun j => (z.data j).ha)
    (fun j => (z.critical j).alpha_lt_N) z.classicalData
    (fun j => centered_to_radial (z.critical j).1 ((z.data j).center z.hN z.hp)
      (z.classicalData j).nonnegative) (z.bounds.mono fun _ h => h.near_bound)

theorem Partial.strong_of_mass (h : Partial p f g) (hp : 1 < p)
    (hc : ∀ j, DensityClass N (2/p) (f j)) (hm : localLq (2/p) g = 1) :
    strong (2/p) f g ∧ strong 2 f g := by
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < 2/p := by positivity
  have h₁ := unit_power_error_tendsto hm0 (fun j => (hc j).nonnegative) h.nn
    (fun j => (hc j).memLp_m) h.lm (fun j => (hc j).moment_m) hm h.point
  have h₂ : Tendsto (fun j => localLq 2 (f j-g)) atTop (𝓝 0) := by
    simp only [localLq,absPow,Real.rpow_two]
    exact h.sq
  refine ⟨eLpNorm_tendsto_zero_of_power_error hm0
      (.of_forall fun j => (hc j).memLp_m.sub h.lm) h₁,
    eLpNorm_tendsto_zero_of_power_error two_pos (.of_forall fun j => ?_) h₂⟩
  rw [ENNReal.ofReal_ofNat]
  exact (hc j).memLp_two.sub h.l2

theorem Series.int_upper (z : Series p t a s u y) (h : Partial p (family p u y) g)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
      (intK (a j) (family p u y j)-1)/a j < criticalForm g + ε := by
  filter_upwards [unit_class_first_order_eventual_upper (z.critical 0).1 z.hp z.ha
    z.critical z.classicalData h.l2 h.unit h.nn h.near h.sq ε hε] with j hj
  have he : intK (a j) (family p u y j) =
      pairEnergy (rieszKernel N (a j)) (family p u y j) (family p u y j) := by
    obtain ⟨v,hv,_,heq,_⟩ := (z.data j).witness z.hN z.hp
    rw [family,heq]
    exact (intK_abs (a j) p (2+a j*s j) v).trans
      (interaction_eq_pairEnergy ((z.data j).adm z.hN z.hp) hv)
  rw [he]
  exact hj

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


theorem lower_pass {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ}
    (hi : ∀ n, Integrable (F n) ν) (hf : Integrable f ν)
    (hp : ∀ n, ∀ᵐ x ∂ν, 0 ≤ F n x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {a : ℝ} (ha : a < ∫ x, f x ∂ν) :
    ∀ᶠ n in atTop, a < ∫ x, F n x ∂ν := by
  have hmin : Tendsto (fun n => ∫ x, min (F n x) (f x) ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence f (fun n => ((hi n).inf hf).1) hf
    · intro n
      filter_upwards [ae_all_iff.mpr hp,hl] with x hx hx'
      have h := ge_of_tendsto hx' (.of_forall hx)
      change ‖min (F n x) (f x)‖ ≤ f x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hx n) h)]
      exact min_le_right _ _
    · filter_upwards [hl] with x hx
      simpa using hx.min (tendsto_const_nhds (x := f x))
  filter_upwards [hmin.eventually_const_lt ha] with n hn
  exact hn.trans_le (integral_mono ((hi n).inf hf) (hi n) (fun x => min_le_left _ _))

theorem l1_closed {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (F n) ν)
    (ht : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hn : ∀ n, ∀ᵐ x ∂ν, 0 ≤ F n x)
    (hb : ∀ᶠ n in atTop, (∫ y, F n y ∂ν) ≤ C) : Integrable f ν := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ht,?_⟩
  change (∫⁻ y, ‖f y‖ₑ ∂ν) < ⊤
  have hh : (∫⁻ y, ‖f y‖ₑ ∂ν) = ∫⁻ y, liminf (fun n => ‖F n y‖ₑ) atTop ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ht] with y hy
    simpa only [ofReal_norm] using (ENNReal.tendsto_ofReal hy.norm).liminf_eq.symm
  rw [hh]
  apply lt_of_le_of_lt (lintegral_liminf_le' (fun n => (hi n).aemeasurable.eNorm))
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [hb] with n hn'
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hn'
  filter_upwards [hn n] with x hx
  exact (Real.norm_eq_abs _).trans (abs_of_nonneg hx)

theorem ent_cont : Continuous ent := by
  have h : ent = fun x => x * (x * Real.log x) := by
    funext x
    rw [ent,sq,mul_assoc]
  rw [h]
  exact continuous_id.mul Real.continuous_mul_log

def cost (m δ C z : ℝ) := ent z + (δ * |z|^m + C * z^2)

theorem cost_cont {m : ℝ} (hm : 0 < m) (δ C : ℝ) : Continuous (cost m δ C) :=
  ent_cont.add ((continuous_const.mul (continuous_abs.rpow_const fun _ => .inr hm.le)).add
    (continuous_const.mul (continuous_id.pow 2)))

theorem cost_exists {m δ : ℝ} (hm : 0 < m) (hm' : m < 2) (hd : 0 < δ) :
    ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → 0 ≤ cost m δ C z := by
  have hu := sub_pos.mpr hm'
  let C := -Real.log (δ*(2-m))/(2-m)
  refine ⟨C,?_⟩
  intro z hz
  rcases hz.eq_or_lt with he | h
  · simp [← he,cost,ent,Real.zero_rpow hm.ne']
  have hpow : z^(m-2)*z^2 = z^m := by
    rw [Real.rpow_sub h,Real.rpow_two]
    exact div_mul_cancel₀ _ (sq_pos_of_pos h).ne'
  have hC : C*(2-m) = -Real.log (δ*(2-m)) := div_mul_cancel₀ _ hu.ne'
  have hx := Real.log_le_sub_one_of_pos (mul_pos (mul_pos hd hu)
    (Real.rpow_pos_of_pos h (m-2)))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow h] at hx
  have hy := mul_le_mul_of_nonneg_right hx (sq_nonneg z)
  rw [cost,ent,abs_of_pos h]
  apply nonneg_of_mul_nonneg_left _ hu
  linarith only [hy,congrArg (fun x : ℝ => δ*(2-m)*x) hpow,
    congrArg (fun x : ℝ => z^2*x) hC, sq_nonneg z]

def deltaPow (α s z : ℝ) := (|z|^(2+α*s)-z^2)/α

theorem deltaPow_ge {α s z : ℝ} (ha : 0 < α) (hs : 0 ≤ s) (hz : 0 ≤ z) :
    s * ent z ≤ deltaPow α s z := by
  rcases hz.eq_or_lt with he|h
  · have hn : 0 < 2+α*s := by positivity
    simp [← he,ent,deltaPow,Real.zero_rpow hn.ne']
  rw [deltaPow,abs_of_pos h,Real.rpow_add h,Real.rpow_two,Real.rpow_def_of_pos h,
    le_div_iff₀ ha,ent]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log z*(α*s)))
    (sq_nonneg z)]

variable {N : ℕ} {m p α s δ C : ℝ} {f : Profile N}

theorem sq_mass (f : Profile N) : (∫ x, f x ^ 2 ∂lebesgue N) = massL2 f := by
  simp only [massL2,sq_abs]

theorem corr_int (hm : 0 < m) (hl : MemLp f (ENNReal.ofReal m) (lebesgue N))
    (h2 : MemLp f 2 (lebesgue N)) (δ C : ℝ) :
    Integrable (fun x => δ*|f x|^m+C*f x^2) (lebesgue N) :=
  ((finite_power_integrable hm hl).const_mul δ).add (h2.integrable_sq.const_mul C)

theorem corr_formula (hm : 0 < m) (hl : MemLp f (ENNReal.ofReal m) (lebesgue N))
    (h2 : MemLp f 2 (lebesgue N)) (δ C : ℝ) :
    (∫ x, δ*|f x|^m + C*f x^2 ∂lebesgue N) = δ*localLq m f+C*massL2 f := by
  have h : Integrable (fun x => |f x|^m) (lebesgue N) := finite_power_integrable hm hl
  rw [integral_add (h.const_mul δ)
    (h2.integrable_sq.const_mul C),integral_const_mul,integral_const_mul,sq_mass]
  rfl

theorem minor_integral {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F G : Y → ℝ} (hm : AEStronglyMeasurable F ν) (hi : Integrable G ν)
    (hn : ∀ᵐ x ∂ν, 0 ≤ F x) (he : ∀ᵐ x ∂ν, F x ≤ G x) :
    Integrable F ν ∧ (∫ x, F x ∂ν) ≤ ∫ x, G x ∂ν := by
  have hf : Integrable F ν := by
    apply hi.mono' hm
    filter_upwards [hn,he] with x hx hx'
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact hx'
  exact ⟨hf,integral_mono_ae hf hi he⟩

theorem delta_formula (ha : 0 < α) (hs : 0 ≤ s)
    (h2 : MemLp f 2 (lebesgue N)) (hn : MemLp f (ENNReal.ofReal (2+α*s)) (lebesgue N)) :
    Integrable (fun x => deltaPow α s (f x)) (lebesgue N) ∧
    (∫ x, deltaPow α s (f x) ∂lebesgue N) = (localLq (2+α*s) f-massL2 f)/α := by
  have hu : Integrable (fun x => |f x|^(2+α*s)) (lebesgue N) :=
    finite_power_integrable (by positivity : 0 < 2+α*s) hn
  refine ⟨(hu.sub h2.integrable_sq).div_const α,?_⟩
  unfold deltaPow
  rw [integral_div,integral_sub hu h2.integrable_sq,sq_mass]
  rfl

theorem cost_jet (hm : 0 < m) (ha : 0 < α) (hs : 0 ≤ s)
    (hc : ∀ z, 0 ≤ z → 0 ≤ cost m δ C z)
    (hf : DensityClass N m f) (hn : MemLp f (ENNReal.ofReal (2+α*s)) (lebesgue N)) :
    Integrable (fun x => s*cost m δ C (f x)) (lebesgue N) ∧
    (∫ x, s*cost m δ C (f x) ∂lebesgue N) ≤ denJet α s f + s*(δ+C) := by
  obtain ⟨hv,hve⟩ := delta_formula ha hs hf.memLp_two hn
  have hw := corr_int hm hf.memLp_m hf.memLp_two δ C
  have hi : Integrable (fun x => deltaPow α s (f x) + s * (δ*|f x|^m+C*f x^2))
      (lebesgue N) := hv.add (hw.const_mul s)
  have he : ∀ᵐ x ∂lebesgue N,
      s*cost m δ C (f x) ≤ deltaPow α s (f x) + s * (δ*|f x|^m+C*f x^2) := by
    filter_upwards [hf.nonnegative] with x hx
    rw [cost,mul_add]
    exact add_le_add (deltaPow_ge ha hs hx) le_rfl
  have hcf : AEStronglyMeasurable (fun x => s*cost m δ C (f x)) (lebesgue N) :=
    ((cost_cont hm δ C).comp_aestronglyMeasurable hf.memLp_two.aestronglyMeasurable).const_mul s
  have hx := minor_integral hcf hi (hf.nonnegative.mono fun _ h => mul_nonneg hs (hc _ h)) he
  refine ⟨hx.1,hx.2.trans_eq ?_⟩
  rw [integral_add hv (hw.const_mul s),integral_const_mul,
    corr_formula hm hf.memLp_m hf.memLp_two,hve,hf.moment_m,hf.moment_two,mul_one,mul_one]
  rfl

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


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

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof

variable {N : ℕ} {m p δ C t : ℝ} {s a w : ℕ → ℝ}
    {u : ℕ → Profile N} {y : ℕ → Space N} {f : ℕ → Profile N} {g : Profile N}

theorem cost_eval (hm : 0 < m) (hl : MemLp g (ENNReal.ofReal m) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N)) (ht : t ≠ 0)
    (hi : Integrable (fun x => t*cost m δ C (g x)) (lebesgue N)) :
    Integrable (fun x => ent (g x)) (lebesgue N) ∧
    (∫ x, t*cost m δ C (g x) ∂lebesgue N) =
      t*(entropy g + (δ*localLq m g+C*massL2 g)) := by
  have hc : Integrable (fun x => cost m δ C (g x)) (lebesgue N) := by
    apply (hi.const_mul t⁻¹).congr
    filter_upwards with x
    exact inv_mul_cancel_left₀ ht _
  have hh := corr_int hm hl h2 δ C
  have he : Integrable (fun x => ent (g x)) (lebesgue N) := by
    apply (hc.sub hh).congr
    filter_upwards with x
    rw [Pi.sub_apply,cost,add_sub_cancel_right]
  refine ⟨he,?_⟩
  rw [integral_const_mul]
  unfold cost
  rw [integral_add he hh,corr_formula hm hl h2]
  rfl

theorem entropy_lsc {B : ℝ} (hp : 1 < p) (ht : 0 < t)
    (hs : Tendsto s atTop (𝓝 t)) (hsn : ∀ n, 0 ≤ s n)
    (hf : ∀ n, NonnegativeAE (f n)) (hg : Base p g)
    (hl : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hb : ∀ᶠ j in atTop, w j ≤ B)
    (hcost : ∀ δ C, (∀ z, 0 ≤ z → 0 ≤ cost (2/p) δ C z) → ∀ j,
      Integrable (fun x => s j*cost (2/p) δ C (f j x)) (lebesgue N) ∧
      (∫ x, s j*cost (2/p) δ C (f j x) ∂lebesgue N) ≤ w j + s j*(δ+C)) :
    Proper t g ∧ ∀ r : ℝ, r < t*entropy g → ∀ᶠ j in atTop, r < w j := by
  have hp' : 0 < p := by linarith
  have hm : 0 < 2/p := by positivity
  have hm' : 2/p < 2 := (div_lt_iff₀ hp').mpr (by linarith)
  have aux (δ : ℝ) (hδ : 0 < δ) :
      Integrable (fun x => ent (g x)) (lebesgue N) ∧
      ∀ r : ℝ, r < t*entropy g - t*δ → ∀ᶠ j in atTop, r < w j := by
    obtain ⟨C,hC⟩ := cost_exists hm hm' hδ
    have hH := hcost δ C hC
    have hc : ∀ j, ∀ᵐ x ∂lebesgue N, 0 ≤ s j*cost (2/p) δ C (f j x) :=
      fun j => (hf j).mono fun _ hx => mul_nonneg (hsn j) (hC _ hx)
    have he : ∀ᵐ x ∂lebesgue N,
        Tendsto (fun j => s j*cost (2/p) δ C (f j x)) atTop (𝓝 (t*cost (2/p) δ C (g x))) := by
      filter_upwards [hl] with x hx
      exact hs.mul (((cost_cont hm δ C).tendsto _).comp hx)
    have hs' := hs.mul_const (δ+C)
    have hI : Integrable (fun x => t*cost (2/p) δ C (g x)) (lebesgue N) := by
      refine l1_closed (C := B+t*(δ+C)+1) (fun j => (hH j).1) he hc ?_
      filter_upwards [hb,hs'.eventually_lt_const
        (show t*(δ+C) < t*(δ+C)+1 by linarith)] with j hj hj'
      exact (hH j).2.trans (by linarith only [hj,hj'])
    obtain ⟨hint,hval⟩ := cost_eval hm hg.lm hg.l2 ht.ne' hI
    refine ⟨hint,?_⟩
    intro r hr
    have hlt : r+t*(δ+C) < ∫ x, t*cost (2/p) δ C (g x) ∂lebesgue N := by
      rw [hval,hg.unit]
      linarith only [hr,mul_nonneg (mul_pos ht hδ).le (hg.raw hp).mass_pos.le]
    obtain ⟨R,hR,hR'⟩ := exists_between hlt
    filter_upwards [lower_pass (fun j => (hH j).1) hI hc he hR',
        (hs'.const_add r).eventually_lt_const hR] with j hj hj'
    exact lt_of_add_lt_add_right (hj'.trans (hj.trans_le (hH j).2))
  refine ⟨fun _ => (aux 1 zero_lt_one).1,?_⟩
  intro r hr
  have hδ : 0 < (t*entropy g-r)/(2*t) := div_pos (sub_pos.mpr hr) (by positivity)
  apply (aux _ hδ).2 r
  have he : (t*entropy g-r)/(2*t) * (2*t) = t*entropy g-r :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hr,he]

theorem Series.den_lower (z : Series p t a s u y) (h : Partial p (family p u y) g)
    (ht : 0 ≤ t) : Proper t g ∧
      ∀ r : ℝ, r < t*entropy g → ∀ᶠ j in atTop, r < denJet (a j) (s j) (family p u y j) := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    refine ⟨fun hh => False.elim (hh rfl),?_⟩
    intro r hr
    rw [zero_mul] at hr
    filter_upwards with j
    exact hr.trans_le (div_nonneg (sub_nonneg.mpr ((z.data j).upperMoment z.hN z.hp))
      (z.data j).ha.le)
  exact entropy_lsc z.hp ht z.hs (fun j => (z.data j).hs)
    (fun j => (z.classicalData j).nonnegative) h.toBase h.point z.den_bound
    (fun _ _ hc j => cost_jet (div_pos two_pos (zero_lt_one.trans z.hp))
      (z.data j).ha (z.data j).hs hc (z.classicalData j) ((z.data j).regular z.hN z.hp).2.2.1)

theorem Series.upper (z : Series p t a s u y) (h : Partial p (family p u y) g)
    (ht : 0 ≤ t) : Proper t g ∧
      ∀ r : ℝ, J t g < r → ∀ᶠ j in atTop, valSeq N p a s j < r := by
  obtain ⟨hpr,hd⟩ := z.den_lower h ht
  refine ⟨hpr,?_⟩
  intro r hr
  let ε := (r-J t g)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by norm_num)
  filter_upwards [z.int_upper h hε,hd _ (sub_lt_self (t*entropy g) hε),
    z.limits.2.2.2.eventually_lt_const hε] with j hi hj hk
  unfold ε J at hi hj hk
  unfold J at hr
  linarith only [hi,hj,hk,hr]

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p α : ℝ} {a : ℕ → ℝ} {g : Profile N}

theorem intK_pair (hparams : (zeroParameters N p (2*p) α).IsAdmissible)
    (hn : NonnegativeAE g) (hm : MemLp g (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N)) :
    intK α g = pairEnergy (rieszKernel N α) g g := by
  have he : g =ᵐ[volume] absPow p (densityRoot p g) :=
    (densityRoot_density_ae (p := p) hparams.p_pos hn).symm
  have hi : intK α g = intK α (absPow p (densityRoot p g)) := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
  rw [hi, intK_abs α p 2]
  have hp := partial_root_interaction_eq_pair hparams hn hm h2
  rw [show (2:ℝ)*p = p*2 by ring] at hp
  exact hp

theorem Raw.far_window (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Integrable (fun z => criticalFarKernel N (alphaZeroWindow N p) z * correlation g z)
      (lebesgue N) := by
  have ha := alphaZeroWindow_pos hN hp
  have hparams := zeroParameters_isAdmissible hN hp le_rfl ha le_rfl
  exact (pairEnergy_first_order_identity hN ha (alphaZeroWindow_lt_N hN hp) hg.l2
    (partial_density_riesz_pair_integrable hparams hg.nn hg.lm hg.l2)).1

theorem far_le_window (hn : NonnegativeAE g) (hα : α ≤ alphaZeroWindow N p)
    (z : Space N) : ‖criticalFarKernel N α z * correlation g z‖ ≤
        criticalFarKernel N (alphaZeroWindow N p) z * correlation g z := by
  have h := criticalTailKernel_le_fixed (R := 1) hα z
  rw [criticalTailKernel_one,criticalTailKernel_one] at h
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (correlation_nonneg hn z)]
  exact mul_le_mul_of_nonneg_right h (correlation_nonneg hn z)

theorem Raw.far_zero (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation g z) (lebesgue N) :=
  (hg.far_window hN hp).mono'
    (((criticalFarKernel_measurable N 0).mul (continuous_correlation hg.l2).measurable).aestronglyMeasurable)
    (.of_forall (far_le_window hg.nn (alphaZeroWindow_pos hN hp).le))

theorem Raw.far_limit (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => farCorrelationIntegral (a j) g) atTop (𝓝 (farCorrelationIntegral 0 g)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hg.far_window hN hp) ?_
  · exact .of_forall fun j => ((criticalFarKernel_measurable N (a j)).mul
      (continuous_correlation hg.l2).measurable).aestronglyMeasurable
  · filter_upwards [ha.eventually_lt_const (alphaZeroWindow_pos hN hp)] with j hj
    exact .of_forall (far_le_window hg.nn hj.le)
  · exact .of_forall fun z => (criticalFarKernel_tendsto ha z).mul_const _

theorem Raw.int_limit (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p)
    (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ j, 0 < a j) :
    Tendsto (fun j => (intK (a j) g-massL2 g)/a j) atTop (𝓝 (criticalForm g)) := by
  have har : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall ha'⟩
  have hm := (kernelMassFactor_first_order hN).comp har
  have hc := (rieszConstant_div_alpha_tendsto hN).comp har
  have hn := (finite_near_tendsto hN hg.l2 hg.near).comp har
  have hf := hg.far_limit hN hp ha
  have he := ((hm.mul_const (massL2 g)).sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hlim : firstCoefficient N * massL2 g - (1/sphereCoefficient N/2) *
      nearTranslationIntegral 0 g + (1/sphereCoefficient N) * farCorrelationIntegral 0 g =
        criticalForm g := by
    unfold criticalForm
    ring
  rw [hlim] at he
  apply he.congr'
  filter_upwards [ha.eventually_lt_const (alphaZeroWindow_pos hN hp)] with j hj
  have hpar := zeroParameters_isAdmissible hN hp le_rfl (ha' j) hj.le
  have hint := partial_density_riesz_pair_integrable hpar hg.nn hg.lm hg.l2
  rw [intK_pair hpar hg.nn hg.lm hg.l2,
    (pairEnergy_first_order_identity hN (ha' j) hpar.alpha_lt_N hg.l2 hint).2]
  simp only [Function.comp_apply]
  ring

theorem scalar_log_limit {x a : ℕ → ℝ} {b d : ℝ} (hb : 0 < b)
    (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ j, 0 < a j)
    (hd : Tendsto (fun j => (x j-b)/a j) atTop (𝓝 d)) :
    (∀ᶠ j in atTop, 0 < x j) ∧
    Tendsto (fun j => (Real.log (x j)-Real.log b)/a j) atTop (𝓝 (d/b)) := by
  have hx : Tendsto x atTop (𝓝 b) := by
    have h := (ha.mul hd).add_const b
    rw [zero_mul,zero_add] at h
    apply h.congr'
    filter_upwards with j
    rw [mul_div_cancel₀ _ (ha' j).ne',sub_add_cancel]
  let D := Function.update (fun z => (Real.log z-Real.log b)/(z-b)) b b⁻¹
  have hD : ContinuousAt D b := (Real.hasDerivAt_log hb.ne').continuousAt_div
  have hlim := (hD.tendsto.comp hx).mul hd
  rw [show D b*d=d/b by simp [D,div_eq_inv_mul]] at hlim
  refine ⟨hx.eventually_const_lt hb,hlim.congr' ?_⟩
  filter_upwards with j
  change D (x j)*((x j-b)/a j) = _
  rw [← mul_div_assoc]
  by_cases he : x j = b
  · simp [he]
  · simp only [D,Function.update_of_ne he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p t K : ℝ} {a s : ℕ → ℝ} {g : Profile N}

def Height {N : ℕ} (g : Profile N) (K : ℝ) := 1 ≤ K ∧ (∀ᵐ x ∂lebesgue N, g x ≤ K)

theorem Raw.higher (hg : Raw p g) (hb : Height g K) {r : ℝ} (hr : 2 ≤ r) :
    MemLp g (ENNReal.ofReal r) (lebesgue N) := by
  have hr' : 0 < r := by linarith
  apply (integrable_norm_rpow_iff hg.l2.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hr').ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hr'.le]
  refine (hg.l2.integrable_sq.const_mul (K^(r-2))).mono'
    (hg.l2.aemeasurable.norm.pow_const r).aestronglyMeasurable ?_
  filter_upwards [hg.nn,hb.2] with x hx hx'
  simp only [Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg (Real.rpow_nonneg hx _)]
  rcases hx.eq_or_lt with he|h
  · simp [← he,Real.zero_rpow hr'.ne']
  have hx'' := Real.rpow_le_rpow h.le hx' (sub_nonneg.mpr hr)
  rw [Real.rpow_sub h,Real.rpow_two,div_le_iff₀ (sq_pos_of_pos h)] at hx''
  exact hx''

theorem Raw.bounded_ent (hg : Raw p g) (hp : 1 < p) (hb : Height g K) :
    Integrable (fun x => ent (g x)) (lebesgue N) := by
  have hp' := zero_lt_one.trans hp
  have hm : 0 < 2/p := by positivity
  have hm' : 2/p < 2 := (div_lt_iff₀ hp').mpr (by linarith)
  obtain ⟨C,hC⟩ := cost_exists hm hm' zero_lt_one
  have hi := corr_int hm hg.lm hg.l2 1 C
  have hi' := hg.l2.integrable_sq.const_mul (Real.log K)
  apply (hi.abs.add hi'.abs).mono' (ent_cont.comp_aestronglyMeasurable hg.l2.aestronglyMeasurable)
  filter_upwards [hg.nn,hb.2] with x hx hx'
  have hu : ent (g x) ≤ Real.log K * (g x)^2 := by
    unfold ent
    rcases hx.eq_or_lt with he|h
    · simp [← he]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log h hx') (sq_nonneg _)
  have hl := hC (g x) hx
  unfold cost at hl
  simp only [Real.norm_eq_abs,Pi.add_apply]
  refine abs_le.mpr ⟨?_,hu.trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _)))⟩
  linarith only [hl,le_abs_self (1*|g x|^(2/p)+C*g x^2),abs_nonneg (Real.log K*g x^2)]

theorem deltaPow_le {α b z : ℝ} (ha : 0 < α) (hs : 0 ≤ b) (hz : 0 ≤ z) :
    deltaPow α b z ≤ b * ent z * z^(α*b) := by
  rcases hz.eq_or_lt with he|h
  · have hn : 0 < 2+α*b := by positivity
    simp [← he,ent,deltaPow,Real.zero_rpow hn.ne']
  rw [deltaPow,abs_of_pos h,Real.rpow_add h,Real.rpow_two,div_le_iff₀ ha,ent]
  have hn := Real.one_sub_inv_le_log_of_pos (Real.rpow_pos_of_pos h (α*b))
  rw [Real.log_rpow h] at hn
  have hh := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg h.le (α*b))
  rw [sub_mul,inv_mul_cancel₀ (Real.rpow_pos_of_pos h _).ne'] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg z)]

theorem deltaPow_limit (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ j, 0 < a j)
    (hs : Tendsto s atTop (𝓝 t)) (hs' : ∀ j, 0 ≤ s j) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun j => deltaPow (a j) (s j) z) atTop (𝓝 (t*ent z)) := by
  rcases hz.eq_or_lt with he|h
  · subst z
    have he : ∀ j, deltaPow (a j) (s j) 0 = 0 := fun j => by
      have hn : 0 < 2+a j*s j := by have := ha' j; have := hs' j; positivity
      simp [deltaPow,Real.zero_rpow hn.ne']
    simp [he,ent]
  have hq := (Real.continuousAt_const_rpow h.ne').tendsto.comp (ha.mul hs)
  rw [zero_mul,Real.rpow_zero] at hq
  have hv := (hs.mul_const (ent z)).mul hq
  rw [mul_one] at hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs.mul_const (ent z)) hv
    (.of_forall fun j => deltaPow_ge (ha' j) (hs' j) h.le)
    (.of_forall fun j => deltaPow_le (ha' j) (hs' j) h.le)

theorem deltaPow_bound {α b z T : ℝ} (ha : 0 < α) (hs : 0 ≤ b) (hz : 0 ≤ z)
    (hK : 1 ≤ K) (hzK : z ≤ K) (ht : b ≤ T) (he : α*b ≤ 1) :
    |deltaPow α b z| ≤ T*K*|ent z| := by
  have ht' : 0 ≤ T := hs.trans ht
  have h₁ : |b*ent z| ≤ T*|ent z| := by
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht' hK) (abs_nonneg (ent z))
  have h₃ : z^(α*b) ≤ K := (Real.rpow_le_rpow hz hzK (mul_nonneg ha.le hs)).trans
    ((Real.rpow_le_rpow_of_exponent_le hK he).trans_eq (Real.rpow_one K))
  refine abs_le.mpr ⟨le_trans ?_ (deltaPow_ge ha hs hz),le_trans (deltaPow_le ha hs hz) ?_⟩
  · exact (neg_le.mpr ((neg_le_abs _).trans (h₁.trans h₂)))
  · calc
      _ ≤ |b*ent z| * z^(α*b) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hz _)
      _ ≤ T * |ent z| * K := mul_le_mul h₁ h₃ (Real.rpow_nonneg hz _) (by positivity)
      _ = _ := by ring

theorem Raw.den_limit (hg : Raw p g) (hp : 1 < p) (hb : Height g K)
    (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ j, 0 < a j)
    (hs : Tendsto s atTop (𝓝 t)) (hs' : ∀ j, 0 ≤ s j) :
    Tendsto (fun j => (localLq (2+a j*s j) g-massL2 g)/a j)
      atTop (𝓝 (t*entropy g)) := by
  have hd j := delta_formula (ha' j) (hs' j) hg.l2
    (hg.higher hb (le_add_of_nonneg_right (mul_nonneg (ha' j).le (hs' j))))
  have hlim : Tendsto (fun j => ∫ x, deltaPow (a j) (s j) (g x) ∂lebesgue N) atTop
      (𝓝 (∫ x, t*ent (g x) ∂lebesgue N)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun j => (hd j).1.aestronglyMeasurable) ?_
      ((hg.bounded_ent hp hb).abs.const_mul ((t+1)*K)) ?_
    · filter_upwards [hs.eventually_lt_const (show t < t+1 by linarith),
        (ha.mul hs).eventually_lt_const (by simp : (0:ℝ)*t < 1)] with j hj hj'
      filter_upwards [hg.nn,hb.2] with x hx hx'
      rw [Real.norm_eq_abs]
      exact deltaPow_bound (ha' j) (hs' j) hx hb.1 hx' hj.le hj'.le
    · filter_upwards [hg.nn] with x hx
      exact deltaPow_limit ha ha' hs hs' hx
  rw [integral_const_mul] at hlim
  exact hlim.congr' (.of_forall fun j => (hd j).2)

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p t K : ℝ} {a s : ℕ → ℝ} {g : Profile N}
    {u : ℕ → Profile N} {y : ℕ → Space N}

theorem exponent_limits (N : ℕ) (hp : 1 < p) (ha : Tendsto a atTop (𝓝 0))
    (ha' : ∀ j, 0 < a j) (hs : Tendsto s atTop (𝓝 t)) (hs' : ∀ j, 0 ≤ s j) :
    Tendsto (fun j => aExp N (2/p) (a j) (2+a j*s j)/a j) atTop (𝓝 (liftA N p t)) ∧
    Tendsto (fun j => (bExp N (2/p) (a j) (2+a j*s j)-1)/a j) atTop (𝓝 (liftB N p t)) := by
  have hp' : 0 < p := by linarith
  have hm : 2/p < 2 := (div_lt_iff₀ hp').mpr (by linarith)
  have hn := (ha.mul hs).const_add 2
  rw [zero_mul,add_zero] at hn
  have hv := (hs.add (hn.div_const (N:ℝ))).div (hn.sub_const (2/p)) (sub_pos.mpr hm).ne'
  have hA : Tendsto (fun j => aExp N (2/p) (a j) (2+a j*s j)/a j)
      atTop (𝓝 (liftA N p t)) := by
    apply hv.congr'
    filter_upwards with j
    change (s j+(2+a j*s j)/(N:ℝ))/(2+a j*s j-2/p) = _
    rw [aExp,eq_div_iff (ha' j).ne']
    ring
  refine ⟨hA, (hA.const_sub (1/(N:ℝ))).congr' ?_⟩
  filter_upwards with j
  have hu : 0 < 2+a j*s j-2/p := sub_pos.mpr
    (lt_of_lt_of_le hm (le_add_of_nonneg_right (mul_nonneg (ha' j).le (hs' j))))
  have he : aExp N (2/p) (a j) (2+a j*s j) + bExp N (2/p) (a j) (2+a j*s j) =
      1+a j/N := by
    rw [aExp,bExp,← add_div,div_eq_iff hu.ne']
    ring
  rw [show bExp N (2/p) (a j) (2+a j*s j) = 1+a j/N - aExp N (2/p) (a j) (2+a j*s j) from by linarith only [he]]
  have ix : 1/(N:ℝ) = a j/N/a j := by
    rw [eq_div_iff (ha' j).ne']
    ring
  rw [ix]
  ring

theorem Raw.ratio_limit (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) (hb : Height g K)
    (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ j, 0 < a j)
    (hs : Tendsto s atTop (𝓝 t)) (hs' : ∀ j, 0 ≤ s j) :
    (∀ᶠ j in atTop, 0 < ratio (2/p) (a j) (2+a j*s j) g) ∧
    Tendsto (fun j => Real.log (ratio (2/p) (a j) (2+a j*s j) g)/a j)
      atTop (𝓝 (objective p t g)) := by
  obtain ⟨hI,hI'⟩ := scalar_log_limit hg.sq_pos ha ha' (hg.int_limit hN hp ha ha')
  obtain ⟨hU,hU'⟩ := scalar_log_limit hg.sq_pos ha ha' (hg.den_limit hp hb ha ha' hs hs')
  obtain ⟨hA,hB⟩ := exponent_limits N hp ha ha' hs hs'
  have hb' := b_tendsto (N := N) hp ha hs
  have hm := hg.mass_pos
  constructor
  · filter_upwards [hI,hU] with j hj hk
    exact div_pos hj (mul_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hk _))
  have hlim := (((hI'.sub (hb'.mul hU')).sub
    (hA.mul_const (Real.log (localLq (2/p) g)))).sub (hB.mul_const (Real.log (massL2 g))))
  have hobj : criticalForm g/massL2 g - 1*(t*entropy g/massL2 g) -
      liftA N p t * Real.log (localLq (2/p) g) - liftB N p t * Real.log (massL2 g) =
      objective p t g := by unfold objective J; ring
  rw [hobj] at hlim
  apply hlim.congr'
  filter_upwards [hI,hU] with j hj hk
  simp only [ratio,Real.log_div hj.ne' (mul_pos (Real.rpow_pos_of_pos hm _)
    (Real.rpow_pos_of_pos hk _)).ne', Real.log_mul (Real.rpow_pos_of_pos hm _).ne'
    (Real.rpow_pos_of_pos hk _).ne',Real.log_rpow hm,Real.log_rpow hk]
  ring

theorem Raw.cls_higher (hg : Raw p g) (hb : Height g K) {n : ℝ} (hn : 2 ≤ n) :
    cls (2/p) n g := by
  refine ⟨hg.nn,hg.lm,hg.higher hb hn,?_⟩
  intro hz
  apply hg.sq_pos.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp [hx]

def LowerTest (N : ℕ) (p t : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ (f : Profile N), Raw p f → ∀ K, Height f K → ∀ r < objective p t f,
    ∀ᶠ j in atTop, r < w j

def LowerAll (N : ℕ) (p t : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ (f : Profile N), Raw p f → Proper t f → ∀ r < objective p t f,
    ∀ᶠ j in atTop, r < w j

theorem Series.lower_test (z : Series p t a s u y) : LowerTest N p t (valSeq N p a s) := by
  intro g hg K hb r hr
  obtain ⟨hpos,hlim⟩ := hg.ratio_limit (z.critical 0).1 z.hp hb z.ha (fun j => (z.data j).ha)
    z.hs (fun j => (z.data j).hs)
  filter_upwards [hpos,hlim.eventually_const_lt hr] with j hj hj'
  exact hj'.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hj
    ((z.data j).score_ge z.hN z.hp (hg.cls_higher hb (z.data j).n_ge))) (z.data j).ha.le)

end Tf051Proof
end
end
