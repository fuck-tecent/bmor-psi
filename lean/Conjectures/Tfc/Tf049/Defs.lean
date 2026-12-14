import Mathlib
import Conjectures.Tfc.Tf046SmoothTests
import Conjectures.Tfc.Tf153

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.RadialBoundary
open scoped ENNReal

noncomputable section
namespace TF049

abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev K (N : ℕ) (α : ℝ) (x : X N) : ℝ := TF046.riesz N α x

def bound (N : ℕ) (p : ℝ) : ℝ := min 2 (min (N : ℝ) ((N : ℝ) * (p - 1)))

def targetGround (N : ℕ) (α p q : ℝ) (u : X N → ℝ) : Prop :=
  TF046C.original N α p q u

def centered' {N : ℕ} (u : X N → ℝ) : Prop :=
  Continuous u ∧ (∀ x, 0 < u x) ∧ (∃ C : ℝ, ∀ x, u x ≤ C) ∧
    (∃ g : ℝ → ℝ, AntitoneOn g (Ici 0) ∧ ∀ x, u x = g ‖x‖)

def actual (N : ℕ) (α p q : ℝ) (u : X N → ℝ) : Prop :=
  targetGround N α p q u ∧ centered' u

def pot (N : ℕ) (α p q : ℝ) (u : X N → ℝ) (x : X N) : ℝ :=
  ∫ y : X N, K N α (x - y) * TF046Ann.ρ p q u y

def Cval (N : ℕ) (α p q : ℝ) (u : X N → ℝ) : ℝ :=
  ∫ x : X N, pot N α p q u x * TF046Ann.ρ p q u x

def Bform (N : ℕ) (α : ℝ) (f g : X N → ℝ) : ℝ :=
  ∫ x : X N, (∫ y : X N, K N α (x - y) * g y) * f x

def collar (N : ℕ) (δ : ℝ) : Set (X N) :=
  {x : X N | TF046Ann.R N - δ ≤ ‖x‖ ∧ ‖x‖ ≤ TF046Ann.R N + δ}

lemma bound_pos {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p) : 0 < bound N p := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  unfold bound
  exact lt_min zero_lt_two (lt_min hn (mul_pos hn hp1))

lemma bound_le_N {N : ℕ} {p : ℝ} : bound N p ≤ (N : ℝ) :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma bound_le_beta {N : ℕ} {p : ℝ} : bound N p ≤ (N : ℝ) * (p - 1) :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma bound_le_two {N : ℕ} {p : ℝ} : bound N p ≤ 2 :=
  min_le_left _ _

lemma R_pos (N : ℕ) : 0 < TF046Ann.R N := by
  rw [← TF046Ann.radius_eq]
  exact unitRadius_pos N

lemma admissible_of_lt_bound {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p) :
    Parameters.IsAdmissible ⟨N, α, p, q⟩ :=
  TF046C.admissible hN hp hq hα hαb

lemma targetGround_iff_isGroundState {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p) (u : X N → ℝ) :
    targetGround N α p q u ↔ IsGroundState ⟨N, α, p, q⟩ u :=
  TF046C.original_iff (admissible_of_lt_bound hN hp hq hα hαb) u

lemma exists_targetGround {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p) :
    ∃ u : X N → ℝ, targetGround N α p q u := by
  have hadm := admissible_of_lt_bound hN hp hq hα hαb
  let b153 : TF153Prior.TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hadm153 : b153.IsAdmissible := ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2⟩
  obtain ⟨u, hu⟩ := TF153Prior.Tf031Proof.Direct057.ground_exists hadm153
  refine ⟨u, ?_⟩
  have hc (v : X N → ℝ) :
      (MemLp v 2 volume ∧ MemLp v (ENNReal.ofReal q) volume ∧
        ¬ (v =ᵐ[volume] (fun _ => 0)) ∧
        (N : ℝ) * localEnergy ⟨N, α, p, q⟩ v - ((N : ℝ) + α) * interaction ⟨N, α, p, q⟩ v / (2 * p) = 0) ↔
        TF153Prior.TfcTf000.IsPohozaevCompetitor b153 v := by
    unfold TF153Prior.TfcTf000.IsPohozaevCompetitor
    rw [TF153Prior.TfcTf000.pohozaev_eq_localEnergy]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  refine ⟨(hc u).mpr hu.isPohozaevCompetitor, hu.isSolution.2.1, hu.isSolution.2.2.2, ?_⟩
  intro v hv
  exact hu.minimizes v ((hc v).mp hv)

lemma actual_center {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {v : X N → ℝ} (hv : targetGround N α p q v) :
    ∃ (z : X N) (u : X N → ℝ), actual N α p q u ∧ (∀ᵐ x ∂volume, v (x + z) = u x) :=
  TF046C.frozen_center N p q hN hp hp2 hq α hα hαb v hv

lemma actual_scale_length_pos {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {u : X N → ℝ} (hu : actual N α p q u) :
    0 < TF046Ann.scale q u ∧ 0 < TF046Ann.length q u ∧
      (∫ x : X N, (TF046Ann.ρ p q u x) ^ (2 / p)) = 1 ∧
      (∫ x : X N, (TF046Ann.ρ p q u x) ^ (q / p)) = 1 :=
  (TF046.frozen_components N p q hN hp hp2 hq).2.2.2.1 α u hu

lemma actual_rho_pos {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {u : X N → ℝ} (hu : actual N α p q u) (x : X N) :
    0 < TF046Ann.ρ p q u x := by
  have hs := (actual_scale_length_pos hN hp hp2 hq hu).1
  exact Real.rpow_pos_of_pos (mul_pos hs (hu.2.2.1 _)) p

lemma actual_rho_cont {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {u : X N → ℝ} (hu : actual N α p q u) :
    Continuous (TF046Ann.ρ p q u) := by
  have hs := (actual_scale_length_pos hN hp hp2 hq hu).1
  have hc : Continuous (fun x : X N => TF046Ann.scale q u * u (TF046Ann.length q u • x)) :=
    continuous_const.mul (hu.2.1.comp (continuous_const_smul (TF046Ann.length q u)))
  exact hc.rpow_const fun x => Or.inl (mul_pos hs (hu.2.2.1 _)).ne'

lemma actual_rho_antitone {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {u : X N → ℝ} (hu : actual N α p q u) :
    ∃ g : ℝ → ℝ, AntitoneOn g (Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ g r) ∧
      (∀ x : X N, TF046Ann.ρ p q u x = g ‖x‖) := by
  have hs := (actual_scale_length_pos hN hp hp2 hq hu).1
  have hl := (actual_scale_length_pos hN hp hp2 hq hu).2.1
  obtain ⟨g₀, hg₀, hge⟩ := hu.2.2.2.2
  have hp0 : 0 < p := by linarith
  refine ⟨fun r => (TF046Ann.scale q u * g₀ (TF046Ann.length q u * r)) ^ p, ?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hr
    have h1 : 0 ≤ TF046Ann.length q u * r₁ := mul_nonneg hl.le hr₁
    have h2 : 0 ≤ TF046Ann.length q u * r₂ := mul_nonneg hl.le hr₂
    have hle : g₀ (TF046Ann.length q u * r₂) ≤ g₀ (TF046Ann.length q u * r₁) :=
      hg₀ h1 h2 (mul_le_mul_of_nonneg_left hr hl.le)
    have hnn : 0 ≤ g₀ (TF046Ann.length q u * r₂) := by
      let _ : NeZero N := ⟨by omega⟩
      obtain ⟨y, hy⟩ := exists_norm_eq (X N) h2
      rw [← hy, ← hge y]
      exact (hu.2.2.1 y).le
    exact Real.rpow_le_rpow (mul_nonneg hs.le hnn) (mul_le_mul_of_nonneg_left hle hs.le) hp0.le
  · intro r hr
    have h2 : 0 ≤ TF046Ann.length q u * r := mul_nonneg hl.le hr
    let _ : NeZero N := ⟨by omega⟩
    obtain ⟨y, hy⟩ := exists_norm_eq (X N) h2
    have hnn : 0 ≤ g₀ (TF046Ann.length q u * r) := by
      rw [← hy, ← hge y]
      exact (hu.2.2.1 y).le
    exact Real.rpow_nonneg (mul_nonneg hs.le hnn) p
  · intro x
    unfold TF046Ann.ρ
    rw [hge (TF046Ann.length q u • x), norm_smul, Real.norm_eq_abs, abs_of_pos hl]

lemma actual_rho_mono {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {u : X N → ℝ} (hu : actual N α p q u) {x y : X N} (hxy : ‖x‖ ≤ ‖y‖) :
    TF046Ann.ρ p q u y ≤ TF046Ann.ρ p q u x := by
  obtain ⟨g, hg, -, hge⟩ := actual_rho_antitone hN hp hp2 hq hu
  rw [hge x, hge y]
  exact hg (norm_nonneg x) (norm_nonneg y) hxy

lemma actual_pot_euler {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (_hα : 0 < α) (_hαb : α < bound N p)
    {u : X N → ℝ} (hu : actual N α p q u) (x : X N) :
    pot N α p q u x = Cval N α p q u *
      (TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1)) :=
  TF046.frozen_potential N p q hN hp hp2 hq α u hu x

lemma actual_Cval_eq_interaction {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {u : X N → ℝ} (hu : actual N α p q u) :
    Cval N α p q u =
      interaction (zeroParameters N p q α) (normalizedProfile (zeroParameters N p q α) u) := by
  have hs := (actual_scale_length_pos hN hp hp2 hq hu).1
  exact (TF046.normalized_interaction (p := p) (q := q) (a := α) hu.2.2.1 hs).symm

lemma actual_Cval_eq_quotient {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u : X N → ℝ} (hu : actual N α p q u) :
    Cval N α p q u = quotient (zeroParameters N p q α) u := by
  have hg : IsGroundState (zeroParameters N p q α) u :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
  rw [actual_Cval_eq_interaction hN hp hp2 hq hu]
  exact normalizedProfile_interaction_eq_quotient hg.isAdmissible
    hg.isPohozaevCompetitor.1 hg.isPohozaevCompetitor.2.1

lemma actual_Cval_eq {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u₁ u₂ : X N → ℝ} (hu₁ : actual N α p q u₁) (hu₂ : actual N α p q u₂) :
    Cval N α p q u₁ = Cval N α p q u₂ := by
  have hg₁ : IsGroundState (zeroParameters N p q α) u₁ :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u₁).mp hu₁.1
  have hg₂ : IsGroundState (zeroParameters N p q α) u₂ :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u₂).mp hu₂.1
  rw [actual_Cval_eq_interaction hN hp hp2 hq hu₁, actual_Cval_eq_interaction hN hp hp2 hq hu₂]
  have h12 := ground_normalized_interaction_ge hg₁
    (normalizedProfile_admissible hg₂.isAdmissible hg₂.isPohozaevCompetitor.1 hg₂.isPohozaevCompetitor.2.1)
    (normalizedProfile_massL2 hg₂.isAdmissible hg₂.isPohozaevCompetitor.1 hg₂.isPohozaevCompetitor.2.1)
    (normalizedProfile_localLq hg₂.isAdmissible hg₂.isPohozaevCompetitor.1 hg₂.isPohozaevCompetitor.2.1)
  have h21 := ground_normalized_interaction_ge hg₂
    (normalizedProfile_admissible hg₁.isAdmissible hg₁.isPohozaevCompetitor.1 hg₁.isPohozaevCompetitor.2.1)
    (normalizedProfile_massL2 hg₁.isAdmissible hg₁.isPohozaevCompetitor.1 hg₁.isPohozaevCompetitor.2.1)
    (normalizedProfile_localLq hg₁.isAdmissible hg₁.isPohozaevCompetitor.1 hg₁.isPohozaevCompetitor.2.1)
  exact le_antisymm h21 h12

lemma actual_Cval_pos {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u : X N → ℝ} (hu : actual N α p q u) :
    0 < Cval N α p q u := by
  have hg : IsGroundState (zeroParameters N p q α) u :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u).mp hu.1
  rw [actual_Cval_eq_quotient hN hp hp2 hq hα hαb hu]
  unfold quotient
  have hD : 0 < interaction (zeroParameters N p q α) u :=
    hg.isPohozaevCompetitor.1.interaction_pos hg.isAdmissible hg.isPohozaevCompetitor.2.1
  have hP : 0 < momentProduct (zeroParameters N p q α) u :=
    momentProduct_pos hg.isPohozaevCompetitor.1 hg.isAdmissible.q_pos hg.isPohozaevCompetitor.2.1
  exact div_pos hD hP

lemma actual_Cval_tendsto {N : ℕ} {p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ bound N p ∧ ∀ α : ℝ, 0 < α → α < d →
      ∀ u : X N → ℝ, actual N α p q u → |Cval N α p q u - 1| < e := by
  apply TF046.uniform_threshold (P := fun α u => actual N α p q u)
    (Good := fun α u => |Cval N α p q u - 1| < e) (bound_pos hN hp)
  intro a u ha hu
  have hpos : ∀ᶠ i in atTop, 0 < a i := .of_forall fun i => (hu i).1
  have hground : ∀ᶠ i in atTop, IsGroundState (zeroParameters N p q (a i)) (u i) :=
    .of_forall fun i => (targetGround_iff_isGroundState hN hp hq (hu i).1 (hu i).2.1 (u i)).mp (hu i).2.2.1
  have hC : Tendsto (fun i => Cval N (a i) p q (u i)) atTop (𝓝 1) := by
    apply (ground_normalized_interaction_tendsto (N := N) (by omega) hp hq.le ha hpos hground).congr'
    exact .of_forall fun i => (actual_Cval_eq_interaction hN hp hp2 hq (hu i).2.2).symm
  filter_upwards [Metric.tendsto_nhds.mp hC e he] with i hi
  rwa [Real.dist_eq] at hi

lemma actual_scale_length_eq {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u₁ u₂ : X N → ℝ} (hu₁ : actual N α p q u₁) (hu₂ : actual N α p q u₂) :
    TF046Ann.scale q u₁ = TF046Ann.scale q u₂ ∧ TF046Ann.length q u₁ = TF046Ann.length q u₂ := by
  have hg₁ : IsGroundState (zeroParameters N p q α) u₁ :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u₁).mp hu₁.1
  have hg₂ : IsGroundState (zeroParameters N p q α) u₂ :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u₂).mp hu₂.1
  have hE : energy (zeroParameters N p q α) u₁ = energy (zeroParameters N p q α) u₂ :=
    le_antisymm (hg₁.minimizes u₂ hg₂.isPohozaevCompetitor)
      (hg₂.minimizes u₁ hg₁.isPohozaevCompetitor)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hP₁ : (N : ℝ) * localEnergy (zeroParameters N p q α) u₁ =
      ((N : ℝ) + α) * interaction (zeroParameters N p q α) u₁ / (2 * p) := by
    have h := hu₁.1.1.2.2.2
    exact sub_eq_zero.mp h
  have hP₂ : (N : ℝ) * localEnergy (zeroParameters N p q α) u₂ =
      ((N : ℝ) + α) * interaction (zeroParameters N p q α) u₂ / (2 * p) := by
    have h := hu₂.1.1.2.2.2
    exact sub_eq_zero.mp h
  have hEC₁ : ((N : ℝ) + α) * energy (zeroParameters N p q α) u₁ =
      α * localEnergy (zeroParameters N p q α) u₁ := by
    unfold energy
    dsimp only [zeroParameters] at hP₁ ⊢
    linear_combination hP₁
  have hEC₂ : ((N : ℝ) + α) * energy (zeroParameters N p q α) u₂ =
      α * localEnergy (zeroParameters N p q α) u₂ := by
    unfold energy
    dsimp only [zeroParameters] at hP₂ ⊢
    linear_combination hP₂
  have hCeq : localEnergy (zeroParameters N p q α) u₁ = localEnergy (zeroParameters N p q α) u₂ := by
    have : α * localEnergy (zeroParameters N p q α) u₁ =
        α * localEnergy (zeroParameters N p q α) u₂ := by
      rw [← hEC₁, ← hEC₂, hE]
    exact mul_left_cancel₀ hα.ne' this
  have hDeq : interaction (zeroParameters N p q α) u₁ = interaction (zeroParameters N p q α) u₂ := by
    have h1 : ((N : ℝ) + α) * interaction (zeroParameters N p q α) u₁ / (2 * p) =
        ((N : ℝ) + α) * interaction (zeroParameters N p q α) u₂ / (2 * p) := by
      rw [← hP₁, ← hP₂, hCeq]
    have h2 : ((N : ℝ) + α) * interaction (zeroParameters N p q α) u₁ =
        ((N : ℝ) + α) * interaction (zeroParameters N p q α) u₂ := by
      have h2p : (2 * p) ≠ 0 := by positivity
      exact (div_left_inj₀ h2p).mp h1
    exact mul_left_cancel₀ (by positivity) h2
  -- Nehari from TF046.poisson_mass: interaction u = ∫ u^2 + ∫ u^q
  have hNeh₁ : interaction (zeroParameters N p q α) u₁ =
      (∫ x, (u₁ x) ^ 2) + (∫ x, (u₁ x) ^ q) :=
    TF046.poisson_mass hq0 hu₁.2.2.1 hu₁.1.1.1 hu₁.1.1.2.1 hu₁.1.2.2.1
  have hNeh₂ : interaction (zeroParameters N p q α) u₂ =
      (∫ x, (u₂ x) ^ 2) + (∫ x, (u₂ x) ^ q) :=
    TF046.poisson_mass hq0 hu₂.2.2.1 hu₂.1.1.1 hu₂.1.1.2.1 hu₂.1.2.2.1
  have hloc₁ : localEnergy (zeroParameters N p q α) u₁ =
      (∫ x, (u₁ x) ^ 2) / 2 + (∫ x, (u₁ x) ^ q) / q := by
    unfold localEnergy massL2 localLq absPow lebesgue
    dsimp only [zeroParameters]
    congr 1
    · congr 1; apply integral_congr_ae; filter_upwards with x; rw [abs_of_pos (hu₁.2.2.1 x)]
    · congr 1; apply integral_congr_ae; filter_upwards with x; rw [abs_of_pos (hu₁.2.2.1 x)]
  have hloc₂ : localEnergy (zeroParameters N p q α) u₂ =
      (∫ x, (u₂ x) ^ 2) / 2 + (∫ x, (u₂ x) ^ q) / q := by
    unfold localEnergy massL2 localLq absPow lebesgue
    dsimp only [zeroParameters]
    congr 1
    · congr 1; apply integral_congr_ae; filter_upwards with x; rw [abs_of_pos (hu₂.2.2.1 x)]
    · congr 1; apply integral_congr_ae; filter_upwards with x; rw [abs_of_pos (hu₂.2.2.1 x)]
  have hAB : (∫ x, (u₁ x) ^ 2) = (∫ x, (u₂ x) ^ 2) ∧ (∫ x, (u₁ x) ^ q) = (∫ x, (u₂ x) ^ q) := by
    rw [hloc₁, hloc₂] at hCeq
    rw [hNeh₁, hNeh₂] at hDeq
    have hmul : (q - 2) * ((∫ x, (u₁ x) ^ 2) - (∫ x, (u₂ x) ^ 2)) = 0 := by
      have h1 : q * ((∫ x, (u₁ x) ^ 2) / 2 + (∫ x, (u₁ x) ^ q) / q) =
          q * ((∫ x, (u₂ x) ^ 2) / 2 + (∫ x, (u₂ x) ^ q) / q) := congrArg (q * ·) hCeq
      field_simp [hq0.ne'] at h1
      linarith only [h1, hDeq]
    have hAeq : (∫ x, (u₁ x) ^ 2) = (∫ x, (u₂ x) ^ 2) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq2.ne')
    exact ⟨hAeq, by linarith only [hDeq, hAeq]⟩
  unfold TF046Ann.length TF046Ann.scale
  rw [hAB.1, hAB.2]
  exact ⟨rfl, rfl⟩

lemma eq_of_rho_eq_ae {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u₁ u₂ : X N → ℝ} (hu₁ : actual N α p q u₁) (hu₂ : actual N α p q u₂)
    (hρ : TF046Ann.ρ p q u₁ =ᵐ[volume] TF046Ann.ρ p q u₂) :
    u₁ = u₂ := by
  have hρ_eq : TF046Ann.ρ p q u₁ = TF046Ann.ρ p q u₂ := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
    have hopen : IsOpen {y : X N | TF046Ann.ρ p q u₁ y ≠ TF046Ann.ρ p q u₂ y} :=
      isOpen_ne_fun (actual_rho_cont hN hp hp2 hq hu₁) (actual_rho_cont hN hp hp2 hq hu₂)
    exact (hopen.measure_pos volume ⟨x₀, hx₀⟩).ne' (ae_iff.mp hρ)
  obtain ⟨hs_eq, hl_eq⟩ := actual_scale_length_eq hN hp hp2 hq hα hαb hu₁ hu₂
  obtain ⟨hs₁, hl₁, -, -⟩ := actual_scale_length_pos hN hp hp2 hq hu₁
  have hp0 : 0 < p := by linarith
  funext x
  have hpt := congrFun hρ_eq ((TF046Ann.length q u₁)⁻¹ • x)
  unfold TF046Ann.ρ at hpt
  rw [← hs_eq, ← hl_eq, smul_smul, mul_inv_cancel₀ hl₁.ne', one_smul] at hpt
  have h1 : 0 ≤ TF046Ann.scale q u₁ * u₁ x := mul_nonneg hs₁.le (hu₁.2.2.1 x).le
  have h2 : 0 ≤ TF046Ann.scale q u₁ * u₂ x := mul_nonneg hs₁.le (hu₂.2.2.1 x).le
  have hinj : TF046Ann.scale q u₁ * u₁ x = TF046Ann.scale q u₁ * u₂ x := by
    have := congrArg (fun t : ℝ => t ^ (1 / p)) hpt
    rwa [← Real.rpow_mul h1, ← Real.rpow_mul h2, mul_one_div_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one] at this
  exact mul_left_cancel₀ hs₁.ne' hinj

lemma ground_unique_of_actual_rho_eq {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    (h : ∀ u₁ u₂ : X N → ℝ, actual N α p q u₁ → actual N α p q u₂ →
      TF046Ann.ρ p q u₁ =ᵐ[volume] TF046Ann.ρ p q u₂) :
    ∀ v₁ v₂ : X N → ℝ, targetGround N α p q v₁ → targetGround N α p q v₂ →
      ∃ a : X N, ∀ᵐ x ∂volume, v₁ x = v₂ (x - a) := by
  intro v₁ v₂ hv₁ hv₂
  obtain ⟨z₁, u₁, hu₁, hz₁⟩ := actual_center hN hp hp2 hq hα hαb hv₁
  obtain ⟨z₂, u₂, hu₂, hz₂⟩ := actual_center hN hp hp2 hq hα hαb hv₂
  have hueq : u₁ = u₂ := eq_of_rho_eq_ae hN hp hp2 hq hα hαb hu₁ hu₂ (h u₁ u₂ hu₁ hu₂)
  refine ⟨z₁ - z₂, ?_⟩
  have h1 := (measurePreserving_add_right (volume : Measure (X N)) (-z₁)).quasiMeasurePreserving.ae hz₁
  have h2 := (measurePreserving_add_right (volume : Measure (X N)) (-z₁)).quasiMeasurePreserving.ae hz₂
  filter_upwards [h1, h2] with x hx₁ hx₂
  change v₁ (x + -z₁ + z₁) = u₁ (x + -z₁) at hx₁
  change v₂ (x + -z₁ + z₂) = u₂ (x + -z₁) at hx₂
  rw [neg_add_cancel_right] at hx₁
  have harg : x + -z₁ + z₂ = x - (z₁ - z₂) := by abel
  rw [harg, ← hueq] at hx₂
  exact hx₁.trans hx₂.symm

end TF049
end
