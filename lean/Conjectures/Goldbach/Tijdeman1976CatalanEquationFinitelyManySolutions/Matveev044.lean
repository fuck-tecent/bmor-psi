import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev043

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.ZeroTestS -/
section
open Real Finset Height AdmissibleAbsValues NumberField

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
lemma wArch_pos {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 < w j) (v : AbsoluteValue K ℝ)
    {p : J → K} (hp : p ≠ 0) : 0 < wArch w v p := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
  unfold wArch
  refine sqrt_pos.mpr ?_
  have h1 : 0 < (v (p j₀) * w j₀) ^ 2 := by
    have := v.pos hj₀; have := hw j₀; positivity
  exact lt_of_lt_of_le h1 (single_le_sum (f := fun j ↦ (v (p j) * w j) ^ 2)
    (fun j _ ↦ sq_nonneg _) (mem_univ j₀))

lemma log_wLen_eq {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 < w j) {p : J → K}
    (hp : p ≠ 0) :
    log (wLen w p) = (archAbsVal.map fun v ↦ log (wArch w v p)).sum +
      ∑ᶠ v : nonarchAbsVal, log (⨆ u, v.val (p u)) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
  have : Nonempty J := ⟨j₀⟩
  have hsup : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ u, v (p u) := fun v ↦
    lt_of_lt_of_le (v.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
  have h0 : ∀ x ∈ archAbsVal.map (fun v ↦ wArch w v p), x ≠ 0 := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (wArch_pos w hw v hp).ne'
  have hA : (archAbsVal.map fun v ↦ wArch w v p).prod ≠ 0 :=
    Multiset.prod_ne_zero (fun h ↦ h0 0 h rfl)
  have hF : ∏ᶠ v : nonarchAbsVal, ⨆ u, v.val (p u) ≠ 0 := by
    have hm := hasFiniteMulSupport_iSup (x := p) hp
    rw [finprod_eq_prod _ hm]
    exact (prod_pos fun v _ ↦ hsup v.val).ne'
  unfold wLen
  rw [log_mul hA hF, log_multiset_prod h0,
    log_finprod (f := fun v : nonarchAbsVal ↦ ⨆ u, v.val (p u)) fun v ↦ hsup v.val,
    Multiset.map_map]
  rfl

lemma sum_map_ite_eq {α : Type*} [DecidableEq α] (s : Multiset α) (w : α) (c : ℝ) :
    (s.map fun v ↦ if v = w then c else 0).sum = (s.count w : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : x = w
    · subst h; simp; ring
    · simp [h, Ne.symm h]

namespace AuxSetup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

noncomputable abbrev cardJ (A : AuxSetup K ι) : ℝ :=
  (Fintype.card (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℝ)

noncomputable def kapSigma (A : AuxSetup K ι) : ℝ := by
  classical
  exact ((archAbsVal (K := K)).count (place A.σ) : ℝ)

set_option maxHeartbeats 1000000 in 

theorem Hyp.phiS_eq_zero (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (z : ℤ) (hz : |(z : ℝ)| ≤ ρ) (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0)
    (hp : A.p ≠ 0) {Lp Y : ℝ} (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ Lp) (hY0 : 0 < Y)
    (hY : ‖A.fS s m z‖ + ‖A.delta0 s m z‖ ≤
      (∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm * Y)
    (hneg : A.P.n * (|(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * A.P.L)) +
      A.P.D * (log A.cTerm + log √A.cardJ) + Lp + A.kapSigma * log Y < 0) :
    A.phiS s z m = 0 := by
  classical
  by_contra hΦ
  set Φ := A.phiS s z m with hΦdef
  set w : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀} → ℝ := fun u ↦ (A.P.qw u)⁻¹ with hw
  have hw0 : ∀ u, 0 < w u := fun u ↦ inv_pos.mpr (exp_pos _)
  have hc := A.cTerm_pos
  have hJ0 : 0 < A.cardJ := by
    have : Nonempty (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) := ⟨(0, ⟨A.v₀, hA.hv₀⟩)⟩
    exact_mod_cast Fintype.card_pos
  have hsJ : 0 < √A.cardJ := sqrt_pos.mpr hJ0
  have hvΦ : ∀ v : AbsoluteValue K ℝ, 0 < v Φ := fun v ↦ v.pos hΦ
  set E := A.expB a s z with hE
  
  have harch : ∀ v ∈ archAbsVal (K := K), log (v Φ) ≤
      E v + (log A.cTerm + log √A.cardJ) + log (wArch w v A.p) +
        (if v = place A.σ then log Y else 0) := by
    intro v hv
    have hW := wArch_pos w hw0 v hp
    by_cases hvσ : v = place A.σ
    · subst hvσ
      simp only [↓reduceIte]
      have h1 := hA.norm_sigma_phiS_le s z m
      have hS : ∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ ≤ √A.cardJ * wArch w (place A.σ) A.p := by
        unfold wArch
        simp only [place_apply, hw]
        exact sum_le_sqrt_card_mul (fun u ↦ ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹)
      have h2 : (place A.σ) Φ ≤ exp (E (place A.σ)) *
          (√A.cardJ * wArch w (place A.σ) A.p * A.cTerm * Y) := by
        rw [place_apply]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
        refine hY.trans ?_
        gcongr
      have h3 := log_le_log (hvΦ _) h2
      rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul (by positivity) hY0.ne',
        log_mul (by positivity) hc.ne', log_mul hsJ.ne' hW.ne'] at h3
      linarith
    · simp only [hvσ, ↓reduceIte, add_zero]
      have h1 := hA.abv_phiS_arch_le hρ z hz m hm hv
      have h3 := log_le_log (hvΦ v) h1
      rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (exp_pos _).ne', log_exp,
        log_mul hsJ.ne' hW.ne'] at h3
      linarith
  
  have hna : ∀ v : nonarchAbsVal (K := K), log (v.val Φ) ≤
      E v.val + log (⨆ u, v.val (A.p u)) := by
    intro v
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
    have : Nonempty (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) := ⟨j₀⟩
    have hsup : 0 < ⨆ u, v.val (A.p u) :=
      lt_of_lt_of_le (v.val.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
    have h1 := hA.abv_phiS_nonarch_le s z m v.prop
    have h3 := log_le_log (hvΦ _) h1
    rw [log_mul (exp_pos _).ne' hsup.ne', log_exp] at h3
    exact h3
  
  have h0 := placeSum_log hΦ
  unfold placeSum at h0
  have hFΦ : FinNA fun v : AbsoluteValue K ℝ ↦ log (v Φ) := FinNA.comp hΦ log_one
  have hFE : FinNA E := hA.finNA_expB s z
  have hFsup : FinNA fun v : AbsoluteValue K ℝ ↦ log (⨆ u, v (A.p u)) := by
    have hm := hasFiniteMulSupport_iSup (x := A.p) hp
    refine Set.Finite.subset hm fun v hv ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
    intro h; rw [h, log_one] at hv; exact hv rfl
  have hA1 : ((archAbsVal (K := K)).map fun v ↦ log (v Φ)).sum ≤
      ((archAbsVal (K := K)).map fun v ↦ E v + (log A.cTerm + log √A.cardJ) +
        log (wArch w v A.p) + (if v = place A.σ then log Y else 0)).sum :=
    Multiset.sum_map_le_sum_map _ _ harch
  have hA2 : ((archAbsVal (K := K)).map fun v ↦ E v + (log A.cTerm + log √A.cardJ) +
        log (wArch w v A.p) + (if v = place A.σ then log Y else 0)).sum =
      ((archAbsVal (K := K)).map E).sum + A.P.D * (log A.cTerm + log √A.cardJ) +
        ((archAbsVal (K := K)).map fun v ↦ log (wArch w v A.p)).sum + A.kapSigma * log Y := by
    rw [Multiset.sum_map_add, Multiset.sum_map_add, Multiset.sum_map_add, sum_map_ite_eq,
      Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    have hcard : ((archAbsVal (K := K)).card : ℝ) = A.P.D := by
      rw [hA.hD]; exact_mod_cast totalWeight_eq_finrank (K := K)
    rw [hcard]
    unfold kapSigma
    ring
  have hN1 : ∑ᶠ v : nonarchAbsVal (K := K), log (v.val Φ) ≤
      ∑ᶠ v : nonarchAbsVal (K := K), (E v.val + log (⨆ u, v.val (A.p u))) :=
    finsum_le_finsum hFΦ (hFE.add hFsup) hna
  have hN2 : ∑ᶠ v : nonarchAbsVal (K := K), (E v.val + log (⨆ u, v.val (A.p u))) =
      ∑ᶠ v : nonarchAbsVal (K := K), E v.val +
        ∑ᶠ v : nonarchAbsVal (K := K), log (⨆ u, v.val (A.p u)) :=
    finsum_add_distrib hFE hFsup
  have hlog := log_wLen_eq w hw0 hp
  have hEsum := hA.placeSum_expB_le s z
  unfold placeSum at hEsum
  linarith

end AuxSetup

end Matveev
end
