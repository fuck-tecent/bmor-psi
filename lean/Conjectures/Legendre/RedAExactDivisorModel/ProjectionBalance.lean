import Conjectures.Legendre.RedAExactDivisorModel.Harmonic
import Conjectures.Legendre.RedAExactDivisorModel.Projection
import Conjectures.Legendre.RedAExactDivisorModel.Toggle

section PartProjectionEmpirical

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

def recip (D : Finset ℕ) : ℝ := signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D

def observed (w : ProjectionWindow) (V : Finset ℕ) : ProjectionMoments where
  W := gradedHarmonic (w.high \ V) w.cost
  W2 := gradedHarmonicPair (w.high \ V) (w.high \ V) w.cost
  Q j s l := ∑ C ∈ gradeFamily (w.low \ V) w.cost j s, recip C * toggleKernel w.cost C l
  AbsQ j s l := ∑ C ∈ gradeFamily (w.low \ V) w.cost j s, recip C * |toggleKernel w.cost C l|

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionEmpirical

section PartProjectionLimit

open Finset Filter

namespace LegendreFloor.RedA
noncomputable section

/-- Identification of the comparison tables with the limiting harmonic kernels. -/
structure ProjectionData.KernelTables (p : ProjectionData) : Prop where
  high : p.W = harmonicCoeff (gradeLimit p.K (Ico p.A p.K))
  signed : p.Q = signedKernel (gradeLimit p.K (Ico p.b p.A))
  major : ∀ j s l, j ≤ p.N → s ≤ p.T → l < p.K →
    absoluteKernel (gradeLimit p.K (Ico p.b p.A)) (Ico p.b p.A) j s l ≤ p.AbsQ j s l

/-- The empirical kernels obey the comparison tables uniformly after removing a
bounded number of marked primes. -/
theorem observed_close {p : ProjectionData} (hp : p.Rules) (ht : p.KernelTables)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ProjectionWindow,
      w.low = gradePool p.K n (Ico p.b p.A) →
      w.high = gradePool p.K n (Ico p.A p.K) →
      w.cost = gradeCost p.K n →
      ∀ V : Finset ℕ, V.card ≤ p.K → (w.observed V).Close p δ := by
  have hlow : Ico p.b p.A ⊆ Ico 1 p.K := by
    intro j hj
    have h := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨hp.positive.trans_le h.1, h.2.trans hp.split⟩
  have hhigh : Ico p.A p.K ⊆ Ico 1 p.K := by
    intro j hj
    have h := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨(hp.positive.trans hp.below).trans_le h.1, h.2⟩
  have hW : ∀ᶠ n : ℕ in atTop, ∀ e ∈ range 3, ∀ x ∈ range p.K,
      ∀ V : Finset ℕ, V.card ≤ p.K →
      |gradedHarmonic (gradePool p.K n (Ico p.A p.K) \ V) (gradeCost p.K n) e x - p.W e x| < δ := by
    simp only [eventually_all_finset, ht.high]
    exact fun e _ x _ => gradePool_harmonic_eventually hhigh e x p.K hδ
  have hW2 : ∀ᶠ n : ℕ in atTop, ∀ e ∈ range 3, ∀ x ∈ range p.K,
      ∀ f ∈ range (p.T/p.A+1), ∀ v ∈ range (p.T+1), ∀ V : Finset ℕ, V.card ≤ p.K →
      |gradedHarmonicPair (gradePool p.K n (Ico p.A p.K) \ V)
        (gradePool p.K n (Ico p.A p.K) \ V) (gradeCost p.K n) e x f v - p.W e x * p.W f v| < δ := by
    simp only [eventually_all_finset, ht.high]
    exact fun e _ x _ f _ v _ => gradePool_pair_eventually hhigh e x f v p.K hδ
  have hQ : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range (p.N+1), ∀ s ∈ range (p.T+1),
      ∀ l ∈ range p.K, ∀ V : Finset ℕ, V.card ≤ p.K →
      |(∑ B ∈ gradeFamily (gradePool p.K n (Ico p.b p.A) \ V) (gradeCost p.K n) j s,
        ProjectionWindow.recip B * toggleKernel (gradeCost p.K n) B l) - p.Q j s l| < δ := by
    simp only [eventually_all_finset, ht.signed, ProjectionWindow.recip]
    exact fun j _ s _ l _ => gradePool_signedKernel_eventually hlow j s l p.K hδ
  have hA : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range (p.N+1), ∀ s ∈ range (p.T+1),
      ∀ l ∈ range p.K, ∀ V : Finset ℕ, V.card ≤ p.K →
      (∑ B ∈ gradeFamily (gradePool p.K n (Ico p.b p.A) \ V) (gradeCost p.K n) j s,
        ProjectionWindow.recip B * |toggleKernel (gradeCost p.K n) B l|) <
        absoluteKernel (gradeLimit p.K (Ico p.b p.A)) (Ico p.b p.A) j s l + δ := by
    simp only [eventually_all_finset, ProjectionWindow.recip]
    exact fun j _ s _ l _ => gradePool_absoluteKernel_eventually hlow j s l p.K hδ
  filter_upwards [hW, hW2, hQ, hA] with n hW hW2 hQ hA
  intro w hl hh hc V hV
  constructor
  · intro e x he hx
    simp only [ProjectionWindow.observed, hh, hc]
    refine ⟨?_, (hW e (mem_range.mpr (by omega)) x (mem_range.mpr hx) V hV).le⟩
    unfold gradedHarmonic familyMass signatureMass
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  · intro e x f v he hx hf hv
    simp only [ProjectionWindow.observed, hh, hc]
    exact (hW2 e (mem_range.mpr (by omega)) x (mem_range.mpr hx)
      f (mem_range.mpr (by omega)) v (mem_range.mpr (by omega)) V hV).le
  · intro j s l hj hs hl'
    simp only [ProjectionWindow.observed, hl, hc]
    exact (hQ j (mem_range.mpr (by omega)) s (mem_range.mpr (by omega)) l (mem_range.mpr hl') V hV).le
  · intro j s l hj hs hl'
    simp only [ProjectionWindow.observed, hl, hc]
    exact (hA j (mem_range.mpr (by omega)) s (mem_range.mpr (by omega)) l (mem_range.mpr hl') V hV).le.trans
      (add_le_add_left (ht.major j s l hj hs hl') _)

end
end LegendreFloor.RedA

end PartProjectionLimit

section PartProjectionResidual

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {p : ProjectionData} {w : ProjectionWindow} {V C E F : Finset ℕ}

theorem recip_nonneg (D : Finset ℕ) : 0 ≤ recip D :=
  prod_nonneg fun _ _ => by positivity

theorem mass_nonneg (hw : w.Fits p) (D : Finset ℕ) : 0 ≤ w.refMass D :=
  mul_nonneg hw.scale.le (recip_nonneg D)

theorem mass_pos (hw : w.Fits p) (hV : V ⊆ w.low ∪ w.high) : 0 < w.refMass V := by
  apply mul_pos hw.scale
  exact prod_pos fun q hq => inv_pos.mpr (Nat.cast_pos.mpr (hw.marks q (hV hq)))

theorem grade_mono (w : ProjectionWindow) (h : C ⊆ E) : w.grade C ≤ w.grade E :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem vis_sub (hV : V ∈ w.visibleFamily p) : V ⊆ w.low ∪ w.high :=
  mem_powerset.mp (mem_filter.mp hV).1

theorem vis_grade (hV : V ∈ w.visibleFamily p) : w.grade V < p.K := (mem_filter.mp hV).2

theorem vis_coord (hw : w.Fits p) (hV : V ∈ w.visibleFamily p) (hi : (w.lo V).card ≤ p.N) :
    p.visible (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V)) := by
  obtain ⟨h₁,h₂⟩ := low_range hw (D := w.lo V) inter_subset_right
  obtain ⟨h₃,h₄⟩ := high_range hw (D := w.hi V) inter_subset_right
  exact ⟨hi,h₁,h₂,h₃,h₄, (split_grade hw (vis_sub hV)).symm.trans_lt (vis_grade hV)⟩

/-- Coordinates of an extension by a low set followed by a high set. -/
structure Coordinates (w : ProjectionWindow) (V C E : Finset ℕ) : Prop where
  sub : V ∪ C ∪ E ⊆ w.low ∪ w.high
  card : (V ∪ C ∪ E).card = V.card + C.card + E.card
  grade : w.grade (V ∪ C ∪ E) = w.grade V + w.grade C + w.grade E
  lowCard : (w.lo (V ∪ C ∪ E)).card = (w.lo V).card + C.card
  lowGrade : w.grade (w.lo (V ∪ C ∪ E)) = w.grade (w.lo V) + w.grade C
  highCard : (w.hi (V ∪ C ∪ E)).card = (w.hi V).card + E.card
  highGrade : w.grade (w.hi (V ∪ C ∪ E)) = w.grade (w.hi V) + w.grade E
  highDiff : w.hi ((V ∪ C ∪ E) \ V) = E
  mass : w.refMass (V ∪ C ∪ E) = w.refMass V * recip C * recip E

theorem coordinates (hw : w.Fits p) (hV : V ⊆ w.low ∪ w.high)
    (hC : C ⊆ w.low \ V) (hE : E ⊆ w.high \ V) : w.Coordinates V C E := by
  have hCl : C ⊆ w.low := hC.trans sdiff_subset
  have hEh : E ⊆ w.high := hE.trans sdiff_subset
  have hVC := disjoint_sdiff_self_right.mono_right hC
  have hVE := disjoint_sdiff_self_right.mono_right hE
  have hCE := hw.sep.mono hCl hEh
  have hVCE : Disjoint (V ∪ C) E := disjoint_union_left.mpr ⟨hVE,hCE⟩
  have hlC : Disjoint (w.lo V) C := hVC.mono_left inter_subset_left
  have hhE : Disjoint (w.hi V) E := hVE.mono_left inter_subset_left
  have hle : Disjoint E w.low := hw.sep.symm.mono_left hEh
  have hhc : Disjoint C w.high := hw.sep.mono_left hCl
  have hl : w.lo (V ∪ C ∪ E) = w.lo V ∪ C := by
    simp only [lo, union_inter_distrib_right, inter_eq_left.mpr hCl,
      disjoint_iff_inter_eq_empty.mp hle, union_empty]
  have hh : w.hi (V ∪ C ∪ E) = w.hi V ∪ E := by
    simp only [hi, union_inter_distrib_right, inter_eq_left.mpr hEh,
      disjoint_iff_inter_eq_empty.mp hhc, union_empty]
  refine ⟨union_subset (union_subset hV (hCl.trans subset_union_left)) (hEh.trans subset_union_right),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hVCE, card_union_of_disjoint hVC]
  · rw [ProjectionWindow.grade, gradeSum_union w.cost hVCE, gradeSum_union w.cost hVC]
    rfl
  · rw [hl, card_union_of_disjoint hlC]
  · rw [hl]; exact gradeSum_union w.cost hlC
  · rw [hh, card_union_of_disjoint hhE]
  · rw [hh]; exact gradeSum_union w.cost hhE
  · rw [hi, union_sdiff_distrib, union_sdiff_cancel_left hVC, sdiff_eq_left.mpr hVE.symm,
      union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hhc, inter_eq_left.mpr hEh, empty_union]
  · unfold refMass recip signatureMass
    rw [prod_union hVCE, prod_union hVC]
    ring

theorem high_pair_facts (hE : E ⊆ w.high \ V) (hF : F ⊆ (w.high \ V) \ E) :
    E ∪ F ⊆ w.high \ V ∧ (E ∪ F).card = E.card + F.card ∧
      w.grade (E ∪ F) = w.grade E + w.grade F ∧ recip (E ∪ F) = recip E * recip F := by
  have hdis := disjoint_sdiff_self_right.mono_right hF
  refine ⟨union_subset hE (hF.trans sdiff_subset), card_union_of_disjoint hdis,
    gradeSum_union w.cost hdis, ?_⟩
  exact prod_union hdis

theorem dir_abs {i h : ℕ} {d : ℝ} (hd : ProjectionData.direction i h d) : |d| = 1 := by
  rcases hd with rfl | ⟨_, rfl⟩ <;> norm_num

theorem selected_zero (w : ProjectionWindow) (p : ProjectionData) (V C E : Finset ℕ)
    (hk : ¬w.grade V + w.grade E < p.K) : w.selected p V C E = 0 := by
  simp [selected, hk]

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionResidual

section PartProjectionPilot

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {p : ProjectionData} {V C E : Finset ℕ}
variable {M : Finset ℕ → ℝ} {δ d : ℝ}

def pilotMajor (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ) (d : ℝ)
    (C E : Finset ℕ) : ℝ :=
  let D := V ∪ C ∪ E
  let u := w.pilotOf p D
  let z := w.selected p V C E
  w.refMass D * (z * d * (p.m D.card (w.grade D) * u) +
    |z| * p.r D.card (w.grade D) * |u|)

def pilotModel (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ) (d : ℝ) : ℝ :=
  ∑ C ∈ (w.low \ V).powerset, ∑ E ∈ (w.high \ V).powerset,
    w.pilotMajor p V d C E

private lemma pilot_algebra {q d c u b a m r k : ℝ}
    (hd : |d| = 1) (hu : |u| ≤ 1) (hq : |q| ≤ k) (hb : 0 ≤ b)
    (ha : |a-m| ≤ r) :
    d * (q * (u * c)) ≤ b * (q * d * (m * u) + |q| * r * |u|) + k * |c - b*a| := by
  have h₁ : q*d*u*(a-m) ≤ |q| * r * |u| := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_mul, hd, mul_one, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg q)) (abs_nonneg _)
  have h₂ : q*d*u*(c-b*a) ≤ k * |c-b*a| := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_mul, hd, mul_one]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg q) hu).trans hq)
      (abs_nonneg _)
  calc
    _ = b * (q*d*(m*u) + q*d*u*(a-m)) + q*d*u*(c-b*a) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hb) h₂

theorem pilot_compare (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (ha : w.Approx p V M δ) (hd : |d| = 1) (hC : C ⊆ w.low \ V) (hE : E ⊆ w.high \ V) :
    d * (w.selected p V C E * (w.pilotOf p (V ∪ C ∪ E) * w.pilotCount (V ∪ C ∪ E))) ≤
      w.pilotMajor p V d C E + 2^p.N * w.pilotError p V M (V ∪ C ∪ E) := by
  classical
  let D := V ∪ C ∪ E
  have hc := coordinates hw (vis_sub hV) hC hE
  by_cases hu : w.usePilot p V D
  · have h₁ := hu.1
    dsimp [D] at h₁
    rw [hc.lowCard] at h₁
    have hk : |w.selected p V C E| ≤ (2:ℝ)^p.N :=
      (selected_abs_le _ _ _ _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hM := ha.close D hc.sub (subset_union_left.trans subset_union_left) hu
    have hU : |w.pilotOf p D| ≤ 1 := pilot_cap hp _ _
    have he : w.pilotError p V M D = |w.pilotCount D - w.refMass D * M D| := by
      simp [pilotError, hu]
    rw [show w.pilotError p V M (V ∪ C ∪ E) = _ from he]
    exact pilot_algebra hd hU hk (mass_nonneg hw D) hM
  · have he : w.pilotError p V M D = 0 := by simp [pilotError, hu]
    rw [show w.pilotError p V M (V ∪ C ∪ E) = _ from he]
    by_cases hn : w.grade V + w.grade E < p.K
    · have hz : w.pilotOf p (V ∪ C ∪ E) = 0 := by
        unfold pilotOf ProjectionData.pilot
        refine ite_eq_right (fun h => hu ⟨h.1,h.2,?_⟩)
        dsimp [D]
        rwa [hc.highDiff]
      simp only [pilotMajor, hz, zero_mul, abs_zero, mul_zero, add_zero, le_refl]
    · simp [pilotMajor, selected_zero w p V C E hn]

theorem pilot_projection_le (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (ha : w.Approx p V M δ) (hd : |d| = 1) :
    d * mobiusProjection w.I w.σ (w.visibleFamily p) (fun m => w.pilotOf p (w.σ m)) V ≤
      w.pilotModel p V d + 2^p.N * (δ * w.refMass V) := by
  rw [projection_pilot hw.sep hw.sig (vis_sub hV)
    (fun _ hC _ hF => kernel_split hw.sep hV hC hF)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.pilot (by positivity)))
  unfold pilotModel extensionSum
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun C hC => sum_le_sum fun E hE =>
    pilot_compare hp hw hV ha hd (mem_powerset.mp hC) (mem_powerset.mp hE)

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionPilot

section PartProjectionReserve

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {p : ProjectionData} {V D : Finset ℕ}
variable {M : Finset ℕ → ℝ} {δ d : ℝ}

def targetReserve (w : ProjectionWindow) (p : ProjectionData) (D : Finset ℕ) : ℝ :=
  w.refMass D * p.L D.card (w.grade D)

def extraModel (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ) (d : ℝ) : ℝ :=
  d * w.extensionSum V (fun D =>
    projectionKernel (w.visibleFamily p) V D * (w.targetReserve p D * w.outerDelta p D))

theorem extra_compare (hp : p.Rules) (hw : w.Fits p) (hd : |d| = 1) (V : Finset ℕ)
    (hD : D ⊆ w.low ∪ w.high) :
    d * (projectionKernel (w.visibleFamily p) V D * (w.reserve D * w.outerDelta p D)) ≤
    d * (projectionKernel (w.visibleFamily p) V D * (w.targetReserve p D * w.outerDelta p D)) +
      2^p.T * 2 * w.reserveError p D := by
  classical
  by_cases hu : w.useReserve p D
  · have hcard := (card_le_grade hp hw hD).trans hu.2.1
    have hk := (kernel_abs_le w p V D).trans (pow_le_pow_right₀ (by norm_num) hcard)
    have he : w.reserveError p D = |w.reserve D - w.targetReserve p D| := by
      simp [reserveError, hu, targetReserve]
    rw [he, ← sub_le_iff_le_add']
    let q := projectionKernel (w.visibleFamily p) V D
    calc
      _ = d * q * w.outerDelta p D * (w.reserve D - w.targetReserve p D) := by dsimp [q]; ring
      _ ≤ _ := by
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul, abs_mul, hd, one_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hk (outerDelta_cap hp hw hD) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  · simp [outerDelta, hu, reserveError]

theorem extra_projection_le (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (ha : w.Approx p V M δ) (hd : |d| = 1) :
    d * mobiusProjection w.I w.σ (w.visibleFamily p) (fun m => w.ρ m * w.outerDelta p (w.σ m)) V ≤
      w.extraModel p V d + 2^p.T * 2 * (δ * w.refMass V) := by
  rw [projection_label hw.sep hw.sig (vis_sub hV)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.exactReserve (by positivity)))
  unfold extraModel
  simp only [extensionSum_eq_Icc hw.sep (vis_sub hV), mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun D hD => extra_compare hp hw hd V (mem_Icc.mp hD).2

theorem reserve_close (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (hi : (w.lo V).card ≤ p.N) (hne : V ≠ ∅) (ha : w.Approx p V M δ) :
    |w.reserve V - w.targetReserve p V| ≤ δ * w.refMass V := by
  classical
  have huse : w.useReserve p V :=
    ⟨hi, (vis_grade hV).le.trans hp.reserveCut, hne⟩
  have he : w.reserveError p V = |w.reserve V - w.targetReserve p V| := by
    simp [reserveError, huse, targetReserve]
  rw [← he]
  have h := ha.exactReserve
  rw [extensionSum_eq_Icc hw.sep (vis_sub hV)] at h
  refine le_trans (single_le_sum ?_ (mem_Icc.mpr ⟨Subset.rfl, vis_sub hV⟩)) h
  intro D _
  unfold reserveError
  split <;> positivity

theorem empty_reserve (hw : w.Fits p) : w.reserve ∅ = 0 := by
  unfold reserve labelReserve
  apply sum_eq_zero
  intro m hm
  by_contra h
  exact (hw.support m (mem_filter.mp hm).1 h).2.2 (mem_filter.mp hm).2

def diag (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ) (d : ℝ) : ℝ :=
  if V = ∅ then 0 else d * p.L V.card (w.grade V) * w.pilotOf p V

theorem diagonal_le (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (hi : (w.lo V).card ≤ p.N) (ha : w.Approx p V M δ) (hδ : 0 < δ) (hd : |d| = 1) :
    d * (w.reserve V * w.internal p V) ≤ -w.refMass V * w.diag p V d + δ * w.refMass V := by
  by_cases he : V = ∅
  · rw [he, empty_reserve hw]
    simpa [diag] using mul_nonneg hδ.le (mass_nonneg hw ∅)
  · have hc := reserve_close hp hw hV hi he ha
    have hu : |w.pilotOf p V| ≤ 1 := pilot_cap hp _ _
    rw [diag, ite_eq_right he, internal, ite_eq_left hV, ← sub_le_iff_le_add']
    calc
      _ = (-d) * w.pilotOf p V * (w.reserve V - w.targetReserve p V) := by
        unfold targetReserve
        ring
      _ ≤ _ := by
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul, abs_neg, hd, one_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hc

theorem projection_error (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (hi : (w.lo V).card ≤ p.N) (ha : w.Approx p V M δ) (hδ : 0 < δ) (hd : |d| = 1) :
    d * mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V ≤
      w.pilotModel p V d + w.extraModel p V d - w.refMass V * w.diag p V d +
        (2^p.N + 2^p.T * 2 + 1) * δ * w.refMass V := by
  have hint : ∀ D ∉ w.visibleFamily p, w.internal p D = 0 := fun _ hn => ite_eq_right hn
  unfold initialValue
  rw [mobiusProjection_adjust w.I w.σ (w.visibleFamily p) _ w.ρ (w.internal p)
    (visible_down w p) hint, projection_add w p V, mul_add, mul_add]
  have h₁ := pilot_projection_le hp hw hV ha hd
  have h₂ := extra_projection_le hp hw hV ha hd
  have h₃ := diagonal_le hp hw hV hi ha hδ hd
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionReserve

section PartProjectionFractions

open Finset

namespace LegendreFloor.RedA.ProjectionWindow
noncomputable section

/-- The cardinality of the exact label class among the retained rows. -/
def exactCount (w : ProjectionWindow) (D : Finset ℕ) : ℝ :=
  ((w.I.filter fun m => w.σ m = D).card : ℝ)

/-- Allocate each exact class a uniform fraction of its requested reserve. -/
def funded (w : ProjectionWindow) (p : ProjectionData) : ProjectionWindow := by
  classical
  exact { w with ρ := fun m =>
    if w.useReserve p (w.σ m) then
      (min 1 (w.targetReserve p (w.σ m) / w.exactCount (w.σ m)))
    else 0 }

theorem funded_reserve {w : ProjectionWindow} {p : ProjectionData} {D : Finset ℕ}
    (huse : w.useReserve p D) (ht : 0 ≤ w.targetReserve p D) :
    (w.funded p).reserve D = min (w.exactCount D) (w.targetReserve p D) := by
  classical
  let C := w.exactCount D
  let T := w.targetReserve p D
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hcalc : (w.funded p).reserve D = C * min 1 (T/C) := by
    unfold reserve labelReserve
    change (∑ m ∈ w.I.filter (fun m => w.σ m = D), (w.funded p).ρ m) = _
    calc
      _ = ∑ _m ∈ w.I.filter (fun m => w.σ m = D), min 1 (T/C) := by
        refine sum_congr rfl fun m hm => ?_
        simp [funded, (mem_filter.mp hm).2, huse, C, T]
      _ = _ := by simp [sum_const, nsmul_eq_mul, C, exactCount]
  rw [hcalc]
  change C * min 1 (T/C) = min C T
  rcases hC.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, min_eq_left ht]
  · by_cases hCT : C ≤ T
    · rw [min_eq_left hCT, min_eq_left ((one_le_div h0).mpr hCT), mul_one]
    · rw [min_eq_right (le_of_not_ge hCT), min_eq_right ((div_le_one h0).mpr (le_of_not_ge hCT)),
        mul_comm C, div_mul_cancel₀ _ h0.ne']

theorem funded_fits {w : ProjectionWindow} {p : ProjectionData} (hw : w.Fits p)
    (hT : ∀ D, w.useReserve p D → 0 ≤ w.targetReserve p D) :
    (w.funded p).Fits p := by
  refine ⟨hw.sep, hw.lowRange, hw.highRange, hw.marks, hw.sig, ?_, ?_, hw.scale⟩
  · intro m hm
    classical
    by_cases h : w.useReserve p (w.σ m)
    · simp only [funded, h, ite_true]
      exact ⟨le_min zero_le_one (div_nonneg (hT _ h) (Nat.cast_nonneg _)), min_le_left _ _⟩
    · simp [funded, h]
  · intro m hm hρ
    by_contra h
    change ¬ w.useReserve p (w.σ m) at h
    exact hρ (by simp [funded, h])

theorem funded_reserveError {w : ProjectionWindow} {p : ProjectionData} {D : Finset ℕ}
    (huse : w.useReserve p D) (ht : 0 ≤ w.targetReserve p D) :
    (w.funded p).reserveError p D = max 0 (w.targetReserve p D - w.exactCount D) := by
  have huse' : (w.funded p).useReserve p D := huse
  unfold reserveError
  rw [ite_eq_left huse']
  change |(w.funded p).reserve D - w.targetReserve p D| = _
  rw [funded_reserve huse ht, abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _))]
  by_cases h : w.exactCount D ≤ w.targetReserve p D
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · have h' := le_of_not_ge h
    rw [min_eq_right h', max_eq_left (sub_nonpos.mpr h')]
    ring

end
end LegendreFloor.RedA.ProjectionWindow

end PartProjectionFractions

section PartProjectionRows

open Finset

namespace LegendreFloor.RedA

noncomputable section

/-- The initial physical window, sieved at the first marked-prime cutoff. -/
def roughModelRows (n K b : ℕ) : Finset ℕ :=
  (modelWindow n).filter (fun m => m.Coprime (IwaniecLaborde.primorial ⌈X n ^ gradeLower K b⌉₊))

/-- Remove marked squares and the narrow band of divisors at the testing cutoff. -/
def eligibleRows (n K b : ℕ) : Finset ℕ :=
  (roughModelRows n K b \ omittedSquareRows (modelWindow n) (gradePool K n (Ico b K))) \ cutoffRows n

theorem roughModelRows_subset (n K b : ℕ) : roughModelRows n K b ⊆ modelWindow n :=
  Finset.filter_subset _ _

theorem eligibleRows_subset_rough (n K b : ℕ) : eligibleRows n K b ⊆ roughModelRows n K b :=
  Finset.sdiff_subset.trans Finset.sdiff_subset

theorem eligibleRows_subset (n K b : ℕ) : eligibleRows n K b ⊆ modelWindow n :=
  (eligibleRows_subset_rough n K b).trans (roughModelRows_subset n K b)

theorem roughModelRows_prime_size {n K b m q : ℕ} (hn : 2 ≤ n) (hm : m ∈ roughModelRows n K b)
    (hq : q.Prime) (hqm : q ∣ m) : gradeLower K b ≤ Sieve.size n q := by
  have hceil := (IwaniecLaborde.coprime_primorial_iff.mp (Finset.mem_filter.mp hm).2) q hq hqm
  have hle : X n ^ gradeLower K b ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  rw [Sieve.x_size hn hq.ne_zero] at hle
  exact (Real.rpow_le_rpow_left_iff (Sieve.x_gt hn)).mp hle

theorem eligibleRows_omitted {n K b m : ℕ} (hm : m ∈ roughModelRows n K b)
    (hmiss : m ∉ eligibleRows n K b) :
    m ∈ omittedSquareRows (modelWindow n) (gradePool K n (Ico b K)) ∪ cutoffRows n := by
  simp only [eligibleRows, Finset.mem_sdiff, Finset.mem_union] at hmiss ⊢
  tauto

/-- Retain the eligible rows outside all visible labels in the bad family.
The reserve fraction is assigned separately after taking the exact counts. -/
def physicalWindow (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) : ProjectionWindow :=
  let low := gradePool p.K n (Ico p.b p.A)
  let high := gradePool p.K n (Ico p.A p.K)
  let σ := markedSignature (low ∪ high)
  ⟨low, high, gradeCost p.K n,
    keptRows (eligibleRows n p.K p.b) σ
      (bad ∩ visibleLabels (low ∪ high) (gradeCost p.K n) p.K),
    σ, fun _ => 0, (n : ℝ) / Real.log n⟩

theorem physicalWindow_I (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) :
    (physicalWindow n p bad).I =
      keptRows (eligibleRows n p.K p.b) (physicalWindow n p bad).σ
        (bad ∩ (physicalWindow n p bad).visibleFamily p) := rfl

theorem physicalWindow_subset_eligible (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) :
    (physicalWindow n p bad).I ⊆ eligibleRows n p.K p.b := by
  rw [physicalWindow_I, keptRows]
  exact Finset.filter_subset _ _

theorem physicalWindow_subset (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) :
    (physicalWindow n p bad).I ⊆ modelWindow n :=
  (physicalWindow_subset_eligible n p bad).trans (eligibleRows_subset n p.K p.b)

theorem physicalWindow_fits {n : ℕ} (hn : 2 ≤ n) {p : ProjectionData}
    (hp : p.Rules) (bad : Finset (Finset ℕ)) : (physicalWindow n p bad).Fits p := by
  have hlow : Ico p.b p.A ⊆ Ico 1 p.K := fun i hi =>
    let h := Finset.mem_Ico.mp hi
    Finset.mem_Ico.mpr ⟨hp.positive.trans_le h.1, h.2.trans hp.split⟩
  have hhigh : Ico p.A p.K ⊆ Ico 1 p.K := fun i hi =>
    let h := Finset.mem_Ico.mp hi
    Finset.mem_Ico.mpr ⟨hp.positive.trans_le (hp.below.le.trans h.1), h.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gradePool_disjoint hlow hhigh hn (Ico_disjoint_Ico_consecutive _ _ _)
  · intro q hq
    change q ∈ gradePool p.K n (Ico p.b p.A) at hq
    exact Finset.mem_Ico.mp ((mem_gradePool_iff hlow hn).mp hq).1
  · intro q hq
    change q ∈ gradePool p.K n (Ico p.A p.K) at hq
    exact Finset.mem_Ico.mp ((mem_gradePool_iff hhigh hn).mp hq).1
  · intro q hq
    have hq' : q ∈ gradePool p.K n (Ico p.b p.K) := by
      rw [← gradePool_union n p.K p.A p.b hp.below.le hp.split.le]
      exact hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq'
    exact ((mem_gradeBand_iff hn).mp hi).1.pos
  · intro m _
    exact Finset.filter_subset _ _
  · intro m _
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num
  · intro m _ h
    exact (h rfl).elim
  · change 0 < (n : ℝ) / Real.log n
    have hn0 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (zero_lt_one.trans hn0) (Real.log_pos hn0)

theorem physicalWindow_visibleTests {n : ℕ} (hn : 3 ≤ n) {p : ProjectionData}
    (hp : p.Rules) (bad : Finset (Finset ℕ)) :
    VisibleTests (physicalWindow n p bad).I (physicalWindow n p bad).σ
      ((physicalWindow n p bad).visibleFamily p) (fun d => d ^ 5 ≤ (n + 1) ^ 2) := by
  refine visibleTests_window hn hp (physicalWindow_subset n p bad) rfl rfl rfl rfl ?_ ?_ ?_
  · intro m hm q hq hqm
    have hmem := eligibleRows_subset_rough n p.K p.b (physicalWindow_subset_eligible n p bad hm)
    exact roughModelRows_prime_size (by omega) hmem hq hqm
  · intro m hm hsq
    have hmem := physicalWindow_subset_eligible n p bad hm
    have he := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).2
    apply he
    rw [← gradePool_union n p.K p.A p.b hp.below.le hp.split.le]
    exact hsq
  · intro m hm
    exact (Finset.mem_sdiff.mp (physicalWindow_subset_eligible n p bad hm)).2

def fundedPhysicalWindow (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) : ProjectionWindow :=
  (physicalWindow n p bad).funded p

theorem fundedPhysicalWindow_I (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) :
    (fundedPhysicalWindow n p bad).I =
      keptRows (eligibleRows n p.K p.b) (fundedPhysicalWindow n p bad).σ
        (bad ∩ (fundedPhysicalWindow n p bad).visibleFamily p) := rfl

theorem fundedPhysicalWindow_subset (n : ℕ) (p : ProjectionData) (bad : Finset (Finset ℕ)) :
    (fundedPhysicalWindow n p bad).I ⊆ modelWindow n := physicalWindow_subset n p bad

theorem fundedPhysicalWindow_fits {n : ℕ} (hn : 2 ≤ n) {p : ProjectionData}
    (hp : p.Rules) (hreserve : ∀ j s, 0 ≤ p.L j s) (bad : Finset (Finset ℕ)) :
    (fundedPhysicalWindow n p bad).Fits p := by
  refine ProjectionWindow.funded_fits (physicalWindow_fits hn hp bad) ?_
  intro D _
  unfold ProjectionWindow.targetReserve
  exact mul_nonneg (by
    apply ProjectionWindow.mass_nonneg (physicalWindow_fits hn hp bad)) (hreserve _ _)

theorem fundedPhysicalWindow_visibleTests {n : ℕ} (hn : 3 ≤ n) {p : ProjectionData}
    (hp : p.Rules) (bad : Finset (Finset ℕ)) :
    VisibleTests (fundedPhysicalWindow n p bad).I (fundedPhysicalWindow n p bad).σ
      ((fundedPhysicalWindow n p bad).visibleFamily p) (fun d => d ^ 5 ≤ (n + 1) ^ 2) :=
  physicalWindow_visibleTests hn hp bad

end

end LegendreFloor.RedA

end PartProjectionRows

section PartProjectionBuckets

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

/-- Regroup subsets by cardinality and total cost within a finite rectangle. -/
theorem sum_by_grade (P : Finset ℕ) (cost : ℕ → ℕ) (J S : ℕ) (f : Finset ℕ → ℝ)
    (support : ∀ C ⊆ P, f C ≠ 0 → C.card < J ∧ gradeSum cost C < S) :
    (∑ C ∈ P.powerset, f C) =
      ∑ j ∈ range J, ∑ u ∈ range S, ∑ C ∈ gradeFamily P cost j u, f C := by
  have hh (j u : ℕ) : gradeFamily P cost j u =
      P.powerset.filter (fun C => C.card = j ∧ gradeSum cost C = u) := by
    ext C
    rw [mem_gradeFamily, Finset.mem_filter, mem_powerset]
    rfl
  simp only [hh, sum_filter]
  calc
    _ = ∑ C ∈ P.powerset, ∑ j ∈ range J, ∑ u ∈ range S,
          if C.card = j ∧ gradeSum cost C = u then f C else 0 := by
      refine sum_congr rfl fun C hC => ?_
      by_cases h : f C = 0
      · simp [h]
      have hc := support C (mem_powerset.mp hC) h
      rw [sum_eq_single_of_mem _ (mem_range.mpr hc.1)]
      · simp only [true_and, sum_ite_eq, mem_range, ite_eq_left hc.2]
      · intro j _ hj
        simp [Ne.symm hj]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)

theorem sum_by_two_grades (P Q : Finset ℕ) (cost : ℕ → ℕ) (J S H Y : ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ)
    (support : ∀ C ⊆ P, ∀ E ⊆ Q, f C E ≠ 0 →
      (C.card < J ∧ gradeSum cost C < S) ∧ (E.card < H ∧ gradeSum cost E < Y)) :
    (∑ C ∈ P.powerset, ∑ E ∈ Q.powerset, f C E) =
      ∑ j ∈ range J, ∑ u ∈ range S, ∑ e ∈ range H, ∑ x ∈ range Y,
        ∑ C ∈ gradeFamily P cost j u, ∑ E ∈ gradeFamily Q cost e x, f C E := by
  rw [sum_by_grade P cost J S (fun C => ∑ E ∈ Q.powerset, f C E) (by
    intro C hC hn
    obtain ⟨E,hE,he⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact (support C hC E (mem_powerset.mp hE) he).1)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
  calc
    _ = ∑ C ∈ gradeFamily P cost j u, ∑ e ∈ range H, ∑ x ∈ range Y,
          ∑ E ∈ gradeFamily Q cost e x, f C E := by
      refine sum_congr rfl fun C hC => sum_by_grade Q cost H Y (f C) ?_
      exact fun E hE he => (support C (mem_gradeFamily.mp hC).1 E hE he).2
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)

variable {w : ProjectionWindow} {p : ProjectionData} {V C E F : Finset ℕ}

theorem visible_selected_bounds (hp : p.Rules) (hw : w.Fits p)
    (hE : E ⊆ w.high \ V) (hne : w.selected p V C E ≠ 0) :
    E.card < 3 ∧ w.grade E < p.K - w.grade V := by
  have hk : w.grade V + w.grade E < p.K := by
    by_contra h
    exact hne (selected_zero _ _ _ _ _ h)
  have hh := (high_range hw (hE.trans sdiff_subset)).1
  have hc : E.card < 3 := by
    by_contra! h
    have e := Nat.mul_le_mul_right p.A h
    have := hp.triple
    omega
  exact ⟨hc, by omega⟩

theorem pilot_support (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (d : ℝ) (hC : C ⊆ w.low \ V) (hE : E ⊆ w.high \ V)
    (hne : w.pilotMajor p V d C E ≠ 0) :
    (C.card < p.N + 1 ∧ w.grade C < p.T + 1) ∧ (E.card < 3 ∧ w.grade E < p.K-w.grade V) := by
  have hc := coordinates hw (vis_sub hV) hC hE
  have hsel : w.selected p V C E ≠ 0 := fun h => hne (by simp [pilotMajor,h])
  have hu : w.pilotOf p (V ∪ C ∪ E) ≠ 0 := fun h => hne (by
    simp only [pilotMajor,h,abs_zero,mul_zero,add_zero])
  unfold pilotOf ProjectionData.pilot at hu
  have h₁ := of_not_not (fun he => hu (ite_eq_right he))
  rw [hc.lowCard, hc.lowGrade] at h₁
  have hR := hp.pilotCut
  exact ⟨⟨by omega,by omega⟩,visible_selected_bounds hp hw hE hsel⟩

theorem reference_symm (w : ProjectionWindow) (V : Finset ℕ) (d : ℝ)
    (p : ProjectionData) (hsub : V ⊆ w.low ∪ w.high) (hw : w.Fits p) :
    w.diag p V d = ProjectionMoments.diagonal p d
      (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V)) := by
  simp only [diag, ProjectionMoments.diagonal, ← split_card hw hsub, ← split_grade hw hsub,
    card_eq_zero, pilotOf]

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionBuckets

section PartProjectionPilotBuckets

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {p : ProjectionData} {V C E : Finset ℕ}

private lemma pilot_factor (P H : Finset (Finset ℕ)) (q : Finset ℕ → ℝ)
    (b z d m u r : ℝ) :
    (∑ C ∈ P, ∑ E ∈ H, b * recip C * recip E *
      (z * q C * d * (m*u) + |q C| * r * |u|)) =
    b * ((∑ E ∈ H, recip E) * (z * (∑ C ∈ P, recip C * q C) * d * (m*u) +
      (∑ C ∈ P, recip C * |q C|) * r * |u|)) := by
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private lemma pilot_factor_cell (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (d : ℝ) (j u e x : ℕ) (hx : x < p.K - w.grade V)
    (hC : C ∈ gradeFamily (w.low \ V) w.cost j u)
    (hE : E ∈ gradeFamily (w.high \ V) w.cost e x) :
    let v := p.pilot ((w.lo V).card+j) (w.grade (w.lo V)+u)
    let q := toggleKernel w.cost C (p.K-1-w.grade V-x)
    w.pilotMajor p V d C E =
      w.refMass V * recip C * recip E *
        ((-1:ℝ)^e * q * d * (p.m (V.card+j+e) (w.grade V+u+x) * v) +
          |q| * p.r (V.card+j+e) (w.grade V+u+x) * |v|) := by
  obtain ⟨hc,hj,hu⟩ := mem_gradeFamily.mp hC
  obtain ⟨he,hh,hx'⟩ := mem_gradeFamily.mp hE
  change w.grade C = u at hu
  change w.grade E = x at hx'
  have hs := coordinates hw (vis_sub hV) hc he
  have hvis : w.grade V + x < p.K := by omega
  simp only [pilotMajor, pilotOf, selected, hs.lowCard, hs.lowGrade, hs.card,
    hs.grade, hs.mass, hh, hx', hu, hj, hvis, ite_true, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]

theorem pilot_cell (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (d : ℝ) (j u e x : ℕ) (hx : x < p.K-w.grade V) :
    (∑ C ∈ gradeFamily (w.low \ V) w.cost j u, ∑ E ∈ gradeFamily (w.high \ V) w.cost e x,
      w.pilotMajor p V d C E) =
    w.refMass V * (w.observed V).pilotTerm p d
      (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V)) j u e x := by
  let v := p.pilot ((w.lo V).card+j) (w.grade (w.lo V)+u)
  let q := fun C => toggleKernel w.cost C (p.K-1-w.grade V-x)
  let P := gradeFamily (w.low \ V) w.cost j u
  let H := gradeFamily (w.high \ V) w.cost e x
  let m := p.m (V.card+j+e) (w.grade V+u+x)
  let r := p.r (V.card+j+e) (w.grade V+u+x)
  calc
    _ = ∑ C ∈ P, ∑ E ∈ H, w.refMass V * recip C * recip E *
        ((-1:ℝ)^e * q C * d * (m*v) + |q C| * r * |v|) :=
      sum_congr rfl fun _ hC => sum_congr rfl fun _ hE => pilot_factor_cell hw hV d j u e x hx hC hE
    _ = _ := by
      rw [pilot_factor, ProjectionMoments.pilotTerm]
      rw [← split_card hw (vis_sub hV), ← split_grade hw (vis_sub hV)]
      rfl

theorem pilot_buckets (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p) (d : ℝ) :
    w.pilotModel p V d =
      w.refMass V * (w.observed V).pilotSum p d
        (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V)) := by
  unfold pilotModel ProjectionMoments.pilotSum
  rw [← split_grade hw (vis_sub hV)]
  rw [sum_by_two_grades (w.low \ V) (w.high \ V) w.cost (p.N+1) (p.T+1) 3 (p.K-w.grade V)
    (w.pilotMajor p V d) (fun _ hC _ hE => pilot_support hp hw hV d hC hE)]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun e _ => sum_congr rfl fun x hx => ?_
  exact pilot_cell hw hV d j u e x (mem_range.mp hx)

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionPilotBuckets

section PartProjectionPairSupport

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {p : ProjectionData} {V C E F D : Finset ℕ}

/-- The exact reserve contribution with the selected and unselected high parts separated. -/
def extraItem (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ) (d : ℝ)
    (C E F : Finset ℕ) : ℝ :=
  let D := V ∪ C ∪ E ∪ F
  d * (w.selected p V C E * (w.targetReserve p D * w.outerDelta p D))

def extraMajor (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ) (d : ℝ)
    (C E : Finset ℕ) : ℝ :=
  ∑ F ∈ ((w.high \ V) \ E).powerset, w.extraItem p V d C E F

theorem extra_expansion (hw : w.Fits p) (hV : V ∈ w.visibleFamily p) (d : ℝ) :
    w.extraModel p V d =
      ∑ C ∈ (w.low \ V).powerset, ∑ E ∈ (w.high \ V).powerset,
        w.extraMajor p V d C E := by
  rw [extraModel, sum_expanded_kernel w p V (fun _ hC _ hF => kernel_split hw.sep hV hC hF)
    (fun D => w.targetReserve p D * w.outerDelta p D)]
  simp only [extraMajor, extraItem, mul_sum]

theorem extra_item_support (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (d : ℝ) (hC : C ⊆ w.low \ V) (hE : E ⊆ w.high \ V) (hF : F ⊆ (w.high \ V) \ E)
    (hne : w.extraItem p V d C E F ≠ 0) :
    ((C.card < p.N + 1 ∧ w.grade C < p.T + 1) ∧ (E.card < 3 ∧ w.grade E < p.K-w.grade V)) ∧
      (F.card < p.T / p.A + 1 ∧ w.grade F < p.T+1) := by
  classical
  have hsel : w.selected p V C E ≠ 0 := fun h => hne (by simp only [extraItem,h,zero_mul,mul_zero])
  have hu : w.outerDelta p (V ∪ C ∪ E ∪ F) ≠ 0 := fun h => hne (by simp only [extraItem,h,mul_zero])
  have huse : w.useReserve p (V ∪ C ∪ E ∪ F) := by
    by_contra h
    exact hu (by simp only [outerDelta,h,false_and,ite_false])
  obtain ⟨hEF,_,hgrade,_⟩ := high_pair_facts hE hF
  have hc := coordinates hw (vis_sub hV) hC hEF
  have hgc := hc.grade
  have hj := hc.lowCard
  rw [← union_assoc, hgrade] at hgc
  rw [← union_assoc] at hj
  have h₁ := huse.1
  have h₂ := huse.2.1
  have hf := (high_range hw (hF.trans (sdiff_subset.trans sdiff_subset))).1
  have hf' : F.card ≤ p.T / p.A :=
    (Nat.le_div_iff_mul_le (hp.positive.trans hp.below)).mpr (hf.trans (by omega))
  exact ⟨⟨⟨by omega,by omega⟩,visible_selected_bounds hp hw hE hsel⟩,by omega,by omega⟩

theorem extra_support (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (d : ℝ) (hC : C ⊆ w.low \ V) (hE : E ⊆ w.high \ V)
    (hne : w.extraMajor p V d C E ≠ 0) :
    (C.card < p.N + 1 ∧ w.grade C < p.T + 1) ∧ (E.card < 3 ∧ w.grade E < p.K-w.grade V) := by
  obtain ⟨F,hF,h⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact (extra_item_support hp hw hV d hC hE (mem_powerset.mp hF) h).1

/-- The nominal exact reserve is the analytic label mass times its table entry. -/
theorem reserve_times_outerDelta (hp : p.Rules) (hw : w.Fits p) (hD : D ⊆ w.low ∪ w.high) :
    w.targetReserve p D * w.outerDelta p D = w.refMass D *
      p.correction (w.lo D).card (w.grade (w.lo D)) (w.hi D).card (w.grade (w.hi D)) := by
  classical
  have hpos := (hp.positive.trans hp.below).trans hp.split
  have he : w.useReserve p D ∧ p.K ≤ w.grade D ↔
      (w.lo D).card ≤ p.N ∧ p.K ≤ w.grade D ∧ w.grade D ≤ p.T := by
    refine ⟨fun h => ⟨h.1.1,h.2,h.1.2.1⟩, fun h => ⟨⟨h.1,h.2.2,?_⟩, h.2.1⟩⟩
    rintro rfl
    have hz : w.grade ∅ = 0 := gradeSum_empty _
    omega
  simp only [targetReserve, outerDelta, ProjectionData.correction, ← split_card hw hD,
    ← split_grade hw hD, he, pilotOf]
  split <;> ring

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionPairSupport

section PartProjectionPairBuckets

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {p : ProjectionData} {V C E F : Finset ℕ}

private lemma extra_factor_cell (hp : p.Rules) (hw : w.Fits p)
    (hV : V ∈ w.visibleFamily p) (d : ℝ) (j u e x f v : ℕ)
    (hx : x < p.K - w.grade V)
    (hC : C ∈ gradeFamily (w.low \ V) w.cost j u)
    (hE : E ∈ gradeFamily (w.high \ V) w.cost e x)
    (hF : F ∈ gradeFamily ((w.high \ V) \ E) w.cost f v) :
    w.extraItem p V d C E F =
      d * (((-1:ℝ)^e * toggleKernel w.cost C (p.K-1-w.grade V-x)) *
        (w.refMass V * recip C * (recip E * recip F) *
          p.correction ((w.lo V).card+j) (w.grade (w.lo V)+u) ((w.hi V).card+e+f)
            (w.grade (w.hi V)+x+v))) := by
  obtain ⟨hc,hj,hu⟩ := mem_gradeFamily.mp hC
  obtain ⟨he,hh,hx'⟩ := mem_gradeFamily.mp hE
  obtain ⟨hf,hf',hv⟩ := mem_gradeFamily.mp hF
  change w.grade C = u at hu
  change w.grade E = x at hx'
  change w.grade F = v at hv
  obtain ⟨hEF,hcard,hgrade,hprod⟩ := high_pair_facts he hf
  have hs := coordinates hw (vis_sub hV) hc hEF
  have hvis : w.grade V + x < p.K := by omega
  simp only [extraItem, selected, hh, hx', hvis, ite_true, union_assoc (V ∪ C) E F,
    reserve_times_outerDelta hp hw hs.sub, hs.mass, hs.lowCard, hs.lowGrade, hs.highCard, hs.highGrade,
    hcard, hgrade, hprod, hj, hu, hf', hv, add_assoc]

private lemma extra_factor (P H : Finset (Finset ℕ)) (G : Finset ℕ → Finset (Finset ℕ))
    (q : Finset ℕ → ℝ) (b z d c : ℝ) :
    (∑ C ∈ P, ∑ E ∈ H, ∑ F ∈ G E,
      d * (z * q C * (b * recip C * (recip E * recip F) * c))) =
    b * (z * (∑ C ∈ P, recip C * q C) * d *
      ((∑ E ∈ H, recip E * ∑ F ∈ G E, recip F) * c)) := by
  calc
    _ = ∑ C ∈ P, b * (z * (recip C * q C) * d *
          ((∑ E ∈ H, recip E * ∑ F ∈ G E, recip F) * c)) := by
      refine sum_congr rfl fun C _ => ?_
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun E _ => sum_congr rfl fun F _ => ?_
      ring
    _ = _ := by
      conv_lhs =>
        rw [← mul_sum, ← sum_mul, ← sum_mul, ← mul_sum]

theorem extra_pair_cell (hp : p.Rules) (hw : w.Fits p)
    (hV : V ∈ w.visibleFamily p) (d : ℝ) (j u e x f v : ℕ)
    (hx : x < p.K - w.grade V) :
    (∑ C ∈ gradeFamily (w.low \ V) w.cost j u, ∑ E ∈ gradeFamily (w.high \ V) w.cost e x,
       ∑ F ∈ gradeFamily ((w.high \ V) \ E) w.cost f v, w.extraItem p V d C E F) =
    w.refMass V * ((-1:ℝ)^e * (w.observed V).Q j u (p.K-1-w.grade V-x) * d *
      ((w.observed V).W2 e x f v *
        p.correction ((w.lo V).card+j) (w.grade (w.lo V)+u) ((w.hi V).card+e+f)
            (w.grade (w.hi V)+x+v))) := by
  let q := fun C => toggleKernel w.cost C (p.K-1-w.grade V-x)
  let P := gradeFamily (w.low \ V) w.cost j u
  let H := gradeFamily (w.high \ V) w.cost e x
  let G := fun E => gradeFamily ((w.high \ V) \ E) w.cost f v
  let c := p.correction ((w.lo V).card+j) (w.grade (w.lo V)+u) ((w.hi V).card+e+f)
            (w.grade (w.hi V)+x+v)
  calc
    _ = ∑ C ∈ P, ∑ E ∈ H, ∑ F ∈ G E,
      d * ((-1:ℝ)^e * q C * (w.refMass V * recip C * (recip E * recip F) * c)) :=
        sum_congr rfl fun _ hC => sum_congr rfl fun _ hE => sum_congr rfl fun _ hF =>
          extra_factor_cell hp hw hV d j u e x f v hx hC hE hF
    _ = _ := extra_factor P H G q (w.refMass V) ((-1:ℝ)^e) d c

private lemma commute_four (P H : Finset (Finset ℕ)) (J S : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℕ → ℕ → ℝ) :
    (∑ C ∈ P, ∑ E ∈ H, ∑ j ∈ J, ∑ s ∈ S, f C E j s) =
      ∑ j ∈ J, ∑ s ∈ S, ∑ C ∈ P, ∑ E ∈ H, f C E j s := by
  have swap (C : Finset ℕ) :
      (∑ E ∈ H, ∑ j ∈ J, ∑ s ∈ S, f C E j s) =
      ∑ j ∈ J, ∑ s ∈ S, ∑ E ∈ H, f C E j s := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_congr rfl (fun C _ => swap C), sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem extra_cell (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (d : ℝ) (j u e x : ℕ) (hx : x < p.K-w.grade V) :
    (∑ C ∈ gradeFamily (w.low \ V) w.cost j u, ∑ E ∈ gradeFamily (w.high \ V) w.cost e x,
      w.extraMajor p V d C E) =
    w.refMass V * (w.observed V).extraTerm p d
      (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V)) j u e x := by
  let P := gradeFamily (w.low \ V) w.cost j u
  let H := gradeFamily (w.high \ V) w.cost e x
  let g := fun C E f v => ∑ F ∈ gradeFamily ((w.high \ V) \ E) w.cost f v,
    w.extraItem p V d C E F
  calc
    _ = ∑ C ∈ P, ∑ E ∈ H, ∑ f ∈ range (p.T/p.A+1), ∑ v ∈ range (p.T+1), g C E f v := by
      refine sum_congr rfl fun C hC => sum_congr rfl fun E hE =>
        sum_by_grade _ _ _ _ (w.extraItem p V d C E) ?_
      exact fun _ hF hn => (extra_item_support hp hw hV d
        (mem_gradeFamily.mp hC).1 (mem_gradeFamily.mp hE).1 hF hn).2
    _ = _ := by
      rw [commute_four, ProjectionMoments.extraTerm]
      simp only [mul_sum, ← split_grade hw (vis_sub hV)]
      exact sum_congr rfl fun f _ => sum_congr rfl fun v _ =>
        extra_pair_cell hp hw hV d j u e x f v hx

theorem extra_buckets (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p) (d : ℝ) :
    w.extraModel p V d =
      w.refMass V * (w.observed V).extraSum p d
        (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V)) := by
  rw [extra_expansion hw hV d, ProjectionMoments.extraSum, ← split_grade hw (vis_sub hV)]
  rw [sum_by_two_grades (w.low \ V) (w.high \ V) w.cost (p.N+1) (p.T+1) 3 (p.K-w.grade V)
    (w.extraMajor p V d) (fun _ hC _ hE => extra_support hp hw hV d hC hE)]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun e _ => sum_congr rfl fun x hx => ?_
  exact extra_cell hp hw hV d j u e x (mem_range.mp hx)

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionPairBuckets

section PartProjectionContinuity

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA
noncomputable section

private def ideal (p : ProjectionData) : ProjectionMoments :=
  ⟨p.W, fun e x f v => p.W e x * p.W f v, p.Q, p.AbsQ⟩

private theorem ideal_total (p : ProjectionData) (d : ℝ) (i s h y : ℕ) :
    (ideal p).total p d i s h y = p.row d i s h y := by
  unfold ProjectionMoments.total ProjectionMoments.pilotSum ProjectionMoments.extraSum
    ProjectionMoments.diagonal ProjectionData.row
  congr 1
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun e _ => sum_congr rfl fun x _ => ?_
  unfold ProjectionMoments.pilotTerm ProjectionMoments.extraTerm ProjectionData.projectedTerm
    ProjectionData.extra ideal
  dsimp
  have hfactor :
      (∑ f ∈ range (p.T / p.A + 1), ∑ v ∈ range (p.T + 1),
        p.W e x * p.W f v * p.correction (i + j) (s + u) (h + e + f) (y + x + v)) =
      p.W e x * ∑ f ∈ range (p.T / p.A + 1), ∑ v ∈ range (p.T + 1),
        p.W f v * p.correction (i + j) (s + u) (h + e + f) (y + x + v) := by
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [hfactor]
  ring

private theorem upper_pilotTerm {p : ProjectionData} (hp : p.Rules) {a : ProjectionMoments} {δ : ℝ}
    (ha : a.Close p δ) (d : ℝ) (i s h y j u e x : ℕ)
    (hj : j ≤ p.N) (hu : u ≤ p.T) (he : e ≤ 2) (hx : x < p.K - (s+y)) :
    a.pilotTerm p d i s h y j u e x ≤
      ({ a with AbsQ := fun j u l => p.AbsQ j u l + δ } : ProjectionMoments).pilotTerm
        p d i s h y j u e x := by
  have hl : p.K-1-(s+y)-x < p.K := by omega
  have hxK : x < p.K := hx.trans_le (Nat.sub_le _ _)
  have hw := (ha.high e x he hxK).1
  have hA := ha.major j u (p.K-1-(s+y)-x) hj hu hl
  unfold ProjectionMoments.pilotTerm
  dsimp
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (hp.radius _ _)) (abs_nonneg _)) _) hw

private theorem upper_total {p : ProjectionData} (hp : p.Rules) {a : ProjectionMoments} {δ : ℝ}
    (ha : a.Close p δ) (d : ℝ) (i s h y : ℕ) :
    a.total p d i s h y ≤ ({ a with AbsQ := fun j u l => p.AbsQ j u l + δ } : ProjectionMoments).total
      p d i s h y := by
  let b : ProjectionMoments := { a with AbsQ := fun j u l => p.AbsQ j u l + δ }
  have hExtra : b.extraSum p d i s h y = a.extraSum p d i s h y := rfl
  have hpSum : a.pilotSum p d i s h y ≤ b.pilotSum p d i s h y := by
    unfold ProjectionMoments.pilotSum
    refine sum_le_sum fun j hj => sum_le_sum fun u hu => sum_le_sum fun e he => sum_le_sum fun x hx => ?_
    exact upper_pilotTerm hp ha d i s h y j u e x
      (by have := mem_range.mp hj; omega) (by have := mem_range.mp hu; omega)
      (by have := mem_range.mp he; omega) (mem_range.mp hx)
  change a.total p d i s h y ≤ b.total p d i s h y
  unfold ProjectionMoments.total
  rw [hExtra]
  exact sub_le_sub_right (add_le_add_left hpSum _) _

private theorem tendsto_of_abs_sub {f δ : ℕ → ℝ} {b : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hf : ∀ n, |f n - b| ≤ δ n) :
    Tendsto f atTop (𝓝 b) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hδ
  intro n
  rw [Real.dist_eq]
  exact hf n

private theorem tendsto_upper_total (p : ProjectionData) (a : ℕ → ProjectionMoments) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (ha : ∀ n, (a n).Close p (δ n))
    (d : ℝ) (i s h y : ℕ) :
    Tendsto (fun n => ({ a n with AbsQ := fun j u l => p.AbsQ j u l + δ n } : ProjectionMoments).total
      p d i s h y) atTop (𝓝 (p.row d i s h y)) := by
  rw [← ideal_total]
  unfold ProjectionMoments.total
  refine (Tendsto.add ?_ ?_).sub tendsto_const_nhds
  · unfold ProjectionMoments.pilotSum
    refine tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun u hu =>
      tendsto_finsetSum _ fun e he => tendsto_finsetSum _ fun x hx => ?_
    let l := p.K-1-(s+y)-x
    have hl : l < p.K := by dsimp [l]; have := mem_range.mp hx; omega
    have hW : Tendsto (fun n => (a n).W e x) atTop (𝓝 (p.W e x)) :=
      tendsto_of_abs_sub hδ fun n =>
        ((ha n).high e x (by have := mem_range.mp he; omega)
          ((mem_range.mp hx).trans_le (Nat.sub_le _ _))).2
    have hQ : Tendsto (fun n => (a n).Q j u l) atTop (𝓝 (p.Q j u l)) :=
      tendsto_of_abs_sub hδ fun n => (ha n).signed j u l
        (by have := mem_range.mp hj; omega) (by have := mem_range.mp hu; omega) hl
    have hA : Tendsto (fun n => p.AbsQ j u l + δ n) atTop (𝓝 (p.AbsQ j u l)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ
    unfold ProjectionMoments.pilotTerm ideal
    dsimp
    exact hW.mul (((((tendsto_const_nhds.mul hQ).mul tendsto_const_nhds).mul
      tendsto_const_nhds)).add ((hA.mul tendsto_const_nhds).mul tendsto_const_nhds))
  · unfold ProjectionMoments.extraSum
    refine tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun u hu =>
      tendsto_finsetSum _ fun e he => tendsto_finsetSum _ fun x hx => ?_
    let l := p.K-1-(s+y)-x
    have hl : l < p.K := by dsimp [l]; have := mem_range.mp hx; omega
    have hQ : Tendsto (fun n => (a n).Q j u l) atTop (𝓝 (p.Q j u l)) :=
      tendsto_of_abs_sub hδ fun n => (ha n).signed j u l
        (by have := mem_range.mp hj; omega) (by have := mem_range.mp hu; omega) hl
    unfold ProjectionMoments.extraTerm ideal
    dsimp
    refine ((tendsto_const_nhds.mul hQ).mul tendsto_const_nhds).mul ?_
    refine tendsto_finsetSum _ fun f hf => tendsto_finsetSum _ fun v hv => ?_
    have hP : Tendsto (fun n => (a n).W2 e x f v) atTop (𝓝 (p.W e x * p.W f v)) :=
      tendsto_of_abs_sub hδ fun n => (ha n).pairs e x f v (by have := mem_range.mp he; omega)
        ((mem_range.mp hx).trans_le (Nat.sub_le _ _)) (by have := mem_range.mp hf; omega)
        (by have := mem_range.mp hv; omega)
    exact hP.mul tendsto_const_nhds

private def tolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

private theorem margin_row {p : ProjectionData} (hp : p.Rules) (C d : ℝ) (i s h y : ℕ)
    (hrow : p.row d i s h y < p.limit i s h y) :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ a : ProjectionMoments, a.Close p (tolerance n) →
      a.total p d i s h y + C*tolerance n < p.limit i s h y := by
  let P (n : ℕ) : Prop := ∀ a : ProjectionMoments, a.Close p (tolerance n) →
    a.total p d i s h y + C*tolerance n < p.limit i s h y
  change ∀ᶠ n in (atTop : Filter ℕ), P n
  by_contra hnot
  have hbad : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ ¬ P k := by
    intro n
    by_contra hn
    apply hnot
    refine eventually_atTop.mpr ⟨n, fun k hk => ?_⟩
    by_contra hk'
    exact hn ⟨k, hk, hk'⟩
  choose k hk hkn using hbad
  have hdecode (n : ℕ) : ∃ a : ProjectionMoments, a.Close p (tolerance (k n)) ∧
      p.limit i s h y ≤ a.total p d i s h y + C*tolerance (k n) := by
    have hh := hkn n
    unfold P at hh
    push Not at hh
    exact hh
  choose a ha hfail using hdecode
  have hkt : Tendsto k atTop atTop := tendsto_atTop.mpr fun M =>
    (eventually_ge_atTop M).mono fun n hn => hn.trans (hk n)
  have hδ : Tendsto (fun n => tolerance (k n)) atTop (𝓝 0) :=
    (show Tendsto tolerance atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).comp hkt
  have ht := tendsto_upper_total p a (fun n => tolerance (k n)) hδ ha d i s h y
  have ht' := ht.add (tendsto_const_nhds (x := C) |>.mul hδ)
  rw [mul_zero, add_zero] at ht'
  have hge : ∀ᶠ n in atTop, p.limit i s h y ≤
      ({ a n with AbsQ := fun j u l => p.AbsQ j u l + tolerance (k n) } : ProjectionMoments).total
        p d i s h y + C*tolerance (k n) := Eventually.of_forall fun n =>
    (hfail n).trans (add_le_add_left (upper_total hp (ha n) d i s h y) _)
  have hle : p.limit i s h y ≤ p.row d i s h y := ge_of_tendsto ht' hge
  exact hrow.not_ge hle

/-- A strict finite system of projection inequalities persists for nearby moment data. -/
theorem projection_margin {p : ProjectionData} (hp : p.Rules) (hLP : ProjectionLP p) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ProjectionMoments, a.Close p δ →
      ∀ i s h y, p.visible i s h y → ∀ d, ProjectionData.direction i h d →
        a.total p d i s h y + C*δ < p.limit i s h y := by
  let indices := Fin (p.N+1) × Fin p.K × Fin p.K × Fin p.K × Bool
  let dir (e : Bool) : ℝ := if e then 1 else -1
  have hall : ∀ᶠ n in (atTop : Filter ℕ), ∀ v : indices,
      p.visible v.1 v.2.1 v.2.2.1 v.2.2.2.1 →
      ProjectionData.direction v.1 v.2.2.1 (dir v.2.2.2.2) →
      ∀ a : ProjectionMoments, a.Close p (tolerance n) →
        a.total p (dir v.2.2.2.2) v.1 v.2.1 v.2.2.1 v.2.2.2.1 + C*tolerance n <
          p.limit v.1 v.2.1 v.2.2.1 v.2.2.2.1 := by
    apply eventually_all.mpr
    intro v
    by_cases hv : p.visible v.1 v.2.1 v.2.2.1 v.2.2.2.1
    · by_cases hd : ProjectionData.direction v.1 v.2.2.1 (dir v.2.2.2.2)
      · exact (margin_row hp C _ _ _ _ _ (hLP _ _ _ _ hv _ hd)).mono fun _ he _ _ => he
      · exact Eventually.of_forall fun _ _ h => (hd h).elim
    · exact Eventually.of_forall fun _ h => (hv h).elim
  obtain ⟨n, hn⟩ := eventually_atTop.mp hall
  refine ⟨tolerance n, tolerance_pos n, fun a ha i s h y hv d hd => ?_⟩
  have hi : i < p.N+1 := Nat.lt_succ_of_le hv.1
  have hs : s < p.K := by have := hv.2.2.2.2.2; omega
  have hy : y < p.K := by have := hv.2.2.2.2.2; omega
  have hh : h < p.K := by
    have hA : 1 ≤ p.A := (hp.positive.trans hp.below)
    have hmul : h ≤ h*p.A := by simpa using Nat.mul_le_mul_left h hA
    exact (hmul.trans hv.2.2.2.1).trans_lt hy
  have he : ∃ e : Bool, dir e = d := by
    rcases hd with rfl | ⟨_, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨e, rfl⟩ := he
  exact hn n le_rfl (⟨i, hi⟩, ⟨s, hs⟩, ⟨h, hh⟩, ⟨y, hy⟩, e) hv hd a ha

end
end LegendreFloor.RedA

end PartProjectionContinuity

section PartProjectionBalance

open Finset Filter

namespace LegendreFloor.RedA

noncomputable section

namespace ProjectionWindow

variable {w : ProjectionWindow} {p : ProjectionData} {V : Finset ℕ}
variable {M : Finset ℕ → ℝ} {δ d : ℝ}

/-- The reserve tolerance is included once more to compare with the actual reserve. -/
def lossFactor (p : ProjectionData) : ℝ := 2^p.N + 2^p.T * 2 + 2

theorem directed_projection (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (hi : (w.lo V).card ≤ p.N) (ha : w.Approx p V M δ) (hδ : 0 < δ)
    (hd : ProjectionData.direction (w.lo V).card (w.hi V).card d)
    (hpass : (w.observed V).total p d (w.lo V).card (w.grade (w.lo V))
        (w.hi V).card (w.grade (w.hi V)) + lossFactor p * δ <
      p.limit (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V))) :
    d * mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V +
        δ * w.refMass V <
      w.refMass V * (if V = ∅ then -2 * p.P else p.L V.card (w.grade V)) := by
  have hb := projection_error hp hw hV hi ha hδ (dir_abs hd)
  rw [pilot_buckets hp hw hV d, extra_buckets hp hw hV d,
    reference_symm w V d p (vis_sub hV) hw] at hb
  have hm := mul_lt_mul_of_pos_left hpass (mass_pos hw (vis_sub hV))
  simp only [ProjectionData.limit, ← split_card hw (vis_sub hV), ← split_grade hw (vis_sub hV),
    card_eq_zero] at hm
  refine lt_of_le_of_lt (add_le_add hb le_rfl) ?_
  refine lt_of_eq_of_lt ?_ hm
  unfold ProjectionMoments.total lossFactor
  ring

theorem projection_feasible (hp : p.Rules) (hw : w.Fits p) (hV : V ∈ w.visibleFamily p)
    (hi : (w.lo V).card ≤ p.N) (ha : w.Approx p V M δ) (hδ : 0 < δ)
    (hpass : ∀ d, ProjectionData.direction (w.lo V).card (w.hi V).card d →
      (w.observed V).total p d (w.lo V).card (w.grade (w.lo V))
        (w.hi V).card (w.grade (w.hi V)) + lossFactor p * δ <
      p.limit (w.lo V).card (w.grade (w.lo V)) (w.hi V).card (w.grade (w.hi V))) :
    if V = ∅ then 2*p.P*w.B < mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V
    else |mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V| ≤ w.reserve V := by
  have hneg := directed_projection hp hw hV hi ha hδ (Or.inl rfl) (hpass (-1) (Or.inl rfl))
  by_cases h : V = ∅
  · rw [ite_eq_left h]
    have hmass : w.refMass V = w.B := by simp [refMass,h,signatureMass]
    rw [hmass, ite_eq_left h] at hneg
    linarith only [hneg, mul_pos hδ hw.scale]
  · rw [ite_eq_right h]
    have hcard : 0 < (w.lo V).card + (w.hi V).card := by
      rw [← split_card hw (vis_sub hV)]
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hd : ProjectionData.direction (w.lo V).card (w.hi V).card 1 :=
      Or.inr ⟨hcard,rfl⟩
    have hpos := directed_projection hp hw hV hi ha hδ hd (hpass 1 hd)
    rw [ite_eq_right h] at hneg hpos
    have hres := (abs_le.mp (reserve_close hp hw hV hi h ha)).1
    unfold targetReserve at hres
    exact abs_le.mpr ⟨by linarith only [hres,hneg],by linarith only [hres,hpos]⟩

end ProjectionWindow

open ProjectionWindow

/-- A finite directed certificate and the two local approximation estimates give a
bounded correction, zero nonempty visible moments and a strict total mass surplus. -/
theorem balance_of_projectionLP {p : ProjectionData} (hp : p.Rules)
    (ht : p.KernelTables) (hLP : ProjectionLP p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ProjectionWindow, w.Fits p →
      w.low = gradePool p.K n (Ico p.b p.A) →
      w.high = gradePool p.K n (Ico p.A p.K) →
      w.cost = gradeCost p.K n →
      (∀ V ∈ w.visibleFamily p, (w.lo V).card ≤ p.N → (V = ∅ ∨ ∃ m ∈ w.I, V ⊆ w.σ m) →
        ∃ M, w.Approx p V M δ) →
      ∃ g : ℕ → ℝ, (∀ m ∈ w.I, |g m| ≤ 1) ∧
        (∀ m ∈ w.I, w.σ m = ∅ → g m = 1) ∧
        (∀ V ∈ w.visibleFamily p, V ≠ ∅ → projectionMoment w.I w.σ g V = 0) ∧
        2*p.P*w.B < ∑ m ∈ w.I, g m := by
  obtain ⟨δ,hδ,hm⟩ := projection_margin hp hLP (lossFactor p)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [observed_close hp ht hδ] with n hn w hw hlo hhi hcost ha
  refine balance_window hp hw (fun V hV hi hactive => ?_)
  have hcard := (card_le_grade hp hw (vis_sub hV)).trans (vis_grade hV).le
  have hc := hn w hlo hhi hcost V hcard
  obtain ⟨M,hM⟩ := ha V hV hi hactive
  exact projection_feasible hp hw hV hi hM hδ (hm _ hc _ _ _ _ (vis_coord hw hV hi))

end

end LegendreFloor.RedA

end PartProjectionBalance

section PartProjectionRaw

open Finset IwaniecLaborde

namespace LegendreFloor.RedA
noncomputable section

/-- The quotient sieve count before deleting any rows. -/
def rawQuotientRows (n : ℕ) (a : ℝ) (D : Finset ℕ) : Finset ℕ :=
  (modelWindow n).filter fun m =>
    labelProd D ∣ m ∧ (m / labelProd D).Coprime (IwaniecLaborde.primorial ⌈X n ^ a⌉₊)

theorem normalizedQuotientCount_eq_raw (n : ℕ) (a : ℝ) (D : Finset ℕ) :
    normalizedQuotientCount n a (labelProd D) =
      L n * ((rawQuotientRows n a D).card : ℝ) / (2*(n : ℝ)) := rfl

theorem rawQuotientRows_subset_matching {n : ℕ} {a : ℝ} {marked D : Finset ℕ}
    (hD : D ⊆ marked) (hprime : ∀ p ∈ marked, p.Prime) :
    rawQuotientRows n a D ⊆ matchingRows (modelWindow n) (markedSignature marked) D := by
  intro m hm
  obtain ⟨hmI, hmD, _⟩ := mem_filter.mp hm
  have hm₀ : m ≠ 0 := by have := (mem_Ioc.mp hmI).1; omega
  have hD' := (labelProd_dvd_iff (fun q hq => hprime q (hD hq)) hm₀).mp hmD
  refine mem_filter.mpr ⟨hmI, ?_⟩
  exact fun p hp => mem_filter.mpr ⟨hD hp, Nat.dvd_of_mem_primeFactors (hD' hp)⟩

/-- A sieved quotient and its marked factor product are both free of primes
below the first cutoff. -/
theorem rawQuotientRows_coprime {n z₀ : ℕ} {a : ℝ} {D : Finset ℕ}
    (hz : z₀ ≤ ⌈X n ^ a⌉₊) (hD : ∀ q ∈ D, q.Prime ∧ z₀ ≤ q)
    {m : ℕ} (hm : m ∈ rawQuotientRows n a D) :
    m.Coprime (IwaniecLaborde.primorial z₀) := by
  obtain ⟨_, hmD, hrough⟩ := mem_filter.mp hm
  have hprime : ∀ q ∈ D, q.Prime := fun q hq => (hD q hq).1
  have hpos := labelProd_pos hprime
  refine coprime_primorial_iff.mpr fun q hq hqm => ?_
  rw [← Nat.div_mul_cancel hmD] at hqm
  rcases hq.dvd_mul.mp hqm with hqQ | hqD
  · exact hz.trans (coprime_primorial_iff.mp hrough q hq hqQ)
  · have hqmem := hq.mem_primeFactors hqD hpos.ne'
    rw [labelProd_primeFactors hprime] at hqmem
    exact (hD q hqmem).2

/-- Away from rows containing a square of a marked prime, the quotient test
fixes exactly the part of the label below its cutoff. -/
theorem rawQuotientRows_iff_signature {n z₀ : ℕ} {a : ℝ} {before marked D : Finset ℕ}
    (hD : D ⊆ marked) (hprime : ∀ q ∈ marked, q.Prime)
    (hbefore : before ⊆ marked)
    (hbelow : ∀ q ∈ before, q < ⌈X n ^ a⌉₊)
    (hcover : ∀ q, q.Prime → z₀ ≤ q → q < ⌈X n ^ a⌉₊ → q ∈ before)
    {m : ℕ} (hm : m ∈ modelWindow n) (hrough : m.Coprime (IwaniecLaborde.primorial z₀))
    (hsq : ∀ q ∈ marked, ¬ q*q ∣ m) :
    m ∈ rawQuotientRows n a D ↔
      markedSignature marked m ∩ before = D ∩ before ∧ D ⊆ markedSignature marked m := by
  let H := markedSignature marked m
  let d := labelProd D
  let z := ⌈X n ^ a⌉₊
  have hm0 : m ≠ 0 := by have := (mem_Ioc.mp hm).1; omega
  have hDp : ∀ q ∈ D, q.Prime := fun q hq => hprime q (hD hq)
  have hd0 : d ≠ 0 := (labelProd_pos hDp).ne'
  have hdiv : d ∣ m ↔ D ⊆ H := by
    rw [labelProd_dvd_iff hDp hm0]
    constructor
    · exact fun hh q hq => mem_filter.mpr ⟨hD hq, Nat.dvd_of_mem_primeFactors (hh hq)⟩
    · exact fun hh q hq => (hDp q hq).mem_primeFactors (mem_filter.mp (hh hq)).2 hm0
  have hdq (q : ℕ) (hq : q.Prime) : q ∣ d ↔ q ∈ D := by
    rw [← labelProd_primeFactors hDp]
    exact ⟨fun h => hq.mem_primeFactors h hd0, Nat.dvd_of_mem_primeFactors⟩
  constructor
  · intro h
    obtain ⟨_, hd, hcop⟩ := mem_filter.mp h
    have hDH := hdiv.mp hd
    refine ⟨Subset.antisymm ?_ ?_, hDH⟩
    · intro q hq
      obtain ⟨hqH, hqB⟩ := mem_inter.mp hq
      have hqp := hprime q (hbefore hqB)
      have hqm := (mem_filter.mp hqH).2
      rw [← Nat.div_mul_cancel hd] at hqm
      rcases hqp.dvd_mul.mp hqm with hqQ | hqD
      · exact ((hbelow q hqB).not_ge (coprime_primorial_iff.mp hcop q hqp hqQ)).elim
      · exact mem_inter.mpr ⟨(hdq q hqp).mp hqD, hqB⟩
    · exact fun q hq => mem_inter.mpr ⟨hDH (mem_inter.mp hq).1, (mem_inter.mp hq).2⟩
  · intro h
    have hd := hdiv.mpr h.2
    refine mem_filter.mpr ⟨hm, hd, coprime_primorial_iff.mpr ?_⟩
    intro q hqp hqQ
    by_contra! hqz
    have hqd : m/d ∣ m := by
      exact ⟨d, (Nat.div_mul_cancel hd).symm⟩
    have hqm : q ∣ m := hqQ.trans hqd
    have hqB := hcover q hqp (coprime_primorial_iff.mp hrough q hqp hqm) hqz
    have hqH : q ∈ H := mem_filter.mpr ⟨hbefore hqB, hqm⟩
    have hqD := (mem_inter.mp (h.1 ▸ mem_inter.mpr ⟨hqH, hqB⟩)).1
    have hprod := mul_dvd_mul hqQ ((hdq q hqp).mpr hqD)
    rw [Nat.div_mul_cancel hd] at hprod
    exact hsq q (hbefore hqB) hprod

end
end LegendreFloor.RedA

end PartProjectionRaw

section PartProjectionRawCounts

open Finset IwaniecLaborde

namespace LegendreFloor.RedA
noncomputable section

private theorem gradeLower_top {K : ℕ} (hK : 0 < K) : gradeLower K K = 1/5 := by
  unfold gradeLower
  have hn : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp

private theorem gradeUpper_le_top {i K : ℕ} (hi : i < K) : gradeUpper K i ≤ 0.2001 := by
  by_cases h : i+1 = K
  · simp [gradeUpper, h]
  · rw [gradeUpper, ite_eq_right h]
    refine (gradeLower_mono K (Nat.succ_le_of_lt hi)).trans ?_
    rw [gradeLower_top (Nat.zero_le i |>.trans_lt hi)]
    norm_num

theorem mem_gradePool_full_iff {n K b q : ℕ} (hn : 2 ≤ n) (hbK : b < K) :
    q ∈ gradePool K n (Ico b K) ↔ q.Prime ∧
      gradeLower K b ≤ Sieve.size n q ∧ Sieve.size n q < 0.2001 := by
  constructor
  · intro hq
    obtain ⟨i, hi, hb⟩ := mem_biUnion.mp hq
    obtain ⟨hp, hlo, hhi⟩ := (mem_gradeBand_iff hn).mp hb
    exact ⟨hp, (gradeLower_mono K (mem_Ico.mp hi).1).trans hlo,
      hhi.trans_le (gradeUpper_le_top (mem_Ico.mp hi).2)⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact mem_gradePool_full hn hbK hp hlo hhi

theorem mem_gradePool_low_iff {n K b A q : ℕ} (hn : 2 ≤ n) (hA₀ : 1 ≤ A)
    (hb : b < A) (hA : A < K) :
    q ∈ gradePool K n (Ico b A) ↔ q.Prime ∧
      gradeLower K b ≤ Sieve.size n q ∧ Sieve.size n q < gradeLower K A := by
  constructor
  · intro hq
    obtain ⟨i, hi, hb'⟩ := mem_biUnion.mp hq
    obtain ⟨hp, hlo, hhi⟩ := (mem_gradeBand_iff hn).mp hb'
    exact ⟨hp, (gradeLower_mono K (mem_Ico.mp hi).1).trans hlo,
      hhi.trans_le (gradeUpper_le_lower (mem_Ico.mp hi).2 (mem_Ico.mpr ⟨hA₀, hA⟩))⟩
  · rintro ⟨hq, hlo, hhi⟩
    have hKA := gradeLower_mono K hA.le
    rw [gradeLower_top (Nat.zero_le A |>.trans_lt hA)] at hKA
    have hhi' : Sieve.size n q < 0.2001 := by linarith only [hKA,hhi]
    have hpool := mem_gradePool_full hn (hb.trans hA) hq hlo hhi'
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hpool
    have hii : i < A := by
      by_contra! he
      exact hhi.not_ge ((gradeLower_mono K he).trans ((mem_gradeBand_iff hn).mp hqi).2.1)
    exact mem_biUnion.mpr ⟨i, mem_Ico.mpr ⟨(mem_Ico.mp hi).1, hii⟩, hqi⟩

private theorem le_cutoff_iff {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (a : ℝ) :
    ⌈X n ^ a⌉₊ ≤ q ↔ a ≤ Sieve.size n q := by
  rw [Nat.ceil_le, Sieve.x_size hn hq.ne_zero, Real.rpow_le_rpow_left_iff (Sieve.x_gt hn)]

private theorem lt_cutoff_iff {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (a : ℝ) :
    q < ⌈X n ^ a⌉₊ ↔ Sieve.size n q < a := by
  rw [Nat.lt_ceil, Sieve.x_size hn hq.ne_zero, Real.rpow_lt_rpow_left_iff (Sieve.x_gt hn)]

private theorem cutoff_base_le_full (K b : ℕ) (hbK : b < K) :
    gradeLower K b ≤ 0.2001 := by
  have h := gradeLower_mono K hbK.le
  rw [gradeLower_top ((Nat.zero_le b).trans_lt hbK)] at h
  linarith only [h]

private theorem gradePool_prime {n K b q : ℕ} (hn : 2 ≤ n) (hbK : b < K)
    (hq : q ∈ gradePool K n (Ico b K)) : q.Prime :=
  ((mem_gradePool_full_iff hn hbK).mp hq).1

/-- Raw rows start inside the first sieve whenever the quotient cutoff is at
least the first cutoff. -/
theorem rawQuotientRows_subset_roughModel {n K b : ℕ} {a : ℝ} {D : Finset ℕ}
    (hn : 2 ≤ n) (hbK : b < K) (ha : gradeLower K b ≤ a)
    (hD : D ⊆ gradePool K n (Ico b K)) :
    rawQuotientRows n a D ⊆ roughModelRows n K b := by
  intro m hm
  have hceil : ⌈X n ^ gradeLower K b⌉₊ ≤ ⌈X n ^ a⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Sieve.x_gt hn).le ha)
  refine mem_filter.mpr ⟨(mem_filter.mp hm).1, rawQuotientRows_coprime hceil ?_ hm⟩
  intro q hq
  have h := (mem_gradePool_full_iff hn hbK).mp (hD hq)
  exact ⟨h.1, (le_cutoff_iff hn h.1 _).mpr h.2.1⟩

private theorem eligible_coprime {n K b m : ℕ} (hm : m ∈ eligibleRows n K b) :
    m.Coprime (IwaniecLaborde.primorial ⌈X n ^ gradeLower K b⌉₊) :=
  (mem_filter.mp (eligibleRows_subset_rough n K b hm)).2

private theorem eligible_noSquare {n K b m : ℕ} (hm : m ∈ eligibleRows n K b) :
    ∀ q ∈ gradePool K n (Ico b K), ¬ q*q ∣ m := by
  intro q hq hd
  have hx := (mem_sdiff.mp (mem_sdiff.mp hm).1).2
  apply hx
  exact mem_filter.mpr ⟨eligibleRows_subset n K b hm, q, hq, by simpa [pow_two] using hd⟩

/-- Pilot quotient rows prescribe the exact low part and require the selected
high factors to be present. -/
theorem rawPilot_iff {n K b A m : ℕ} {D : Finset ℕ}
    (hn : 2 ≤ n) (hA₀ : 1 ≤ A) (hb : b < A) (hA : A < K)
    (hm : m ∈ eligibleRows n K b) (hD : D ⊆ gradePool K n (Ico b K)) :
    m ∈ rawQuotientRows n (gradeLower K A) D ↔
      markedSignature (gradePool K n (Ico b K)) m ∩ gradePool K n (Ico b A) =
        D ∩ gradePool K n (Ico b A) ∧
      D ⊆ markedSignature (gradePool K n (Ico b K)) m := by
  refine rawQuotientRows_iff_signature hD (fun _ => gradePool_prime hn (hb.trans hA)) ?_ ?_ ?_
    (eligibleRows_subset n K b hm) (eligible_coprime hm) (eligible_noSquare hm)
  · intro q hq
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨i,
      mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans hA⟩, hqi⟩
  · intro q hq
    have h := (mem_gradePool_low_iff hn hA₀ hb hA).mp hq
    exact (lt_cutoff_iff hn h.1 _).mpr h.2.2
  · intro q hq hlo hhi
    exact (mem_gradePool_low_iff hn hA₀ hb hA).mpr
      ⟨hq, (le_cutoff_iff hn hq _).mp hlo, (lt_cutoff_iff hn hq _).mp hhi⟩

/-- The larger quotient cutoff prescribes the entire exact marked signature. -/
theorem rawExact_iff {n K b m : ℕ} {D : Finset ℕ}
    (hn : 2 ≤ n) (hbK : b < K) (hm : m ∈ eligibleRows n K b)
    (hD : D ⊆ gradePool K n (Ico b K)) :
    m ∈ rawQuotientRows n 0.2001 D ↔ markedSignature (gradePool K n (Ico b K)) m = D := by
  have he := rawQuotientRows_iff_signature (n := n) (a := 0.2001) (before := gradePool K n (Ico b K))
    hD (fun _ => gradePool_prime hn hbK) Subset.rfl
    (fun q hq => let h := (mem_gradePool_full_iff hn hbK).mp hq; (lt_cutoff_iff hn h.1 _).mpr h.2.2)
    (fun q hq hlo hhi => (mem_gradePool_full_iff hn hbK).mpr
      ⟨hq, (le_cutoff_iff hn hq _).mp hlo, (lt_cutoff_iff hn hq _).mp hhi⟩)
    (eligibleRows_subset n K b hm) (eligible_coprime hm) (eligible_noSquare hm)
  have hs : markedSignature (gradePool K n (Ico b K)) m ⊆ gradePool K n (Ico b K) :=
    filter_subset _ _
  rw [he, inter_eq_left.mpr hs, inter_eq_left.mpr hD]
  exact ⟨And.left, fun h => ⟨h, h ▸ Subset.rfl⟩⟩

theorem pilotCount_eq_raw {n : ℕ} {p : ProjectionData} {bad : Finset (Finset ℕ)} {D : Finset ℕ}
    (hn : 2 ≤ n) (hp : p.Rules)
    (hD : D ⊆ (fundedPhysicalWindow n p bad).low ∪ (fundedPhysicalWindow n p bad).high) :
    let w := fundedPhysicalWindow n p bad
    w.pilotCount D = ((w.I ∩ rawQuotientRows n (gradeLower p.K p.A) D).card : ℝ) := by
  intro w
  have hpool : w.low ∪ w.high = gradePool p.K n (Ico p.b p.K) :=
    gradePool_union n p.K p.A p.b hp.below.le hp.split.le
  unfold ProjectionWindow.pilotCount
  congr 2
  ext m
  simp only [mem_filter, mem_inter]
  refine and_congr_right fun hm => ?_
  have hm' : m ∈ eligibleRows n p.K p.b := physicalWindow_subset_eligible n p bad hm
  have he := rawPilot_iff hn (hp.positive.trans hp.below) hp.below hp.split hm' (hpool ▸ hD)
  have hσ : w.σ m = markedSignature (gradePool p.K n (Ico p.b p.K)) m :=
    congrArg (fun S => markedSignature S m) hpool
  rw [he, ProjectionWindow.lo, ProjectionWindow.lo, hσ]
  rfl

theorem exactCount_eq_raw {n : ℕ} {p : ProjectionData} {bad : Finset (Finset ℕ)} {D : Finset ℕ}
    (hn : 2 ≤ n) (hp : p.Rules)
    (hD : D ⊆ (fundedPhysicalWindow n p bad).low ∪ (fundedPhysicalWindow n p bad).high) :
    let w := fundedPhysicalWindow n p bad
    w.exactCount D = ((w.I ∩ rawQuotientRows n 0.2001 D).card : ℝ) := by
  intro w
  have hpool : w.low ∪ w.high = gradePool p.K n (Ico p.b p.K) :=
    gradePool_union n p.K p.A p.b hp.below.le hp.split.le
  unfold ProjectionWindow.exactCount
  congr 2
  ext m
  simp only [mem_filter, mem_inter]
  refine and_congr_right fun hm => ?_
  have hm' : m ∈ eligibleRows n p.K p.b := physicalWindow_subset_eligible n p bad hm
  have he := rawExact_iff hn (hp.below.trans hp.split) hm' (hpool ▸ hD)
  have hσ : w.σ m = markedSignature (gradePool p.K n (Ico p.b p.K)) m :=
    congrArg (fun S => markedSignature S m) hpool
  rw [he, hσ]

end
end LegendreFloor.RedA

end PartProjectionRawCounts
