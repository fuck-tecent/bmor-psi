import Conjectures.Legendre.RedAExactDivisorModel.Harmonic

section PartToggleAbsolute

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA

noncomputable section

def toggleWindow (i z L x : ℕ) : ℝ :=
  if x + z * i ≤ L ∧ L < x + z * i + i then 1 else 0

def absoluteKernel (w : ℕ → ℝ) (I : Finset ℕ) (j s L : ℕ) : ℝ :=
  if j = 0 then if s = 0 then 1 else 0 else
    ∑ i ∈ I, ∑ r ∈ Icc 1 j, if r * i ≤ s then
      harmonicCoeff (fun k => if k = i then w k else 0) r (r * i) *
        ∑ z ∈ range r, ((r - 1).choose z : ℝ) *
          ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1),
            toggleWindow i z L x *
              (harmonicCoeff (fun k => if i < k then w k else 0) g x *
                harmonicCoeff (fun k => if i < k then w k else 0) (j - r - g) (s - r * i - x))
    else 0

def finiteAbsoluteKernel (P : Finset ℕ) (grade : ℕ → ℕ) (I : Finset ℕ) (j s L : ℕ) : ℝ :=
  if j = 0 then if s = 0 then 1 else 0 else
    ∑ i ∈ I, ∑ r ∈ Icc 1 j, if r * i ≤ s then
      gradedHarmonic (P.filter fun p => grade p = i) grade r (r * i) *
        ∑ z ∈ range r, ((r - 1).choose z : ℝ) *
          ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1),
            toggleWindow i z L x *
              gradedHarmonicPair (P.filter fun p => i < grade p) (P.filter fun p => i < grade p)
                grade g x (j - r - g) (s - r * i - x)
    else 0

private theorem sum_toggleBound_bin (P : Finset ℕ) (grade : ℕ → ℕ) (i r j s L : ℕ)
    (hr : 0 < r) :
    (∑ C ∈ gradeFamily (P.filter fun p => grade p = i) grade r (r * i),
      ∑ D ∈ gradeFamily (P.filter fun p => i < grade p) grade (j - r) (s - r * i),
        signatureMass (fun p : ℕ => (p : ℝ)⁻¹) (C ∪ D) * toggleBound grade (C ∪ D) L) =
      gradedHarmonic (P.filter fun p => grade p = i) grade r (r * i) *
        ∑ z ∈ range r, ((r - 1).choose z : ℝ) *
          ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1),
            toggleWindow i z L x *
              gradedHarmonicPair (P.filter fun p => i < grade p) (P.filter fun p => i < grade p)
                  grade g x (j - r - g) (s - r * i - x) := by
  let A := gradeFamily (P.filter fun p => grade p = i) grade r (r * i)
  let Q := P.filter fun p => i < grade p
  let B := gradeFamily Q grade (j - r) (s - r * i)
  let m : Finset ℕ → ℝ := signatureMass (fun p : ℕ => (p : ℝ)⁻¹)
  let G (D : Finset ℕ) (z : ℕ) := ∑ E ∈ D.powerset, toggleWindow i z L (gradeSum grade E)
  have hf (C : Finset ℕ) (hC : C ∈ A) (D : Finset ℕ) (hD : D ∈ B) :
      m (C ∪ D) * toggleBound grade (C ∪ D) L =
        m C * (m D * ∑ z ∈ range r, ((r - 1).choose z : ℝ) * G D z) := by
    obtain ⟨hc, hcCard, _⟩ := mem_gradeFamily.mp hC
    obtain ⟨hd, _, _⟩ := mem_gradeFamily.mp hD
    have hc' (p : ℕ) (hp : p ∈ C) : grade p = i := (Finset.mem_filter.mp (hc hp)).2
    have hd' (p : ℕ) (hp : p ∈ D) : i < grade p := (Finset.mem_filter.mp (hd hp)).2
    have hnonempty : C.Nonempty := Finset.card_pos.mp (hcCard.symm ▸ hr)
    have hdj : Disjoint C D := Finset.disjoint_left.mpr fun p hp hq =>
      (ne_of_gt (hd' p hq) (hc' p hp)).elim
    dsimp only [m, G, toggleWindow]
    rw [signatureMass_union hdj, toggleBound_split hnonempty hc' hd', hcCard, mul_assoc]
  have hg (z : ℕ) :
      (∑ D ∈ B, m D * G D z) = ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1),
        toggleWindow i z L x * gradedHarmonicPair Q Q grade g x (j - r - g) (s - r * i - x) :=
    sum_toggleSlices Q grade (j - r) (s - r * i) (fun _ x => toggleWindow i z L x)
  calc
    _ = ∑ C ∈ A, ∑ D ∈ B, m C * (m D * ∑ z ∈ range r, ((r - 1).choose z : ℝ) * G D z) :=
      Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun D hD => hf C hC D hD
    _ = (∑ C ∈ A, m C) * ∑ z ∈ range r, ((r - 1).choose z : ℝ) * ∑ D ∈ B, m D * G D z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun D _ => ?_
      ring
    _ = _ := by simp_rw [hg]; rfl

theorem sum_toggleBound_eq (P : Finset ℕ) (grade : ℕ → ℕ) (I : Finset ℕ)
    (hI : ∀ p ∈ P, grade p ∈ I) (j s L : ℕ) :
    (∑ B ∈ gradeFamily P grade j s, signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * toggleBound grade B L) =
      finiteAbsoluteKernel P grade I j s L := by
  by_cases hj : j = 0
  · subst j
    have h : ∀ B ∈ gradeFamily P grade 0 s, B = ∅ := fun B hB =>
      Finset.card_eq_zero.mp (mem_gradeFamily.mp hB).2.1
    calc
      _ = gradedHarmonic P grade 0 s := by
        unfold gradedHarmonic familyMass
        exact Finset.sum_congr rfl fun B hB => by rw [h B hB, toggleBound_empty, mul_one]
      _ = _ := by rw [gradedHarmonic_zero]; simp [finiteAbsoluteKernel]
  · rw [finiteAbsoluteKernel, ite_eq_right hj,
      sum_label_minBin P I grade (Nat.pos_of_ne_zero hj) hI]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r hr => ?_
    by_cases hrs : r * i ≤ s
    · simp only [hrs, ite_true]
      exact sum_toggleBound_bin P grade i r j s L (Finset.mem_Icc.mp hr).1
    · simp only [hrs, ite_false]

theorem sum_abs_toggleKernel_le (P : Finset ℕ) (grade : ℕ → ℕ) (I : Finset ℕ)
    (hI : ∀ p ∈ P, grade p ∈ I) (j s L : ℕ) :
    (∑ B ∈ gradeFamily P grade j s, signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * |toggleKernel grade B L|) ≤
      finiteAbsoluteKernel P grade I j s L := by
  rw [← sum_toggleBound_eq P grade I hI j s L]
  refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left
    (abs_toggleKernel_le grade B L) (Finset.prod_nonneg fun p _ => by positivity)

end

end LegendreFloor.RedA

end PartToggleAbsolute

section PartToggleLimit

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA

noncomputable section

private theorem sdiff_filter_eq (P V : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (P \ V).filter f = P.filter f \ V := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private theorem filter_gradeCell_tendsto {P : ℕ → Finset ℕ} {grade : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ k, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => grade n p = k), (p : ℝ)⁻¹)
      atTop (𝓝 (w k))) (f : ℕ → Prop) [DecidablePred f] (k : ℕ) :
    Tendsto (fun n => ∑ p ∈ ((P n).filter (fun p => f (grade n p))).filter
      (fun p => grade n p = k), (p : ℝ)⁻¹) atTop (𝓝 (if f k then w k else 0)) := by
  by_cases hk : f k
  · rw [ite_eq_left hk]
    apply (hcell k).congr
    intro n
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hg⟩ => ⟨⟨hp, hg ▸ hk⟩, hg⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rw [ite_eq_right hk]
    apply tendsto_const_nhds.congr
    intro n
    have he : ((P n).filter (fun p => f (grade n p))).filter (fun p => grade n p = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := Finset.mem_filter.mp hp
      exact hk (h.2 ▸ (Finset.mem_filter.mp h.1).2)
    rw [he, Finset.sum_empty]

private theorem filter_grade_min {P : ℕ → Finset ℕ} {grade : ℕ → ℕ → ℕ}
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p) (f : ℕ → Prop) [DecidablePred f] :
    ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ (P n).filter (fun p => f (grade n p)), L ≤ p :=
  fun L => (hmin L).mono fun _ h p hp => h p (Finset.mem_filter.mp hp).1

theorem signedKernel_tendsto_uniform {P : ℕ → Finset ℕ} {grade : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ k, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => grade n p = k), (p : ℝ)⁻¹)
      atTop (𝓝 (w k)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p)
    (j s L D : ℕ) :
    Tendsto (fun a : ℕ × Finset ℕ =>
      ∑ B ∈ gradeFamily (P a.1 \ a.2) (grade a.1) j s,
        signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * toggleKernel (grade a.1) B L)
      (boundedAvoidance D) (𝓝 (signedKernel w j s L)) := by
  unfold signedKernel
  have h := tendsto_finsetSum (range (j + 1)) (fun g _ =>
    tendsto_finsetSum (range (s + 1)) (fun x _ =>
      (gradedHarmonicPair_tendsto hcell hmin hcell hmin g x (j - g) (s - x) D).const_mul
        (if x ≤ L then (-1 : ℝ) ^ g else 0)))
  exact h.congr (fun a => (sum_toggleKernel_eq _ _ _ _ _).symm)

theorem signedKernel_eventually {P : ℕ → Finset ℕ} {grade : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ k, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => grade n p = k), (p : ℝ)⁻¹)
      atTop (𝓝 (w k)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p)
    (j s L D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      |(∑ B ∈ gradeFamily (P n \ V) (grade n) j s,
        signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * toggleKernel (grade n) B L) - signedKernel w j s L| < ε := by
  have h := Metric.tendsto_nhds.mp (signedKernel_tendsto_uniform hcell hmin j s L D) ε hε
  simpa only [Real.dist_eq] using eventual_avoidance.mp h

set_option maxHeartbeats 850000 in
theorem finiteAbsoluteKernel_tendsto_uniform {P : ℕ → Finset ℕ} {grade : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ k, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => grade n p = k), (p : ℝ)⁻¹)
      atTop (𝓝 (w k)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p)
    (I : Finset ℕ) (j s L D : ℕ) :
    Tendsto (fun a : ℕ × Finset ℕ => finiteAbsoluteKernel (P a.1 \ a.2) (grade a.1) I j s L)
      (boundedAvoidance D) (𝓝 (absoluteKernel w I j s L)) := by
  by_cases hj : j = 0
  · simp only [finiteAbsoluteKernel, absoluteKernel, hj, ite_true]
    exact tendsto_const_nhds
  simp only [finiteAbsoluteKernel, absoluteKernel, hj, ite_false, sdiff_filter_eq]
  refine tendsto_finsetSum I fun i _ => tendsto_finsetSum (Icc 1 j) fun r _ => ?_
  by_cases hrs : r * i ≤ s
  · simp only [hrs, ite_true]
    refine (gradedHarmonic_tendsto (filter_gradeCell_tendsto hcell (· = i))
      (filter_grade_min hmin (· = i)) r (r * i) D).mul ?_
    refine tendsto_finsetSum (range r) fun z _ => Tendsto.const_mul ((↑((r - 1).choose z)) : ℝ) ?_
    refine tendsto_finsetSum (range (j - r + 1)) fun g _ => tendsto_finsetSum (range (s - r * i + 1)) fun x _ => ?_
    exact (gradedHarmonicPair_tendsto (filter_gradeCell_tendsto hcell (i < ·))
      (filter_grade_min (grade := grade) hmin (i < ·)) (filter_gradeCell_tendsto hcell (i < ·))
      (filter_grade_min hmin (i < ·)) g x (j - r - g) (s - r * i - x) D).const_mul
      (toggleWindow i z L x)
  · simp only [hrs, ite_false]
    exact tendsto_const_nhds

theorem absoluteKernel_eventually {P : ℕ → Finset ℕ} {grade : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ k, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => grade n p = k), (p : ℝ)⁻¹)
      atTop (𝓝 (w k)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p)
    (I : Finset ℕ) (hI : ∀ᶠ n in atTop, ∀ p ∈ P n, grade n p ∈ I)
    (j s L D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      (∑ B ∈ gradeFamily (P n \ V) (grade n) j s,
        signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * |toggleKernel (grade n) B L|) <
        absoluteKernel w I j s L + ε := by
  have h := Metric.tendsto_nhds.mp (finiteAbsoluteKernel_tendsto_uniform hcell hmin I j s L D) ε hε
  filter_upwards [hI, eventual_avoidance.mp h] with n hn hclose V hV
  have hupper := (abs_lt.mp ((Real.dist_eq _ _) ▸ hclose V hV)).2
  apply (sum_abs_toggleKernel_le (P n \ V) (grade n) I
    (fun p hp => hn p (Finset.mem_sdiff.mp hp).1) j s L).trans_lt
  linarith only [hupper]

theorem gradePool_signedKernel_eventually {K : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 K)
    (j s L D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      |(∑ B ∈ gradeFamily (gradePool K n I \ V) (gradeCost K n) j s,
        signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * toggleKernel (gradeCost K n) B L) -
        signedKernel (gradeLimit K I) j s L| < ε :=
  signedKernel_eventually (gradePool_cell_tendsto hI) (gradePool_min_tendsto hI) j s L D hε

theorem gradePool_absoluteKernel_eventually {K : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 K)
    (j s L D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      (∑ B ∈ gradeFamily (gradePool K n I \ V) (gradeCost K n) j s,
        signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * |toggleKernel (gradeCost K n) B L|) <
        absoluteKernel (gradeLimit K I) I j s L + ε := by
  refine absoluteKernel_eventually (gradePool_cell_tendsto hI) (gradePool_min_tendsto hI) I ?_ j s L D hε
  filter_upwards [eventually_ge_atTop 2] with n hn p hp
  obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.mp hp
  rwa [gradeCost_eq hn (hI hi) hi']

end

end LegendreFloor.RedA

end PartToggleLimit

section PartHarmonicScan

open Finset

namespace LegendreFloor.RedA

noncomputable section

theorem sum_triangle_change (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ range (N+1), ∑ i ∈ range (j+1), f i (j-i)) =
      ∑ i ∈ range (N+1), ∑ r ∈ range (N-i+1), f i r := by
  rw [sum_sigma' _ _ (fun j i => f i (j-i)), sum_sigma' _ _ f]
  refine sum_nbij' (fun z => ⟨z.2, z.1-z.2⟩) (fun z => ⟨z.1+z.2, z.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_sigma, mem_range] at hz ⊢
    omega
  · intro z hz
    simp only [mem_sigma, mem_range] at hz ⊢
    omega
  · intro z hz
    obtain ⟨j,i⟩ := z
    simp only [mem_sigma, mem_range] at hz
    change (⟨i + (j-i), i⟩ : Σ _ : ℕ, ℕ) = ⟨j,i⟩
    congr 1
    omega
  · intro z _
    obtain ⟨i,r⟩ := z
    simp only [Nat.add_sub_cancel_left]
  · intro _ _
    rfl

theorem sum_grade_convolution (J S : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ j ∈ range (J+1), ∑ s ∈ range (S+1), ∑ i ∈ range (j+1), ∑ x ∈ range (s+1),
      f i x (j-i) (s-x)) =
      ∑ i ∈ range (J+1), ∑ x ∈ range (S+1), ∑ r ∈ range (J-i+1), ∑ y ∈ range (S-x+1),
        f i x r y := by
  calc
    _ = ∑ j ∈ range (J+1), ∑ i ∈ range (j+1), ∑ s ∈ range (S+1), ∑ x ∈ range (s+1),
        f i x (j-i) (s-x) := sum_congr rfl (fun j _ => sum_comm)
    _ = ∑ j ∈ range (J+1), ∑ i ∈ range (j+1), ∑ x ∈ range (S+1), ∑ y ∈ range (S-x+1),
        f i x (j-i) y := by
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl (fun i _ => sum_triangle_change S (fun x y => f i x (j-i) y))
    _ = ∑ i ∈ range (J+1), ∑ r ∈ range (J-i+1), ∑ x ∈ range (S+1), ∑ y ∈ range (S-x+1),
        f i x r y := sum_triangle_change J (fun i r =>
          ∑ x ∈ range (S+1), ∑ y ∈ range (S-x+1), f i x r y)
    _ = _ := sum_congr rfl (fun i _ => sum_comm)

theorem signedKernel_scan (w : ℕ → ℝ) (J S L : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ range (J+1), ∑ s ∈ range (S+1), signedKernel w j s L * f j s) =
      ∑ i ∈ range (J+1), ∑ x ∈ range (S+1),
        (if x ≤ L then (-1 : ℝ)^i * harmonicCoeff w i x *
          (∑ r ∈ range (J-i+1), ∑ y ∈ range (S-x+1),
            harmonicCoeff w r y * f (i+r) (x+y)) else 0) := by
  calc
    _ = ∑ j ∈ range (J+1), ∑ s ∈ range (S+1), ∑ i ∈ range (j+1), ∑ x ∈ range (s+1),
        (if x ≤ L then (-1 : ℝ)^i else 0) *
          (harmonicCoeff w i x * harmonicCoeff w (j-i) (s-x)) * f (i+(j-i)) (x+(s-x)) := by
      unfold signedKernel
      simp_rw [sum_mul]
      refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun i hi =>
        sum_congr rfl fun x hx => ?_
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hx))]
    _ = ∑ i ∈ range (J+1), ∑ x ∈ range (S+1), ∑ r ∈ range (J-i+1), ∑ y ∈ range (S-x+1),
        (if x ≤ L then (-1 : ℝ)^i else 0) *
          (harmonicCoeff w i x * harmonicCoeff w r y) * f (i+r) (x+y) :=
      sum_grade_convolution J S (fun i x r y => (if x ≤ L then (-1 : ℝ)^i else 0) *
        (harmonicCoeff w i x * harmonicCoeff w r y) * f (i+r) (x+y))
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
      by_cases hx : x ≤ L
      · simp only [ite_eq_left hx, mul_sum]
        exact sum_congr rfl fun r _ => sum_congr rfl fun y _ => by ring
      · simp [hx]

end
end LegendreFloor.RedA

end PartHarmonicScan

section PartHarmonicExp

open Finset

namespace LegendreFloor.RedA

noncomputable section

private def expPoly (p : Polynomial ℝ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.rescale p (PowerSeries.exp (Polynomial ℝ))

private theorem expPoly_coeff (p : Polynomial ℝ) (j s : ℕ) :
    (PowerSeries.coeff j (expPoly p)).coeff s =
      (p^j).coeff s / (j.factorial : ℝ) := by
  rw [expPoly, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have he : algebraMap ℚ (Polynomial ℝ) (1 / (j.factorial : ℚ)) =
      Polynomial.C (1 / (j.factorial : ℝ)) := by simp [Polynomial.algebraMap_apply]
  rw [he, Polynomial.coeff_mul_C]
  ring

private theorem harmonicCoeff_expPoly (p : Polynomial ℝ) (j s : ℕ) :
    harmonicCoeff p.coeff j s = (PowerSeries.coeff j (expPoly p)).coeff s := by
  rw [expPoly_coeff]
  induction j generalizing s with
  | zero => simp [harmonicCoeff, Polynomial.coeff_one]
  | succ j ih =>
    rw [harmonicCoeff, pow_succ', Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i x => p.coeff i * (p^j).coeff x),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    simp_rw [ih, ← mul_div_assoc, ← sum_div]
    simp only [div_div, mul_comm (j.factorial : ℝ)]

private theorem harmonicCoeff_congr {w v : ℕ → ℝ} (j s : ℕ) (h : ∀ i ≤ s, w i = v i) :
    harmonicCoeff w j s = harmonicCoeff v j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [harmonicCoeff, harmonicCoeff]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)), ih (s-i) (fun x hx => h x (hx.trans (Nat.sub_le _ _)))]

def cellWeights (w : ℕ → ℝ) (J : Finset ℕ) (a : ℕ) : ℝ := if a ∈ J then w a else 0

private def cellPoly (w : ℕ → ℝ) (J : Finset ℕ) : Polynomial ℝ :=
  ∑ a ∈ J, Polynomial.monomial a (w a)

private theorem cellPoly_coeff (w : ℕ → ℝ) (J : Finset ℕ) (i : ℕ) :
    (cellPoly w J).coeff i = cellWeights w J i := by
  rw [cellPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, sum_ite_eq', cellWeights]

theorem harmonicCoeff_add (w v : ℕ → ℝ) (j s : ℕ) :
    harmonicCoeff (fun i => w i + v i) j s =
      ∑ i ∈ range (j+1), ∑ x ∈ range (s+1), harmonicCoeff w i x * harmonicCoeff v (j-i) (s-x) := by
  let p := cellPoly w (range (s+1))
  let q := cellPoly v (range (s+1))
  have hp (x : ℕ) (hx : x ≤ s) : p.coeff x = w x := by
    simp [p,cellPoly_coeff,cellWeights,mem_range,Nat.lt_succ_of_le hx]
  have hq (x : ℕ) (hx : x ≤ s) : q.coeff x = v x := by
    simp [q,cellPoly_coeff,cellWeights,mem_range,Nat.lt_succ_of_le hx]
  have he : harmonicCoeff (fun i => w i + v i) j s = harmonicCoeff (p+q).coeff j s := by
    apply harmonicCoeff_congr
    intro i hi
    rw [Polynomial.coeff_add,hp i hi,hq i hi]
  rw [he, harmonicCoeff_expPoly]
  have hadd : expPoly p * expPoly q = expPoly (p+q) := PowerSeries.exp_mul_exp_eq_exp_add p q
  rw [← hadd, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i x => PowerSeries.coeff i (expPoly p) * PowerSeries.coeff x (expPoly q)),
    Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun l r => (PowerSeries.coeff i (expPoly p)).coeff l *
      (PowerSeries.coeff (j-i) (expPoly q)).coeff r)]
  apply sum_congr rfl
  intro x hx
  have hxs : x ≤ s := Nat.le_of_lt_succ (mem_range.mp hx)
  rw [← harmonicCoeff_expPoly, ← harmonicCoeff_expPoly,
    harmonicCoeff_congr i x (fun y hy => hp y (hy.trans hxs)),
    harmonicCoeff_congr (j-i) (s-x) (fun y hy => hq y (hy.trans (Nat.sub_le _ _)))]

theorem harmonicCoeff_neg (w : ℕ → ℝ) (j s : ℕ) :
    harmonicCoeff (fun i => -w i) j s = (-1 : ℝ)^j * harmonicCoeff w j s := by
  induction j generalizing s with
  | zero => simp [harmonicCoeff]
  | succ j ih =>
    rw [harmonicCoeff, harmonicCoeff, pow_succ, ← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [ih]
    ring

end
end LegendreFloor.RedA

end PartHarmonicExp

section PartHarmonicOperatorLaws

open Finset

namespace LegendreFloor.RedA

noncomputable section

private theorem sum_grade_convolution_full (N T : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ i x r y, N < i+r ∨ T < x+y → f i x r y = 0) :
    (∑ j ∈ range (N+1), ∑ s ∈ range (T+1), ∑ i ∈ range (j+1), ∑ x ∈ range (s+1),
      f i x (j-i) (s-x)) =
      ∑ i ∈ range (N+1), ∑ x ∈ range (T+1), ∑ r ∈ range (N+1), ∑ y ∈ range (T+1),
        f i x r y := by
  rw [sum_grade_convolution]
  refine sum_congr rfl fun i hi => sum_congr rfl fun x hx => ?_
  have hN : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  have hT : x ≤ T := Nat.le_of_lt_succ (mem_range.mp hx)
  calc
    _ = ∑ r ∈ range (N-i+1), ∑ y ∈ range (T+1), f i x r y := by
      apply sum_congr rfl
      intro r _
      apply sum_subset (range_mono (by omega))
      intro y hy hyn
      exact hf i x r y (Or.inr (by rw [mem_range] at hyn; omega))
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro r hr hrn
      apply sum_eq_zero
      intro y _
      exact hf i x r y (Or.inl (by rw [mem_range] at hrn; omega))

theorem gradeConvolve_add {N T : ℕ} (w v : ℕ → ℝ) {F : GradeField}
    (hF : GradeSupported N T F) :
    gradeConvolve N T (fun a => w a + v a) F =
      gradeConvolve N T w (gradeConvolve N T v F) := by
  funext b c
  unfold gradeConvolve
  simp_rw [harmonicCoeff_add, sum_mul]
  let f := fun i x r y => harmonicCoeff w i x * harmonicCoeff v r y * F (b+(i+r)) (c+(x+y))
  calc
    _ = ∑ j ∈ range (N+1), ∑ s ∈ range (T+1), ∑ i ∈ range (j+1), ∑ x ∈ range (s+1),
        f i x (j-i) (s-x) := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun i hi =>
        sum_congr rfl fun x hx => ?_
      dsimp [f]
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hx))]
    _ = ∑ i ∈ range (N+1), ∑ x ∈ range (T+1), ∑ r ∈ range (N+1), ∑ y ∈ range (T+1),
        f i x r y := sum_grade_convolution_full N T f (fun i x r y h => by
          dsimp [f]
          rw [hF _ _ (by omega), mul_zero])
    _ = _ := by simp only [f, mul_sum, Nat.add_assoc, mul_assoc]

private theorem harmonicCoeff_zero_weights (j s : ℕ) :
    harmonicCoeff (fun _ => (0:ℝ)) j s = if j = 0 ∧ s = 0 then 1 else 0 := by
  cases j <;> simp [harmonicCoeff]

theorem gradeConvolve_zero (N T : ℕ) (F : GradeField) :
    gradeConvolve N T (fun _ => 0) F = F := by
  funext i s
  unfold gradeConvolve
  rw [sum_eq_single 0]
  · simp only [harmonicCoeff_zero_weights, true_and, ite_mul, one_mul, zero_mul, add_zero,
      sum_ite_eq', mem_range, Nat.zero_lt_succ, ite_true]
  · intro r _ hr
    simp [harmonicCoeff_zero_weights,hr]
  · simp

theorem gradeConvolve_single {N T a : ℕ} (u : ℝ) {F : GradeField}
    (hF : GradeSupported N T F) :
    gradeConvolve N T (fun k => if k = a then u else 0) F = expShift N a u F := by
  funext b c
  unfold gradeConvolve expShift
  apply sum_congr rfl
  intro r _
  simp_rw [harmonicCoeff_single_eq (fun _ => u) a r]
  rw [sum_eq_single (r*a)]
  · simp
  · intro s hs hne
    simp [hne]
  · intro hs
    rw [mem_range] at hs
    rw [hF (b+r) (c+r*a) (Or.inr (by omega)), mul_zero]

theorem gradeConvolve_insert {N T a : ℕ} (w : ℕ → ℝ) {J : Finset ℕ} {F : GradeField}
    (ha : a ∉ J) (hF : GradeSupported N T F) :
    expShift N a (w a) (gradeConvolve N T (cellWeights w J) F) =
      gradeConvolve N T (cellWeights w (insert a J)) F := by
  rw [← gradeConvolve_single _ (gradeConvolve_supported _ hF), ← gradeConvolve_add _ _ hF]
  congr 1
  funext i
  by_cases h : i = a
  · subst i
    simp [cellWeights,ha]
  · simp [cellWeights,h]

theorem expShifts_eq_gradeConvolve {N T : ℕ} (w : ℕ → ℝ) (b l : ℕ) {F : GradeField}
    (hF : GradeSupported N T F) :
    expShifts N w b l F = gradeConvolve N T (cellWeights w (Ico b (b+l))) F := by
  induction l generalizing b with
  | zero =>
    have he : cellWeights w (Ico b (b+0)) = fun _ => 0 := by
      funext i
      simp [cellWeights]
    rw [expShifts, he, gradeConvolve_zero]
  | succ l ih =>
    rw [expShifts, ih, gradeConvolve_insert _ (by simp) hF]
    congr 2
    ext i
    simp only [mem_insert, mem_Ico]
    omega

theorem signedKernel_eq_operators {N T K y b c : ℕ} (w : ℕ → ℝ) {F : GradeField}
    (hF : GradeSupported N T F) (hc : c+y < K) :
    (∑ j ∈ range (N+1), ∑ s ∈ range (T+1),
      signedKernel w j s (K-1-(c+y)) * F (b+j) (c+s)) =
      gradeConvolve N T (fun i => -w i) (maskVisible K y (gradeConvolve N T w F)) b c := by
  let f := fun i x r s => (if x ≤ K-1-(c+y) then (-1:ℝ)^i else 0) *
    (harmonicCoeff w i x * harmonicCoeff w r s) * F (b+(i+r)) (c+(x+s))
  calc
    _ = ∑ j ∈ range (N+1), ∑ s ∈ range (T+1), ∑ i ∈ range (j+1), ∑ x ∈ range (s+1),
      f i x (j-i) (s-x) := by
      unfold signedKernel
      simp_rw [sum_mul]
      refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun i hi =>
        sum_congr rfl fun x hx => ?_
      dsimp [f]
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hx))]
    _ = ∑ i ∈ range (N+1), ∑ x ∈ range (T+1), ∑ r ∈ range (N+1), ∑ s ∈ range (T+1),
        f i x r s := sum_grade_convolution_full N T f (fun i x r s h => by
          dsimp [f]
          rw [hF _ _ (by omega), mul_zero])
    _ = _ := by
      unfold gradeConvolve
      refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
      have he : x ≤ K-1-(c+y) ↔ c+x+y < K := by omega
      by_cases h : x ≤ K-1-(c+y)
      · simp only [f, maskVisible, ite_eq_left h, ite_eq_left (he.mp h), harmonicCoeff_neg,
          mul_sum, mul_assoc]
        simp only [Nat.add_assoc]
      · simp [f, maskVisible,h,mt he.mpr h]

end
end LegendreFloor.RedA

end PartHarmonicOperatorLaws

section PartToggleMarked

open Finset

namespace LegendreFloor.RedA

noncomputable section

def cellFactorial (w : ℕ → ℝ) (i z : ℕ) : ℝ := w i ^ z / (z.factorial : ℝ)

def upperCellCoeff (w : ℕ → ℝ) (i j s : ℕ) : ℝ :=
  harmonicCoeff (fun k => if i < k then w k else 0) j s

def splitCellCoeff (w : ℕ → ℝ) (i j s : ℕ) : ℝ :=
  ∑ z ∈ range (j + 1), if z * i ≤ s then cellFactorial w i z *
    upperCellCoeff w i (j - z) (s - z * i) else 0

def markedAbsoluteKernel (w : ℕ → ℝ) (I : Finset ℕ) (j s L : ℕ) : ℝ :=
  (if j = 0 ∧ s = 0 then 1 else 0) +
    ∑ i ∈ I, if i ≤ s then w i *
      ∑ a ∈ range j, ∑ b ∈ range (s - i + 1), toggleWindow i 0 L b *
        (splitCellCoeff w i a b * splitCellCoeff w i (j - 1 - a) (s - i - b)) else 0

private theorem upperCellCoeff_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (i j s : ℕ) :
    0 ≤ upperCellCoeff w i j s := by
  apply harmonicCoeff_nonneg
  intro k
  split_ifs <;> first | exact hw k | exact le_rfl

private theorem toggleWindow_nonneg (i z L x : ℕ) : 0 ≤ toggleWindow i z L x := by
  unfold toggleWindow
  split_ifs <;> norm_num

set_option maxHeartbeats 1600000 in
/-- Counting every possible distinguished marker of minimum grade gives
a majorant which factors into two positive suffix coefficients. -/
theorem absoluteKernel_le_markedAbsoluteKernel (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ℕ) (j s L : ℕ) :
    absoluteKernel w I j s L ≤ markedAbsoluteKernel w I j s L := by
  by_cases hj : j = 0
  · subst j
    simp [absoluteKernel, markedAbsoluteKernel]
  simp only [absoluteKernel, markedAbsoluteKernel, hj, false_and, ite_false, zero_add]
  refine Finset.sum_le_sum fun i _ => ?_
  let f (r z g x : ℕ) := w i * cellFactorial w i z * cellFactorial w i (r - 1 - z) *
    (toggleWindow i z L x * (upperCellCoeff w i g x * upperCellCoeff w i (j - r - g) (s - r * i - x)))
  have hmul : (∑ r ∈ Icc 1 j, if r * i ≤ s then
      harmonicCoeff (fun k => if k = i then w k else 0) r (r * i) *
        ∑ z ∈ range r, ((r - 1).choose z : ℝ) *
          ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1),
            toggleWindow i z L x *
              (upperCellCoeff w i g x * upperCellCoeff w i (j - r - g) (s - r * i - x)) else 0) ≤
      ∑ r ∈ Icc 1 j, if r * i ≤ s then ∑ z ∈ range r, ∑ g ∈ range (j - r + 1),
        ∑ x ∈ range (s - r * i + 1), f r z g x else 0 := by
    refine Finset.sum_le_sum fun r hr => ?_
    by_cases hrs : r * i ≤ s
    · simp only [hrs, ite_true, Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun x _ => ?_
      rw [harmonicCoeff_single]
      let v := toggleWindow i z L x *
        (upperCellCoeff w i g x * upperCellCoeff w i (j - r - g) (s - r * i - x))
      have hv : 0 ≤ v := mul_nonneg (toggleWindow_nonneg ..)
        (mul_nonneg (upperCellCoeff_nonneg hw ..) (upperCellCoeff_nonneg hw ..))
      have hbase : 0 ≤ w i ^ r / (r.factorial : ℝ) * ((r - 1).choose z : ℝ) := by
        have hwi := hw i
        positivity
      have hrr : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      change _ ≤ _
      calc
        _ = (w i ^ r / (r.factorial : ℝ) * ((r - 1).choose z : ℝ)) * v := by
          dsimp only [v]
          ring
        _ ≤ ((r : ℝ) * (w i ^ r / (r.factorial : ℝ) * ((r - 1).choose z : ℝ))) * v :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hbase hrr) hv
        _ = f r z g x := by
          rw [distinguished_weight (Finset.mem_Icc.mp hr).1 (Finset.mem_range.mp hz)]
          rfl
    · simp only [hrs, ite_false, le_refl]
  change _ ≤ _
  apply hmul.trans_eq
  rw [sum_redistribute_minimum]
  by_cases his : i ≤ s
  · simp only [his, and_true, ite_true, splitCellCoeff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun z hz => ?_
    by_cases hz' : z * i ≤ b <;> by_cases hu' : u * i ≤ s - i - b
    · simp only [hz', hu', and_self, ite_true]
      have h₁ : z + u + 1 - 1 - z = u := by omega
      have h₂ : j - (z + u + 1) - (a - z) = j - 1 - a - u := by
        have hz₁ := Finset.mem_range.mp hz
        have hu₁ := Finset.mem_range.mp hu
        omega
      have h₃ : s - (z + u + 1) * i - (b - z * i) = s - i - b - u * i := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have h₄ : toggleWindow i z L (b - z * i) = toggleWindow i 0 L b := by
        unfold toggleWindow
        rw [Nat.sub_add_cancel hz', zero_mul, add_zero]
      simp only [f, h₁, h₂, h₃, h₄]
      ring
    · simp [hz', hu']
    · simp [hz']
    · simp [hz']
  · simp [his]

end

end LegendreFloor.RedA

end PartToggleMarked

section PartToggleSuffix

open Finset

namespace LegendreFloor.RedA

noncomputable section

def suffixCells (I : Finset ℕ) (i : ℕ) : Finset ℕ := I.filter fun a => i ≤ a

theorem splitCellCoeff_eq_suffix (w : ℕ → ℝ) (i j s : ℕ) :
    splitCellCoeff w i j s = harmonicCoeff (fun k => if i ≤ k then w k else 0) j s := by
  have hsplit : (fun k => if i ≤ k then w k else 0) =
      fun k => (if k = i then w k else 0) + (if i < k then w k else 0) := by
    funext k
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h.ne, not_le_of_gt h, not_lt_of_ge h.le]
    · simp
    · simp [h, h.le, h.ne']
  rw [hsplit, harmonicCoeff_add, splitCellCoeff]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [harmonicCoeff_single_eq, ite_mul, zero_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff, cellFactorial, upperCellCoeff]

theorem splitCellCoeff_eq_suffixCells {w : ℕ → ℝ} {I : Finset ℕ}
    (hw : ∀ k ∉ I, w k = 0) (i j s : ℕ) :
    splitCellCoeff w i j s = harmonicCoeff (cellWeights w (suffixCells I i)) j s := by
  rw [splitCellCoeff_eq_suffix]
  congr 1
  funext k
  by_cases hk : k ∈ I
  · simp [cellWeights, suffixCells, hk]
  · simp [cellWeights, suffixCells, hk, hw k hk]

def shiftGrade (a : ℕ) (u : ℝ) (F : GradeField) (j s : ℕ) : ℝ :=
  u * F (j + 1) (s + a)

def maskBeyond (K y : ℕ) (F : GradeField) (j s : ℕ) : ℝ :=
  if s + y < K then 0 else F j s

def absoluteTrigger (K y a : ℕ) (u : ℝ) (F : GradeField) : GradeField :=
  maskVisible K y (shiftGrade a u (maskBeyond K y F))

theorem absoluteTrigger_supported {N T K y a : ℕ} (u : ℝ) {F : GradeField}
    (hF : GradeSupported N T F) : GradeSupported N T (absoluteTrigger K y a u F) := by
  intro j s h
  have h0 := hF (j+1) (s+a) (by omega)
  simp [absoluteTrigger, maskVisible, shiftGrade, maskBeyond, h0]

def absoluteSuffix (N T : ℕ) (w : ℕ → ℝ) (I : Finset ℕ) (G : GradeField) (a : ℕ) : GradeField :=
  gradeConvolve N T (cellWeights w (suffixCells I a)) G

def absoluteOperator (N T K y : ℕ) (w : ℕ → ℝ) (I : Finset ℕ) (G : GradeField) (j s : ℕ) : ℝ :=
  maskVisible K y G j s +
    ∑ a ∈ I, absoluteSuffix N T w I
      (absoluteTrigger K y a (w a) (absoluteSuffix N T w I G a)) a j s

end

end LegendreFloor.RedA

end PartToggleSuffix

section PartToggleShiftedSum

open Finset

namespace LegendreFloor.RedA

set_option maxHeartbeats 900000 in
/-- One distinguished marker adds one to the degree and its grade to the
cost. Extend the two resulting convolution variables by zero. -/
theorem sum_grade_convolution_shift (N T i : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hzero : ∀ a b g x : ℕ, N < a + g + 1 ∨ T < b + x + i → f a b g x = 0) :
    (∑ j ∈ range (N + 1), ∑ s ∈ range (T + 1), if i ≤ s then
      ∑ a ∈ range j, ∑ b ∈ range (s - i + 1), f a b (j - 1 - a) (s - i - b) else 0) =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (T + 1),
        ∑ g ∈ range (N + 1), ∑ x ∈ range (T + 1), f a b g x := by
  by_cases hn : N = 0
  · subst N
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, ite_self, sum_const_zero]
    exact (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => hzero _ _ _ _ (by omega)).symm
  by_cases hi : i ≤ T
  · have hn' : N - 1 + 1 = N := by omega
    have hshift : (∑ j ∈ range (N + 1), ∑ s ∈ range (T + 1), if i ≤ s then
        ∑ a ∈ range j, ∑ b ∈ range (s - i + 1), f a b (j - 1 - a) (s - i - b) else 0) =
        ∑ j ∈ range (N - 1 + 1), ∑ s ∈ range (T - i + 1),
          ∑ a ∈ range (j + 1), ∑ b ∈ range (s + 1), f a b (j - a) (s - b) := by
      rw [Finset.sum_range_succ', hn']
      have hz : (∑ s ∈ range (T + 1), if i ≤ s then
          ∑ a ∈ range 0, ∑ b ∈ range (s - i + 1), f a b (0 - 1 - a) (s - i - b) else 0) = 0 := by
        simp
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hI : (range (T + 1)).filter (fun s => i ≤ s) = Ico i (T + 1) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      rw [← Finset.sum_filter, hI, Finset.sum_Ico_eq_sum_range,
        show T + 1 - i = T - i + 1 by omega]
      refine Finset.sum_congr rfl fun s _ => ?_
      have he' : i + s - i = s := by omega
      simp [he']
    rw [hshift, sum_grade_convolution]
    have hpos (a b g x : ℕ) (h : ¬ (a < N - 1 + 1 ∧ b < T - i + 1 ∧
        g < N - 1 - a + 1 ∧ x < T - i - b + 1)) : f a b g x = 0 := by
      apply hzero
      omega
    refine (Finset.sum_subset (s₂ := range (N + 1)) (Finset.range_mono (by omega)) ?_).trans ?_
    · intro a ha hnA
      apply Finset.sum_eq_zero
      intro b hb
      apply Finset.sum_eq_zero
      intro g hg
      apply Finset.sum_eq_zero
      intro x hx
      exact hpos _ _ _ _ fun h => hnA (Finset.mem_range.mpr h.1)
    · refine Finset.sum_congr rfl fun a ha => ?_
      refine (Finset.sum_subset (s₂ := range (T + 1)) (Finset.range_mono (by omega)) ?_).trans ?_
      · intro b hb hnB
        exact Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun x _ =>
          hpos _ _ _ _ fun h => hnB (Finset.mem_range.mpr h.2.1)
      · refine Finset.sum_congr rfl fun b hb => ?_
        refine (Finset.sum_subset (s₂ := range (N + 1)) (Finset.range_mono (by omega)) ?_).trans ?_
        · intro g hg hnG
          exact Finset.sum_eq_zero fun x _ => hpos _ _ _ _ fun h => hnG (Finset.mem_range.mpr h.2.2.1)
        · refine Finset.sum_congr rfl fun g hg => ?_
          refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
          intro x _ hnX
          exact hpos _ _ _ _ fun h => hnX (Finset.mem_range.mpr h.2.2.2)
  · have hL : (∑ j ∈ range (N + 1), ∑ s ∈ range (T + 1), if i ≤ s then
        ∑ a ∈ range j, ∑ b ∈ range (s - i + 1), f a b (j - 1 - a) (s - i - b) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s hs => ?_
      exact ite_eq_right (show ¬ i ≤ s by exact fun h => hi (h.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hs))))
    rw [hL]
    exact (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun g _ =>
      Finset.sum_eq_zero fun x _ => hzero _ _ _ _ (by omega)).symm

end LegendreFloor.RedA

end PartToggleShiftedSum

section PartToggleAbsoluteOperator

open Finset

namespace LegendreFloor.RedA

noncomputable section

private theorem absolute_distinguished_scan
    {N T K y j s : ℕ} {w : ℕ → ℝ} {I : Finset ℕ} {G : GradeField}
    (hG : GradeSupported N T G) (hw : ∀ k ∉ I, w k = 0) (hvis : s + y < K) (i : ℕ) :
    (∑ r ∈ range (N + 1), ∑ t ∈ range (T + 1), (if i ≤ t then w i *
      ∑ a ∈ range r, ∑ b ∈ range (t - i + 1), toggleWindow i 0 (K - 1 - s - y) b *
        (splitCellCoeff w i a b * splitCellCoeff w i (r - 1 - a) (t - i - b)) else 0) *
          G (j + r) (s + t)) =
      absoluteSuffix N T w I (absoluteTrigger K y i (w i) (absoluteSuffix N T w I G i)) i j s := by
  let h : ℕ → ℕ → ℝ := harmonicCoeff (cellWeights w (suffixCells I i))
  let f (a b g x : ℕ) := w i * (toggleWindow i 0 (K - 1 - s - y) b *
    (h a b * h g x)) * G (j + (a + g + 1)) (s + (b + x + i))
  have hzero (a b g x : ℕ) (he : N < a + g + 1 ∨ T < b + x + i) : f a b g x = 0 := by
    dsimp only [f]
    rw [hG _ _ (by omega), mul_zero]
  calc
    _ = ∑ r ∈ range (N + 1), ∑ t ∈ range (T + 1), if i ≤ t then
      ∑ a ∈ range r, ∑ b ∈ range (t - i + 1), f a b (r - 1 - a) (t - i - b) else 0 := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : i ≤ t
      · simp only [ht, ite_true, Finset.mul_sum, Finset.sum_mul, splitCellCoeff_eq_suffixCells hw]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have hr : a + (r - 1 - a) + 1 = r := by have := Finset.mem_range.mp ha; omega
        have hT : b + (t - i - b) + i = t := by have := Finset.mem_range.mp hb; omega
        simp only [f, h, hr, hT]
      · simp [ht]
    _ = ∑ a ∈ range (N + 1), ∑ b ∈ range (T + 1), ∑ g ∈ range (N + 1),
      ∑ x ∈ range (T + 1), f a b g x := sum_grade_convolution_shift N T i f hzero
    _ = _ := by
      unfold absoluteSuffix absoluteTrigger maskVisible maskBeyond shiftGrade gradeConvolve
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hb : b ≤ K - 1 - s - y ↔ s + b + y < K := by omega
      have hbi : K - 1 - s - y < b + i ↔ ¬ s + b + i + y < K := by omega
      by_cases hB : s + b + y < K <;> by_cases hBi : s + b + i + y < K
      · simp [f, h, toggleWindow, hb, hbi, hB, hBi]
      · simp only [hB, hBi, ite_true, ite_false, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => ?_
        have hjEq : j + (a + g + 1) = j + a + 1 + g := by omega
        have hsEq : s + (b + x + i) = s + b + i + x := by omega
        simp only [f, h, toggleWindow, zero_mul, add_zero, hb, hbi, hB, hBi, not_false_eq_true,
          and_self, ite_true, one_mul, hjEq, hsEq]
        ring
      · simp [f, h, toggleWindow, hb, hB]
      · simp [f, h, toggleWindow, hb, hB]

/-- On visible starting coordinates, the cone of marked absolute kernels
is bounded by the two-sided positive suffix operator. -/
theorem absoluteKernel_scan_le {N T K y j s : ℕ} {w : ℕ → ℝ} {I : Finset ℕ} {G : GradeField}
    (hG : GradeSupported N T G) (hG₀ : ∀ a b, 0 ≤ G a b)
    (hw₀ : ∀ a, 0 ≤ w a) (hw : ∀ a ∉ I, w a = 0) (hvis : s + y < K) :
    (∑ r ∈ range (N + 1), ∑ t ∈ range (T + 1),
      absoluteKernel w I r t (K - 1 - s - y) * G (j + r) (s + t)) ≤
      absoluteOperator N T K y w I G j s := by
  calc
    _ ≤ ∑ r ∈ range (N + 1), ∑ t ∈ range (T + 1),
        markedAbsoluteKernel w I r t (K - 1 - s - y) * G (j + r) (s + t) :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_right (absoluteKernel_le_markedAbsoluteKernel w hw₀ I r t _) (hG₀ _ _)
    _ = _ := by
      unfold markedAbsoluteKernel absoluteOperator
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have hbase : (∑ r ∈ range (N + 1), ∑ t ∈ range (T + 1),
          (if r = 0 ∧ t = 0 then (1 : ℝ) else 0) * G (j + r) (s + t)) =
          maskVisible K y G j s := by
        unfold maskVisible
        simp only [hvis, ite_true, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
          Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, Nat.add_zero]
      rw [hbase]
      congr 1
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact absolute_distinguished_scan hG hw hvis i

end

end LegendreFloor.RedA

end PartToggleAbsoluteOperator

section PartTogglePasses

open Finset

namespace LegendreFloor.RedA

noncomputable section

theorem absoluteSuffix_step {N T a : ℕ} (w : ℕ → ℝ) (I : Finset ℕ) {G : GradeField}
    (hG : GradeSupported N T G) :
    absoluteSuffix N T w I G a =
      if a ∈ I then expShift N a (w a) (absoluteSuffix N T w I G (a + 1))
      else absoluteSuffix N T w I G (a + 1) := by
  unfold absoluteSuffix
  by_cases ha : a ∈ I
  · have he : suffixCells I a = insert a (suffixCells I (a + 1)) := by
      ext x
      simp only [suffixCells, Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro hx
        rcases hx.2.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨hx.1, by omega⟩
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact ⟨ha, le_rfl⟩
        · exact ⟨hx, by omega⟩
    rw [ite_eq_left ha, gradeConvolve_insert w (by simp [suffixCells]) hG, he]
  · have he : suffixCells I a = suffixCells I (a + 1) := by
      ext x
      simp only [suffixCells, Finset.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ a := fun hh => ha (hh ▸ hx.1)
        exact ⟨hx.1, by omega⟩
      · exact fun hx => ⟨hx.1, by omega⟩
    rw [ite_eq_right ha, he]

theorem absoluteSuffix_finish (N T : ℕ) (w : ℕ → ℝ) (I : Finset ℕ) (G : GradeField)
    (a : ℕ) (ha : ∀ i ∈ I, i < a) :
    absoluteSuffix N T w I G a = G := by
  have he : suffixCells I a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    let hh := Finset.mem_filter.mp hi
    (not_le_of_gt (ha i hh.1)) hh.2
  rw [absoluteSuffix, he, show cellWeights w ∅ = (fun _ => 0) by funext i; simp [cellWeights],
    gradeConvolve_zero]

private theorem expShift_finsetSum {α : Type*} (N a : ℕ) (u : ℝ) (S : Finset α)
    (F : α → GradeField) :
    expShift N a u (∑ i ∈ S, F i) = ∑ i ∈ S, expShift N a u (F i) := by
  funext j s
  simp only [expShift, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem expShift_add (N a : ℕ) (u : ℝ) (F G : GradeField) :
    expShift N a u (F + G) = expShift N a u F + expShift N a u G := by
  funext j s
  simp only [expShift, Pi.add_apply, mul_add, Finset.sum_add_distrib]

def absoluteForward (N T K y : ℕ) (w : ℕ → ℝ) (I : Finset ℕ) (G : GradeField) :
    ℕ → GradeField
  | 0 => 0
  | a + 1 => if a ∈ I then expShift N a (w a) (absoluteForward N T K y w I G a +
      absoluteTrigger K y a (w a) (absoluteSuffix N T w I G a))
    else absoluteForward N T K y w I G a

private def partialSuffixCells (I : Finset ℕ) (i a : ℕ) : Finset ℕ :=
  I.filter fun t => i ≤ t ∧ t < a

private theorem absoluteForward_eq_sum {N T K y : ℕ} (w : ℕ → ℝ) (I : Finset ℕ) {G : GradeField}
    (hG : GradeSupported N T G) (a : ℕ) :
    absoluteForward N T K y w I G a =
      ∑ i ∈ I.filter (· < a), gradeConvolve N T (cellWeights w (partialSuffixCells I i a))
        (absoluteTrigger K y i (w i) (absoluteSuffix N T w I G i)) := by
  induction a with
  | zero => simp [absoluteForward]
  | succ a ih =>
    let R (i : ℕ) : GradeField :=
      absoluteTrigger K y i (w i) (absoluteSuffix N T w I G i)
    have hR (i : ℕ) : GradeSupported N T (R i) :=
      absoluteTrigger_supported _ (gradeConvolve_supported _ hG)
    change (if a ∈ I then expShift N a (w a) (absoluteForward N T K y w I G a + R a)
      else absoluteForward N T K y w I G a) =
      ∑ i ∈ I.filter (· < a + 1), gradeConvolve N T (cellWeights w (partialSuffixCells I i (a+1))) (R i)
    by_cases ha : a ∈ I
    · have hI : I.filter (· < a + 1) = insert a (I.filter (· < a)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hi'⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi') with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hi, h⟩
        · rintro (rfl | ⟨hi, hi'⟩)
          · exact ⟨ha, Nat.lt_succ_self _⟩
          · exact ⟨hi, by omega⟩
      have hs : partialSuffixCells I a (a + 1) = {a} := by
        ext i
        simp only [partialSuffixCells, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h, h'⟩
          omega
        · intro h
          subst i
          exact ⟨ha, le_rfl, Nat.lt_succ_self _⟩
      have he : cellWeights w ({a} : Finset ℕ) = (fun i => if i = a then w a else 0) := by
        funext i
        by_cases h : i = a <;> simp [cellWeights, h]
      rw [ite_eq_left ha, expShift_add, ih, expShift_finsetSum, hI, Finset.sum_insert (by simp), hs, he,
        gradeConvolve_single _ (hR a), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia := (Finset.mem_filter.mp hi).2
      have hpart : partialSuffixCells I i (a + 1) = insert a (partialSuffixCells I i a) := by
        ext t
        simp only [partialSuffixCells, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ht, ht₁, ht₂⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht₂) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨ht, ht₁, h⟩
        · rintro (rfl | ⟨ht, ht₁, ht₂⟩)
          · exact ⟨ha, hia.le, Nat.lt_succ_self _⟩
          · exact ⟨ht, ht₁, by omega⟩
      rw [gradeConvolve_insert w (by simp [partialSuffixCells]) (hR i), hpart]
    · have hI : I.filter (· < a + 1) = I.filter (· < a) := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hi, h⟩ => ⟨hi, lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun he => ha (he ▸ hi))⟩,
          fun ⟨hi, h⟩ => ⟨hi, by omega⟩⟩
      rw [ite_eq_right ha, ih, hI]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : partialSuffixCells I i (a + 1) = partialSuffixCells I i a := by
        ext t
        simp only [partialSuffixCells, Finset.mem_filter]
        exact ⟨fun ⟨ht,h₁,h₂⟩ => ⟨ht,h₁,lt_of_le_of_ne (Nat.le_of_lt_succ h₂) (fun he => ha (he ▸ ht))⟩,
          fun ⟨ht,h₁,h₂⟩ => ⟨ht,h₁,by omega⟩⟩
      rw [hp]

/-- The two-pass recurrence computes the positive suffix operator. -/
theorem absoluteOperator_eq_passes {N T K y : ℕ} (w : ℕ → ℝ) (I : Finset ℕ) {G : GradeField}
    (hG : GradeSupported N T G) (a : ℕ) (ha : ∀ i ∈ I, i < a) (j s : ℕ) :
    absoluteOperator N T K y w I G j s =
      maskVisible K y G j s + absoluteForward N T K y w I G a j s := by
  rw [absoluteOperator, absoluteForward_eq_sum w I hG]
  simp only [Finset.sum_apply]
  congr 1
  have hI : I.filter (· < a) = I := Finset.filter_true_of_mem ha
  rw [hI]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : partialSuffixCells I i a = suffixCells I i := by
    ext t
    simp only [partialSuffixCells, suffixCells, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,ha t h.1⟩⟩
  simp only [hp, absoluteSuffix]

end

end LegendreFloor.RedA

end PartTogglePasses

section PartTogglePassBound

open Finset

namespace LegendreFloor.RedA

noncomputable section

theorem absoluteKernel_scan_passes_le {N T K y j s a : ℕ} {w : ℕ → ℝ} {I : Finset ℕ}
    {G : GradeField} (hG : GradeSupported N T G) (hG₀ : ∀ j s, 0 ≤ G j s)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∀ i ∉ I, w i = 0)
    (ha : ∀ i ∈ I, i < a) (hvis : s + y < K) :
    (∑ r ∈ range (N + 1), ∑ t ∈ range (T + 1),
      absoluteKernel w I r t (K - 1 - s - y) * G (j + r) (s + t)) ≤
      maskVisible K y G j s + absoluteForward N T K y w I G a j s := by
  rw [← absoluteOperator_eq_passes w I hG a ha]
  exact absoluteKernel_scan_le hG hG₀ hw₀ hw hvis

theorem absoluteForward_invisible {N T K y j s : ℕ} (w : ℕ → ℝ) (I : Finset ℕ)
    (G : GradeField) (a : ℕ) (h : K ≤ s + y) :
    absoluteForward N T K y w I G a j s = 0 := by
  induction a generalizing j s with
  | zero => rfl
  | succ a ih =>
    rw [absoluteForward]
    split_ifs with ha
    · unfold expShift
      refine Finset.sum_eq_zero fun r _ => ?_
      have h' : K ≤ s + r * a + y := by omega
      simp [ih h', absoluteTrigger, maskVisible, not_lt_of_ge h']
    · exact ih h

end

end LegendreFloor.RedA

end PartTogglePassBound
