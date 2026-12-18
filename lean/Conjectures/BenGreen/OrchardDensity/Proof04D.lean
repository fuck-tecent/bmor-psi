import Conjectures.BenGreen.OrchardDensity.Proof04C

noncomputable section
section
section SourceFiniteRank
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace GraphPatch
variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inverse_lip (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    P.n * gap p q ≤ 2 * gap (P.rank p) (P.rank q) := by
  by_cases he : p = q
  · subst q
    simp [gap]
  apply le_of_mul_le_mul_right _ (gap_pos he)
  have hd : gap p q * gap p q ≤ 2 * ((q.1 - p.1)^2 + (q.2 - p.2)^2) := by
    unfold gap
    nlinarith only [sq_abs (q.1 - p.1), sq_abs (q.2 - p.2),
      sq_nonneg (|q.1 - p.1| - |q.2 - p.2|)]
  have hs := (P.strong p q hp hq).trans (chord_le_gap _ _ _ _)
  linarith only [hs, mul_le_mul_of_nonneg_left hd P.n_nonneg]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem n_one {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) : 1 ≤ P.n := by
  have hn := card_pos.mpr (show P.labels.Nonempty from ⟨_, (P.through z hz 0).1⟩)
  unfold n
  exact_mod_cast hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem abs_chord_slope (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1)
    (h : P.graph i p.1 = p.2) :
    |q.2 - p.2 - P.slope i p.1 * (q.1 - p.1)| ≤
      2 * P.gain i p q + L * (q.1 - p.1)^2 := by
  rw [P.gain_hit h, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have he : q.2 - p.2 - P.slope i p.1 * (q.1 - p.1) =
      P.residual i q + (P.graph i q.1 - P.graph i p.1 - P.slope i p.1 * (q.1 - p.1)) := by
    unfold residual
    rw [h]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right (P.taylor i hi _ _ hp hq) _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gain_port {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (r : Fin 3)
    (q : ℝ × ℝ) (hq : |q.1| ≤ 1) :
    |q.2 - (P.loc z).2 - P.slope (port F r z) (P.loc z).1 * (q.1 - (P.loc z).1)| ≤
      2 * (∑ i ∈ P.labels, P.gain i (P.loc z) q) + L * (q.1 - (P.loc z).1)^2 := by
  obtain ⟨hi, h⟩ := P.through z hz r
  apply (P.abs_chord_slope _ hi _ _ (P.horiz z hz) hq h).trans
  gcongr
  exact single_le_sum (f := fun i => P.gain i (P.loc z) q)
    (fun i _ => P.gain_nonneg i _ _) hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include P in
theorem slope_separates {s t x y b : ℝ} (hst : a ≤ |s-t|) (hs : |s| ≤ L)
    (hb : |y - s*x| ≤ b) (hc : |y - t*x| ≤ b) :
    sep L a * (|x| + |y|) ≤ b / 2 := by
  have hl := P.L_pos
  have ha := P.pos
  have hd : a * |x| ≤ 2 * b := by
    calc
      _ ≤ |s - t| * |x| := mul_le_mul_of_nonneg_right hst (abs_nonneg _)
      _ = |(y - t*x) - (y - s*x)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |y - t*x| + |y - s*x| := abs_sub _ _
      _ ≤ _ := by linarith
  have hy : |y| ≤ b + L * |x| := by
    calc
      _ = |(y - s*x) + s*x| := by rw [sub_add_cancel]
      _ ≤ |y - s*x| + |s*x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add hb (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have hby := mul_le_mul_of_nonneg_left hy ha.le
  have hdx := mul_le_mul_of_nonneg_left hd hl.le
  have hba := mul_le_of_le_one_left ((abs_nonneg _).trans hb) P.small
  unfold sep
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hby, hdx, hba, hd, (abs_nonneg _).trans hb]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chord_gain {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (q : ℝ × ℝ) (hq : |q.1| ≤ 1) :
    sep L a * gap (P.loc z) q ≤
      (∑ i ∈ P.labels, P.gain i (P.loc z) q) + L * (q.1 - (P.loc z).1)^2 := by
  have hl := P.L_pos
  have hs := P.slope_separates
    (P.transverse z hz z hz 0 1 (by decide))
    (P.slope_bound _ (P.through z hz 0).1 _ (P.horiz z hz))
    (P.gain_port hz 0 q hq) (P.gain_port hz 1 q hq)
  unfold gap
  linarith only [hs, mul_nonneg hl.le (sq_nonneg (q.1 - (P.loc z).1))]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem marked_strong {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (q : ℝ × ℝ) (hq : |q.1| ≤ 1) :
    sep L a * gap (P.loc z) q + (drift L - 3*L) * P.n * (q.1 - (P.loc z).1)^2 ≤
      chord (P.rank (P.loc z)) (P.rank q) (P.loc z) q := by
  apply le_trans _ (P.chord_lower (P.loc z) q (P.horiz z hz) hq)
  linarith only [P.chord_gain hz q hq,
    mul_nonneg (mul_nonneg P.L_pos.le (sub_nonneg.mpr (P.n_one hz)))
      (sq_nonneg (q.1 - (P.loc z).1)),
    mul_nonneg P.n_nonneg (sq_nonneg (q.2 - (P.loc z).2))]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem separated {z w : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (hw : w ∈ F.centers)
    (hne : z ≠ w) : sep L a ≤ gap (P.rank (P.loc z)) (P.rank (P.loc w)) := by
  have h : 0 ≤ drift L - 3*L := by unfold drift; nlinarith [P.one_le, sq_nonneg L]
  have hg := gap_pos (show P.loc z ≠ P.loc w from fun he => hne (P.inj hz hw he))
  apply le_of_mul_le_mul_right _ hg
  exact (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg h P.n_nonneg) (sq_nonneg ((P.loc w).1 - (P.loc z).1)))).trans
      ((P.marked_strong hz _ (P.horiz w hw)).trans (chord_le_gap _ _ _ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem loc_height {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) : |(P.loc z).2| ≤ L := by
  obtain ⟨hi, h⟩ := P.through z hz 0
  rw [← h]
  exact P.height_bound _ hi _ (P.horiz z hz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem alpha_bound (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) : |P.alpha i p| ≤ 1 := by
  obtain ⟨h, h'⟩ := step_bounds (P.residual i p)
  rwa [alpha, abs_of_nonneg h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_y_bound {p : ℝ × ℝ} (hp : |p.2| ≤ L) :
    |(P.rank p).2| ≤ (L+1)*P.n := by
  change |P.n * p.2 + ∑ i ∈ P.labels, P.alpha i p| ≤ _
  calc
    _ ≤ |P.n * p.2| + |∑ i ∈ P.labels, P.alpha i p| := abs_add_le _ _
    _ ≤ P.n * L + ∑ _i ∈ P.labels, (1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg P.n_nonneg]
      exact add_le_add (mul_le_mul_of_nonneg_left hp P.n_nonneg)
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => P.alpha_bound i p))
    _ = _ := by simp only [n, sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_x_bound {p : ℝ × ℝ} (hp : |p.1| ≤ 1) :
    |(P.rank p).1| ≤ (drift L+L)*P.n := by
  have hd : 0 ≤ drift L := by unfold drift; positivity
  change |drift L * P.n * p.1 - ∑ i ∈ P.labels, P.alpha i p * P.slope i p.1| ≤ _
  calc
    _ ≤ |drift L * P.n * p.1| + |∑ i ∈ P.labels, P.alpha i p * P.slope i p.1| := abs_sub _ _
    _ ≤ drift L * P.n + ∑ _i ∈ P.labels, L := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hd P.n_nonneg)]
      refine add_le_add (mul_le_of_le_one_right (mul_nonneg hd P.n_nonneg) hp)
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
      intro i hi
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (P.alpha_bound i p)).trans
        (P.slope_bound i hi _ hp)
    _ = _ := by simp only [n, sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_bound {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) :
    gap (0,0) (P.rank (P.loc z)) ≤ (drift L + 2*L + 1) * P.n := by
  simp only [gap, sub_zero]
  linarith only [P.rank_x_bound (p := P.loc z) (P.horiz z hz),
    P.rank_y_bound (p := P.loc z) (P.loc_height hz)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def along (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) : ℝ := (P.rank p).1 + P.slope i p.1 * (P.rank p).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem along_error (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1)
    (h : P.graph i p.1 = p.2) (h' : P.graph i q.1 = q.2) :
    |chord (P.rank p) (P.rank q) p q - (P.along i q - P.along i p) * (q.1-p.1)| ≤
      3 * L * (L+1) * P.n * (q.1-p.1)^2 := by
  have hl := P.L_pos
  have ht := P.taylor i hi _ _ hp hq
  rw [h, h'] at ht
  have h₁ := P.rank_y_bound (p := p) (h ▸ P.height_bound i hi _ hp)
  have h₂ := P.rank_y_bound (p := q) (h' ▸ P.height_bound i hi _ hq)
  have h₃ : |(P.rank q).2 - (P.rank p).2| ≤ 2 * ((L+1)*P.n) :=
    (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have he : chord (P.rank p) (P.rank q) p q -
      (P.along i q - P.along i p) * (q.1-p.1) =
      ((P.rank q).2 - (P.rank p).2) * (q.2-p.2-P.slope i p.1*(q.1-p.1)) -
      (P.rank q).2 * ((P.slope i q.1 - P.slope i p.1) * (q.1-p.1)) := by
    unfold chord along
    ring
  have he' : |(P.slope i q.1 - P.slope i p.1) * (q.1-p.1)| ≤ L * (q.1-p.1)^2 := by
    rw [abs_mul, ← sq_abs (q.1 - p.1), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.slope_lip i hi _ _ hp hq) (abs_nonneg _)
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul (P.rank q).2]
  apply (add_le_add (mul_le_mul h₃ ht (abs_nonneg _) (by have := P.n_nonneg; positivity))
     (mul_le_mul h₂ he' (abs_nonneg _) (by have := P.n_nonneg; positivity))).trans
  exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem along_step (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) {z w : (EuclideanSpace ℝ (Fin 2))}
    (hz : z ∈ F.centers) (hw : w ∈ F.centers)
    (h : P.graph i (P.loc z).1 = (P.loc z).2)
    (h' : P.graph i (P.loc w).1 = (P.loc w).2)
    (hx : (P.loc z).1 < (P.loc w).1) :
    sep L a ≤ P.along i (P.loc w) - P.along i (P.loc z) := by
  have hd : 0 ≤ drift L - 3*L - 3*L*(L+1) := by
    unfold drift
    nlinarith [P.one_le, sq_nonneg L]
  have hgap : (P.loc w).1 - (P.loc z).1 ≤ gap (P.loc z) (P.loc w) :=
    (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  linarith only [P.marked_strong hz _ (P.horiz w hw),
    (abs_le.mp (P.along_error i hi _ _ (P.horiz z hz) (P.horiz w hw) h h')).2,
    mul_le_mul_of_nonneg_left hgap P.sep_pos.le,
    mul_nonneg (mul_nonneg hd P.n_nonneg) (sq_nonneg ((P.loc w).1 - (P.loc z).1))]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem along_lip (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) (hy : |q.2| ≤ L) :
    |P.along i q - P.along i p| ≤ (L + 2 * L * (L+1)) * gap (P.rank p) (P.rank q) := by
  have hl := P.L_pos
  have hn := P.n_nonneg
  have he : P.along i q - P.along i p =
      ((P.rank q).1 - (P.rank p).1 + P.slope i p.1 * ((P.rank q).2 - (P.rank p).2)) +
      (P.slope i q.1 - P.slope i p.1) * (P.rank q).2 := by
    unfold along
    ring
  have hi₀ : P.n * |q.1-p.1| ≤ 2 * gap (P.rank p) (P.rank q) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (q.2-p.2))) hn).trans
      (P.inverse_lip p q hp hq)
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right (P.slope_bound i hi _ hp)
    (abs_nonneg ((P.rank q).2 - (P.rank p).2))
  have h₂ := mul_le_mul (P.slope_lip i hi _ _ hp hq) (P.rank_y_bound hy)
    (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hi₀ (show 0 ≤ L * (L+1) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right P.one_le (abs_nonneg ((P.rank q).1 - (P.rank p).1))
  unfold gap at h₃ ⊢
  linarith only [h₁, h₂, h₃, h₄]
end GraphPatch
end OrchardTriple.FiniteRank
end
end SourceFiniteRank
section SourceFiniteBudget
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_change {a b : ℝ} (h : step a ≠ step b) :
    (a ≤ 0 ∧ 0 ≤ b) ∨ (b ≤ 0 ∧ 0 ≤ a) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases le_or_gt 0 b with hb | hb
    · exact Or.inl ⟨ha.le, hb⟩
    · exact (h (by rw [step, if_pos ha, step, if_pos hb])).elim
  · subst a
    rcases le_total b 0 with hb | hb
    · exact Or.inr ⟨hb, le_rfl⟩
    · exact Or.inl ⟨le_rfl, hb⟩
  · rcases le_or_gt b 0 with hb | hb
    · exact Or.inr ⟨hb, ha.le⟩
    · exact (h (by rw [step, if_neg ha.not_gt, if_neg ha.ne',
        step, if_neg hb.not_gt, if_neg hb.ne'])).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_jump {x y r : ℝ} (hxy : x < y) (hx : x ≤ r) (hy : r ≤ y) :
    1 ≤ 2 * (step (y-r) - step (x-r)) := by
  rcases hx.eq_or_lt with he | h
  · subst r
    rw [sub_self, step_zero, step, if_neg (sub_pos.mpr hxy).not_gt, if_neg (sub_pos.mpr hxy).ne']
    norm_num
  · have hb := step_mono (sub_nonneg.mpr hy)
    rw [step_zero] at hb
    rw [show step (x-r) = 0 by rw [step, if_pos (sub_neg.mpr h)]]
    linarith
namespace GraphPatch
variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def site (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ × ℝ := (x, P.graph i x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def track (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) := P.rank (P.site i x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem site_port {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) (r : Fin 3) :
    P.site (port F r z) (P.loc z).1 = P.loc z := by
  exact Prod.ext rfl (P.through z hz r).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem graph_lip (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |P.graph i y - P.graph i x| ≤ 3 * L * |y-x| := by
  have ht := P.taylor i hi _ _ hx hy
  have hb : |y-x| ≤ 2 := (abs_sub y x).trans (by linarith)
  have he : (y-x)^2 ≤ 2 * |y-x| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hs : |P.slope i x * (y-x)| ≤ L * |y-x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (P.slope_bound i hi x hx) (abs_nonneg _)
  have hh := abs_sub_le (P.graph i y - P.graph i x) (P.slope i x * (y-x)) 0
  rw [sub_zero, sub_zero] at hh
  linarith only [ht, hh, hs, mul_le_mul_of_nonneg_left he P.L_pos.le]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem graph_continuous (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) :
    ContinuousOn (P.graph i) (Set.Icc (-1) 1) := by
  have hl := P.L_pos
  suffices LipschitzOnWith ⟨3 * L, by positivity⟩ (P.graph i) (Set.Icc (-1) 1) from
    this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact P.graph_lip i hi (abs_le.mpr hy) (abs_le.mpr hx)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def crossingSet (i j : (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {x : ℝ | |x| ≤ 1 ∧ P.graph i x = P.graph j x}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem crossingSet_finite {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    (hne : i ≠ j) : (P.crossingSet i j).Finite := by
  by_contra hf
  obtain ⟨T, ht, he⟩ := (Set.not_finite.mp hf).exists_subset_card_eq 3
  have hb := P.pair i hi j hj hne T (fun _ hx => ht hx)
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def crossings (i j : (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  if h : i ∈ P.labels ∧ j ∈ P.labels ∧ i ≠ j then
    (P.crossingSet_finite h.1 h.2.1 h.2.2).toFinset else ∅
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem crossings_card (i j : (EuclideanSpace ℝ (Fin 2))) : (P.crossings i j).card ≤ 2 := by
  unfold crossings
  split
  next h =>
    apply P.pair i h.1 j h.2.1 h.2.2
    exact fun _ hx => (P.crossingSet_finite h.1 h.2.1 h.2.2).mem_toFinset.mp hx
  next => simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem alpha_change {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y)
    (hc : P.alpha j (P.site i x) ≠ P.alpha j (P.site i y)) :
    ∃ r ∈ P.crossings i j, x ≤ r ∧ r ≤ y := by
  have hne : i ≠ j := by
    rintro rfl
    simp [alpha, residual, site] at hc
  have hs := Set.Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
  have ht := ((P.graph_continuous i hi).sub (P.graph_continuous j hj)).mono hs
  have h₀ : 0 ∈ (P.graph i - P.graph j) '' Set.Icc x y := by
    rcases step_change hc with h | h
    · exact intermediate_value_Icc hxy ht h
    · exact intermediate_value_Icc' hxy ht h
  obtain ⟨r, hr, h₁⟩ := h₀
  refine ⟨r, ?_, hr⟩
  rw [crossings, dif_pos ⟨hi,hj,hne⟩, Set.Finite.mem_toFinset]
  exact ⟨abs_le.mpr (hs hr), sub_eq_zero.mp h₁⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def toll (i j : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ := ∑ r ∈ P.crossings i j, 2 * step (x-r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem toll_bounds (i j : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    0 ≤ P.toll i j x ∧ P.toll i j x ≤ 4 := by
  constructor
  · exact sum_nonneg fun r _ => mul_nonneg (by norm_num) (step_bounds _).1
  · calc
      _ ≤ ∑ _r ∈ P.crossings i j, (2 : ℝ) := sum_le_sum fun r _ =>
        mul_le_of_le_one_right (by norm_num) (step_bounds _).2
      _ = ((P.crossings i j).card : ℝ) * 2 := by simp
      _ ≤ _ := by
        have h : ((P.crossings i j).card : ℝ) ≤ 2 := by exact_mod_cast P.crossings_card i j
        linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem alpha_variation {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |P.alpha j (P.site i y) - P.alpha j (P.site i x)| ≤ P.toll i j y - P.toll i j x := by
  have hstep (r : ℝ) : 0 ≤ 2 * step (y-r) - 2 * step (x-r) := by
    have := step_mono (show x-r ≤ y-r by linarith)
    linarith
  rw [toll, toll, ← sum_sub_distrib]
  by_cases he : P.alpha j (P.site i x) = P.alpha j (P.site i y)
  · rw [he, sub_self, abs_zero]
    exact sum_nonneg (fun r _ => hstep r)
  obtain ⟨r, hr, h₁, h₂⟩ := P.alpha_change hi hj hx hy hxy he
  apply le_trans _ (single_le_sum (f := fun t => 2 * step (y-t) - 2 * step (x-t))
    (fun t _ => hstep t) hr)
  have hlt : x < y := hxy.lt_of_ne (by rintro rfl; exact he rfl)
  have h := step_jump hlt h₁ h₂
  rw [mul_sub] at h
  apply le_trans _ h
  unfold alpha
  obtain ⟨h₃, h₄⟩ := step_bounds (P.residual j (P.site i x))
  obtain ⟨h₅, h₆⟩ := step_bounds (P.residual j (P.site i y))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem alphaSlope_variation {i j : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) (hj : j ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |P.alpha j (P.site i y) * P.slope j y - P.alpha j (P.site i x) * P.slope j x| ≤
      L * (P.toll i j y - P.toll i j x) + L * (y-x) := by
  have he : P.alpha j (P.site i y) * P.slope j y - P.alpha j (P.site i x) * P.slope j x =
      P.slope j y * (P.alpha j (P.site i y) - P.alpha j (P.site i x)) +
      P.alpha j (P.site i x) * (P.slope j y - P.slope j x) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply add_le_add
  · exact mul_le_mul (P.slope_bound _ hj _ hy) (P.alpha_variation hi hj hx hy hxy)
      (abs_nonneg _) P.L_pos.le
  · have hs := P.slope_lip j hj _ _ hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hs
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.alpha_bound _ _)).trans hs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def charges (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ := ∑ j ∈ P.labels, P.toll i j x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem charges_bounds (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    0 ≤ P.charges i x ∧ P.charges i x ≤ 4 * P.n := by
  refine ⟨sum_nonneg (fun j _ => (P.toll_bounds i j x).1), ?_⟩
  apply (sum_le_sum (s := P.labels) (fun j _ => (P.toll_bounds i j x).2)).trans
  simp [n, mul_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem track_y_variation {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |(P.track i y).2 - (P.track i x).2| ≤
      P.n * (3 * L * (y-x)) + (P.charges i y - P.charges i x) := by
  have hg := P.graph_lip i hi hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hg
  change |(P.n * P.graph i y + ∑ j ∈ P.labels, P.alpha j (P.site i y)) -
      (P.n * P.graph i x + ∑ j ∈ P.labels, P.alpha j (P.site i x))| ≤ _
  rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, charges, charges, ← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg P.n_nonneg]
  exact add_le_add (mul_le_mul_of_nonneg_left hg P.n_nonneg)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hj => P.alpha_variation hi hj hx hy hxy))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem track_x_variation {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    |(P.track i y).1 - (P.track i x).1| ≤
      drift L * P.n * (y-x) + (L * (P.charges i y - P.charges i x) + P.n * (L * (y-x))) := by
  have hd : 0 ≤ drift L := by unfold drift; positivity
  change |(drift L * P.n * y - ∑ j ∈ P.labels, P.alpha j (P.site i y) * P.slope j y) -
      (drift L * P.n * x - ∑ j ∈ P.labels, P.alpha j (P.site i x) * P.slope j x)| ≤ _
  rw [sub_sub_sub_comm, ← mul_sub, ← sum_sub_distrib]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hd P.n_nonneg) (sub_nonneg.mpr hxy))]
  apply add_le_add_right
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := P.labels) (fun _ hj => P.alphaSlope_variation hi hj hx hy hxy)).trans
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact le_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def budget (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) : ℝ :=
  (drift L + 4*L) * P.n * x + (L+1) * P.charges i x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem track_variation {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    gap (P.track i x) (P.track i y) ≤ P.budget i y - P.budget i x := by
  unfold gap budget
  linarith only [P.track_x_variation hi hx hy hxy, P.track_y_variation hi hx hy hxy]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem budget_bound (i : (EuclideanSpace ℝ (Fin 2))) (x : ℝ) (hx : |x| ≤ 1) :
    |P.budget i x| ≤ (drift L + 8*L + 4)*P.n := by
  have hl := P.L_pos
  have h₀ : 0 ≤ drift L := by unfold drift; positivity
  have hn := P.n_nonneg
  unfold budget
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (drift L + 4 * L)*P.n by positivity),
    abs_of_nonneg (mul_nonneg (show 0 ≤ L+1 by positivity) (P.charges_bounds i x).1)]
  have he := mul_le_of_le_one_right (show 0 ≤ (drift L + 4 * L)*P.n by positivity) hx
  linarith only [he, mul_le_mul_of_nonneg_left (P.charges_bounds i x).2
    (show 0 ≤ L + 1 by positivity)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem budget_mono (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) :
    MonotoneOn (P.budget i) (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  exact sub_nonneg.mp ((gap_nonneg _ _).trans
    (P.track_variation hi (abs_le.mpr hx) (abs_le.mpr hy) hxy))
end GraphPatch
end OrchardTriple.FiniteRank
end
end SourceFiniteBudget
section SourceFiniteGrid
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Index := ℤ × ℤ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def box (p : Index) (k : ℕ) : Finset Index :=
  Icc (p.1 - k) (p.1 + k) ×ˢ Icc (p.2 - k) (p.2 + k)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_box {p q : Index} {k : ℕ} :
    q ∈ box p k ↔
      (p.1 - ↑k ≤ q.1 ∧ q.1 ≤ p.1 + ↑k) ∧ (p.2 - ↑k ≤ q.2 ∧ q.2 ≤ p.2 + ↑k) := by
  simp only [box, mem_product, mem_Icc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem center_mem_box (p : Index) (k : ℕ) : p ∈ box p k := by
  rw [mem_box]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_box_comm {p q : Index} {k : ℕ} : p ∈ box q k ↔ q ∈ box p k := by
  rw [mem_box, mem_box]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_box_add {p q r : Index} {j k : ℕ} (h : p ∈ box q j) (h' : q ∈ box r k) :
    p ∈ box r (j+k) := by
  rw [mem_box] at h h' ⊢
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem box_mono {p : Index} {j k : ℕ} (h : j ≤ k) : box p j ⊆ box p k := by
  intro q hq
  rw [mem_box] at hq ⊢
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem card_box (p : Index) (k : ℕ) : (box p k).card = (2*k+1)^2 := by
  rw [box, card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_comm (p q : ℝ × ℝ) : gap p q = gap q p := by
  rw [gap, gap, abs_sub_comm q.1, abs_sub_comm q.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_triangle (p q r : ℝ × ℝ) : gap p r ≤ gap p q + gap q r := by
  unfold gap
  linarith only [abs_sub_le r.1 q.1 p.1, abs_sub_le r.2 q.2 p.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_fst (p q : ℝ × ℝ) : |q.1 - p.1| ≤ gap p q :=
  le_add_of_nonneg_right (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_snd (p q : ℝ × ℝ) : |q.2 - p.2| ≤ gap p q :=
  le_add_of_nonneg_left (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lattice (h : ℝ) (p : Index) : ℝ × ℝ := (h * p.1, h * p.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cell (h : ℝ) (p : ℝ × ℝ) : Index := (⌊p.1 / h⌋, ⌊p.2 / h⌋)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem floor_close {x y : ℝ} (he : ⌊x⌋ = ⌊y⌋) : |y-x| < 1 := by
  have ha := Int.floor_le x
  have hb := Int.lt_floor_add_one x
  rw [he] at ha hb
  exact abs_lt.mpr ⟨by linarith only [hb, Int.floor_le y],
    by linarith only [ha, Int.lt_floor_add_one y]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem floor_cell {h : ℝ} (hh : 0 < h) {x y : ℝ} (he : ⌊x/h⌋ = ⌊y/h⌋) :
    |y-x| < h := by
  have ht := floor_close he
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_iff₀ hh, one_mul] at ht
  exact ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cell_gap {h : ℝ} (hh : 0 < h) {p q : ℝ × ℝ} (he : cell h p = cell h q) :
    gap p q < 2 * h := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  unfold gap
  linarith only [floor_cell hh h₁, floor_cell hh h₂]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cell_error {h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) :
    gap (lattice h (cell h p)) p < 2 * h := by
  apply cell_gap hh
  simp only [lattice, cell, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_box_of_gap {h : ℝ} (hh : 0 < h) {p q : Index} {r : ℝ}
    (hn : gap (lattice h p) (lattice h q) ≤ r) :
    q ∈ box p ⌈r/h⌉₊ := by
  have aux (i j : ℤ) (he : |h * j - h * i| ≤ r) :
      i - (⌈r/h⌉₊ : ℤ) ≤ j ∧ j ≤ i + (⌈r/h⌉₊ : ℤ) := by
    rw [← mul_sub, abs_mul, abs_of_pos hh] at he
    have hc := (le_div_iff₀' hh).mpr he
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hc.trans (Nat.le_ceil _))
    exact ⟨by exact_mod_cast (show (i : ℝ) - ↑⌈r/h⌉₊ ≤ ↑j by linarith),
      by exact_mod_cast (show (j : ℝ) ≤ ↑i + ↑⌈r/h⌉₊ by linarith)⟩
  exact mem_box.mpr ⟨aux _ _ ((gap_fst _ _).trans hn), aux _ _ ((gap_snd _ _).trans hn)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem card_of_diameter {h : ℝ} (hh : 0 < h) {S : Finset Index} {r : ℝ}
    (hn : ∀ p ∈ S, ∀ q ∈ S, gap (lattice h p) (lattice h q) ≤ r) :
    S.card ≤ (2 * ⌈r/h⌉₊ + 1)^2 := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  · rw [← card_box p]
    exact card_le_card (fun q hq => mem_box_of_gap hh (hn p hp q hq))
namespace GraphPatch
variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def siteIndex (z : (EuclideanSpace ℝ (Fin 2))) : Index := cell (sep L a / 2) (P.rank (P.loc z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem siteIndex_inj : Set.InjOn P.siteIndex ↑F.centers := by
  intro x hx y hy he
  by_contra hne
  have hlt := cell_gap (half_pos P.sep_pos) he
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hlt
  exact (P.separated hx hy hne).not_gt hlt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def outer (L a : ℝ) : ℕ := ⌈(drift L + 2*L + 1)/(sep L a / 2)⌉₊ + 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem siteIndex_mem {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) :
    P.siteIndex z ∈ box (0,0) (outer L a * P.labels.card) := by
  let h := sep L a / 2
  have hh : 0 < h := half_pos P.sep_pos
  let u := P.rank (P.loc z)
  have he := cell_error hh u
  rw [gap_comm] at he
  have h₀ : lattice h (0,0) = (0,0) := by simp [lattice]
  have hb : gap (lattice h (0,0)) (lattice h (P.siteIndex z)) ≤
      (drift L + 2*L + 1) * P.n + 2*h := by
    rw [h₀]
    exact (gap_triangle _ u _).trans (add_le_add (P.rank_bound hz) he.le)
  apply box_mono _ (mem_box_of_gap hh hb)
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ hh]
  have h₁ := (div_le_iff₀ hh).mp (Nat.le_ceil ((drift L + 2*L + 1)/h))
  have h₂ := mul_le_mul_of_nonneg_right h₁ P.n_nonneg
  have h₃ := mul_le_mul_of_nonneg_right (P.n_one hz) hh.le
  unfold outer
  push_cast
  change _ ≤ (↑⌈(drift L + 2*L + 1)/h⌉₊ + 2) * P.n * h
  linarith only [h₂, h₃]
end GraphPatch
end OrchardTriple.FiniteRank
end
end SourceFiniteGrid
section SourceFiniteTrack
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace GraphPatch
variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def near (h r : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) (q : Index) : Prop :=
  ∃ x : ℝ, |x| ≤ 1 ∧ gap (lattice h q) (P.track i x) ≤ r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def nearBin (h r : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) (b : ℤ) (q : Index) : Prop :=
  ∃ x : ℝ, |x| ≤ 1 ∧ gap (lattice h q) (P.track i x) ≤ r ∧ ⌊P.budget i x⌋ = b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem same_bin {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : ⌊P.budget i x⌋ = ⌊P.budget i y⌋) : gap (P.track i x) (P.track i y) ≤ 1 := by
  rcases le_total x y with hxy | hyx
  · exact (P.track_variation hi hx hy hxy).trans ((le_abs_self _).trans (floor_close he).le)
  · rw [gap_comm]
    exact (P.track_variation hi hy hx hyx).trans ((le_abs_self _).trans (floor_close he.symm).le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bin_diameter {h r : ℝ} {i : (EuclideanSpace ℝ (Fin 2))} (hi : i ∈ P.labels) {b : ℤ} {p q : Index}
    (hp : P.nearBin h r i b p) (hq : P.nearBin h r i b q) :
    gap (lattice h p) (lattice h q) ≤ 2*r + 1 := by
  obtain ⟨x,hx,h₁,he⟩ := hp
  obtain ⟨y,hy,h₂,he'⟩ := hq
  rw [gap_comm] at h₂
  have hb := P.same_bin hi hx hy (he.trans he'.symm)
  linarith only [h₁, h₂, hb, gap_triangle (lattice h p) (P.track i x) (P.track i y),
    gap_triangle (lattice h p) (P.track i y) (lattice h q)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cap (L : ℝ) : ℕ := ⌈drift L + 8*L + 4⌉₊
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bins : Finset ℤ :=
  Icc (-((cap L * P.labels.card : ℕ) : ℤ)) (cap L * P.labels.card : ℕ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem budget_mem (i : (EuclideanSpace ℝ (Fin 2))) {x : ℝ} (hx : |x| ≤ 1) : ⌊P.budget i x⌋ ∈ P.bins := by
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (drift L + 8*L + 4)) P.n_nonneg
  have hb : |P.budget i x| ≤ ((cap L * P.labels.card : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact (P.budget_bound i _ hx).trans hc
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rw [bins, mem_Icc, Int.le_floor]
  refine ⟨by push_cast at *; exact hl, ?_⟩
  have he := (Int.floor_le _).trans hu
  exact_mod_cast he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem card_bins (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels) :
    P.bins.card ≤ (2 * cap L + 1) * P.labels.card := by
  have hpos := card_pos.mpr (show P.labels.Nonempty from ⟨i,hi⟩)
  rw [bins, Int.card_Icc, add_mul, one_mul, mul_assoc]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def countBound (L h r : ℝ) : ℕ :=
  (2 * cap L + 1) * (2 * ⌈(2*r+1)/h⌉₊ + 1)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_count {h : ℝ} (hh : 0 < h) (r : ℝ) (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (T : Finset Index) :
    (T.filter (P.near h r i)).card ≤ countBound L h r * P.labels.card := by
  have hs : T.filter (P.near h r i) ⊆ P.bins.biUnion fun b => T.filter (P.nearBin h r i b) := by
    intro q hq
    obtain ⟨hq,x,hx,hg⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨_, P.budget_mem i hx, mem_filter.mpr ⟨hq,x,hx,hg,rfl⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _b ∈ P.bins, (2 * ⌈(2*r+1)/h⌉₊ + 1)^2 := by
      apply sum_le_sum
      intro b _
      apply card_of_diameter hh
      intro p hp q hq
      exact P.bin_diameter hi (mem_filter.mp hp).2 (mem_filter.mp hq).2
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, countBound]
      have ht := Nat.mul_le_mul_right ((2 * ⌈(2*r+1)/h⌉₊ + 1)^2) (P.card_bins i hi)
      exact ht.trans (le_of_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def visible (h r : ℝ) (q : Index) : ℕ := (P.labels.filter fun i => P.near h r i q).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_visible {h : ℝ} (hh : 0 < h) (r : ℝ) (T : Finset Index) :
    ∑ q ∈ T, P.visible h r q ≤ countBound L h r * P.labels.card ^ 2 := by
  simp only [visible, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ P.labels, countBound L h r * P.labels.card := by
      apply sum_le_sum
      intro i hi
      simpa only [card_filter] using P.near_count hh r i hi T
    _ = _ := by rw [sum_const, smul_eq_mul]; ring
end GraphPatch
end OrchardTriple.FiniteRank
end
end SourceFiniteTrack
section SourceFiniteChains
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Flag (F : Family) := ↥F.centers × Fin 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def label {F : Family} (f : Flag F) : (EuclideanSpace ℝ (Fin 2)) := port F f.2 f.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem card_flags (F : Family) : Fintype.card (Flag F) = F.centers.card * 3 := by
  simp [Flag]
namespace GraphPatch
variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def abscissa (f : Flag F) : ℝ := (P.loc f.1).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagRank (f : Flag F) : ℝ × ℝ := P.rank (P.loc f.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_label (f : Flag F) : label f ∈ P.labels := (P.through _ f.1.2 f.2).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_hit (f : Flag F) : P.graph (label f) (P.abscissa f) = (P.loc f.1).2 :=
  (P.through _ f.1.2 f.2).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_bound (f : Flag F) : |P.abscissa f| ≤ 1 := P.horiz _ f.1.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_track (f : Flag F) : P.track (label f) (P.abscissa f) = P.flagRank f := by
  change P.rank (P.site (port F f.2 f.1) (P.loc f.1).1) = _
  rw [P.site_port f.1.2]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flags_eq {f g : Flag F} (he : label f = label g) (hx : P.abscissa f = P.abscissa g) :
    f = g := by
  have ht := P.flag_hit f
  rw [he, hx] at ht
  have hy : (P.loc f.1).2 = (P.loc g.1).2 := ht.symm.trans (P.flag_hit g)
  have hz : f.1 = g.1 := Subtype.ext (P.inj f.1.2 g.1.2 (Prod.ext hx hy))
  apply Prod.ext hz
  by_contra hn
  have h := P.transverse _ f.1.2 _ g.1.2 f.2 g.2 hn
  change a ≤ |P.slope (label f) (P.abscissa f) - P.slope (label g) (P.abscissa g)| at h
  rw [he, hx, sub_self, abs_zero] at h
  exact P.pos.not_ge h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def xs (i : (EuclideanSpace ℝ (Fin 2))) : Finset ℝ := (univ.filter fun f : Flag F => label f = i).image P.abscissa
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_xs {i : (EuclideanSpace ℝ (Fin 2))} {x : ℝ} :
    x ∈ P.xs i ↔ ∃ f : Flag F, label f = i ∧ P.abscissa f = x := by
  simp [xs]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem abscissa_mem (f : Flag F) : P.abscissa f ∈ P.xs (label f) :=
  P.mem_xs.mpr ⟨f,rfl,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Slot := Σ i : ↥P.labels, Fin (P.xs i).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slotX (s : P.Slot) : ℝ := ((P.xs s.1).orderEmbOfFin rfl) s.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slotOf (f : Flag F) : P.Slot :=
  ⟨⟨label f, P.flag_label f⟩,
    ((P.xs (label f)).orderIsoOfFin rfl).symm ⟨P.abscissa f, P.abscissa_mem f⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slot_label (f : Flag F) : (P.slotOf f).1.val = label f := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slot_abscissa (f : Flag F) : P.slotX (P.slotOf f) = P.abscissa f := by
  exact congrArg Subtype.val (((P.xs (label f)).orderIsoOfFin rfl).apply_symm_apply
    ⟨P.abscissa f, P.abscissa_mem f⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slot_ext {s t : P.Slot} (hi : s.1.val = t.1.val) (hx : P.slotX s = P.slotX t) :
    s = t := by
  rcases s with ⟨i,s⟩
  rcases t with ⟨j,t⟩
  have he : i = j := Subtype.ext hi
  subst j
  have := ((P.xs i).orderEmbOfFin rfl).injective hx
  exact congrArg (Sigma.mk i) this
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slot_bijective : Function.Bijective P.slotOf := by
  constructor
  · intro f g h
    apply P.flags_eq
    · exact congrArg (fun s : P.Slot => s.1.val) h
    · rw [← P.slot_abscissa f, ← P.slot_abscissa g, h]
  · intro s
    have hm : P.slotX s ∈ P.xs s.1 := (P.xs s.1).orderEmbOfFin_mem rfl s.2
    obtain ⟨f,hi,hx⟩ := P.mem_xs.mp hm
    exact ⟨f, P.slot_ext hi ((P.slot_abscissa f).trans hx)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rowOrder : Flag F ≃ P.Slot := Equiv.ofBijective P.slotOf P.slot_bijective
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shiftSlots : Equiv.Perm P.Slot := Equiv.sigmaCongrRight
  (fun i : ↥P.labels => finRotate (P.xs i).card)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def succFlag : Equiv.Perm (Flag F) :=
  P.rowOrder.trans (P.shiftSlots.trans P.rowOrder.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem succ_slot (f : Flag F) :
    P.slotOf (P.succFlag f) = P.shiftSlots (P.slotOf f) :=
  P.rowOrder.apply_symm_apply (P.shiftSlots (P.rowOrder f))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem succ_label (f : Flag F) : label (P.succFlag f) = label f := by
  rw [← P.slot_label, P.succ_slot]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ordinal (f : Flag F) : ℕ := (P.slotOf f).2.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordinal_lt (f : Flag F) : P.ordinal f < (P.xs (label f)).card :=
  (P.slotOf f).2.isLt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordinal_lt_iff {f g : Flag F} (he : label f = label g) :
    P.ordinal f < P.ordinal g ↔ P.abscissa f < P.abscissa g := by
  rw [← P.slot_abscissa f, ← P.slot_abscissa g]
  have h : (P.slotOf f).1 = (P.slotOf g).1 := Subtype.ext he
  unfold ordinal
  generalize P.slotOf f = a₁ at h ⊢
  generalize P.slotOf g = a₂ at h ⊢
  rcases a₁ with ⟨i,k⟩
  rcases a₂ with ⟨j,l⟩
  change i = j at h
  subst j
  exact ((P.xs i).orderEmbOfFin rfl).lt_iff_lt.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordinal_inj {f g : Flag F} (he : label f = label g)
    (hx : P.ordinal f = P.ordinal g) : f = g := by
  apply P.flags_eq he
  have h₁ := (P.ordinal_lt_iff he).not
  have h₂ := (P.ordinal_lt_iff he.symm).not
  exact le_antisymm (not_lt.mp (h₂.mp (by omega))) (not_lt.mp (h₁.mp (by omega)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def closing : Finset (Flag F) := univ.filter fun f => P.ordinal f + 1 = (P.xs (label f)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_closing {f : Flag F} :
    f ∈ P.closing ↔ P.ordinal f + 1 = (P.xs (label f)).card := by simp [closing]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem closing_bound : P.closing.card ≤ P.labels.card := by
  apply card_le_card_of_injOn label (fun f _ => P.flag_label f)
  intro f hf g hg he
  have h₁ := P.mem_closing.mp hf
  have h₂ := P.mem_closing.mp hg
  rw [he] at h₁
  exact P.ordinal_inj he (by omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem next_index {n : ℕ} (i : Fin n) (h : i.val + 1 ≠ n) :
    (finRotate n i).val = i.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hn : i ≠ Fin.last n := by
      intro hi
      apply h
      rw [hi]
      rfl
    rw [finRotate_apply, Fin.val_add_one, if_neg hn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem next_ordinal {f : Flag F} (h : f ∉ P.closing) :
    P.ordinal (P.succFlag f) = P.ordinal f + 1 := by
  rw [P.mem_closing] at h
  unfold ordinal
  rw [P.succ_slot]
  exact next_index (P.slotOf f).2 h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem next_lt {f : Flag F} (h : f ∉ P.closing) :
    P.abscissa f < P.abscissa (P.succFlag f) := by
  rw [← P.ordinal_lt_iff (P.succ_label f).symm, P.next_ordinal h]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def credit (f : Flag F) : ℝ := P.budget (label f) (P.abscissa f)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem credit_bound (f : Flag F) :
    |P.credit f| ≤ (drift L + 8*L + 4) * P.n :=
  P.budget_bound _ _ (P.flag_bound f)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_gap {f g : Flag F} (he : label f = label g) (hx : P.abscissa f ≤ P.abscissa g) :
    gap (P.flagRank f) (P.flagRank g) ≤ P.credit g - P.credit f := by
  rw [← P.flag_track f, ← P.flag_track g, credit, credit, he]
  exact P.track_variation (P.flag_label g) (P.flag_bound _) (P.flag_bound _) hx
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_distance {f g : Flag F} (he : label f = label g) :
    gap (P.flagRank f) (P.flagRank g) ≤ 2 * (drift L + 8*L + 4) * P.n := by
  rcases le_total (P.abscissa f) (P.abscissa g) with h | h
  · have hb := (P.flag_gap he h).trans (le_abs_self _)
    linarith only [hb, abs_sub (P.credit g) (P.credit f), P.credit_bound g, P.credit_bound f]
  · rw [gap_comm]
    have hb := (P.flag_gap he.symm h).trans (le_abs_self _)
    linarith only [hb, abs_sub (P.credit f) (P.credit g), P.credit_bound f, P.credit_bound g]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linkCost (f : Flag F) : ℝ := gap (P.flagRank f) (P.flagRank (P.succFlag f))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem link_charge (f : Flag F) : P.linkCost f ≤
    P.credit (P.succFlag f) - P.credit f +
      if f ∈ P.closing then 4 * (drift L + 8*L + 4) * P.n else 0 := by
  unfold linkCost
  split
  next =>
    linarith only [P.flag_distance (P.succ_label f).symm, (abs_le.mp (P.credit_bound f)).2,
      (abs_le.mp (P.credit_bound (P.succFlag f))).1]
  next h =>
    rw [add_zero]
    exact P.flag_gap (P.succ_label f).symm (P.next_lt h).le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_linkCost :
    ∑ f : Flag F, P.linkCost f ≤ 4 * (drift L + 8*L + 4) * P.n^2 := by
  apply (sum_le_sum (s := univ) (fun f _ => P.link_charge f)).trans
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp P.succFlag P.credit, sub_self, zero_add,
    ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hl := P.L_pos
  have hd : 0 ≤ drift L := by unfold drift; positivity
  have hn := P.n_nonneg
  have hc : (P.closing.card : ℝ) ≤ P.n := Nat.cast_le.mpr P.closing_bound
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def projected (f : Flag F) : ℝ := P.along (label f) (P.loc f.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projected_step {f : Flag F} (h : f ∉ P.closing) :
    sep L a ≤ P.projected (P.succFlag f) - P.projected f := by
  have he := P.flag_hit (P.succFlag f)
  rw [P.succ_label] at he
  rw [projected, projected, P.succ_label]
  exact P.along_step _ (P.flag_label f) f.1.2 (P.succFlag f).1.2 (P.flag_hit f) he (P.next_lt h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem walk (f : Flag F) (k : ℕ) (hk : P.ordinal f + k < (P.xs (label f)).card) :
    let g := (P.succFlag ^ k) f
    label g = label f ∧ P.ordinal g = P.ordinal f + k ∧
      k * sep L a ≤ P.projected g - P.projected f := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g := (P.succFlag ^ k) f
    obtain ⟨hl, ho, hp⟩ := ih (by omega)
    have h : g ∉ P.closing := by
      rw [P.mem_closing, hl, ho]
      omega
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨(P.succ_label _).trans hl, ?_, ?_⟩
    · rw [P.next_ordinal h, ho]
      omega
    · rw [Nat.cast_succ]
      have hs := P.projected_step h
      unfold g at hs
      linarith only [hs, hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem walk_to {f g : Flag F} (he : label f = label g) (ho : P.ordinal f ≤ P.ordinal g) :
    (P.succFlag ^ (P.ordinal g - P.ordinal f)) f = g ∧
    ((P.ordinal g - P.ordinal f : ℕ) : ℝ) * sep L a ≤ P.projected g - P.projected f := by
  have hk := P.ordinal_lt g
  rw [← he] at hk
  obtain ⟨hl, hi, hstep⟩ := P.walk f (P.ordinal g - P.ordinal f) (by omega)
  have he' := P.ordinal_inj (hl.trans he) (show
      P.ordinal ((P.succFlag ^ (P.ordinal g - P.ordinal f)) f) = P.ordinal g by omega)
  rw [he'] at hstep
  exact ⟨he', hstep⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordinal_bound {f g : Flag F} (he : label f = label g) :
    ((P.ordinal g - P.ordinal f : ℕ) : ℝ) * sep L a ≤
    (L + 2 * L * (L+1)) * gap (P.flagRank f) (P.flagRank g) := by
  rcases le_total (P.ordinal f) (P.ordinal g) with ho | ho
  · apply (P.walk_to he ho).2.trans
    apply (le_abs_self _).trans
    rw [projected, projected, he]
    exact P.along_lip _ (P.flag_label g) _ _ (P.horiz _ f.1.2)
      (P.horiz _ g.1.2) (P.loc_height g.1.2)
  · rw [Nat.sub_eq_zero_of_le ho, Nat.cast_zero, zero_mul]
    have := P.L_pos
    exact mul_nonneg (by positivity) (gap_nonneg _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem abscissa_inverse (f g : Flag F) :
    P.n * |P.abscissa g - P.abscissa f| ≤ 2 * gap (P.flagRank f) (P.flagRank g) :=
  (mul_le_mul_of_nonneg_left (gap_fst _ _) P.n_nonneg).trans
    (P.inverse_lip _ _ (P.horiz _ f.1.2) (P.horiz _ g.1.2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_taylor {f g : Flag F} (he : label f = label g) :
    |(P.loc g.1).2 - (P.loc f.1).2 - P.slope (label f) (P.abscissa f) *
      (P.abscissa g - P.abscissa f)| ≤ L * (P.abscissa g - P.abscissa f)^2 := by
  have hh := P.flag_hit g
  rw [← he] at hh
  have hb := P.taylor _ (P.flag_label f) _ _ (P.flag_bound f) (P.flag_bound g)
  rwa [P.flag_hit f, hh] at hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem directed_step {f g : Flag F} (he : label f = label g)
    (hx : P.abscissa f < P.abscissa g) :
    sep L a ≤ (P.flagRank g).1 - (P.flagRank f).1 +
      P.slope (label f) (P.abscissa f) * ((P.flagRank g).2 - (P.flagRank f).2) := by
  have hl := P.L_pos
  have hm := P.marked_strong f.1.2 _ (P.horiz _ g.1.2)
  have h₀ : |(P.flagRank g).2 - (P.flagRank f).2| ≤ 2 * ((L+1)*P.n) :=
    (abs_sub _ _).trans (by
      have h₁ := P.rank_y_bound (p := P.loc f.1) (P.loc_height f.1.2)
      have h₂ := P.rank_y_bound (p := P.loc g.1) (P.loc_height g.1.2)
      unfold flagRank
      linarith only [h₁, h₂])
  have ht := P.flag_taylor he
  have hp := mul_le_mul h₀ ht (abs_nonneg _) (by have := P.n_nonneg; positivity)
  rw [← abs_mul] at hp
  have hd : 0 ≤ drift L - 3 * L - 2 * (L+1)*L := by
    unfold drift
    nlinarith [sq_nonneg L]
  have hg := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (gap_fst (P.loc f.1) (P.loc g.1))) P.sep_pos.le
  have he' := mul_nonneg (mul_nonneg hd P.n_nonneg) (sq_nonneg (P.abscissa g - P.abscissa f))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  unfold chord at hm
  unfold flagRank abscissa at hp he' ⊢
  linarith only [hm, (abs_le.mp hp).2, hg, he']
end GraphPatch
end OrchardTriple.FiniteRank
end
end SourceFiniteChains
section SourceFiniteSpeed
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Arrays
open Average
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {π : Perms Ω}
    {f g : Values Ω} {M : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cut (f : Values Ω) (j : ℕ) : Values Ω :=
  fun n x => if |f n x| ≤ j then f n x else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem cut_bounded (f : Values Ω) (j : ℕ) : Bounded (cut f j) j := by
  intro n x
  unfold cut
  split
  · assumption
  · simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mass_cut_le (f : Values Ω) (j n : ℕ) : mass (cut f j) n ≤ mass f n := by
  apply expect_le_expect
  intro x _
  unfold cut
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_cut (f : Values Ω) {j k : ℕ} (hj : j ≤ k) (n : ℕ) :
    diff (cut f j) (cut f k) n = mass (cut f k) n - mass (cut f j) n := by
  unfold mass
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  have h : (j : ℝ) ≤ k := by exact_mod_cast hj
  by_cases hx : |f n x| ≤ j
  · simp only [cut, if_pos hx, if_pos (hx.trans h), sub_self, abs_zero]
  · simp only [cut, if_neg hx, zero_sub, abs_neg, abs_zero, sub_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cut_coherent (hf : ∀ n, mass f n ≤ M) : Coherent (cut f) := by
  let c := fun j => limit (mass (cut f j))
  have hc (j) : Tendsto (mass (cut f j)) U (𝓝 (c j)) :=
    limit_nonneg (mass_nonneg _) fun n => (mass_cut_le f j n).trans (hf n)
  have hc' (j) : c j ≤ M := le_of_tendsto (hc j)
    (.of_forall fun n => (mass_cut_le f j n).trans (hf n))
  have hcM : BddAbove (Set.range c) := ⟨M, by rintro _ ⟨j, rfl⟩; exact hc' _⟩
  intro ε hε
  obtain ⟨_, ⟨K, rfl⟩, hK⟩ := exists_lt_of_lt_csSup (Set.range_nonempty c)
    (sub_lt_self _ (half_pos hε) : sSup (Set.range c) - ε/2 < _)
  have hnear (j : ℕ) (hj : K ≤ j) : ∀ᶠ n in U, diff (cut f K) (cut f j) n ≤ ε/2 := by
    have hcj := le_csSup hcM (Set.mem_range_self j (f := c))
    have hj' : c j - c K < ε/2 := by linarith
    filter_upwards [(tendsto_order.mp ((hc j).sub (hc K))).2 _ hj'] with n hn
    rw [diff_cut f hj]
    exact hn.le
  refine ⟨K, ?_⟩
  intro j hj k hk
  filter_upwards [hnear j hj, hnear k hk] with n hn hn'
  rw [diff_comm] at hn
  linarith only [hn, hn', diff_triangle (cut f j) (cut f K) (cut f k) n]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Coherent.projected {F G : ℕ → Values Ω} (h : Coherent F)
    (hp : ∀ j, Projects π (F j) (G j)) : Coherent G := by
  intro ε hε
  obtain ⟨K, hK⟩ := h _ (half_pos hε)
  refine ⟨K, ?_⟩
  intro j hj k hk
  filter_upwards [hK j hj k hk, (hp j).contraction (hp k) (half_pos hε)] with n hn hn'
  linarith only [hn, hn']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mass_shifts (π : Perms Ω) (f : Values Ω) (m n : ℕ) :
    mass (shifts π f m) n ≤ mass f n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mass, shifts, shift_zero, abs_zero]
    exact expect_le_expect fun _ _ => abs_nonneg _
  · exact shift_L1 (π n) hm (f n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_four {α : Type*} [Fintype α] {p a b c d : α → Prop}
    (h : ∀ x, p x → a x ∨ b x ∨ c x ∨ d x) :
    freq p ≤ freq a + (freq b + (freq c + freq d)) := by
  apply (freq_mono h).trans
  apply (freq_or a _).trans
  apply add_le_add le_rfl
  apply (freq_or b _).trans
  exact add_le_add le_rfl (freq_or _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_diff_le (f g : Values Ω) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    freq (fun x => ε < |f n x - g n x|) ≤ diff f g n / ε :=
  freq_markov hε (fun _ => abs_nonneg _) (fun _ hx => hx.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_perm {α : Type*} [Fintype α] (π : Equiv.Perm α) (p : α → Prop) :
    freq (fun x => p (π x)) = freq p := perm_mean π (fun x => gate (p x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Profile.pullback {F : ℕ → Values Ω} (h : Profile F g) (hi : Invariant π g) :
    Profile (fun j => act π (F j)) g := by
  intro ε hε δ hδ
  obtain ⟨m, hm⟩ := h _ (half_pos hε) _ (half_pos hδ)
  refine ⟨m, ?_⟩
  intro k
  filter_upwards [hm k, Near.eventually hi (show 0 < δ/2*(ε/2) by positivity)] with n hn hn'
  let a := fun x => ∃ j, m ≤ j ∧ j ≤ k ∧ ε/2 < |F j n x - g n x|
  let b := fun x => ε/2 < |act π g n x - g n x|
  have h₁ : freq (fun x => a (π n x)) ≤ δ/2 := by rw [freq_perm]; exact hn
  have h₂ : freq b ≤ δ/2 := (freq_diff_le _ _ _ (half_pos hε)).trans
    ((div_le_iff₀ (half_pos hε)).mpr hn')
  apply le_trans _ (show freq (fun x => a (π n x) ∨ b x) ≤ δ from
    (freq_or _ _).trans ((add_le_add h₁ h₂).trans (by linarith)))
  apply freq_mono
  rintro x ⟨j, hj, hj', hx⟩
  by_cases hb : b x
  · exact .inr hb
  · refine .inl ⟨j, hj, hj', ?_⟩
    have hh := abs_sub_le (act π (F j) n x) (act π g n x) (g n x)
    unfold b at hb
    unfold act at hx hh hb
    linarith only [hx, hh, hb]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Profile.cut_limit {G : ℕ → Values Ω} (hf : ∀ n, mass f n ≤ M)
    (hp : ∀ j, Profile (shifts π (cut f j)) (G j)) (hg : Approaches G g) :
    Profile (shifts π f) g := by
  intro ε hε δ hδ
  let e := ε/4
  let d := δ/4
  have he : 0 < e := by unfold e; positivity
  have hd : 0 < d := by unfold d; positivity
  have hde : 0 < d*e := by positivity
  obtain ⟨K, hK⟩ := cut_coherent hf _ hde
  obtain ⟨H, hH, hHK⟩ := ((hg _ hde).and (eventually_ge_atTop K)).exists
  obtain ⟨m, hm⟩ := hp H e he d hd
  refine ⟨m, ?_⟩
  intro k
  have htend : Tendsto (fun J : ℕ => M/J) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have htend' := htend.const_mul (k : ℝ)
  rw [mul_zero] at htend'
  obtain ⟨J, hJ, hJK, hJ0⟩ := (((tendsto_order.mp htend').2 _ hd).and
    ((eventually_ge_atTop K).and (eventually_gt_atTop 0))).exists
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  filter_upwards [hm k, hH, hK H hHK J hJK] with n hn hn' hn''
  let a := fun x => ∃ j, m ≤ j ∧ j ≤ k ∧ e < |shifts π (cut f H) j n x - G H n x|
  let b := fun x => e < |G H n x - g n x|
  let D := fun x => |cut f H n x - cut f J n x|
  let c := fun x => e < maximal (π n) k D x
  let w := fun x => (J : ℝ) < |f n x|
  let z := fun x => ∃ j ∈ range k, w (((π n) ^ j) x)
  have ha : freq a ≤ d := hn
  have hb : freq b ≤ d := (freq_diff_le _ _ _ he).trans ((div_le_iff₀ he).mpr hn')
  have hc : freq c ≤ d :=
    (freq_maximal (π n) k he (fun x => abs_nonneg _)).trans ((div_le_iff₀ he).mpr hn'')
  have hw : freq w ≤ M/J := (freq_markov hJ' (fun x => abs_nonneg (f n x))
    (fun _ hx => hx.le)).trans (div_le_div_of_nonneg_right (hf n) hJ'.le)
  have hz : freq z ≤ d := (freq_iterates (π n) k w).trans
    ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans hJ.le)
  apply le_trans _ (show freq a + (freq b + (freq c + freq z)) ≤ δ from
    (add_le_add ha (add_le_add hb (add_le_add hc hz))).trans (by unfold d; linarith))
  apply freq_four
  rintro x ⟨j, hj, hj', hx⟩
  by_cases h : z x
  · exact .inr (.inr (.inr h))
  have heq : shifts π f j n x = shifts π (cut f J) j n x := by
    apply expect_congr rfl
    intro i hi
    have hw' : ¬ w (((π n) ^ i) x) :=
      fun h' => h ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le hj'), h'⟩
    exact (if_pos (le_of_not_gt hw')).symm
  by_cases h' : c x
  · exact .inr (.inr (.inl h'))
  by_cases h'' : b x
  · exact .inr (.inl h'')
  refine .inl ⟨j, hj, hj', ?_⟩
  have h₁ : |shifts π (cut f H) j n x - shifts π (cut f J) j n x| ≤ e := by
    unfold shifts
    rw [← shift_sub]
    exact (shift_abs_le _ _ _ _).trans ((le_maximal (π n) hj' D x).trans (le_of_not_gt h'))
  have h₂ : |G H n x - g n x| ≤ e := le_of_not_gt h''
  rw [heq] at hx
  rw [abs_sub_comm] at h₁
  have hu := abs_sub_le (shifts π (cut f J) j n x) (shifts π (cut f H) j n x) (g n x)
  have hv := abs_sub_le (shifts π (cut f H) j n x) (G H n x) (g n x)
  unfold e at h₁ h₂ ⊢
  linarith only [hx, h₁, h₂, hu, hv, hε]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Speed (π : Perms Ω) (f w : Values Ω) : Prop where
  constant : Invariant π w
  forward : Profile (shifts π f) w
  backward : Profile (fun j => act (inv π) (shifts (inv π) f j)) w
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speed_exists [∀ n, Nonempty (Ω n)] (π : Perms Ω) (hf : ∀ n, mass f n ≤ M) :
    ∃ w : Values Ω, Speed π f w ∧ ∀ n, mass w n ≤ M := by
  choose ν _ hν using fun j => (cut_bounded f j).project π
  let G := fun j n => shifts π (cut f j) (ν j n) n
  have hp (j) : Projects π (cut f j) (G j) := hν j
  have hb (j) : Bounded (G j) j :=
    fun n => (cut_bounded f j).average (by positivity) π (ν j n) n
  have hi (j) : Invariant π (G j) := (hp j).invariant (cut_bounded f j)
  obtain ⟨μ, _, hμ⟩ := ((cut_coherent hf).projected hp).exists
  have hw := hμ.invariant hi
  refine ⟨_, ⟨hw, Profile.cut_limit hf ?_ hμ, Profile.pullback (Profile.cut_limit hf ?_ hμ)
    hw.inverse⟩, ?_⟩
  · intro j
    exact ((hp j).controlled (cut_bounded f j) (hb j)).profile
  · intro j
    exact (((hp j).inverse (hi j)).controlled (cut_bounded f j) (hb j)).profile
  · intro n
    exact (mass_shifts π (cut f (μ n)) (ν (μ n) n) n).trans
      ((mass_cut_le f (μ n) n).trans (hf n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def increment (π : Perms Ω) (u : Values Ω) : Values Ω :=
  fun n x => u n (π n x) - u n x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def forwardSlope (π : Perms Ω) (u : Values Ω) (j : ℕ) : Values Ω :=
  fun n x => (u n (((π n)^j) x) - u n x) / j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def backwardSlope (π : Perms Ω) (u : Values Ω) (j : ℕ) : Values Ω :=
  fun n x => (u n x - u n ((((π n)⁻¹)^j) x)) / j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem forward_telescope (π : Perms Ω) (u : Values Ω) :
    shifts π (increment π u) = forwardSlope π u := by
  funext j n x
  rw [shifts, shift_def, forwardSlope]
  apply congrArg (· / (j : ℝ))
  have h := Finset.sum_range_sub (fun i => u n (((π n)^i) x)) j
  simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply, increment] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem backward_telescope (π : Perms Ω) (u : Values Ω) :
    (fun j => act (inv π) (shifts (inv π) (increment π u) j)) = backwardSlope π u := by
  funext j n x
  rw [act, shifts, shift_def, backwardSlope]
  apply congrArg (· / (j : ℝ))
  have h := Finset.sum_range_sub' (fun i => u n ((((π n)⁻¹)^i) x)) j
  simp only [pow_zero, Equiv.Perm.one_apply] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  unfold increment inv
  rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply ((π n)⁻¹ ^ i) ((π n)⁻¹),
    ← pow_succ, pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (π n) (π n)⁻¹,
    mul_inv_cancel, Equiv.Perm.one_apply]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Speed.plus {u w : Values Ω} (h : Speed π (increment π u) w) :
    Profile (forwardSlope π u) w := by rw [← forward_telescope]; exact h.forward
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Speed.minus {u w : Values Ω} (h : Speed π (increment π u) w) :
    Profile (backwardSlope π u) w := by rw [← backward_telescope]; exact h.backward
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteSpeed
section SourceFiniteMask
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Arrays
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {π : Perms Ω}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Mask (Ω : ℕ → Type*) := ∀ n, Ω n → Prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Objective (Ω : ℕ → Type*) := ∀ n, (Ω n → Prop) → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def light (A : Mask Ω) : Values Ω := fun n x => gate (A n x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def eval (J : Objective Ω) (A : Mask Ω) : ℕ → ℝ := fun n => J n (A n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Stable (π : Perms Ω) (A : Mask Ω) : Prop := Invariant π (light A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Optimal (π : Perms Ω) (J : Objective Ω) (A : Mask Ω) : Prop where
  stable : Stable π A
  maximal : ∀ B, Stable π B → limit (eval J B) ≤ limit (eval J A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def upper (J : Objective Ω) (K : ℝ) : Prop := ∀ n A, |J n A| ≤ K
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem light_bounded (A : Mask Ω) : Bounded (light A) 1 :=
  fun _ _ => (abs_of_nonneg (gate_nonneg _)).le.trans (gate_le _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem upper.converges {J : Objective Ω} {K : ℝ} (h : upper J K) (A : Mask Ω) :
    Tendsto (eval J A) U (𝓝 (limit (eval J A))) :=
  limit_bounded (.of_forall fun n => h n (A n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Stable.all (π : Perms Ω) : Stable π (fun _ _ => True) :=
  Near.refl (light (fun _ _ => True))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem optimal_exists (π : Perms Ω) {J : Objective Ω} {K : ℝ} (h : upper J K) :
    ∃ A : Mask Ω, Optimal π J A := by
  let S := (fun A => limit (eval J A)) '' {A | Stable π A}
  have hs : S.Nonempty := ⟨_, _, Stable.all π, rfl⟩
  have hb : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨A, _, rfl⟩
    exact le_of_tendsto (h.converges A) (.of_forall fun n =>
      (le_abs_self (eval J A n)).trans (h n (A n)))
  let β := sSup S
  let t := fun j : ℕ => (1 : ℝ)/(j+1)
  have ht (j) : 0 < t j := by unfold t; positivity
  have hx (j : ℕ) : ∃ A, Stable π A ∧ β - t j < limit (eval J A) := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hA'⟩ := exists_lt_of_lt_csSup hs (sub_lt_self β (ht j))
    exact ⟨A, hA, hA'⟩
  choose A hA hA' using hx
  let p := fun j n => diff (act π (light (A j))) (light (A j)) n ≤ t j ∧
    β - t j < eval J (A j) n
  have hp (j) : ∀ᶠ n in U, p j n :=
    (Near.eventually (hA j) (ht j)).and ((tendsto_order.mp (h.converges (A j))).1 _ (hA' j))
  obtain ⟨ν, hν, hv⟩ := slow p hp
  let B : Mask Ω := fun n => A (ν n) n
  have htend : Tendsto (fun n => t (ν n)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
  refine ⟨B, ⟨?_, ?_⟩⟩
  · apply squeeze_zero' (.of_forall (diff_nonneg _ _)) _ htend
    exact hv.mono fun n hn => (hn (ν n) le_rfl).1
  · intro C hC
    apply (show limit (eval J C) ≤ β from le_csSup hb ⟨C, hC, rfl⟩).trans
    have hl := htend.const_sub β
    rw [sub_zero] at hl
    exact le_of_tendsto_of_tendsto hl (h.converges B)
      (hv.mono fun n hn => (hn (ν n) le_rfl).2.le)
section
variable {α : Type*} [Fintype α] [Nonempty α]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse_band (f : α → ℝ) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) :
    ∃ i ∈ range m, freq (fun x => i*d ≤ f x ∧ f x < (i+1)*d) ≤ 1/(m : ℝ) := by
  let p := fun (i : ℕ) (x : α) => i*d ≤ f x ∧ f x < (i+1)*d
  have he (x : α) : ∑ i ∈ range m, gate (p i x) ≤ 1 := by
    by_cases h : ∃ i ∈ range m, p i x
    · obtain ⟨i, hi, hix⟩ := h
      rw [sum_eq_single_of_mem i hi _]
      · exact gate_le _
      · intro j _ hji
        apply gate_of_not
        intro hjx
        rcases lt_or_gt_of_ne hji with hj | hj
        · have hh : ((j : ℝ)+1)*d ≤ i*d := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hj : (j : ℝ) + 1 ≤ i) hd.le
          exact (hjx.2.trans_le (hh.trans hix.1)).false
        · have hh : ((i : ℝ)+1)*d ≤ j*d := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hj : (i : ℝ) + 1 ≤ j) hd.le
          exact (hix.2.trans_le (hh.trans hjx.1)).false
    · rw [sum_eq_zero (fun i hi => gate_of_not (fun hx => h ⟨i, hi, hx⟩))]
      exact zero_le_one
  have hb : ∑ i ∈ range m, freq (p i) ≤ 1 := by
    unfold freq
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun x _ => he x
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne')
  apply hb.trans
  rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_self (by positivity : (m : ℝ) ≠ 0)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype α] [Nonempty α] in
theorem gate_delta_le (p q : Prop) : |gate p - gate q| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith only [gate_nonneg p, gate_nonneg q, gate_le p, gate_le q]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype α] [Nonempty α] in
theorem gate_jump (x y r d : ℝ) (hd : 0 < d) :
    |gate (y < r + d/2) - gate (x < r + d/2)| ≤
      gate (r ≤ x ∧ x < r+d) + (2/d) * |y - x| := by
  by_cases h : r ≤ x ∧ x < r+d
  · rw [gate_of h]
    exact (gate_delta_le _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [gate_of_not h, zero_add]
  by_cases he : y < r + d/2 ↔ x < r + d/2
  · rw [propext he, sub_self, abs_zero]
    positivity
  apply (gate_delta_le _ _).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have hb := abs_le.mp (le_refl |y-x|)
  rcases le_or_gt r x with hx | hx
  · have hx' : r + d ≤ x := le_of_not_gt (fun h' => h ⟨hx, h'⟩)
    have hy : y < r + d/2 := by
      by_contra hn
      exact he (iff_of_false hn (by linarith))
    linarith
  · have hy : r + d/2 ≤ y := le_of_not_gt (fun hn => he (iff_of_true hn (by linarith)))
    linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_threshold (π : Equiv.Perm α) (f : α → ℝ) {m : ℕ} (hm : 0 < m)
    {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧
      (𝔼 x, |gate (f (π x) < r) - gate (f x < r)|) ≤
        1/(m : ℝ) + (2/(b/m)) * 𝔼 x, |f (π x) - f x| := by
  let d := b / m
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨i, hi, h⟩ := sparse_band f hm hd
  refine ⟨i*d + d/2, by positivity, ?_, ?_⟩
  · have hi' : ((i : ℝ)+1)*d ≤ m*d := mul_le_mul_of_nonneg_right
      (by exact_mod_cast mem_range.mp hi : (i : ℝ) + 1 ≤ m) hd.le
    have he : (m : ℝ)*d = b := by unfold d; field_simp
    linarith
  · apply le_trans _ (add_le_add h (le_refl _))
    rw [freq, mul_expect, ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    rw [add_mul, one_mul]
    exact gate_jump _ _ _ d hd
end
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.threshold [∀ n, Nonempty (Ω n)] {f : Values Ω} (h : Invariant π f)
    {b : ℝ} (hb : 0 < b) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < b) ∧ Stable π (fun n x => f n x < r n) := by
  let c := fun j : ℕ => 2/(b/((j : ℝ)+1))
  let t := fun j : ℕ => 1/((j : ℝ)+1)
  have ht (j) : 0 < t j := by unfold t; positivity
  have hc (j) : Tendsto (fun n => c j * diff (act π f) f n) U (𝓝 0) := Near.scale_zero h
  obtain ⟨ν, hν, hv⟩ := slow (fun j n => c j * diff (act π f) f n < t j)
    (fun j => (tendsto_order.mp (hc j)).2 _ (ht j))
  choose r hr hr' hd using fun n =>
    finite_threshold (π n) (f n) (Nat.succ_pos (ν n)) hb
  refine ⟨r, fun n => ⟨hr n, hr' n⟩, ?_⟩
  have htend : Tendsto (fun n => t (ν n)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
  have h2 := htend.add htend
  rw [zero_add] at h2
  apply squeeze_zero' (.of_forall (diff_nonneg _ _)) _ h2
  filter_upwards [hv] with n hn
  have he := hd n
  rw [Nat.cast_succ] at he
  exact he.trans (add_le_add le_rfl (hn (ν n) le_rfl).le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def meet (A B : Mask Ω) : Mask Ω := fun n x => A n x ∧ B n x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def omitMask (A : Mask Ω) : Mask Ω := fun n x => ¬ A n x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_not (p : Prop) : gate (¬p) = 1 - gate p := by
  by_cases h : p
  · rw [gate_of h, gate_of_not (not_not.mpr h), sub_self]
  · rw [gate_of_not h, gate_of h, sub_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_and_gap (p q p' q' : Prop) :
    |gate (p ∧ q) - gate (p' ∧ q')| ≤ |gate p - gate p'| + |gate q - gate q'| := by
  have h₁ (u v w : Prop) : |gate (u ∧ w) - gate (v ∧ w)| ≤ |gate u - gate v| := by
    by_cases hw : w
    · simp only [hw, and_true, le_refl]
    · simp only [hw, and_false, sub_self, abs_zero, abs_nonneg]
  apply (abs_sub_le _ (gate (p' ∧ q)) _).trans
  apply add_le_add (h₁ p p' q)
  rw [show p' ∧ q ↔ q ∧ p' from and_comm, show p' ∧ q' ↔ q' ∧ p' from and_comm]
  exact h₁ _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Stable.compl {A : Mask Ω} (h : Stable π A) : Stable π (omitMask A) := by
  have he : diff (act π (light (omitMask A))) (light (omitMask A)) =
      diff (act π (light A)) (light A) := by
    funext n
    apply expect_congr rfl
    intro x _
    simp only [act, light, omitMask, gate_not, sub_sub_sub_cancel_left, abs_sub_comm]
  rwa [Stable, Invariant, Near, he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Stable.inter {A B : Mask Ω} (ha : Stable π A) (hb : Stable π B) :
    Stable π (meet A B) := by
  have hh := Filter.Tendsto.add ha hb
  rw [add_zero] at hh
  apply squeeze_zero (diff_nonneg _ _) _ hh
  intro n
  unfold diff
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => gate_and_gap _ _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.const (π : Perms Ω) (r : ℝ) : Invariant π (fun _ _ => r) :=
  Near.refl (fun _ _ => r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.lipschitz {f : Values Ω} (h : Invariant π f) {c : ℝ} (φ : ℝ → ℝ)
    (hφ : ∀ x y, |φ x - φ y| ≤ c * |x-y|) :
    Invariant π (fun n x => φ (f n x)) := by
  apply squeeze_zero (diff_nonneg _ _) _ (Near.scale_zero (r := c) h)
  intro n
  unfold diff
  rw [mul_expect]
  exact expect_le_expect fun _ _ => hφ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.abs {f : Values Ω} (h : Invariant π f) :
    Invariant π (fun n x => |f n x|) :=
  h.lipschitz (c := 1) _ fun x y => by rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.scale {f : Values Ω} (h : Invariant π f) (r : ℝ) :
    Invariant π (fun n x => r * f n x) :=
  h.lipschitz (c := |r|) (fun x => r*x) fun x y => by rw [← mul_sub, abs_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.add {f g : Values Ω} (h : Invariant π f) (h' : Invariant π g) :
    Invariant π (fun n x => f n x + g n x) := by
  have hh := Filter.Tendsto.add h h'
  rw [add_zero] at hh
  apply squeeze_zero (diff_nonneg _ _) _ hh
  intro n
  unfold diff
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  unfold act
  rw [add_sub_add_comm]
  exact abs_add_le _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.sub {f g : Values Ω} (h : Invariant π f) (h' : Invariant π g) :
    Invariant π (fun n x => f n x - g n x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.scale (-1))
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteMask
end
end
