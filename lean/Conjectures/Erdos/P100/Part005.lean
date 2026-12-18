import Conjectures.Erdos.P100.Part004

section
open Metric
namespace CubeLabel
variable {n : ℕ}
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maxCoords (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ‖y‖ ≤ |y i|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_maxCoords {y : Fin n → ℝ} {i : Fin n} : i ∈ maxCoords y ↔ ‖y‖ ≤ |y i| := by
  classical
  simp [maxCoords]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_eq_norm_of_mem {y : Fin n → ℝ} {i : Fin n} (hi : i ∈ maxCoords y) :
    |y i| = ‖y‖ :=
  le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (mem_maxCoords.1 hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maxCoords_nonempty (hn : 0 < n) (y : Fin n → ℝ) : (maxCoords y).Nonempty := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |y i|)
      Finset.univ_nonempty
  refine ⟨j, mem_maxCoords.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)⟩
  simpa [Real.norm_eq_abs] using hj i (Finset.mem_univ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maxCoords_neg (y : Fin n → ℝ) : maxCoords (-y) = maxCoords y := by
  classical
  ext i
  simp [mem_maxCoords]
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maxIdx (hn : 0 < n) (y : Fin n → ℝ) : Fin n :=
  (maxCoords y).min' (maxCoords_nonempty hn y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maxIdx_mem (hn : 0 < n) (y : Fin n → ℝ) : maxIdx hn y ∈ maxCoords y :=
  Finset.min'_mem _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_maxIdx (hn : 0 < n) (y : Fin n → ℝ) : |y (maxIdx hn y)| = ‖y‖ :=
  abs_eq_norm_of_mem (maxIdx_mem hn y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maxIdx_neg (hn : 0 < n) (y : Fin n → ℝ) : maxIdx hn (-y) = maxIdx hn y :=
  le_antisymm
    (Finset.min'_le _ _ (by rw [maxCoords_neg]; exact maxIdx_mem hn y))
    (Finset.min'_le _ _ (by rw [← maxCoords_neg]; exact maxIdx_mem hn (-y)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def label (hn : 0 < n) (y : Fin n → ℝ) : GridSimplex.Label n :=
  (maxIdx hn y, if 0 < y (maxIdx hn y) then true else false)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_le_of_label_true (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, true)) : ‖y‖ ≤ y i := by
  have hi : maxIdx hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (maxIdx hn y) then true else false) = true := congrArg Prod.snd h
  have hpos : 0 < y (maxIdx hn y) := by
    by_contra hcon
    rw [ite_eq_right hcon] at hs
    exact Bool.noConfusion hs
  rw [← hi, ← abs_maxIdx hn y, abs_of_pos hpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_neg_norm_of_label_false (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, false)) : y i ≤ -‖y‖ := by
  have hi : maxIdx hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (maxIdx hn y) then true else false) = false := congrArg Prod.snd h
  have hnpos : ¬ 0 < y (maxIdx hn y) := by
    intro hcon
    rw [ite_eq_left hcon] at hs
    exact Bool.noConfusion hs
  have habs := abs_maxIdx hn y
  rw [abs_of_nonpos (not_lt.1 hnpos)] at habs
  rw [← hi]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem label_neg (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    label hn (-y) = GridSimplex.negLabel (label hn y) := by
  have hi := maxIdx_neg hn y
  have habs := abs_maxIdx hn y
  have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hne : y (maxIdx hn y) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    linarith
  simp only [label, GridSimplex.negLabel, hi]
  congr 1
  simp only [Pi.neg_apply]
  by_cases hpos : 0 < y (maxIdx hn y)
  · rw [ite_eq_left hpos, ite_eq_right (by linarith), Bool.not_true]
  · have hneg : y (maxIdx hn y) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
    rw [ite_eq_right hpos, ite_eq_left (by linarith), Bool.not_false]
end CubeLabel
open GridSimplex in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem borsukUlam_cube {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : ContinuousOn g (closedBall 0 1))
    (hodd : ∀ x : Fin n → ℝ, ‖x‖ = 1 → g (-x) = -g x) :
    ∃ x ∈ closedBall (0 : Fin n → ℝ) 1, g x = 0 := by
  by_contra hcon
  have hzero : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, g x ≠ 0 :=
    fun x hx h0 => hcon ⟨x, hx, h0⟩
  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall 0 1
  have hKne : (closedBall (0 : Fin n → ℝ) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hg)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖g x₀‖ := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    exact norm_pos_iff.2 (hzero x₀ hx₀)
  have hlow : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ε ≤ ‖g x‖ := by
    intro x hx
    rw [hε]
    exact isMinOn_iff.1 hmin x hx
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hg) (2 * ε)
      (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max M 1 := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNdef]
    exact lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmesh : 1 / (N : ℝ) < δ := by
    have hMN : M ≤ N := by
      rw [hNdef]
      exact le_max_left M 1
    have h1 : (1 : ℝ) / δ < N := lt_of_lt_of_le hM (by exact_mod_cast hMN)
    rw [div_lt_iff₀ hδpos] at h1
    rw [div_lt_iff₀ hNreal, mul_comm]
    exact h1
  obtain ⟨pt, hpt⟩ : ∃ pt : (Fin n → ℤ) → (Fin n → ℝ), ∀ v i, pt v i = (v i : ℝ) / N :=
    ⟨_, fun _ _ => rfl⟩
  have hptmem : ∀ v ∈ grid n N, pt v ∈ closedBall (0 : Fin n → ℝ) 1 := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, hpt, abs_div, abs_of_pos hNreal, div_le_one hNreal, abs_le]
    have h := (mem_grid.1 hv) i
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hnorm_one : ∀ v ∈ grid n N, IsBoundary N v → ‖pt v‖ = 1 := by
    intro v hv hb
    obtain ⟨c, hc⟩ := hb
    refine le_antisymm ?_ ?_
    · have h := hptmem v hv
      rwa [mem_closedBall, dist_zero_right] at h
    · have hvc : |((v c : ℤ) : ℝ)| = (N : ℝ) := by
        rcases hc with h | h <;> rw [h] <;> push_cast
        · exact abs_of_pos hNreal
        · rw [abs_neg]
          exact abs_of_pos hNreal
      have h1 : |pt v c| = 1 := by
        rw [hpt, abs_div, hvc, abs_of_pos hNreal, div_self (ne_of_gt hNreal)]
      calc (1 : ℝ) = |pt v c| := h1.symm
        _ ≤ ‖pt v‖ := by simpa [GridSimplex.mem_grid, Real.norm_eq_abs] using norm_le_pi_norm (pt v) c
  obtain ⟨lam, hlamdef⟩ :
      ∃ lam : (Fin n → ℤ) → Label n, ∀ v, lam v = CubeLabel.label hn (g (pt v)) :=
    ⟨_, fun _ => rfl⟩
  have hantip : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = negLabel (lam v) := by
    intro v hv hb
    have hptneg : pt (-v) = -(pt v) := by
      funext i
      simp only [hpt, Pi.neg_apply]
      push_cast
      ring
    have hgneg : g (pt (-v)) = -(g (pt v)) := by
      rw [hptneg]
      exact hodd _ (hnorm_one v hv hb)
    rw [hlamdef, hlamdef, hgneg]
    exact CubeLabel.label_neg hn (hzero _ (hptmem v hv))
  obtain ⟨u, hu, w, hw, huw, hspan, hlab⟩ := tucker hNpos lam hantip
  obtain ⟨i, hidef⟩ : ∃ i, i = (lam w).1 := ⟨_, rfl⟩
  have hlw : lam w = (i, (lam w).2) := by rw [hidef]
  have hlu : lam u = (i, !(lam w).2) := by rw [hlab, negLabel, hidef]
  have hεu : ε ≤ ‖g (pt u)‖ := hlow _ (hptmem u hu)
  have hεw : ε ≤ ‖g (pt w)‖ := hlow _ (hptmem w hw)
  have hkey : 2 * ε ≤ |g (pt u) i - g (pt w) i| := by
    cases hb : (lam w).2
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, false) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, true) := by
        rw [← hlamdef u, hlu, hb, Bool.not_false]
      have h1 : g (pt w) i ≤ -‖g (pt w)‖ := CubeLabel.le_neg_norm_of_label_false hn hw'
      have h2 : ‖g (pt u)‖ ≤ g (pt u) i := CubeLabel.norm_le_of_label_true hn hu'
      linarith [le_abs_self (g (pt u) i - g (pt w) i)]
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, true) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, false) := by
        rw [← hlamdef u, hlu, hb, Bool.not_true]
      have h1 : ‖g (pt w)‖ ≤ g (pt w) i := CubeLabel.norm_le_of_label_true hn hw'
      have h2 : g (pt u) i ≤ -‖g (pt u)‖ := CubeLabel.le_neg_norm_of_label_false hn hu'
      linarith [neg_abs_le (g (pt u) i - g (pt w) i)]
  have hdistpt : dist (pt u) (pt w) < δ := by
    have hle : dist (pt u) (pt w) ≤ 1 / (N : ℝ) := by
      refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
      have h1 : u j ≤ w j := Pi.le_def.1 huw j
      have h2 : w j - u j ≤ 1 := hspan j
      have hr : |(u j : ℝ) - (w j : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor
        · have h3 : (w j : ℝ) - (u j : ℝ) ≤ 1 := by exact_mod_cast h2
          linarith
        · have h3 : (u j : ℝ) ≤ (w j : ℝ) := by exact_mod_cast h1
          linarith
      rw [Real.dist_eq, hpt, hpt, div_sub_div_same, abs_div, abs_of_pos hNreal]
      gcongr
    linarith
  have hdistlt : dist (g (pt u)) (g (pt w)) < 2 * ε :=
    hδ (pt u) (hptmem u hu) (pt w) (hptmem w hw) hdistpt
  have hdistge : 2 * ε ≤ dist (g (pt u)) (g (pt w)) := by
    refine le_trans hkey ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ i
  linarith
namespace CubeSphere
variable {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lift (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc x (1 - ‖x‖)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_castSucc (x : Fin n → ℝ) (j : Fin n) : lift x j.castSucc = x j := by
  simp [lift]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_last (x : Fin n → ℝ) : lift x (Fin.last n) = 1 - ‖x‖ := by
  simp [lift]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_le_norm_lift (x : Fin n → ℝ) : ‖x‖ ≤ ‖lift x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have h := norm_le_pi_norm (lift x) j.castSucc
  rwa [lift_castSucc] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_one_sub_norm_le (x : Fin n → ℝ) : |1 - ‖x‖| ≤ ‖lift x‖ := by
  have h := norm_le_pi_norm (lift x) (Fin.last n)
  rwa [lift_last, Real.norm_eq_abs] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_le_norm_lift (x : Fin n → ℝ) : (1 : ℝ) / 2 ≤ ‖lift x‖ := by
  rcases le_total (1 / 2 : ℝ) ‖x‖ with h | h
  · exact le_trans h (norm_le_norm_lift x)
  · refine le_trans ?_ (abs_one_sub_norm_le x)
    rw [abs_of_nonneg (by linarith [norm_nonneg x])]
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_lift_pos (x : Fin n → ℝ) : 0 < ‖lift x‖ :=
  lt_of_lt_of_le (by norm_num) (half_le_norm_lift x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_neg_of_norm_eq_one {x : Fin n → ℝ} (hx : ‖x‖ = 1) : lift (-x) = -(lift x) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [CubeSphere.lift_castSucc, CubeSphere.lift_last, hx]
  | cast j => simp [CubeSphere.lift_castSucc, CubeSphere.lift_last]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_lift : Continuous (lift : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [lift_last]
    exact continuous_const.sub continuous_norm
  | cast j =>
    simp only [lift_castSucc]
    exact continuous_apply j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def proj (x : Fin n → ℝ) : Fin (n + 1) → ℝ := ‖lift x‖⁻¹ • lift x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_proj (x : Fin n → ℝ) : ‖proj x‖ = 1 := by
  rw [proj, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt (norm_lift_pos x))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proj_neg_of_norm_eq_one {x : Fin n → ℝ} (hx : ‖x‖ = 1) : proj (-x) = -(proj x) := by
  rw [proj, proj, lift_neg_of_norm_eq_one hx, norm_neg, smul_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_proj : Continuous (proj : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  have h1 : Continuous fun x : Fin n → ℝ => ‖lift x‖ := continuous_norm.comp continuous_lift
  have h2 : Continuous fun x : Fin n → ℝ => (‖lift x‖)⁻¹ :=
    h1.inv₀ fun x => ne_of_gt (norm_lift_pos x)
  exact h2.smul continuous_lift
end CubeSphere
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem borsukUlam_pi {m k : ℕ} (hk : k < m) (f : (Fin m → ℝ) → (Fin k → ℝ))
    (hf : ContinuousOn f (sphere 0 1)) (hodd : Function.Odd f) :
    ∃ x ∈ sphere (0 : Fin m → ℝ) 1, f x = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  ·
    have hmpos : 0 < m := hk
    refine ⟨fun _ => 1, ?_, funext fun i => absurd i.2 (by omega)⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp) ?_
    simpa using norm_le_pi_norm (fun _ : Fin m => (1 : ℝ)) ⟨0, hmpos⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 0 < n := by omega
    have hkn : k ≤ n := by omega
    obtain ⟨pad, hpad⟩ : ∃ pad : (Fin k → ℝ) → (Fin n → ℝ),
        ∀ z j, pad z j = if h : (j : ℕ) < k then z ⟨j, h⟩ else 0 := ⟨_, fun _ _ => rfl⟩
    have hpadcont : Continuous pad := by
      refine continuous_pi fun j => ?_
      by_cases h : (j : ℕ) < k
      · simp only [hpad, dite_eq_left h]
        exact continuous_apply _
      · simp only [hpad, dite_eq_right h]
        exact continuous_const
    have hpadodd : ∀ z : Fin k → ℝ, pad (-z) = -(pad z) := by
      intro z
      funext j
      rw [Pi.neg_apply, hpad, hpad]
      by_cases h : (j : ℕ) < k
      · rw [dite_eq_left h, dite_eq_left h, Pi.neg_apply]
      · rw [dite_eq_right h, dite_eq_right h, neg_zero]
    have hpadzero : ∀ z : Fin k → ℝ, pad z = 0 → z = 0 := by
      intro z hz
      funext i
      have hi : (i : ℕ) < n := lt_of_lt_of_le i.2 hkn
      have h := congrFun hz ⟨i, hi⟩
      rw [hpad, dite_eq_left i.2] at h
      simpa using h
    obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
        ∀ x, g x = pad (f (CubeSphere.proj x)) := ⟨_, fun _ => rfl⟩
    have hprojmem : ∀ x : Fin n → ℝ, CubeSphere.proj x ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      intro x
      rw [mem_sphere_zero_iff_norm]
      exact CubeSphere.norm_proj x
    have hgcont : Continuous g := by
      have h1 : Continuous fun x : Fin n → ℝ => f (CubeSphere.proj x) :=
        hf.comp_continuous CubeSphere.continuous_proj hprojmem
      have h2 : g = fun x => pad (f (CubeSphere.proj x)) := funext hgdef
      rw [h2]
      exact hpadcont.comp h1
    have hgodd : ∀ x : Fin n → ℝ, ‖x‖ = 1 → g (-x) = -g x := by
      intro x hx
      rw [hgdef, hgdef, CubeSphere.proj_neg_of_norm_eq_one hx, hodd, hpadodd]
    obtain ⟨x, -, hgx⟩ := borsukUlam_cube hn g hgcont.continuousOn hgodd
    refine ⟨CubeSphere.proj x, hprojmem x, hpadzero _ ?_⟩
    rwa [hgdef] at hgx
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.odd_zero (m : ℕ) : OddZero m := by
  intro F hf ho
  obtain ⟨x,hx,hzero⟩ := borsukUlam_pi (Nat.lt_succ_self m) F hf.continuousOn ho
  refine ⟨x,?_,hzero⟩
  rintro rfl
  simp at hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.distinct_distances : OMA.DistinctDistanceBound :=
  solution_of_borsuk_ulam odd_zero
namespace OMA.Diameter
open Filter Asymptotics
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def H1 : Prop := (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) =O[atTop]
  (fun n : ℕ => (minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def H2 : Prop := ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), Erdos100.DistancesSeparated A →
  (distinctDistances A : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diameter_reduction : H1 → H2 → (∃ C > (0 : ℝ), Filter.Eventually (fun n : ℕ => ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n → Erdos100.DistancesSeparated A → Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≥ C * n / Real.log n) Filter.atTop) := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h1.bound
  have hc' : (0 : ℝ) < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * max c 1), by positivity, ?_⟩
  have t0 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have t1 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc, t0.eventually_ge_atTop (2 * max c 1), t1.eventually_ge_atTop 1]
    with n hn hbig hlog A hA hsep
  have hlpos : 0 < Real.log (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0
  have hlog2 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.log_le_rpow_div hn0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    calc Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) / (1 / 2) := h
      _ = 2 * Real.sqrt (n : ℝ) := by ring
  have hq : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlpos]
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hs0]
  have hqbig : 2 * max c 1 ≤ (n : ℝ) / Real.log (n : ℝ) := le_trans hbig hq
  have hq0 : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by linarith
  have hm : (minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n : ℝ) ≤
      (distinctDistances A : ℝ) := by
    have hmem : distinctDistances A ∈ {m : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
        points.card = n ∧ distinctDistances points = m} := ⟨A, hA, rfl⟩
    have hm' : minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n ≤ distinctDistances A :=
      Nat.sInf_le hmem
    exact_mod_cast hm'
  have hd := h2 A hsep
  rw [Real.norm_of_nonneg hq0, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  have hm0 : (0 : ℝ) ≤ (minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n : ℝ) :=
    Nat.cast_nonneg _
  have h3 : (n : ℝ) / Real.log (n : ℝ) ≤
      max c 1 * (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) + 1) := by
    calc (n : ℝ) / Real.log (n : ℝ)
        ≤ c * (minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n : ℝ) := hn
      _ ≤ max c 1 * (minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
      _ ≤ max c 1 * (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) + 1) :=
          mul_le_mul_of_nonneg_left (le_trans hm hd) hc'.le
  have e : 1 / (2 * max c 1) * (n : ℝ) / Real.log (n : ℝ) =
      ((n : ℝ) / Real.log (n : ℝ)) / (2 * max c 1) := by ring
  show Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≥
    1 / (2 * max c 1) * (n : ℝ) / Real.log (n : ℝ)
  rw [e, ge_iff_le, div_le_iff₀ (by positivity)]
  nlinarith
end OMA.Diameter
namespace OMA.Erdos100H2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_le_of_separated : ∀ S : Finset ℝ, ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, 0 ≤ x ∧ x ≤ L) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → (S.card : ℝ) ≤ L + 1 := by
  intro S
  refine Finset.induction_on_max S ?_ ?_
  · intro L hL _ _
    simp
    linarith
  · intro a s hlt ih L hL hS hsep
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    have haL := (hS a (Finset.mem_insert_self a s)).2
    rcases s.eq_empty_or_nonempty with hs | ⟨x0, hx0⟩
    · subst hs
      simp
      linarith
    · have hgap : ∀ x ∈ s, x ≤ a - 1 := by
        intro x hx
        have h1 := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s)
          (ne_of_lt (hlt x hx))
        rw [abs_sub_comm, abs_of_pos (by linarith [hlt x hx])] at h1
        linarith
      have h0 : 0 ≤ a - 1 := le_trans (hS x0 (Finset.mem_insert_of_mem hx0)).1 (hgap x0 hx0)
      have := ih (a - 1) h0
        (fun x hx => ⟨(hS x (Finset.mem_insert_of_mem hx)).1, hgap x hx⟩)
        (fun x hx y hy hxy => hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
      linarith
end OMA.Erdos100H2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.Diameter.packing : OMA.Diameter.H2 := by
  intro A hA
  have hbdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 2))) := A.finite_toSet.isBounded
  have hmem : ∀ d ∈ distanceSet A, ∃ p ∈ A, ∃ q ∈ A, d = dist p q := by
    intro d hd
    rw [distanceSet, Finset.mem_image] at hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hd
    rw [Finset.mem_offDiag] at hpq
    exact ⟨p, hpq.1, q, hpq.2.1, rfl⟩
  exact OMA.Erdos100H2.card_le_of_separated (distanceSet A) _ Metric.diam_nonneg
    (fun d hd => by
      obtain ⟨p, hp, q, hq, rfl⟩ := hmem d hd
      exact ⟨dist_nonneg, Metric.dist_le_diam_of_mem hbdd hp hq⟩)
    (fun x hx y hy hxy => by
      obtain ⟨p, hp, q, hq, rfl⟩ := hmem x hx
      obtain ⟨p', hp', q', hq', rfl⟩ := hmem y hy
      exact hA p q p' q' hp hq hp' hq' hxy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.diameter_of_distinct_distances
    (h : OMA.DistinctDistanceBound) :
    (∃ C > (0 : ℝ), Filter.Eventually (fun n : ℕ => ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n → Erdos100.DistancesSeparated A → Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≥ C * n / Real.log n) Filter.atTop) :=
  Diameter.diameter_reduction h Diameter.packing
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : (∃ C > (0 : ℝ), Filter.Eventually (fun n : ℕ => ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n → Erdos100.DistancesSeparated A → Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≥ C * n / Real.log n) Filter.atTop) :=
  diameter_of_distinct_distances distinct_distances
namespace OMA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subfamily_rich :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset Point) (F : Finset Pair), F ⊆ A ×ˢ A →
      ∀ k : ℕ, 2 ≤ k → k ≤ A.card → ∀ S : Finset (Fin 3 → ℝ), RichOn S F k →
        (S.card : ℝ) * (k : ℝ)^2 ≤ C * A.card * F.card := by
  obtain ⟨C, hC, hst⟩ := planar_incidence_of_szemeredi_trotter (szemeredi_trotter_of_borsuk_ulam odd_zero)
  exact ⟨10^12*C, by positivity, fun A F hF k hk hkn S hS =>
    induction_rich odd_zero hC A (hst A) F hF k hk hkn S hS⟩
end OMA
namespace Diameter100
open Filter Asymptotics
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_density :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset Plane, Separated A →
      density A ≤ C * Real.log (2 + A.card) := by
  obtain ⟨c, hc, hev⟩ := OMA.solution
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let B : ℝ := (N+2 : ℕ)
  let C := max (B / Real.log 2) (1 / c)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1 / c) (le_max_right _ _)
  refine ⟨C, hC, fun A hs => ?_⟩
  let n := A.card
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 + (n : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  by_cases hn : max 2 N ≤ n
  · have h2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hnN : N ≤ n := (le_max_right _ _).trans hn
    have he := hN n hnN A rfl hs
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hmul := (div_le_iff₀ hl).mp he
    apply (div_le_iff₀ (denom_pos A)).mpr
    apply le_of_mul_le_mul_left _ hc
    calc
      _ ≤ D A * Real.log n := hmul
      _ ≤ max 1 (D A) * Real.log (2 + (n : ℝ)) := by
        apply mul_le_mul (le_max_right _ _) (Real.log_le_log (by positivity) (by linarith)) hl.le (denom_pos A).le
      _ = c * ((1 / c) * Real.log (2 + (n : ℝ)) * max 1 (D A)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show 1 / c ≤ C from le_max_right _ _) (hlog2.le.trans hlog))
        (denom_pos A).le) hc.le
  · have hsmall : n ≤ N+2 := by omega
    calc
      _ ≤ (n : ℝ) := density_le_card _
      _ ≤ B := Nat.cast_le.mpr hsmall
      _ = (B / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) hlog hlog2.le hC.le
end Diameter100
namespace OMA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_on_of_height (F : Finset Pair) (S : Finset (Fin 3 → ℝ)) (k : ℕ)
    (h : ∀ x ∈ S, ∃ T ⊆ F, k ≤ T.card ∧
      ∀ p ∈ T, x = (esLine p.1 p.2).coords (x 0)) : RichOn S F k := by
  classical
  intro x hx
  obtain ⟨T, hT, hc, hl⟩ := h x hx
  apply hc.trans (Finset.card_le_card ?_)
  intro p hp
  exact Finset.mem_filter.mpr ⟨hT hp, ⟨x 0, (hl p hp).trans (param p (x 0)).symm⟩⟩
end OMA
namespace Diameter100.MotionIncidence
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def height (u : Circle) : ℝ := -(u : ℂ).im / (1 - (u : ℂ).re)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def slope (t : ℝ) : ℂ := 1 - Complex.I * (t : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slope_ne (t : ℝ) : slope t ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp [slope, Complex.mul_re] at hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cayley (u : Circle) (hu : u ≠ 1) :
    slope (height u) * (u : ℂ) = -(1 + Complex.I * (height u : ℂ)) := by
  have hs := Circle.normSq_coe u
  rw [Complex.normSq_apply] at hs
  have hne : 1 - (u : ℂ).re ≠ 0 := by
    intro he
    have hre : (u : ℂ).re = 1 := by linarith
    have him : (u : ℂ).im = 0 := by rw [hre] at hs; nlinarith only [hs]
    exact hu (Subtype.ext (Complex.ext hre him))
  apply Complex.ext
  · simp [slope, Complex.mul_re, Complex.mul_im]
    unfold height
    field_simp
    nlinarith only [hs]
  · simp [slope, Complex.mul_re, Complex.mul_im]
    unfold height
    field_simp
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def position (g : Motion) : Fin 3 → ℝ :=
  ![height g.1, (slope (height g.1) * g.2).re, (slope (height g.1) * g.2).im]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_inj {g h : Motion} (hg : g.1 ≠ 1) (hh : h.1 ≠ 1) (he : position g = position h) :
    g = h := by
  have ht : height g.1 = height h.1 := congrFun he 0
  have hc : (g.1 : ℂ) = h.1 := by
    apply mul_left_cancel₀ (slope_ne (height h.1))
    have h := cayley g.1 hg
    rw [ht] at h
    exact h.trans (cayley _ hh).symm
  apply Prod.ext (Subtype.ext hc)
  apply mul_left_cancel₀ (slope_ne (height h.1))
  have h₁ : (slope (height g.1) * g.2).re = (slope (height h.1) * h.2).re := congrFun he 1
  have h₂ : (slope (height g.1) * g.2).im = (slope (height h.1) * h.2).im := congrFun he 2
  rw [ht] at h₁ h₂
  exact Complex.ext h₁ h₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_re (p : Plane) : (planeIso.symm p).re = p 0 := by
  simp [planeIso, Complex.orthonormalBasisOneI_repr_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_im (p : Plane) : (planeIso.symm p).im = p 1 := by
  simp [planeIso, Complex.orthonormalBasisOneI_repr_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incident_of_carries {p : Label} {g : Motion} (hg : g.1 ≠ 1) (hc : Carries false g p) :
    position g = (OMA.esLine p.1 p.2).coords (position g 0) := by
  let t := height g.1
  have h₁ : (g.1 : ℂ) * src p + g.2 = tgt p := hc
  have he : slope t * g.2 = (1 + Complex.I * (t : ℂ)) * src p + slope t * tgt p := by
    rw [← h₁, mul_add, ← mul_assoc, show slope t * (g.1 : ℂ) = _ from cayley g.1 hg]
    ring
  funext j
  fin_cases j
  · rfl
  · change (slope t * g.2).re = p.1 0 + p.2 0 + t * (p.2 1 - p.1 1)
    rw [he]
    simp only [slope, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, src, tgt, source_re, source_im]
    ring
  · change (slope t * g.2).im = p.1 1 + p.2 1 + t * (p.1 0 - p.2 0)
    rw [he]
    simp only [slope, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, src, tgt, source_re, source_im]
    ring
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equal_of_common {q : Bool} {g g' : Motion} {p : Label} (hg : Carries q g p)
    (hh : Carries q g' p) (he : g.1 = g'.1) : g = g' := by
  calc
    _ = atLabel q g.1 p := hg.atLabel.symm
    _ = atLabel q g'.1 p := by rw [he]
    _ = _ := hh.atLabel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parallel_sum (S : Finset Label) (q : Bool) (u : Circle) (I : Finset Motion)
    (hu : ∀ g ∈ I, g.1 = u) : ∑ g ∈ I, (carried S q g).card ≤ S.card := by
  classical
  have hd : (I : Set Motion).PairwiseDisjoint (carried S q) := by
    intro g hg g' hh hn
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hn (equal_of_common (mem_carried.mp ha).2 (mem_carried.mp hb).2 ((hu _ hg).trans (hu _ hh).symm))
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨g, _, h⟩ := Finset.mem_biUnion.mp ha
  exact (mem_carried.mp h).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sharp_direct : ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset Plane) (S : Finset Label),
    S ⊆ A ×ˢ A → ∀ (I : Finset Motion) (k : ℕ), 2 ≤ k →
      (∀ g ∈ I, k ≤ (carried S false g).card) →
      (I.card : ℝ) * (k : ℝ) ^ 2 ≤ C * A.card * S.card := by
  classical
  obtain ⟨C, hC, hbound⟩ := OMA.subfamily_rich
  refine ⟨C+1, by positivity, fun A S hS I k hk hrich => ?_⟩
  rcases I.eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
  · simp [he]; positivity
  have hkn : k ≤ A.card := (hrich _ hg₀).trans ((carried_card hS false g₀).trans (min_le_left _ _))
  let N := I.filter fun g => g.1 ≠ 1
  let T := I.filter fun g => g.1 = 1
  let B := N.image position
  have hB : B.card = N.card := Finset.card_image_of_injOn (fun _ hg _ hh he =>
    position_inj (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2 he)
  have hh := hbound A S hS k hk hkn B (OMA.rich_on_of_height S B k (by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg, hn⟩ := Finset.mem_filter.mp hg
    exact ⟨carried S false g, Finset.filter_subset _ _, hrich g hg,
      fun p hp => incident_of_carries hn (mem_carried.mp hp).2⟩))
  rw [hB] at hh
  have ht : T.card * k ≤ S.card := by
    calc
      _ = ∑ _g ∈ T, k := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ hg => hrich _ (Finset.mem_filter.mp hg).1
      _ ≤ _ := parallel_sum S false 1 T (fun _ hg => (Finset.mem_filter.mp hg).2)
  have ht' : (T.card : ℝ) * k * k ≤ (S.card : ℝ) * A.card := by exact_mod_cast Nat.mul_le_mul ht hkn
  have hc : (T.card : ℝ) + N.card = I.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) (fun g => g.1 = 1)
  rw [← hc]
  nlinarith only [hh, ht']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def flipLabel (q : Bool) (a : Label) : Label := (Direct.reflectPoint q a.1, a.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flipLabel_inj (q : Bool) : Function.Injective (flipLabel q) := by
  intro a b h
  have h₂ := congrArg (fun p : Label => p.2) h
  exact Prod.ext (Direct.reflect_inj q (congrArg Prod.fst h)) h₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flipLabel_carries (S : Finset Label) (q : Bool) (g : Motion) :
    (carried S q g).card ≤ (carried (S.image (flipLabel q)) false g).card := by
  apply Finset.card_le_card_of_injOn (flipLabel q) _ (flipLabel_inj q).injOn
  intro a ha
  obtain ⟨ha, hc⟩ := mem_carried.mp ha
  exact mem_carried.mpr ⟨Finset.mem_image_of_mem _ ha, by
    simpa [Carries, flipLabel, Direct.reflectPoint, flip, src, tgt] using hc⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sharp : ∃ C : ℝ, 0 < C ∧ ∀ (X Y : Finset Plane) (S : Finset Label),
    S ⊆ X ×ˢ Y → ∀ (q : Bool) (I : Finset Motion) (k : ℕ), 2 ≤ k →
      (∀ g ∈ I, k ≤ (carried S q g).card) →
      (I.card : ℝ) * (k : ℝ) ^ 2 ≤ C * (X.card + Y.card) * S.card := by
  classical
  obtain ⟨C, hC, hh⟩ := sharp_direct
  refine ⟨C, hC, fun X Y S hS q I k hk hrich => ?_⟩
  let V := X.image (Direct.reflectPoint q)
  let A := V ∪ Y
  let T := S.image (flipLabel q)
  have hT : T ⊆ A ×ˢ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hS hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),
      Finset.mem_union_right _ hy⟩
  have ht := hh A T hT I k hk (fun g hg => (hrich _ hg).trans (flipLabel_carries S q g))
  have he : T.card = S.card := Finset.card_image_of_injective _ (flipLabel_inj q)
  rw [he] at ht
  have ha : (A.card : ℝ) ≤ (X.card : ℝ) + Y.card := by
    exact_mod_cast (Finset.card_union_le V Y).trans (Nat.add_le_add_right Finset.card_image_le _)
  exact ht.trans (by gcongr)
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_tail (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 2) ^ 2) ≤ 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      field_simp
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_of_tail {α : Type*} (I : Finset α) (m : α → ℕ) (N : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hm : ∀ i ∈ I, 2 ≤ m i ∧ m i ≤ N)
    (ht : ∀ k : ℕ, 2 ≤ k → ((I.filter fun i => k ≤ m i).card : ℝ) * (k:ℝ)^2 ≤ B) :
    (∑ i ∈ I, (m i : ℝ)) ≤ 2 * B := by
  classical
  have hcount (i : α) (hi : i ∈ I) :
      (m i : ℝ) ≤ 2 * ∑ j ∈ Finset.range N, (if j+2 ≤ m i then (1:ℝ) else 0) := by
    have he : (Finset.range N).filter (fun j => j+2 ≤ m i) = Finset.range (m i-1) := by
      obtain ⟨hl, hu⟩ := hm i hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_boole, he, Finset.card_range]
    have h : m i ≤ 2 * (m i - 1) := by obtain ⟨hl, _⟩ := hm i hi; omega
    exact_mod_cast h
  have hpop (j : ℕ) : ((I.filter fun i => j+2 ≤ m i).card : ℝ) ≤ B * (1 / ((j : ℝ) + 2)^2) := by
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using ht (j+2) (by omega)
  calc
    _ ≤ ∑ i ∈ I, 2 * ∑ j ∈ Finset.range N, (if j+2 ≤ m i then (1:ℝ) else 0) :=
      Finset.sum_le_sum hcount
    _ = 2 * ∑ j ∈ Finset.range N, ((I.filter fun i => j+2 ≤ m i).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_boole]
    _ ≤ 2 * ∑ j ∈ Finset.range N, B * (1 / ((j:ℝ)+2)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => hpop j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h : (∑ j ∈ Finset.range N, 1 / ((j:ℝ)+2)^2) ≤ 1 :=
        (reciprocal_tail N).trans (sub_le_self _ (by positivity))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hB) (by norm_num : (0:ℝ) ≤ 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence_mass : ∃ C : ℝ, 0 < C ∧ ∀ (X Y : Finset Plane) (S : Finset Label),
    S ⊆ X ×ˢ Y → ∀ (q : Bool) (I : Finset Motion), (∀ g ∈ I, 2 ≤ (carried S q g).card) →
      (∑ g ∈ I, ((carried S q g).card : ℝ)) ≤ C * (X.card + Y.card) * S.card := by
  classical
  obtain ⟨C, hC, h⟩ := sharp
  refine ⟨2*C, by positivity, fun X Y S hS q I hI => ?_⟩
  let m := fun g => (carried S q g).card
  have hb := sum_of_tail I m S.card (B := C * (X.card + Y.card) * S.card) (by positivity)
    (fun g hg => ⟨hI g hg, Finset.card_le_card (Finset.filter_subset _ _)⟩)
    (fun k hk => h _ _ _ hS q (I.filter fun g => k ≤ m g) k hk (fun _ hg => (Finset.mem_filter.mp hg).2))
  exact hb.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_weight : ∃ C : ℝ, 0 < C ∧ ∀ (A X Y : Finset Plane) (S : Finset Label),
    S ⊆ X ×ˢ Y → Separated A → ∀ (r : ℝ), 0 < r → ∀ E : Circle → Finset Link,
    (∀ z, Ready (A ×ˢ A) z (E z)) →
    (∀ z, ∀ e ∈ E z, e.1 ∈ S ∧ e.2 ∈ S ∧ r ≤ span e) →
    weight E ≤ C * (X.card + Y.card) * S.card / r := by
  classical
  obtain ⟨C, hC, hmass⟩ := incidence_mass
  refine ⟨5*C/4, by positivity, fun A X Y S hS hA r hr E hE he => ?_⟩
  let I := motionList S false 2
  let T := I.biUnion fun g => (carried S false g).image (fun a => (a, g.1))
  have ht : (T.card : ℝ) ≤ ∑ g ∈ I, ((carried S false g).card : ℝ) := by
    apply Nat.cast_le.mpr ?_ |>.trans_eq (Nat.cast_sum ..)
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hI (g : Motion) (hg : g ∈ I) : 2 ≤ (carried S false g).card := by
    exact_mod_cast (mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mp hg
  have hw := incidence_weight hA E hE T r hr (by
    intro z e h
    obtain ⟨ha,hb,hd⟩ := he z e h
    have hm := (hE z).matches hA h
    let g := motion false e.1 e.2
    obtain ⟨h₁, h₂⟩ := hm.carried_by false
    have hca : e.1 ∈ carried S false g := mem_carried.mpr ⟨ha,h₁⟩
    have hcb : e.2 ∈ carried S false g := mem_carried.mpr ⟨hb,h₂⟩
    have hn : e.1 ≠ e.2 := fun hh => hm.1 (congrArg Prod.fst hh)
    have hcard : 2 ≤ (carried S false g).card := Finset.one_lt_card.mpr ⟨_,hca,_,hcb,hn⟩
    have hg : g ∈ I := (mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mpr (by exact_mod_cast hcard)
    refine ⟨hd, e.1, Or.inl rfl, Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨_, hca, rfl⟩)
  calc
    _ ≤ _ := hw
    _ ≤ (C * (X.card + Y.card) * S.card) * (5 / (4 * r)) :=
      mul_le_mul_of_nonneg_right (ht.trans (hmass _ _ _ hS _ _ hI)) (by positivity)
    _ = _ := by ring
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ready_subset {S : Finset Label} {z : Circle} {E F : Finset Link}
    (he : Ready S z E) (hf : F ⊆ E) : Ready S z F :=
  ⟨⟨hf.trans he.1.sub, fun e h => he.1.ne e (hf h),
    fun e h f j => he.1.inj e (hf h) f (hf j)⟩, fun e h => he.2 e (hf h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_cover {ι α : Type*} (T : Finset ι) (Q : Finset α)
    (E : Circle → Finset α) (F : ι → Circle → Finset α)
    (hb : ∀ z, E z ⊆ Q) (hf : ∀ i ∈ T, ∀ z, F i z ⊆ Q)
    (hc : ∀ z, ∀ e ∈ E z, ∃ i ∈ T, e ∈ F i z) : weight E ≤ ∑ i ∈ T, weight (F i) := by
  classical
  let f := fun i z => ((F i z).card : ℝ)
  have hfb : ∀ i ∈ T, Bnd (f i) := fun i hi => Bnd.count (hf i hi)
  calc
    _ ≤ angleMean.val (fun z => ∑ i ∈ T, f i z) := by
      apply angleMean.mono (Bnd.count hb) (Bnd.sum T f hfb)
      intro z
      have h : E z ⊆ T.biUnion (fun i => F i z) := fun e he => Finset.mem_biUnion.mpr (hc z e he)
      change ((E z).card : ℝ) ≤ ∑ i ∈ T, ((F i z).card : ℝ)
      exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le
    _ = _ := angleMean.sum T f hfb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def near (A : Finset Plane) (c : Plane) (r : ℝ) := A.filter fun x => dist x c ≤ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem net_overlap (P : Finset Plane) {r : ℝ} (hr : 0 < r) (hp : Dispersed id r P)
    (x : Plane) : ((near P x (3*r)).card : ℝ) ≤ 169 := by
  let Q := near P x (3*r)
  obtain ⟨B, hb, hcard, hd⟩ := Scales.patch Q x (r := 3*r) (d := r) (by positivity) hr
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hle : B.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hh
    by_contra hn
    exact (hp a (Finset.mem_filter.mp (hb ha)).1 b (Finset.mem_filter.mp (hb hh)).1 hn).not_gt
      (hd a ha b hh))
  have he : 3*r/r = 3 := by field_simp
  rw [he] at hcard
  change (Q.card : ℝ) ≤ 169
  nlinarith only [hcard, (show (B.card : ℝ) ≤ 1 by exact_mod_cast hle)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_near (A P : Finset Plane) {r : ℝ} (hr : 0 < r) (hp : Dispersed id r P) :
    (∑ c ∈ P, ((near A c (3*r)).card : ℝ)) ≤ 169 * A.card := by
  classical
  calc
    _ = ∑ c ∈ P, ∑ x ∈ A, if dist x c ≤ 3*r then (1:ℝ) else 0 := by simp [near, Finset.sum_boole]
    _ = ∑ x ∈ A, ((near P x (3*r)).card : ℝ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_boole, near, dist_comm]
    _ ≤ ∑ _x ∈ A, (169:ℝ) := Finset.sum_le_sum fun x _ => net_overlap P hr hp x
    _ = _ := by simp [mul_comm]
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem band_weight : ∃ K : ℝ, 0 < K ∧ ∀ A : Finset Plane, Separated A → Maximal A →
    ∀ r : ℝ, 1 ≤ r → ∀ E : Circle → Finset Link, (∀ z, Ready (A ×ˢ A) z (E z)) →
    (∀ z, ∀ e ∈ E z, r ≤ span e ∧ span e ≤ 2*r) →
    weight E ≤ K * density A * (A.card : ℝ)^2 := by
  classical
  obtain ⟨C, hC, hcell⟩ := cell_weight
  refine ⟨12 * 169^2 * C, by positivity, fun A hs hm r hr E hE hspan => ?_⟩
  have hr' : 0 < r := by linarith
  obtain ⟨P, _, hp, hcover⟩ := exists_dispersed_cover id r hr'.le A
  let X := fun c => near A c (3*r)
  let n := fun c => ((X c).card : ℝ)
  let S := fun p : Plane × Plane => X p.1 ×ˢ X p.2
  let F := fun p z => (E z).filter fun e => e.1 ∈ S p ∧ e.2 ∈ S p
  have hsub (p : Plane × Plane) (z : Circle) : F p z ⊆ E z := Finset.filter_subset _ _
  have hmass (c : Plane) : n c ≤ 6 * density A * r := by
    have h := disk_bound (B := X c) hm (Finset.filter_subset _ _) (c := c) (r := 3*r)
      (by linarith) (fun _ hx => (Finset.mem_filter.mp hx).2)
    exact h.trans_eq (by ring)
  have hh (p : Plane × Plane) : weight (F p) ≤ 12 * C * density A * (n p.1 * n p.2) := by
    have h := hcell A (X p.1) (X p.2) (S p) (by rfl) hs r hr' (F p)
      (fun z => ready_subset (hE z) (hsub p z))
      (fun z e he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2,
        (hspan z e (hsub p z he)).1⟩)
    have hsize : ((S p).card : ℝ) = n p.1 * n p.2 := by simp [S, n]
    rw [hsize] at h
    apply h.trans
    apply (div_le_iff₀ hr').mpr
    change C * (n p.1 + n p.2) * (n p.1 * n p.2) ≤ _
    have hsum : n p.1 + n p.2 ≤ 12 * density A * r := by linarith only [hmass p.1, hmass p.2]
    have hn (c : Plane) : 0 ≤ n c := Nat.cast_nonneg _
    calc
      _ ≤ C * (12 * density A * r) * (n p.1 * n p.2) := by gcongr
      _ = _ := by ring
  have htotal := weight_cover (P ×ˢ P) ((A ×ˢ A) ×ˢ (A ×ˢ A)) E F (fun z => (hE z).1.sub)
    (fun p _ z => (hsub p z).trans (hE z).1.sub) (by
      intro z e he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp ((hE z).1.sub he)
      obtain ⟨hax,hay⟩ := Finset.mem_product.mp ha
      obtain ⟨hbx,hby⟩ := Finset.mem_product.mp hb
      obtain ⟨c,hc,hxc⟩ := hcover _ hax
      obtain ⟨d,hd,hyd⟩ := hcover _ hay
      change dist e.1.1 c ≤ r at hxc
      change dist e.1.2 d ≤ r at hyd
      have hlen : dist e.1.1 e.2.1 ≤ 2*r := (hspan z e he).2
      have hlen' : dist e.1.2 e.2.2 ≤ 2*r := (hE z).matches hs he |>.2.symm.trans_le hlen
      refine ⟨(c,d), Finset.mem_product.mpr ⟨hc,hd⟩, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
      constructor
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hax, by linarith⟩,
          Finset.mem_filter.mpr ⟨hay, by linarith⟩⟩
      · apply Finset.mem_product.mpr
        constructor
        · refine Finset.mem_filter.mpr ⟨hbx, ?_⟩
          change dist e.2.1 c ≤ 3*r
          linarith only [dist_triangle e.2.1 e.1.1 c, dist_comm e.1.1 e.2.1, hxc, hlen]
        · refine Finset.mem_filter.mpr ⟨hby, ?_⟩
          change dist e.2.2 d ≤ 3*r
          linarith only [dist_triangle e.2.2 e.1.2 d, dist_comm e.1.2 e.2.2, hyd, hlen'])
  let a := 12 * C * density A
  have ha : 0 ≤ a := mul_nonneg (by positivity) (density_nonneg A)
  have hsum := sum_near A P hr' hp
  change ∑ c ∈ P, n c ≤ _ at hsum
  have hnon : 0 ≤ ∑ c ∈ P, n c := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc
    _ ≤ _ := htotal
    _ ≤ ∑ p ∈ P ×ˢ P, a * (n p.1 * n p.2) := Finset.sum_le_sum fun p _ => hh p
    _ = a * ((∑ c ∈ P, n c)^2) := by
      rw [← Finset.mul_sum, Finset.sum_product, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ a * (169 * A.card)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hsum 2) ha
    _ = _ := by dsimp [a]; ring
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_band {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : x ≤ n) :
    ∃ j ∈ Finset.range (Nat.log 2 n + 1), (2:ℝ)^j ≤ x ∧ x ≤ 2 * (2:ℝ)^j := by
  let m := ⌊x⌋₊
  have h₁ : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have h₂ : m ≤ n := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ x)).trans hn
  refine ⟨Nat.log 2 m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h₂)), ?_, ?_⟩
  · have h : (2:ℝ)^(Nat.log 2 m) ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    exact h.trans (Nat.floor_le (by linarith))
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
    have h' : (m:ℝ) + 1 ≤ (2:ℝ)^(Nat.log 2 m + 1) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [pow_succ, mul_comm] at h'
    exact (Nat.lt_floor_add_one x).le.trans h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coarse_graph : ∃ K : ℝ, 0 < K ∧ ∀ A : Finset Plane, Separated A → Maximal A →
    1 ≤ density A → ∀ E : Circle → Finset Link, (∀ z, Ready (A ×ˢ A) z (E z)) →
    weight E ≤ (A.card : ℝ)^2 * (K * density A * (1 + Real.log A.card)) := by
  classical
  obtain ⟨C, hC, hband⟩ := band_weight
  refine ⟨2*C, by positivity, fun A hs hm hd E hE => ?_⟩
  let J := Finset.range (Nat.log 2 A.card + 1)
  let R := fun j : ℕ => (2:ℝ)^j
  let F := fun j z => (E z).filter fun e => R j ≤ span e ∧ span e ≤ 2*R j
  have hsub (j : ℕ) (z : Circle) : F j z ⊆ E z := Finset.filter_subset _ _
  have hD : D A ≤ A.card := by
    have h := (le_div_iff₀ (denom_pos A)).mp hd
    exact (le_max_right _ _).trans (by simpa only [one_mul] using h)
  have hweight := weight_cover J ((A ×ˢ A) ×ˢ (A ×ˢ A)) E F (fun z => (hE z).1.sub)
    (fun j _ z => (hsub j z).trans (hE z).1.sub) (by
      intro z e he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp ((hE z).1.sub he)
      have hx := (Finset.mem_product.mp ha).1
      have hy := (Finset.mem_product.mp hb).1
      obtain ⟨j,hj,h⟩ := dyadic_band (one_le_dist hs hx hy ((hE z).matches hs he).1)
        ((Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy).trans hD)
      exact ⟨j,hj,Finset.mem_filter.mpr ⟨he,h⟩⟩)
  have hh (j : ℕ) : weight (F j) ≤ C * density A * (A.card : ℝ)^2 :=
    hband A hs hm (R j) (one_le_pow₀ (by norm_num)) (F j)
      (fun z => ready_subset (hE z) (hsub j z)) (fun _ _ h => (Finset.mem_filter.mp h).2)
  have hcount : (J.card : ℝ) ≤ 2 * (1 + Real.log A.card) := by
    have h := Scales.stride_bound A.card
    simp only [Scales.stride, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
    simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    _ ≤ _ := hweight
    _ ≤ ∑ _j ∈ J, C * density A * (A.card : ℝ)^2 := Finset.sum_le_sum fun j _ => hh j
    _ = (J.card : ℝ) * (C * density A * (A.card : ℝ)^2) := by simp
    _ ≤ (2 * (1 + Real.log A.card)) * (C * density A * (A.card : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring
end Diameter100.MotionIncidence
namespace Diameter100.MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optimal_polylog : ∃ K : ℝ, 0 < K ∧ ∀ A : Finset Plane, Separated A → Maximal A →
    10^33 ≤ density A → ∀ t, Optimal A t →
    (t:ℝ) ≤ K * (1 + Real.log A.card)^2 := by
  obtain ⟨C, hC, hupper⟩ := coarse_graph
  let B := max (162 * 2^20 : ℝ) (10^133 * C)
  have hB₁ : (162 * 2^20 : ℝ) ≤ B := le_max_left _ _
  have hB₂ : 10^133 * C ≤ B := le_max_right _ _
  have hB : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 162 * 2^20).trans hB₁
  refine ⟨B^3, by positivity, fun A hs hm hd t ht => ?_⟩
  let ρ := crowdProb A t
  let L := 1 + Real.log A.card
  have hL : 0 ≤ L := by dsimp [L]; linarith only [Real.log_natCast_nonneg A.card]
  obtain ⟨E, hE, he⟩ := ht.graph hs hd
  have h := hupper A hs hm (by linarith) E (fun z => (hE z).1)
  have hn : 0 < (A.card : ℝ) := (lt_of_lt_of_le (by positivity) hd).trans_le (density_le_card A)
  have hu : (t:ℝ) * ρ^5 ≤ B * density A * L := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    calc
      _ ≤ 10^133 * weight E := by simpa only [mul_assoc] using he
      _ ≤ 10^133 * ((A.card:ℝ)^2 * (C * density A * L)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (A.card:ℝ)^2 * ((10^133*C) * density A * L) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨hρ, hρ'⟩ := crowdProb_bounds A t
  have hl : density A ^ 2 ≤ B * t * ρ^20 :=
    ht.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB₁ (Nat.cast_nonneg t)) (by positivity))
  have hlim := (cancel_threshold hB (by linarith : 1 ≤ density A) (by exact_mod_cast ht.1)
    hρ hρ' hl hu).2
  change (t:ℝ) ≤ B^3 * L^2
  apply le_of_sq_le_sq _ (by positivity)
  exact hlim.trans_eq (by ring)
end Diameter100.MotionIncidence
namespace Diameter100.Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem occupied_entropy {ι : Type*} (I : Finset ι) (f a : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hf : ∀ i ∈ I, 0 < f i) (ha : ∀ i ∈ I, 0 < a i) :
    (∑ i ∈ I, f i) - q * (∑ i ∈ I, a i) ≤
      (∑ i ∈ I, f i * Real.log (f i / a i)) - (∑ i ∈ I, f i) * Real.log q := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hf' := hf i hi
  have ha' := ha i hi
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < q * a i / f i by positivity)) hf'.le
  rw [Real.log_div (by positivity) hf'.ne', Real.log_mul hq.ne' ha'.ne'] at h
  rw [Real.log_div hf'.ne' ha'.ne']
  have he : f i * (q * a i / f i - 1) = q * a i - f i := by field_simp
  linarith only [h.trans_eq he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_telescope (D e : ℕ → ℝ) (b N : ℕ) {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ D j) (hhi : ∀ j, D j ≤ hi)
    (he : ∀ j < N, e j ≤ D (j+b) - D j) :
    ∑ j ∈ Finset.range N, e j ≤ (b:ℝ) * (hi-lo) := by
  have ht : (∑ j ∈ Finset.range N, D (j+b)) - (∑ j ∈ Finset.range N, D j) =
      (∑ j ∈ Finset.range b, D (j+N)) - (∑ j ∈ Finset.range b, D j) := by
    have hs (n k : ℕ) : ∑ j ∈ Finset.range (n+k), D j =
        (∑ j ∈ Finset.range n, D j) + ∑ j ∈ Finset.range k, D (j+n) := by
      rw [Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => congrArg D (Nat.add_comm _ _))
    have h₁ := hs b N
    have h₂ := hs N b
    rw [Nat.add_comm b N] at h₁
    linarith
  have h₁ := Finset.sum_le_sum (s := Finset.range b) (fun j _ => hhi (j+N))
  have h₂ := Finset.sum_le_sum (s := Finset.range b) (fun j _ => hlo j)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (D (j+b) - D j) := Finset.sum_le_sum fun j hj => he j (Finset.mem_range.mp hj)
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, ht]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁ h₂
      linarith only [h₁,h₂]
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
end Diameter100.Scales
namespace Diameter100.Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure OccupiedLevel (ι : Type*) (f a : ℝ) where
  cells : Finset ι
  subpop : ι → ℝ
  pop : ι → ℝ
  pos : ∀ i ∈ cells, 0 < subpop i
  le_pop : ∀ i ∈ cells, subpop i ≤ pop i
  subpop_sum : ∑ i ∈ cells, subpop i = f
  pop_sum : ∑ i ∈ cells, pop i ≤ a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def OccupiedLevel.entropy {ι : Type*} {f a : ℝ} (P : OccupiedLevel ι f a) :=
  ∑ i ∈ P.cells, P.subpop i * Real.log (P.subpop i / P.pop i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OccupiedLevel.bounds {ι : Type*} {f a : ℝ} (P : OccupiedLevel ι f a)
    (hf : 0 < f) (ha : 0 < a) : f * Real.log (f/a) ≤ P.entropy ∧ P.entropy ≤ 0 := by
  have hq := div_pos hf ha
  have ht := occupied_entropy P.cells P.subpop P.pop hq P.pos (fun i hi => (P.pos i hi).trans_le (P.le_pop i hi))
  rw [P.subpop_sum] at ht
  have hsum : f/a * (∑ i ∈ P.cells, P.pop i) ≤ f :=
    (mul_le_mul_of_nonneg_left P.pop_sum hq.le).trans_eq (div_mul_cancel₀ f ha.ne')
  constructor
  · change _ ≤ ∑ i ∈ P.cells, _
    linarith only [hsum,ht]
  · apply Finset.sum_nonpos
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (P.pos i hi).le (Real.log_nonpos (by
      exact div_nonneg (P.pos i hi).le ((P.pos i hi).le.trans (P.le_pop i hi)))
        ((div_le_one ((P.pos i hi).trans_le (P.le_pop i hi))).mpr (P.le_pop i hi)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def OccupiedLevel.missing {ι κ : Type*} [DecidableEq ι] {f a : ℝ}
    (P : OccupiedLevel ι f a) (Q : OccupiedLevel κ f a) (p : κ → ι) : ℝ :=
  ∑ i ∈ P.cells, (P.subpop i - (P.subpop i / P.pop i) *
    ∑ j ∈ Q.cells.filter (fun j => p j = i), Q.pop j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OccupiedLevel.refinement {ι κ : Type*} [DecidableEq ι] {f a : ℝ}
    (P : OccupiedLevel ι f a) (Q : OccupiedLevel κ f a) (p : κ → ι)
    (hmap : ∀ j ∈ Q.cells, p j ∈ P.cells)
    (hsum : ∀ i ∈ P.cells, ∑ j ∈ Q.cells.filter (fun j => p j = i), Q.subpop j = P.subpop i) :
    P.missing Q p ≤ Q.entropy - P.entropy := by
  classical
  let g := fun i => P.subpop i * Real.log (P.subpop i / P.pop i)
  let h := fun j => Q.subpop j * Real.log (Q.subpop j / Q.pop j)
  have hlocal (i : ι) (hi : i ∈ P.cells) :
      P.subpop i - (P.subpop i/P.pop i) * (∑ j ∈ Q.cells.filter (fun j => p j = i), Q.pop j) ≤
        (∑ j ∈ Q.cells.filter (fun j => p j = i), h j) - g i := by
    have hq := div_pos (P.pos i hi) ((P.pos i hi).trans_le (P.le_pop i hi))
    have ht := occupied_entropy (Q.cells.filter (fun j => p j = i)) Q.subpop Q.pop hq
      (fun j hj => Q.pos j (Finset.mem_filter.mp hj).1)
      (fun j hj => (Q.pos j (Finset.mem_filter.mp hj).1).trans_le (Q.le_pop j (Finset.mem_filter.mp hj).1))
    rwa [hsum i hi] at ht
  calc
    _ ≤ ∑ i ∈ P.cells, ((∑ j ∈ Q.cells.filter (fun j => p j = i), h j) - g i) :=
      Finset.sum_le_sum hlocal
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to hmap]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_missing {ι : Type*} [DecidableEq ι] {f a : ℝ} (hf : 0 < f) (ha : 0 < a)
    (P : ℕ → OccupiedLevel ι f a) (b N : ℕ) (p : ℕ → ι → ι)
    (hm : ∀ n < N, ∀ j ∈ (P (n+b)).cells, p n j ∈ (P n).cells)
    (hs : ∀ n < N, ∀ i ∈ (P n).cells,
      ∑ j ∈ (P (n+b)).cells.filter (fun j => p n j = i), (P (n+b)).subpop j = (P n).subpop i) :
    ∑ n ∈ Finset.range N, (P n).missing (P (n+b)) (p n) ≤ (b:ℝ) * f * Real.log (a/f) := by
  have h := entropy_telescope (fun n => (P n).entropy) (fun n => (P n).missing (P (n+b)) (p n)) b N
    (fun n => ((P n).bounds hf ha).1) (fun n => ((P n).bounds hf ha).2)
    (fun n hn => (P n).refinement _ _ (hm n hn) (hs n hn))
  apply h.trans_eq
  rw [Real.log_div hf.ne' ha.ne', Real.log_div ha.ne' hf.ne']
  ring
end Diameter100.Scales
namespace Diameter100.Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cellPop {α ι : Type*} [DecidableEq ι] (F : Finset α) (k : α → ι) (i : ι) : ℝ :=
  ((F.filter fun x => k x = i).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def occupiedOfMap {α ι : Type*} [DecidableEq ι] (A F : Finset α) (hF : F ⊆ A)
    (k : α → ι) : OccupiedLevel ι F.card A.card where
  cells := F.image k
  subpop := cellPop F k
  pop := cellPop A k
  pos i hi := by
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp hi
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩)
  le_pop _ _ := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hF))
  subpop_sum := by
    unfold cellPop
    exact_mod_cast (Finset.card_eq_sum_card_image k F).symm
  pop_sum := by
    unfold cellPop
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter A (F.image k) k).trans_le
      (Finset.card_le_card (Finset.filter_subset _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_of_nested_maps {α ι : Type*} [DecidableEq ι] (A F : Finset α)
    (hF : F ⊆ A) (hpos : F.Nonempty) (k : ℕ → α → ι) (b N : ℕ) (p : ℕ → ι → ι)
    (href : ∀ n < N, ∀ x ∈ A, p n (k (n+b) x) = k n x) :
    (∑ n ∈ Finset.range N, (occupiedOfMap A F hF (k n)).missing
      (occupiedOfMap A F hF (k (n+b))) (p n)) / F.card ≤ (b:ℝ) * Real.log (A.card / (F.card:ℝ)) := by
  classical
  have hf : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hpos)
  have ha : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hpos.mono hF))
  apply (div_le_iff₀ hf).mpr
  apply (entropy_missing hf ha (fun n => occupiedOfMap A F hF (k n)) b N p ?_ ?_).trans_eq
  · ring
  · intro n hn j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    rw [href n hn x (hF hx)]
    exact Finset.mem_image_of_mem _ hx
  · intro n hn i _
    let J := (F.image (k (n+b))).filter (fun j => p n j = i)
    have he : (F.filter fun x => k (n+b) x ∈ J) = F.filter (fun x => k n x = i) := by
      ext x
      by_cases hx : x ∈ F
      · simp only [Finset.mem_filter, J, hx, true_and,
          Finset.mem_image_of_mem (k (n+b)) hx, href n hn x (hF hx)]
      · simp [hx]
    change (∑ j ∈ J, cellPop F (k (n+b)) j) = cellPop F (k n) i
    unfold cellPop
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter F J (k (n+b))).trans (congrArg Finset.card he)
end Diameter100.Scales
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Space := (Fin 4 → ℝ) × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lift (a : Label) : Space :=
  (![(src a).re, (src a).im, (tgt a).re, (tgt a).im], Complex.normSq (src a) - Complex.normSq (tgt a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def linear (b : Label) : Space →ₗ[ℝ] ℝ where
  toFun v := v.2 - 2 * ((src b).re * v.1 0 + (src b).im * v.1 1) +
    2 * ((tgt b).re * v.1 2 + (tgt b).im * v.1 3)
  map_add' v w := by simp [Pi.add_apply]; ring
  map_smul' c v := by simp [Pi.smul_apply]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def evaluate (b : Label) (v : Space) : ℝ :=
  linear b v + (Complex.normSq (src b) - Complex.normSq (tgt b))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evaluate_lift (a b : Label) :
    evaluate b (lift a) = dist a.1 b.1 ^ 2 - dist a.2 b.2 ^ 2 := by
  rw [← norm_vec, ← norm_vec]
  simp [evaluate, linear, lift, vec, src, tgt, Complex.sq_norm, Complex.normSq_apply]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contact_iff (a b : Label) :
    evaluate b (lift a) = 0 ↔ dist a.1 b.1 = dist a.2 b.2 := by
  rw [evaluate_lift, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dot (u z : ℂ) : ℝ := u.re * z.re + u.im * z.im
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def det (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def solve (u v : ℂ) (s t : ℝ) : ℂ :=
  ⟨(s * v.im - t * u.im) / det u v, (u.re * t - v.re * s) / det u v⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solve_eqs {u v : ℂ} (hd : det u v ≠ 0) (s t : ℝ) :
    dot u (solve u v s t) = s ∧ dot v (solve u v s t) = t := by
  constructor <;> dsimp [dot, solve] <;> field_simp <;> unfold det <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solve_unique {u v y : ℂ} (hd : det u v ≠ 0) (s t : ℝ)
    (hu : dot u y = s) (hv : dot v y = t) : y = solve u v s t := by
  rw [← hu, ← hv]
  apply Complex.ext <;> dsimp [solve, dot] <;> field_simp <;> unfold det <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def residual (a : Label) (x y : ℂ) : ℝ :=
  Complex.normSq (x - src a) - Complex.normSq (y - tgt a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rhs (a b : Label) (x : ℂ) : ℝ :=
  dot (src b - src a) x +
  (Complex.normSq (tgt b) - Complex.normSq (tgt a) - Complex.normSq (src b) + Complex.normSq (src a)) / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residual_sub (a b : Label) (x y : ℂ) : residual b x y - residual a x y =
    2 * (dot (tgt b - tgt a) y - rhs a b x) := by
  simp only [residual, rhs, dot, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def targetAt (a b c : Label) (x : ℂ) :=
  solve (tgt b - tgt a) (tgt c - tgt a) (rhs a b x) (rhs a c x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def locus (a b c : Label) (x : ℂ) : ℝ :=
  residual a x (targetAt a b c x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_contacts {a b c : Label} (hd : det (tgt b - tgt a) (tgt c - tgt a) ≠ 0) (x y : ℂ) :
    residual a x y = 0 ∧ residual b x y = 0 ∧ residual c x y = 0 ↔
    y = targetAt a b c x ∧ locus a b c x = 0 := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    have h := solve_unique hd (rhs a b x) (rhs a c x) (y := y)
      (by linarith only [ha,hb,residual_sub a b x y]) (by linarith only [ha,hc,residual_sub a c x y])
    exact ⟨h, by simpa only [locus, ← show y = targetAt a b c x from h] using ha⟩
  · rintro ⟨rfl,h⟩
    change residual a x (targetAt a b c x) = 0 at h
    obtain ⟨hb,hc⟩ := solve_eqs hd (rhs a b x) (rhs a c x)
    change dot _ (targetAt a b c x) = _ at hb hc
    exact ⟨h, by linarith only [h,hb,residual_sub a b x (targetAt a b c x)],
      by linarith only [h,hc,residual_sub a c x (targetAt a b c x)]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residual_at (a b : Label) :
    residual b (src a) (tgt a) = dist a.1 b.1 ^ 2 - dist a.2 b.2 ^ 2 := by
  rw [← norm_vec, ← norm_vec, Complex.sq_norm, Complex.sq_norm]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem locus_nonzero {a b c : Label} (hd : det (tgt b - tgt a) (tgt c - tgt a) ≠ 0)
    (hne : dist a.1 b.1 ≠ dist a.2 b.2) : locus a b c (src a) ≠ 0 := by
  intro h
  obtain ⟨ha,hb,_⟩ := (three_contacts hd (src a) (targetAt a b c (src a))).mpr ⟨rfl,h⟩
  have hy : targetAt a b c (src a) = tgt a := by
    apply sub_eq_zero.mp
    simpa [residual] using ha
  rw [hy,residual_at,sub_eq_zero,sq_eq_sq₀ dist_nonneg dist_nonneg] at hb
  exact hne hb
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Quadratic (f : ℂ → ℝ) : Prop :=
  ∃ A B C D E F : ℝ, ∀ z : ℂ, f z =
    A * z.re ^ 2 + B * z.re * z.im + C * z.im ^ 2 + D * z.re + E * z.im + F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_affine (a b c : Label) :
    ∃ A B C D E F : ℝ, ∀ x : ℂ,
      (targetAt a b c x).re = A * x.re + B * x.im + C ∧
      (targetAt a b c x).im = D * x.re + E * x.im + F := by
  let u := tgt b - tgt a
  let v := tgt c - tgt a
  let l := src b - src a
  let m := src c - src a
  let s := rhs a b 0
  let t := rhs a c 0
  let d := det u v
  have he (p q : Label) (x : ℂ) :
      rhs p q x = dot (src q-src p) x + rhs p q 0 := by simp [rhs, dot]
  refine ⟨(l.re*v.im-m.re*u.im)/d, (l.im*v.im-m.im*u.im)/d, (s*v.im-t*u.im)/d,
    (u.re*m.re-v.re*l.re)/d, (u.re*m.im-v.re*l.im)/d, (u.re*t-v.re*s)/d, fun x => ?_⟩
  change (rhs a b x * v.im - rhs a c x * u.im)/d = _ ∧ (u.re*rhs a c x-v.re*rhs a b x)/d = _
  rw [he a b x, he a c x]
  change ((dot l x+s)*v.im-(dot m x+t)*u.im)/d = _ ∧ (u.re*(dot m x+t)-v.re*(dot l x+s))/d = _
  constructor <;> unfold dot <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem locus_quadratic (a b c : Label) : Quadratic (locus a b c) := by
  obtain ⟨A,B,C,D,E,F,h⟩ := target_affine a b c
  let u := src a
  let v := tgt a
  let p := C - v.re
  let q := F - v.im
  refine ⟨1-A^2-D^2, -2*(A*B+D*E), 1-B^2-E^2, -2*(u.re+A*p+D*q),
    -2*(u.im+B*p+E*q), u.re^2+u.im^2-p^2-q^2, fun z => ?_⟩
  obtain ⟨hr,hi⟩ := h z
  simp only [locus, residual, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr, hi]
  dsimp [u,v,p,q]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_contact_cap (A : Finset Plane) (T : Finset Label) (hT : T ⊆ A ×ˢ A)
    {a b c : Label} (hd : det (tgt b-tgt a) (tgt c-tgt a) ≠ 0)
    (hne : dist a.1 b.1 ≠ dist a.2 b.2)
    (h : ∀ e ∈ T, ∀ j ∈ ({a,b,c} : Finset Label), evaluate j (lift e) = 0)
    (K : ℕ) (hcap : ∀ f : ℂ → ℝ, Quadratic f → (∃ z, f z ≠ 0) →
      ∀ S ⊆ A, (∀ x ∈ S, f (planeIso.symm x) = 0) → S.card ≤ K) :
    T.card ≤ K := by
  classical
  have hc (e : Label) (he : e ∈ T) : tgt e = targetAt a b c (src e) ∧ locus a b c (src e) = 0 := by
    have hh (j : Label) (hj : j ∈ ({a,b,c} : Finset Label)) : residual j (src e) (tgt e) = 0 := by
      rw [residual_at, ← evaluate_lift]
      exact h e he j hj
    exact (three_contacts hd _ _).mp ⟨hh a (by simp),hh b (by simp),hh c (by simp)⟩
  have hi : Set.InjOn Prod.fst (T : Set Label) := by
    intro e he f hf heq
    have hs : src e = src f := congrArg planeIso.symm heq
    exact Prod.ext heq (planeIso.symm.injective ((hc e he).1.trans (hs ▸ (hc f hf).1.symm)))
  rw [← Finset.card_image_of_injOn hi]
  apply hcap _ (locus_quadratic a b c) ⟨_,locus_nonzero hd hne⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (hT he)).1
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (hc e he).2
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_residual (a b c : Label) (t : ℝ)
    (hs : src c = src a + (t:ℂ) * (src b-src a))
    (ht : tgt c = tgt a + (t:ℂ) * (tgt b-tgt a)) (x y : ℂ) :
    (1-t) * residual a x y + t * residual b x y - residual c x y =
      t*(1-t)*(dist a.1 b.1 ^ 2 - dist a.2 b.2 ^ 2) := by
  rw [← residual_at]
  simp only [residual, hs, ht, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_collinear_triple {a b c : Label} {t : ℝ} (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
    (hs : src c = src a + (t:ℂ) * (src b-src a)) (ht : tgt c = tgt a + (t:ℂ) * (tgt b-tgt a))
    (hne : dist a.1 b.1 ≠ dist a.2 b.2) (x y : ℂ) :
    ¬(residual a x y = 0 ∧ residual b x y = 0 ∧ residual c x y = 0) := by
  rintro ⟨ha,hb,hc⟩
  have h := affine_residual a b c t hs ht x y
  rw [ha,hb,hc,mul_zero,mul_zero,add_zero,sub_zero] at h
  have hsq := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero ht₀ (sub_ne_zero.mpr (Ne.symm ht₁)))
  exact hne ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp hsq))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evaluate_swap (a b : Label) :
    evaluate b.swap (lift a.swap) = -evaluate b (lift a) := by
  rw [evaluate_lift,evaluate_lift]
  dsimp only [Prod.swap]
  ring
end Diameter100.Contacts
namespace Diameter100.Contacts
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_contact_count (T : Finset Label) (X : Finset Plane) {a b : Label}
    (hab : tgt b ≠ tgt a) (hX : ∀ e ∈ T, e.1 ∈ X)
    (h : ∀ e ∈ T, evaluate a (lift e) = 0 ∧ evaluate b (lift e) = 0) : T.card ≤ X.card * 2 := by
  classical
  let d := tgt b-tgt a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  let f := fun e : Label => (tgt e - tgt a)/d
  have hnorm (e : Label) (he : e ∈ T) :
      ‖f e‖ = dist e.1 a.1 / ‖d‖ ∧ ‖f e-1‖ = dist e.1 b.1 / ‖d‖ := by
    obtain ⟨ha,hb⟩ := h e he
    have h₁ := (contact_iff e a).mp ha
    have h₂ := (contact_iff e b).mp hb
    have heq : f e - 1 = (tgt e - tgt b)/d := by
      dsimp only [f]
      rw [div_sub_one hd]
      congr 1
      dsimp [d]
      abel
    constructor
    · rw [h₁, ← norm_vec]
      exact norm_div _ _
    · rw [heq,h₂,← norm_vec]
      exact norm_div _ _
  have hcount (x : Plane) : ((T.filter fun e => e.1 = x).card : ℝ) ≤ 2 := by
    let Q := T.filter fun e => e.1 = x
    change (Q.card : ℝ) ≤ 2
    rcases Q.eq_empty_or_nonempty with he | ⟨p,hp⟩
    · simp [he]
    obtain ⟨hpT,hpx⟩ := Finset.mem_filter.mp hp
    have hi : Set.InjOn f (Q : Set Label) := by
      intro e he g hg hh
      have hsrc := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm
      have hy : tgt e = tgt g := sub_left_inj.mp ((div_left_inj' hd).mp hh)
      exact Prod.ext hsrc (planeIso.symm.injective hy)
    have hsub : Q.image f ⊆ {f p, conj (f p)} := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨heT,hex⟩ := Finset.mem_filter.mp he
      obtain ⟨h₁,h₂⟩ := hnorm e heT
      obtain ⟨h₃,h₄⟩ := hnorm p hpT
      rw [hex,← hpx] at h₁ h₂
      simpa only [Finset.mem_insert,Finset.mem_singleton] using two_anchors (h₁.trans h₃.symm) (h₂.trans h₄.symm)
    have hsize := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
    rw [Finset.card_image_of_injOn hi,Finset.card_singleton] at hsize
    exact_mod_cast hsize
  exact_mod_cast card_le_of_fibers T X Prod.fst 2 hX (fun x _ => hcount x)
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proportional {u v : ℂ} (hu : u ≠ 0) (hd : det u v = 0) : ∃ t : ℝ, v = (t:ℂ)*u := by
  unfold det at hd
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := fun h => hu (Complex.ext hr h)
    refine ⟨v.im/u.im, Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hr, mul_zero, zero_mul, sub_zero]
      rw [hr,zero_mul,zero_sub,neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hi
    · simp [hi]
  · refine ⟨v.re/u.re, Complex.ext ?_ ?_⟩
    · simp [hr]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      field_simp
      linarith only [hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pencil (a b c : Label) (t : ℝ) (x : ℂ) : ℝ := rhs a c x - t*rhs a b x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pencil_value (a b c : Label) (t : ℝ) (x : ℂ) :
    pencil a b c t x = ((src c-src a).re-t*(src b-src a).re)*x.re +
      ((src c-src a).im-t*(src b-src a).im)*x.im + pencil a b c t 0 := by
  simp [pencil, rhs, dot]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pencil_quad (a b c : Label) (t : ℝ) : Quadratic (pencil a b c t) := by
  refine ⟨0,0,0,(src c-src a).re-t*(src b-src a).re,(src c-src a).im-t*(src b-src a).im,
    pencil a b c t 0, fun x => ?_⟩
  simpa only [zero_mul, zero_add] using pencil_value a b c t x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pencil_vanishes {a b c : Label} {t : ℝ}
    (h : ∀ x, pencil a b c t x = 0) : src c = src a + (t:ℂ)*(src b-src a) := by
  have hr := pencil_value a b c t 1
  have hi := pencil_value a b c t Complex.I
  simp only [h,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.sub_re,
    Complex.sub_im,mul_zero,mul_one,add_zero,zero_add] at hr hi
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,zero_mul,sub_zero,add_zero]
  · linarith only [hr]
  · linarith only [hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pencil_zero_of_contacts {a b c : Label} {t : ℝ} (ht : tgt c-tgt a = (t:ℂ)*(tgt b-tgt a))
    (x y : ℂ) (ha : residual a x y = 0) (hb : residual b x y = 0) (hc : residual c x y = 0) :
    pencil a b c t x = 0 := by
  have h₁ : rhs a b x = dot (tgt b-tgt a) y := by linarith only [residual_sub a b x y,ha,hb]
  have h₂ : rhs a c x = dot (tgt c-tgt a) y := by linarith only [residual_sub a c x y,ha,hc]
  rw [pencil,h₁,h₂,ht]
  simp [dot]
  ring
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ConicCap (A : Finset Plane) (K : ℕ) : Prop :=
  ∀ f : ℂ → ℝ, Quadratic f → (∃ z, f z ≠ 0) → ∀ S ⊆ A,
    (∀ x ∈ S, f (planeIso.symm x) = 0) → S.card ≤ K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem label_ext {a b : Label} (hs : src a = src b) (ht : tgt a = tgt b) : a = b :=
  Prod.ext (planeIso.symm.injective hs) (planeIso.symm.injective ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_contact_bound_ordered (A : Finset Plane) (T : Finset Label) (hT : T ⊆ A ×ˢ A)
    {a b c : Label} (hab : tgt b ≠ tgt a) (hca : c ≠ a) (hcb : c ≠ b)
    (hne : dist a.1 b.1 ≠ dist a.2 b.2)
    (h : ∀ e ∈ T, ∀ j ∈ ({a,b,c} : Finset Label), evaluate j (lift e) = 0)
    {K : ℕ} (hcap : ConicCap A K) : T.card ≤ K * 2 := by
  classical
  by_cases hd : det (tgt b-tgt a) (tgt c-tgt a) ≠ 0
  · exact (three_contact_cap A T hT hd hne h K hcap).trans (by omega)
  obtain ⟨t,ht⟩ := proportional (sub_ne_zero.mpr hab) (not_ne_iff.mp hd)
  have hres (e : Label) (he : e ∈ T) (j : Label) (hj : j ∈ ({a,b,c} : Finset Label)) :
      residual j (src e) (tgt e) = 0 := by
    rw [residual_at,← evaluate_lift]
    exact h e he j hj
  let f := pencil a b c t
  have hzero (e : Label) (he : e ∈ T) : f (src e) = 0 := pencil_zero_of_contacts ht _ _
    (hres e he a (by simp)) (hres e he b (by simp)) (hres e he c (by simp))
  by_cases hn : ∃ z, f z ≠ 0
  · let X := T.image Prod.fst
    have hx : X ⊆ A := by
      intro x hm
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_product.mp (hT he)).1
    have hsize := hcap f (pencil_quad a b c t) hn X hx (by
      intro x hm
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
      exact hzero e he)
    exact (two_contact_count T X hab (fun _ he => Finset.mem_image_of_mem _ he)
      (fun e he => ⟨h e he a (by simp), h e he b (by simp)⟩)).trans (Nat.mul_le_mul_right 2 hsize)
  push Not at hn
  have hs := pencil_vanishes hn
  have ht' : tgt c = tgt a + (t:ℂ)*(tgt b-tgt a) := by rw [← ht]; abel
  have h₀ : t ≠ 0 := by
    intro hh
    subst t
    exact hca (label_ext (by simpa using hs) (by simpa using ht'))
  have h₁ : t ≠ 1 := by
    intro hh
    subst t
    exact hcb (label_ext (by simpa using hs) (by simpa using ht'))
  have hem : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro e he
    exact no_collinear_triple h₀ h₁ hs ht' hne _ _ ⟨hres e he a (by simp),
      hres e he b (by simp),hres e he c (by simp)⟩)
  simp [hem]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_contact_bound (A : Finset Plane) (T : Finset Label) (hT : T ⊆ A ×ˢ A)
    {a b c : Label} (hca : c ≠ a) (hcb : c ≠ b) (hne : dist a.1 b.1 ≠ dist a.2 b.2)
    (h : ∀ e ∈ T, ∀ j ∈ ({a,b,c} : Finset Label), evaluate j (lift e) = 0)
    {K : ℕ} (hcap : ConicCap A K) : T.card ≤ 2*K := by
  classical
  rw [Nat.mul_comm]
  by_cases hy : tgt b ≠ tgt a
  · exact three_contact_bound_ordered A T hT hy hca hcb hne h hcap
  have hx : src b ≠ src a := fun hs => by
    have he := label_ext hs (not_ne_iff.mp hy)
    exact hne (by simp [he])
  let U := T.image Prod.swap
  have hU : U ⊆ A ×ˢ A := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hT hp)
    exact Finset.mem_product.mpr ⟨h₂,h₁⟩
  have hc : U.card = T.card := Finset.card_image_of_injective _ Prod.swap_injective
  rw [← hc]
  apply three_contact_bound_ordered A U hU (a := a.swap) (b := b.swap) (c := c.swap) hx
    (fun he => hca (Prod.swap_injective he)) (fun he => hcb (Prod.swap_injective he)) (Ne.symm hne) _ hcap
  intro e he j hj
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> rw [evaluate_swap, h p hp _ (by simp), neg_zero]
end Diameter100.Contacts
namespace Diameter100.Contacts
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def anchor (p a b : Plane) : ℂ := vec p a / vec b a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchor_gap (p q a b : Plane) :
    ‖anchor p a b - anchor q a b‖ = dist p q / dist b a := by
  rw [anchor,anchor,← sub_div,vec_sub,norm_div,norm_vec,norm_vec]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchor_dichotomies {a b e : Label} (hm : Match b a)
    (ha : dist e.1 a.1 = dist e.2 a.2) (hb : dist e.1 b.1 = dist e.2 b.2) :
    anchor e.2 a.2 b.2 = anchor e.1 a.1 b.1 ∨
    anchor e.2 a.2 b.2 = conj (anchor e.1 a.1 b.1) := by
  apply two_anchors
  · simp only [anchor,norm_div,norm_vec,ha,hm.2]
  · have hx : anchor b.1 a.1 b.1 = 1 := div_self (vec_ne_zero hm.1)
    have hn : b.2 ≠ a.2 := fun h => hm.1 (dist_eq_zero.mp (hm.2.trans (dist_eq_zero.mpr h)))
    have hy : anchor b.2 a.2 b.2 = 1 := div_self (vec_ne_zero hn)
    calc
      _ = dist e.2 b.2 / dist b.2 a.2 := by rw [← hy,anchor_gap]
      _ = dist e.1 b.1 / dist b.1 a.1 := by rw [hb,hm.2]
      _ = _ := by rw [← hx,anchor_gap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_orientation {a b e f : Label} (hm : Match b a) (q : Bool)
    (he : anchor e.2 a.2 b.2 = flip q (anchor e.1 a.1 b.1))
    (hf : anchor f.2 a.2 b.2 = flip q (anchor f.1 a.1 b.1)) :
    dist e.1 f.1 = dist e.2 f.2 := by
  have h : ‖anchor e.2 a.2 b.2 - anchor f.2 a.2 b.2‖ =
      ‖anchor e.1 a.1 b.1 - anchor f.1 a.1 b.1‖ := by rw [he,hf,← flip_sub,norm_flip]
  rw [anchor_gap,anchor_gap,hm.2] at h
  exact ((div_left_inj' (hm.2 ▸ dist_ne_zero.mpr hm.1)).mp h).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_contact_pair {a b e f g : Label} (hm : Match b a)
    (h : ∀ p ∈ ({e,f,g} : Finset Label), ∀ j ∈ ({a,b} : Finset Label), evaluate j (lift p) = 0) :
    dist e.1 f.1 = dist e.2 f.2 ∨ dist e.1 g.1 = dist e.2 g.2 ∨ dist f.1 g.1 = dist f.2 g.2 := by
  classical
  let Q := fun (p : Label) (q : Bool) => anchor p.2 a.2 b.2 = flip q (anchor p.1 a.1 b.1)
  have hc (p : Label) (hp : p ∈ ({e,f,g} : Finset Label)) : Q p false ∨ Q p true :=
    anchor_dichotomies hm ((contact_iff p a).mp (h p hp a (by simp))) ((contact_iff p b).mp (h p hp b (by simp)))
  rcases hc e (by simp) with he|he <;> rcases hc f (by simp) with hf|hf
  · exact Or.inl (same_orientation hm false he hf)
  · rcases hc g (by simp) with hg|hg
    · exact Or.inr (Or.inl (same_orientation hm false he hg))
    · exact Or.inr (Or.inr (same_orientation hm true hf hg))
  · rcases hc g (by simp) with hg|hg
    · exact Or.inr (Or.inr (same_orientation hm false hf hg))
    · exact Or.inr (Or.inl (same_orientation hm true he hg))
  · exact Or.inl (same_orientation hm true he hf)
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complete_skew (A : Finset Plane) (red blue : Finset Label)
    (hblue : blue ⊆ A ×ˢ A)
    (hrect : ∀ x ∈ blue, ∀ y ∈ red, evaluate y (lift x) = 0)
    {e f g : Label} (he : e ∈ blue) (hf : f ∈ blue) (hg : g ∈ blue)
    (hef : dist e.1 f.1 ≠ dist e.2 f.2) (heg : dist e.1 g.1 ≠ dist e.2 g.2)
    (hfg : dist f.1 g.1 ≠ dist f.2 g.2) {K : ℕ} (hcap : ConicCap A K) :
    red.card ≤ 2 ∨ blue.card ≤ 2*K := by
  classical
  rcases le_or_gt red.card 2 with hr|hr
  · exact Or.inl hr
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hr
  have hne : dist a.1 b.1 ≠ dist a.2 b.2 := by
    intro h
    have hsrc : a.1 ≠ b.1 := fun hs => hab (Prod.ext hs (dist_eq_zero.mp (h.symm.trans (dist_eq_zero.mpr hs))))
    have hh := common_contact_pair (e := e) (f := f) (g := g) (show Match b a from (show Match a b from ⟨hsrc,h⟩).symm)
      (by
        intro p hp j hj
        have hpB : p ∈ blue := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        have hjR : j ∈ red := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        exact hrect p hpB j hjR)
    exact hh.elim hef (fun h' => h'.elim heg hfg)
  apply Or.inr (three_contact_bound A blue hblue hac.symm hbc.symm hne _ hcap)
  intro x hx j hj
  apply hrect x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> assumption
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem match_of_contact {a b : Label} (h : dist a.1 b.1 = dist a.2 b.2) (hne : a ≠ b) : Match a b :=
  ⟨fun hs => hne (Prod.ext hs (dist_eq_zero.mp (h.symm.trans (dist_eq_zero.mpr hs)))), h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_motion {S : Finset Label} (hs : Congruent S) (a : Label) (ha : a ∈ S) :
    ∃ q : Bool, ∃ g : Motion, ∀ p ∈ S, Carries q g p := by
  rcases hs.rigidity with ⟨w,hw⟩ | ⟨w,hw⟩
  · refine ⟨false,atLabel false w a,fun p hp => ?_⟩
    rcases eq_or_ne a p with rfl | hn
    · exact atLabel_carries _ _ _
    have he : motion false a p = atLabel false w a := by
      change atLabel false (proper a p) a = _
      rw [hw a ha p hp hn]
    rw [← he]
    exact ((hs a ha p hp hn).carried_by false).2
  · refine ⟨true,atLabel true w a,fun p hp => ?_⟩
    rcases eq_or_ne a p with rfl | hn
    · exact atLabel_carries _ _ _
    have he : motion true a p = atLabel true w a := by
      change atLabel true (improper a p) a = _
      rw [hw a ha p hp hn]
    rw [← he]
    exact ((hs a ha p hp hn).carried_by true).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isolated_group (R V : Finset Label) (e : Label) (hV : V ⊆ R) (hcon : Congruent V)
    (hc : ∀ r ∈ V, dist e.1 r.1 = dist e.2 r.2 ∧ e ≠ r)
    {H : ℕ} (hm : ∀ r ∈ V, ∀ q, (carried R q (motion q e r)).card ≤ H) : V.card ≤ H := by
  classical
  rcases V.eq_empty_or_nonempty with hem|⟨p,hp⟩
  · simp [hem]
  have hS : Congruent (insert e V) := by
    intro a ha b hb hn
    rcases Finset.mem_insert.mp ha with hae|haV
    · subst a
      have hb' := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact match_of_contact (hc b hb').1 hn
    rcases Finset.mem_insert.mp hb with hbe|hbV
    · subst b
      exact (match_of_contact (hc a haV).1 hn.symm).symm
    exact hcon a haV b hbV hn
  obtain ⟨q,g,hg⟩ := common_motion hS e (Finset.mem_insert_self ..)
  have he := (hg e (Finset.mem_insert_self ..)).motion (hg p (Finset.mem_insert_of_mem hp)) (hc p hp).2
  rw [← he] at hg
  have hsub : V ⊆ carried R q (motion q e p) := fun r hr =>
    mem_carried.mpr ⟨hV hr,hg r (Finset.mem_insert_of_mem hr)⟩
  exact (Finset.card_le_card hsub).trans (hm p hp q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matched_anchors (R V : Finset Label) (e a b : Label) (hV : V ⊆ R) (hab : Match b a)
    (hanc : ∀ p ∈ V, dist p.1 a.1 = dist p.2 a.2 ∧ dist p.1 b.1 = dist p.2 b.2)
    (hc : ∀ r ∈ V, dist e.1 r.1 = dist e.2 r.2 ∧ e ≠ r)
    {H : ℕ} (hm : ∀ r ∈ V, ∀ q, (carried R q (motion q e r)).card ≤ H) : V.card ≤ 2*H := by
  classical
  let P := fun p : Label => anchor p.2 a.2 b.2 = anchor p.1 a.1 b.1
  let X := V.filter P
  let Y := V.filter (fun p => ¬ P p)
  have hsX : X ⊆ V := Finset.filter_subset _ _
  have hsY : Y ⊆ V := Finset.filter_subset _ _
  have hx : Congruent X := by
    intro p hp r hr hn
    exact match_of_contact (same_orientation hab false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2) hn
  have hy' (p : Label) (hp : p ∈ Y) :
      anchor p.2 a.2 b.2 = flip true (anchor p.1 a.1 b.1) := by
    obtain ⟨h₁,h₂⟩ := hanc p (hsY hp)
    exact (anchor_dichotomies hab h₁ h₂).resolve_left (Finset.mem_filter.mp hp).2
  have hy : Congruent Y := by
    intro p hp r hr hn
    exact match_of_contact (same_orientation hab true (hy' p hp) (hy' r hr)) hn
  have h₁ := isolated_group R X e (hsX.trans hV) hx (fun r hr => hc r (hsX hr)) (fun r hr => hm r (hsX hr))
  have h₂ := isolated_group R Y e (hsY.trans hV) hy (fun r hr => hc r (hsY hr)) (fun r hr => hm r (hsY hr))
  have he : X.card + Y.card = V.card := Finset.card_filter_add_card_filter_not P
  omega
end Diameter100.Contacts
namespace Diameter100.Contacts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contained_hyperplanes (A : Finset Plane) (R B : Finset Label) (hB : B ⊆ A ×ˢ A)
    (hrect : ∀ x ∈ B, ∀ y ∈ R, evaluate y (lift x) = 0)
    (V : Label → Finset Label) (hV : ∀ e ∈ B, V e ⊆ R)
    (hne : ∀ e ∈ B, ∀ r ∈ V e, e ≠ r) {H K : ℕ}
    (hm : ∀ e ∈ B, ∀ r ∈ V e, ∀ q, (carried R q (motion q e r)).card ≤ H)
    (hcap : ConicCap A K) :
    ∑ e ∈ B, (V e).card ≤ (2*(H+1))*B.card + (2*(K+1))*R.card := by
  classical
  let N := ∑ e ∈ B, (V e).card
  have htot (m : ℕ) (h : ∀ e ∈ B, (V e).card ≤ m) : N ≤ B.card * m := by
    apply (Finset.sum_le_sum h).trans_eq
    simp
  have hR := htot R.card (fun e he => Finset.card_le_card (hV e he))
  have hb (m : ℕ) (hm' : B.card ≤ m) (hk' : m ≤ 2*(K+1)) :
      N ≤ (2*(H+1))*B.card + (2*(K+1))*R.card :=
    hR.trans ((Nat.mul_le_mul_right _ (hm'.trans hk')).trans (Nat.le_add_left ..))
  have hr (m : ℕ) (hm' : N ≤ B.card*m) (hh : m ≤ 2*(H+1)) :
      N ≤ (2*(H+1))*B.card + (2*(K+1))*R.card := by
    rw [Nat.mul_comm B.card] at hm'
    exact hm'.trans ((Nat.mul_le_mul_right _ hh).trans (Nat.le_add_right ..))
  by_cases hmatch : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ dist a.1 b.1 = dist a.2 b.2
  · obtain ⟨a,ha,b,hb',hn,hd⟩ := hmatch
    apply hr (2*H) (htot _ ?_) (by omega)
    intro e he
    apply matched_anchors R (V e) e a b (hV e he) (match_of_contact hd hn).symm _ _ (hm e he)
    · intro p hp
      have h₁ := (contact_iff a p).mp (hrect a ha p (hV e he hp))
      have h₂ := (contact_iff b p).mp (hrect b hb' p (hV e he hp))
      exact ⟨by rwa [dist_comm p.1,dist_comm p.2],by rwa [dist_comm p.1,dist_comm p.2]⟩
    · exact fun r h => ⟨(contact_iff e r).mp (hrect e he r (hV e he h)),hne e he r h⟩
  by_cases hsmall : B.card ≤ 2
  · exact hb _ hsmall (by omega)
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfg⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < B.card)
  have hsk (x : Label) (hx : x ∈ B) (y : Label) (hy : y ∈ B) (hn : x ≠ y) :
      dist x.1 y.1 ≠ dist x.2 y.2 := fun h => hmatch ⟨x,hx,y,hy,hn,h⟩
  rcases complete_skew A R B hB hrect he hf hg (hsk _ he _ hf hef) (hsk _ he _ hg heg)
      (hsk _ hf _ hg hfg) hcap with hsmall | hsmall
  · exact hr R.card hR (by omega)
  · exact hb _ hsmall (by omega)
end Diameter100.Contacts
namespace Diameter100.Cutting
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Stable {β : Type*} (S : Finset β) (f : β → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (f x < 0 ↔ f y < 0) ∧ (0 < f x ↔ 0 < f y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def conflicts {ι β : Type*} (I : Finset ι) (S : Finset β) (f : ι → β → ℝ) : Finset ι := by
  classical exact I.filter fun i => ¬ Stable S (f i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_conflicts {ι β : Type*} {I : Finset ι} {S : Finset β} {f : ι → β → ℝ} {i : ι} :
    i ∈ conflicts I S f ↔ i ∈ I ∧ ¬ Stable S (f i) := by
  classical exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Stable.mono {β : Type*} {S T : Finset β} {f : β → ℝ} (hf : Stable S f) (h : T ⊆ S) :
    Stable T f := fun x hx y hy => hf x (h hx) y (h hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conflicts_mono {ι β : Type*} {I J : Finset ι} {S T : Finset β} {f : ι → β → ℝ}
    (hI : I ⊆ J) (hS : S ⊆ T) : conflicts I S f ⊆ conflicts J T f := by
  intro i hi
  obtain ⟨hi,h⟩ := mem_conflicts.mp hi
  exact mem_conflicts.mpr ⟨hI hi,fun hs => h (hs.mono hS)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable_pos {β : Type*} {S : Finset β} {f : β → ℝ} (h : ∀ x ∈ S, 0 < f x) : Stable S f := by
  intro x hx y hy
  simp [h x hx, h y hy, (h x hx).not_gt, (h y hy).not_gt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable_neg {β : Type*} {S : Finset β} {f : β → ℝ} (h : ∀ x ∈ S, f x < 0) : Stable S f := by
  intro x hx y hy
  simp [h x hx, h y hy, (h x hx).not_gt, (h y hy).not_gt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable_const {β : Type*} (S : Finset β) (c : ℝ) : Stable S (fun _ => c) :=
  fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Stable.mul {β : Type*} {S : Finset β} {f : β → ℝ} (hf : Stable S f) (a : ℝ) :
    Stable S (fun x => a*f x) := by
  intro x hx y hy
  obtain ⟨hn,hp⟩ := hf x hx y hy
  simp [mul_neg_iff,mul_pos_iff,hn,hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasCut {ι β : Type*} (I : Finset ι) (S : Finset β) (f : ι → β → ℝ) (m e : ℕ) : Prop :=
  ∃ C : Finset (Finset β), C.card ≤ m ∧ (∀ x ∈ S, ∃ T ∈ C, x ∈ T) ∧
    ∀ T ∈ C, T ⊆ S ∧ (conflicts I T f).card ≤ e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasCut.refine {ι β : Type*} [DecidableEq β] (I : Finset ι) (S : Finset β) (f : ι → β → ℝ)
    {m n e : ℕ} (C : Finset (Finset β)) (hC : C.card ≤ m) (hcov : ∀ x ∈ S, ∃ T ∈ C, x ∈ T)
    (hsub : ∀ T ∈ C, T ⊆ S) (hc : ∀ T ∈ C, HasCut I T f n e) : HasCut I S f (m*n) e := by
  classical
  choose! D hD hcover hbound using hc
  refine ⟨C.biUnion D, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ T ∈ C, (D T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ C, n := Finset.sum_le_sum hD
      _ ≤ m*n := by simpa using Nat.mul_le_mul_right n hC
  · intro x hx
    obtain ⟨T,hT,hx'⟩ := hcov x hx
    obtain ⟨U,hU,hu⟩ := hcover T hT x hx'
    exact ⟨U,Finset.mem_biUnion.mpr ⟨T,hT,hU⟩,hu⟩
  · intro U hU
    obtain ⟨T,hT,hU⟩ := Finset.mem_biUnion.mp hU
    exact ⟨(hbound T hT U hU).1.trans (hsub T hT),(hbound T hT U hU).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bad_rows {ι : Type*} [DecidableEq ι] (I : Finset ι) (D : Finset (ι × ι))
    (row : ι → Finset ι) (hrow : ∀ i ∈ I, ∀ j ∈ row i, (i,j) ∈ D)
    {s K : ℕ} (hs : 0 < s) (hD : D.card ≤ K*s^2) :
    (I.filter fun i => s < (row i).card).card ≤ K*s := by
  classical
  let B := I.filter fun i => s < (row i).card
  have hinj : Set.InjOn (fun p : Σ _i : ι, ι => (p.1,p.2)) (↑(B.sigma row) : Set _) := by
    intro p hp q hq he
    cases p; cases q; simpa using he
  have hsize := Finset.card_le_card_of_injOn (fun p : Σ _i : ι, ι => (p.1,p.2))
    (s := B.sigma row) (t := D) (fun _ h => hrow _ (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).1 _
      (Finset.mem_sigma.mp h).2) hinj
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    B.card*s = ∑ _i ∈ B, s := by simp
    _ ≤ ∑ i ∈ B, (row i).card := Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2.le
    _ ≤ D.card := by rwa [← Finset.card_sigma]
    _ ≤ K*s^2 := hD
    _ = K*s*s := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_ranks {ι : Type*} (G : Finset ι) (v : ι → ℝ) :
    ∃ rank : ι → ℕ, Set.InjOn rank (G : Set ι) ∧
      (∀ i ∈ G, 0 < rank i ∧ rank i ≤ G.card) ∧
      (∀ j, 0 < j → j ≤ G.card → ∃ i ∈ G, rank i = j) ∧
      ∀ i ∈ G, ∀ j ∈ G, rank i ≤ rank j → v i ≤ v j := by
  classical
  let e : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let w := fun j : Fin G.card => v (e j)
  let u := (Tuple.sort w).trans e
  let r := fun i : ι => if h : i ∈ G then (u.symm ⟨i,h⟩).val+1 else 0
  have hr (i : ι) (hi : i ∈ G) : r i = (u.symm ⟨i,hi⟩).val+1 := dite_eq_left hi
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hh
    rw [hr i hi,hr j hj] at hh
    exact congrArg Subtype.val (u.symm.injective (Fin.ext (Nat.add_right_cancel hh)))
  · intro i hi
    rw [hr i hi]
    exact ⟨by omega,(u.symm ⟨i,hi⟩).isLt⟩
  · intro j hj hG
    let t : Fin G.card := ⟨j-1,by omega⟩
    refine ⟨u t,(u t).2,?_⟩
    rw [hr _ (u t).2]
    simp only [Subtype.coe_eta,Equiv.symm_apply_apply]
    change j-1+1 = j
    omega
  · intro i hi j hj h
    rw [hr i hi,hr j hj] at h
    have hle : u.symm ⟨i,hi⟩ ≤ u.symm ⟨j,hj⟩ := Nat.le_of_succ_le_succ h
    have hmono : Monotone (fun t : Fin G.card => v (u t)) := Tuple.monotone_sort w
    simpa using hmono hle
end Diameter100.Cutting
namespace Diameter100.Cutting
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_step (p : ℕ → Prop) (k : ℕ) (h0 : ¬ p 0) (hk : p (k+1)) :
    ∃ j ≤ k, ¬ p j ∧ p (j+1) := by
  induction k with
  | zero => exact ⟨0,le_rfl,h0,hk⟩
  | succ k ih =>
    by_cases h : p (k+1)
    · obtain ⟨j,hj,hl,hu⟩ := ih h
      exact ⟨j,by omega,hl,hu⟩
    · exact ⟨k+1,le_rfl,h,hk⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_band {ι : Type*} (G : Finset ι) (r : ι → ℕ) (hr : Set.InjOn r (G : Set ι))
    (j s : ℕ) : (G.filter fun i => j*s < r i ∧ r i < (j+1)*s).card ≤ s := by
  let T := G.filter fun i => j*s < r i ∧ r i < (j+1)*s
  have h := Finset.card_le_card_of_injOn (s := T) (t := Finset.Ioc (j*s) ((j+1)*s)) r
    (fun i hi => Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hi).2.2.le⟩)
    (hr.mono (by exact_mod_cast (Finset.filter_subset _ G)))
  simpa [T,Nat.add_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable_congr {β : Type*} {S : Finset β} {f g : β → ℝ}
    (h : ∀ x ∈ S, f x = g x) (hf : Stable S f) : Stable S g := by
  intro x hx y hy
  rw [← h x hx,← h y hy]
  exact hf x hx y hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sheets {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (I : Finset ι) (S : Finset β) (h : ι → β → ℝ) (t : β → ℝ) (k s K : ℕ)
    (hs : 0 < s) (hn : I.card ≤ k*s)
    (hD : (conflicts (I ×ˢ I) S (fun p x => h p.1 x - h p.2 x)).card ≤ K*s^2) :
    HasCut I S (fun i x => t x - h i x) (2*(k+1)) ((K+3)*s) := by
  classical
  rcases S.eq_empty_or_nonempty with hem | ⟨x₀,h₀⟩
  · exact ⟨∅,by simp,by simp [hem],by simp⟩
  let row := fun p => conflicts I S (fun i x => h p x - h i x)
  let D := conflicts (I ×ˢ I) S (fun p x => h p.1 x - h p.2 x)
  let bad := I.filter fun p => s < (row p).card
  let G := I.filter fun p => (row p).card ≤ s
  have hb : bad.card ≤ K*s := bad_rows I D row (fun p hp i hi =>
    mem_conflicts.mpr ⟨Finset.mem_product.mpr ⟨hp,(mem_conflicts.mp hi).1⟩,(mem_conflicts.mp hi).2⟩) hs hD
  have hn' : G.card ≤ k*s := (Finset.card_le_card (Finset.filter_subset ..)).trans hn
  obtain ⟨r,hr,hpos,hsur,hord⟩ := ordered_ranks G (fun i => h i x₀)
  let P := fun m => G.filter fun i => r i = m
  have hpone (m : ℕ) : (P m).card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
    hr (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  let err := fun m => (P m).biUnion row
  have herr (m : ℕ) : (err m).card ≤ s := by
    calc
      _ ≤ ∑ p ∈ P m, (row p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P m, s := Finset.sum_le_sum fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      _ ≤ s := by simpa using (Nat.mul_le_mul_right s (hpone m))
  have hstable {m : ℕ} {p i : ι} (hp : p ∈ P m) (hi : i ∈ I) (he : i ∉ err m) :
      Stable S (fun x => h p x - h i x) := by
    by_contra hh
    exact he (Finset.mem_biUnion.mpr ⟨p,hp,mem_conflicts.mpr ⟨hi,hh⟩⟩)
  let high := fun m x => m ≠ 0 ∧ ∀ p ∈ P m, t x < h p x
  let low := fun m x => m = 0 ∨ ∃ p ∈ P m, h p x < t x
  let wall := fun j => S.filter fun x => ∃ p ∈ P (j*s), h p x = t x
  let gap := fun j => S.filter fun x => low (j*s) x ∧ high ((j+1)*s) x
  let J := Finset.range (k+1)
  let C := J.image wall ∪ J.image gap
  have hcov (x : β) (hx : x ∈ S) : ∃ T ∈ C, x ∈ T := by
    have hend : high ((k+1)*s) x := by
      refine ⟨by positivity, fun p hp => ?_⟩
      have hle := (hpos p (Finset.mem_filter.mp hp).1).2.trans hn'
      rw [(Finset.mem_filter.mp hp).2,Nat.add_mul] at hle
      omega
    obtain ⟨j,hj,hl,hu⟩ := change_step (fun j => high (j*s) x) k (by simp [high]) hend
    have hj' : j ∈ J := Finset.mem_range.mpr (by omega)
    by_cases hw : ∃ p ∈ P (j*s), h p x = t x
    · exact ⟨wall j,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj'),Finset.mem_filter.mpr ⟨hx,hw⟩⟩
    refine ⟨gap j,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj'),Finset.mem_filter.mpr ⟨hx,?_,hu⟩⟩
    by_cases hz : j*s = 0
    · exact Or.inl hz
    have hnlow : ¬ ∀ p ∈ P (j*s), t x < h p x := fun hh => hl ⟨hz,hh⟩
    push Not at hnlow
    obtain ⟨p,hp,hh⟩ := hnlow
    exact Or.inr ⟨p,hp,lt_of_le_of_ne hh (fun he => hw ⟨p,hp,he⟩)⟩
  have hwall (j : ℕ) : conflicts I (wall j) (fun i x => t x - h i x) ⊆ err (j*s) := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_conflicts.mp hi
    by_contra he
    apply hv
    by_cases hp : (P (j*s)).Nonempty
    · obtain ⟨p,hp⟩ := hp
      apply stable_congr (f := fun x => h p x - h i x) _ ((hstable hp hi he).mono (Finset.filter_subset ..))
      intro x hx
      obtain ⟨q,hq,hqt⟩ := (Finset.mem_filter.mp hx).2
      rw [(Finset.card_le_one.mp (hpone _) _ hp _ hq),hqt]
    · intro x hx
      obtain ⟨q,hq,_⟩ := (Finset.mem_filter.mp hx).2
      exact (hp ⟨q,hq⟩).elim
  let mid := fun j => G.filter fun i => j*s < r i ∧ r i < (j+1)*s
  have hgap (j : ℕ) : conflicts I (gap j) (fun i x => t x - h i x) ⊆
      ((bad ∪ mid j) ∪ err (j*s)) ∪ err ((j+1)*s) := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_conflicts.mp hi
    by_contra he
    simp only [Finset.mem_union,not_or] at he
    have hiG : i ∈ G := Finset.mem_filter.mpr ⟨hi,le_of_not_gt (fun hh => he.1.1.1 (Finset.mem_filter.mpr ⟨hi,hh⟩))⟩
    by_cases hl : r i ≤ j*s
    · apply hv (stable_pos ?_)
      intro x hx
      obtain ⟨hxS,hlo,_⟩ := Finset.mem_filter.mp hx
      rcases hlo with hz | ⟨p,hp,hlt⟩
      · have hpi := (hpos i hiG).1
        omega
      have hri : r i ≤ r p := hl.trans_eq (Finset.mem_filter.mp hp).2.symm
      have hsi := hord i hiG p (Finset.mem_filter.mp hp).1 hri
      have hsign := (hstable hp hi he.1.2 x hxS x₀ h₀).1
      exact sub_pos.mpr (lt_of_le_of_lt (by by_contra! hbad; exact (not_lt_of_ge (sub_nonneg.mpr hsi)) (hsign.mp (sub_neg.mpr hbad))) hlt)
    · have hu : (j+1)*s ≤ r i := le_of_not_gt (fun hmid =>
        he.1.1.2 (Finset.mem_filter.mpr ⟨hiG,lt_of_not_ge hl,hmid⟩))
      obtain ⟨p,hp',hrp⟩ := hsur ((j+1)*s) (by positivity) (hu.trans (hpos i hiG).2)
      have hp : p ∈ P ((j+1)*s) := Finset.mem_filter.mpr ⟨hp',hrp⟩
      have hsi := hord p hp' i hiG (hrp.trans_le hu)
      apply hv (stable_neg ?_)
      intro x hx
      obtain ⟨hxS,_,hup⟩ := Finset.mem_filter.mp hx
      have hvv := (hstable hp hi he.2 x hxS x₀ h₀).2
      have hh : h p x ≤ h i x := le_of_not_gt (fun hb' =>
        (not_lt_of_ge (sub_nonpos.mpr hsi)) (hvv.mp (sub_pos.mpr hb')))
      exact sub_neg.mpr ((hup.2 p hp).trans_le hh)
  refine ⟨C, ?_, hcov, ?_⟩
  · exact (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
      (by simp [J]; omega))
  · intro T hT
    rcases Finset.mem_union.mp hT with hw|hg
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      refine ⟨Finset.filter_subset ..,(Finset.card_le_card (hwall j)).trans ((herr _).trans ?_)⟩
      rw [Nat.add_mul]
      omega
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
      refine ⟨Finset.filter_subset ..,(Finset.card_le_card (hgap j)).trans ?_⟩
      have h₁ := Finset.card_union_le (bad ∪ mid j ∪ err (j*s)) (err ((j+1)*s))
      have h₂ := Finset.card_union_le (bad ∪ mid j) (err (j*s))
      have h₃ := Finset.card_union_le bad (mid j)
      have h₄ : (mid j).card ≤ s := rank_band G r hr j s
      have h₅ := herr (j*s)
      have h₆ := herr ((j+1)*s)
      rw [Nat.add_mul K 3]
      omega
end Diameter100.Cutting
namespace Diameter100.Cutting
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Form (d : ℕ) := ℝ × (Fin d → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def value {d : ℕ} (f : Form d) (x : Fin d → ℝ) : ℝ :=
  f.1 + ∑ j, f.2 j * x j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_sub {d : ℕ} (f g : Form d) (x : Fin d → ℝ) :
    value (f-g) x = value f x - value g x := by
  simp [value,sub_mul,Finset.sum_sub_distrib]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_smul {d : ℕ} (c : ℝ) (f : Form d) (x : Fin d → ℝ) :
    value (c • f) x = c * value f x := by
  simp [value,mul_add,mul_assoc,Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def base {d : ℕ} (f : Form (d+1)) : Form d := (f.1, fun j => f.2 j.succ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def height {d : ℕ} (f : Form (d+1)) : Form d := (-(f.2 0)⁻¹) • base f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_step {d : ℕ} (f : Form (d+1)) (x : Fin (d+1) → ℝ) :
    value f x = f.2 0 * x 0 + value (base f) (fun j => x j.succ) := by
  simp only [value,Fin.sum_univ_succ,base]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_graph {d : ℕ} (f : Form (d+1)) (x : Fin (d+1) → ℝ) (h : f.2 0 ≠ 0) :
    value f x = f.2 0 * (x 0 - value (height f) (fun j => x j.succ)) := by
  rw [value_step,height,value_smul]
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def budget : ℕ → ℕ
  | 0 => 0
  | d+1 => 2*budget d+3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def parts : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, k => parts d k * (parts d (k*k) * (2*(k+1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_cut (d : ℕ) : ∀ {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (I : Finset ι) (S : Finset β) (f : ι → Form d) (x : β → Fin d → ℝ)
    (k s : ℕ), 0 < s → I.card ≤ k*s →
    HasCut I S (fun i p => value (f i) (x p)) (parts d k) (budget d*s) := by
  induction d with
  | zero =>
    intro ι β _ _ I S f x k s hs hn
    classical
    refine ⟨{S},by simp [parts],fun p hp => ⟨S,by simp,hp⟩,?_⟩
    intro T hT
    obtain rfl := Finset.mem_singleton.mp hT
    refine ⟨by rfl,?_⟩
    have hem : conflicts I T (fun i p => value (f i) (x p)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      apply (mem_conflicts.mp hi).2
      simpa only [value,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using stable_const T (f i).1
    simp [hem]
  | succ d ih =>
    intro ι β _ _ I S f x k s hs hn
    classical
    let y := fun p (j : Fin d) => x p j.succ
    let h := fun i p => value (height (f i)) (y p)
    let t := fun p => x p 0
    let v := fun i p => value (base (f i)) (y p)
    obtain ⟨C,hC,hcover,hbound⟩ := ih I S (fun i => base (f i)) y k s hs hn
    apply HasCut.refine I S _ C hC hcover (fun T hT => (hbound T hT).1)
    intro T hT
    have hpairs : (I ×ˢ I).card ≤ (k*k)*(s^2) := by
      rw [Finset.card_product]
      exact (Nat.mul_le_mul hn hn).trans_eq (by ring)
    let cmp := fun p : ι × ι => height (f p.1) - height (f p.2)
    obtain ⟨D,hD,hcov,hb⟩ := ih (I ×ˢ I) T cmp y (k*k) (s^2) (by positivity) hpairs
    apply HasCut.refine I T _ D hD hcov (fun V hV => (hb V hV).1)
    intro V hV
    have hcross : (conflicts (I ×ˢ I) V (fun z p => h z.1 p - h z.2 p)).card ≤ budget d*s^2 := by
      simpa only [cmp,value_sub,h] using (hb V hV).2
    obtain ⟨E,hE,hcov',hlim⟩ := sheets I V h t k s (budget d) hs hn hcross
    refine ⟨E,hE,hcov',?_⟩
    intro U hU
    obtain ⟨hUV,herr⟩ := hlim U hU
    have hvis : conflicts I U (fun i p => value (f i) (x p)) ⊆
        conflicts I T v ∪ conflicts I U (fun i p => t p - h i p) := by
      intro i hi
      obtain ⟨hi,hnst⟩ := mem_conflicts.mp hi
      by_contra he
      simp only [Finset.mem_union,not_or] at he
      apply hnst
      by_cases hz : (f i).2 0 = 0
      · have hv : Stable T (v i) := by
          by_contra hh
          exact he.1 (mem_conflicts.mpr ⟨hi,hh⟩)
        apply stable_congr (f := v i) _ (hv.mono (hUV.trans (hb V hV).1))
        intro p _
        rw [value_step,hz,zero_mul,zero_add]
      · have hv : Stable U (fun p => t p-h i p) := by
          by_contra hh
          exact he.2 (mem_conflicts.mpr ⟨hi,hh⟩)
        apply stable_congr _ (hv.mul ((f i).2 0))
        exact fun p _ => (value_graph (f i) (x p) hz).symm
    refine ⟨hUV, (Finset.card_le_card hvis).trans ((Finset.card_union_le ..).trans ?_)⟩
    exact (Nat.add_le_add (hbound T hT).2 herr).trans_eq (by simp only [budget]; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parts_bound (d : ℕ) : ∀ k : ℕ, parts d k ≤ (2*(k+1))^((3^d-1)/2) := by
  induction d with
  | zero => simp [parts]
  | succ d ih =>
    intro k
    have he : (3^(d+1)-1)/2 = 3*((3^d-1)/2)+1 := by
      have ho : Odd (3^d : ℕ) := (by decide : Odd (3:ℕ)).pow
      obtain ⟨u,hu⟩ := ho
      rw [pow_succ,hu]
      omega
    have hbase : 2*(k*k+1) ≤ (2*(k+1))^2 := by nlinarith
    rw [parts,he]
    let a := 2*(k+1)
    let e := (3^d-1)/2
    have hh : parts d (k*k) ≤ (a^2)^e := (ih _).trans (Nat.pow_le_pow_left hbase _)
    calc
      _ ≤ a^e * ((a^2)^e * a) := Nat.mul_le_mul (ih k) (Nat.mul_le_mul_right _ hh)
      _ = a^(3*e+1) := by rw [← pow_mul,pow_succ,← mul_assoc,← pow_add]; congr 2; omega
end Diameter100.Cutting

