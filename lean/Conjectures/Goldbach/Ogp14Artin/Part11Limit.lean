import Conjectures.Goldbach.Ogp14Artin.Part1Base

open Filter Topology
noncomputable section
namespace SieveBalance

/-- A uniform local estimate on overlapping dyadic intervals implies convergence. -/
lemma oscillation_limit {g : ℝ → ℝ} {b C : ℝ} (hb : b < 0) (hc : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ 2*x → |g x - g y| ≤ C*x^b) :
    ∃ D, Tendsto g atTop (𝓝 D) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb
  let B := C / (1 - 2^b)
  have hB : 0 < B := div_pos hc (by linarith)
  have eq : C + B*2^b = B := by
    have he : B * (1 - 2^b) = C := div_mul_cancel₀ _ (by linarith)
    linarith
  have cb : C ≤ B := by linarith [show 0 ≤ B*2^b by positivity]
  have bound (x y : ℝ) (hx : M ≤ x) (hpos : 0 < x) (hxy : x ≤ y) :
      |g x - g y| ≤ B*x^b := by
    obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hpos).eventually
      (eventually_ge_atTop y)).exists
    change y ≤ 2^n*x at hn
    induction n generalizing x with
    | zero =>
      simp only [pow_zero,one_mul] at hn
      rw [le_antisymm hn hxy,sub_self,abs_zero]
      positivity
    | succ n ih =>
      by_cases hy : y ≤ 2*x
      · exact (hM x hx y hxy hy).trans (mul_le_mul_of_nonneg_right cb (by positivity))
      have h1 := hM x hx (2*x) (by linarith) le_rfl
      rw [pow_succ, mul_assoc] at hn
      have h2 := ih (2*x) (by linarith) (by linarith) (le_of_not_ge hy) hn
      rw [Real.mul_rpow (by norm_num) hpos.le, ← mul_assoc] at h2
      linarith [abs_sub_le (g x) (g (2*x)) (g y), congrArg (fun t => t * x^b) eq]
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have ht : Tendsto (fun x : ℝ => B*x^b) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hb)).const_mul B
  obtain ⟨x,hx,hp,he⟩ := ((eventually_ge_atTop M).and
    ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds (half_pos hε))))).exists
  refine ⟨g '' Set.Ici x, ?_, ?_⟩
  · exact mem_map.mpr (mem_of_superset (Ici_mem_atTop x)
      (Set.subset_preimage_image g _))
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  rw [Real.dist_eq]
  change B*x^b < ε/2 at he
  have h1 := bound x y hx hp hy
  rw [abs_sub_comm] at h1
  linarith [bound x z hx hp hz, abs_sub_le (g y) (g x) (g z)]

/-- The coefficient at a common cutoff compares the counts at any two
    neighboring scales. This also gives a rate for the final limit. -/
theorem local_limit {r : ℝ} {G : ℝ → ℝ} {f : ℝ → ℝ} (hr : 7 ≤ r)
    (h : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
        |G X - f Z * li X| ≤ C*X^(1-saving r+e)) :
    ∃ D : ℝ, Tendsto (fun X => G X / li X) atTop (𝓝 D) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
        |G X - D * li X| ≤ C*X^(1-saving r+ε) := by
  let g := fun X : ℝ => G X / li X
  obtain ⟨ha,ha1,hk,_⟩ := exponents hr
  have local_bound (e : ℝ) (he : 0 < e) (hb : -saving r + 2*e < 0) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ 2*x →
        |g x - g y| ≤ C*x^(-saving r+2*e) := by
    obtain ⟨A,hA,hu⟩ := h e he
    obtain ⟨M,hM⟩ := eventually_atTop.1 hu
    refine ⟨2*A/e + 2*A/e,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 4] with x hx hx4
    intro y hy hy'
    have hx0 : 0 < x := by linarith
    have hy0 := hx0.trans_le hy
    have hz : y^alpha r ≤ 2*x^alpha r := by
      refine (Real.rpow_le_rpow hy0.le hy' ha.le).trans ?_
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have hh2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha1
      rw [Real.rpow_one] at hh2
      exact mul_le_mul_of_nonneg_right hh2 (by positivity)
    have h1 := normalize hx4 he hA (hM x hx _ (Real.rpow_le_rpow hx0.le hy ha.le) hz)
    have h2 := normalize (hx4.trans hy) he hA (hM y (hx.trans hy) _ le_rfl
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
    rw [add_mul]
    refine (abs_sub_le _ (f (y^alpha r)) _).trans (add_le_add h1 ?_)
    rw [abs_sub_comm]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 hy hb.le) (by positivity))
  obtain ⟨K,hK,hlocal⟩ := local_bound (saving r/4) (by positivity) (by linarith)
  obtain ⟨D,hD⟩ := oscillation_limit (by linarith) hK hlocal
  refine ⟨D,hD,?_⟩
  intro ε hε
  let e := min (ε/4) (saving r/4)
  have he : 0 < e := by unfold e; positivity
  have hb : -saving r + 2*e < 0 := by
    linarith [show e ≤ saving r/4 from min_le_right _ _]
  obtain ⟨C,hc,hs⟩ := local_bound e he hb
  have hs' : ∀ᶠ x : ℝ in atTop,
      |g x - g x| ≤ C*x^(-saving r+2*e) ∧
      |g x - g (2*x)| ≤ C*x^(-saving r+2*e) := by
    filter_upwards [hs,eventually_gt_atTop 0] with x hx hpos
    exact ⟨hx x le_rfl (by linarith),hx _ (by linarith) le_rfl⟩
  obtain ⟨B,hB,hclose⟩ := doubling hD hb hc hs'
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨B/Real.log 2, ?_⟩
  suffices ∀ᶠ X : ℝ in atTop, |G X - D*li X| ≤ B/Real.log 2 * X^(1-saving r+ε) by
    obtain ⟨M,hM⟩ := eventually_atTop.1 this
    exact ⟨M,by positivity,hM⟩
  filter_upwards [hclose,eventually_ge_atTop 4] with X h hX
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hli : 0 < li X := lt_of_lt_of_le (by positivity) (li_bounds hX).1
  calc
    _ = |g X - D| * li X := by
      unfold g
      rw [div_sub' hli.ne', mul_comm (li X), abs_div, abs_of_pos hli, div_mul_cancel₀ _ hli.ne']
    _ ≤ B*X^(-saving r+2*e) * (X/Real.log 2) := by
      exact mul_le_mul h (li_bounds hX).2 hli.le (by positivity)
    _ = B/Real.log 2 * X^(1+(-saving r+2*e)) := by rw [Real.rpow_add hx 1,Real.rpow_one]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      linarith [show e ≤ ε/4 from min_le_left _ _]

end SieveBalance
end
