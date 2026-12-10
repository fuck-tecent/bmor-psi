import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.Defs

-- BEGIN mv_bound
namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology
open scoped BigOperators

private lemma mv_sum_inv_sq_le_two_sub (K : ℕ) (hK : 1 ≤ K) :
    Finset.sum (Finset.Icc 1 K) (fun k => ((k : ℝ) ^ 2)⁻¹) ≤ 2 - (K : ℝ)⁻¹ := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have hdiff : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      rw [hdiff]
      exact inv_anti₀ (mul_pos hm_pos hm1_pos) (by nlinarith)
    linarith

private lemma mv_sum_inv_sq_le_two (K : ℕ) :
    Finset.sum (Finset.Icc 1 K) (fun k => ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
  cases K with
  | zero => simp
  | succ m =>
    have h := mv_sum_inv_sq_le_two_sub (m + 1) (Nat.succ_pos m)
    have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma mv_sum_inv_sq_diff_le_four (N m : ℕ) (hm : m ∈ Finset.Icc (N + 1) (2 * N)) :
    Finset.sum ((Finset.Icc (N + 1) (2 * N)).erase m)
      (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) ≤ 4 := by
  let S := (Finset.Icc (N + 1) (2 * N)).erase m
  let Slt := S.filter (fun n => n < m)
  let Sgt := S.filter (fun n => m < n)
  have hsplit : S = Slt ∪ Sgt := by
    ext n
    simp only [Slt, Sgt, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hsum_split :
      Finset.sum S (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) =
        Finset.sum Slt (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) +
          Finset.sum Sgt (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hm_bounds := Finset.mem_Icc.mp hm
  have hlt_le : Finset.sum Slt (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) ≤ 2 := by
    have hinj : Set.InjOn (fun n => m - n) (↑Slt : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    have hsub : Slt.image (fun n => m - n) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hnS := Finset.mem_filter.mp hn
      have hnIcc := Finset.mem_Icc.mp (Finset.mem_erase.mp hnS.1).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : Finset.sum Slt (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) =
        Finset.sum (Slt.image (fun n => m - n)) (fun k => ((k : ℝ) ^ 2)⁻¹) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hnm : n ≤ m := le_of_lt (Finset.mem_filter.mp hn).2
      have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
      rw [hcast]
      congr 1
      ring
    rw [heq]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (mv_sum_inv_sq_le_two N)
  have hgt_le : Finset.sum Sgt (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) ≤ 2 := by
    have hinj : Set.InjOn (fun n => n - m) (↑Sgt : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    have hsub : Sgt.image (fun n => n - m) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hnS := Finset.mem_filter.mp hn
      have hnIcc := Finset.mem_Icc.mp (Finset.mem_erase.mp hnS.1).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : Finset.sum Sgt (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) =
        Finset.sum (Sgt.image (fun n => n - m)) (fun k => ((k : ℝ) ^ 2)⁻¹) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hmn : m ≤ n := le_of_lt (Finset.mem_filter.mp hn).2
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
      rw [hcast]
    rw [heq]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (mv_sum_inv_sq_le_two N)
  linarith

private lemma mv_abs_log_div_ge (N m n : ℕ) (hN : 2 ≤ N)
    (hm : m ∈ Finset.Icc (N + 1) (2 * N)) (hn : n ∈ Finset.Icc (N + 1) (2 * N)) :
    |(n : ℝ) - (m : ℝ)| / (2 * (N : ℝ)) ≤ |Real.log ((n : ℝ) / (m : ℝ))| := by
  have hm_b := Finset.mem_Icc.mp hm
  have hn_b := Finset.mem_Icc.mp hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm_b.2
  have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_b.2
  rcases le_total m n with hmn | hnm
  · have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
    have hneg : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne']
      ring
    have hge1 : ((n : ℝ) - (m : ℝ)) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
      have h1 : 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hge2 : ((n : ℝ) - (m : ℝ)) / (2 * (N : ℝ)) ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hn_pos hn_le
    rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - (m : ℝ))]
    exact le_trans (le_trans hge2 hge1) (le_abs_self _)
  · have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    have hge1 : ((m : ℝ) - (n : ℝ)) / (m : ℝ) ≤ -Real.log ((n : ℝ) / (m : ℝ)) := by
      have h1 : 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
    have hge2 : ((m : ℝ) - (n : ℝ)) / (2 * (N : ℝ)) ≤ ((m : ℝ) - (n : ℝ)) / (m : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hm_pos hm_le
    have habs : |(n : ℝ) - (m : ℝ)| = (m : ℝ) - (n : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs]
    exact le_trans (le_trans hge2 hge1) (neg_le_abs _)

private def mv_tri (L u : ℝ) : ℝ := 1 - |u| / L

private lemma mv_tri_continuous (L : ℝ) : Continuous (mv_tri L) := by
  unfold mv_tri
  fun_prop

private lemma mv_tri_integral_zero (L : ℝ) (hL : 0 < L) :
    (∫ u in (-L)..L, ((mv_tri L u : ℝ) : ℂ)) = (L : ℂ) := by
  have hcont : Continuous (fun u : ℝ => ((mv_tri L u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (mv_tri_continuous L)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := 0) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : (∫ u in (-L)..(0 : ℝ), ((mv_tri L u : ℝ) : ℂ)) = ((L / 2 : ℝ) : ℂ) := by
    have hcongr : Set.EqOn (fun u : ℝ => ((mv_tri L u : ℝ) : ℂ))
        (fun u : ℝ => ((1 + u / L : ℝ) : ℂ)) (Set.uIcc (-L) 0) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith : -L ≤ 0)] at hu
      simp only [mv_tri, abs_of_nonpos hu.2]
      congr 1
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u ∈ Set.uIcc (-L) (0 : ℝ),
        HasDerivAt (fun x : ℝ => ((x + x ^ 2 / (2 * L) : ℝ) : ℂ))
          ((1 + u / L : ℝ) : ℂ) u := by
      intro u _
      have hr : HasDerivAt (fun x : ℝ => x + x ^ 2 / (2 * L)) (1 + u / L) u := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hdiv : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * L)) (2 * u / (2 * L)) u :=
          hsq.div_const (2 * L)
        have hsum : HasDerivAt (fun x : ℝ => x + x ^ 2 / (2 * L)) (1 + 2 * u / (2 * L)) u :=
          (hasDerivAt_id' u).add hdiv
        have heq : (1 : ℝ) + 2 * u / (2 * L) = 1 + u / L := by
          field_simp [hL.ne']
        rwa [heq] at hsum
      exact hr.ofReal_comp
    have hc : Continuous (fun u : ℝ => ((1 + u / L : ℝ) : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    push_cast
    field_simp [hL.ne']
    ring
  have h2 : (∫ u in (0 : ℝ)..L, ((mv_tri L u : ℝ) : ℂ)) = ((L / 2 : ℝ) : ℂ) := by
    have hcongr : Set.EqOn (fun u : ℝ => ((mv_tri L u : ℝ) : ℂ))
        (fun u : ℝ => ((1 - u / L : ℝ) : ℂ)) (Set.uIcc 0 L) := by
      intro u hu
      rw [Set.uIcc_of_le hL.le] at hu
      simp only [mv_tri, abs_of_nonneg hu.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun x : ℝ => ((x - x ^ 2 / (2 * L) : ℝ) : ℂ))
          ((1 - u / L : ℝ) : ℂ) u := by
      intro u _
      have hr : HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * L)) (1 - u / L) u := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hdiv : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * L)) (2 * u / (2 * L)) u :=
          hsq.div_const (2 * L)
        have hsub : HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * L)) (1 - 2 * u / (2 * L)) u :=
          (hasDerivAt_id' u).sub hdiv
        have heq : (1 : ℝ) - 2 * u / (2 * L) = 1 - u / L := by
          field_simp [hL.ne']
        rwa [heq] at hsub
      exact hr.ofReal_comp
    have hc : Continuous (fun u : ℝ => ((1 - u / L : ℝ) : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    push_cast
    field_simp [hL.ne']
    ring
  rw [h1, h2]
  push_cast
  ring

private lemma mv_tri_integral_ne_zero (L lam : ℝ) (hL : 0 < L) (hlam : lam ≠ 0) :
    (∫ u in (-L)..L,
      ((mv_tri L u : ℝ) : ℂ) * Complex.exp ((lam : ℂ) * Complex.I * (u : ℂ))) =
      ((2 * (1 - Real.cos (lam * L)) / (L * lam ^ 2) : ℝ) : ℂ) := by
  set α : ℂ := (lam : ℂ) * Complex.I
  have hα : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) Complex.I_ne_zero
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hcont : Continuous (fun u : ℝ =>
      ((mv_tri L u : ℝ) : ℂ) * Complex.exp (α * (u : ℂ))) := by
    refine (Complex.continuous_ofReal.comp (mv_tri_continuous L)).mul ?_
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := 0) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hexp_deriv : ∀ u : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ))) (α * Complex.exp (α * (u : ℂ))) u := by
    intro u
    have hlin : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α u := by
      have h1 := ((hasDerivAt_id u).ofReal_comp).const_mul α
      simpa using h1
    simpa [mul_comm] using hlin.cexp
  have hleft :
      (∫ u in (-L)..(0 : ℝ), ((mv_tri L u : ℝ) : ℂ) * Complex.exp (α * (u : ℂ))) =
        (1 / α - 1 / ((L : ℂ) * α ^ 2)) + Complex.exp (α * ((-L : ℝ) : ℂ)) / ((L : ℂ) * α ^ 2) := by
    have hcongr : Set.EqOn
        (fun u : ℝ => ((mv_tri L u : ℝ) : ℂ) * Complex.exp (α * (u : ℂ)))
        (fun u : ℝ => (1 + (u : ℂ) / (L : ℂ)) * Complex.exp (α * (u : ℂ)))
        (Set.uIcc (-L) 0) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith : -L ≤ 0)] at hu
      simp only [mv_tri, abs_of_nonpos hu.2]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℂ := fun x =>
      ((1 + (x : ℂ) / (L : ℂ)) / α - 1 / ((L : ℂ) * α ^ 2)) * Complex.exp (α * (x : ℂ))
    have hd : ∀ u ∈ Set.uIcc (-L) (0 : ℝ),
        HasDerivAt F ((1 + (u : ℂ) / (L : ℂ)) * Complex.exp (α * (u : ℂ))) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => (1 + (x : ℂ) / (L : ℂ)) / α - 1 / ((L : ℂ) * α ^ 2))
          ((1 / (L : ℂ)) / α) u := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) / (L : ℂ)) (1 / (L : ℂ)) u :=
          ((hasDerivAt_id u).ofReal_comp).div_const (L : ℂ)
        have h2 := ((h1.const_add (1 : ℂ)).div_const α).sub_const (1 / ((L : ℂ) * α ^ 2))
        simpa using h2
      have hprod := hlin.mul (hexp_deriv u)
      convert hprod using 1
      field_simp [hLC, hα]
      ring
    have hc : Continuous (fun u : ℝ => (1 + (u : ℂ) / (L : ℂ)) * Complex.exp (α * (u : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp only [F, Complex.ofReal_zero, zero_div, add_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_neg]
    field_simp [hLC, hα]
    ring
  have hright :
      (∫ u in (0 : ℝ)..L, ((mv_tri L u : ℝ) : ℂ) * Complex.exp (α * (u : ℂ))) =
        Complex.exp (α * (L : ℂ)) / ((L : ℂ) * α ^ 2) - (1 / α + 1 / ((L : ℂ) * α ^ 2)) := by
    have hcongr : Set.EqOn
        (fun u : ℝ => ((mv_tri L u : ℝ) : ℂ) * Complex.exp (α * (u : ℂ)))
        (fun u : ℝ => (1 - (u : ℂ) / (L : ℂ)) * Complex.exp (α * (u : ℂ)))
        (Set.uIcc 0 L) := by
      intro u hu
      rw [Set.uIcc_of_le hL.le] at hu
      simp only [mv_tri, abs_of_nonneg hu.1]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let G : ℝ → ℂ := fun x =>
      ((1 - (x : ℂ) / (L : ℂ)) / α + 1 / ((L : ℂ) * α ^ 2)) * Complex.exp (α * (x : ℂ))
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt G ((1 - (u : ℂ) / (L : ℂ)) * Complex.exp (α * (u : ℂ))) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => (1 - (x : ℂ) / (L : ℂ)) / α + 1 / ((L : ℂ) * α ^ 2))
          ((-(1 / (L : ℂ))) / α) u := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) / (L : ℂ)) (1 / (L : ℂ)) u :=
          ((hasDerivAt_id u).ofReal_comp).div_const (L : ℂ)
        have h2 := ((h1.const_sub (1 : ℂ)).div_const α).add_const (1 / ((L : ℂ) * α ^ 2))
        simpa using h2
      have hprod := hlin.mul (hexp_deriv u)
      convert hprod using 1
      field_simp [hLC, hα]
      ring
    have hc : Continuous (fun u : ℝ => (1 - (u : ℂ) / (L : ℂ)) * Complex.exp (α * (u : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp only [G, Complex.ofReal_zero, zero_div, sub_zero, mul_zero, Complex.exp_zero, mul_one]
    field_simp [hLC, hα]
    ring
  rw [hleft, hright]
  have hα2 : α ^ 2 = -((lam : ℂ) ^ 2) := by
    simp only [α, mul_pow, Complex.I_sq]
    ring
  have hcos : Complex.exp (α * (L : ℂ)) + Complex.exp (α * ((-L : ℝ) : ℂ)) =
      2 * ((Real.cos (lam * L) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : α * (L : ℂ) = ((lam * L : ℝ) : ℂ) * Complex.I := by
      simp only [α]; push_cast; ring
    have h2 : α * ((-L : ℝ) : ℂ) = -(((lam * L : ℝ) : ℂ) * Complex.I) := by
      simp only [α]; push_cast; ring
    rw [h1, h2]
    ring
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hsum :
      ((1 / α - 1 / ((L : ℂ) * α ^ 2)) + Complex.exp (α * ((-L : ℝ) : ℂ)) / ((L : ℂ) * α ^ 2)) +
        (Complex.exp (α * (L : ℂ)) / ((L : ℂ) * α ^ 2) - (1 / α + 1 / ((L : ℂ) * α ^ 2))) =
      ((Complex.exp (α * (L : ℂ)) + Complex.exp (α * ((-L : ℝ) : ℂ))) - 2) / ((L : ℂ) * α ^ 2) := by
    field_simp [hLC, hα]
    ring
  rw [hsum, hcos, hα2]
  push_cast
  field_simp [hLC, hlamC]
  ring

private lemma mv_norm_tri_integral_ne_zero_le (L lam : ℝ) (hL : 0 < L) (hlam : lam ≠ 0) :
    ‖∫ u in (-L)..L,
      ((mv_tri L u : ℝ) : ℂ) * Complex.exp ((lam : ℂ) * Complex.I * (u : ℂ))‖ ≤
      4 / (L * lam ^ 2) := by
  rw [mv_tri_integral_ne_zero L lam hL hlam, Complex.norm_real, Real.norm_eq_abs]
  have hden : 0 < L * lam ^ 2 := mul_pos hL (sq_pos_of_ne_zero hlam)
  have hcos1 : -1 ≤ Real.cos (lam * L) := Real.neg_one_le_cos _
  have hcos2 : Real.cos (lam * L) ≤ 1 := Real.cos_le_one _
  have hnum_nn : 0 ≤ 2 * (1 - Real.cos (lam * L)) := by linarith
  rw [abs_of_nonneg (div_nonneg hnum_nn hden.le)]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private def mv_poly (N : ℕ) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N))
    (fun n => c n * Complex.exp (-(u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)))

private lemma mv_continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u => Finset.sum s (fun i => f i u)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun u => Finset.sum (insert a s) (fun i => f i u)) =
        fun u => f a u + Finset.sum s (fun i => f i u) := by
      ext u; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma mv_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ u in a..b, Finset.sum s (fun i => f i u)) =
      Finset.sum s (fun i => ∫ u in a..b, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 : (fun u => Finset.sum (insert x s) (fun i => f i u)) =
        fun u => f x u + Finset.sum s (fun i => f i u) := by
      ext u; exact Finset.sum_insert hx
    rw [h1, Finset.sum_insert hx]
    have hcx : Continuous (f x) := hf x (Finset.mem_insert_self x s)
    have hcs : Continuous (fun u => Finset.sum s (fun i => f i u)) :=
      mv_continuous_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add (hcx.intervalIntegrable _ _) (hcs.intervalIntegrable _ _),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma mv_poly_continuous (N : ℕ) (c : ℕ → ℂ) : Continuous (mv_poly N c) := by
  unfold mv_poly
  refine mv_continuous_finset_sum _ _ (fun n _ => ?_)
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((Complex.continuous_ofReal.neg).mul continuous_const).mul continuous_const

private lemma mv_continuous_bound (N : ℕ) (T : ℝ) (c : ℕ → ℂ) (hN : 2 ≤ N) (hT : 2 ≤ T) :
    (∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), ‖mv_poly N c u‖ ^ 2) ≤
      72 * ((N : ℝ) + T) * dirEnergy N c := by
  set L : ℝ := 2 * ((N : ℝ) + T + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < L := by positivity
  have hcont_norm : Continuous (fun u : ℝ => ‖mv_poly N c u‖ ^ 2) :=
    ((mv_poly_continuous N c).norm).pow 2
  have hcont_wt : Continuous (fun u : ℝ => mv_tri L u * ‖mv_poly N c u‖ ^ 2) :=
    (mv_tri_continuous L).mul hcont_norm
  have hstep1 :
      (∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), ‖mv_poly N c u‖ ^ 2) ≤
        2 * ∫ u in (-L)..L, mv_tri L u * ‖mv_poly N c u‖ ^ 2 := by
    have hsub1 : (∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), ‖mv_poly N c u‖ ^ 2) ≤
        ∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), 2 * (mv_tri L u * ‖mv_poly N c u‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_norm.intervalIntegrable _ _) ((hcont_wt.const_mul 2).intervalIntegrable _ _) ?_
      intro u hu
      have habs : |u| ≤ L / 2 := by
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2]
      have hdiv : |u| / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hL]
        linarith
      have htri : (1 / 2 : ℝ) ≤ mv_tri L u := by
        unfold mv_tri
        linarith
      nlinarith [sq_nonneg ‖mv_poly N c u‖]
    rw [intervalIntegral.integral_const_mul] at hsub1
    have hsub2 :
        (∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), mv_tri L u * ‖mv_poly N c u‖ ^ 2) ≤
          ∫ u in (-L)..L, mv_tri L u * ‖mv_poly N c u‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ T + 1 / 2),
        intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
      refine MeasureTheory.setIntegral_mono_set
        (hcont_wt.integrableOn_Ioc) ?_ ?_
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        have habs : |u| ≤ L := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        have htri : 0 ≤ mv_tri L u := by
          unfold mv_tri
          have : |u| / L ≤ 1 := (div_le_one hL).mpr habs
          linarith
        exact mul_nonneg htri (sq_nonneg _)
      · refine Filter.Eventually.of_forall (fun u hu => ?_)
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  set I : Finset ℕ := Finset.Icc (N + 1) (2 * N)
  let K : ℕ → ℕ → ℂ := fun m n =>
    ∫ u in (-L)..L,
      ((mv_tri L u : ℝ) : ℂ) *
        Complex.exp ((Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * Complex.I * (u : ℂ))
  have hexpand :
      (∫ u in (-L)..L, mv_tri L u * ‖mv_poly N c u‖ ^ 2) =
        (Finset.sum I (fun m => Finset.sum I (fun n => c m * star (c n) * K m n))).re := by
    have hpt : ∀ u : ℝ,
        ((mv_tri L u * ‖mv_poly N c u‖ ^ 2 : ℝ) : ℂ) =
          Finset.sum I (fun m => Finset.sum I (fun n =>
            (c m * star (c n)) * (((mv_tri L u : ℝ) : ℂ) *
              Complex.exp ((Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * Complex.I * (u : ℂ))))) := by
      intro u
      have hsq : ((‖mv_poly N c u‖ ^ 2 : ℝ) : ℂ) = mv_poly N c u * star (mv_poly N c u) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hsq]
      unfold mv_poly
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
      have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      rw [star_mul, Complex.star_def, ← Complex.exp_conj]
      have hconj_arg :
          (starRingEnd ℂ) (-(u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)) =
            (u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) := by
        simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj_arg]
      have hexp_mul :
          Complex.exp (-(u : ℂ) * Complex.I * (Real.log ((m : ℝ) / (2 * (N : ℝ))) : ℂ)) *
              Complex.exp ((u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)) =
            Complex.exp ((Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * Complex.I * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hlog_eq :
            Real.log ((n : ℝ) / (2 * (N : ℝ))) - Real.log ((m : ℝ) / (2 * (N : ℝ))) =
              Real.log ((n : ℝ) / (m : ℝ)) := by
          rw [Real.log_div hn_pos.ne' h2N_pos.ne', Real.log_div hm_pos.ne' h2N_pos.ne',
            Real.log_div hn_pos.ne' hm_pos.ne']
          ring
        have hlogC :
            (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) - (Real.log ((m : ℝ) / (2 * (N : ℝ))) : ℂ) =
              (Real.log ((n : ℝ) / (m : ℝ)) : ℂ) := by
          exact_mod_cast hlog_eq
        linear_combination (u : ℂ) * Complex.I * hlogC
      calc
        ((mv_tri L u : ℝ) : ℂ) *
            (c m * Complex.exp (-(u : ℂ) * Complex.I * (Real.log ((m : ℝ) / (2 * (N : ℝ))) : ℂ)) *
              (Complex.exp ((u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)) *
                (starRingEnd ℂ) (c n)))
            = (c m * (starRingEnd ℂ) (c n)) * (((mv_tri L u : ℝ) : ℂ) *
                (Complex.exp (-(u : ℂ) * Complex.I * (Real.log ((m : ℝ) / (2 * (N : ℝ))) : ℂ)) *
                  Complex.exp ((u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)))) := by
              ring
        _ = (c m * star (c n)) * (((mv_tri L u : ℝ) : ℂ) *
              Complex.exp ((Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * Complex.I * (u : ℂ))) := by
              rw [hexp_mul, Complex.star_def]
    have hcast_int :
        ((∫ u in (-L)..L, mv_tri L u * ‖mv_poly N c u‖ ^ 2 : ℝ) : ℂ) =
          ∫ u in (-L)..L, ((mv_tri L u * ‖mv_poly N c u‖ ^ 2 : ℝ) : ℂ) := by
      exact (intervalIntegral.integral_ofReal).symm
    have hint_sum :
        (∫ u in (-L)..L, ((mv_tri L u * ‖mv_poly N c u‖ ^ 2 : ℝ) : ℂ)) =
          Finset.sum I (fun m => Finset.sum I (fun n => c m * star (c n) * K m n)) := by
      simp_rw [hpt]
      have hterm_cont : ∀ m n : ℕ, Continuous (fun u : ℝ => (c m * star (c n)) *
          (((mv_tri L u : ℝ) : ℂ) *
            Complex.exp ((Real.log ((n : ℝ) / (m : ℝ)) : ℂ) * Complex.I * (u : ℂ)))) := by
        intro m n
        refine continuous_const.mul ((Complex.continuous_ofReal.comp (mv_tri_continuous L)).mul ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [mv_intervalIntegral_finset_sum I (-L) L _ (fun m _ =>
        mv_continuous_finset_sum I _ (fun n _ => hterm_cont m n))]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [mv_intervalIntegral_finset_sum I (-L) L _ (fun n _ => hterm_cont m n)]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      exact intervalIntegral.integral_const_mul _ _
    have hre := congrArg Complex.re (hcast_int.trans hint_sum)
    simpa only [Complex.ofReal_re] using hre
  have hK_symm : ∀ m ∈ I, ∀ n ∈ I, ‖K m n‖ = ‖K n m‖ := by
    intro m hm n hn
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hlam1 : Real.log ((n : ℝ) / (m : ℝ)) ≠ 0 := by
        intro h0
        have h1 : (n : ℝ) / (m : ℝ) = 1 := by
          have := congrArg Real.exp h0
          rwa [Real.exp_log (div_pos hn_pos hm_pos), Real.exp_zero] at this
        have h2 : (n : ℝ) = (m : ℝ) := (div_eq_one_iff_eq hm_pos.ne').mp h1
        exact hmn (by exact_mod_cast h2.symm)
      have hlam2 : Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) := by
        rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']
        ring
      have hlam2_ne : Real.log ((m : ℝ) / (n : ℝ)) ≠ 0 := by rw [hlam2]; exact neg_ne_zero.mpr hlam1
      simp only [K]
      rw [mv_tri_integral_ne_zero L _ hL hlam1, mv_tri_integral_ne_zero L _ hL hlam2_ne, hlam2]
      have hcos : Real.cos (-(Real.log ((n : ℝ) / (m : ℝ))) * L) =
          Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * L) := by
        rw [neg_mul, Real.cos_neg]
      rw [hcos, neg_sq]
  have hrow_bound : ∀ m ∈ I, Finset.sum I (fun n => ‖K m n‖) ≤ 36 * ((N : ℝ) + T) := by
    intro m hm
    rw [← Finset.add_sum_erase I (fun n => ‖K m n‖) hm]
    have hdiag : ‖K m m‖ = L := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
      simp only [K, div_self hm_pos.ne', Real.log_one, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one]
      rw [mv_tri_integral_zero L hL, Complex.norm_real, Real.norm_of_nonneg hL.le]
    have hoff : Finset.sum (I.erase m) (fun n => ‖K m n‖) ≤ 32 * (N : ℝ) := by
      have hterm : ∀ n ∈ I.erase m,
          ‖K m n‖ ≤ (16 * (N : ℝ) ^ 2 / L) * (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹ := by
        intro n hn
        have hne : n ≠ m := (Finset.mem_erase.mp hn).1
        have hnI : n ∈ I := (Finset.mem_erase.mp hn).2
        have hdiff_ne : (n : ℝ) - (m : ℝ) ≠ 0 := by
          intro h0
          exact hne (by exact_mod_cast sub_eq_zero.mp h0)
        have hlog_ge := mv_abs_log_div_ge N m n hN hm hnI
        have hdiff_pos : 0 < |(n : ℝ) - (m : ℝ)| / (2 * (N : ℝ)) :=
          div_pos (abs_pos.mpr hdiff_ne) (by positivity)
        have hlog_pos : 0 < |Real.log ((n : ℝ) / (m : ℝ))| := lt_of_lt_of_le hdiff_pos hlog_ge
        have hlam_ne : Real.log ((n : ℝ) / (m : ℝ)) ≠ 0 := abs_pos.mp hlog_pos
        have hK_le := mv_norm_tri_integral_ne_zero_le L (Real.log ((n : ℝ) / (m : ℝ))) hL hlam_ne
        have hsq_ge : ((n : ℝ) - (m : ℝ)) ^ 2 / (4 * (N : ℝ) ^ 2) ≤
            (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 := by
          have hpow := pow_le_pow_left₀ hdiff_pos.le hlog_ge 2
          rw [div_pow, sq_abs, sq_abs] at hpow
          have h4 : (2 * (N : ℝ)) ^ 2 = 4 * (N : ℝ) ^ 2 := by ring
          rwa [h4] at hpow
        have hden_pos : 0 < L * (((n : ℝ) - (m : ℝ)) ^ 2 / (4 * (N : ℝ) ^ 2)) := by
          have hsq : 0 < ((n : ℝ) - (m : ℝ)) ^ 2 := sq_pos_of_ne_zero hdiff_ne
          positivity
        have hinv : 4 / (L * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2) ≤
            4 / (L * (((n : ℝ) - (m : ℝ)) ^ 2 / (4 * (N : ℝ) ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos
            (mul_le_mul_of_nonneg_left hsq_ge hL.le)
        have hrhs : 4 / (L * (((n : ℝ) - (m : ℝ)) ^ 2 / (4 * (N : ℝ) ^ 2))) =
            (16 * (N : ℝ) ^ 2 / L) * (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹ := by
          field_simp [hL.ne', hNpos.ne', hdiff_ne]
          ring
        exact le_trans hK_le (hrhs ▸ hinv)
      calc
        Finset.sum (I.erase m) (fun n => ‖K m n‖)
            ≤ Finset.sum (I.erase m) (fun n => (16 * (N : ℝ) ^ 2 / L) * (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) :=
              Finset.sum_le_sum hterm
        _ = (16 * (N : ℝ) ^ 2 / L) * Finset.sum (I.erase m) (fun n => (((n : ℝ) - (m : ℝ)) ^ 2)⁻¹) := by
              rw [← Finset.mul_sum]
        _ ≤ (16 * (N : ℝ) ^ 2 / L) * 4 :=
              mul_le_mul_of_nonneg_left (mv_sum_inv_sq_diff_le_four N m hm) (by positivity)
        _ = 64 * (N : ℝ) ^ 2 / L := by ring
        _ ≤ 64 * (N : ℝ) ^ 2 / (2 * (N : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp only [L]; linarith)
        _ = 32 * (N : ℝ) := by field_simp [hNpos.ne']; ring
    rw [hdiag]
    have hL_le : L ≤ 4 * ((N : ℝ) + T) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simp only [L]
      linarith
    linarith
  have hstep2 :
      (∫ u in (-L)..L, mv_tri L u * ‖mv_poly N c u‖ ^ 2) ≤
        36 * ((N : ℝ) + T) * dirEnergy N c := by
    rw [hexpand]
    have h1 :
        (Finset.sum I (fun m => Finset.sum I (fun n => c m * star (c n) * K m n))).re ≤
          Finset.sum I (fun m => Finset.sum I (fun n => ‖c m‖ * ‖c n‖ * ‖K m n‖)) := by
      refine le_trans (Complex.re_le_norm _) ?_
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum (fun m _ => ?_)
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [norm_mul, norm_mul, norm_star]
    have h2 :
        Finset.sum I (fun m => Finset.sum I (fun n => ‖c m‖ * ‖c n‖ * ‖K m n‖)) ≤
          Finset.sum I (fun m => Finset.sum I (fun n => ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) * ‖K m n‖)) := by
      refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => ?_))
      have ham : ‖c m‖ * ‖c n‖ ≤ (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖c m‖ - ‖c n‖)]
      exact mul_le_mul_of_nonneg_right ham (norm_nonneg _)
    have h3 :
        Finset.sum I (fun m => Finset.sum I (fun n => ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) * ‖K m n‖)) =
          Finset.sum I (fun m => ‖c m‖ ^ 2 * Finset.sum I (fun n => ‖K m n‖)) := by
      have hsp :
          Finset.sum I (fun m => Finset.sum I (fun n => ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) * ‖K m n‖)) =
            (Finset.sum I (fun m => Finset.sum I (fun n => (‖c m‖ ^ 2 / 2) * ‖K m n‖))) +
              (Finset.sum I (fun m => Finset.sum I (fun n => (‖c n‖ ^ 2 / 2) * ‖K m n‖))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun n _ => by ring)
      have hsw :
          Finset.sum I (fun m => Finset.sum I (fun n => (‖c n‖ ^ 2 / 2) * ‖K m n‖)) =
            Finset.sum I (fun m => Finset.sum I (fun n => (‖c m‖ ^ 2 / 2) * ‖K m n‖)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
        rw [hK_symm n hn m hm]
      rw [hsp, hsw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    have h4 :
        Finset.sum I (fun m => ‖c m‖ ^ 2 * Finset.sum I (fun n => ‖K m n‖)) ≤
          36 * ((N : ℝ) + T) * dirEnergy N c := by
      calc
        Finset.sum I (fun m => ‖c m‖ ^ 2 * Finset.sum I (fun n => ‖K m n‖))
            ≤ Finset.sum I (fun m => ‖c m‖ ^ 2 * (36 * ((N : ℝ) + T))) :=
              Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left (hrow_bound m hm) (sq_nonneg _))
        _ = (Finset.sum I (fun m => ‖c m‖ ^ 2)) * (36 * ((N : ℝ) + T)) := by rw [← Finset.sum_mul]
        _ = 36 * ((N : ℝ) + T) * dirEnergy N c := by rw [mul_comm]; rfl
    exact le_trans h1 (le_trans h2 (by rw [h3]; exact h4))
  linarith

private lemma mv_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {u : ℝ} (h : HasDerivAt f f' u) :
    HasDerivAt (fun x => (f x).re) f'.re u := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have hcomp := (Complex.continuous_re.continuousAt.tendsto).comp h
  refine hcomp.congr (fun t => ?_)
  simp [Function.comp, Complex.real_smul]

private lemma mv_hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {u : ℝ} (h : HasDerivAt f f' u) :
    HasDerivAt (fun x => (f x).im) f'.im u := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have hcomp := (Complex.continuous_im.continuousAt.tendsto).comp h
  refine hcomp.congr (fun t => ?_)
  simp [Function.comp, Complex.real_smul]

private lemma mv_gallagher_point {f f' : ℝ → ℂ}
    (hderiv : ∀ u, HasDerivAt f (f' u) u) (hf' : Continuous f') (t₀ : ℝ) :
    ‖f t₀‖ ^ 2 ≤
      2 * (∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖f u‖ ^ 2) +
        (∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖f' u‖ ^ 2) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun u => (hderiv u).continuousAt)
  let g : ℝ → ℝ := fun u => ‖f u‖ ^ 2
  let g' : ℝ → ℝ := fun u => 2 * (f u).re * (f' u).re + 2 * (f u).im * (f' u).im
  have hsq_re_im : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hg_deriv : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have hre : HasDerivAt (fun x => (f x).re) (f' u).re u := mv_hasDerivAt_re (hderiv u)
    have him : HasDerivAt (fun x => (f x).im) (f' u).im u := mv_hasDerivAt_im (hderiv u)
    have hsum := (hre.pow 2).add (him.pow 2)
    convert hsum using 1
    · ext x; exact hsq_re_im (f x)
    · simp only [g']; ring
  have hg'_cont : Continuous g' := by
    refine (((continuous_const.mul (Complex.continuous_re.comp hf)).mul
      (Complex.continuous_re.comp hf')).add
      ((continuous_const.mul (Complex.continuous_im.comp hf)).mul
        (Complex.continuous_im.comp hf')))
  have hg'_le : ∀ u, |g' u| ≤ ‖f u‖ ^ 2 + ‖f' u‖ ^ 2 := by
    intro u
    rw [hsq_re_im (f u), hsq_re_im (f' u)]
    refine abs_le.mpr ⟨?_, ?_⟩
    · simp only [g']
      nlinarith [sq_nonneg ((f u).re + (f' u).re), sq_nonneg ((f u).im + (f' u).im)]
    · simp only [g']
      nlinarith [sq_nonneg ((f u).re - (f' u).re), sq_nonneg ((f u).im - (f' u).im)]
  have hmaj_cont : Continuous (fun u => ‖f u‖ ^ 2 + ‖f' u‖ ^ 2) :=
    (hf.norm.pow 2).add (hf'.norm.pow 2)
  set M : ℝ := ∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), (‖f u‖ ^ 2 + ‖f' u‖ ^ 2)
  have hpt : ∀ x ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), g t₀ ≤ g x + M := by
    intro x hx
    have hftc : (∫ u in x..t₀, g' u) = g t₀ - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg_deriv u)
        (hg'_cont.intervalIntegrable _ _)
    have hdiff_le : |g t₀ - g x| ≤ M := by
      rw [← hftc]
      rcases le_total x t₀ with hxt | htx
      · have h1 : |∫ u in x..t₀, g' u| ≤ ∫ u in x..t₀, |g' u| :=
          intervalIntegral.abs_integral_le_integral_abs hxt
        have h2 : (∫ u in x..t₀, |g' u|) ≤ ∫ u in x..t₀, (‖f u‖ ^ 2 + ‖f' u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hxt (hg'_cont.abs.intervalIntegrable _ _)
            (hmaj_cont.intervalIntegrable _ _) (fun u _ => hg'_le u)
        have h3 : (∫ u in x..t₀, (‖f u‖ ^ 2 + ‖f' u‖ ^ 2)) ≤ M := by
          simp only [M]
          rw [intervalIntegral.integral_of_le hxt,
            intervalIntegral.integral_of_le (by linarith : t₀ - 1 / 2 ≤ t₀ + 1 / 2)]
          refine MeasureTheory.setIntegral_mono_set (hmaj_cont.integrableOn_Ioc) ?_ ?_
          · exact Filter.Eventually.of_forall (fun u => by positivity)
          · exact Filter.Eventually.of_forall (fun u hu => ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩)
        exact le_trans h1 (le_trans h2 h3)
      · rw [intervalIntegral.integral_symm, abs_neg]
        have h1 : |∫ u in t₀..x, g' u| ≤ ∫ u in t₀..x, |g' u| :=
          intervalIntegral.abs_integral_le_integral_abs htx
        have h2 : (∫ u in t₀..x, |g' u|) ≤ ∫ u in t₀..x, (‖f u‖ ^ 2 + ‖f' u‖ ^ 2) :=
          intervalIntegral.integral_mono_on htx (hg'_cont.abs.intervalIntegrable _ _)
            (hmaj_cont.intervalIntegrable _ _) (fun u _ => hg'_le u)
        have h3 : (∫ u in t₀..x, (‖f u‖ ^ 2 + ‖f' u‖ ^ 2)) ≤ M := by
          simp only [M]
          rw [intervalIntegral.integral_of_le htx,
            intervalIntegral.integral_of_le (by linarith : t₀ - 1 / 2 ≤ t₀ + 1 / 2)]
          refine MeasureTheory.setIntegral_mono_set (hmaj_cont.integrableOn_Ioc) ?_ ?_
          · exact Filter.Eventually.of_forall (fun u => by positivity)
          · exact Filter.Eventually.of_forall (fun u hu => ⟨by linarith [hu.1], by linarith [hx.2, hu.2]⟩)
        exact le_trans h1 (le_trans h2 h3)
    linarith [(abs_le.mp hdiff_le).2]
  have hg_cont : Continuous g := hf.norm.pow 2
  have hint_le :
      (∫ _x in (t₀ - 1 / 2)..(t₀ + 1 / 2), g t₀) ≤
        ∫ x in (t₀ - 1 / 2)..(t₀ + 1 / 2), (g x + M) :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      ((hg_cont.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const] at hint_le
  have hlen : (t₀ + 1 / 2) - (t₀ - 1 / 2) = (1 : ℝ) := by ring
  rw [hlen, one_smul, one_smul] at hint_le
  have hM_eq :
      M = (∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖f u‖ ^ 2) +
        (∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖f' u‖ ^ 2) :=
    intervalIntegral.integral_add ((hf.norm.pow 2).intervalIntegrable _ _)
      ((hf'.norm.pow 2).intervalIntegrable _ _)
  simp only [g] at hint_le
  linarith

private lemma mv_sum_intervalIntegral_le {h : ℝ → ℝ} (hcont : Continuous h) (hnn : ∀ u, 0 ≤ h u)
    {R : ℕ} {T : ℝ} {t : Fin R → ℝ} (hT : 0 ≤ T) (hI : InIcc T t) (hS : IsSep 1 t) :
    Finset.sum Finset.univ (fun i : Fin R => ∫ u in (t i - 1 / 2)..(t i + 1 / 2), h u) ≤
      ∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), h u := by
  have hrewrite : ∀ i : Fin R,
      (∫ u in (t i - 1 / 2)..(t i + 1 / 2), h u) =
        ∫ u in Set.Ioo (t i - 1 / 2) (t i + 1 / 2), h u := by
    intro i
    rw [intervalIntegral.integral_of_le (by linarith : t i - 1 / 2 ≤ t i + 1 / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [hrewrite]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R)) : Set (Fin R))
      (fun i => Set.Ioo (t i - 1 / 2) (t i + 1 / 2)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    have hsep := hS i j hij
    have habs : |t i - t j| < 1 := abs_lt.mpr ⟨by linarith [huj.1, hui.2], by linarith [hui.1, huj.2]⟩
    linarith
  have hbiUnion :
      Finset.sum Finset.univ (fun i : Fin R => ∫ u in Set.Ioo (t i - 1 / 2) (t i + 1 / 2), h u) =
        ∫ u in ⋃ i ∈ (Finset.univ : Finset (Fin R)), Set.Ioo (t i - 1 / 2) (t i + 1 / 2), h u := by
    symm
    refine MeasureTheory.integral_biUnion_finset Finset.univ
      (fun i _ => measurableSet_Ioo) hdisj
      (fun i _ => (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
  rw [hbiUnion, intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ T + 1 / 2)]
  refine MeasureTheory.setIntegral_mono_set (hcont.integrableOn_Ioc)
    (Filter.Eventually.of_forall hnn) ?_
  refine Filter.Eventually.of_forall (fun u hu => ?_)
  rcases Set.mem_iUnion₂.mp hu with ⟨i, _, hui⟩
  exact ⟨by linarith [(hI i).1, hui.1], by linarith [(hI i).2, hui.2]⟩

private lemma mv_norm_dirPoly_eq_mv_poly (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℂ) (u : ℝ) :
    ‖dirPoly N a u‖ = ‖mv_poly N a u‖ := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hfac :
      dirPoly N a u =
        Complex.exp (-(u : ℂ) * Complex.I * (Real.log (2 * (N : ℝ)) : ℂ)) * mv_poly N a u := by
    unfold dirPoly mv_poly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_log hn_pos.le]
    have hlog : Real.log (n : ℝ) = Real.log (2 * (N : ℝ)) + Real.log ((n : ℝ) / (2 * (N : ℝ))) := by
      rw [Real.log_div hn_pos.ne' h2N_pos.ne']
      ring
    have hlogC :
        (Real.log (n : ℝ) : ℂ) =
          (Real.log (2 * (N : ℝ)) : ℂ) + (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) := by
      exact_mod_cast hlog
    calc
      a n * Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(u : ℂ) * Complex.I))
          = a n * Complex.exp ((-(u : ℂ) * Complex.I * (Real.log (2 * (N : ℝ)) : ℂ)) +
              (-(u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ))) := by
            congr 2; rw [hlogC]; ring
      _ = Complex.exp (-(u : ℂ) * Complex.I * (Real.log (2 * (N : ℝ)) : ℂ)) *
            (a n * Complex.exp (-(u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ))) := by
            rw [Complex.exp_add]; ring
  rw [hfac, norm_mul]
  have hnorm1 : ‖Complex.exp (-(u : ℂ) * Complex.I * (Real.log (2 * (N : ℝ)) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-(u : ℂ) * Complex.I * (Real.log (2 * (N : ℝ)) : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  rw [hnorm1, one_mul]

private lemma mv_hasDerivAt_mv_poly (N : ℕ) (a : ℕ → ℂ) (u : ℝ) :
    HasDerivAt (mv_poly N a)
      (mv_poly N (fun n => -(Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) * Complex.I * a n) u) u := by
  unfold mv_poly
  have hterm : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
      HasDerivAt
        (fun x : ℝ => a n * Complex.exp (-(x : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)))
        ((-(Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) * Complex.I * a n) *
          Complex.exp (-(u : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ))) u := by
    intro n _
    have hlin : HasDerivAt
        (fun x : ℝ => -(x : ℂ) * Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ))
        (-(Complex.I * (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ))) u := by
      have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ)) (-1) u :=
        ((hasDerivAt_id u).ofReal_comp).neg
      have h2 := (h1.mul_const Complex.I).mul_const (Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ)
      convert h2 using 1
      ring
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (a n)
    convert hmul using 1
    ring
  simpa using HasDerivAt.fun_sum hterm

private lemma mv_dirEnergy_deriv_le (N : ℕ) (hN : 2 ≤ N) (a : ℕ → ℂ) :
    dirEnergy N (fun n => -(Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) * Complex.I * a n) ≤
      dirEnergy N a := by
  unfold dirEnergy
  refine Finset.sum_le_sum (fun n hn => ?_)
  have hn_b := Finset.mem_Icc.mp hn
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hratio_le : (n : ℝ) / (2 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hn_b.2
  have hratio_ge : (1 / 2 : ℝ) ≤ (n : ℝ) / (2 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
    linarith
  have hlog_nonpos : Real.log ((n : ℝ) / (2 * (N : ℝ))) ≤ 0 :=
    Real.log_nonpos (by positivity) hratio_le
  have hlog_ge : -Real.log 2 ≤ Real.log ((n : ℝ) / (2 * (N : ℝ))) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hratio_ge
    rwa [one_div, Real.log_inv] at h
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have habs_le : |Real.log ((n : ℝ) / (2 * (N : ℝ)))| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    mul_pow]
  have hsq : |Real.log ((n : ℝ) / (2 * (N : ℝ)))| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.log ((n : ℝ) / (2 * (N : ℝ))))]
  nlinarith [sq_nonneg ‖a n‖]

theorem mv_bound :
    ∃ C_MV : ℝ, 0 < C_MV ∧ ∀ (N R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
      2 ≤ N → 2 ≤ T → InIcc T t → IsSep 1 t →
      Finset.sum Finset.univ (fun i : Fin R => ‖dirPoly N a (t i)‖ ^ 2) ≤
        C_MV * ((N : ℝ) + T) * dirEnergy N a := by
  refine ⟨216, by norm_num, ?_⟩
  intro N R T a t hN hT hI hS
  let b : ℕ → ℂ := fun n => -(Real.log ((n : ℝ) / (2 * (N : ℝ))) : ℂ) * Complex.I * a n
  have hstep1 :
      Finset.sum Finset.univ (fun i : Fin R => ‖dirPoly N a (t i)‖ ^ 2) ≤
        2 * Finset.sum Finset.univ (fun i : Fin R =>
          ∫ u in (t i - 1 / 2)..(t i + 1 / 2), ‖mv_poly N a u‖ ^ 2) +
          Finset.sum Finset.univ (fun i : Fin R =>
            ∫ u in (t i - 1 / 2)..(t i + 1 / 2), ‖mv_poly N b u‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mv_norm_dirPoly_eq_mv_poly N hN a (t i)]
    exact mv_gallagher_point (mv_hasDerivAt_mv_poly N a) (mv_poly_continuous N b) (t i)
  have hstep2 :
      Finset.sum Finset.univ (fun i : Fin R =>
        ∫ u in (t i - 1 / 2)..(t i + 1 / 2), ‖mv_poly N a u‖ ^ 2) ≤
        ∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), ‖mv_poly N a u‖ ^ 2 :=
    mv_sum_intervalIntegral_le ((mv_poly_continuous N a).norm.pow 2)
      (fun _ => sq_nonneg _) (by linarith) hI hS
  have hstep3 :
      Finset.sum Finset.univ (fun i : Fin R =>
        ∫ u in (t i - 1 / 2)..(t i + 1 / 2), ‖mv_poly N b u‖ ^ 2) ≤
        ∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), ‖mv_poly N b u‖ ^ 2 :=
    mv_sum_intervalIntegral_le ((mv_poly_continuous N b).norm.pow 2)
      (fun _ => sq_nonneg _) (by linarith) hI hS
  have hcont_a := mv_continuous_bound N T a hN hT
  have hcont_b := mv_continuous_bound N T b hN hT
  have hEb : dirEnergy N b ≤ dirEnergy N a := mv_dirEnergy_deriv_le N hN a
  have hNT : 0 ≤ (N : ℝ) + T := by positivity
  have hcont_b' : (∫ u in (-1 / 2 : ℝ)..(T + 1 / 2), ‖mv_poly N b u‖ ^ 2) ≤
      72 * ((N : ℝ) + T) * dirEnergy N a :=
    le_trans hcont_b (mul_le_mul_of_nonneg_left hEb (by positivity))
  linarith

end
end GMProof
-- END mv_bound
