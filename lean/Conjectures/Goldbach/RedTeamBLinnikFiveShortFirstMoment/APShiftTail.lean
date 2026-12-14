import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDefs

/-! Adapted from GBLin's BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSumActual). Interpolation at the sampling lattice allows us to use
the original, uniform counting lemma for complex weights on a progression. -/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap ContDiff
namespace Five.AP

private theorem masked_weight (M s : ℕ) {X : ℕ} (hX : 1 ≤ X)
    (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ W : 𝓢(ℝ, ℂ), (∀ x : ℝ, W x ≠ 0 → |x| ≤ 2) ∧
      (∀ x : ℝ, ‖W x‖ ≤ ‖w x‖) ∧ ∀ h : ℤ,
      actual M s w X h = GBLin.ShiftSum.actual W X h := by
  let φ : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let S := (Icc (-2*(X:ℤ)) (2*X)).filter fun n : ℤ => (n:ZMod M) ≠ s
  let f := fun x : ℝ => ∏ n ∈ S, (1 - φ (x * X - n))
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_prod fun n _ => contDiff_const.sub ?_
    exact φ.contDiff.comp (f := fun x : ℝ => x * X - n) (by fun_prop)
  have hf' (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1 := by
    refine ⟨prod_nonneg (fun _ _ => sub_nonneg.mpr φ.le_one),
      prod_le_one₀ (fun _ _ => sub_nonneg.mpr φ.le_one)
        (fun _ _ => sub_le_self _ φ.nonneg)⟩
  let F := fun x : ℝ => (f x:ℂ) * w x
  have hF : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hf).mul w.smooth'
  have hs (x : ℝ) (hx : F x ≠ 0) : |x| ≤ 2 :=
    hw x (right_ne_zero_of_mul hx)
  have hc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-2) 2) isCompact_Icc
      (fun x hx => abs_le.mp (hs x hx))
  refine ⟨hc.toSchwartzMap hF, hs, ?_, ?_⟩
  · intro x
    change ‖(f x:ℂ) * w x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf' x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf' x).2
  intro h
  funext q v
  apply tsum_congr
  intro n
  change (if _ then _ else _) = if _ then F ((n:ℝ)/X) else _
  rw [show F ((n:ℝ)/X) = (f ((n:ℝ)/X):ℂ) * w ((n:ℝ)/X) by rfl]
  by_cases hn : w ((n:ℝ)/X) = 0
  · simp [hn]
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have he (m : ℤ) : φ ((n:ℝ) / X * X - m) = if m = n then 1 else 0 := by
    rw [div_mul_cancel₀ _ hx.ne']
    split
    · subst m
      rw [sub_self]
      exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    next hm =>
      apply φ.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      change (1:ℝ) ≤ |(n:ℝ) - m|
      exact_mod_cast (show (1:ℤ) ≤ |n-m| by rw [le_abs]; omega)
  by_cases heq : (n:ZMod M) = s
  · have h1 : f ((n:ℝ)/X) = 1 := by
      apply prod_eq_one
      intro m hm
      have hne : m ≠ n := by rintro rfl; exact (mem_filter.mp hm).2 heq
      simp only [he, ite_eq_right hne, sub_zero]
    simp [h1, heq]
  have hbound := hw _ hn
  rw [abs_div, abs_of_pos hx, div_le_iff₀ hx] at hbound
  have hwin : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hbound
  have hmem : n ∈ S := mem_filter.mpr ⟨mem_Icc.mpr (by rw [abs_le] at hwin; omega), heq⟩
  have h0 : f ((n:ℝ)/X) = 0 :=
    prod_eq_zero hmem (by simp [he])
  simp [h0, heq]


private theorem tail_budget {X L R : ℕ} (hX : 1 ≤ X) (hL : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ))
    (hR : (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ)) :
    ∑ j ∈ Ioc ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ R,
      ((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) ≤
      15*(X:ℝ)^(0.999996:ℝ) := by
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hJ : 0 < J := Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  have hsr := (reciprocal_tail (R:=R) hJ).trans (scale_reciprocal hX)
  have hsize : ((Ioc J R).card:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) := by
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le R J)).trans hR
  have hR2 : (R:ℝ)^2 ≤ (X:ℝ)^(0.5714:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hR 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have h1 : 1 ≤ (X:ℝ)^(0.5714:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hrow : (L:ℝ) + (R:ℝ)^2 + 1 ≤ 3*(X:ℝ)^(0.5714:ℝ) := by linarith
  have hdiag : ((Ioc J R).card:ℝ) * ((L:ℝ) + (R:ℝ)^2 + 1) ≤ 3*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul hsize hrow (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
  have hmain : 6*(X:ℝ)*(∑ j ∈ Ioc J R, (1:ℝ)/(j:ℝ)^2) ≤ 12*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsr (by positivity : (0:ℝ) ≤ 6*X)).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc (12:ℝ),
      ← Real.rpow_add hx0]
    norm_num
    ring
  rw [sum_add_distrib, sum_const, sum_add_distrib, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← Finset.mul_sum]
  change ((Ioc J R).card:ℝ) * _ + (((Ioc J R).card:ℝ) * 1 +
    6 * X * (∑ j ∈ Ioc J R, (1:ℝ)/(j:ℝ)^2)) ≤ _
  linarith only [hdiag, hmain]

/-- The actual tail, including the n=0 and n+h=0 terms. -/
theorem tail_actual (M s : ℕ) (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → h.natAbs ≤ X → (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) →
      (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      tail (actual M s w X h) L R ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(0.999997:ℝ) := by
  let B := (SchwartzMap.seminorm ℝ 0 0) w + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have hb (t : ℝ) : ‖w t‖ ≤ B :=
    (SchwartzMap.norm_le_seminorm ℝ w t).trans (le_add_of_nonneg_right zero_le_one)
  let ε := (0.000001:ℝ) / 3
  have he : 0 < ε := by norm_num [ε]
  obtain ⟨M₁, hM₁, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow ε he
  let K := M₁ * (3:ℝ)^ε
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hM₁
    (Real.one_le_rpow (by norm_num) he.le)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨B * 15 * K^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro h L R hh hh' hL hR
  let D := K * (X:ℝ)^ε
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hx he.le)
  have hd' := zero_lt_one.trans_le hd
  have hD (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 3*X) : (u.divisors.card:ℝ) ≤ D := by
    refine (hdiv u hu).trans ?_
    unfold D K
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu') he.le) (zero_le_one.trans hM₁)
  obtain ⟨W,hW,hBnd,hEq⟩ := masked_weight M s hX w hw
  rw [hEq]
  unfold tail
  refine (sum_le_sum (fun j hj => Actual.block_bound W hW (fun x => (hBnd x).trans (hb x)) hd hX hD hh hh' L R
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_budget hX hL hR)
    (by positivity : 0 ≤ D^3)) hB.le).trans_eq ?_
  unfold D
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le,
    show (0.999997:ℝ) = 0.999996 + ε*(↑(3:ℕ):ℝ) by norm_num [ε],
    Real.rpow_add hx0]
  ring

end Five.AP
