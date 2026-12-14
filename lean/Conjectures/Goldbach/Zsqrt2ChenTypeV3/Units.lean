import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Base

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen.Part000
(614d6d9b1, Apache-2.0). -/

section
namespace RootTwoDot.HinzBridge
private theorem norm_one_first_embedding_gap_aux {t u : ℝ} {n : ℤ}
    (htt : 1 < t) (hu : 0 < u) (hprod : t * u = 1) (hsum : (n : ℝ) = t + u) :
    2 < t := by
  have hu1 : u < 1 := by
    nlinarith [mul_pos (sub_pos.mpr htt) hu]
  have ht : 0 < t := by linarith
  have hmul : 0 < t * (t + u - 2) := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt htt))]
  have hsum2 : 2 < t + u := by
    have hh := pos_of_mul_pos_right hmul ht.le
    linarith
  have hn : (2 : ℤ) < n := by exact_mod_cast (show (2 : ℝ) < (n : ℝ) by linarith)
  have hn3 : (3 : ℤ) ≤ n := by omega
  have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  linarith

theorem positive_norm_one_embedding_gap {r s : ℝ} (h1 : r + s = 2) (h2 : r * s = -1)
    (x : R2Int) (hx : TP x) (hn : QuadraticAlgebra.norm x = 1) (ht : 1 < atRoot r x) :
    2 < atRoot r x := by
  have hx' := (tp_iff_roots r s h1 h2 x).mp hx
  have hsum : (tr x : ℝ) = atRoot r x + atRoot s x := by
    simp only [tr, atRoot, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.im : ℝ) * h1
  have hnorm : ((QuadraticAlgebra.norm x : ℤ) : ℝ) = atRoot r x * atRoot s x := by
    simp only [QuadraticAlgebra.norm_def, atRoot, one_mul, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
    linear_combination -((x.re : ℝ) * (x.im : ℝ)) * h1 -
      ((x.im : ℝ) * (x.im : ℝ)) * h2
  rw [hn, Int.cast_one] at hnorm
  exact norm_one_first_embedding_gap_aux ht hx'.2 hnorm.symm hsum

theorem ordered_positive_units_double {r s : ℝ} (h1 : r + s = 2) (h2 : r * s = -1)
    (u v : R2Intˣ) (hu : TP (u : R2Int)) (hv : TP (v : R2Int))
    (hlt : atRoot r (u : R2Int) < atRoot r (v : R2Int)) :
    2 * atRoot r (u : R2Int) < atRoot r (v : R2Int) := by
  let w : R2Int := (v : R2Int) * ↑u⁻¹
  have hw : w * (u : R2Int) = (v : R2Int) := by simp [w, mul_assoc]
  have hwp : TP w := tp_of_mul_right _ _ (hw.symm ▸ hv) hu
  have hwU : IsUnit w := v.isUnit.mul u⁻¹.isUnit
  have hnorm := Int.isUnit_iff_abs_eq.mp (hwU.map QuadraticAlgebra.norm)
  rw [abs_of_pos hwp.2] at hnorm
  have hr : r * r = 1 + 2 * r := by linear_combination r * h1 - h2
  have hval : atRoot r w * atRoot r (u : R2Int) = atRoot r (v : R2Int) := by
    rw [← atRoot_mul r hr, hw]
  have hupos := ((tp_iff_roots r s h1 h2 _).mp hu).1
  have hw1 : 1 < atRoot r w := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hupos.le
    rw [hval, one_mul] at hh
    exact (not_le_of_gt hlt) hh
  have hh := mul_lt_mul_of_pos_right
    (positive_norm_one_embedding_gap h1 h2 w hwp hnorm hw1) hupos
  rwa [hval] at hh

theorem finite_geometric_spacing {A B : ℝ} (S : Finset ℝ) (hS : S.Nonempty)
    (hbox : ∀ x ∈ S, A ≤ x ∧ x ≤ B)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y) :
    (2 : ℝ) ^ (S.card - 1) * A ≤ B := by
  let f : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hf (i : Fin S.card) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  have hpow : ∀ (j : ℕ) (hj : j < S.card), (2 : ℝ) ^ j * A ≤ f ⟨j,hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa using (hbox _ (hf ⟨0,hj⟩)).1
    | succ j ih =>
      intro hj
      have hj' : j < S.card := by omega
      let i : Fin S.card := ⟨j,hj'⟩
      let k : Fin S.card := ⟨j+1,hj⟩
      have hik : i < k := Nat.lt_succ_self j
      calc
        (2 : ℝ) ^ (j+1) * A = 2 * ((2 : ℝ) ^ j * A) := by rw [pow_succ]; ring
        _ ≤ 2 * f i := mul_le_mul_of_nonneg_left (ih hj') (by norm_num)
        _ ≤ f k := hsep _ (hf i) _ (hf k) (f.strictMono hik)
  have hc : 0 < S.card := Finset.card_pos.mpr hS
  have hj : S.card - 1 < S.card := by omega
  exact (hpow _ hj).trans (hbox _ (hf ⟨_,hj⟩)).2

private theorem norm_cast_eq_roots {r s : ℝ} (h1 : r + s = 2) (h2 : r * s = -1)
    (x : R2Int) :
    ((QuadraticAlgebra.norm x : ℤ) : ℝ) = atRoot r x * atRoot s x := by
  simp only [QuadraticAlgebra.norm_def, atRoot, one_mul, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  linear_combination -((x.re : ℝ) * (x.im : ℝ)) * h1 -
    ((x.im : ℝ) * (x.im : ℝ)) * h2

private theorem atRoot_injective {r s : ℝ} (h1 : r + s = 2) (h2 : r * s = -1) :
    Function.Injective (atRoot r) := by
  intro x y hxy
  have hz : atRoot r (x - y) = 0 := by
    simp only [atRoot, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, Int.cast_sub] at hxy ⊢
    linear_combination hxy
  have hn : ((QuadraticAlgebra.norm (x - y) : ℤ) : ℝ) = 0 := by
    rw [norm_cast_eq_roots h1 h2, hz, zero_mul]
  have hn' : QuadraticAlgebra.norm (x - y) = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp (by by_contra h; exact norm_ne_zero h hn')

theorem positive_units_in_box_count {r s : ℝ} (h1 : r + s = 2) (h2 : r * s = -1)
    (z : R2Int) (hz : TP z) (U : Finset R2Intˣ) (hne : U.Nonempty)
    (hU : ∀ u ∈ U, TP (u : R2Int) ∧
      atRoot r (u : R2Int) < atRoot r z ∧ atRoot s (u : R2Int) < atRoot s z) :
    (2 : ℝ) ^ (U.card - 1) ≤ ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  let e : R2Intˣ ↪ ℝ := ⟨fun u => atRoot r (u : R2Int), fun x y h =>
    Units.ext (atRoot_injective h1 h2 h)⟩
  have hzs := ((tp_iff_roots r s h1 h2 z).mp hz).2
  have hgeom := finite_geometric_spacing (A := (atRoot s z)⁻¹) (B := atRoot r z)
    (U.map e) hne.map (by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hutp, hur, hus⟩ := hU u hu
      have huabs := Int.isUnit_iff_abs_eq.mp (u.isUnit.map QuadraticAlgebra.norm)
      rw [abs_of_pos hutp.2] at huabs
      have hunit := norm_cast_eq_roots h1 h2 (u : R2Int)
      rw [huabs, Int.cast_one] at hunit
      have hup := ((tp_iff_roots r s h1 h2 _).mp hutp).1
      refine ⟨?_, hur.le⟩
      change (atRoot s z)⁻¹ ≤ atRoot r (u : R2Int)
      rw [← one_div, div_le_iff₀ hzs]
      exact hunit.trans_le (mul_le_mul_of_nonneg_left hus.le hup.le)) (by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact (ordered_positive_units_double h1 h2 u v (hU u hu).1 (hU v hv).1 hxy).le)
  rw [Finset.card_map] at hgeom
  have h := mul_le_mul_of_nonneg_right hgeom hzs.le
  rw [mul_assoc, inv_mul_cancel₀ hzs.ne', mul_one, ← norm_cast_eq_roots h1 h2] at h
  exact h

theorem weighted_sieve_error_sq {ι : Type*} (S : Finset ι) (w err : ι → ℝ)
    (herr : ∀ i ∈ S, 0 ≤ err i) :
    (∑ i ∈ S, w i * err i) ^ 2 ≤ (∑ i ∈ S, err i) * ∑ i ∈ S, w i ^ 2 * err i := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S herr
    (fun i hi => mul_nonneg (sq_nonneg _) (herr i hi)) (fun i _ => ?_)
  exact le_of_eq (by ring)

private noncomputable def atRootMonoidHom (r : ℝ) (hr : r * r = 1 + 2 * r) : R2Int →* ℝ where
  toFun := atRoot r
  map_one' := by simp [atRoot, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' := atRoot_mul r hr

private theorem atRoot_unit_zpow (r : ℝ) (hr : r * r = 1 + 2 * r) (u : R2Intˣ) (n : ℤ) :
    atRoot r ((u ^ n : R2Intˣ) : R2Int) = atRoot r (u : R2Int) ^ n := by
  let f := Units.map (atRootMonoidHom r hr)
  change ((f (u ^ n) : ℝˣ) : ℝ) = ((f u : ℝˣ) : ℝ) ^ n
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

theorem balance_first_embedding {r : ℝ} (hr : r * r = 1 + 2 * r) (u : R2Intˣ)
    (hu : 1 < atRoot r (u : R2Int)) (z : R2Int) (hz : 0 < atRoot r z) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℤ, d < atRoot r (((u ^ n : R2Intˣ) : R2Int) * z) ∧
      atRoot r (((u ^ n : R2Intˣ) : R2Int) * z) ≤ atRoot r (u : R2Int) * d := by
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_zpow (div_pos hd hz) hu
  refine ⟨n+1, ?_, ?_⟩
  · rw [atRoot_mul r hr, atRoot_unit_zpow r hr]
    exact (div_lt_iff₀ hz).mp hn₂
  · rw [atRoot_mul r hr, atRoot_unit_zpow r hr,
      zpow_add₀ (ne_of_gt (zero_lt_one.trans hu)), zpow_one]
    have h := (le_div_iff₀ hz).mp hn₁
    calc
      _ = atRoot r (u : R2Int) * (atRoot r (u : R2Int) ^ n * atRoot r z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (zero_lt_one.trans hu).le

theorem balanced_nonzero_positive_box {r s : ℝ} (h1 : r + s = 2) (h2 : r * s = -1)
    (u : R2Intˣ) (hu : TP (u : R2Int)) (hu1 : 1 < atRoot r (u : R2Int))
    (z : R2Int) (hz : TP z) :
    let d : ℝ := Real.sqrt ((QuadraticAlgebra.norm z : ℤ) : ℝ)
    ∃ v : R2Intˣ, TP ((v : R2Int) * z) ∧ QuadraticAlgebra.norm ((v : R2Int) * z) = QuadraticAlgebra.norm z ∧
      d < atRoot r ((v : R2Int) * z) ∧ atRoot r ((v : R2Int) * z) ≤ atRoot r (u : R2Int) * d ∧
      d / atRoot r (u : R2Int) ≤ atRoot s ((v : R2Int) * z) ∧ atRoot s ((v : R2Int) * z) < d := by
  dsimp only
  let t : ℝ := ((QuadraticAlgebra.norm z : ℤ) : ℝ)
  let d := Real.sqrt t
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast hz.2
  have hd : 0 < d := Real.sqrt_pos.mpr ht
  have hd2 : d*d = t := Real.mul_self_sqrt ht.le
  have hr : r * r = 1 + 2 * r := by linear_combination r * h1 - h2
  have hs : s * s = 1 + 2 * s := by linear_combination s * h1 - h2
  have hz' := (tp_iff_roots r s h1 h2 z).mp hz
  have hu' := (tp_iff_roots r s h1 h2 _).mp hu
  obtain ⟨n, hlow, hhigh⟩ := balance_first_embedding hr u hu1 z hz'.1 hd
  let v : R2Intˣ := u ^ n
  let x := atRoot r ((v : R2Int) * z)
  let y := atRoot s ((v : R2Int) * z)
  have hy : 0 < y := by
    dsimp [y,v]
    rw [atRoot_mul s hs, atRoot_unit_zpow s hs]
    exact mul_pos (zpow_pos hu'.2 _) hz'.2
  have hn := Int.isUnit_iff_abs_eq.mp (u.isUnit.map QuadraticAlgebra.norm)
  rw [abs_of_pos hu.2] at hn
  have hunit := norm_cast_eq_roots h1 h2 (u : R2Int)
  rw [hn, Int.cast_one] at hunit
  have hxy : x*y = t := by
    dsimp [x,y,v]
    rw [atRoot_mul r hr, atRoot_mul s hs, atRoot_unit_zpow r hr, atRoot_unit_zpow s hs]
    calc
      _ = (atRoot r (u : R2Int) ^ n * atRoot s (u : R2Int) ^ n) * (atRoot r z * atRoot s z) := by ring
      _ = _ := by rw [← mul_zpow, ← hunit, one_zpow, one_mul, ← norm_cast_eq_roots h1 h2]
  have hnorm : QuadraticAlgebra.norm ((v : R2Int) * z) = QuadraticAlgebra.norm z := by
    have hnreal := (norm_cast_eq_roots h1 h2 ((v : R2Int)*z)).trans hxy
    change ((QuadraticAlgebra.norm ((v : R2Int)*z) : ℤ) : ℝ) =
      ((QuadraticAlgebra.norm z : ℤ) : ℝ) at hnreal
    exact_mod_cast hnreal
  have htp := (tp_iff_roots r s h1 h2 ((v : R2Int)*z)).mpr ⟨hd.trans hlow, hy⟩
  refine ⟨v, htp, hnorm, hlow, hhigh, ?_, ?_⟩
  · apply (div_le_iff₀ hu'.1).mpr
    apply (mul_le_mul_iff_right₀ hd).mp
    calc
      d*d = x*y := hd2.trans hxy.symm
      _ ≤ (atRoot r (u : R2Int) * d)*y := mul_le_mul_of_nonneg_right hhigh hy.le
      _ = _ := by ring
  · change y < d
    apply (mul_lt_mul_iff_right₀ hd).mp
    calc
      d*y < x*y := mul_lt_mul_of_pos_right (show d < x from hlow) hy
      _ = d*d := hxy.trans hd2.symm

end RootTwoDot.HinzBridge
end
