import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.UnitGrid
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Wedge
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Adapted from @zhengjieji, Seven.Part021 (commit 108bb05fa).
Licensed under the Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0

A four-direction construction for sums of real units. A large power at
one place forces a small one at the opposite place. Rounding in the
logarithmic plane bounds both transverse logarithms, while a fixed
initial shift ensures that the primary row dominates the other rows.
-/
section
open Filter Topology
open scoped Classical
noncomputable section
namespace Twenty

private def projLogHom (m : ℕ) : ℤ × ℤ →+ ℝ where
  toFun := uLog₁ m
  map_zero' := by simp [uLog₁_eq]
  map_add' u v := by
    simp only [uLog₁_eq, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

lemma uLog₁_injective {m : ℕ} (hm : 0 < m) : Function.Injective (uLog₁ m) := by
  intro u v h
  have hz : uLog₁ m (u-v) = 0 := by rw [uLog₁_sub,h,sub_self]
  rw [uLog₁_eq, mul_eq_zero] at hz
  obtain ⟨h₁,h₂⟩ := log_relation _ _ (hz.resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  exact sub_eq_zero.mp (Prod.ext h₁ h₂)

lemma uLog₁_dense {m : ℕ} (hm : 0 < m) {x y : ℝ} (h : x < y) :
    ∃ g : ℤ × ℤ, x < uLog₁ m g ∧ uLog₁ m g < y := by
  rcases (projLogHom m).range.dense_or_isCyclic with hd|hc
  · obtain ⟨_,⟨g,rfl⟩,h⟩ := hd.exists_between h
    exact ⟨g,h⟩
  · have hi : Function.Injective (projLogHom m) := uLog₁_injective hm
    let e := AddEquiv.ofBijective (projLogHom m).rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), (projLogHom m).rangeRestrict_surjective⟩
    exact (not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ (e.isAddCyclic.mpr hc)).elim

private lemma wedge_round {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, ∃ w : ℤ × ℤ,
      t ≤ uLog₁ m w ∧ uLog₁ m w ≤ t + 2*D ∧ |uLog₂ m w| ≤ D := by
  let D := m * (|logAlpha| + |logBeta|)
  refine ⟨D, by unfold D; positivity, fun t => ?_⟩
  let a := (t+D) * logAlpha / (m*logDet)
  let b := (t+D) * logBeta / (m*logDet)
  have hd : 0 < logDet := log_det_pos
  have ha : m * (a*logAlpha + b*logBeta) = t+D := by
    unfold a b
    field_simp
    unfold logDet
    ring
  have hb : m * (a*logBeta + b*(-logAlpha)) = 0 := by
    unfold a b
    ring
  have h (x y : ℝ) : |((⌊x⌋:ℝ)-x)*y| ≤ |y| := by
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  refine ⟨(⌊a⌋,⌊b⌋),?_⟩
  have h₁ : |uLog₁ m (⌊a⌋,⌊b⌋) - (t+D)| ≤ D := by
    rw [uLog₁_eq, ← ha, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    exact (abs_add_le _ _).trans (add_le_add (h a _) (h b _))
  have h₂ : |uLog₂ m (⌊a⌋,⌊b⌋) - 0| ≤ D := by
    rw [uLog₂_eq, ← hb, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    simpa only [abs_neg, add_comm] using
      (abs_add_le _ _).trans (add_le_add (h a logBeta) (h b (-logAlpha)))
  rw [sub_zero] at h₂
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  exact ⟨by linarith, by linarith, h₂⟩

def wedgeEmb : Fin 4 → O →+* ℂ :=
  ![embedO, embedO.comp periodRotate, (embedO.comp periodRotate).comp periodRotate,
    ((embedO.comp periodRotate).comp periodRotate).comp periodRotate]

private def orient (i : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ :=
  ![u, unitTurn (unitTurn (unitTurn u)), unitTurn (unitTurn u), unitTurn u] i

private lemma wedge_primary (i : Fin 4) (u : ℤ × ℤ) (m : ℕ) :
    unitLog (wedgeEmb i) (unitScale m (orient i u)) = uLog₁ m u := by
  fin_cases i
  · rfl
  · change uLog₂ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₂_turn, uLog₃_turn, uLog₄_turn]
  · change uLog₃ m (unitTurn (unitTurn u)) = _
    rw [uLog₃_turn, uLog₄_turn]
  · exact uLog₄_turn m u

private lemma wedge_secondary {i j : Fin 4} (h : i ≠ j) (u : ℤ × ℤ) (m : ℕ) :
    unitLog (wedgeEmb i) (unitScale m (orient j u)) = uLog₂ m u ∨
    unitLog (wedgeEmb i) (unitScale m (orient j u)) = uLog₃ m u ∨
    unitLog (wedgeEmb i) (unitScale m (orient j u)) = uLog₄ m u := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · right; right
    change uLog₁ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₁_turn, uLog₂_turn, uLog₃_turn]
  · right; left
    change uLog₁ m (unitTurn (unitTurn u)) = _
    rw [uLog₁_turn, uLog₂_turn]
  · left
    change uLog₁ m (unitTurn u) = _
    rw [uLog₁_turn]
  · left
    rfl
  · exact (h rfl).elim
  · right; right
    change uLog₂ m (unitTurn (unitTurn u)) = _
    rw [uLog₂_turn, uLog₃_turn]
  · right; left
    change uLog₂ m (unitTurn u) = _
    rw [uLog₂_turn]
  · right; left
    rfl
  · left
    change uLog₃ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₃_turn, uLog₄_turn, uLog₁_turn]
  · exact (h rfl).elim
  · right; right
    change uLog₃ m (unitTurn u) = _
    rw [uLog₃_turn]
  · right; right
    rfl
  · right; left
    change uLog₄ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₄_turn, uLog₁_turn, uLog₂_turn]
  · left
    change uLog₄ m (unitTurn (unitTurn u)) = _
    rw [uLog₄_turn, uLog₁_turn]
  · exact (h rfl).elim

private lemma row_gap {N : ℕ} (v : Fin N → ℂ) {b B E A : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hE : 0 < E) (hA : 1 + 2*b*B ≤ A)
    (hu : ∀ i, ‖v i‖ ≤ b*E*A^i.val)
    (hl : ∀ i, v i ≠ 0 → E*A^i.val ≤ B*‖v i‖)
    (hn : ∃ i, v i ≠ 0) :
    E ≤ 2*B*‖∑ i, v i‖ := by
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s Fin.val hs
  have ha : 1 ≤ A := by nlinarith [mul_pos hb hB]
  have ha' : 0 < A := zero_lt_one.trans_le ha
  let T := s.erase j
  have hm : T.image Fin.val ⊆ Finset.range j.val := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_range.mpr ((hmax i hmem).lt_of_ne (fun h => hne (Fin.ext h)))
  have hp : ‖∑ i ∈ T, v i‖ ≤ b*E*(∑ n ∈ Finset.range j.val, A^n) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_injOn Fin.val
      Fin.val_injective.injOn hm (fun i _ => hu i) (fun _ _ _ => by positivity))
  have hg : 2*B*‖∑ i ∈ T, v i‖ ≤ E*(A^j.val - 1) := by
    rw [← geom_sum_mul_of_one_le ha]
    have hsum : (0:ℝ) ≤ ∑ n ∈ Finset.range j.val, A^n := by positivity
    calc
      _ ≤ 2*B*(b*E*(∑ n ∈ Finset.range j.val, A^n)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = E*((∑ n ∈ Finset.range j.val, A^n)*(2*b*B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hsum) hE.le
  have hj' := hl j (Finset.mem_filter.mp hj).2
  have he : ∑ i, v i = (∑ i ∈ T, v i) + v j := by
    rw [show T = s.erase j from rfl, Finset.sum_erase_add _ _ hj]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn =>
      by_contra fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)).symm
  rw [he]
  have hw := norm_sub_le ((∑ i ∈ T, v i) + v j) (∑ i ∈ T, v i)
  rw [add_sub_cancel_left] at hw
  have hi := mul_le_mul_of_nonneg_left hw hB.le
  nlinarith [mul_nonneg hB.le (norm_nonneg (v j))]

private lemma wedge_edge_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : Fin 4, ∀ x y : Fin 4, x ≠ y →
      ‖wedgeEmb i (positions realPeriod y - positions realPeriod x)‖ ≤ C ∧
      1 ≤ C*‖wedgeEmb i (positions realPeriod y - positions realPeriod x)‖ := by
  let f (p : Fin 4 × Fin 4 × Fin 4) :=
    ‖wedgeEmb p.1 (positions realPeriod p.2.2 - positions realPeriod p.2.1)‖
  let g := fun p => f p + (f p)⁻¹
  have hn (p) : 0 ≤ f p := norm_nonneg _
  have hg (p) : 0 ≤ g p := add_nonneg (hn p) (inv_nonneg.mpr (hn p))
  refine ⟨1 + ∑ p, g p, le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hg p), ?_⟩
  intro i x y hxy
  let p := (i,x,y)
  have hp : 0 < f p :=
    norm_pos_iff.mpr (((positions_units realPeriod period_equation x y hxy).map
      (wedgeEmb i)).ne_zero)
  have h : f p + (f p)⁻¹ ≤ ∑ p, g p := Finset.single_le_sum (fun p _ => hg p)
    (Finset.mem_univ p)
  change f p ≤ _ ∧ 1 ≤ _ * f p
  refine ⟨by linarith [inv_pos.mpr hp],?_⟩
  rw [← inv_le_iff_one_le_mul₀ hp]
  linarith

private lemma wedge_digit {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ)
    (hδ' : δ ≤ 1/(k:ℝ)) (x : Fin k) :
    Real.exp (x.val*δ) ≤ 3 ∧ ∀ y : Fin k, x < y →
      1 ≤ (2*k:ℝ) * (Real.exp (y.val*δ) - Real.exp (x.val*δ)) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hδ0 : 0 ≤ δ := (by positivity : (0:ℝ) ≤ 1/(2*k:ℝ)).trans hδ
  constructor
  · apply le_trans _ Real.exp_one_lt_three.le
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr x.isLt.le) hδ0).trans
      ((mul_le_mul_of_nonneg_left hδ' hk'.le).trans_eq (mul_one_div_cancel hk'.ne'))
  intro y h
  have hxy : (x.val:ℝ) + 1 ≤ y.val := by exact_mod_cast (show x.val + 1 ≤ y.val from h)
  have he : Real.exp (x.val*δ) + δ ≤ Real.exp (y.val*δ) := by
    apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hδ0))
    rw [add_mul, one_mul, Real.exp_add]
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg x.val) hδ0)
    nlinarith [Real.add_one_le_exp δ]
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < 2*k)]
  linarith

private lemma wedge_diff {k : ℕ} {δ C M : ℝ} (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ)
    (hδ' : δ ≤ 1/(k:ℝ)) (hC : 0 < C) (hM : 0 < M)
    {d : ℂ} (hd : ‖d‖ ≤ C) (hd' : 1 ≤ C*‖d‖)
    (u : Fin k → ℂ) (hu : ∀ x, ‖u x‖ = M*Real.exp (x.val*δ))
    (x y : Fin k) :
    ‖d*u x - d*u y‖ ≤ 6*C*M ∧
    (x ≠ y → M ≤ (2*(k:ℝ)*C)*‖d*u x - d*u y‖) := by
  have h (x : Fin k) : ‖d*u x‖ ≤ C*(M*3) := by
    rw [norm_mul, hu]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left (wedge_digit hk hδ hδ' x).1 hM.le)
      (by positivity) hC.le
  have hgap (x y : Fin k) (hxy : x < y) :
      M ≤ (2*(k:ℝ)*C)*‖d*u y - d*u x‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm_sub_norm_le (d*u y) (d*u x))
      (by positivity : 0 ≤ 2*(k:ℝ)*C))
    rw [norm_mul, norm_mul, hu, hu]
    refine (le_mul_of_one_le_right hM.le (one_le_mul_of_one_le_of_one_le hd'
      ((wedge_digit hk hδ hδ' x).2 y hxy))).trans_eq ?_
    ring
  constructor
  · exact (norm_sub_le _ _).trans (by linarith [h x,h y])
  · intro hxy
    rcases lt_or_gt_of_ne hxy with hxy|hxy
    · rw [norm_sub_rev]
      exact hgap x y hxy
    · exact hgap y x hxy

private lemma wedge_no_collision {N k : ℕ} {δ A C E R : ℝ}
    (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ) (hδ' : δ ≤ 1/(k:ℝ)) (hC : 0 < C)
    (hR : 0 < R) (hA : 1 + 2*(6*C)*(2*k*C) ≤ A) (hE : 2*(2*k*C)*(4*(N:ℝ)*(2*(C*R))) < E)
    (u : Fin 4 → Fin N → Fin k → O)
    (hu : ∀ i j x, ‖wedgeEmb i (u i j x)‖ = E*A^j.val*Real.exp (x.val*δ))
    (hv : ∀ i i' j x, i ≠ i' → ‖wedgeEmb i (u i' j x)‖ ≤ R)
    (d : Fin 4 → Fin N → O)
    (hd : ∀ i r j, ‖wedgeEmb i (d r j)‖ ≤ C ∧ 1 ≤ C * ‖wedgeEmb i (d r j)‖) :
    Function.Injective (fun x : Fin 4 → Fin N → Fin k => ∑ i, ∑ j, d i j * u i j (x i j)) := by
  intro x y heq
  funext i l
  by_contra h
  let f (r : Fin 4) (j : Fin N) (t : Fin k) := wedgeEmb i (d r j) * wedgeEmb i (u r j t)
  let v (r : Fin 4) (j : Fin N) := f r j (x r j) - f r j (y r j)
  have hz : ∑ r, ∑ j, v r j = 0 := by
    simp only [v, f, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
    exact sub_eq_zero.mpr (congrArg (wedgeEmb i) heq)
  have he : 0 < E := lt_of_le_of_lt (by positivity) hE
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hg (j : Fin N) : ‖v i j‖ ≤ 6*C*(E*A^j.val) ∧
      (x i j ≠ y i j → E*A^j.val ≤ (2*(k:ℝ)*C)*‖v i j‖) :=
    wedge_diff hk hδ hδ' hC (by positivity) (hd i i j).1 (hd i i j).2
      (fun t => wedgeEmb i (u i j t)) (hu i j) _ _
  have hw : E ≤ 2*(2*(k:ℝ)*C)*‖∑ j, v i j‖ := by
    apply row_gap (v i) (by positivity : 0 < 6*C) (by positivity) he hA
    · intro j
      rw [mul_assoc (6*C) E]
      exact (hg j).1
    · intro j hn
      exact (hg j).2 (fun h => hn (by unfold v; rw [h,sub_self]))
    · refine ⟨l,fun hl => ?_⟩
      have hh := (hg l).2 h
      rw [hl, norm_zero, mul_zero] at hh
      exact (not_le.mpr (by positivity : 0 < E*A^l.val)) hh
  have hother (r : Fin 4) (hr : i ≠ r) (j : Fin N) (t : Fin k) : ‖f r j t‖ ≤ C*R := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul (hd i r j).1 (hv i r j t hr) (norm_nonneg _) hC.le
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hz
  have hle : ‖∑ j, v i j‖ ≤ 4*(N:ℝ)*(2*(C*R)) := by
    rw [show (∑ j, v i j) = -(∑ r ∈ Finset.univ.erase i, ∑ j, v r j) from
      (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)), norm_neg]
    calc
      _ ≤ ∑ r ∈ Finset.univ.erase i, ∑ j, (2*(C*R)) := by
        apply (norm_sum_le _ _).trans
        refine Finset.sum_le_sum fun r hr => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        have hri := (Finset.mem_erase.mp hr).1.symm
        apply (norm_sub_le _ _).trans
        rw [two_mul]
        exact add_le_add (hother r hri j _) (hother r hri j _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_fin, ← mul_assoc]
        have hh : ((Finset.univ.erase i).card:ℝ) ≤ 4 := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin 4)
        gcongr
  exact (not_le.mpr hE) (hw.trans (mul_le_mul_of_nonneg_left hle (by positivity)))

private lemma wedge_step_size {a C D η : ℝ} {m : ℕ}
    (hC : 0 < C) (hη : 0 < η)
    (hr : ∀ t : ℝ, ∃ w : ℤ × ℤ,
      t ≤ uLog₁ m w ∧ uLog₁ m w ≤ t + 2*D ∧ |uLog₂ m w| ≤ D) :
    ∀ᶠ k : ℕ in atTop, ∃ w : ℤ × ℤ, 1 + 2*(6*C)*(2*k*C) ≤ Real.exp (uLog₁ m w) ∧
      a + uLog₁ m w + 1 ≤ (1+η/2)*Real.log k ∧ |uLog₂ m w| ≤ D ∧ 0 ≤ uLog₁ m w := by
  let b := 1 + 24*C^2
  have hb : 1 ≤ b := by unfold b; nlinarith
  have hb0 := zero_lt_one.trans_le hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (eventually_ge_atTop ((a+2*D+1+Real.log b)/(η/2)))] with k hk h
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk0 := zero_lt_one.trans_le hk'
  have hp := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hb hk')
  obtain ⟨w, hl, hu, hw⟩ := hr (Real.log (b*k))
  refine ⟨w, ?_, ?_, hw, hp.trans hl⟩
  · apply le_trans _ ((Real.log_le_iff_le_exp (by positivity : 0 < b*k)).mp hl)
    unfold b
    nlinarith
  · have he : (a+2*D+1+Real.log b) ≤ Real.log k*(η/2) :=
      (div_le_iff₀ (by positivity : 0 < η/2)).mp h
    rw [Real.log_mul hb0.ne' hk0.ne'] at hu
    linarith

private lemma wedge_expansion {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B*N < Real.exp (N*a) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ha
  filter_upwards [eventually_gt_atTop 0, ((Real.tendsto_exp_div_pow_atTop 1).comp ht).eventually
    (eventually_gt_atTop (B/a))] with N hN h
  change B/a < Real.exp (N*a) / ((N:ℝ)*a)^1 at h
  rw [pow_one, lt_div_iff₀ (by positivity)] at h
  exact lt_of_eq_of_lt (by field_simp : B*N = B/a*(N*a)) h

private def wedgeBase (g w d : ℤ × ℤ) (N j x : ℕ) : ℤ × ℤ :=
  ((N:ℤ) * g.1 + j*w.1 + x*d.1, (N:ℤ) * g.2 + j*w.2 + x*d.2)

private lemma wedgeBase_eq (m : ℕ) (g w d : ℤ × ℤ) (N j x : ℕ) :
    uLog₁ m (wedgeBase g w d N j x) = N*uLog₁ m g + j*uLog₁ m w + x*uLog₁ m d ∧
    uLog₂ m (wedgeBase g w d N j x) = N*uLog₂ m g + j*uLog₂ m w + x*uLog₂ m d := by
  simp only [uLog₁_eq, uLog₂_eq, wedgeBase, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  constructor <;> ring

private def dirCost (k : ℕ) (g w d : ℤ × ℤ) :=
  |(g.1:ℝ)| + |(g.2:ℝ)| + |(w.1:ℝ)| + |(w.2:ℝ)| + k * (|(d.1:ℝ)|+|(d.2:ℝ)|)

private lemma wedgeBase_bound {N k : ℕ} (hN : 1 ≤ N) (g w d : ℤ × ℤ)
    (i : Fin 4) (j : Fin N) (x : Fin k) :
    let u := orient i (wedgeBase g w d N j.val x.val)
    |(u.1:ℝ)| ≤ (1+dirCost k g w d)*N ∧ |(u.2:ℝ)| ≤ (1+dirCost k g w d)*N := by
  have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hc (a b c : ℤ) :
      |(N:ℝ)*a + j.val*(b:ℝ) + x.val*(c:ℝ)| ≤
      (|(a:ℝ)| + |(b:ℝ)| + k*|(c:ℝ)|)*(N:ℝ) := by
    apply (abs_add_le _ _).trans
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    simp only [abs_mul, Nat.abs_cast]
    have hj : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
    have hx : (x.val:ℝ) ≤ k := Nat.cast_le.mpr x.isLt.le
    have h₁ := mul_le_mul_of_nonneg_right hj (abs_nonneg (b:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (hx.trans (le_mul_of_one_le_right
      (Nat.cast_nonneg _) hn)) (abs_nonneg (c:ℝ))
    linarith
  let u := wedgeBase g w d N j.val x.val
  have hsum : |(u.1:ℝ)| + |(u.2:ℝ)| ≤ (1+dirCost k g w d)*N := by
    simp only [u, wedgeBase, Int.cast_add, Int.cast_mul, Int.cast_natCast, dirCost]
    linarith [hc g.1 w.1 d.1, hc g.2 w.2 d.2]
  have h₁ : |(u.1:ℝ)| ≤ (1+dirCost k g w d)*N := by linarith [abs_nonneg (u.2:ℝ)]
  have h₂ : |(u.2:ℝ)| ≤ (1+dirCost k g w d)*N := by linarith [abs_nonneg (u.1:ℝ)]
  change |((orient i u).1:ℝ)| ≤ _ ∧ |((orient i u).2:ℝ)| ≤ _
  fin_cases i
  · exact ⟨h₁,h₂⟩
  · change |((- -u.2:ℤ):ℝ)| ≤ _ ∧ |((-u.1:ℤ):ℝ)| ≤ _
    simpa only [neg_neg, Int.cast_neg, abs_neg] using And.intro h₂ h₁
  · change |((-u.1:ℤ):ℝ)| ≤ _ ∧ |((-u.2:ℤ):ℝ)| ≤ _
    simpa only [Int.cast_neg, abs_neg] using And.intro h₁ h₂
  · change |((-u.2:ℤ):ℝ)| ≤ _ ∧ |(u.1:ℝ)| ≤ _
    simpa only [Int.cast_neg, abs_neg] using And.intro h₂ h₁

private lemma wedge_transverse {a b D : ℝ} (_hD : 0 ≤ D) (ha : |a| ≤ D) (hb : |b| ≤ D)
    (c : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin N, ∀ x : Fin k,
      |N*a + j.val*b + x.val*c| ≤ N*(2*D+1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (k*|c|))] with N h
  change k*|c| ≤ (N:ℝ) at h
  intro j x
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, Nat.abs_cast]
  have hx : (x.val:ℝ) ≤ k := Nat.cast_le.mpr x.isLt.le
  have hj : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
  linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg c),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg N),
    mul_le_mul hj hb (abs_nonneg _) (Nat.cast_nonneg N)]

private lemma wedge_height_log {a b δ η : ℝ} {N k : ℕ} (hN : 1 ≤ N) (hk : 0 < k)
    (hb : 0 ≤ b) (hδ : δ ≤ 1/(k:ℝ)) (hL : a + b + 1 ≤ (1+η/2)*Real.log k)
    (j : Fin N) (x : Fin k) :
    N*a + j.val*b + x.val*δ ≤ Real.log k*((1+η/2)*N) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h1 : (x.val:ℝ)*δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr x.isLt.le) (by positivity)).trans_eq
        (mul_one_div_cancel hk'.ne'))
  have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hj : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
  have h2 := mul_le_mul_of_nonneg_right hj hb
  linarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg N)]

def IsPositionEdge (d : O) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ d = positions realPeriod j - positions realPeriod i

set_option maxHeartbeats 1200000 in
theorem wedge_geometry {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ h : Fin (4*N) → Fin k → ℤ × ℤ,
      (∀ l x, |((h l x).1:ℝ)| ≤ C*N ∧ |((h l x).2:ℝ)| ≤ C*N) ∧
      (∀ l x, cubicHeight (unitScale m (h l x)) ≤ (k:ℝ)^((1+η/2)*N:ℝ)) ∧
      (∀ d : Fin (4*N) → O, (∀ l, IsPositionEdge (d l)) →
        Function.Injective (fun x : Fin (4*N) → Fin k =>
          ∑ l, d l * (unitScale m (h l (x l)) : O))) := by
  obtain ⟨D,hD,hr⟩ := wedge_round hm
  obtain ⟨g,hga,_,hgb⟩ := hr (2*D+2)
  have hg : 0 < uLog₁ m g := by linarith
  have hga' : 0 < uLog₁ m g - (2*D+1) := by linarith
  obtain ⟨C,hC,he⟩ := wedge_edge_bounds
  have hC' := zero_lt_one.trans_le hC
  filter_upwards [wedge_step_size (a := uLog₁ m g) hC' hη hr, eventually_gt_atTop 1]
    with k hL hk
  obtain ⟨w,hA,hL,hwb,hwa⟩ := hL
  have hk0 := zero_lt_one.trans hk
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk0
  obtain ⟨d,hδ,hδ'⟩ := uLog₁_dense hm
    (show 1/(2*k:ℝ) < 1/(k:ℝ) from one_div_lt_one_div_of_lt hk' (by linarith))
  have hd : 0 < uLog₁ m d := lt_trans (by positivity) hδ
  refine ⟨1+dirCost k g w d, le_add_of_nonneg_right (by unfold dirCost; positivity),?_⟩
  filter_upwards [eventually_ge_atTop 1, wedge_transverse hD hgb hwb (uLog₂ m d) k,
    wedge_expansion hga' (2*(2*k*C)*(4*(2*C)))] with N hN ht hE
  let v (j : Fin N) (x : Fin k) := wedgeBase g w d N j.val x.val
  let U (i : Fin 4) (j : Fin N) (x : Fin k) := (unitScale m (orient i (v j x)) : O)
  have hv (i r : Fin 4) (j : Fin N) (x : Fin k) (h : i ≠ r) :
      unitLog (wedgeEmb i) (unitScale m (orient r (v j x))) ≤ N*(2*D+1) := by
    rcases wedge_secondary h (v j x) m with h'|h'|h'
    · rw [h', (wedgeBase_eq m g w d N j.val x.val).2]
      exact (abs_le.mp (ht j x)).2
    · rw [h', uLog₃_eq, (wedgeBase_eq m g w d N j.val x.val).1]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [h', uLog₄_eq, (wedgeBase_eq m g w d N j.val x.val).2]
      exact neg_le.mp (abs_le.mp (ht j x)).1
  have hw (i r : Fin 4) (j : Fin N) (x : Fin k) :
      unitLog (wedgeEmb i) (unitScale m (orient r (v j x))) ≤ Real.log k*((1+η/2)*N) := by
    by_cases hir : i = r
    · subst r
      rw [wedge_primary, (wedgeBase_eq m g w d N j.val x.val).1]
      exact wedge_height_log hN hk0 hwa hδ'.le hL j x
    · refine (hv i r j x hir).trans ?_
      have hh : 2*D+1 ≤ (1+η/2)*Real.log k := by linarith
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)]
  let E := Real.exp ((N:ℝ)*uLog₁ m g)
  let R := Real.exp ((N:ℝ)*(2*D+1))
  let A := Real.exp (uLog₁ m w)
  have hn (i r : Fin 4) (j : Fin N) (x : Fin k) :
      ‖wedgeEmb i (U r j x)‖ =
        Real.exp (unitLog (wedgeEmb i) (unitScale m (orient r (v j x)))) :=
    (Real.exp_log (norm_pos_iff.mpr (((unitScale m (orient r (v j x))).isUnit.map
      (wedgeEmb i)).ne_zero))).symm
  have hu₁ (i : Fin 4) (j : Fin N) (x : Fin k) :
      ‖wedgeEmb i (U i j x)‖ = E*A^j.val*Real.exp (x.val*uLog₁ m d) := by
    rw [hn, wedge_primary, (wedgeBase_eq m g w d N j.val x.val).1]
    unfold E A
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  have hu₂ (i r : Fin 4) (j : Fin N) (x : Fin k) (h : i ≠ r) :
      ‖wedgeEmb i (U r j x)‖ ≤ R := by
    unfold R
    rw [hn, Real.exp_le_exp]
    exact hv i r j x h
  let e : Fin 4 × Fin N ≃ Fin (4*N) := finProdFinEquiv
  let f (l : Fin (4*N)) (x : Fin k) := orient (e.symm l).1 (v (e.symm l).2 x)
  refine ⟨f, fun l x => wedgeBase_bound hN g w d (e.symm l).1 (e.symm l).2 x, ?_, ?_⟩
  · intro l x
    rw [Real.rpow_def_of_pos hk', cubicHeight_le]
    exact ⟨hw 0 _ _ x,hw 1 _ _ x,hw 2 _ _ x,hw 3 _ _ x⟩
  intro a ha x y h
  let b (i : Fin 4) (j : Fin N) := a (e (i,j))
  have hb (i r : Fin 4) (j : Fin N) : ‖wedgeEmb i (b r j)‖ ≤ C ∧
      1 ≤ C*‖wedgeEmb i (b r j)‖ := by
    obtain ⟨p,q,hp,hb⟩ := ha (e (r,j))
    unfold b
    rw [hb]
    exact he i p q hp
  have hE' : 2*(2*k*C)*(4*(N:ℝ)*(2*(C*R))) < E := by
    rw [mul_sub, Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] at hE
    exact lt_of_eq_of_lt (by unfold R; ring) hE
  have hi := wedge_no_collision hk0 hδ.le hδ'.le hC' (Real.exp_pos _) hA hE' U hu₁ hu₂ b hb
  have ht (x : Fin (4*N) → Fin k) :
      (∑ l, a l * (unitScale m (f l (x l)) : O)) =
      ∑ i, ∑ j, b i j * U i j (x (e (i,j))) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [b, f, e.symm_apply_apply, U]
  have heq := hi (a₁ := fun i j => x (e (i,j))) (a₂ := fun i j => y (e (i,j)))
    ((ht x).symm.trans (h.trans (ht y)))
  funext l
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
  exact congrFun (congrFun heq i) j

theorem wedge_shift_injective {m k N : ℕ} {h : Fin (4*N) → Fin k → ℤ × ℤ}
    {d : Fin (4*N) → O}
    (hi : Function.Injective (fun x : Fin (4*N) → Fin k =>
      ∑ l, d l * (unitScale m (h l (x l)) : O))) :
    Function.Injective (fun x : Fin (4*N) → Fin k =>
      ∑ l, d l * ((unitScale m (h l (x l)) : O) - 1)) := by
  intro x y hxy
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_left_inj] at hxy
  exact hi hxy

section RealCounts

open NumberField CMGold IsCyclotomicExtension
open scoped ComplexConjugate

private lemma wedge_ext {R : Type*} [CommRing R] {f g : O →+* R}
    (h : f root20 = g root20) : f = g := by
  have he : f.toIntAlgHom = g.toIntAlgHom := periodBasis.algHom_ext
    (by rw [periodBasis_gen]; exact h)
  exact RingHom.ext fun x => DFunLike.congr_fun he x

lemma wedgeEmb_real {x : O} (hx : starO x = x) (i : Fin 4) :
    ((wedgeEmb i x).re : ℂ) = wedgeEmb i x := by
  have hcomm : starO.toRingHom.comp periodRotate = periodRotate.comp starO.toRingHom := by
    apply wedge_ext
    change starO (periodRotate root20) = periodRotate (starO root20)
    rw [periodRotate_root, map_pow, starO_root, map_pow, periodRotate_root,
      ← pow_mul, ← pow_mul, Nat.mul_comm 19 3]
  have hrot (y : O) (hy : starO y = y) : starO (periodRotate y) = periodRotate y := by
    change (starO.toRingHom.comp periodRotate) y = _
    rw [hcomm]
    change periodRotate (starO y) = _
    rw [hy]
  have h (y : O) (hy : starO y = y) : ((embedO y).re : ℂ) = embedO y := by
    have he : embedO (starO y) = conj (embedO y) :=
      starO_at_place (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom y
    rw [hy] at he
    have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  fin_cases i
  · exact h x hx
  · exact h _ (hrot x hx)
  · exact h _ (hrot _ (hrot x hx))

  · exact h _ (hrot _ (hrot _ (hrot x hx)))

lemma wedgeEmb_complete (σ : O →+* ℂ) (hi : Function.Injective σ) {x : O}
    (hx : starO x = x) : ∃ i, σ x = wedgeEmb i x := by
  have hr := primitive.map_of_injective embedO_injective
  have hs := primitive.map_of_injective hi
  obtain ⟨n,hn,hcop,he⟩ := hr.isPrimitiveRoot_iff.mp hs
  have main (i : Fin 4) (h : wedgeEmb i root20 = σ root20) : ∃ j, σ x = wedgeEmb j x :=
    ⟨i,DFunLike.congr_fun (wedge_ext h).symm x⟩
  have aux (i : Fin 4) (h : wedgeEmb i (starO root20) = σ root20) : ∃ j, σ x = wedgeEmb j x := by
    have hm : (wedgeEmb i).comp starO.toRingHom = σ := wedge_ext h
    refine ⟨i,?_⟩
    rw [←hm]
    change wedgeEmb i (starO x) = _
    rw [hx]
  have h1 : wedgeEmb 1 root20 = embedO root20 ^ 3 := by
    change embedO (periodRotate root20) = _
    rw [periodRotate_root,map_pow]
  have h2 : wedgeEmb 2 root20 = embedO root20 ^ 9 := by
    change embedO (periodRotate (periodRotate root20)) = _
    rw [periodRotate_root,map_pow,periodRotate_root,map_pow,map_pow,← pow_mul]
  have h3 : wedgeEmb 3 root20 = embedO root20 ^ 7 := by
    change embedO (periodRotate (periodRotate (periodRotate root20))) = _
    simp only [periodRotate_root, map_pow, ← pow_mul]
    rw [show (3:ℕ)*3*3 = 20 + 7 by rfl, pow_add, hr.pow_eq_one, one_mul]
  interval_cases n <;> try exact absurd hcop (by decide)
  · exact main 0 ((pow_one (embedO root20)).symm.trans he)
  · exact main 1 (h1.trans he)
  · exact main 3 (h3.trans he)
  · exact main 2 (h2.trans he)
  · apply aux 2
    rw [starO_root, map_pow, h2, ← pow_mul, ← he]
    rw [show (9:ℕ)*19 = 20*8+11 by decide, pow_add, pow_mul, hr.pow_eq_one, one_pow, one_mul]
  · apply aux 3
    rw [starO_root, map_pow, h3, ← pow_mul, ← he]
    rw [show (7:ℕ)*19 = 20*6+13 by decide, pow_add, pow_mul, hr.pow_eq_one, one_pow, one_mul]
  · apply aux 1
    rw [starO_root, map_pow, h1, ← pow_mul, ← he]
    rw [show (3:ℕ)*19 = 20*2+17 by decide, pow_add, pow_mul, hr.pow_eq_one, one_pow, one_mul]
  · apply aux 0
    rw [starO_root, map_pow]
    exact he

lemma wedge_shift_real {m : ℕ} {ι : Type*} [Fintype ι]
    (h : ι → ℤ × ℤ) {d : ι → O} (hd : ∀ l, IsPositionEdge (d l)) :
    starO (∑ l, d l * ((unitScale m (h l) : O) - 1)) =
      ∑ l, d l * ((unitScale m (h l) : O) - 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨i,j,_,he⟩ := hd l
  rw [he,map_mul,map_sub,map_sub,map_one,starO_position,starO_position,starO_unitScale]

def wedgeCell (x : O) (i : Fin 4) : ℤ := ⌊(wedgeEmb i x).re⌋

lemma wedgeCell_injective {x y : O} (hx : starO x = x) (hy : starO y = y)
    (h : wedgeCell x = wedgeCell y) : x = y := by
  have hi (i : Fin 4) : ‖wedgeEmb i (x-y)‖ < 1 := by
    have he : ⌊(wedgeEmb i x).re⌋ = ⌊(wedgeEmb i y).re⌋ := congrFun h i
    have h1 := Int.floor_le (wedgeEmb i x).re
    have h2 := Int.lt_floor_add_one (wedgeEmb i x).re
    rw [he] at h1 h2
    rw [map_sub, ← wedgeEmb_real hx, ← wedgeEmb_real hy, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one (wedgeEmb i y).re],
      by linarith [Int.floor_le (wedgeEmb i y).re]⟩
  have harch : ‖emb (x-y)‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro v
    let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    have hσ : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
    obtain ⟨i,hi'⟩ := wedgeEmb_complete σ hσ (x := x-y) (by rw [map_sub,hx,hy])
    change ‖σ (x-y)‖ < 1
    rw [hi']
    exact hi i
  by_contra hne
  have hn : 1 ≤ nrm (x-y) := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr (sub_ne_zero.mpr hne))
  have hd : 0 < deg K := by rw [deg_eq,cone_degree]; decide
  exact (not_le.mpr (pow_lt_one₀ (norm_nonneg _) harch hd.ne'))
    ((Nat.one_le_cast.mpr hn).trans (nrm_le_norm_emb _))

theorem wedge_real_card (S : Finset O) {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ x ∈ S, starO x = x)
    (hh : ∀ x ∈ S, ∀ i, ‖wedgeEmb i x‖ ≤ R) :
    (S.card:ℝ) ≤ (5*R)^4 := by
  let s := Finset.Icc (-⌈R⌉) ⌈R⌉
  have h : S.card ≤ s.card^4 := by
    rw [← Fintype.card_piFinset_const]
    refine Finset.card_le_card_of_injOn wedgeCell ?_ ?_
    · intro x hx
      apply Fintype.mem_piFinset.mpr
      intro i
      have hr := (Complex.abs_re_le_norm (wedgeEmb i x)).trans (hh x hx i)
      obtain ⟨h1,h2⟩ := abs_le.mp hr
      apply Finset.mem_Icc.mpr
      constructor
      · apply Int.le_floor.mpr
        rw [Int.cast_neg]
        exact (neg_le_neg (Int.le_ceil R)).trans h1
      · exact (Int.cast_le (R := ℝ)).mp
          ((Int.floor_le _).trans (h2.trans (Int.le_ceil R)))
    · intro x hx y hy heq
      exact wedgeCell_injective (hs x hx) (hs y hy) heq
  have hr : (s.card:ℝ) ≤ 5*R := by
    have h₁ : 1 ≤ ⌈R⌉ := by exact_mod_cast hR.trans (Int.le_ceil R)
    have hs' : (s.card:ℤ) = ⌈R⌉ + 1 - (-⌈R⌉) := Int.card_Icc_of_le _ _ (by omega)
    have hc : (s.card:ℝ) = (⌈R⌉:ℝ) + 1 - (-(⌈R⌉:ℝ)) := by exact_mod_cast hs'
    linarith [Int.ceil_lt_add_one R]
  exact (show (S.card:ℝ) ≤ (s.card:ℝ)^4 by exact_mod_cast h).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)

end RealCounts

open NumberField CMGold

def WedgeSupport (m k N : ℕ) (η : ℝ) (w : O) : Prop :=
  ∃ (d : Fin (4*N) → O) (h : Fin (4*N) → ℤ × ℤ),
    (∀ l, d l = 0 ∨ IsPositionEdge (d l)) ∧
    (∀ l, cubicHeight (unitScale m (h l)) ≤ (k:ℝ)^((1+η/2)*N:ℝ)) ∧
    w = ∑ l, d l * ((unitScale m (h l):O) - 1)

def WedgeDifference (m k N : ℕ) (η : ℝ) (x : O) : Prop :=
  ∃ w w', WedgeSupport m k N η w ∧ WedgeSupport m k N η w' ∧ x = w - w'

variable {m k N : ℕ} {η : ℝ} {x w : O}

lemma WedgeSupport.real (hw : WedgeSupport m k N η w) : starO w = w := by
  obtain ⟨d,h,hd,_,rfl⟩ := hw
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases hd l with he|⟨i,j,_,he⟩
  · rw [he,zero_mul,map_zero]
  · rw [he,map_mul,map_sub,map_sub,map_one,starO_position,starO_position,starO_unitScale]

lemma WedgeDifference.real (hx : WedgeDifference m k N η x) : starO x = x := by
  obtain ⟨w,v,hw,hv,rfl⟩ := hx
  rw [map_sub,hw.real,hv.real]

lemma wedgeEmb_le_cubicHeight (u : Oˣ) (i : Fin 4) :
    ‖wedgeEmb i (u:O)‖ ≤ cubicHeight u := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

lemma unitScale_emb_le_cubicHeight (m : ℕ) (g : ℤ × ℤ) (v : InfinitePlace K) :
    ‖emb (unitScale m g : O) v‖ ≤ cubicHeight (unitScale m g) := by
  let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
  have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
  obtain ⟨i,he⟩ := wedgeEmb_complete σ hi (starO_unitScale m g)
  change ‖σ (unitScale m g : O)‖ ≤ _
  rw [he]
  exact wedgeEmb_le_cubicHeight _ _

private lemma wedge_support_estimate {C : ℝ} (hc : 1 ≤ C)
    (he : ∀ i : Fin 4, ∀ x y : Fin 4, x ≠ y →
      ‖wedgeEmb i (positions realPeriod y - positions realPeriod x)‖ ≤ C ∧
      1 ≤ C*‖wedgeEmb i (positions realPeriod y - positions realPeriod x)‖)
    (hk : 1 < k) (hη : 0 < η) (hw : WedgeSupport m k N η w) (i : Fin 4) :
    ‖wedgeEmb i w‖ ≤ 8*C*N*(k:ℝ)^((1+η/2)*N:ℝ) := by
  obtain ⟨d,h,hd,hh,rfl⟩ := hw
  let R := (k:ℝ)^((1+η/2)*N:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (Nat.one_le_cast.mpr hk.le) (by positivity)
  rw [map_sum]
  calc
    _ ≤ ∑ _ : Fin (4*N), C*(2*R) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      have h1 : ‖wedgeEmb i (d l)‖ ≤ C := by
        rcases hd l with h|⟨a,b,hab,h⟩
        · rw [h,map_zero,norm_zero]; linarith
        · rw [h]; exact (he i a b hab).1
      rw [map_mul,norm_mul,map_sub,map_one]
      apply mul_le_mul h1 _ (norm_nonneg _) (by linarith)
      apply (norm_sub_le _ _).trans
      have h2 := (wedgeEmb_le_cubicHeight _ i).trans (hh l)
      rw [norm_one,two_mul]
      exact add_le_add h2 hR
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      unfold R
      ring

private lemma wedge_difference_small (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ ((k:ℝ)^((1+η)*N:ℝ))/5 ∧ ∀ m : ℕ, ∀ x : O,
      WedgeDifference m k N η x → ∀ i, ‖wedgeEmb i x‖ < (k:ℝ)^((1+η)*N:ℝ)/5 := by
  obtain ⟨C,hc,he⟩ := wedge_edge_bounds
  have hk1 : (1:ℝ) < k := by exact_mod_cast hk
  have hk' := zero_lt_one.trans hk1
  have ha : 0 < Real.log k*(η/2) := mul_pos (Real.log_pos hk1) (by positivity)
  filter_upwards [eventually_ge_atTop 1, wedge_expansion ha (80*C)] with N hN hE
  let R := (k:ℝ)^((1+η/2)*N:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hk1.le (by positivity)
  have hh : 16*C*N*R < (k:ℝ)^((1+η)*N:ℝ)/5 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<5),
      show (1+η)*(N:ℝ) = η/2*N + (1+η/2)*N by ring, Real.rpow_add hk',
      Real.rpow_def_of_pos hk']
    have hm := mul_lt_mul_of_pos_right hE (zero_lt_one.trans_le hR)
    rw [show N*(Real.log k * (η/2)) = Real.log k*(η/2*N) by ring] at hm
    exact lt_of_eq_of_lt (by ring : 16*C*N*R*5 = 80*C*N*R) hm
  constructor
  · have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    exact (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 16*C by linarith) hn) hR).trans hh.le
  intro m x hx i
  obtain ⟨w,v,hw,hv,rfl⟩ := hx
  rw [map_sub]
  apply (norm_sub_le _ _).trans_lt
  have hw' := wedge_support_estimate hc he hk hη hw i
  have hv' := wedge_support_estimate hc he hk hη hv i
  unfold R at hh
  linarith

theorem wedge_difference_card (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset O, (∀ x ∈ S, WedgeDifference m k N η x) →
      (S.card:ℝ) ≤ (k:ℝ)^(4*(1+η)*N:ℝ) := by
  filter_upwards [wedge_difference_small hk hη] with N h
  intro m S hS
  refine (wedge_real_card S h.1 (fun x hx => (hS x hx).real)
    (fun x hx i => (h.2 m x (hS x hx) i).le)).trans_eq ?_
  rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0),
    show (4:ℝ)*(1+η)*N = (1+η)*N*4 by ring,
    Real.rpow_mul (Nat.cast_nonneg k) ((1+η)*N) 4, Real.rpow_ofNat]

theorem wedge_difference_bounds (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ x : O, WedgeDifference m k N η x →
      (∀ v : InfinitePlace K, ‖emb x v‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm x:ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ) := by
  filter_upwards [wedge_difference_small hk hη] with N h
  intro m x hx
  have he (v : InfinitePlace K) : ‖emb x v‖ < (k:ℝ)^((1+η)*N:ℝ) := by
    let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
    obtain ⟨i,hi'⟩ := wedgeEmb_complete σ hi hx.real
    change ‖σ x‖ < _
    rw [hi']
    exact (h.2 m x hx i).trans (by linarith [h.1])
  refine ⟨he,(nrm_le_norm_emb x).trans_lt ?_⟩
  have hh : 0 < (k:ℝ)^((1+η)*N:ℝ) := lt_of_lt_of_le zero_lt_one (by linarith [h.1])
  rw [deg_eq, cone_degree, show (8:ℝ)*(1+η)*N = (1+η)*N*8 by ring,
    Real.rpow_mul (Nat.cast_nonneg k) ((1+η)*N) 8, Real.rpow_ofNat]
  exact pow_lt_pow_left₀ ((pi_norm_lt_iff hh).mpr he) (norm_nonneg _) (by decide)

end Twenty
end
end

open Seven (fiberFourier)

-- WedgeGrid
section
open NumberField CMGold Filter
open scoped Classical BigOperators
namespace Twenty
noncomputable section

variable {m k N : ℕ} {η C : ℝ}

lemma WedgeSupport.lattice {w : O} (hw : WedgeSupport m k N η w)
    {R : Type*} [CommRing R] (φ : O →+* R) (z : O) (g : ℤ × ℤ) :
    z * (unitScale m g : O) * w ∈ coneLattice (frozenLevel m) z φ := by
  obtain ⟨d,h,hd,_,rfl⟩ := hw
  rw [Finset.mul_sum]
  apply AddSubgroup.sum_mem
  intro l _
  rcases hd l with h₀|⟨i,j,_,he⟩
  · simp [h₀]
  have hmem (b : ℤ × ℤ) :
      displacement z (positions realPeriod) i j (unitScale m b : O) ∈
        coneLattice (frozenLevel m) z φ :=
    coneLattice_displacement φ _ starO_position (starO_unitScale _ _)
      ((coneE_mem _ _).mp (unitScale_frozen m b)).2 i j
  have ht := (coneLattice (frozenLevel m) z φ).sub_mem (hmem (g+h l)) (hmem g)
  rw [unitScale_mul, Units.val_mul] at ht
  rw [he]
  convert ht using 1
  unfold displacement
  ring

abbrev WedgeCoords (N k : ℕ) := Fin (4*N) → Fin k → ℤ × ℤ
def wedgeUnits (m : ℕ) (h : WedgeCoords N k) (l : Fin (4*N)) (x : Fin k) :=
  (unitScale m (h l x) : O)
def wedgePoints (m : ℕ) (h : WedgeCoords N k) :=
  wedgeLabel (positions realPeriod) (wedgeUnits m h)

lemma wedge_points_injective {h : WedgeCoords N k}
    (hi : ∀ d : Fin (4*N) → O, (∀ l, IsPositionEdge (d l)) →
      Function.Injective (fun x : Fin (4*N) → Fin k =>
        ∑ l, d l * (unitScale m (h l (x l)) : O))) :
    WedgeInj (wedgePoints m h) := by
  intro d hd
  exact wedge_shift_injective (hi (fun l =>
    positions realPeriod (d l).2 - positions realPeriod (d l).1)
    (fun l => ⟨_,_,hd l,rfl⟩))

variable [NeZero k]

lemma wedge_points_support {h : WedgeCoords N k}
    (hh : ∀ l x, cubicHeight (unitScale m (h l x)) ≤ (k:ℝ)^((1+η/2)*N:ℝ))
    (d : WedgeMode (Fin (4*N))) (w : O) (hw : w ∈ wedgeWords (wedgePoints m h) d) :
    WedgeSupport m k N η w := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun l => positions realPeriod (wedgeEdge d l).2 -
      positions realPeriod (wedgeEdge d l).1,
    fun l => h l (x l), fun l => Or.inr ⟨(wedgeEdge d l).1,
      (wedgeEdge d l).2,?_,rfl⟩, fun l => hh _ _,rfl⟩
  unfold wedgeEdge
  split
  · assumption
  · decide

structure WedgeGrid (m k N : ℕ) [NeZero k] (η C : ℝ) where
  h : WedgeCoords N k
  V : Finset O
  U : Finset O
  coord : ∀ l x, |((h l x).1:ℝ)| ≤ C*N ∧ |((h l x).2:ℝ)| ≤ C*N
  height : ∀ l x, cubicHeight (unitScale m (h l x)) ≤ (k:ℝ)^((1+η/2)*N:ℝ)
  inj : WedgeInj (wedgePoints m h)
  rows : V.card = k^(4*N)
  cols : (U.card:ℝ) ≤ (k:ℝ)^(4*(1+η)*N:ℝ)
  support : ∀ v ∈ V, WedgeSupport m k N η v
  diff : ∀ v ∈ U, WedgeDifference m k N η v
  domain : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeWords (wedgePoints m h) d, v - w ∈ U
  radius : ∀ v, WedgeDifference m k N η v →
    (∀ σ : InfinitePlace K, ‖emb v σ‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm v:ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ)
theorem wedge_grid (hm : 0 < m) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ [_i : NeZero k], ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, Nonempty (WedgeGrid m k N η C) := by
  filter_upwards [wedge_geometry hm hη, eventually_gt_atTop 1] with k hg hk inst
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hg, wedge_difference_card hk hη, wedge_difference_bounds hk hη]
    with N hh hcard hb
  obtain ⟨h,hco,hht,hi⟩ := hh
  have hinj := wedge_points_injective hi
  let W := wedgeWords (wedgePoints m h)
  let d₀ : WedgeMode (Fin (4*N)) := fun _ => (0,1)
  let V := W d₀
  let U := V.biUnion fun v => Finset.univ.biUnion fun d => (W d).image (v - ·)
  have hs : ∀ v ∈ V, WedgeSupport m k N η v := wedge_points_support hht d₀
  have hd : ∀ u ∈ U, WedgeDifference m k N η u := by
    intro u hu
    obtain ⟨v,hv,hz⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨d,_,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨v,w,hs _ hv,wedge_points_support hht d _ hw,rfl⟩
  refine ⟨⟨h,V,U,hco,hht,hinj,?_,hcard m _ hd,hs,hd,?_,hb m⟩⟩
  · change (wedgeWords _ d₀).card = _
    rw [wedge_card hinj]
    simp [d₀, wedgeHits]
  · intro v hv d w hw
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩⟩

namespace WedgeGrid
variable (G : WedgeGrid m k N η C)

theorem pair_radius (u : O) (hu : u ∈ G.V) (v : O) (hv : v ∈ G.V) :
    (∀ σ : InfinitePlace K, ‖emb (u-v) σ‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm (u-v):ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ) :=
  G.radius _ ⟨u,v,G.support _ hu,G.support _ hv,rfl⟩

theorem lattice {R : Type*} [CommRing R] (φ : O →+* R) (z : O) (g : ℤ × ℤ)
    (v : O) (hv : v ∈ G.V) :
    z * (unitScale m g : O) * v ∈ coneLattice (frozenLevel m) z φ :=
  (G.support _ hv).lattice φ z g

theorem col_lattice {R : Type*} [CommRing R] (φ : O →+* R) (z : O) (g : ℤ × ℤ)
    (v : O) (hv : v ∈ G.U) :
    z * (unitScale m g : O) * v ∈ coneLattice (frozenLevel m) z φ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := G.diff _ hv
  rw [mul_sub]
  exact AddSubgroup.sub_mem _ (ha.lattice φ z g) (hb.lattice φ z g)

abbrev Column := WedgeMode (Fin (4*N)) × G.U

def E (a : ℝ) : G.V → G.Column → ℝ :=
  wedgeBasis G.V G.U (wedgeKeep (wedgePoints m G.h) a)

theorem E_nonneg (a : ℝ) (v : G.V) (p : G.Column) : 0 ≤ G.E a v p :=
  wedgeBasis_nonneg _ _ _

theorem row_bound (a : ℝ) (v : G.V) :
    ∑ p, G.E a v p ^ 2 ≤ (G.V.card:ℝ)^(-a) := by
  rw [G.rows, Nat.cast_pow]
  have hh := wedge_row_bound (U := G.U) G.inj a v
  rw [Fintype.card_fin] at hh
  unfold E
  convert hh using 1
  congr! 14

theorem contract (a : ℝ) (h : G.Column → ℂ) :
    ∑ v, ‖∑ p, (G.E a v p : ℂ) * h p‖ ^ 2 ≤ ∑ p, ‖h p‖ ^ 2 :=
  wedgeBasis_contract _ _

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def localCost (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (ξ : AddChar Γ ℂ) : ℝ :=
  cost6 (fun i j => 𝔼 l, wedgeLayer π z (unitScale m g : O) (positions realPeriod)
    (wedgeUnits m G.h) ξ l i j)

theorem factor [NeZero N] (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 → t ≤ G.localCost π z g ξ) :
    ∃ H : Γ → G.Column → ℂ,
      (∀ y, ∀ v : G.V, f (y + π (z * (unitScale m g : O) * v.val)) =
        ∑ p, (G.E (t-5*γ) v p : ℂ) * H y p) ∧
      (∑ y, ∑ p, ‖H y p‖ ^ 2) ≤
        (36/γ^2)^(4*N) * G.U.card * (∑ y, ‖f y‖ ^ 2) := by
  have hh := wedge_actual (u := wedgeUnits m G.h) π z (unitScale m g : O)
    (positions realPeriod) G.inj hγ hγ' G.domain f hf
  rw [Fintype.card_fin] at hh
  unfold E
  convert hh using 1
  congr! 14

end WedgeGrid

private lemma wedge_sum_diff {α : Type*} (f : α → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    {K I : Finset α} (h : K ⊆ I) :
    ‖(∑ i ∈ I, f i) - ∑ i ∈ K, f i‖ ≤ (I.card : ℝ) - K.card := by
  rw [← Finset.sum_sdiff_eq_sub h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset h,
    Nat.cast_sub (Finset.card_le_card h)]

private lemma wedge_inner {H B : ℕ} (h : ℤ × ℤ)
    (h₁ : |h.1| ≤ (B:ℤ)) (h₂ : |h.2| ≤ (B:ℤ)) :
    ∃ K : Finset (ℤ × ℤ), K ⊆ unitIndices H ∧ K ⊆ (unitIndices H).image (· + h) ∧
      ((unitIndices H).card:ℝ) - K.card ≤ 4 * B * ((H:ℝ) + 1) := by
  rw [abs_le] at h₁ h₂
  by_cases hr : 2*B ≤ H
  · let a := ((B:ℤ),(B:ℤ))
    refine ⟨(unitIndices (H-2*B)).image (· + a), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [mem_unitIndices] at hy ⊢
      simp only [Prod.fst_add, Prod.snd_add, a]
      omega
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨y+a-h,?_,sub_add_cancel _ _⟩
      rw [mem_unitIndices] at hy ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, a]
      omega
    rw [Finset.card_image_of_injective _ (add_left_injective a), unitIndices_card,
      unitIndices_card]
    push_cast [Nat.cast_sub hr]
    nlinarith [sq_nonneg (B:ℝ)]
  · refine ⟨∅,Finset.empty_subset _,Finset.empty_subset _,?_⟩
    have hr' : (H:ℝ) + 1 ≤ 2 * B := by exact_mod_cast (by omega : H+1 ≤ 2*B)
    rw [unitIndices_card, Finset.card_empty, Nat.cast_zero, sub_zero, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem unitIndices_shift {H : ℕ} (h : ℤ × ℤ) {r : ℝ}
    (h₁ : |(h.1:ℝ)| ≤ r) (h₂ : |(h.2:ℝ)| ≤ r)
    (f : ℤ × ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(𝔼 i ∈ unitIndices H, f i) - 𝔼 i ∈ unitIndices H, f (i+h)‖ ≤
      8*r/((H:ℝ)+1) := by
  let B := max h.1.natAbs h.2.natAbs
  have hr : (B:ℝ) ≤ r := by
    simp only [B, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact max_le h₁ h₂
  obtain ⟨S,hI,hJ,hs⟩ := wedge_inner (H := H) (B := B) h
    (by rw [← Int.natCast_natAbs]; unfold B; omega) (by rw [← Int.natCast_natAbs]; unfold B; omega)
  have hu := norm_sub_le_norm_sub_add_norm_sub
    (∑ i ∈ unitIndices H, f i) (∑ i ∈ S, f i)
    (∑ i ∈ (unitIndices H).image (· + h), f i)
  rw [norm_sub_rev (∑ i ∈ S, f i)] at hu
  have hv := hu.trans (add_le_add (wedge_sum_diff f hf hI) (wedge_sum_diff f hf hJ))
  have hi : Function.Injective (· + h) := fun _ _ => add_right_cancel
  rw [Finset.sum_image hi.injOn, Finset.card_image_of_injective _ hi] at hv
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← sub_div,
    norm_div, Complex.norm_natCast, unitIndices_card, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [sq, ← mul_assoc (8*r)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (H:ℝ)+1 by positivity)]

section Shift
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

private lemma wedge_avg_norm {A : Type*} [Fintype A] [Nonempty A]
    (z : ℂ) (f : A → ℂ) (r : ℝ) (hr : ∀ i, ‖z - f i‖ ≤ r) :
    ‖z - 𝔼 i, f i‖ ≤ r := by
  have he : z - (𝔼 i, f i) = (𝔼 i, (z - f i)) := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
  rw [he]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => hr i)

namespace WedgeGrid

variable [NeZero N] (G : WedgeGrid m k N η C)

theorem shift (hm : 0 < m) (ht : 1 ≤ C) (T : ℕ)
    (π : O →+ Γ) (z : O) (ξ : AddChar Γ ℂ) :
    cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) ξ) ≤
      (𝔼 g ∈ unitSquare m T, G.localCost π z g ξ) + 40 * (C*N) / (unitRadius m T + (1:ℝ)) := by
  have hc : 0 < C := zero_lt_one.trans_le ht
  let A (g : ℤ × ℤ) : SixArray := fun i j =>
    𝔼 l, wedgeLayer π z (unitScale m g : O) (positions realPeriod) (wedgeUnits m G.h) ξ l i j
  let B := edgeSymbol π z (positions realPeriod) (unitPool m T) ξ
  have hb (i j : Fin 4) (_ : i ≠ j) :
      ‖B i j - 𝔼 g ∈ unitSquare m T, A g i j‖ ≤ 8 * (C*N) / (unitRadius m T + (1:ℝ)) := by
    let F (g : ℤ × ℤ) :=
      ξ (π (displacement z (positions realPeriod) i j (unitScale m g : O)))
    have he : B i j = 𝔼 g ∈ unitSquare m T, F g := by
      have hi : Function.Injective (fun g => (unitScale m g : O)) :=
        fun _ _ h => unitScale_injective hm (Units.ext h)
      unfold B edgeSymbol unitPool F
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
        Finset.sum_image hi.injOn, Finset.card_image_of_injective _ hi]
    rw [he]
    unfold A
    rw [Finset.expect_comm]
    refine wedge_avg_norm _ _ _ fun l => ?_
    unfold wedgeLayer
    rw [Finset.expect_comm]
    refine wedge_avg_norm _ _ _ fun x => ?_
    have ha := unitIndices_shift (H := unitRadius m T) (G.h l x)
      (G.coord l x).1 (G.coord l x).2 F (fun i => (ξ.norm_apply _).le)
    simp only [F, unitScale_mul, Units.val_mul] at ha
    exact ha
  have he := cost6_sub_le B (fun i j => 𝔼 g ∈ unitSquare m T, A g i j) (by positivity) hb
  have he' := cost6_avg (unitSquare m T) A
  change cost6 B ≤ (𝔼 g ∈ unitSquare m T, cost6 (A g)) + _
  rw [mul_div_assoc', ← mul_assoc (5:ℝ), show (5:ℝ)*8=40 by norm_num] at he
  linarith only [he,he']

end WedgeGrid
end Shift

namespace WedgeGrid
variable (G : WedgeGrid m k N η C)

theorem scale_energy {γ : ℝ} (hk : 36/γ^2 ≤ (k:ℝ)^η) :
    (36/γ^2)^(4*N) * (G.U.card:ℝ) ≤ (G.V.card:ℝ)^(1+2*η) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hk (4*N))
    G.cols (by positivity) (by positivity)).trans_eq ?_
  rw [G.rows, Nat.cast_pow, ← Real.rpow_mul_natCast hk'.le,
    ← Real.rpow_natCast_mul hk'.le, ← Real.rpow_add hk']
  congr 1
  push_cast
  ring

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

theorem localCost_bounds [NeZero N] (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (ξ : AddChar Γ ℂ) : 0 ≤ G.localCost π z g ξ ∧ G.localCost π z g ξ ≤ 1 := by
  refine ⟨cost6_nonneg _, (cost6_avg Finset.univ (wedgeLayer π z (unitScale m g : O)
    (positions realPeriod) (wedgeUnits m G.h) ξ)).trans ?_⟩
  exact Finset.expect_le Finset.univ_nonempty fun l _ => wedge_layer_gram _ _ _ _ _ _ l

end WedgeGrid

end
end Twenty
end

-- WedgeOperator
section
open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
namespace Twenty
noncomputable section
namespace WedgeGrid
open WedgeWalk

variable {m k N : ℕ} [NeZero k] {η C : ℝ} (G : WedgeGrid m k N η C)

lemma rows_pos : 0 < G.V.card := by
  rw [G.rows]
  exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _

lemma row_nonempty : Nonempty G.V := by
  obtain ⟨v,hv⟩ := card_pos.mp G.rows_pos
  exact ⟨v,hv⟩

lemma column_nonempty : Nonempty G.Column := by
  let d : WedgeMode (Fin (4*N)) := fun _ => (0,1)
  obtain ⟨v,hv⟩ := card_pos.mp G.rows_pos
  have hw : 0 < (wedgeWords (wedgePoints m G.h) d).card := by
    rw [wedge_card G.inj]
    exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _
  obtain ⟨w,hw⟩ := card_pos.mp hw
  exact ⟨d,v-w,G.domain _ hv d w hw⟩

def mat (a : ℝ) : Matrix G.V G.Column ℂ := Matrix.of fun v p => (G.E a v p : ℂ)

lemma mat_contract (a : ℝ) : ‖G.mat a‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact G.contract a (fun p => x p)

def kernel (a : ℝ) (ha : 0 ≤ a) : WalkKernel G.V where
  K v w := ∑ p, G.E a v p * G.E a w p
  r := (G.V.card:ℝ)^(-a)
  pos := Real.rpow_pos_of_pos (Nat.cast_pos.mpr G.rows_pos) _
  small := Real.rpow_le_one_of_one_le_of_nonpos
    (Nat.one_le_cast.mpr G.rows_pos) (neg_nonpos.mpr ha)
  nn v w := sum_nonneg fun p _ => mul_nonneg (G.E_nonneg _ _ _) (G.E_nonneg _ _ _)
  sym v w := sum_congr rfl fun p _ => mul_comm _ _
  cap v w := by
    have h : (∑ p, G.E a v p * G.E a w p) ^ 2 ≤
        ((G.V.card:ℝ)^(-a)) ^ 2 := by
      refine (sum_mul_sq_le_sq_mul_sq univ (G.E a v) (G.E a w)).trans ?_
      rw [sq]
      exact mul_le_mul (G.row_bound _ _) (G.row_bound _ _)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact le_of_sq_le_sq h (by positivity)
  row v := by
    let c := Real.sqrt (Fintype.card (WedgeMode (Fin (4*N))))
    have hc : 0 < c := by unfold c; positivity
    have hr : ∑ p, G.E a v p ≤ c := wedgeBasis_row _ _
    have hs (p : G.Column) : ∑ w, G.E a w p ≤ c⁻¹ := wedgeBasis_col _ _
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine (sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (hs p) (G.E_nonneg a v p)).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hc.le)).trans_eq
      (mul_inv_cancel₀ hc.ne')

lemma gram_eq (a : ℝ) (ha : 0 ≤ a) :
    G.mat a * (G.mat a)ᴴ = km (G.kernel a ha) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,mat,km,kernel,Matrix.of_apply,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]

def radiusCost (a : ℝ) := (G.V.card:ℝ)^(-a)

theorem radius_anti {a b : ℝ} (hab : a ≤ b) : G.radiusCost b ≤ G.radiusCost a :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr G.rows_pos) (neg_le_neg hab)

variable {Ω : Type*} {s : ℕ} [NeZero s] {δ M ε B a b : ℝ}

theorem direct_bound (ha : 0 ≤ a) (hab : a ≤ b)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → G.V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hm : ∀ f : Slot s → G.V, regular false f → models false S β X Y f ≤ M)
    (he' : ∀ f : Slot s → G.V, ¬regular false f → models false S β X Y f ≤ ε)
    (hd : 0 ≤ δ) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat a) (G.mat b) (X x)‖), β x) * δ^(2*s) ≤
      M * (costFactor s * (G.V.card * G.radiusCost b * G.radiusCost a ^ s)) +
      ε * (G.V.card * G.radiusCost b) := by
  let : Nonempty G.V := G.row_nonempty
  let : Nonempty G.Column := G.column_nonempty
  have h := direct_tail (I := G.kernel a ha) (J := G.kernel b (ha.trans hab))
    (G.radius_anti hab) (G.gram_eq a ha) (G.gram_eq b (ha.trans hab)) S β X Y hb hM he hm he' hd
  rw [Fintype.card_coe] at h
  exact h

theorem centered_bound (ha : 0 ≤ a) (hab : a ≤ b)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → G.V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hM : 0 ≤ M) (he : 0 ≤ ε) (hB : 0 ≤ B) (hY : ∀ x ∈ S, ∀ v, |Y x v| ≤ B)
    (hm : ∀ f : Slot (2*s) → G.V, regular true f → models true S β X Y f ≤ M)
    (he' : ∀ f : Slot (2*s) → G.V, ¬regular true f → models true S β X Y f ≤ ε)
    (hd : 0 ≤ δ) (hd' : G.radiusCost a * B ≤ δ^2) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat a) (G.mat b) (X x)‖), β x) *
      (δ^2 - G.radiusCost a * B)^(2*s) ≤
      M * (costFactor (2*s) * (G.V.card * G.radiusCost b * (G.radiusCost a * G.radiusCost b)^s)) +
      ε * (G.V.card * G.radiusCost b) := by
  let : Nonempty G.V := G.row_nonempty
  let : Nonempty G.Column := G.column_nonempty
  have h := square_tail (I := G.kernel a ha) (J := G.kernel b (ha.trans hab))
    (G.radius_anti hab) (G.gram_eq a ha) (G.gram_eq b (ha.trans hab)) (G.mat_contract b)
    S β X Y hb hM he hB hY hm he' hd hd'
  rw [Fintype.card_coe] at h
  exact h

theorem patch_bound (X : G.V → ℝ) (h g : G.Column → ℂ)
    (hδ : ‖patchOp (G.mat a) (G.mat b) X‖ ≤ δ) :
    ‖∑ v, star ((G.mat a *ᵥ h) v) * ((X v:ℂ) * (G.mat b *ᵥ g) v)‖ ≤
      δ / 2 * ((∑ p, ‖h p‖^2) + ∑ p, ‖g p‖^2) := by
  let P := patchOp (G.mat a) (G.mat b) X
  let H : EuclideanSpace ℂ G.Column := (EuclideanSpace.equiv _ _).symm h
  let F : EuclideanSpace ℂ G.Column := (EuclideanSpace.equiv _ _).symm g
  let Z : EuclideanSpace ℂ G.Column := (EuclideanSpace.equiv _ _).symm (P *ᵥ g)
  have hZ : ‖Z‖ ≤ δ * ‖F‖ := (P.l2_opNorm_mulVec F).trans
    (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hpair : inner ℂ H Z =
      ∑ v, star ((G.mat a *ᵥ h) v) * ((X v:ℂ) * (G.mat b *ᵥ g) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star h ⬝ᵥ (P *ᵥ g) = _
    rw [show P = (G.mat a)ᴴ * diagX X * G.mat b from rfl,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
    simp only [diagX,dotProduct,Pi.star_apply,Matrix.mulVec_diagonal]
  rw [← hpair]
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hZ (norm_nonneg H)).trans ?_)
  have hd : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hh : ‖H‖^2 = ∑ p, ‖h p‖^2 := H.norm_sq_eq
  have hg : ‖F‖^2 = ∑ p, ‖g p‖^2 := F.norm_sq_eq
  rw [← hh, ← hg]
  nlinarith [mul_nonneg hd (sq_nonneg (‖H‖ - ‖F‖))]

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {γ : ℝ}

def axis (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (v : G.V) : Γ :=
  π (z * (unitScale m g : O) * (v : O))

theorem good_sum [NeZero N] (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (P Q : Γ → ℂ) (hP : ∀ ξ, fiberFourier P ξ ≠ 0 → a ≤ G.localCost π z g ξ)
    (hQ : ∀ ξ, fiberFourier Q ξ ≠ 0 → b ≤ G.localCost π z g ξ)
    (X : Γ → G.V → ℝ) (S : Finset Γ) (hd : 0 ≤ δ)
    (hδ : ∀ x ∈ S,
      ‖patchOp (G.mat (a-5*γ)) (G.mat (b-5*γ)) (X x)‖ ≤ δ) :
    ‖∑ x ∈ S, ∑ v, star (P (x + G.axis π z g v)) *
       ((X x v : ℂ) * Q (x + G.axis π z g v))‖ ≤
      δ / 2 * ((G.V.card:ℝ)^(1+2*η) * ((∑ x, ‖P x‖^2) + ∑ x, ‖Q x‖^2)) := by
  obtain ⟨F,hF,heF⟩ := G.factor π z g hγ hγ' P hP
  obtain ⟨H,hH,heH⟩ := G.factor π z g hγ hγ' Q hQ
  have hp (x : Γ) (v : G.V) :
      P (x + G.axis π z g v) = (G.mat (a-5*γ) *ᵥ F x) v := hF x v
  have hq (x : Γ) (v : G.V) :
      Q (x + G.axis π z g v) = (G.mat (b-5*γ) *ᵥ H x) v := hH x v
  simp_rw [hp,hq]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun x hx => G.patch_bound (X x) (F x) (H x) (hδ x hx))).trans ?_)
  rw [← mul_sum, sum_add_distrib, mul_add ((G.V.card:ℝ)^(1+2*η))]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (heF.trans (mul_le_mul_of_nonneg_right (G.scale_energy hk)
        (sum_nonneg (fun _ _ => sq_nonneg _))))
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (heH.trans (mul_le_mul_of_nonneg_right (G.scale_energy hk)
        (sum_nonneg (fun _ _ => sq_nonneg _))))

end WedgeGrid
end
end Twenty
end

-- WedgeCauchy
section
open scoped Matrix.Norms.L2Operator Classical BigOperators ComplexConjugate
open Finset
namespace Twenty
noncomputable section
namespace WedgeGrid
open WedgeWalk

variable {ι : Type*} [Fintype ι] {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def gramValue (b : ι → ι → ℝ) (f : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, b i j * (star (f i) * f j).re

lemma gram_square (u : ι → ℝ) (f : ι → ℂ) :
    gramValue (fun i j => u i * u j) f = ‖∑ i, (u i:ℂ) * f i‖ ^ 2 := by
  rw [← norm_sq_real, mul_comm]
  simp only [gramValue, map_sum, sum_mul, mul_sum, Complex.re_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,Complex.star_def,
    show (u i : ℂ) * conj (f i) * ((u j:ℂ) * f j) =
      ((u i * u j : ℝ):ℂ) * (conj (f i) * f j) by push_cast; ring]
  rw [Complex.mul_re ((u i * u j : ℝ):ℂ), Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma gram_expand (u : ι → ℝ) (f : ι → ℂ) (w : ℝ) (b : ι → ι → ℝ) :
    w * ‖∑ i, (u i:ℂ) * f i‖ ^ 2 = w * gramValue b f +
      ∑ i, ∑ j, (star (f i) * (((w * (u i * u j - b i j):ℝ):ℂ) * f j)).re := by
  rw [← gram_square]
  simp only [gramValue,mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (star (f i)), Complex.mul_re ((w * (u i * u j - b i j):ℝ):ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private lemma young_real (t : ℝ) (z : ℂ) : 2*t*z.re ≤ t^2 + ‖z‖^2 := by
  have h : z.re^2 ≤ ‖z‖^2 := sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))
  nlinarith [sq_nonneg (t-z.re)]

lemma prime_gram (t P : ℝ) (f : ι → ℂ) (b : ι → ι → ℝ)
    {w : ℝ} (hw : 0 ≤ w) {u : ι → ℝ} (hp : P ≠ 0 → w = 1 ∧ ∀ i, u i = 1) :
    2*t*(P*(∑ i, f i).re) ≤ t^2 * P^2 + w * gramValue b f +
      ∑ i, ∑ j, (star (f i) * (((w * (u i * u j - b i j):ℝ):ℂ) * f j)).re := by
  rw [add_assoc, ← gram_expand]
  by_cases he : P = 0
  · subst P
    simpa using mul_nonneg hw (sq_nonneg ‖∑ i, (u i:ℂ) * f i‖)
  obtain ⟨hw',hu⟩ := hp he
  simp only [hw',hu,Complex.ofReal_one,one_mul]
  linarith [young_real (t*P) (∑ i, f i)]

private lemma prime_bad {r P : ℝ} (hr : 0 < r) (hp : P^2 ≤ 1) (t : ℝ) (z : ℂ) :
    2*t*(P*z.re) ≤ t^2/r + r*‖z‖^2 := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, mul_div_cancel₀ _ hr.ne']
  have h : z.re^2 ≤ ‖z‖^2 := sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))
  linarith [sq_nonneg (t*P-r*z.re), mul_le_mul_of_nonneg_left hp (sq_nonneg t),
    mul_le_mul_of_nonneg_left h (sq_nonneg r)]

lemma scan (V : Type*) [Fintype V] (y : V → Γ) (f : Γ → ℝ) :
    ∑ x, ∑ v, f (x+y v) = (Fintype.card V:ℝ) * ∑ x, f x := by
  rw [sum_comm]
  have h (v : V) : ∑ x, f (x+y v) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight _) _
  simp_rw [h, sum_const, card_univ,nsmul_eq_mul]

lemma scan_bound {V : Type*} [Fintype V] (y : V → Γ)
    (P : Γ → ℝ) (Q : Γ → ℂ) (A : Γ → ℝ) (E : Γ → V → ℝ)
    (S T : Finset Γ) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hp : ∀ x, (P x)^2 ≤ 1) (ha : ∀ x, 0 ≤ A x)
    (hG : ∀ x ∈ S, ∀ v, 2*t*(P (x+y v)*(Q (x+y v)).re) ≤
      t^2 * P (x+y v)^2 + A (x+y v) + E x v)
    (hS : ∀ x ∉ S, x ∉ T → ∀ v, P (x+y v) = 0) :
    (Fintype.card V:ℝ) * (2*t*∑ x, P x*(Q x).re) ≤
      (Fintype.card V:ℝ) * (t^2 * (∑ x, P x^2) + (∑ x, A x) +
        (t^2/r)*T.card + r*(∑ x, ‖Q x‖^2)) + ∑ x ∈ S, ∑ v, E x v := by
  have ht (x : Γ) (v : V) :
      2*t*(P (x+y v)*(Q (x+y v)).re) ≤
       (t^2 * P (x+y v)^2 + A (x+y v) + r*‖Q (x+y v)‖^2) +
         (if x ∈ T then t^2/r else 0) + if x ∈ S then E x v else 0 := by
    have he : 0 ≤ if x ∈ T then t^2/r else 0 := by split <;> positivity
    have hh := ha (x+y v)
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      linarith [hG x hx v,mul_nonneg hr.le (sq_nonneg ‖Q (x+y v)‖)]
    rw [ite_eq_right hx, add_zero]
    by_cases hb : x ∈ T
    · rw [ite_eq_left hb]
      linarith [prime_bad hr (hp (x+y v)) t (Q (x+y v)),
        mul_nonneg (sq_nonneg t) (sq_nonneg (P (x+y v)))]
    rw [hS _ hx hb v]
    simp only [zero_mul,mul_zero]
    positivity
  have hs := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun v _ => ht x v))
  have he (x : Γ) : (∑ v, if x ∈ S then E x v else 0) =
      if x ∈ S then ∑ v, E x v else 0 := by
    by_cases h : x ∈ S <;> simp [h]
  simp only [sum_add_distrib,he,← mul_sum, sum_const,card_univ,nsmul_eq_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  rw [scan V y (fun x => P x * (Q x).re), scan V y (fun x => P x^2),scan V y A,
    scan V y (fun x => ‖Q x‖^2)] at hs
  linarith

variable {m k N : ℕ} [NeZero k] [NeZero N] {η C : ℝ} (G : WedgeGrid m k N η C)
  {γ δ : ℝ}

theorem pair_bounds (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (X : ι → ι → Γ → G.V → ℝ) (S : Finset Γ) (hd : 0 ≤ δ)
    (hδ : ∀ i j, ∀ x ∈ S,
      ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ)) (X i j x)‖ ≤ δ) :
    (∑ x ∈ S, ∑ v, ∑ i, ∑ j, (star (f i (x + G.axis π z g v)) *
       ((X i j x v : ℂ) * f j (x + G.axis π z g v))).re) ≤
      δ * (G.V.card:ℝ)^(1+2*η) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  have hp (i j : ι) := G.good_sum π z g hγ hγ' hk (f i) (f j) (hf i) (hf j)
    (X i j) S hd (hδ i j)
  have hp' (i j : ι) := (Complex.re_le_norm _).trans (hp i j)
  simp only [Complex.re_sum] at hp'
  rw [sum_comm_cycle]
  refine le_trans ?_ (le_of_eq (a := ∑ i, ∑ j, δ / 2 * ((G.V.card:ℝ)^(1+2*η) *
    ((∑ x, ‖f i x‖^2) + ∑ x, ‖f j x‖^2))) ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [sum_comm_cycle]
    exact sum_le_sum fun j _ => hp' i j
  · simp only [← mul_sum, sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring

def diffWeight (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (w : Γ → ℝ)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (i j : ι) (x : Γ) (v : G.V) : ℝ :=
  w (x + G.axis π z g v) * (u x v i * u x v j - b i j)

theorem sieve_cauchy (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : ∀ y, 0 ≤ gramValue b y)
    (S T : Finset Γ)
    (hS : ∀ x ∉ S, x ∉ T → ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) (hδ : ∀ i j, ∀ x ∈ S,
      ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖ ≤ δ)
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    2*t*(∑ x, P x * (∑ i, f i x).re) ≤
      t^2 * (∑ x, P x^2) + (∑ x, w x * gramValue b (fun i => f i x)) +
      (t^2/r)*T.card + r*(∑ x, ‖∑ i, f i x‖^2) +
      δ * (G.V.card:ℝ)^(2*η) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  let X := G.diffWeight π z g w u b
  let E (x : Γ) (v : G.V) := ∑ i, ∑ j, (star (f i (x + G.axis π z g v)) *
    ((X i j x v : ℂ) * f j (x + G.axis π z g v))).re
  have hs := scan_bound (G.axis π z g) P (fun x => ∑ i, f i x)
    (fun x => w x * gramValue b (fun i => f i x)) E S T t hr hp
    (fun x => mul_nonneg (hw x) (hb _))
    (fun x hx v => prime_gram t _ (fun i => f i (x + G.axis π z g v)) b
      (hw _) (hU x hx v)) hS
  have he := G.pair_bounds π z g hγ hγ' hk a f hf X S hd hδ
  rw [Fintype.card_coe] at hs
  have hn := Nat.cast_pos (α := ℝ) |>.mpr G.rows_pos
  apply le_of_mul_le_mul_left _ hn
  refine hs.trans ?_
  rw [mul_add ((G.V.card):ℝ) (_ + _ + _ + _)]
  apply add_le_add le_rfl
  refine he.trans_eq ?_
  rw [Real.rpow_add hn,Real.rpow_one]
  ring

omit [NeZero N] in
lemma op_flip (a b : ℝ) (X : G.V → ℝ) :
    ‖patchOp (G.mat a) (G.mat b) X‖ = ‖patchOp (G.mat b) (G.mat a) X‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, patchOp, patchOp]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagX_star, Matrix.mul_assoc]

omit [AddCommGroup Γ] [Fintype Γ] in
lemma weighted_to_count {S : Finset Γ} (β : Γ → ℝ)
    {b B : ℝ} (hb : 0 < b) (hβ : ∀ x ∈ S, b ≤ β x)
    (h : ∑ x ∈ S, β x ≤ B) :
    (S.card:ℝ) ≤ B / b := by
  rw [le_div_iff₀ hb]
  simpa using (sum_le_sum hβ).trans h

omit [Fintype Γ] [AddCommGroup Γ] [NeZero N] in
theorem choose_good (a : ι → ℝ) (X : ι → ι → Γ → G.V → ℝ)
    (hX : ∀ i j, X i j = X j i) (S : Finset Γ)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖)).card:ℝ)
      ≤ B) :
    ∃ T : Finset Γ, (T.card:ℝ) ≤ (Fintype.card ι:ℝ)^2 * B ∧
      ∀ i j, ∀ x ∈ S \ T, ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖ ≤ δ := by
  let U (p : ι × ι) : Finset Γ :=
    if a p.1 ≤ a p.2 then S.filter (fun x =>
      δ ≤ ‖patchOp (G.mat (a p.1)) (G.mat (a p.2)) (X p.1 p.2 x)‖) else ∅
  let T := univ.biUnion U
  have hu (p : ι × ι) : ((U p).card:ℝ) ≤ B := by
    unfold U
    split
    · exact ht _ _ ‹_›
    · simpa using hB
  have he (i j : ι) (h : a i ≤ a j) (x : Γ) (hx : x ∈ S \ T) :
      ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖ ≤ δ := by
    by_contra! hh
    apply (mem_sdiff.mp hx).2
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
    simpa only [U,ite_eq_left h] using
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hh.le⟩ :
        x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖))
  refine ⟨T,?_,fun i j x hx => ?_⟩
  · have hs : (T.card:ℝ) ≤ ∑ p, ((U p).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := univ) (t := U))
    refine hs.trans ((sum_le_sum (fun p _ => hu p)).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq]
  rcases le_total (a i) (a j) with h|h
  · exact he i j h x hx
  rw [G.op_flip, hX i j]
  exact he j i h x hx

omit [AddCommGroup Γ] in
lemma square_sum_bound (f : ι → Γ → ℂ) :
    ∑ x, ‖∑ i, f i x‖^2 ≤ (Fintype.card ι:ℝ) * ∑ i, ∑ x, ‖f i x‖^2 := by
  rw [sum_comm (s := (univ : Finset ι)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖f i x‖)

theorem selected_cauchy (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : ∀ y, 0 ≤ gramValue b y)
    (hsym : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖)).card:ℝ) ≤ B)
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    2*t*(∑ x, P x * (∑ i, f i x).re) ≤
      t^2 * (∑ x, P x^2) + (∑ x, w x * gramValue b (fun i => f i x)) +
      (t^2/r)*(Fintype.card ι:ℝ)^2*B +
      (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  have hX (i j : ι) : G.diffWeight π z g w u b i j = G.diffWeight π z g w u b j i := by
    funext x v
    rw [diffWeight, diffWeight, hsym i j,mul_comm (u x v i)]
  obtain ⟨T,hT,hδ⟩ := G.choose_good (fun i => a i - 5*γ)
    (G.diffWeight π z g w u b) hX S hB
    (δ := δ) (fun i j h => ht i j (by linarith))
  have hs (x : Γ) (hx : x ∉ S \ T) (ht : x ∉ T) : ∀ v, P (x + G.axis π z g v) = 0 :=
    hS x (fun hh => hx (mem_sdiff.mpr ⟨hh,ht⟩))
  have he := G.sieve_cauchy π z g hγ hγ' hk a f hf P w hw hp u b hb (S \ T) T hs
    (fun x hx => hU x (mem_sdiff.mp hx).1) hd hδ t hr
  have he' := mul_le_mul_of_nonneg_left hT (show 0 ≤ t^2/r by positivity)
  have hq := mul_le_mul_of_nonneg_left (square_sum_bound f) hr.le
  linarith only [he, he', hq]

end WedgeGrid
end
end Twenty
end

