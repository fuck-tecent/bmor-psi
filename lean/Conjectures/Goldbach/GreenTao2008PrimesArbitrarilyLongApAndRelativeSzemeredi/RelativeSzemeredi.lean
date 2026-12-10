import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Varnavides
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.DenseModel
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.CountingDensify

namespace GreenTao
noncomputable section
open Finset BigOperators

private theorem blk5_gtForm_congr {N k : ℕ} (j : Fin k) {x y : Fin k → ZMod N}
    (h : ∀ i, i ≠ j → x i = y i) :
    gtForm k j x = gtForm k j y := by
  unfold gtForm
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    simp
  · rw [h i hij]

private theorem blk5_indepOf_comp_gtForm {N k : ℕ} (j : Fin k) (F : ZMod N → ℝ) :
    IndepOf j (fun x => F (gtForm k j x)) :=
  fun _ _ h => congrArg F (blk5_gtForm_congr j h)

private theorem blk5_hLinearForms_of_linearForms {k N : ℕ} [NeZero N] {ν : ZMod N → ℝ} {η : ℝ}
    (hLF : LinearForms k N ν η) :
    HLinearForms k N (fun j x => ν (gtForm k j x)) η :=
  ⟨fun j x => hLF.1 (gtForm k j x), fun j => blk5_indepOf_comp_gtForm j ν, hLF.2⟩

private theorem blk5_hLinearForms_mono {k N : ℕ} [NeZero N]
    {ν : Fin k → (Fin k → ZMod N) → ℝ} {η₁ η₂ : ℝ}
    (h : HLinearForms k N ν η₁) (hle : η₁ ≤ η₂) :
    HLinearForms k N ν η₂ :=
  ⟨h.1, h.2.1, fun S hS => le_trans (h.2.2 S hS) hle⟩

private theorem blk5_cutSmall_mono {r N : ℕ} [NeZero N] {F : ZMod N → ℝ} {ε₁ ε₂ : ℝ}
    (h : CutSmall r N F ε₁) (hle : ε₁ ≤ ε₂) :
    CutSmall r N F ε₂ :=
  fun u hu => le_trans (h u hu) hle

private def blk5_gtCoeff {r N : ℕ} (j : Fin (r + 1)) (i : Fin r) : ZMod N :=
  ((j : ℕ) : ZMod N) - ((j.succAbove i : ℕ) : ZMod N)

private theorem blk5_gtCoeff_ne_zero {r N : ℕ} [NeZero N] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) (i : Fin r) :
    blk5_gtCoeff (N := N) j i ≠ 0 := by
  unfold blk5_gtCoeff
  intro h0
  have heq : ((j : ℕ) : ZMod N) = ((j.succAbove i : ℕ) : ZMod N) := sub_eq_zero.mp h0
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_cast_of_lt (lt_of_lt_of_le j.isLt hrN),
    ZMod.val_cast_of_lt (lt_of_lt_of_le (j.succAbove i).isLt hrN)] at hval
  exact Fin.succAbove_ne j i (Fin.ext hval.symm)

private def blk5_coordEquiv {r N : ℕ} [NeZero N] [Fact N.Prime] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) :
    ZMod N × (Fin r → ZMod N) ≃ (Fin (r + 1) → ZMod N) where
  toFun p := j.insertNth p.1 (fun i => (blk5_gtCoeff (N := N) j i)⁻¹ * p.2 i)
  invFun x := (x j, fun i => blk5_gtCoeff (N := N) j i * x (j.succAbove i))
  left_inv p := by
    rcases p with ⟨a, y⟩
    refine Prod.ext ?_ ?_
    · simp [Fin.insertNth_apply_same]
    · funext i
      dsimp only
      rw [Fin.insertNth_apply_succAbove]
      exact mul_inv_cancel_left₀ (blk5_gtCoeff_ne_zero hrN j i) (y i)
  right_inv x := by
    funext m
    dsimp only
    by_cases hmj : m = j
    · rw [hmj]
      simp [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      rw [Fin.insertNth_apply_succAbove]
      exact inv_mul_cancel_left₀ (blk5_gtCoeff_ne_zero hrN j i) (x (j.succAbove i))

private theorem blk5_coordEquiv_apply_same {r N : ℕ} [NeZero N] [Fact N.Prime] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) :
    blk5_coordEquiv hrN j (a, y) j = a := by
  simp [blk5_coordEquiv]

private theorem blk5_coordEquiv_apply_succAbove {r N : ℕ} [NeZero N] [Fact N.Prime]
    (hrN : r + 1 ≤ N) (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) (i : Fin r) :
    blk5_coordEquiv hrN j (a, y) (j.succAbove i) = (blk5_gtCoeff (N := N) j i)⁻¹ * y i := by
  simp [blk5_coordEquiv]

private theorem blk5_gtForm_coordEquiv {r N : ℕ} [NeZero N] [Fact N.Prime] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) :
    gtForm (r + 1) j (blk5_coordEquiv hrN j (a, y)) = ∑ i : Fin r, y i := by
  unfold gtForm
  rw [Fin.sum_univ_succAbove _ j]
  simp only [sub_self, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blk5_coordEquiv_apply_succAbove]
  exact mul_inv_cancel_left₀ (blk5_gtCoeff_ne_zero hrN j i) (y i)

private theorem blk5_prod_erase_succAbove {r : ℕ} (j : Fin (r + 1)) (f : Fin (r + 1) → ℝ) :
    ∏ m ∈ Finset.univ.erase j, f m = ∏ i : Fin r, f (j.succAbove i) := by
  symm
  refine Finset.prod_nbij (fun i => j.succAbove i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h
    exact Fin.succAbove_right_injective h
  · intro m hm
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _
    rfl

private theorem blk5_hcut_eq_cutCorr {r N : ℕ} [NeZero N] [Fact N.Prime] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) (F : ZMod N → ℝ)
    (v : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ)
    (u : Fin r → (Fin r → ZMod N) → ℝ)
    (hvu : ∀ a y i, v (j.succAbove i) (blk5_coordEquiv hrN j (a, y)) = u i y) :
    (∑ x : Fin (r + 1) → ZMod N,
        F (gtForm (r + 1) j x) * ∏ m ∈ Finset.univ.erase j, v m x) / (N : ℝ) ^ (r + 1) =
      cutCorr r N F u := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      ∑ x : Fin (r + 1) → ZMod N,
          F (gtForm (r + 1) j x) * ∏ m ∈ Finset.univ.erase j, v m x =
        (N : ℝ) * ∑ y : Fin r → ZMod N, F (∑ i : Fin r, y i) * ∏ i : Fin r, u i y := by
    rw [← Equiv.sum_comp (blk5_coordEquiv hrN j), Fintype.sum_prod_type]
    have hinner : ∀ a : ZMod N,
        ∑ y : Fin r → ZMod N,
            F (gtForm (r + 1) j (blk5_coordEquiv hrN j (a, y))) *
              ∏ m ∈ Finset.univ.erase j, v m (blk5_coordEquiv hrN j (a, y)) =
          ∑ y : Fin r → ZMod N, F (∑ i : Fin r, y i) * ∏ i : Fin r, u i y := by
      intro a
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [blk5_gtForm_coordEquiv hrN j a y, blk5_prod_erase_succAbove]
      congr 1
      exact Finset.prod_congr rfl fun i _ => hvu a y i
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum, cutCorr, pow_succ', mul_div_mul_left _ _ hNne]

private theorem blk5_cutSmall_of_hCutSmall {r N : ℕ} [NeZero N] [Fact N.Prime] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) (F : ZMod N → ℝ) (ε : ℝ)
    (hH : HCutSmall (r + 1) N j (fun x => F (gtForm (r + 1) j x)) ε) :
    CutSmall r N F ε := by
  intro u hu
  let v : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ :=
    j.insertNth (fun _ => 1) (fun i x => u i ((blk5_coordEquiv hrN j).symm x).2)
  have hv1 : ∀ m x, 0 ≤ v m x ∧ v m x ≤ 1 := by
    intro m x
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
      exact ⟨zero_le_one, le_refl 1⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      exact hu.1 i _
  have hv2 : ∀ m, IndepOf m (v m) := by
    intro m x x' hxx'
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      refine hu.2 i _ _ fun l hli => ?_
      change blk5_gtCoeff (N := N) j l * x (j.succAbove l) =
        blk5_gtCoeff (N := N) j l * x' (j.succAbove l)
      rw [hxx' (j.succAbove l) (fun h => hli (Fin.succAbove_right_injective h))]
  have hv3 : ∀ m, IndepOf j (v m) := by
    intro m x x' hxx'
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      congr 1
      funext l
      change blk5_gtCoeff (N := N) j l * x (j.succAbove l) =
        blk5_gtCoeff (N := N) j l * x' (j.succAbove l)
      rw [hxx' (j.succAbove l) (Fin.succAbove_ne j l)]
  have hvu : ∀ a y i, v (j.succAbove i) (blk5_coordEquiv hrN j (a, y)) = u i y := by
    intro a y i
    dsimp only [v]
    rw [Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
  rw [← blk5_hcut_eq_cutCorr hrN j F v u hvu]
  exact hH v hv1 hv2 hv3

private theorem blk5_hCutSmall_of_cutSmall {r N : ℕ} [NeZero N] [Fact N.Prime] (hrN : r + 1 ≤ N)
    (j : Fin (r + 1)) (F : ZMod N → ℝ) (ε : ℝ) (hC : CutSmall r N F ε) :
    HCutSmall (r + 1) N j (fun x => F (gtForm (r + 1) j x)) ε := by
  intro v hv1 hv2 hv3
  let u : Fin r → (Fin r → ZMod N) → ℝ :=
    fun i y => v (j.succAbove i) (blk5_coordEquiv hrN j (0, y))
  have hu : CutTest r u := by
    refine ⟨fun i y => hv1 (j.succAbove i) (blk5_coordEquiv hrN j (0, y)), ?_⟩
    intro i y y' hyy'
    refine hv2 (j.succAbove i) _ _ fun m hm => ?_
    by_cases hmj : m = j
    · rw [hmj, blk5_coordEquiv_apply_same, blk5_coordEquiv_apply_same]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
      have hli : l ≠ i := fun h => hm (by rw [h])
      rw [blk5_coordEquiv_apply_succAbove, blk5_coordEquiv_apply_succAbove, hyy' l hli]
  have hvu : ∀ a y i, v (j.succAbove i) (blk5_coordEquiv hrN j (a, y)) = u i y := by
    intro a y i
    refine hv3 (j.succAbove i) _ _ fun m hmj => ?_
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
    rw [blk5_coordEquiv_apply_succAbove, blk5_coordEquiv_apply_succAbove]
  rw [blk5_hcut_eq_cutCorr hrN j F v u hvu]
  exact hC u hu

private def blk5_sumEquiv (m N : ℕ) :
    ZMod N × (Fin m → ZMod N) ≃ (Fin (m + 1) → ZMod N) where
  toFun p := Fin.cons (p.1 - ∑ i : Fin m, p.2 i) p.2
  invFun x := (∑ i : Fin (m + 1), x i, Fin.tail x)
  left_inv p := by
    rcases p with ⟨s, y⟩
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · dsimp only
      exact Fin.tail_cons _ _
  right_inv x := by
    dsimp only
    have h0 : (∑ i : Fin (m + 1), x i) - ∑ i : Fin m, Fin.tail x i = x 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.tail]
      ring
    rw [h0]
    exact Fin.cons_self_tail x

private theorem blk5_abs_avg_le_of_cutSmall {r N : ℕ} [NeZero N] (hr : 1 ≤ r)
    {F : ZMod N → ℝ} {ε : ℝ} (hC : CutSmall r N F ε) :
    |avg N F| ≤ ε := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let u : Fin (m + 1) → (Fin (m + 1) → ZMod N) → ℝ := fun _ _ => 1
  have hu : CutTest (m + 1) u :=
    ⟨fun _ _ => ⟨zero_le_one, le_refl 1⟩, fun _ _ _ _ => rfl⟩
  have hcorr : cutCorr (m + 1) N F u = avg N F := by
    unfold cutCorr avg
    dsimp only [u]
    simp only [Finset.prod_const_one, mul_one]
    have hsum :
        ∑ x : Fin (m + 1) → ZMod N, F (∑ i : Fin (m + 1), x i) =
          (N : ℝ) ^ m * ∑ s : ZMod N, F s := by
      rw [← Equiv.sum_comp (blk5_sumEquiv m N), Fintype.sum_prod_type]
      have harg : ∀ s : ZMod N, ∀ y : Fin m → ZMod N,
          ∑ i : Fin (m + 1), blk5_sumEquiv m N (s, y) i = s := by
        intro s y
        exact congrArg Prod.fst ((blk5_sumEquiv m N).left_inv (s, y))
      simp_rw [harg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow]
    rw [hsum, pow_succ, mul_div_mul_left _ _ (pow_ne_zero m hNne)]
  rw [← hcorr]
  exact hC u hu

private theorem blk5_avg_sub {N : ℕ} [NeZero N] (f f' : ZMod N → ℝ) :
    avg N (fun x => f x - f' x) = avg N f - avg N f' := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

private def blk5_apEquiv (m N : ℕ) :
    (ZMod N × ZMod N) × (Fin m → ZMod N) ≃ (Fin (m + 2) → ZMod N) where
  toFun p :=
    let x1 : ZMod N := -p.1.1 - ∑ i : Fin m, (((i : ℕ) + 2 : ℕ) : ZMod N) * p.2 i
    let x0 : ZMod N := p.1.2 - x1 - ∑ i : Fin m, p.2 i
    Fin.cons x0 (Fin.cons x1 p.2)
  invFun x :=
    ((-∑ i : Fin (m + 2), ((i : ℕ) : ZMod N) * x i, ∑ i : Fin (m + 2), x i),
      Fin.tail (Fin.tail x))
  left_inv p := by
    rcases p with ⟨⟨a, d⟩, y⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · dsimp only
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
        zero_mul, zero_add, Nat.cast_one, one_mul]
      ring
    · dsimp only
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · dsimp only
      simp only [Fin.tail_cons]
  right_inv x := by
    have h1 :
        -(-∑ i : Fin (m + 2), ((i : ℕ) : ZMod N) * x i) -
            ∑ i : Fin m, (((i : ℕ) + 2 : ℕ) : ZMod N) * Fin.tail (Fin.tail x) i = x 1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.tail, Fin.val_zero, Fin.val_succ, Nat.cast_zero, zero_mul, zero_add,
        Nat.cast_one, one_mul]
      change -(-(x (0 : Fin (m + 1)).succ +
          ∑ i : Fin m, (((i : ℕ) + 1 + 1 : ℕ) : ZMod N) * x i.succ.succ)) -
        ∑ i : Fin m, (((i : ℕ) + 2 : ℕ) : ZMod N) * x i.succ.succ = x 1
      have h01 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
      rw [h01]
      ring
    have h0 :
        (∑ i : Fin (m + 2), x i) - x 1 - ∑ i : Fin m, Fin.tail (Fin.tail x) i = x 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.tail]
      have h01 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
      rw [h01]
      ring
    dsimp only
    rw [h1, h0]
    have htail : Fin.cons (x 1) (Fin.tail (Fin.tail x)) = Fin.tail x := by
      have hx1 : x 1 = Fin.tail x 0 := rfl
      rw [hx1]
      exact Fin.cons_self_tail (Fin.tail x)
    rw [htail]
    exact Fin.cons_self_tail x

private theorem blk5_gtForm_eq_ap {k N : ℕ} (j : Fin k) (x : Fin k → ZMod N) :
    gtForm k j x = (-∑ i : Fin k, ((i : ℕ) : ZMod N) * x i) +
      ((j : ℕ) : ZMod N) * ∑ i : Fin k, x i := by
  unfold gtForm
  rw [Finset.mul_sum]
  have hsub : ∀ a b : ZMod N, -a + b = b - a := fun a b => by ring
  rw [hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem blk5_gtForm_apEquiv {m N : ℕ} (j : Fin (m + 2))
    (a d : ZMod N) (y : Fin m → ZMod N) :
    gtForm (m + 2) j (blk5_apEquiv m N ((a, d), y)) = a + ((j : ℕ) : ZMod N) * d := by
  rw [blk5_gtForm_eq_ap]
  have hinv := (blk5_apEquiv m N).left_inv ((a, d), y)
  have ha : -∑ i : Fin (m + 2), ((i : ℕ) : ZMod N) * blk5_apEquiv m N ((a, d), y) i = a :=
    congrArg (fun p => p.1.1) hinv
  have hd : ∑ i : Fin (m + 2), blk5_apEquiv m N ((a, d), y) i = d :=
    congrArg (fun p => p.1.2) hinv
  rw [ha, hd]

private theorem blk5_apCount_eq_gtForm_sum {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (F : ZMod N → ℝ) :
    (∑ x : Fin k → ZMod N, ∏ j : Fin k, F (gtForm k j x)) / (N : ℝ) ^ k = apCount k N F := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      ∑ x : Fin (m + 2) → ZMod N, ∏ j : Fin (m + 2), F (gtForm (m + 2) j x) =
        (N : ℝ) ^ m *
          ∑ a : ZMod N, ∑ d : ZMod N, ∏ j ∈ Finset.range (m + 2), F (a + (j : ZMod N) * d) := by
    rw [← Equiv.sum_comp (blk5_apEquiv m N), Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : ∀ y : Fin m → ZMod N,
        ∏ j : Fin (m + 2), F (gtForm (m + 2) j (blk5_apEquiv m N ((a, d), y))) =
          ∏ j ∈ Finset.range (m + 2), F (a + (j : ZMod N) * d) := by
      intro y
      simp_rw [blk5_gtForm_apEquiv]
      exact Fin.prod_univ_eq_prod_range (fun j : ℕ => F (a + (j : ZMod N) * d)) (m + 2)
    simp_rw [hprod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow]
  rw [hsum, apCount, pow_add, mul_div_mul_left _ _ (pow_ne_zero m hNne)]

/-- Relative Szemeredi theorem under the `k`-linear forms condition
(Conlon, Fox and Zhao Theorem 4.3), in explicit quantifier form. -/
theorem relative_szemeredi (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (c η : ℝ) (N₁ : ℕ), 0 < c ∧ 0 < η ∧ ∀ (N : ℕ) [NeZero N], N.Prime → N₁ ≤ N →
      ∀ ν f : ZMod N → ℝ, LinearForms k N ν η → (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
        δ ≤ avg N f → c ≤ apCount k N f := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c₀, N_v, hc₀, hvarn⟩ := varnavides (r + 1) hk (δ / 2) (by linarith)
  obtain ⟨ε_c, η_c, N_c, hε_c, hη_c, hrc⟩ := relative_counting (r + 1) hk (c₀ / 2) (by linarith)
  set ε : ℝ := min ε_c (δ / 2)
  have hε : 0 < ε := lt_min hε_c (by linarith)
  obtain ⟨ε', hε', hdm⟩ := dense_model r (by omega) ε hε
  obtain ⟨η_d, hη_d, hhlf_cut⟩ := hlf_cut_small (r + 1) (by omega) ε' hε'
  refine ⟨c₀ / 2, min η_c η_d, max (max N_v N_c) (r + 2), by linarith, lt_min hη_c hη_d, ?_⟩
  intro N _ hNp hN1 ν f hLF hfν havg
  have : Fact N.Prime := ⟨hNp⟩
  have hNv : N_v ≤ N := le_trans (le_trans (le_max_left N_v N_c) (le_max_left _ _)) hN1
  have hNc : N_c ≤ N := le_trans (le_trans (le_max_right N_v N_c) (le_max_left _ _)) hN1
  have hrN : r + 1 ≤ N := by
    have : r + 2 ≤ N := le_trans (le_max_right _ _) hN1
    omega
  let νH : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ := fun j x => ν (gtForm (r + 1) j x)
  have hHLF : HLinearForms (r + 1) N νH (min η_c η_d) := blk5_hLinearForms_of_linearForms hLF
  have hHLF_d : HLinearForms (r + 1) N νH η_d := blk5_hLinearForms_mono hHLF (min_le_right _ _)
  have hHLF_c : HLinearForms (r + 1) N νH η_c := blk5_hLinearForms_mono hHLF (min_le_left _ _)
  have hcut_nuH : HCutSmall (r + 1) N 0 (fun x => ν (gtForm (r + 1) 0 x) - 1) ε' :=
    hhlf_cut N νH hHLF_d 0
  have hcut_nu : CutSmall r N (fun x => ν x - 1) ε' :=
    blk5_cutSmall_of_hCutSmall hrN 0 (fun x => ν x - 1) ε' hcut_nuH
  obtain ⟨f', hf'b, hcut_ff'⟩ := hdm N ν f hcut_nu hfν
  have havg_diff : |avg N f - avg N f'| ≤ ε := by
    rw [← blk5_avg_sub]
    exact blk5_abs_avg_le_of_cutSmall (by omega) hcut_ff'
  have havg_f' : δ / 2 ≤ avg N f' := by
    have h1 : avg N f - avg N f' ≤ ε := le_trans (le_abs_self _) havg_diff
    have h2 : ε ≤ δ / 2 := min_le_right _ _
    linarith
  have hap_f' : c₀ ≤ apCount (r + 1) N f' := hvarn N hNp hNv f' hf'b havg_f'
  let g : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ := fun j x => f (gtForm (r + 1) j x)
  let g' : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ := fun j x => f' (gtForm (r + 1) j x)
  have hcut_ff'_c : CutSmall r N (fun x => f x - f' x) ε_c :=
    blk5_cutSmall_mono hcut_ff' (min_le_left _ _)
  have hdiff := hrc N hNc νH g g' hHLF_c
    (fun j => blk5_indepOf_comp_gtForm j f)
    (fun j => blk5_indepOf_comp_gtForm j f')
    (fun j x => hfν (gtForm (r + 1) j x))
    (fun j x => hf'b (gtForm (r + 1) j x))
    (fun j => blk5_hCutSmall_of_cutSmall hrN j (fun x => f x - f' x) ε_c hcut_ff'_c)
  rw [blk5_apCount_eq_gtForm_sum (by omega) f, blk5_apCount_eq_gtForm_sum (by omega) f'] at hdiff
  have hle : apCount (r + 1) N f' - apCount (r + 1) N f ≤ c₀ / 2 := by
    have := neg_le_of_abs_le hdiff
    linarith
  linarith

end
end GreenTao
