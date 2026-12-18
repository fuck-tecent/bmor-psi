import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Matrix

namespace K051Aux

private lemma mul_star_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj', Complex.ofReal_pow]

private lemma det_mul_rect {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (U : Matrix n m ℂ) (V : Matrix m n ℂ) :
    (U * V).det = ∑ f : n → m, (∏ i : n, U i (f i)) * Matrix.det (Matrix.of fun i j : n => V (f i) j) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm n,
      Equiv.Perm.sign σ • ∏ i : n, (U * V)ᵀ (σ i) i =
        ∑ f : n → m, (∏ i : n, U i (f i)) * (Equiv.Perm.sign σ • ∏ i : n, V (f i) (σ i)) := by
    intro σ
    have hprod : (∏ i : n, (U * V)ᵀ (σ i) i) =
        ∑ f : n → m, (∏ i : n, U i (f i)) * (∏ i : n, V (f i) (σ i)) := by
      have heq : (∏ i : n, (U * V)ᵀ (σ i) i) = ∏ i : n, ∑ t : m, U i t * V t (σ i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Matrix.mul_apply]
      rw [heq, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

private lemma det_mul_rect_eq_zero_of_card_lt {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (hcard : Fintype.card m < Fintype.card n) (U : Matrix n m ℂ) (V : Matrix m n ℂ) :
    (U * V).det = 0 := by
  rw [det_mul_rect]
  refine Finset.sum_eq_zero fun f _ => ?_
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hdet0 : Matrix.det (Matrix.of fun a b : n => V (f a) b) = 0 := by
    refine Matrix.det_zero_of_row_eq hij ?_
    ext b
    simp [hfij]
  rw [hdet0, mul_zero]

private lemma det_conjTranspose_mul_re_ge {k r : ℕ} (hkr : k ≤ r) (V : Matrix (Fin r) (Fin k) ℂ) :
    ‖Matrix.det (Matrix.of fun i j : Fin k => V ⟨i.1, lt_of_lt_of_le i.2 hkr⟩ j)‖ ^ 2 ≤
      (Vᴴ * V).det.re := by
  classical
  have h1 : (Vᴴ * V).det =
      ∑ f ∈ (Finset.univ : Finset (Fin k → Fin r)).filter Function.Injective,
        (∏ i : Fin k, star (V (f i) i)) * Matrix.det (Matrix.of fun i j : Fin k => V (f i) j) := by
    rw [det_mul_rect, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hfinj
    · rfl
    · have hnot : ∃ i j : Fin k, f i = f j ∧ i ≠ j := by
        by_contra hall
        push Not at hall
        exact hfinj fun i j hij => hall i j hij
      obtain ⟨i, j, hfij, hij⟩ := hnot
      have hdet0 : Matrix.det (Matrix.of fun a b : Fin k => V (f a) b) = 0 := by
        refine Matrix.det_zero_of_row_eq hij ?_
        ext b
        simp [hfij]
      rw [hdet0, mul_zero]
  let Inj : Finset (Fin k → Fin r) :=
    (Finset.univ : Finset (Fin k → Fin r)).filter Function.Injective
  let Pow : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powersetCard k
  have hmaps : ∀ f ∈ Inj, Finset.univ.image f ∈ Pow := by
    intro f hf
    have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have hpart : (Vᴴ * V).det =
      ∑ S ∈ Pow, ∑ f ∈ Inj.filter (fun f => Finset.univ.image f = S),
        (∏ i : Fin k, star (V (f i) i)) * Matrix.det (Matrix.of fun i j : Fin k => V (f i) j) := by
    rw [h1]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hfiber : ∀ S ∈ Pow, ∀ eS : Fin k ≃ S,
      (∑ f ∈ Inj.filter (fun f => Finset.univ.image f = S),
        (∏ i : Fin k, star (V (f i) i)) * Matrix.det (Matrix.of fun i j : Fin k => V (f i) j)) =
      ((‖Matrix.det (Matrix.of fun i j : Fin k => V (eS i).1 j)‖ ^ 2 : ℝ) : ℂ) := by
    intro S hS eS
    let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => V (eS i).1 j
    have hbij : (∑ f ∈ Inj.filter (fun f => Finset.univ.image f = S),
        (∏ i : Fin k, star (V (f i) i)) * Matrix.det (Matrix.of fun i j : Fin k => V (f i) j)) =
        ∑ σ : Equiv.Perm (Fin k),
          (∏ i : Fin k, star (V (eS (σ i)).1 i)) *
            Matrix.det (Matrix.of fun i j : Fin k => V (eS (σ i)).1 j) := by
      symm
      refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin k)) _ => fun i => (eS (σ i)).1) ?_ ?_ ?_ ?_
      · intro σ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro i j hij
          exact σ.injective (eS.injective (Subtype.ext hij))
        · ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (eS (σ i)).2
          · intro hx
            refine ⟨σ.symm (eS.symm ⟨x, hx⟩), ?_⟩
            simp
      · intro σ₁ _ σ₂ _ heq
        exact Equiv.ext fun i => eS.injective (Subtype.ext (congrFun heq i))
      · intro f hf
        rw [Finset.mem_filter] at hf
        have hfinj : Function.Injective f := (Finset.mem_filter.mp hf.1).2
        have himg : Finset.univ.image f = S := hf.2
        have hmem : ∀ i : Fin k, f i ∈ S := fun i => by
          rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        let g : Fin k → Fin k := fun i => eS.symm ⟨f i, hmem i⟩
        have hginj : Function.Injective g := by
          intro i j hij
          have h1 := eS.symm.injective hij
          exact hfinj (congrArg Subtype.val h1)
        let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        refine ⟨σ, Finset.mem_univ _, ?_⟩
        funext i
        change (eS (g i)).1 = f i
        simp [g]
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, star (V (eS (σ i)).1 i)) *
            Matrix.det (Matrix.of fun i j : Fin k => V (eS (σ i)).1 j) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin k, star (M (σ i) i)) * M.det := by
      intro σ
      have hsub : (Matrix.of fun i j : Fin k => V (eS (σ i)).1 j) = M.submatrix σ id := rfl
      rw [hsub, Matrix.det_permute]
      change (∏ i : Fin k, star (M (σ i) i)) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * M.det) = _
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    have hstar_det : (∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin k, star (M (σ i) i)) = star M.det := by
      change _ = starRingEnd ℂ M.det
      rw [Matrix.det_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
      rfl
    rw [hstar_det, mul_star_eq_norm_sq]
  have heS_exists : ∀ S ∈ Pow, Nonempty (Fin k ≃ S) := by
    intro S hS
    have hcard : Fintype.card S = k := by
      rw [Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp hS).2
    exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  let fval : Finset (Fin r) → ℝ := fun S =>
    if hS : S ∈ Pow then ‖Matrix.det (Matrix.of fun i j : Fin k => V ((heS_exists S hS).some i).1 j)‖ ^ 2
    else 0
  have hdet_eq_sum : (Vᴴ * V).det.re = ∑ S ∈ Pow, fval S := by
    have hC : (Vᴴ * V).det = ∑ S ∈ Pow, ((fval S : ℝ) : ℂ) := by
      rw [hpart]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [fval, hS, ↓reduceDIte]
      exact hfiber S hS (heS_exists S hS).some
    rw [hC, Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => Complex.ofReal_re _
  let S₀ : Finset (Fin r) := Finset.univ.image fun i : Fin k => (⟨i.1, lt_of_lt_of_le i.2 hkr⟩ : Fin r)
  have hS₀_mem : S₀ ∈ Pow := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin k
    · intro i j hij
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) hij)
  have hfval_nonneg : ∀ S ∈ Pow, 0 ≤ fval S := by
    intro S hS
    simp only [fval, hS, ↓reduceDIte]
    positivity
  have hle_S₀ : fval S₀ ≤ (Vᴴ * V).det.re := by
    rw [hdet_eq_sum]
    exact Finset.single_le_sum hfval_nonneg hS₀_mem
  have hS₀_val : fval S₀ = ‖Matrix.det (Matrix.of fun i j : Fin k => V ⟨i.1, lt_of_lt_of_le i.2 hkr⟩ j)‖ ^ 2 := by
    let e₀ : Fin k ≃ S₀ :=
      Equiv.ofBijective (fun i : Fin k => ⟨⟨i.1, lt_of_lt_of_le i.2 hkr⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j hij => Fin.ext (congrArg (fun x => x.1.1) hij),
         fun ⟨x, hx⟩ => by
           rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
           exact ⟨i, rfl⟩⟩
    have h1 := hfiber S₀ hS₀_mem (heS_exists S₀ hS₀_mem).some
    have h2 := hfiber S₀ hS₀_mem e₀
    have heqC : ((fval S₀ : ℝ) : ℂ) =
        ((‖Matrix.det (Matrix.of fun i j : Fin k => V (e₀ i).1 j)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [fval, hS₀_mem, ↓reduceDIte]
      exact h1.symm.trans h2
    exact Complex.ofReal_injective heqC
  rw [← hS₀_val]
  exact hle_S₀

private lemma norm_exp_I_sub_one_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    θ / 2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
    rw [mul_comm, Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]
  have hle_norm : |Real.sin θ| ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm _
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsin_ge : 2 / Real.pi * θ ≤ Real.sin θ :=
    Real.mul_le_sin hθ0 (by linarith)
  have hsin_pos : 0 ≤ Real.sin θ := by nlinarith [show (0 : ℝ) < 2 / Real.pi by positivity]
  rw [abs_of_nonneg hsin_pos] at hle_norm
  have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  nlinarith

private lemma log_40_div_pi_bounds :
    2 < Real.log (80 / (2 * Real.pi)) ∧ Real.log (80 / (2 * Real.pi)) < 3 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hval_gt : 10 < 80 / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hval_lt : 80 / (2 * Real.pi) < 14 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  constructor
  · rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  · rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]
    nlinarith [Real.exp_pos 1]

private lemma diag_mul_diag {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℂ) (M : Matrix n n ℂ) (i j : n) :
    (Matrix.diagonal u * M * Matrix.diagonal u) i j = u i * M i j * u j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
      have h2 : f a ≤ g a := hfg a (Finset.mem_insert_self _ _)
      have h3 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h4 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul h2 h4 h3 (le_trans h1 h2)

private lemma det_K_tuple_eq {m r : ℕ} (d : Fin m → ℝ) (a : Fin 8 → Fin m)
    (ha_inj : Function.Injective a) :
    let P : Fin m → Fin m → ℂ := fun x y =>
      (1 / (m : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((x.1 : ℝ) - (y.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
    let K : Fin m → Fin m → ℂ := fun x y => ((d x : ℝ) : ℂ) * P x y * ((d y : ℝ) : ℂ)
    let z : Fin 8 → ℂ := fun k =>
      Complex.exp (-Complex.I * ((2 * Real.pi * ((a k).1 : ℝ) / (m : ℝ) : ℝ) : ℂ))
    let V : Matrix (Fin r) (Fin 8) ℂ := Matrix.of fun t k => (z k) ^ t.1
    (Matrix.det (fun i j : (Finset.univ.image a) => K i.1 j.1)).re =
      (∏ i : Fin 8, (d (a i)) ^ 2 / (m : ℝ)) * (Vᴴ * V).det.re := by
  intro P K z V
  let A : Finset (Fin m) := Finset.univ.image a
  let eA : Fin 8 ≃ A := Equiv.ofBijective
    (fun k => ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩)
    ⟨fun i j hij => ha_inj (congrArg Subtype.val hij),
     fun ⟨x, hx⟩ => by
       rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
       exact ⟨k, rfl⟩⟩
  have hreindex : Matrix.det (fun i j : A => K i.1 j.1) =
      Matrix.det (Matrix.of fun i j : Fin 8 => K (a i) (a j)) := by
    change (Matrix.of fun i j : A => K i.1 j.1).det = _
    have h := Matrix.det_reindex_self eA.symm (Matrix.of fun i j : A => K i.1 j.1)
    rw [← h]
    congr 1
  have hK_fac : (Matrix.of fun i j : Fin 8 => K (a i) (a j)) =
      Matrix.diagonal (fun i => ((d (a i) : ℝ) : ℂ)) *
        ((1 / (m : ℂ)) • (Vᴴ * V)) *
        Matrix.diagonal (fun i => ((d (a i) : ℝ) : ℂ)) := by
    ext i j
    rw [diag_mul_diag]
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    change ((d (a i) : ℝ) : ℂ) * ((1 / (m : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (((a i).1 : ℝ) - ((a j).1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) *
        ((d (a j) : ℝ) : ℂ) =
      ((d (a i) : ℝ) : ℂ) * ((1 / (m : ℂ)) * ∑ t : Fin r, Vᴴ i t * V t j) * ((d (a j) : ℝ) : ℂ)
    have hsum_eq : (∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (((a i).1 : ℝ) - ((a j).1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) =
        ∑ t : Fin r, Vᴴ i t * V t j := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, V, z]
      rw [star_pow]
      change _ = starRingEnd ℂ (Complex.exp (-Complex.I * ((2 * Real.pi * ((a i).1 : ℝ) / (m : ℝ) : ℝ) : ℂ))) ^ t.1 *
          Complex.exp (-Complex.I * ((2 * Real.pi * ((a j).1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) ^ t.1
      rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      refine congrArg Complex.exp ?_
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      push_cast
      ring
    rw [hsum_eq]
  have hdet_C : Matrix.det (fun i j : A => K i.1 j.1) =
      (((∏ i : Fin 8, (d (a i)) ^ 2 / (m : ℝ)) : ℝ) : ℂ) * (Vᴴ * V).det := by
    rw [hreindex, hK_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_smul, Fintype.card_fin]
    have h1 : (∏ i : Fin 8, ((d (a i) : ℝ) : ℂ)) * (∏ i : Fin 8, ((d (a i) : ℝ) : ℂ)) *
        (1 / (m : ℂ)) ^ 8 =
        (((∏ i : Fin 8, (d (a i)) ^ 2 / (m : ℝ)) : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      have hpow : (1 / (m : ℂ)) ^ 8 = ∏ _i : Fin 8, (1 / (m : ℂ)) := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [hpow, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      ring
    calc
      (∏ i : Fin 8, ((d (a i) : ℝ) : ℂ)) * ((1 / (m : ℂ)) ^ 8 * (Vᴴ * V).det) *
          (∏ i : Fin 8, ((d (a i) : ℝ) : ℂ))
          = ((∏ i : Fin 8, ((d (a i) : ℝ) : ℂ)) * (∏ i : Fin 8, ((d (a i) : ℝ) : ℂ)) *
              (1 / (m : ℂ)) ^ 8) * (Vᴴ * V).det := by ring
      _ = (((∏ i : Fin 8, (d (a i)) ^ 2 / (m : ℝ)) : ℝ) : ℂ) * (Vᴴ * V).det := by rw [h1]
  rw [hdet_C, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end K051Aux

theorem Conjectures.TriangleLogSaving.K051 : (∃ c : ℝ, 0 < c ∧ ∃ N0 : ℝ, 100 ≤ N0 ∧
  ∀ N : ℝ, N0 ≤ N →
    let L : ℝ := Real.log (N / 2)
    let m : ℕ := ⌊40 * L / (2 * Real.pi)⌋₊
    let r : ℕ := ⌈(m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L)⌉₊
    1 ≤ m → r ≤ m →
    let P : Fin m → Fin m → ℂ := fun a b =>
      (1 / (m : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
    let γ : Fin m → ℝ := fun a => 40 + 2 * Real.pi * (a.1 : ℝ) / L
    let ρ : Fin m → ℝ := fun a => Real.log (γ a / (2 * Real.pi)) / L
    let d : Fin m → ℝ := fun a => if r = 0 then 0 else Real.sqrt ((m : ℝ) * ρ a / (r : ℝ))
    let K : Fin m → Fin m → ℂ := fun a b => ((d a : ℝ) : ℂ) * P a b * ((d b : ℝ) : ℂ)
    let W : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => 49 ≤ γ a ∧ γ a ≤ 51)
    ∀ p : Finset (Fin m) → ℝ,
      (∀ S, 0 ≤ p S) → (∑ S : Finset (Fin m), p S) = 1 →
      (∀ A : Finset (Fin m),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => A ⊆ S), p S)
          = (Matrix.det (fun i j : A => K i.1 j.1)).re) →
      c ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => 8 ≤ (S ∩ W).card), p S) := by
  refine ⟨((Nat.choose 20 8 : ℝ))⁻¹ * ((1 / 2000 : ℝ) ^ 8 * (1 / 200 : ℝ) ^ 56), ?_,
    2 * Real.exp 1000, ?_, ?_⟩
  · have hch : 0 < (Nat.choose 20 8 : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 8 ≤ 20 by decide)
    positivity
  · have hexp : (1001 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
    linarith
  · intro N hN
    dsimp only
    set L : ℝ := Real.log (N / 2) with hL_def
    set m : ℕ := ⌊40 * L / (2 * Real.pi)⌋₊ with hm_def
    set r : ℕ := ⌈(m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L)⌉₊ with hr_def
    intro hm1 hrm
    set P : Fin m → Fin m → ℂ := fun a b =>
      (1 / (m : ℂ)) * ∑ t : Fin r,
        Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) with hP_def
    set γ : Fin m → ℝ := fun a => 40 + 2 * Real.pi * (a.1 : ℝ) / L with hγ_def
    set ρ : Fin m → ℝ := fun a => Real.log (γ a / (2 * Real.pi)) / L with hρ_def
    set d : Fin m → ℝ := fun a => if r = 0 then 0 else Real.sqrt ((m : ℝ) * ρ a / (r : ℝ)) with hd_def
    set K : Fin m → Fin m → ℂ := fun a b => ((d a : ℝ) : ℂ) * P a b * ((d b : ℝ) : ℂ) with hK_def
    set W : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => 49 ≤ γ a ∧ γ a ≤ 51) with hW_def
    intro p hp_nonneg _hp_sum hdpp
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hL_ge : 1000 ≤ L := by
      rw [hL_def, ← Real.log_exp 1000]
      exact Real.log_le_log (Real.exp_pos 1000) (by linarith)
    have hL_pos : 0 < L := by linarith
    have hm_le : (m : ℝ) ≤ 20 * L / Real.pi := by
      have h1 : (m : ℝ) ≤ 40 * L / (2 * Real.pi) := Nat.floor_le (by positivity)
      have h2 : 40 * L / (2 * Real.pi) = 20 * L / Real.pi := by ring
      linarith
    have hm_gt : 20 * L / Real.pi - 1 < (m : ℝ) := by
      have h1 : 40 * L / (2 * Real.pi) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : 40 * L / (2 * Real.pi) = 20 * L / Real.pi := by ring
      linarith
    have hm_ge : 19 * L / Real.pi ≤ (m : ℝ) := by
      have hLpi : 1 ≤ L / Real.pi := by
        rw [one_le_div hpi_pos]; linarith
      have : 20 * L / Real.pi - L / Real.pi = 19 * L / Real.pi := by ring
      linarith
    have hm_pos_R : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 19 * L / Real.pi := by positivity
      linarith
    have hlog_b := K051Aux.log_40_div_pi_bounds
    have hr_ge8 : 8 ≤ r := by
      have harg_gt : (8 : ℝ) < (m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L) := by
        have h1 : (19 * L / Real.pi) * (2 / L) ≤ (m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L) := by
          refine mul_le_mul hm_ge ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_right hlog_b.1.le hL_pos.le
        have h2 : (19 * L / Real.pi) * (2 / L) = 38 / Real.pi := by field_simp [hL_pos.ne']; ring
        have h3 : (8 : ℝ) < 38 / Real.pi := by
          rw [lt_div_iff₀ hpi_pos]; linarith
        linarith
      have hle : (m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L) ≤ (r : ℝ) := Nat.le_ceil _
      have : (8 : ℝ) < (r : ℝ) := lt_of_lt_of_le harg_gt hle
      exact_mod_cast this.le
    have hr_ne : r ≠ 0 := by omega
    have hr_le20 : r ≤ 20 := by
      have harg_le : (m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L) ≤ 20 := by
        have h1 : (m : ℝ) * (Real.log (80 / (2 * Real.pi)) / L) ≤ (20 * L / Real.pi) * (3 / L) := by
          refine mul_le_mul hm_le ?_ (div_nonneg (by linarith [hlog_b.1]) hL_pos.le) (by positivity)
          exact div_le_div_of_nonneg_right hlog_b.2.le hL_pos.le
        have h2 : (20 * L / Real.pi) * (3 / L) = 60 / Real.pi := by field_simp [hL_pos.ne']; ring
        have h3 : 60 / Real.pi ≤ 20 := by
          rw [div_le_iff₀ hpi_pos]; linarith
        linarith
      exact Nat.ceil_le.mpr harg_le
    -- Step 1: p S = 0 whenever r < S.card (rank of K ≤ r)
    have hp_zero_of_gt : ∀ S : Finset (Fin m), r < S.card → p S = 0 := by
      intro S hS
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hS)
      have hdet0 : Matrix.det (fun i j : A => K i.1 j.1) = 0 := by
        let U : Matrix A (Fin r) ℂ := Matrix.of fun i t =>
          ((d i.1 : ℝ) : ℂ) * (1 / (m : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (i.1.1 : ℝ) / (m : ℝ) : ℝ) : ℂ))
        let V : Matrix (Fin r) A ℂ := Matrix.of fun t j =>
          ((d j.1 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (j.1.1 : ℝ) / (m : ℝ) : ℝ) : ℂ))
        have hfac : (Matrix.of fun i j : A => K i.1 j.1) = U * V := by
          ext i j
          simp only [Matrix.of_apply, Matrix.mul_apply, U, V, hK_def, hP_def]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (i.1.1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (j.1.1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1.1 : ℝ) - (j.1.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
          calc
            (d i.1 : ℂ) * ((1 / (m : ℂ)) *
                Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1.1 : ℝ) - (j.1.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) *
                (d j.1 : ℂ)
                = (d i.1 : ℂ) * (1 / (m : ℂ)) * (d j.1 : ℂ) *
                    Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((i.1.1 : ℝ) - (j.1.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) := by ring
            _ = (d i.1 : ℂ) * (1 / (m : ℂ)) *
                  Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (i.1.1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) *
                  ((d j.1 : ℂ) *
                    Complex.exp (-Complex.I * ((2 * Real.pi * (t.1 : ℝ) * (j.1.1 : ℝ) / (m : ℝ) : ℝ) : ℂ))) := by
                  rw [← hexp]; ring
        have hcard_lt : Fintype.card (Fin r) < Fintype.card A := by
          rw [Fintype.card_fin, Fintype.card_coe, hAcard]
          omega
        change (Matrix.of fun i j : A => K i.1 j.1).det = 0
        rw [hfac]
        exact K051Aux.det_mul_rect_eq_zero_of_card_lt hcard_lt U V
      have hsum0 : (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => A ⊆ S'), p S') = 0 := by
        rw [hdpp A, hdet0, Complex.zero_re]
      have hle : p S ≤ ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => A ⊆ S'), p S' :=
        Finset.single_le_sum (fun S' _ => hp_nonneg S')
          (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hAS⟩)
      linarith [hp_nonneg S]
    -- Step 2: Double-counting identity for 8-element subsets of W
    have hdouble : (∑ A ∈ W.powersetCard 8, (Matrix.det (fun i j : A => K i.1 j.1)).re) ≤
        (Nat.choose 20 8 : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => 8 ≤ (S ∩ W).card), p S := by
      have hswap : (∑ A ∈ W.powersetCard 8, (Matrix.det (fun i j : A => K i.1 j.1)).re) =
          ∑ S : Finset (Fin m), p S * (Nat.choose (S ∩ W).card 8 : ℝ) := by
        have h1 : (∑ A ∈ W.powersetCard 8, (Matrix.det (fun i j : A => K i.1 j.1)).re) =
            ∑ A ∈ W.powersetCard 8, ∑ S : Finset (Fin m), if A ⊆ S then p S else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← hdpp A, Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : (W.powersetCard 8).filter (fun A => A ⊆ S) = (S ∩ W).powersetCard 8 := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
          tauto
        rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
      rw [hswap, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases h8 : 8 ≤ (S ∩ W).card
      · simp only [h8, ↓reduceIte]
        by_cases hgt : r < S.card
        · rw [hp_zero_of_gt S hgt, zero_mul, mul_zero]
        · have hle20 : (S ∩ W).card ≤ 20 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
          have hch : (Nat.choose (S ∩ W).card 8 : ℝ) ≤ (Nat.choose 20 8 : ℝ) := by
            exact_mod_cast Nat.choose_le_choose 8 hle20
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hch (hp_nonneg S)
      · simp only [h8, ↓reduceIte]
        have hch0 : Nat.choose (S ∩ W).card 8 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
    -- Step 3: 8 disjoint subintervals I_0, ..., I_7 ⊆ W
    let I : Fin 8 → Finset (Fin m) := fun k =>
      W.filter fun a => 49 + (2 * (k.1 : ℝ)) / 8 ≤ γ a ∧ γ a ≤ 49 + (2 * (k.1 : ℝ) + 1) / 8
    have hI_card : ∀ k : Fin 8, L / 100 ≤ ((I k).card : ℝ) := by
      intro k
      let lo : ℕ := ⌈(9 + (2 * (k.1 : ℝ)) / 8) * L / (2 * Real.pi)⌉₊
      let hi : ℕ := ⌊(9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi)⌋₊
      have hk7 : (k.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ k.2
      have hhi_lt_m : hi < m := by
        have h1 : (hi : ℝ) ≤ (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) :=
          Nat.floor_le (by positivity)
        have h2 : (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) ≤ 11 * L / (2 * Real.pi) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        have h3 : 11 * L / (2 * Real.pi) < 19 * L / Real.pi := by
          have : 19 * L / Real.pi - 11 * L / (2 * Real.pi) = 27 * L / (2 * Real.pi) := by ring
          have : (0 : ℝ) < 27 * L / (2 * Real.pi) := by positivity
          linarith
        have h4 : (hi : ℝ) < (m : ℝ) := lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le h3 hm_ge)
        exact_mod_cast h4
      have hlo_le_hi : lo ≤ hi := by
        have hlo_lt : (lo : ℝ) < (9 + (2 * (k.1 : ℝ)) / 8) * L / (2 * Real.pi) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hhi_gt : (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) - 1 < (hi : ℝ) := by
          linarith [Nat.lt_floor_add_one ((9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi))]
        have hdiff : (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) -
            (9 + (2 * (k.1 : ℝ)) / 8) * L / (2 * Real.pi) = L / (16 * Real.pi) := by ring
        have hL16 : (10 : ℝ) ≤ L / (16 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
        exact_mod_cast this
      let f_emb : ℕ → Fin m := fun j => if hj : j < m then ⟨j, hj⟩ else ⟨0, hm1⟩
      have hsub : (Finset.Icc lo hi).image f_emb ⊆ I k := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        rw [Finset.mem_Icc] at hj
        have hjm : j < m := lt_of_le_of_lt hj.2 hhi_lt_m
        have hf_eq : f_emb j = ⟨j, hjm⟩ := by simp only [f_emb, hjm, ↓reduceDIte]
        rw [hf_eq]
        have hj_lo : (9 + (2 * (k.1 : ℝ)) / 8) * L / (2 * Real.pi) ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (show (lo : ℝ) ≤ (j : ℝ) by exact_mod_cast hj.1)
        have hj_hi : (j : ℝ) ≤ (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) :=
          (by exact_mod_cast hj.2 : (j : ℝ) ≤ (hi : ℝ)).trans (Nat.floor_le (by positivity))
        have hγ_lo : 49 + (2 * (k.1 : ℝ)) / 8 ≤ γ ⟨j, hjm⟩ := by
          dsimp only [γ]
          have hmul : (9 + (2 * (k.1 : ℝ)) / 8) ≤ 2 * Real.pi * (j : ℝ) / L := by
            rw [le_div_iff₀ hL_pos]
            rw [div_le_iff₀ (by positivity)] at hj_lo
            linarith
          linarith
        have hγ_hi : γ ⟨j, hjm⟩ ≤ 49 + (2 * (k.1 : ℝ) + 1) / 8 := by
          dsimp only [γ]
          have hmul : 2 * Real.pi * (j : ℝ) / L ≤ (9 + (2 * (k.1 : ℝ) + 1) / 8) := by
            rw [div_le_iff₀ hL_pos]
            rw [le_div_iff₀ (by positivity)] at hj_hi
            linarith
          linarith
        have hWmem : (⟨j, hjm⟩ : Fin m) ∈ W := by
          rw [hW_def, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · linarith [show (0 : ℝ) ≤ (2 * (k.1 : ℝ)) / 8 by positivity]
          · linarith
        exact Finset.mem_filter.mpr ⟨hWmem, hγ_lo, hγ_hi⟩
      have hinj : Set.InjOn f_emb (Finset.Icc lo hi : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < m := lt_of_le_of_lt (Finset.mem_Icc.mp hj₁).2 hhi_lt_m
        have h2 : j₂ < m := lt_of_le_of_lt (Finset.mem_Icc.mp hj₂).2 hhi_lt_m
        simp only [f_emb, h1, h2, ↓reduceDIte] at heq
        exact congrArg Fin.val heq
      have hcard_ge : (hi + 1 - lo : ℕ) ≤ (I k).card := by
        calc
          hi + 1 - lo = (Finset.Icc lo hi).card := (Nat.card_Icc lo hi).symm
          _ = ((Finset.Icc lo hi).image f_emb).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (I k).card := Finset.card_le_card hsub
      have hcard_R : (hi : ℝ) + 1 - (lo : ℝ) ≤ ((I k).card : ℝ) := by
        have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hcard_ge
      have hlo_lt : (lo : ℝ) < (9 + (2 * (k.1 : ℝ)) / 8) * L / (2 * Real.pi) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hhi_gt : (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) - 1 < (hi : ℝ) := by
        linarith [Nat.lt_floor_add_one ((9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi))]
      have hdiff : (9 + (2 * (k.1 : ℝ) + 1) / 8) * L / (2 * Real.pi) -
          (9 + (2 * (k.1 : ℝ)) / 8) * L / (2 * Real.pi) = L / (16 * Real.pi) := by ring
      have hL64 : L / 64 ≤ L / (16 * Real.pi) := by
        exact div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
      linarith
    -- Step 4: Lower bound (det K_A).re for each tuple a ∈ Π k, I k
    let Tuples : Finset (Fin 8 → Fin m) := Fintype.piFinset I
    have hT_card : (L / 100) ^ 8 ≤ (Tuples.card : ℝ) := by
      have h1 : (Tuples.card : ℝ) = ∏ k : Fin 8, ((I k).card : ℝ) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
      rw [h1]
      have h2 : (L / 100) ^ 8 = ∏ _k : Fin 8, (L / 100) := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [h2]
      exact K051Aux.prod_le_prod_nonneg Finset.univ (fun _ _ => by positivity) (fun k _ => hI_card k)
    have htuple_strict : ∀ a ∈ Tuples, StrictMono a := by
      intro a ha i j hij
      have hi : a i ∈ I i := Fintype.mem_piFinset.mp ha i
      have hj : a j ∈ I j := Fintype.mem_piFinset.mp ha j
      have hγi : γ (a i) ≤ 49 + (2 * (i.1 : ℝ) + 1) / 8 := (Finset.mem_filter.mp hi).2.2
      have hγj : 49 + (2 * (j.1 : ℝ)) / 8 ≤ γ (a j) := (Finset.mem_filter.mp hj).2.1
      have hij_R : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      have hγ_lt : γ (a i) < γ (a j) := by linarith
      dsimp only [γ] at hγ_lt
      have hval_lt : ((a i).1 : ℝ) < ((a j).1 : ℝ) := by
        have h2 : 2 * Real.pi * ((a i).1 : ℝ) / L < 2 * Real.pi * ((a j).1 : ℝ) / L := by linarith
        have h3 := (div_lt_div_iff_of_pos_right hL_pos).mp h2
        nlinarith [hpi_pos]
      exact_mod_cast hval_lt
    have hdet_tuple : ∀ a ∈ Tuples,
        (1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56 ≤
          (Matrix.det (fun i j : (Finset.univ.image a) => K i.1 j.1)).re := by
      intro a ha
      have ha_strict : StrictMono a := htuple_strict a ha
      have ha_inj : Function.Injective a := ha_strict.injective
      let z : Fin 8 → ℂ := fun k =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ((a k).1 : ℝ) / (m : ℝ) : ℝ) : ℂ))
      let V : Matrix (Fin r) (Fin 8) ℂ := Matrix.of fun t k => (z k) ^ t.1
      have hdet_re : (Matrix.det (fun i j : (Finset.univ.image a) => K i.1 j.1)).re =
          (∏ i : Fin 8, (d (a i)) ^ 2 / (m : ℝ)) * (Vᴴ * V).det.re :=
        K051Aux.det_K_tuple_eq d a ha_inj
      rw [hdet_re]
      have hpref_ge : (1 / (20 * L)) ^ 8 ≤ ∏ i : Fin 8, (d (a i)) ^ 2 / (m : ℝ) := by
        have hpow : (1 / (20 * L)) ^ 8 = ∏ _i : Fin 8, (1 / (20 * L)) := by
          rw [Finset.prod_const, Finset.card_fin]
        rw [hpow]
        refine K051Aux.prod_le_prod_nonneg Finset.univ (fun _ _ => by positivity) fun k _ => ?_
        have hkW : a k ∈ W := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha k)).1
        have hγ49 : 49 ≤ γ (a k) := (Finset.mem_filter.mp hkW).2.1
        have hlog1 : 1 ≤ Real.log (γ (a k) / (2 * Real.pi)) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hdiv6 : (6 : ℝ) ≤ γ (a k) / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        have hρ_ge : 1 / L ≤ ρ (a k) := by
          dsimp only [ρ]
          exact div_le_div_of_nonneg_right hlog1 hL_pos.le
        have hρ_nonneg : 0 ≤ ρ (a k) := le_trans (by positivity) hρ_ge
        have hd_sq : (d (a k)) ^ 2 / (m : ℝ) = ρ (a k) / (r : ℝ) := by
          dsimp only [d]
          simp only [hr_ne, ↓reduceIte]
          rw [Real.sq_sqrt (by positivity)]
          field_simp [hm_pos_R.ne', show (r : ℝ) ≠ 0 by exact_mod_cast hr_ne]
        rw [hd_sq]
        have hr20R : (r : ℝ) ≤ 20 := by exact_mod_cast hr_le20
        have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        calc
          1 / (20 * L) = (1 / L) / 20 := by ring
          _ ≤ ρ (a k) / 20 := div_le_div_of_nonneg_right hρ_ge (by norm_num)
          _ ≤ ρ (a k) / (r : ℝ) := div_le_div_of_nonneg_left hρ_nonneg hr_posR hr20R
      have hcb := K051Aux.det_conjTranspose_mul_re_ge hr_ge8 V
      have hvand_eq : Matrix.det (Matrix.of fun i j : Fin 8 => V ⟨i.1, lt_of_lt_of_le i.2 hr_ge8⟩ j) =
          (Matrix.vandermonde z).det := by
        rw [← Matrix.det_transpose]
        congr 1
      rw [hvand_eq, Matrix.det_vandermonde] at hcb
      have hvand_norm : (1 / 200 : ℝ) ^ 28 ≤ ‖∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (z j - z i)‖ := by
        rw [norm_prod]
        simp_rw [norm_prod]
        have hconst : (1 / 200 : ℝ) ^ 28 = ∏ i : Fin 8, ∏ _j ∈ Finset.Ioi i, (1 / 200 : ℝ) := by
          norm_num [Fin.prod_univ_eight, Finset.prod_const]
        rw [hconst]
        refine K051Aux.prod_le_prod_nonneg Finset.univ (fun _ _ => by positivity) fun i _ => ?_
        refine K051Aux.prod_le_prod_nonneg (Finset.Ioi i) (fun _ _ => by positivity) fun j hj => ?_
        have hij : i < j := Finset.mem_Ioi.mp hj
        have hi : a i ∈ I i := Fintype.mem_piFinset.mp ha i
        have hjI : a j ∈ I j := Fintype.mem_piFinset.mp ha j
        have hγi_lo : 49 ≤ γ (a i) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1
        have hγi_hi : γ (a i) ≤ 49 + (2 * (i.1 : ℝ) + 1) / 8 := (Finset.mem_filter.mp hi).2.2
        have hγj_lo : 49 + (2 * (j.1 : ℝ)) / 8 ≤ γ (a j) := (Finset.mem_filter.mp hjI).2.1
        have hγj_hi : γ (a j) ≤ 51 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjI).1).2.2
        have hij_R : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
        have hγdiff_lo : (1 / 8 : ℝ) ≤ γ (a j) - γ (a i) := by linarith
        have hγdiff_hi : γ (a j) - γ (a i) ≤ 2 := by linarith
        have hγdiff_eq : γ (a j) - γ (a i) = 2 * Real.pi * (((a j).1 : ℝ) - ((a i).1 : ℝ)) / L := by
          dsimp only [γ]; ring
        set θ : ℝ := 2 * Real.pi * (((a j).1 : ℝ) - ((a i).1 : ℝ)) / (m : ℝ) with hθ_def
        have hθ_eq : θ = (γ (a j) - γ (a i)) * (L / (m : ℝ)) := by
          rw [hθ_def, hγdiff_eq]; field_simp [hL_pos.ne', hm_pos_R.ne']
        have hθ_lo : (1 / 100 : ℝ) ≤ θ := by
          rw [hθ_eq]
          have hLm : Real.pi / 20 ≤ L / (m : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hm_pos_R]
            have := (le_div_iff₀ hpi_pos).mp hm_le
            linarith
          have h1 : (1 / 8 : ℝ) * (Real.pi / 20) ≤ (γ (a j) - γ (a i)) * (L / (m : ℝ)) :=
            mul_le_mul hγdiff_lo hLm (by positivity) (by linarith)
          linarith
        have hθ_hi : θ ≤ 1 / 2 := by
          rw [hθ_eq]
          have hLm : L / (m : ℝ) ≤ Real.pi / 19 := by
            rw [div_le_div_iff₀ hm_pos_R (by norm_num)]
            have := (div_le_iff₀ hpi_pos).mp hm_ge
            linarith
          have h1 : (γ (a j) - γ (a i)) * (L / (m : ℝ)) ≤ 2 * (Real.pi / 19) :=
            mul_le_mul hγdiff_hi hLm (by positivity) (by norm_num)
          linarith
        have hnorm_diff : ‖z j - z i‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
          have hfac : z j - z i = z j * (1 - Complex.exp (Complex.I * (θ : ℂ))) := by
            dsimp only [z]
            rw [mul_sub, mul_one, ← Complex.exp_add]
            have hexp_eq : Complex.exp (-Complex.I * ((2 * Real.pi * ((a j).1 : ℝ) / (m : ℝ) : ℝ) : ℂ) +
                Complex.I * (θ : ℂ)) =
                Complex.exp (-Complex.I * ((2 * Real.pi * ((a i).1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
              refine congrArg Complex.exp ?_
              rw [hθ_def]; push_cast; ring
            rw [hexp_eq]
          rw [hfac, norm_mul]
          have hzj_norm : ‖z j‖ = 1 := by
            dsimp only [z]
            have : -Complex.I * ((2 * Real.pi * ((a j).1 : ℝ) / (m : ℝ) : ℝ) : ℂ) =
                ((-(2 * Real.pi * ((a j).1 : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hzj_norm, one_mul, norm_sub_rev]
        rw [hnorm_diff]
        have hsin := K051Aux.norm_exp_I_sub_one_ge (by linarith) hθ_hi
        linarith
      have hvand_sq : (1 / 200 : ℝ) ^ 56 ≤ (Vᴴ * V).det.re := by
        have hsq : ((1 / 200 : ℝ) ^ 28) ^ 2 ≤ ‖∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (z j - z i)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hvand_norm 2
        have hpow56 : ((1 / 200 : ℝ) ^ 28) ^ 2 = (1 / 200 : ℝ) ^ 56 := by ring
        linarith
      exact mul_le_mul hpref_ge hvand_sq (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    -- Step 5: Sum over all tuples injected into W.powersetCard 8
    let toSet : (Fin 8 → Fin m) → Finset (Fin m) := fun a => Finset.univ.image a
    have htoSet_maps : ∀ a ∈ Tuples, toSet a ∈ W.powersetCard 8 := by
      intro a ha
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha k)).1
      · rw [Finset.card_image_of_injective _ (htuple_strict a ha).injective, Finset.card_fin]
    have htoSet_inj : Set.InjOn toSet (Tuples : Set (Fin 8 → Fin m)) := by
      intro a ha b hb heq
      have hSa : StrictMono a := htuple_strict a ha
      have hSb : StrictMono b := htuple_strict b hb
      ext k
      have heq_range : Set.range a = Set.range b := by
        have h1 : (toSet a : Set (Fin m)) = Set.range a := by simp [toSet]
        have h2 : (toSet b : Set (Fin m)) = Set.range b := by simp [toSet]
        rw [← h1, ← h2, heq]
      have hmono_eq : a = b := by
        have hmem_a : ∀ i : Fin 8, a i ∈ toSet b := fun i => by
          rw [← heq]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
        have hmem_b : ∀ i : Fin 8, b i ∈ toSet a := fun i => by
          rw [heq]; exact Finset.mem_image_of_mem b (Finset.mem_univ i)
        -- Two strictly monotone maps Fin 8 → Fin m with the same image are equal
        have hcard_lt : ∀ (f : Fin 8 → Fin m), StrictMono f → ∀ i : Fin 8,
            ((toSet f).filter (fun x => x < f i)).card = i.1 := by
          intro f hf i
          have hfilt : (toSet f).filter (fun x => x < f i) =
              (Finset.univ.filter (fun j : Fin 8 => j < i)).image f := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, toSet]
            constructor
            · rintro ⟨⟨j, rfl⟩, hlt⟩
              exact ⟨j, hf.lt_iff_lt.mp hlt, rfl⟩
            · rintro ⟨j, hlt, rfl⟩
              exact ⟨⟨j, rfl⟩, hf hlt⟩
          rw [hfilt, Finset.card_image_of_injective _ hf.injective]
          have hfin : (Finset.univ.filter (fun j : Fin 8 => j < i)).card = i.1 := by
            have hbi : Finset.univ.filter (fun j : Fin 8 => j < i) =
                (Finset.range i.1).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.2⟩) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hji; exact ⟨j.1, hji, Fin.ext rfl⟩
              · rintro ⟨n, hn, hjn⟩; rw [← hjn]; exact hn
            rw [hbi, Finset.card_image_of_injective]
            · simp
            · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
          exact hfin
        funext i
        rcases Finset.mem_image.mp (hmem_a i) with ⟨j, _, hbj⟩
        have hij : j.1 = i.1 := by
          have h1 := hcard_lt b hSb j
          have h2 := hcard_lt a hSa i
          rw [hbj, ← heq] at h1
          omega
        have hjeq : j = i := Fin.ext hij
        rw [← hbj, hjeq]
      rw [hmono_eq]
    have hdet_nonneg : ∀ A : Finset (Fin m), 0 ≤ (Matrix.det (fun i j : A => K i.1 j.1)).re := by
      intro A
      rw [← hdpp A]
      exact Finset.sum_nonneg fun S _ => hp_nonneg S
    have hsum_ge : (1 / 2000 : ℝ) ^ 8 * (1 / 200 : ℝ) ^ 56 ≤
        ∑ A ∈ W.powersetCard 8, (Matrix.det (fun i j : A => K i.1 j.1)).re := by
      have hsub_sum : (∑ A ∈ Tuples.image toSet, (Matrix.det (fun i j : A => K i.1 j.1)).re) ≤
          ∑ A ∈ W.powersetCard 8, (Matrix.det (fun i j : A => K i.1 j.1)).re := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ => hdet_nonneg A)
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨a, ha, rfl⟩
        exact htoSet_maps a ha
      rw [Finset.sum_image htoSet_inj] at hsub_sum
      have hlow : (Tuples.card : ℝ) * ((1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56) ≤
          ∑ a ∈ Tuples, (Matrix.det (fun i j : toSet a => K i.1 j.1)).re := by
        calc
          (Tuples.card : ℝ) * ((1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56)
              = ∑ _a ∈ Tuples, ((1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ Tuples, (Matrix.det (fun i j : toSet a => K i.1 j.1)).re :=
                Finset.sum_le_sum fun a ha => hdet_tuple a ha
      have hcancel : (L / 100) ^ 8 * ((1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56) =
          (1 / 2000 : ℝ) ^ 8 * (1 / 200 : ℝ) ^ 56 := by
        field_simp [hL_pos.ne']
        ring
      have hprod_le : (L / 100) ^ 8 * ((1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56) ≤
          (Tuples.card : ℝ) * ((1 / (20 * L)) ^ 8 * (1 / 200 : ℝ) ^ 56) :=
        mul_le_mul_of_nonneg_right hT_card (by positivity)
      linarith
    have hch_pos : (0 : ℝ) < (Nat.choose 20 8 : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 8 ≤ 20 by decide)
    rw [inv_mul_le_iff₀ hch_pos]
    exact hsum_ge.trans hdouble
