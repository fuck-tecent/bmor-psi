import Conjectures.Goldbach.Ogp02GowersShort.Cubes

noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

def twistSum (X : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, f n * Complex.exp (((2 * Real.pi * (α * n) : ℝ) : ℂ) * Complex.I)

section
variable {R : ℕ} [NeZero R]

def corr (w : ZMod R → ℂ) (h : ZMod R) :=
  ∑ x, w (x+h) * star (w x)

omit [NeZero R] in
theorem square_prod (w : ZMod R → ℂ) (x h k : ZMod R) :
    ∏ ε : Fin 2 → Bool, factor w x ![h,k] ε =
      star (w (x+h) * star (w x)) * (w (x+k+h) * star (w (x+k))) := by
  rw [← (finTwoArrowEquiv Bool).symm.prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change factor w x ![h,k] ![true,true] * factor w x ![h,k] ![true,false] *
    (factor w x ![h,k] ![false,true] * factor w x ![h,k] ![false,false]) = _
  have htt : ¬Odd (support ![true,true]).card := by decide
  have htf : Odd (support ![true,false]).card := by decide
  have hft : Odd (support ![false,true]).card := by decide
  have hff : ¬Odd (support ![false,false]).card := by decide
  simp only [factor,ite_eq_left htf,ite_eq_left hft,ite_eq_right htt,ite_eq_right hff,vertex,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ite_false,
    ite_true, add_zero, zero_add, star_mul', star_star]
  rw [show x + (h+k) = x+k+h by abel]
  ring

theorem square_total (w : ZMod R → ℂ) :
    cyclicTotal 2 w = ((∑ h, ‖corr w h‖ ^ 2 : ℝ) : ℂ) := by
  have hh (x : ZMod R) :
      (∑ v : Fin 2 → ZMod R, ∏ ε, factor w x v ε) =
      ∑ h, ∑ k, star (w (x+h) * star (w x)) * (w (x+k+h) * star (w (x+k))) := by
    rw [← (finTwoArrowEquiv (ZMod R)).symm.sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun h _ => sum_congr rfl fun k _ => square_prod w x h k
  unfold cyclicTotal
  simp_rw [hh]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm, ← Complex.star_def]
  unfold corr
  rw [star_sum, sum_mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun k => rfl)

theorem corr_dft (w : ZMod R → ℂ) (k : ZMod R) :
    ZMod.dft (corr w) k = ((‖ZMod.dft w k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm, ← Complex.star_def]
  simp only [ZMod.dft_apply, smul_eq_mul, corr, star_sum, star_mul']
  rw [sum_mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => ?_)
  change ZMod.stdAddChar (-(h*k)) * (w (x+h) * star (w x)) =
    star (ZMod.stdAddChar (-(x*k))) * star (w x) * (ZMod.stdAddChar (-((x+h)*k)) * w (x+h))
  have hid : ZMod.stdAddChar (-(h*k)) =
      star (ZMod.stdAddChar (-(x*k))) * ZMod.stdAddChar (-((x+h)*k)) := by
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hid]
  ring

theorem parseval (w : ZMod R → ℂ) :
    (∑ k, ‖ZMod.dft w k‖ ^ 2) = (R:ℝ) * ∑ x, ‖w x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← corr_dft]
  rw [← ZMod.dft_apply_zero, ZMod.dft_dft, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [smul_eq_mul, neg_zero, corr, Complex.ofReal_sum, add_zero, Complex.star_def,
    Complex.mul_conj, Complex.sq_norm]

theorem fourth (w : ZMod R → ℂ) :
    (∑ k, ‖ZMod.dft w k‖ ^ 4) = (R:ℝ) * ‖cyclicTotal 2 w‖ := by
  rw [square_total, Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), ← parseval]
  refine sum_congr rfl fun k _ => ?_
  rw [corr_dft,Complex.norm_of_nonneg (sq_nonneg _)]
  ring

theorem exists_max_coeff (w : ZMod R → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ∃ k, ‖cyclicTotal 2 w‖ ≤ R * ‖ZMod.dft w k‖ ^ 2 := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun k => ‖ZMod.dft w k‖) univ_nonempty
  have hr : (0:ℝ) < R := by exact_mod_cast (NeZero.pos R)
  have hmass : (∑ x, ‖w x‖ ^ 2) ≤ (R:ℝ) := by
    calc
      _ ≤ ∑ _x : ZMod R, (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hw x) 2
      _ = _ := by simp [ZMod.card]
  refine ⟨k, (mul_le_mul_iff_right₀ hr).mp ?_⟩
  rw [← fourth]
  calc
    _ ≤ ∑ j, ‖ZMod.dft w k‖ ^ 2 * ‖ZMod.dft w j‖ ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      rw [show ‖ZMod.dft w j‖ ^ 4 = ‖ZMod.dft w j‖ ^ 2 * ‖ZMod.dft w j‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk j hj) 2) (sq_nonneg _)
    _ = ‖ZMod.dft w k‖ ^ 2 * (R * ∑ x, ‖w x‖ ^ 2) := by rw [← mul_sum, parseval]
    _ ≤ ‖ZMod.dft w k‖ ^ 2 * (R * (R:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hr.le) (sq_nonneg _)
    _ = _ := by ring

theorem zero_dft {X : ℕ} (h : X < R) (f : ℕ → ℂ) (k : ZMod R) :
    ZMod.dft (zeroMod X f) k = twistSum X f (-((k.val:ℝ) / R)) := by
  let S := (univ : Finset (ZMod R)).filter fun x => 1 ≤ x.val ∧ x.val ≤ X
  have hs : ∀ x : ZMod R, x ∈ S ↔ 1 ≤ x.val ∧ x.val ≤ X :=
    fun x => mem_filter.trans (and_iff_right (mem_univ _))
  rw [ZMod.dft_apply]
  refine (sum_subset (subset_univ S) ?_).symm.trans ?_
  · intro x _ hx
    rw [hs] at hx
    simp only [zeroMod,ite_eq_right hx,smul_zero]
  unfold twistSum
  refine sum_nbij' ZMod.val (fun n => (n : ZMod R))
    (fun x hx => mem_Icc.mpr ((hs x).mp hx)) ?_ (fun _ _ => ZMod.natCast_zmod_val _)
    (fun n hn => ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt h)) ?_
  · intro n hn
    rw [hs, ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt h)]
    exact mem_Icc.mp hn
  · intro x hx
    rw [zeroMod,ite_eq_left ((hs x).mp hx),smul_eq_mul,mul_comm]
    congr 1
    have ha : -(x*k) = ((-((x.val:ℤ)*k.val) : ℤ) : ZMod R) := by
      simp only [Int.cast_neg,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [ha,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring

end

theorem fourier_extract {X : ℕ} {f : ℕ → ℂ} {η : ℝ} (hX : 1 ≤ X)
    (hf : B f) (hη : 0 < η) (hu : η ≤ U 2 X f)
    [NeZero (5*X)] (ht : total 2 X f = cyclicTotal 2 (zeroMod (R := 5*X) X f)) :
    ∃ α : ℝ, η ^ 2 * X / 16 ≤ ‖twistSum X f α‖ := by
  obtain ⟨k,hk⟩ := exists_max_coeff (zeroMod (R := 5*X) X f) (zeroMod_bound hf)
  have hh := (large_total hX hη.le hu).trans (ht ▸ hk : ‖total 2 X f‖ ≤ _)
  rw [zero_dft (by omega)] at hh
  refine ⟨-((k.val:ℝ)/((5*X:ℕ):ℝ)), ?_⟩
  norm_num at hh ⊢
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 5*X by positivity)).mp
  nlinarith only [hh, show 0 ≤ η ^ 4 * (X:ℝ) ^ 3 by positivity]

end OGPWindow
