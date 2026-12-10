import Mathlib
namespace SmallConductorMain

theorem local_ratio {q : ℕ} (hq3 : 3 ≤ q) (hq12 : q ≤ 12) :
    ((q:ℝ)/q.totient)^2 ≤ 9 := by
  have hnum : ∀ t : Fin 13, 3 ≤ t.val → t.val ≤ 3 * t.val.totient := by decide
  have h := hnum ⟨q,by omega⟩ hq3
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<q)
  have hh : (q:ℝ)/q.totient ≤ 3 := (div_le_iff₀ hφ).mpr (by exact_mod_cast h)
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by norm_num)

theorem local_divisors {q : ℕ} (hq12 : q ≤ 12) : ∑ d ∈ q.divisors, 1/(d:ℝ) ≤ 4 := by
  have sub : q.divisors ⊆ Finset.Icc 1 12 := fun d hd => Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd,(Nat.divisor_le hd).trans hq12⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => 1/(d:ℝ)) sub (fun d _ _ => by positivity)).trans
  have h : Finset.Icc (1:ℕ) 12 = {1,2,3,4,5,6,7,8,9,10,11,12} := by decide
  rw [h]; norm_num [Finset.sum_insert]

open scoped Classical in
theorem local_count (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤ q := by
  classical
  have h := Finset.card_le_univ (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h.trans q.totient_le

theorem exp_bound : Real.exp 20 ≤ 500000000 := by
  calc
    _ = (Real.exp 1)^20 := by norm_num [← Real.exp_nat_mul]
    _ ≤ (272/100:ℝ)^20 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem normalized {x t s : ℝ} (hx : 4000000000000000000 ≤ x) (ht : 0 < t)
    (hφ : x/t ≤ 8*x^(1/160:ℝ)) (hs : s ≤ 27000000000000*(1+Real.log x)) : s/t ≤ 1/256 := by
  let Z : ℝ := 2800000000000000000
  let y := x^(159/160:ℝ)
  have hx0 : 0<x := by linarith
  have hZ : Z ≤ y := by
    calc
      _ ≤ ((4000000000000000000:ℝ)^159)^(1/160:ℝ) := by
        rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num [Z]) (by positivity) (by norm_num)]
        norm_num [Z]
      _ ≤ (x^159)^(1/160:ℝ) := Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) hx _) (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul hx0.le]; norm_num [y]
  have hZ0 : 0<Z := by norm_num [Z]
  have hy0 := hZ0.trans_le hZ
  have hlogZ : Real.log Z ≤ 44 := by
    apply (Real.log_le_iff_le_exp hZ0).2
    calc
      _ ≤ (27/10:ℝ)^44 := by norm_num [Z]
      _ ≤ (Real.exp 1)^44 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by norm_num [← Real.exp_nat_mul]
  have hr := Real.log_le_sub_one_of_pos (div_pos hy0 hZ0)
  rw [Real.log_div hy0.ne' hZ0.ne'] at hr
  have hyr : 1 ≤ y/Z := (one_le_div hZ0).mpr hZ
  have hlogy : Real.log y = (159/160)*Real.log x := Real.log_rpow hx0 _
  have hscale : 1+Real.log x ≤ 47*(y/Z) := by linarith only [hlogZ,hr,hyr,hlogy]
  have hxy : x = y*x^(1/160:ℝ) := by
    dsimp only [y]; rw [← Real.rpow_add hx0]; norm_num
  have hyt : y ≤ 8*t := by
    apply le_of_mul_le_mul_right (a:=x^(1/160:ℝ)) _ (Real.rpow_pos_of_pos hx0 _)
    calc
      _ = x := hxy.symm
      _ ≤ 8*x^(1/160:ℝ)*t := (div_le_iff₀ ht).1 hφ
      _ = _ := by ring
  apply (div_le_iff₀ ht).2
  dsimp only [Z] at hscale
  linarith only [hscale,hyt,hs,ht]
end SmallConductorMain
