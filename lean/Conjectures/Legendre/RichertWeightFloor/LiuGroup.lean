import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearDyadic

section LiuGroupCorePart

open Finset IwaniecLaborde MeasureTheory

namespace LegendreFloor.Bilinear

noncomputable section

def liuHset (H : ℕ) : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0)

def liuSum (M N H : ℕ) (a b : ℕ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc M (2*M), ∑ n ∈ Finset.Ioc N (2*N), ∑ h ∈ liuHset H,
    ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
      eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))

def liuDiag (M N H r : ℕ) (b : ℕ → ℝ) : ℂ :=
  ∑ n₁ ∈ Finset.Ioc N (2*N), ∑ n₂ ∈ Finset.Ioc N (2*N),
    ∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H,
      if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
        ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r M 0
      else 0

def liuPos (M N H r : ℕ) (b : ℕ → ℝ) (ξ B : ℝ) : ℂ :=
  ∑ n₁ ∈ Finset.Ioc N (2*N), ∑ n₂ ∈ Finset.Ioc N (2*N),
    ∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H,
      if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
        ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
          ((max 0 (1 - B * ((h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ))) : ℝ) : ℂ) *
          phiSumBR r M (((h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ)) * ξ)
      else 0

def liuW (H n₁ n₂ : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖

theorem liu_diff_eq {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (h₁ h₂ : ℤ) :
    (h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ) =
      ((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) : ℤ) : ℝ) / ((n₁ : ℝ)*(n₂ : ℝ)) := by
  push_cast
  field_simp

end

end LegendreFloor.Bilinear

end LiuGroupCorePart

section LiuGroupAbelPart

open Finset

namespace LegendreFloor.Bilinear

noncomputable section

theorem liu_prefix_weight {K : ℕ} {w : ℕ → ℝ} {z : ℕ → ℂ} {U : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw' : Antitone w) (hw1 : w 1 ≤ 1)
    (hU : ∀ k ≤ K, ‖∑ j ∈ Finset.Icc 1 k, z j‖ ≤ U) :
    ‖∑ k ∈ Finset.Icc 1 K, (w k : ℂ) * z k‖ ≤ U := by
  let A (k : ℕ) : ℂ := ∑ j ∈ Finset.Ioc 0 k, z j
  have hset (k : ℕ) : Ioc 0 k = Icc 1 k := by ext j; simp only [mem_Ioc, mem_Icc]; omega
  have hA (k : ℕ) (hk : k ≤ K) : ‖A k‖ ≤ U := by simpa only [A, hset] using hU k hk
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hA 0 (Nat.zero_le K))
  rw [← hset]
  cases K with
  | zero => simpa using hU0
  | succ K =>
    have he (m : ℕ) :
        (∑ k ∈ Finset.Ioc 0 (m+1), (w k : ℂ) * z k) =
          (w (m+1) : ℂ) * A (m+1) +
            ∑ k ∈ Finset.Ioc 0 m, ((w k - w (k+1) : ℝ) : ℂ) * A k := by
      induction m with
      | zero => simp [A]
      | succ m ih =>
        rw [Finset.sum_Ioc_succ_top (Nat.zero_le (m+1)), ih,
          Finset.sum_Ioc_succ_top (Nat.zero_le m)]
        have hAs : A (m+1+1) = A (m+1) + z (m+1+1) := by
          exact Finset.sum_Ioc_succ_top (Nat.zero_le (m+1)) z
        rw [hAs, Complex.ofReal_sub]
        ring
    have htel (m : ℕ) : (∑ k ∈ Finset.Ioc 0 m, (w k - w (k+1))) = w 1 - w (m+1) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih]; ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    have h1 := mul_le_mul_of_nonneg_left (hA (K+1) le_rfl) (hw (K+1))
    have h2 : ‖∑ k ∈ Finset.Ioc 0 K, ((w k - w (k+1) : ℝ) : ℂ) * A k‖ ≤
        (w 1 - w (K+1)) * U := by
      refine (norm_sum_le _ _).trans ?_
      rw [← htel K, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hdk : 0 ≤ w k - w (k+1) := sub_nonneg.mpr (hw' (Nat.le_succ k))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdk]
      exact mul_le_mul_of_nonneg_left (hA k ((Finset.mem_Ioc.mp hk).2.trans (Nat.le_succ K))) hdk
    calc
      _ ≤ w (K+1) * U + (w 1 - w (K+1)) * U := add_le_add h1 h2
      _ = w 1 * U := by ring
      _ ≤ U := by simpa using mul_le_mul_of_nonneg_right hw1 hU0

end

end LegendreFloor.Bilinear

end LiuGroupAbelPart

section LiuGroupCirclePart

open Finset IwaniecLaborde MeasureTheory

namespace LegendreFloor.Bilinear

noncomputable section

private def liuCount (H n₁ n₂ : ℕ) (k : ℤ) : ℂ :=
  ∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H,
    if h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) = k then 1 else 0

private def dirProd (H n₁ n₂ : ℕ) (α : ℝ) : ℂ :=
  dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))

private theorem continuous_dirProd (H n₁ n₂ : ℕ) : Continuous (dirProd H n₁ n₂) := by
  have hd : Continuous (dirichletSum H) := by
    unfold dirichletSum
    exact continuous_finsetSum _ fun h _ => continuous_eC.comp (continuous_id.mul continuous_const)
  exact (hd.comp (continuous_id.mul continuous_const)).mul
    (hd.comp (continuous_id.neg.mul continuous_const))

private theorem liuCount_integral (H n₁ n₂ k : ℕ) :
    liuCount H n₁ n₂ k = ∫ α in (0 : ℝ)..1, dirProd H n₁ n₂ α * eC (-α * (k : ℝ)) := by
  have he (α : ℝ) : dirProd H n₁ n₂ α * eC (-α * (k : ℝ)) =
      ∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H,
        eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ))) := by
    unfold dirProd dirichletSum liuHset
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← eC_add, ← eC_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  let E := fun (h₁ h₂ : ℤ) (α : ℝ) =>
    eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ)))
  have hc (h₁ h₂ : ℤ) : Continuous (E h₁ h₂) :=
    continuous_eC.comp (continuous_id.mul continuous_const)
  change liuCount H n₁ n₂ k = ∫ α in (0 : ℝ)..1, ∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H, E h₁ h₂ α
  rw [intervalIntegral.integral_finsetSum (fun h₁ _ =>
    (continuous_finsetSum _ fun h₂ _ => hc h₁ h₂).intervalIntegrable 0 1)]
  unfold liuCount
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun h₂ _ => (hc h₁ h₂).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  dsimp only [E]
  rw [integral_eC_int]
  split_ifs <;> first | rfl | omega

private theorem liuCircle_inner {H n₁ n₂ K : ℕ} (Z : ℕ → ℂ) :
    (∑ k ∈ Icc 1 K, liuCount H n₁ n₂ k * Z k) =
      ∫ α in (0 : ℝ)..1, dirProd H n₁ n₂ α *
        ∑ k ∈ Icc 1 K, eC (-α * (k : ℝ)) * Z k := by
  have hc (k : ℕ) : Continuous (fun α : ℝ =>
      dirProd H n₁ n₂ α * (eC (-α * (k : ℝ)) * Z k)) :=
    (continuous_dirProd H n₁ n₂).mul
      ((continuous_eC.comp (continuous_id.neg.mul continuous_const)).mul continuous_const)
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc k).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [liuCount_integral, ← intervalIntegral.integral_mul_const]
  congr 1
  ext α
  ring

private theorem liuGroup_pair {M N H r n₁ n₂ : ℕ} {B ξ : ℝ}
    (hB : 0 < B) (hn₁ : n₁ ∈ Ioc N (2*N)) (hn₂ : n₂ ∈ Ioc N (2*N)) :
    let K := ⌊4 * (N : ℝ)^2 / B⌋₊
    (∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H,
      if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
        (max 0 (1 - B * ((h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ))) : ℝ) *
          phiSumBR r M (((h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ)) * ξ)
      else 0) =
    ∑ k ∈ Icc 1 K, liuCount H n₁ n₂ k *
      ((max 0 (1 - B * ((k : ℝ)/((n₁ : ℝ)*(n₂ : ℝ)))) : ℝ) *
        phiSumBR r M ((k : ℝ)*ξ/((n₁ : ℝ)*(n₂ : ℝ)))) := by
  intro K
  have hp₁ : 0 < n₁ := (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn₁).1
  have hp₂ : 0 < n₂ := (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn₂).1
  have hR₁ : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hp₁
  have hR₂ : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hp₂
  unfold liuCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc 1 K)]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 K)]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  let d := h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)
  rw [liu_diff_eq hp₁.ne' hp₂.ne']
  change (if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then _ else 0) = _
  split_ifs with ht
  · let k₀ := d.toNat
    have hk₀ : (k₀ : ℤ) = d := Int.toNat_of_nonneg (by dsimp [d]; omega)
    have hk₀pos : 1 ≤ k₀ := by dsimp [d] at hk₀; omega
    have hdcast : (d : ℝ) = (k₀ : ℝ) := by exact_mod_cast hk₀.symm
    by_cases hmem : k₀ ≤ K
    · rw [Finset.sum_eq_single k₀]
      · simp only [← show h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) = (k₀ : ℤ) from hk₀.symm,
          ↓reduceIte, one_mul]
        rw [div_mul_eq_mul_div, hdcast]
      · intro k _ hk
        have hh : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) ≠ (k : ℤ) := by dsimp [d] at hk₀; omega
        simp [hh]
      · exact fun h => (h (Finset.mem_Icc.mpr ⟨hk₀pos,hmem⟩)).elim
    · have hkR := Nat.lt_of_floor_lt (lt_of_not_ge hmem)
      have hR : 4 * (N : ℝ)^2 < (k₀ : ℝ)*B := (div_lt_iff₀ hB).mp hkR
      have hn₁R : (n₁ : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).2
      have hn₂R : (n₂ : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).2
      have hcross : (n₁ : ℝ)*(n₂ : ℝ) ≤ 4*(N : ℝ)^2 := by
        nlinarith [mul_le_mul hn₁R hn₂R hR₂.le (show 0 ≤ 2 * (N : ℝ) by positivity)]
      have hweight : 1 ≤ B * ((k₀ : ℝ)/((n₁ : ℝ)*(n₂ : ℝ))) := by
        rw [← mul_div_assoc, le_div_iff₀ (mul_pos hR₁ hR₂), one_mul, mul_comm B]
        exact hcross.trans hR.le
      rw [hdcast, max_eq_left (by linarith : 1 - B * ((k₀ : ℝ)/((n₁ : ℝ)*(n₂ : ℝ))) ≤ 0)]
      simp only [Complex.ofReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkK := (Finset.mem_Icc.mp hk).2
      have hh : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) ≠ (k : ℤ) := by dsimp [d] at hk₀; omega
      simp [hh]
  · symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hh : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) ≠ (k : ℤ) := by omega
    simp [hh]

theorem liu_pos_circle {M N H r : ℕ} {b : ℕ → ℝ} {ξ B : ℝ} {U : ℕ → ℕ → ℝ}
    (hN : 1 ≤ N) (hb : ∀ n, |b n| ≤ 1) (hB : 0 < B)
    (hU : ∀ n₁ ∈ Ioc N (2*N), ∀ n₂ ∈ Ioc N (2*N),
      ∀ k₀ ≤ ⌊4 * (N : ℝ)^2 / B⌋₊, ∀ α : ℝ,
        ‖∑ k ∈ Icc 1 k₀, eC (-α * (k : ℝ)) *
          phiSumBR r M ((k : ℝ)*ξ/((n₁ : ℝ)*(n₂ : ℝ)))‖ ≤ U n₁ n₂) :
    ‖liuPos M N H r b ξ B‖ ≤
      (∑ n₁ ∈ Ioc N (2*N), ∑ n₂ ∈ Ioc N (2*N), U n₁ n₂ * liuW H n₁ n₂) / (N : ℝ)^2 := by
  let K := ⌊4 * (N : ℝ)^2 / B⌋₊
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let inner (n₁ n₂ : ℕ) : ℂ :=
    ∑ h₁ ∈ liuHset H, ∑ h₂ ∈ liuHset H,
      if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
        (max 0 (1 - B * ((h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ))) : ℝ) *
          phiSumBR r M (((h₁ : ℝ)/(n₁ : ℝ) - (h₂ : ℝ)/(n₂ : ℝ)) * ξ)
      else 0
  have he : liuPos M N H r b ξ B =
      ∑ n₁ ∈ Ioc N (2*N), ∑ n₂ ∈ Ioc N (2*N),
        ((b n₁ * b n₂ / ((n₁ : ℝ)*(n₂ : ℝ)) : ℝ) : ℂ) * inner n₁ n₂ := by
    unfold liuPos inner
    simp_rw [Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun n₁ hn₁ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun n₂ hn₂ => ?_
  have hN₁ : (N : ℝ) ≤ n₁ := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1.le
  have hN₂ : (N : ℝ) ≤ n₂ := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).1.le
  have hnp : 0 < (n₁ : ℝ)*(n₂ : ℝ) := mul_pos (hN0.trans_le hN₁) (hN0.trans_le hN₂)
  let w (k : ℕ) : ℝ := max 0 (1 - B * ((k : ℝ)/((n₁ : ℝ)*(n₂ : ℝ))))
  let z (k : ℕ) : ℂ := phiSumBR r M ((k : ℝ)*ξ/((n₁ : ℝ)*(n₂ : ℝ)))
  let Q (α : ℝ) : ℂ := ∑ k ∈ Icc 1 K, eC (-α * (k : ℝ)) * ((w k : ℂ) * z k)
  have hnorm (α : ℝ) : ‖Q α‖ ≤ U n₁ n₂ := by
    have heq : Q α = ∑ k ∈ Icc 1 K, (w k : ℂ) * (eC (-α * (k : ℝ)) * z k) := by
      unfold Q
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    apply liu_prefix_weight (fun _ => le_max_left _ _) _ _ (fun k hk => hU n₁ hn₁ n₂ hn₂ k hk α)
    · intro i j hij
      dsimp [w]
      have h := div_le_div_of_nonneg_right (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) hnp.le
      exact max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h hB.le) _)
    · exact max_le (by norm_num) (sub_le_self _ (by positivity))
  have hrepr : inner n₁ n₂ = ∫ α in (0 : ℝ)..1, dirProd H n₁ n₂ α * Q α :=
    (liuGroup_pair hB hn₁ hn₂).trans (liuCircle_inner (fun k => (w k : ℂ)*z k))
  have hI : ‖inner n₁ n₂‖ ≤ U n₁ n₂ * liuW H n₁ n₂ := by
    rw [hrepr]
    have hi : IntervalIntegrable (fun α => U n₁ n₂ * ‖dirProd H n₁ n₂ α‖) volume 0 1 :=
      ((continuous_dirProd H n₁ n₂).norm.const_mul (U n₁ n₂)).intervalIntegrable 0 1
    have hh := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (f := fun α => dirProd H n₁ n₂ α * Q α)
      (g := fun α => U n₁ n₂ * ‖dirProd H n₁ n₂ α‖)
      (Filter.Eventually.of_forall fun α _ => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hnorm α) (norm_nonneg _)) hi
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh
  have hc : |b n₁ * b n₂ / ((n₁ : ℝ)*(n₂ : ℝ))| ≤ 1 / (N : ℝ)^2 := by
    rw [abs_div, abs_mul, abs_of_pos hnp]
    have hbb : |b n₁| * |b n₂| ≤ 1 := by
      simpa using mul_le_mul (hb n₁) (hb n₂) (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
    calc
      _ ≤ 1 / ((n₁ : ℝ)*(n₂ : ℝ)) := div_le_div_of_nonneg_right hbb hnp.le
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (by rw [pow_two]; exact mul_le_mul hN₁ hN₂ hN0.le (hN0.le.trans hN₁))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (1 / (N : ℝ)^2) * (U n₁ n₂ * liuW H n₁ n₂) :=
      mul_le_mul hc hI (norm_nonneg _) (by positivity)
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end LiuGroupCirclePart

section LiuGroupSlotsPart

open Finset MeasureTheory Set
open scoped ENNReal

namespace LegendreFloor.Bilinear

noncomputable section

def liuSlot (t : ℝ) (z : ℂ) : ℝ → ℂ := (Set.Ioc t (t+1)).indicator (fun _ => z)

def liuSlotSum {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) (y : ℝ) : ℂ :=
  ∑ i ∈ s, liuSlot (t i) (c i) y

def liuOverlap (s t : ℝ) : ℝ := max 0 (1 - |s-t|)

theorem liuOverlap_comm (s t : ℝ) : liuOverlap s t = liuOverlap t s := by
  simp only [liuOverlap, abs_sub_comm s t]

theorem liuOverlap_self (s : ℝ) : liuOverlap s s = 1 := by norm_num [liuOverlap]

theorem liuSlotSum_measurable {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) :
    Measurable (liuSlotSum s t c) := by
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

theorem liuSlotSum_norm_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) (y : ℝ) :
    ‖liuSlotSum s t c y‖ ≤ ∑ i ∈ s, ‖c i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : y ∈ Set.Ioc (t i) (t i+1)
  · simp [liuSlot, h]
  · simp [liuSlot, h]

theorem liuSlotSum_integrable {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) (l u : ℝ) :
    Integrable (liuSlotSum s t c) (volume.restrict (Set.Ioc l u)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc l u)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact Integrable.of_bound (liuSlotSum_measurable s t c).aestronglyMeasurable _
    (Filter.Eventually.of_forall (liuSlotSum_norm_le s t c))

theorem liuSlotSum_sq_integrable {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) (l u : ℝ) :
    Integrable (fun y => ‖liuSlotSum s t c y‖^2) (volume.restrict (Set.Ioc l u)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc l u)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine Integrable.of_bound ((liuSlotSum_measurable s t c).norm.pow_const _).aestronglyMeasurable
    ((∑ i ∈ s, ‖c i‖)^2) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (liuSlotSum_norm_le s t c y) _

private theorem integrate_indicator_Ioc {l u a b : ℝ} (ha : l ≤ a) (hb : b ≤ u) (z : ℂ) :
    (∫ θ in Set.Ioc l u, (Set.Ioc a b).indicator (fun _ => z) θ) =
      ((max 0 (b-a) : ℝ) : ℂ) * z := by
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb)]
  simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm]

theorem liuSlotSum_integral {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) {l u : ℝ}
    (hl : ∀ i ∈ s, l ≤ t i) (hu : ∀ i ∈ s, t i + 1 ≤ u) :
    (∫ θ in Set.Ioc l u, liuSlotSum s t c θ) = ∑ i ∈ s, c i := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc l u)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  unfold liuSlotSum
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [liuSlot, integrate_indicator_Ioc (hl i hi) (hu i hi)]
    simp
  · intro i _
    exact (integrable_const _).indicator measurableSet_Ioc

theorem liuSlotSum_energy {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ι → ℂ) {l u : ℝ}
    (hl : ∀ i ∈ s, l ≤ t i) (hu : ∀ i ∈ s, t i + 1 ≤ u) :
    (((∫ θ in Set.Ioc l u, ‖liuSlotSum s t c θ‖^2) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (liuOverlap (t i) (t j) : ℂ) * (c i * starRingEnd ℂ (c j)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc l u)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let q (i j : ι) (θ : ℝ) : ℂ :=
    (Set.Ioc (max (t i) (t j)) (min (t i + 1) (t j + 1))).indicator
      (fun _ => c i * starRingEnd ℂ (c j)) θ
  have hs (θ : ℝ) : ((‖liuSlotSum s t c θ‖^2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, q i j θ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [liuSlotSum, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [liuSlot, q]
    rw [← Set.Ioc_inter_Ioc]
    by_cases hi : θ ∈ Set.Ioc (t i) (t i + 1) <;>
      by_cases hj : θ ∈ Set.Ioc (t j) (t j + 1) <;> simp [hi,hj]
  have hq (i j : ι) : Integrable (q i j) (volume.restrict (Set.Ioc l u)) :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [← integral_complex_ofReal]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hq i j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => hq i j]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only [q]
  rw [integrate_indicator_Ioc ((hl i hi).trans (le_max_left _ _))
    ((min_le_left _ _).trans (hu i hi))]
  congr 2
  unfold liuOverlap
  rcases le_total (t i) (t j) with h | h
  · rw [min_eq_left (by linarith), max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring_nf
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring_nf

theorem liu_integral_cs {f : ℝ → ℂ} {l u C : ℝ}
    (h : l ≤ u) (hf : Measurable f) (hb : ∀ θ, ‖f θ‖ ≤ C) :
    ‖∫ θ in Set.Ioc l u, f θ‖^2 ≤ (u-l) * ∫ θ in Set.Ioc l u, ‖f θ‖^2 := by
  let μ := volume.restrict (Set.Ioc l u)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hLp : MemLp (fun θ => ‖f θ‖) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hf.norm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun θ => by simpa using hb θ)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun θ => ‖f θ‖) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun θ => norm_nonneg (f θ))
    (Filter.Eventually.of_forall fun _ => zero_le_one) hLp (memLp_const _)
  have hconst : ∫ _ : ℝ, (1 : ℝ) ∂μ = u-l := by
    simp [μ, integral_const, measureReal_def, Real.volume_Ioc, sub_nonneg.mpr h]
  simp only [mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow] at hh
  rw [hconst] at hh
  have hnonneg : 0 ≤ ∫ θ, ‖f θ‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hnorm := (norm_integral_le_integral_norm (μ := μ) f).trans hh
  calc
    _ ≤ (Real.sqrt (∫ θ, ‖f θ‖^2 ∂μ) * Real.sqrt (u-l))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = _ := by rw [mul_pow, Real.sq_sqrt hnonneg, Real.sq_sqrt (sub_nonneg.mpr h), mul_comm]

end

end LegendreFloor.Bilinear

end LiuGroupSlotsPart

section LiuGroupSmoothPart

open Finset Filter MeasureTheory IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

theorem liu_finite_cs {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r)
    {a : ℕ → ℝ} (ha : ∀ m, |a m| ≤ 1) (g : ℕ → ℂ) :
    (M : ℝ) * ‖∑ m ∈ Finset.Ioc M (2*M), ((a m/(m : ℝ) : ℝ) : ℂ) * g m‖^2 ≤
      ∑ m ∈ Finset.Icc 1 (3*M), phiWeight r M m * ‖g m‖^2 := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hnorm : ‖∑ m ∈ Finset.Ioc M (2*M), ((a m/(m : ℝ) : ℝ) : ℂ) * g m‖ ≤
      ∑ m ∈ Finset.Ioc M (2*M), |a m/(m : ℝ)| * ‖g m‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sum_le (Finset.Ioc M (2*M)) (fun m => ((a m/(m : ℝ) : ℝ) : ℂ) * g m)
  have hfirst : ∑ m ∈ Finset.Ioc M (2*M), |a m/(m : ℝ)|^2 ≤ 1/(M : ℝ) := by
    calc
      _ ≤ ∑ _m ∈ Finset.Ioc M (2*M), (1 : ℝ)/(M : ℝ)^2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le
        have hm0 := hM0.trans_le hmm
        rw [abs_div, abs_of_pos hm0, div_pow]
        have ha2 : |a m|^2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (ha m) 2
        calc
          _ ≤ 1/(m : ℝ)^2 := div_le_div_of_nonneg_right ha2 (sq_nonneg _)
          _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hM0.le hmm _)
      _ = _ := by
        rw [Finset.sum_const, Nat.card_Ioc, show 2*M-M = M by omega, nsmul_eq_mul]
        field_simp
  have hCS := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (2*M)) (fun m => |a m/(m : ℝ)|) (fun m => ‖g m‖))
  have hpart := mul_le_mul_of_nonneg_right hfirst
    (Finset.sum_nonneg fun m (_ : m ∈ Finset.Ioc M (2*M)) => sq_nonneg ‖g m‖)
  have hscaled := mul_le_mul_of_nonneg_left (hCS.trans hpart) hM0.le
  rw [← mul_assoc, mul_one_div_cancel hM0.ne', one_mul] at hscaled
  refine hscaled.trans ?_
  have hp := phiUnit_props hr
  have hphi (m : ℕ) (hm : m ∈ Finset.Ioc M (2*M)) : phiWeight r M m = 1 := by
    have hlo : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le
    have hhi : (m : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).2
    unfold phiWeight
    exact hp.2.2.1 _ ((one_le_div hM0).mpr hlo) ((div_le_iff₀ hM0).2 hhi)
  calc
    _ = ∑ m ∈ Finset.Ioc M (2*M), phiWeight r M m * ‖g m‖^2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hphi m hm, one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Ioc.mp hm; omega))
      (fun m _ _ => mul_nonneg (hp.1 _) (sq_nonneg _))

theorem liu_slot_linear {ι κ : Type*} (s : Finset ι) (v : Finset κ)
    (t : ι → ℝ) (c : κ → ι → ℂ) (a : κ → ℂ) (y : ℝ) :
    liuSlotSum s t (fun i => ∑ m ∈ v, a m * c m i) y =
      ∑ m ∈ v, a m * liuSlotSum s t (c m) y := by
  simp only [liuSlotSum, Finset.mul_sum]
  rw [Finset.sum_comm (s := v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y ∈ Set.Ioc (t i) (t i+1)
  · simp [liuSlot, h]
  · simp [liuSlot, h]

theorem liuSlot_smooth_cs {ι : Type*} (s : Finset ι) (t : ι → ℝ) (c : ℕ → ι → ℂ)
    {l u : ℝ} (hlu : l ≤ u) (hl : ∀ i ∈ s, l ≤ t i) (hu : ∀ i ∈ s, t i + 1 ≤ u)
    {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {a : ℕ → ℝ} (ha : ∀ m, |a m| ≤ 1) :
    (M : ℝ) * ‖∑ i ∈ s, ∑ m ∈ Finset.Ioc M (2*M),
      ((a m/(m : ℝ) : ℝ) : ℂ) * c m i‖^2 ≤
      (u-l) * ∑ m ∈ Finset.Icc 1 (3*M),
        phiWeight r M m * ∫ θ in Set.Ioc l u, ‖liuSlotSum s t (c m) θ‖^2 := by
  let d : ι → ℂ := fun i => ∑ m ∈ Finset.Ioc M (2*M), ((a m/(m : ℝ) : ℝ) : ℂ) * c m i
  let G := liuSlotSum s t d
  let μ := volume.restrict (Set.Ioc l u)
  have hM0 : 0 ≤ (M : ℝ) := by positivity
  have hcs := liu_integral_cs hlu (liuSlotSum_measurable s t d) (liuSlotSum_norm_le s t d)
  rw [liuSlotSum_integral _ _ _ hl hu] at hcs
  have hb (θ : ℝ) : (M : ℝ)*‖G θ‖^2 ≤
      ∑ m ∈ Finset.Icc 1 (3*M), phiWeight r M m * ‖liuSlotSum s t (c m) θ‖^2 := by
    rw [show G θ = _ from liu_slot_linear s _ t c _ θ]
    exact liu_finite_cs hM hr ha _
  have hlint : Integrable (fun θ => (M : ℝ)*‖G θ‖^2) μ :=
    (liuSlotSum_sq_integrable s t d l u).const_mul _
  have hrint (m : ℕ) : Integrable (fun θ => phiWeight r M m * ‖liuSlotSum s t (c m) θ‖^2) μ :=
    (liuSlotSum_sq_integrable s t (c m) l u).const_mul _
  have hi := integral_mono hlint (integrable_finsetSum _ fun m _ => hrint m) hb
  rw [integral_const_mul, integral_finsetSum _ fun m _ => hrint m] at hi
  simp_rw [integral_const_mul] at hi
  calc
    _ ≤ (M : ℝ) * ((u-l) * ∫ θ in Set.Ioc l u, ‖G θ‖^2) :=
      mul_le_mul_of_nonneg_left hcs hM0
    _ = (u-l) * ((M : ℝ) * ∫ θ in Set.Ioc l u, ‖G θ‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hlu)

end

end LegendreFloor.Bilinear

end LiuGroupSmoothPart

section LiuGroupPart

open Finset MeasureTheory IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

private theorem pair_reorder {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : (ι × κ) → (ι × κ) → ℂ) :
    (∑ i ∈ s ×ˢ t, ∑ j ∈ s ×ˢ t, f i j) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ a ∈ t, ∑ b ∈ t, f (i,a) (j,b) := by
  rw [Finset.sum_product s t (fun i => ∑ j ∈ s ×ˢ t, f i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ a ∈ t, ∑ j ∈ s, ∑ b ∈ t, f (i,a) (j,b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_product s t (f (i,a))
    _ = _ := Finset.sum_comm

private theorem liu_split_kernel {ι : Type*} (s : Finset ι)
    (v : ι → ℝ) (K : ι → ι → ℂ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K j i = starRingEnd ℂ (K i j)) :
    ‖∑ i ∈ s, ∑ j ∈ s, K i j‖ ≤
      ‖∑ i ∈ s, ∑ j ∈ s, if v i = v j then K i j else 0‖ +
      2 * ‖∑ i ∈ s, ∑ j ∈ s, if v j < v i then K i j else 0‖ := by
  let D : ℂ := ∑ i ∈ s, ∑ j ∈ s, if v i = v j then K i j else 0
  let P : ℂ := ∑ i ∈ s, ∑ j ∈ s, if v j < v i then K i j else 0
  let N : ℂ := ∑ i ∈ s, ∑ j ∈ s, if v i < v j then K i j else 0
  have hsum : (∑ i ∈ s, ∑ j ∈ s, K i j) = D+P+N := by
    unfold D P N
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (v i) (v j) with h|h|h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hconj : N = starRingEnd ℂ P := by
    unfold N P
    simp_rw [map_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    split_ifs
    · exact hK i hi j hj
    · simp
  rw [hsum, hconj]
  have h := (norm_add_le (D+P) (starRingEnd ℂ P)).trans
    (add_le_add (norm_add_le D P) (le_refl ‖starRingEnd ℂ P‖))
  rw [Complex.norm_conj] at h
  linarith

private theorem liu_phi_kernel {M r : ℕ} (x y ξ c d : ℝ) :
    (∑ m ∈ Icc 1 (3*M), (phiWeight r M m : ℂ) *
      (((c : ℂ)*eC (x*ξ/(m : ℝ))) * starRingEnd ℂ ((d : ℂ)*eC (y*ξ/(m : ℝ))))) =
      ((c*d : ℝ) : ℂ) * phiSumBR r M ((x-y)*ξ) := by
  unfold phiSumBR
  rw [Nat.ceil_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eC, Complex.ofReal_mul]
  have he : eC (x*ξ/(m : ℝ)) * eC (-(y*ξ/(m : ℝ))) =
      eC ((x-y)*ξ/(m : ℝ)) := by
    rw [← eC_add]
    congr 1
    ring
  rw [← he]
  ring

theorem liu_group_cs {M N H r : ℕ} {a b : ℕ → ℝ} {ξ B : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hr : 1 ≤ r) (ha : ∀ m, |a m| ≤ 1) (hB : 0 < B) :
    (M : ℝ) * ‖liuSum M N H a b ξ‖^2 ≤
      (2*B*(H : ℝ)/(N : ℝ)+1) * (‖liuDiag M N H r b‖ + 2 * ‖liuPos M N H r b ξ B‖) := by
  let s := Finset.Ioc N (2*N)
  let S := s ×ˢ liuHset H
  let freq (p : ℕ × ℤ) : ℝ := (p.2 : ℝ)/(p.1 : ℝ)
  let t (p : ℕ × ℤ) : ℝ := B * freq p
  let q (p : ℕ × ℤ) : ℝ := b p.1 / (p.1 : ℝ)
  let c (m : ℕ) (p : ℕ × ℤ) : ℂ := (q p : ℂ) * eC (freq p * ξ/(m : ℝ))
  let L := B * (H : ℝ) / (N : ℝ)
  let l := -L
  let u := L+1
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlu : l ≤ u := by dsimp only [l,u]; linarith
  have ht (p : ℕ × ℤ) (hp : p ∈ S) : l ≤ t p ∧ t p + 1 ≤ u := by
    have hbnd : |(p.2 : ℝ)| ≤ (H : ℝ) := by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      apply abs_le.mpr
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hn : (N : ℝ) ≤ (p.1 : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1.le
    have ha' : |t p| ≤ L := by
      dsimp only [t, freq,L]
      rw [abs_mul, abs_of_pos hB, abs_div, abs_of_pos (hN0.trans_le hn)]
      calc
        _ ≤ B * ((H : ℝ)/(p.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbnd (by positivity)) hB.le
        _ ≤ B * ((H : ℝ)/(N : ℝ)) := by gcongr
        _ = _ := (mul_div_assoc _ _ _).symm
    exact ⟨(abs_le.mp ha').1, add_le_add (abs_le.mp ha').2 (le_refl 1)⟩
  let E : ℝ := ∑ m ∈ Icc 1 (3*M),
    phiWeight r M m * ∫ θ in Set.Ioc l u, ‖liuSlotSum S t (c m) θ‖^2
  have hsum : (∑ i ∈ S, ∑ m ∈ Ioc M (2*M), ((a m/(m : ℝ) : ℝ) : ℂ) * c m i) =
      liuSum M N H a b ξ := by
    rw [Finset.sum_comm]
    unfold liuSum S
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_product s (liuHset H) (fun i => ((a m/(m : ℝ) : ℝ) : ℂ) * c m i)]
    refine Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun h _ => ?_
    dsimp [s,c,q,freq]
    rw [show (h : ℝ)/(n : ℝ)*ξ/(m : ℝ) = (h : ℝ)*ξ/((m : ℝ)*(n : ℝ)) by ring]
    push_cast
    ring
  have hcs : (M : ℝ) * ‖liuSum M N H a b ξ‖^2 ≤ (u-l)*E := by
    rw [← hsum]
    exact liuSlot_smooth_cs S t c hlu (fun p hp => (ht p hp).1) (fun p hp => (ht p hp).2)
      hM hr ha
  let K (i j : ℕ × ℤ) : ℂ :=
    (liuOverlap (t i) (t j) : ℂ) * ((q i*q j : ℝ) : ℂ) * phiSumBR r M ((freq i-freq j)*ξ)
  have hE : (E : ℂ) = ∑ i ∈ S, ∑ j ∈ S, K i j := by
    unfold E
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [liuSlotSum_energy _ _ _ (fun p hp => (ht p hp).1) (fun p hp => (ht p hp).2),
      Finset.mul_sum]
    rw [Finset.sum_comm (s := Icc 1 (3*M))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Icc 1 (3*M))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : ∀ m : ℕ, (phiWeight r M m : ℂ) *
        ((liuOverlap (t i) (t j) : ℂ) * (c m i * starRingEnd ℂ (c m j))) =
        (liuOverlap (t i) (t j) : ℂ) *
          ((phiWeight r M m : ℂ) * (c m i * starRingEnd ℂ (c m j))) := by intro m; ring
    simp_rw [hf, ← Finset.mul_sum]
    rw [show (∑ m ∈ Icc 1 (3*M), (phiWeight r M m : ℂ) * (c m i * starRingEnd ℂ (c m j))) = _
      from liu_phi_kernel (freq i) (freq j) ξ (q i) (q j)]
    unfold K
    ring
  have hE0 : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg ((phiUnit_props hr).1 _) (integral_nonneg fun _ => sq_nonneg _)
  have hK (i j : ℕ × ℤ) (_ : i ∈ S) (_ : j ∈ S) : K j i = starRingEnd ℂ (K i j) := by
    unfold K
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← phiSumBR_neg,
      liuOverlap_comm (t j) (t i)]
    have hh : (freq j - freq i)*ξ = -((freq i-freq j)*ξ) := by ring
    rw [hh, mul_comm (q j)]
  have hdiag : (∑ i ∈ S, ∑ j ∈ S, if freq i = freq j then K i j else 0) = liuDiag M N H r b := by
    rw [pair_reorder]
    unfold liuDiag
    refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ =>
      Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    have h1 : (0:ℝ) < (n₁:ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn₁).1
    have h2 : (0:ℝ) < (n₂:ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn₂).1
    have he : freq (n₁,h₁) = freq (n₂,h₂) ↔ h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) := by
      dsimp [freq]
      rw [div_eq_div_iff h1.ne' h2.ne']
      exact_mod_cast Iff.rfl
    by_cases hh : freq (n₁,h₁) = freq (n₂,h₂)
    · rw [ite_eq_left hh, ite_eq_left (he.mp hh)]
      simp only [K, t, hh, liuOverlap_self, Complex.ofReal_one, one_mul, sub_self, zero_mul,
        q]
      push_cast
      ring
    · rw [ite_eq_right hh, ite_eq_right (mt he.mpr hh)]
  have hpos : (∑ i ∈ S, ∑ j ∈ S, if freq j < freq i then K i j else 0) = liuPos M N H r b ξ B := by
    rw [pair_reorder]
    unfold liuPos
    refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ =>
      Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    have h1 : (0:ℝ) < (n₁:ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn₁).1
    have h2 : (0:ℝ) < (n₂:ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn₂).1
    have he : freq (n₂,h₂) < freq (n₁,h₁) ↔ h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) := by
      dsimp [freq]
      rw [div_lt_div_iff₀ h2 h1]
      exact_mod_cast Iff.rfl
    by_cases hh : freq (n₂,h₂) < freq (n₁,h₁)
    · rw [ite_eq_left hh, ite_eq_left (he.mp hh)]
      have ht' : 0 ≤ t (n₁,h₁) - t (n₂,h₂) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left hh.le hB.le)
      unfold K liuOverlap
      rw [abs_of_nonneg ht']
      simp only [t, ← mul_sub, q, freq]
      rw [show b n₁/(n₁:ℝ) * (b n₂/(n₂:ℝ)) =
        b n₁*b n₂/((n₁:ℝ)*(n₂:ℝ)) by ring]
      ac_rfl
    · rw [ite_eq_right hh, ite_eq_right (mt he.mpr hh)]
  have hbound := liu_split_kernel S freq K (fun i hi j hj => hK i j hi hj)
  rw [hdiag, hpos, ← hE, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE0] at hbound
  have hlen : u-l = 2*B*(H:ℝ)/(N:ℝ)+1 := by dsimp [u,l,L]; ring
  rw [← hlen]
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hlu))

end

end LegendreFloor.Bilinear

end LiuGroupPart
