import Conjectures.Goldbach.Solymosi2009SumProductFourThirds

namespace RudnevStevens

noncomputable section

def sumSize (A : Finset ℝ) : ℝ :=
  (((A ×ˢ A).image (fun p : ℝ × ℝ => p.1 + p.2)).card : ℝ)

def productSize (A : Finset ℝ) : ℝ :=
  (((A ×ˢ A).image (fun p : ℝ × ℝ => p.1 * p.2)).card : ℝ)

private theorem log_le_linear {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ t * x - Real.log t := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ht hx)
  rw [Real.log_mul ht.ne' hx.ne'] at h
  linarith

theorem solymosi_range (ε : ℝ) (hε : (2 : ℝ) / 1167 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
      c * (A.card : ℝ) ^ ((4 : ℝ) / 3 + 2 / 1167 - ε) ≤
        max (sumSize A) (productSize A) := by
  obtain ⟨c, hc, hbound⟩ := Conjectures.Goldbach.Solymosi2009SumProductFourThirds
  let t : ℝ := 3 * (ε - 2 / 1167)
  have ht : 0 < t := by dsimp [t]; linarith
  refine ⟨Real.exp (Real.log c + Real.log t / 3), Real.exp_pos _, ?_⟩
  intro A hA hpos
  let n : ℝ := A.card
  let m := max (sumSize A) (productSize A)
  have hn1 : 1 < n := by dsimp [n]; exact_mod_cast (show 1 < A.card by omega)
  have hn : 0 < n := zero_lt_one.trans hn1
  have hl : 0 < Real.log n := Real.log_pos hn1
  have hbase : c * n ^ ((4 : ℝ) / 3) / (Real.log n) ^ ((1 : ℝ) / 3) ≤ m :=
    hbound A hA hpos
  have hp : 0 < c * n ^ ((4 : ℝ) / 3) / (Real.log n) ^ ((1 : ℝ) / 3) := by positivity
  have hm := hp.trans_le hbase
  have hlog := Real.log_le_log hp hbase
  rw [Real.log_div (mul_pos hc (Real.rpow_pos_of_pos hn _)).ne'
        (Real.rpow_pos_of_pos hl _).ne',
      Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn _).ne',
      Real.log_rpow hn, Real.log_rpow hl] at hlog
  change Real.exp _ * n ^ _ ≤ m
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn _)) hm).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hn _).ne',
      Real.log_exp, Real.log_rpow hn]
  have herror := log_le_linear hl ht
  dsimp [t] at herror ⊢
  linarith only [hlog, herror]

/-- The last exponent calculation in section 4 of Rudnev and Stevens. -/
theorem bound_of_log_estimate (loss : ℝ) (hloss : 0 < loss)
    (estimate : ∃ E : ℝ, ∀ A : Finset ℝ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
      1558 * Real.log (A.card : ℝ) ≤
        694 * Real.log (sumSize A) + 473 * Real.log (productSize A) +
        loss * Real.log (max 1 (Real.log (A.card : ℝ))) + E) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
        c * (A.card : ℝ) ^ ((4 : ℝ) / 3 + 2 / 1167 - ε) ≤
          max (sumSize A) (productSize A) := by
  obtain ⟨E, hE⟩ := estimate
  intro ε hε
  let t : ℝ := 1167 * ε / loss
  have ht : 0 < t := by dsimp [t]; positivity
  let k := (loss * (t - Real.log t) + E) / 1167
  refine ⟨Real.exp (-k), Real.exp_pos _, ?_⟩
  intro A hA hpos
  let n : ℝ := A.card
  let m := max (sumSize A) (productSize A)
  have hn1 : 1 < n := by dsimp [n]; exact_mod_cast (show 1 < A.card by omega)
  have hn := zero_lt_one.trans hn1
  have hl := Real.log_pos hn1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hprod : (a,a) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha, ha⟩
  have hs : 0 < sumSize A := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hprod⟩
  have hp : 0 < productSize A := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hprod⟩
  have hm : 0 < m := lt_of_lt_of_le hs (le_max_left _ _)
  have hsm : Real.log (sumSize A) ≤ Real.log m := Real.log_le_log hs (le_max_left _ _)
  have hpm : Real.log (productSize A) ≤ Real.log m := Real.log_le_log hp (le_max_right _ _)
  have herr := log_le_linear (lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.log n))) ht
  have hmax : max 1 (Real.log n) ≤ 1 + Real.log n := max_le (by linarith) (by linarith)
  have htmax := mul_le_mul_of_nonneg_left hmax ht.le
  have hbudget := hE A hA hpos
  change 1558 * Real.log n ≤ _ + loss * Real.log (max 1 (Real.log n)) + E at hbudget
  change Real.exp _ * n ^ _ ≤ m
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn _)) hm).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hn _).ne',
      Real.log_exp, Real.log_rpow hn]
  have hd : loss*t=1167*ε := by dsimp [t]; field_simp
  have herr' : loss * Real.log (max 1 (Real.log n)) ≤
      loss*t + (1167*ε)*Real.log n - loss*Real.log t := by
    calc _ ≤ loss*(t*max 1 (Real.log n)-Real.log t) :=
              mul_le_mul_of_nonneg_left herr hloss.le
         _ ≤ loss*(t*(1+Real.log n)-Real.log t) := by gcongr
         _ = _ := by rw [← hd]; ring
  dsimp [k]
  linarith only [hbudget,herr',hsm,hpm]

end

end RudnevStevens
