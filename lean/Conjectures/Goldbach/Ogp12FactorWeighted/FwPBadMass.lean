import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBadRecip
import Conjectures.Goldbach.Ogp12FiWeighted.Incidence

/- Uses the lattice fibre and multiplicity estimates from Ogp12FiWeighted.
   The fourth moment here is restricted to moduli having a large square divisor. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

lemma fwBadHits {G X : ℝ} {R : ℕ} {Q : Finset ℕ} (hg : 1 ≤ G) (hr : 1 ≤ R)
    (hR : (R:ℝ)^2 ≤ X) (hs : Q ⊆ Icc 1 R) (hb : ∀ q ∈ Q, Badd (G^8) q)
    (c : ℕ → ℕ) :
    G^4 * (∑ n ∈ Icc 1 ⌊X⌋₊, multiplicity Q c n) ≤ 2 * X * (1 + Real.log R)^2 := by
  have hx := (sq_nonneg (R:ℝ)).trans hR
  calc
    _ ≤ G^4 * (∑ q ∈ Q, 2 * X * (1/(q:ℝ))) := by
      unfold Ogp12FiWeighted_aux.multiplicity
      rw [sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,hq'⟩ := mem_Icc.mp (hs hq)
      have h := double_hits (Y := X) c hp hp (by rw [← sq]; exact
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hq') 2).trans hR)
      have hsq (n : ℕ) : hits c n q * hits c n q = hits c n q := by
        unfold hits; split <;> simp
      simpa only [Nat.lcm_self, hsq] using h
    _ ≤ _ := by
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (fwBadRecip hr hs hg hb) (by positivity)

lemma fwBadMoment_linear (x y : ℝ) : 2*x*y + x*y + 2*x*y = 5*x*y := by ring

lemma fwBadMoment {G X : ℝ} {R : ℕ} {Q : Finset ℕ} (hg : 1 ≤ G) (hr : 1 ≤ R)
    (hR : (R:ℝ)^2 ≤ X) (hs : Q ⊆ Icc 1 R) (hb : ∀ q ∈ Q, Badd (G^8) q)
    (c : ℕ → ℕ) :
    (∑ q ∈ Q, ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c q % q, tau n ^ 3) ≤
      5 * X * (1 + Real.log X)^256 / G := by
  have hr' : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr hr
  have hRX := (le_self_pow₀ hr' (by decide : (2:ℕ) ≠ 0)).trans hR
  have hx := hr'.trans hRX
  have hL := Real.log_nonneg hx
  have hG : 0 < G := zero_lt_one.trans_le hg
  let I := Icc 1 ⌊X⌋₊
  have hle (k : ℕ) (hk : k ≤ 256) : 2*X*(1 + Real.log R)^k ≤ 2*X*(1 + Real.log X)^256 := by
    have := Real.log_nonneg hr'
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (by positivity)
      (add_le_add (le_refl 1) (Real.log_le_log (by positivity) hRX)) k).trans
        (pow_le_pow_right₀ (by linarith) hk)
  have hm := (multiplicity_second hr hR hs c).trans (hle _ (by decide))
  have hu := (fwBadHits hg hr hR hs hb c).trans (hle _ (by decide))
  rw [le_div_iff₀ hG]
  calc
    _ = ∑ n ∈ I, multiplicity Q c n * tau n^3 * G := by
      simp only [sum_filter, Ogp12FiWeighted_aux.multiplicity, sum_mul, hits, ite_mul, one_mul, zero_mul]
      exact sum_comm
    _ ≤ (∑ n ∈ I, (multiplicity Q c n)^2) + (∑ n ∈ I, tau n^8) +
        G^4 * (∑ n ∈ I, multiplicity Q c n) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun n _ => ?_
      have h₁ : 0 ≤ multiplicity Q c n := sum_nonneg fun _ _ => hits_nonneg _ _ _
      have h₂ : 0 ≤ tau n := Nat.cast_nonneg _
      rcases le_total (tau n) G with h|h
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [mul_assoc,mul_comm (G^4),pow_succ G 3]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₂ h 3) hG.le) h₁
      · apply le_add_of_le_of_nonneg _ (by positivity)
        apply (mul_le_mul_of_nonneg_left h (mul_nonneg h₁ (pow_nonneg h₂ 3))).trans
        nlinarith only [sq_nonneg (multiplicity Q c n - tau n ^ 4),
          sq_nonneg (multiplicity Q c n),sq_nonneg (tau n ^ 4)]
    _ ≤ _ := (add_le_add (add_le_add hm (tau_moment hx 8)) hu).trans_eq (fwBadMoment_linear X _)

theorem fwBadMass {G X θ : ℝ} (hg : 2 ≤ G) (hx : G^8 ≤ X) (ht : 0 ≤ θ) (ht' : θ < 3/22)
    (c : ℕ) (W : Finset (ℤ × ℤ)) :
    (∑ q ∈ (unitModuli X θ (fun _ => c)).filter (Badd (G^8)), ∑ w ∈ W,
      ((window X q c w).card : ℝ)) ≤ 1000*X*(1+Real.log X)^256/G := by
  have hg' : 1 ≤ G := by linarith
  have hx' := (one_le_pow₀ hg').trans hx
  obtain ⟨hr, _⟩ := modulus_range hx' ht (by linarith)
  have hR : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ X)]
    exact (Real.rpow_le_rpow_of_exponent_le hx'
      (by push_cast;linarith : θ * (↑(2:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  let Q := (unitModuli X θ (fun _ => c)).filter (Badd (G^8))
  have hs : Q ⊆ Icc 1 ⌊X ^ θ⌋₊ := (filter_subset _ _).trans (filter_subset _ _)
  refine (sum_le_sum (s := Q) (fun q _ => windows_per_modulus X q c W)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (fwBadMoment hg' hr hR hs (fun _ hq =>
    (mem_filter.mp hq).2) (fun _ => c)) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  have := Real.log_nonneg hx'
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc]
  norm_num
  gcongr; norm_num

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
