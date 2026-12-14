import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime073
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Two074

-- Fixed-residue adaptation of PrimeTwoRows.
namespace Pascal.Prime

open Finset
open Goldbach.Dyadic2k.HighModulus (hbKernel r3_abel_bound)
open SingleSmoothHighModulus.Task3.Bonferroni (trunc divisor trunc_eq_signed_layers)
open SingleSmoothHighModulus.Task3.R2Rows (interval_multiples_sum retained_layer_card)
open scoped Pointwise

noncomputable section

theorem interval_weighted_of_prefix (K F : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hm : Monotone F) (hF0 : F 0 = 0) (L U : ℕ)
    (hK : ∀ Y, |∑ v ∈ range Y, K v| ≤ B) :
    |∑ v ∈ Ico L U, F v * K v| ≤ 2 * B * F U := by
  by_cases hU : U = 0
  · simp [hU,hF0]
  let G (v : ℕ) : ℝ := if L ≤ v then F v else 0
  have hG0 : G 0 = 0 := by simp [G,hF0]
  have hG : Monotone G := by
    intro v w hvw
    dsimp [G]
    split_ifs with hv hw
    · exact hm hvw
    · exact (hw (hv.trans hvw)).elim
    · exact hF0 ▸ hm (Nat.zero_le w)
    · exact le_rfl
  have he : (∑ v ∈ Ico L U, F v * K v) =
      ∑ v ∈ range U, G v * K v := by
    simp only [G, ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext v
    simp [and_comm]
  rw [he]
  let c := 2/B
  have hc : 0 < c := by dsimp [c]; positivity
  have hp (N : ℕ) : |∑ v ∈ range N, c * K v| ≤ 2 := by
    rw [← mul_sum, abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hK N) hc.le).trans_eq (by dsimp [c]; field_simp)
  have hh := r3_abel_bound G (fun n => c*K n) hG hG0 hp (U-1)
  simp only [show ∀ v, G v * (c*K v) = c*(G v*K v) from fun _ => by ring,
    ← mul_sum, abs_mul, abs_of_pos hc] at hh
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hU)] at hh
  have hlast : G (U-1) ≤ F U := by
    dsimp only [G]
    split
    · exact hm (Nat.sub_le _ _)
    · exact hF0 ▸ hm (Nat.zero_le U)
  apply (le_of_mul_le_mul_left ?_ hc)
  refine hh.trans ((mul_le_mul_of_nonneg_left hlast (by norm_num)).trans_eq ?_)
  dsimp [c]
  field_simp
  ring

def RectangleBound (a q : ℕ) (B : ℝ) : Prop :=
  ∀ u L U L' U' : ℕ,
    |∑ v ∈ Ico L U, ∑ w ∈ Ico L' U', hbKernel a q (u*v*w)| ≤ B

private theorem Ico_as_Ioc {L U : ℕ} (hL : 0 < L) (hU : 0 < U) :
    Ico L U = Ioc (L-1) (U-1) := by
  ext n
  simp only [mem_Ico,mem_Ioc]
  omega

theorem rectangle_of_positive {a q : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    RectangleBound a q
      (35*(q.divisors.card:ℝ)^2*(1+Real.log q)^2*Real.sqrt q) := by
  let B := 35*(q.divisors.card:ℝ)^2*(1+Real.log q)^2*Real.sqrt q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  intro u L U L' U'
  by_cases hU : U = 0
  · simpa [hU, Ico_eq_empty_of_le] using hB
  by_cases hU' : U' = 0
  · simpa [hU', Ico_eq_empty_of_le] using hB
  let LA := max 1 L
  let LB := max 1 L'
  have hLA : 0 < LA := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hLB : 0 < LB := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hI (V W : ℕ) : (Ico V W).erase 0 = Ico (max 1 V) W := by
    ext n
    simp only [mem_erase, mem_Ico, max_le_iff]
    omega
  have hzero : hbKernel a q 0 = 0 := by
    rcases eq_or_ne q 1 with rfl | hq₁
    · simp [hbKernel, Nat.mod_one]
    have hz : ¬ 0 = a % q := by
      intro h
      have hd : q ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by simpa using h.symm)
      exact hq₁ (by simpa [Nat.gcd_eq_right hd] using ha.gcd_eq_one)
    simp [hbKernel,hz,hq₁]
  have hcut : (∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U', hbKernel a q (u*v*w')) =
      ∑ v ∈ Ico LA U, ∑ w' ∈ Ico LB U', hbKernel a q (u*v*w') := by
    rw [← hI, ← hI]
    rw [sum_subset (erase_subset _ _)]
    · refine sum_congr rfl fun v _ => ?_
      exact (sum_subset (erase_subset _ _) (fun w' _ h => by
        have hz : w' = 0 := by
          by_contra hn; exact h (mem_erase.mpr ⟨hn, ‹w' ∈ Ico L' U'›⟩)
        simp [hz,hzero])).symm
    · intro v hv h
      have hz : v = 0 := by
        by_contra hn; exact h (mem_erase.mpr ⟨hn,hv⟩)
      simp [hz,hzero]
  rw [hcut, Ico_as_Ioc hLA (Nat.pos_of_ne_zero hU), Ico_as_Ioc hLB (Nat.pos_of_ne_zero hU')]
  exact Pascal.Two.rectangle_bound a q u _ _ _ _ hq ha

theorem rectangle_weighted {a q : ℕ} {B : ℝ} (hB : 0 < B) (hR : RectangleBound a q B)
    (u L U L' U' : ℕ) (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ v ∈ Ico L U, ∑ w ∈ Ico L' U', F v * G w * hbKernel a q (u*v*w)| ≤
      4 * B * F U * G U' := by
  let K := fun v => ∑ w ∈ Ico L' U', G w * hbKernel a q (u*v*w)
  have he : (∑ v ∈ Ico L U, ∑ w ∈ Ico L' U', F v * G w * hbKernel a q (u*v*w)) =
      ∑ v ∈ Ico L U, F v*K v := by
    simp [K, mul_sum, mul_assoc]
  rw [he]
  by_cases hz : G U' = 0
  · have hzero : ∀ w ∈ Ico L' U', G w = 0 := by
      intro w hw
      exact le_antisymm ((hG (mem_Ico.mp hw).2.le).trans_eq hz)
        (hG0 ▸ hG (Nat.zero_le w))
    have hK (v : ℕ) : K v = 0 := by
      exact sum_eq_zero fun w hw => by rw [hzero w hw, zero_mul]
    simp [hK, hz]
  have hGU : 0 < G U' := lt_of_le_of_ne (hG0 ▸ hG (Nat.zero_le U')) (Ne.symm hz)
  have hp (Y : ℕ) : |∑ v ∈ range Y, K v| ≤ 2*B*G U' := by
    have he' : (∑ v ∈ range Y, K v) = ∑ w ∈ Ico L' U',
        G w * ∑ v ∈ range Y, hbKernel a q (u*v*w) := by
      dsimp [K]
      rw [sum_comm]
      simp only [mul_sum]
    rw [he']
    refine interval_weighted_of_prefix _ G hB hG hG0 L' U' fun Z => ?_
    rw [sum_comm]
    have hI (n : ℕ) : Ico 0 n = range n := by ext j; simp
    simpa only [hI] using hR u 0 Y 0 Z
  exact (interval_weighted_of_prefix K F (by positivity) hF hF0 L U hp).trans_eq (by ring)

 
theorem rectangle_divisor_weighted {a q : ℕ} {B : ℝ} (hB : 0 < B)
    (hR : RectangleBound a q B) (u L U L' U' d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ v ∈ (Ico L U).filter (fun v => d ∣ v),
      ∑ w ∈ (Ico L' U').filter (fun w => e ∣ w),
        F v * G w * hbKernel a q (u*v*w)| ≤ 4 * B * F U * G U' := by
  rw [interval_multiples_sum _ _ _ hd]
  simp_rw [interval_multiples_sum L' U' e he]
  let F' (v : ℕ) := F (min U (d*v))
  let G' (w : ℕ) := G (min U' (e*w))
  have hp : Monotone F' := fun _ _ h => hF (min_le_min_left U (Nat.mul_le_mul_left d h))
  have hq : Monotone G' := fun _ _ h => hG (min_le_min_left U' (Nat.mul_le_mul_left e h))
  have hp₀ : F' 0 = 0 := by simp [F',hF0]
  have hq₀ : G' 0 = 0 := by simp [G',hG0]
  have heq : (∑ v ∈ Ico (L ⌈/⌉ d) (U ⌈/⌉ d),
      ∑ w ∈ Ico (L' ⌈/⌉ e) (U' ⌈/⌉ e), F (d*v) * G (e*w) * hbKernel a q (u*(d*v)*(e*w))) =
      ∑ v ∈ Ico (L ⌈/⌉ d) (U ⌈/⌉ d), ∑ w ∈ Ico (L' ⌈/⌉ e) (U' ⌈/⌉ e),
        F' v * G' w * hbKernel a q ((u*d*e)*v*w) := by
    refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
    have hv' : d*v < U := by
      by_contra! h
      exact (mem_Ico.mp hv).2.not_ge ((ceilDiv_le_iff_le_mul hd).mpr h)
    have hw' : e*w < U' := by
      by_contra! h
      exact (mem_Ico.mp hw).2.not_ge ((ceilDiv_le_iff_le_mul he).mpr h)
    change _ = F (min U (d*v)) * G (min U' (e*w)) * hbKernel a q ((u*d*e)*v*w)
    rw [min_eq_right hv'.le,min_eq_right hw'.le,
      show u*(d*v)*(e*w) = (u*d*e)*v*w by ring]
  rw [heq]
  refine (rectangle_weighted hB hR _ _ _ _ _ F' G' hp hq hp₀ hq₀).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF (min_le_left _ _)) (by positivity))
    (hG (min_le_left _ _)) (hq₀ ▸ hq (Nat.zero_le _))
    (by have hf := hF0 ▸ hF (Nat.zero_le U); positivity)

private theorem signed_layers_bound (P w D : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w) (V : Finset ℕ) (K : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ t, 0 < t → |∑ v ∈ V.filter (fun v => t ∣ v), K v| ≤ C) :
    |∑ v ∈ V, (trunc P D v : ℝ)*K v| ≤ (D+1:ℝ)*(w:ℝ)^D*C := by
  have hex (v : ℕ) :
      (trunc P D v : ℝ) =
      ∑ j ∈ range (D+1), ∑ s ∈ P.primeFactors.powersetCard j,
        if divisor s ∣ v then (-1:ℝ)^j else 0 := by
    rw [trunc_eq_signed_layers]
    push_cast
    rfl
  simp_rw [hex, sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (D+1), (w:ℝ)^D*C := by
      apply sum_le_sum
      intro j hj
      rw [sum_comm]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _s ∈ P.primeFactors.powersetCard j, C := by
          apply sum_le_sum
          intro s hs
          have hd : 0 < divisor s := Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hs).1 hp)).pos
          simp_rw [ite_mul, zero_mul, ← sum_filter, ← mul_sum, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul]
          exact hK _ hd
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hC
          exact_mod_cast retained_layer_card P w D j hw hP (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp; ring

theorem truncated_two_row {a q : ℕ} {B : ℝ} (hB : 0 < B)
    (hR : RectangleBound a q B) (P w D u L U L' U' : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ) * (trunc P D w':ℝ) *
          (F v * G w' * hbKernel a q (u*v*w'))| ≤
      ((D+1:ℝ)*(w:ℝ)^D)^2 * (4*B*F U*G U') := by
  let C := 4*B*F U*G U'
  have hFU : 0 ≤ F U := hF0 ▸ hF (Nat.zero_le _)
  have hGU : 0 ≤ G U' := hG0 ▸ hG (Nat.zero_le _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let J := fun v w' => F v * G w' * hbKernel a q (u*v*w')
  let K := fun v => ∑ w' ∈ Ico L' U', (trunc P D w':ℝ) * J v w'
  have he : (∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ) * (trunc P D w':ℝ) * J v w') =
      ∑ v ∈ Ico L U, (trunc P D v:ℝ) * K v := by
    simp only [K, mul_sum, mul_assoc]
  change |(∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
      (trunc P D v:ℝ) * (trunc P D w':ℝ) * J v w')| ≤ _
  rw [he]
  refine (signed_layers_bound P w D hw hP _ K (C := (D+1:ℝ)*(w:ℝ)^D*C)
    (by positivity) (fun d hd => ?_)).trans_eq (by dsimp [C]; ring)
  have he' : (∑ v ∈ (Ico L U).filter (fun v => d ∣ v), K v) =
      ∑ w' ∈ Ico L' U', (trunc P D w':ℝ) *
        ∑ v ∈ (Ico L U).filter (fun v => d ∣ v), J v w' := by
    dsimp only [K]
    rw [sum_comm]
    simp only [mul_sum]
  rw [he']
  refine signed_layers_bound P w D hw hP _ _ hC (fun e he => ?_)
  rw [sum_comm]
  exact rectangle_divisor_weighted hB hR u L U L' U' d e hd he F G hF hG hF0 hG0

end

end Pascal.Prime
