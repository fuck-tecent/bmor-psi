import Conjectures.Goldbach.OaildGoldRough.FI.FracMomentLayer

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracMomentHolder.lean, Apache-2.0. -/

/-!
# From the moment of each layer to the quadratic form

We use the finite power mean inequality twice. First we sum over common
divisor layers. We then pass from a moment of order 2m to the sum of squares
over pairs of moduli and points of the interval.
-/

noncomputable section
namespace FIGold.FracMoment
open Finset Goldbach.Dyadic2k.HighModulus

theorem full_moment {N R k m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (C : Finset ℕ) (hC : ∀ c ∈ C, N ≤ c ∧ c ≤ 4*N*R)
    (A : ℤ) (V : Finset (ℤ × ℕ))
    (hV : ∀ a ∈ V, a.1.natAbs ≤ 2^k ∧ 0 < a.1.natAbs)
    (hflip : ∀ a ∈ V, flip a ∈ V) (w : ℤ × ℕ → ℂ) (hw : ∀ a ∈ V, ‖w a‖ ≤ 1)
    {E : ℝ} (havg : ∀ i ∈ range (k+1),
      (∑ c ∈ C, count m c A (V.filter (fun a => bucket a = i))) ≤ E) :
    (∑ c ∈ C, ∑ v ∈ (r5MS N).filter (Nat.Coprime c), ‖phaseSum A V w c v‖^(2*m)) ≤
      ((k:ℝ)+1)^(2*m) * (3*(4*(N:ℝ)*R)) * E := by
  let U (i : ℕ) := V.filter (fun a => bucket a = i)
  let L (i c v : ℕ) := ‖phaseSum A (U i) w c v‖^(2*m)
  have hLayer (i : ℕ) (hi : i ∈ range (k+1)) :
      (∑ c ∈ C, ∑ v ∈ (r5MS N).filter (Nat.Coprime c), L i c v) ≤
        3 * (4 * (N:ℝ) * R) * E := by
    have hu (a) (ha : a ∈ U i) : flip a ∈ U i := by
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hflip a ha, ?_⟩
      simpa only [bucket, flip, Int.natAbs_neg] using hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (havg i hi) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    refine (interval_moment hN (hC c hc).1 m A (U i) hu w
      (fun _ ha => hw _ (mem_filter.mp ha).1)).trans ?_
    have hc' : (c : ℝ) ≤ 4 * (N:ℝ) * R := by exact_mod_cast (hC c hc).2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by norm_num))
      (by unfold count; positivity)
  let K : ℝ := ((k:ℝ)+1)^(2*m-1)
  calc
    _ ≤ ∑ c ∈ C, ∑ v ∈ (r5MS N).filter (Nat.Coprime c),
        K * ∑ i ∈ range (k+1), L i c v :=
      sum_le_sum fun c _ => sum_le_sum fun v _ => split_phase hm A V hV w c v
    _ = K * ∑ i ∈ range (k+1), ∑ c ∈ C, ∑ v ∈ (r5MS N).filter (Nat.Coprime c), L i c v := by
      simp only [← mul_sum]
      congr 1
      rw [sum_comm (s := range (k+1)) (t := C)]
      exact sum_congr rfl fun c _ => sum_comm
    _ ≤ K * ∑ _ ∈ range (k+1), 3 * (4 * (N:ℝ) * R) * E :=
      mul_le_mul_of_nonneg_left (sum_le_sum hLayer) (by dsimp only [K]; positivity)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      unfold K
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2*m by omega)]
      ring

theorem card_moduli {N R : ℕ} (hN : 0 < N) (C : Finset ℕ)
    (hC : ∀ c ∈ C, N ≤ c ∧ c ≤ 4*N*R) :
    (C.card : ℝ) ≤ 4 * (N:ℝ) * R := by
  have hsub : C ⊆ Ioc 0 (4*N*R) := fun c hc =>
    mem_Ioc.mpr ⟨hN.trans_le (hC c hc).1, (hC c hc).2⟩
  have h := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact_mod_cast h

theorem short_holder {N R k m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (C : Finset ℕ) (hC : ∀ c ∈ C, N ≤ c ∧ c ≤ 4*N*R)
    (A : ℤ) (V : Finset (ℤ × ℕ))
    (hV : ∀ a ∈ V, a.1.natAbs ≤ 2^k ∧ 0 < a.1.natAbs)
    (hflip : ∀ a ∈ V, flip a ∈ V) (w : ℤ × ℕ → ℂ) (hw : ∀ a ∈ V, ‖w a‖ ≤ 1)
    {E : ℝ} (havg : ∀ i ∈ range (k+1),
      (∑ c ∈ C, count m c A (V.filter (fun a => bucket a = i))) ≤ E) :
    (∑ p ∈ (r3Congruent 1 C (r5MS N)).filter (fun p => p.1.Coprime p.2),
      r5Weight N p.2 * ‖phaseSum A V w p.1 p.2‖^2)^m ≤
      (12 * (N:ℝ) * R * N)^(m-1) * ((k:ℝ)+1)^(2*m) * (3*(4*(N:ℝ)*R)) * E := by
  let S := (r3Congruent 1 C (r5MS N)).filter (fun p => p.1.Coprime p.2)
  let Z (p : ℕ × ℕ) := ‖phaseSum A V w p.1 p.2‖
  have hProd : r3Congruent 1 C (r5MS N) = C ×ˢ r5MS N := by
    exact filter_true_of_mem (fun _ _ => Nat.modEq_one)
  have hcard : (S.card : ℝ) ≤ 12 * (N:ℝ) * R * N := by
    have hs : S ⊆ C ×ˢ r5MS N := (filter_subset _ _).trans hProd.subset
    calc
      _ ≤ ((C ×ˢ r5MS N).card : ℝ) := by exact_mod_cast card_le_card hs
      _ = (C.card : ℝ) * (3 * (N:ℝ)) := by
        rw [card_product, r5MS, Nat.card_Ioc, Nat.sub_zero]
        push_cast
        rfl
      _ ≤ _ := (mul_le_mul_of_nonneg_right (card_moduli hN C hC) (by positivity)).trans_eq
        (by ring)
  have hsel (p : ℕ × ℕ) (_ : p ∈ S) : r5Weight N p.2 * Z p ^ 2 ≤ Z p ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (r5DispersionTest_mem_unit _).2
  have hz := pow_le_pow_left₀
    (sum_nonneg fun p (_ : p ∈ S) => mul_nonneg (r5_weight_nonneg _ _) (sq_nonneg (Z p)))
    (sum_le_sum hsel) m
  refine hz.trans ((pow_sum_bound hm S (fun p => Z p ^ 2) (fun _ _ => sq_nonneg _)).trans ?_)
  have he : (∑ p ∈ S, (Z p ^ 2)^m) =
      ∑ c ∈ C, ∑ v ∈ (r5MS N).filter (Nat.Coprime c), ‖phaseSum A V w c v‖^(2*m) := by
    simp only [S, hProd, sum_filter, sum_product, Z, pow_mul]
  rw [he]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _)
    (full_moment hN hm C hC A V hV hflip w hw havg) (by positivity) (by positivity)).trans_eq ?_
  ring

end FIGold.FracMoment
