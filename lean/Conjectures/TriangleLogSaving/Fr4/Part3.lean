import Conjectures.TriangleLogSaving.Fr4.Part2

namespace Conjectures.TriangleLogSaving.Fr4Aux

open scoped BigOperators Real ComplexConjugate
open Finset MeasureTheory

noncomputable section

private lemma integrableOn_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ x in S, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrableOn_finset_sum_aux s f S fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma sum_biUnion_le_aux {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine (sum_union_le_add_aux (t i) (s.biUnion t) f fun x hx => ?_).trans
      (add_le_add le_rfl (ih fun j hj y hy => hf j (Finset.mem_insert_of_mem hj) y hy))
    exact hf i (Finset.mem_insert_self i s) x (Finset.mem_inter.mp hx).1

/-! ### Section 5: Off-diagonal bounds, windowed covariance, and Fr4 -/

set_option maxHeartbeats 800000 in
lemma opp_sign_bound (d e M R₀ : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    {a b Δ H : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) :
    ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
      (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
        ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖ ≤
      (d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 := by
  have hpi3 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsum_sq (N : ℕ) : ∑ m ∈ Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 := by
    by_cases hN : N = 0
    · simp [hN]
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [show Icc 1 N = insert 1 ((Icc 1 N).filter (fun m => 1 < m)) from by
      ext m; simp only [mem_Icc, mem_insert, mem_filter]; omega, sum_insert (by simp)]
    have h2 : ∑ m ∈ (Icc 1 N).filter (fun m => 1 < m), (1 : ℝ) / (m : ℝ) ^ 2 ≤
        ∑ k ∈ ((Icc 1 N).image Int.ofNat).filter (fun k => 1 < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 := by
      have himg : ((Icc 1 N).filter (fun m => 1 < m)).image Int.ofNat =
          ((Icc 1 N).image Int.ofNat).filter (fun k => 1 < k.natAbs) := by
        ext k; simp only [mem_image, mem_filter]; constructor
        · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩; exact ⟨⟨m, hm1, rfl⟩, by simpa using hm2⟩
        · rintro ⟨⟨m, hm1, rfl⟩, hm2⟩; exact ⟨m, ⟨hm1, by simpa using hm2⟩, rfl⟩
      rw [← himg, sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]; simp
    linarith [sum_inv_sq_tail ((Icc 1 N).image Int.ofNat) (le_refl 1), show (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 by norm_num]
  have hterm : ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀, ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
      (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
        ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖ ≤
      ((d : ℝ) ^ 2 * e ^ 2 / 9) * ((r : ℝ) ^ 3 * (s : ℝ) ^ 3 / Δ ^ 2) *
        ((1 / (m : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2)) := fun r hr s hs m hm n hn => by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr).1
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (mem_Icc.mp hs).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    let u : ℝ := (m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ)
    let v : ℝ := (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)
    have hdr_pos : (0 : ℝ) < ((d * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hr).1; positivity : 0 < d * r ^ 2)
    have hes_pos : (0 : ℝ) < ((e * s ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hs).1; positivity : 0 < e * s ^ 2)
    have hu : 0 < u := div_pos (by positivity) hdr_pos
    have hv : 0 < v := div_pos (by positivity) hes_pos
    have hξ : u + v ≠ 0 := ne_of_gt (add_pos hu hv)
    have hb := (tentWhat_bound hab hΔ hξ).trans (min_le_right _ _)
    rw [abs_of_pos (by positivity : 0 < u + v)] at hb
    have ham : 2 * Real.sqrt u * Real.sqrt v ≤ u + v := by
      have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
      nlinarith [Real.mul_self_sqrt hu.le, Real.mul_self_sqrt hv.le]
    have hcube : 8 * (u * Real.sqrt u) * (v * Real.sqrt v) ≤ (u + v) ^ 3 := by
      calc 8 * (u * Real.sqrt u) * (v * Real.sqrt v)
          = (2 * Real.sqrt u * Real.sqrt v) ^ 3 := by
            rw [mul_pow, mul_pow, show (Real.sqrt u) ^ 3 = (Real.sqrt u) ^ 2 * Real.sqrt u by ring,
              show (Real.sqrt v) ^ 3 = (Real.sqrt v) ^ 2 * Real.sqrt v by ring,
              Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]; ring
        _ ≤ (u + v) ^ 3 := pow_le_pow_left₀ (by positivity) ham 3
    have h1 : (m : ℝ) * (u * Real.sqrt u) ≥ (m : ℝ) ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3) := by
      have hsu : (m : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3) ≤ u * Real.sqrt u := by
        have hsqrt_m : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr hm1
        have hdr : u = (m : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2) := by simp [u]
        have hsqrt_d : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have hdr_sq : ((d : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ((d : ℝ) * (r : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 * (r : ℝ) ^ 3 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            show ((d : ℝ) * (r : ℝ) ^ 2) * (Real.sqrt (d : ℝ) * (r : ℝ)) = ((d : ℝ) * Real.sqrt (d : ℝ)) * (r : ℝ) ^ 3 by ring]
          calc ((d : ℝ) * Real.sqrt (d : ℝ)) * (r : ℝ) ^ 3 ≤ ((d : ℝ) * (d : ℝ)) * (r : ℝ) ^ 3 := by gcongr
            _ = (d : ℝ) ^ 2 * (r : ℝ) ^ 3 := by ring
        rw [hdr, Real.sqrt_div (by positivity)]
        calc (m : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3)
            ≤ (m : ℝ) / (((d : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ((d : ℝ) * (r : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hdr_sq
          _ ≤ ((m : ℝ) * Real.sqrt (m : ℝ)) / (((d : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ((d : ℝ) * (r : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          _ = ((m : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2)) * (Real.sqrt (m : ℝ) / Real.sqrt ((d : ℝ) * (r : ℝ) ^ 2)) := by ring
      calc (m : ℝ) ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3)
          = (m : ℝ) * ((m : ℝ) / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3)) := by ring
        _ ≤ (m : ℝ) * (u * Real.sqrt u) := mul_le_mul_of_nonneg_left hsu (by positivity)
    have h2 : (n : ℝ) * (v * Real.sqrt v) ≥ (n : ℝ) ^ 2 / ((e : ℝ) ^ 2 * (s : ℝ) ^ 3) := by
      have hsqrt_n : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1
      have hsv : (n : ℝ) / ((e : ℝ) ^ 2 * (s : ℝ) ^ 3) ≤ v * Real.sqrt v := by
        have hes : v = (n : ℝ) / ((e : ℝ) * (s : ℝ) ^ 2) := by simp [v]
        have hsqrt_e : Real.sqrt (e : ℝ) ≤ e := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have hes_sq : ((e : ℝ) * (s : ℝ) ^ 2) * Real.sqrt ((e : ℝ) * (s : ℝ) ^ 2) ≤ (e : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            show ((e : ℝ) * (s : ℝ) ^ 2) * (Real.sqrt (e : ℝ) * (s : ℝ)) = ((e : ℝ) * Real.sqrt (e : ℝ)) * (s : ℝ) ^ 3 by ring]
          calc ((e : ℝ) * Real.sqrt (e : ℝ)) * (s : ℝ) ^ 3 ≤ ((e : ℝ) * (e : ℝ)) * (s : ℝ) ^ 3 := by gcongr
            _ = (e : ℝ) ^ 2 * (s : ℝ) ^ 3 := by ring
        rw [hes, Real.sqrt_div (by positivity)]
        calc (n : ℝ) / ((e : ℝ) ^ 2 * (s : ℝ) ^ 3)
            ≤ (n : ℝ) / (((e : ℝ) * (s : ℝ) ^ 2) * Real.sqrt ((e : ℝ) * (s : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hes_sq
          _ ≤ ((n : ℝ) * Real.sqrt (n : ℝ)) / (((e : ℝ) * (s : ℝ) ^ 2) * Real.sqrt ((e : ℝ) * (s : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          _ = ((n : ℝ) / ((e : ℝ) * (s : ℝ) ^ 2)) * (Real.sqrt (n : ℝ) / Real.sqrt ((e : ℝ) * (s : ℝ) ^ 2)) := by ring
      calc (n : ℝ) ^ 2 / ((e : ℝ) ^ 2 * (s : ℝ) ^ 3)
          = (n : ℝ) * ((n : ℝ) / ((e : ℝ) ^ 2 * (s : ℝ) ^ 3)) := by ring
        _ ≤ (n : ℝ) * (v * Real.sqrt v) := mul_le_mul_of_nonneg_left hsv (by positivity)
    have hden : 8 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3 * ((e : ℝ) ^ 2 * (s : ℝ) ^ 3)) ≤
        (m : ℝ) * (n : ℝ) * (u + v) ^ 3 := by
      have hm12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc _ = 8 * (((m : ℝ) ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3)) * ((n : ℝ) ^ 2 / ((e : ℝ) ^ 2 * (s : ℝ) ^ 3))) := by ring
        _ ≤ 8 * (((m : ℝ) * (u * Real.sqrt u)) * ((n : ℝ) * (v * Real.sqrt v))) := mul_le_mul_of_nonneg_left hm12 (by positivity)
        _ = (m : ℝ) * (n : ℝ) * (8 * (u * Real.sqrt u) * (v * Real.sqrt v)) := by ring
        _ ≤ (m : ℝ) * (n : ℝ) * (u + v) ^ 3 := mul_le_mul_of_nonneg_left hcube (by positivity)
    have hpi5 : 9 ≤ 8 * Real.pi ^ 5 := by
      have h3 : (3 : ℝ) ^ 5 ≤ Real.pi ^ 5 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 5
      linarith
    calc (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
          ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) * eExp (u + v) x‖
        ≤ (1 / (Real.pi ^ 2 * ((m : ℝ) * (n : ℝ)))) * (1 / (Real.pi ^ 3 * Δ ^ 2 * (u + v) ^ 3)) :=
          (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
      _ = 1 / (Real.pi ^ 5 * Δ ^ 2 * ((m : ℝ) * (n : ℝ) * (u + v) ^ 3)) := by field_simp
      _ ≤ 1 / (Real.pi ^ 5 * Δ ^ 2 * (8 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ) ^ 3 * ((e : ℝ) ^ 2 * (s : ℝ) ^ 3)))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hden (by positivity))
      _ = ((d : ℝ) ^ 2 * e ^ 2 / (8 * Real.pi ^ 5)) * ((r : ℝ) ^ 3 * (s : ℝ) ^ 3 / Δ ^ 2) * ((1 / (m : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2)) := by
          field_simp
      _ ≤ ((d : ℝ) ^ 2 * e ^ 2 / 9) * ((r : ℝ) ^ 3 * (s : ℝ) ^ 3 / Δ ^ 2) * ((1 / (m : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi5
  have hr_sum : ∑ r ∈ Icc 1 R₀, (r : ℝ) ^ 3 ≤ (R₀ : ℝ) ^ 4 := by
    calc ∑ r ∈ Icc 1 R₀, (r : ℝ) ^ 3 ≤ ∑ _r ∈ Icc 1 R₀, (R₀ : ℝ) ^ 3 := sum_le_sum fun r hr =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hr).2) 3
      _ = (R₀ : ℝ) ^ 4 := by simp [Nat.card_Icc]; ring
  have hs_sum : ∑ s ∈ Icc 1 R₀, (s : ℝ) ^ 3 ≤ (R₀ : ℝ) ^ 4 := by
    calc ∑ s ∈ Icc 1 R₀, (s : ℝ) ^ 3 ≤ ∑ _s ∈ Icc 1 R₀, (R₀ : ℝ) ^ 3 := sum_le_sum fun s hs =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hs).2) 3
      _ = (R₀ : ℝ) ^ 4 := by simp [Nat.card_Icc]; ring
  calc ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, _
      ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          ((d : ℝ) ^ 2 * e ^ 2 / 9) * ((r : ℝ) ^ 3 * (s : ℝ) ^ 3 / Δ ^ 2) * ((1 / (m : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2)) :=
        sum_le_sum fun r hr => sum_le_sum fun s hs => sum_le_sum fun m hm => sum_le_sum fun n hn => hterm r hr s hs m hm n hn
    _ = ((d : ℝ) ^ 2 * e ^ 2 / 9 / Δ ^ 2) * (∑ r ∈ Icc 1 R₀, (r : ℝ) ^ 3) * (∑ s ∈ Icc 1 R₀, (s : ℝ) ^ 3) *
          (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) * (∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2) := by
        symm
        calc ((d : ℝ) ^ 2 * e ^ 2 / 9 / Δ ^ 2) * (∑ r ∈ Icc 1 R₀, (r : ℝ) ^ 3) * (∑ s ∈ Icc 1 R₀, (s : ℝ) ^ 3) *
              (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) * (∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2)
            = (∑ r ∈ Icc 1 R₀, (r : ℝ) ^ 3) * ((∑ s ∈ Icc 1 R₀, (s : ℝ) ^ 3) *
                ((∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) * ((∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2) *
                  ((d : ℝ) ^ 2 * e ^ 2 / 9 / Δ ^ 2)))) := by ring
          _ = ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
                ((d : ℝ) ^ 2 * e ^ 2 / 9) * ((r : ℝ) ^ 3 * (s : ℝ) ^ 3 / Δ ^ 2) * ((1 / (m : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2)) := by
              rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
              rw [sum_mul, mul_sum]; refine sum_congr rfl fun s _ => ?_
              rw [sum_mul, mul_sum, mul_sum]; refine sum_congr rfl fun m _ => ?_
              rw [sum_mul, mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun n _ => by ring
    _ ≤ ((d : ℝ) ^ 2 * e ^ 2 / 9 / Δ ^ 2) * (R₀ : ℝ) ^ 4 * (R₀ : ℝ) ^ 4 * 3 * 3 := by
        gcongr
        · exact hsum_sq M
        · exact hsum_sq M
    _ = (d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 := by ring

set_option maxHeartbeats 800000 in
lemma same_sign_bound (d e M R₀ : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hM : 1 ≤ M) (hR₀ : 1 ≤ R₀)
    {a b Δ H : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) {η Cp : ℝ} (hη : 0 < η) (hCp_pos : 0 < Cp)
    (hpell : ∀ a' b' R' : ℕ, 1 ≤ a' → 1 ≤ b' → 1 ≤ R' → ∀ k : ℤ, k ≠ 0 →
      ((((Icc 1 R') ×ˢ (Icc 1 R')).filter (fun p => (a' : ℤ) * (p.2 : ℤ) ^ 2 - (b' : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) ≤
        Cp * ((a' : ℝ) * b' * R' * |k|) ^ η) :
    ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
      ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (if (m : ℤ) * (e * s ^ 2 : ℕ) = (n : ℤ) * (d * r ^ 2 : ℕ) then 0 else
        ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) ≤
      60 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
        ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η *
        ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by
  let L0 := Nat.log 2 R₀
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi3 : (27 : ℝ) ≤ Real.pi ^ 3 := by nlinarith [Real.pi_gt_three, sq_nonneg Real.pi]
  let Kmax : ℕ := (d + e) * M * R₀ ^ 2
  have hbox_le : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M, ∀ i ∈ range (L0 + 1), ∀ j ∈ range (L0 + 1),
      ∑ r ∈ (Icc 1 R₀).filter (fun r => 2 ^ i ≤ r ∧ r < 2 ^ (i + 1)),
        ∑ s ∈ (Icc 1 R₀).filter (fun s => 2 ^ j ≤ s ∧ s < 2 ^ (j + 1)),
          (if (m : ℤ) * (e * s ^ 2 : ℕ) = (n : ℤ) * (d * r ^ 2 : ℕ) then 0 else
            ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
              eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) ≤
      288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
        ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η := fun m hm n hn i hi j hj => by
    let Bi := (Icc 1 R₀).filter (fun r => 2 ^ i ≤ r ∧ r < 2 ^ (i + 1))
    let Bj := (Icc 1 R₀).filter (fun s => 2 ^ j ≤ s ∧ s < 2 ^ (j + 1))
    have hiL : i ≤ L0 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hjL : j ≤ L0 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2iR : 2 ^ i ≤ R₀ := (Nat.pow_le_pow_right (by norm_num) hiL).trans (Nat.pow_log_le_self 2 (by omega))
    have h2jR : 2 ^ j ≤ R₀ := (Nat.pow_le_pow_right (by norm_num) hjL).trans (Nat.pow_log_le_self 2 (by omega))
    let B1 : ℝ := 16 * (d : ℝ) * e * ((2 ^ (2 * i + 2 * j) : ℕ) : ℝ)
    have hB1_pos : 0 < B1 := by positivity
    have hB1_le : B1 ≤ 16 * (d : ℝ) * e * (R₀ : ℝ) ^ 4 := by
      have hpow : ((2 ^ (2 * i + 2 * j) : ℕ) : ℝ) ≤ (R₀ : ℝ) ^ 4 := by
        exact_mod_cast (by calc 2 ^ (2 * i + 2 * j) = (2 ^ i) ^ 2 * (2 ^ j) ^ 2 := by ring
          _ ≤ R₀ ^ 2 * R₀ ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left h2iR 2) (Nat.pow_le_pow_left h2jR 2)
          _ = R₀ ^ 4 := by ring)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    let Kset := ((Icc (-(Kmax : ℤ)) Kmax).filter (· ≠ 0))
    have hpart : ∑ r ∈ Bi, ∑ s ∈ Bj, (if (m : ℤ) * (e * s ^ 2 : ℕ) = (n : ℤ) * (d * r ^ 2 : ℕ) then 0 else
        ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) ≤
        ∑ k ∈ Kset, ((((Icc 1 R₀) ×ˢ (Icc 1 R₀)).filter
          (fun p => ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) *
          min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3)) := by
      rw [← sum_product']
      have hmap : ∀ p ∈ Bi ×ˢ Bj,
          (if (m : ℤ) * (e * p.2 ^ 2 : ℕ) = (n : ℤ) * (d * p.1 ^ 2 : ℕ) then (0 : ℝ) else
            ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
              eExp ((m : ℝ) / ((d * p.1 ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * p.2 ^ 2 : ℕ) : ℝ)) x‖) ≤
          if (m : ℤ) * (e * p.2 ^ 2 : ℕ) = (n : ℤ) * (d * p.1 ^ 2 : ℕ) then 0 else
            min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * abs ((((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 : ℤ) : ℝ) ^ 3)) := by
        intro p hp
        split_ifs with heq
        · rfl
        · have hp1 := mem_filter.mp (mem_product.mp hp).1
          have hp2 := mem_filter.mp (mem_product.mp hp).2
          have hr1 : 1 ≤ p.1 := (mem_Icc.mp hp1.1).1; have hs1 : 1 ≤ p.2 := (mem_Icc.mp hp2.1).1
          let k : ℤ := ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2
          have hk0 : k ≠ 0 := fun hk => heq (by simp only [k] at hk; push_cast at hk ⊢; linarith)
          let ξ : ℝ := (m : ℝ) / ((d * p.1 ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * p.2 ^ 2 : ℕ) : ℝ)
          have hξ_eq : ξ = (k : ℝ) / ((d : ℝ) * e * p.1 ^ 2 * p.2 ^ 2) := by
            simp only [ξ, k]; push_cast
            have hd0 : (d : ℝ) ≠ 0 := by positivity
            have he0 : (e : ℝ) ≠ 0 := by positivity
            have hp10 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
            have hp20 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.2 ≠ 0)
            field_simp
          have hξ0 : ξ ≠ 0 := by rw [hξ_eq]; exact div_ne_zero (Int.cast_ne_zero.mpr hk0) (by positivity)
          have hξ_lb : |(k : ℝ)| / B1 ≤ |ξ| := by
            rw [hξ_eq, abs_div, abs_of_pos (by positivity : 0 < (d : ℝ) * e * p.1 ^ 2 * p.2 ^ 2)]
            refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
            have hr_lt : (p.1 : ℝ) < 2 * (2 ^ i : ℕ) := by exact_mod_cast (hp1.2.2.trans_eq (pow_succ' 2 i))
            have hs_lt : (p.2 : ℝ) < 2 * (2 ^ j : ℕ) := by exact_mod_cast (hp2.2.2.trans_eq (pow_succ' 2 j))
            calc (d : ℝ) * e * p.1 ^ 2 * p.2 ^ 2 ≤ (d : ℝ) * e * (2 * (2 ^ i : ℕ)) ^ 2 * (2 * (2 ^ j : ℕ)) ^ 2 := by gcongr
              _ = B1 := by simp only [B1]; push_cast; rw [show 2 * i + 2 * j = i * 2 + j * 2 by ring, pow_add, pow_mul, pow_mul]; ring
          refine (tentWhat_bound hab hΔ hξ0).trans (min_le_min le_rfl ?_)
          have hcube : (|(k : ℝ)| / B1) ^ 3 ≤ |ξ| ^ 3 := pow_le_pow_left₀ (by positivity) hξ_lb 3
          calc 1 / (Real.pi ^ 3 * Δ ^ 2 * |ξ| ^ 3) ≤ 1 / (27 * Δ ^ 2 * (|(k : ℝ)| / B1) ^ 3) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right hpi3 (by positivity)) hcube (by positivity) (by positivity))
            _ = B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3) := by rw [div_pow]; field_simp
      refine (sum_le_sum hmap).trans ?_
      -- Group by k ∈ Kset!
      have hsub_prod : Bi ×ˢ Bj ⊆ (Icc 1 R₀) ×ˢ (Icc 1 R₀) := product_subset_product (filter_subset _ _) (filter_subset _ _)
      refine (sum_le_sum_of_subset_of_nonneg hsub_prod fun _ _ _ => by split_ifs <;> positivity).trans ?_
      have hgrp : ∀ p ∈ (Icc 1 R₀) ×ˢ (Icc 1 R₀),
          (if (m : ℤ) * (e * p.2 ^ 2 : ℕ) = (n : ℤ) * (d * p.1 ^ 2 : ℕ) then (0 : ℝ) else
            min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * abs ((((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 : ℤ) : ℝ) ^ 3))) ≤
          ∑ k ∈ Kset, if ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 = k then
            min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3)) else 0 := fun p hp => by
        split_ifs with heq
        · exact sum_nonneg fun _ _ => by split_ifs <;> [exact le_min (sub_nonneg.mpr hab) (by positivity); rfl]
        · let k : ℤ := ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2
          have hk0 : k ≠ 0 := fun hk => heq (by simp only [k] at hk; push_cast at hk ⊢; linarith)
          have hkr : k.natAbs ≤ Kmax := by
            have hp1 := mem_Icc.mp (mem_product.mp hp).1; have hp2 := mem_Icc.mp (mem_product.mp hp).2
            have hm2 := (mem_Icc.mp hm).2; have hn2 := (mem_Icc.mp hn).2
            have hle1 : m * e * p.2 ^ 2 ≤ Kmax := by
              calc m * e * p.2 ^ 2 ≤ M * e * R₀ ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hm2 le_rfl) (Nat.pow_le_pow_left hp2.2 2)
                _ ≤ (d + e) * M * R₀ ^ 2 := Nat.mul_le_mul_right _ (by nlinarith [show 1 ≤ M from hM])
            have hle2 : n * d * p.1 ^ 2 ≤ Kmax := by
              calc n * d * p.1 ^ 2 ≤ M * d * R₀ ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hn2 le_rfl) (Nat.pow_le_pow_left hp1.2 2)
                _ ≤ (d + e) * M * R₀ ^ 2 := Nat.mul_le_mul_right _ (by nlinarith [show 1 ≤ M from hM])
            have h1Z : ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 ≤ (Kmax : ℤ) := by exact_mod_cast hle1
            have h2Z : ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 ≤ (Kmax : ℤ) := by exact_mod_cast hle2
            have hnn1 : 0 ≤ ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 := by positivity
            have hnn2 : 0 ≤ ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 := by positivity
            omega
          have hkmem : k ∈ Kset := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hk0⟩
          exact (single_le_sum (f := fun k' => if k = k' then min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * |(k' : ℝ)| ^ 3)) else 0)
            (fun _ _ => by split_ifs <;> [exact le_min (sub_nonneg.mpr hab) (by positivity); rfl]) hkmem).trans_eq' (by simp [k])
      refine (sum_le_sum hgrp).trans ?_; rw [sum_comm]; refine sum_le_sum fun k _ => ?_
      rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul]; rfl
    have hP_le : ∀ k ∈ Kset,
        ((((Icc 1 R₀) ×ˢ (Icc 1 R₀)).filter
          (fun p => ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) ≤
        Cp * ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η := fun k hk => by
      have hk0 : k ≠ 0 := (mem_filter.mp hk).2
      have h1 := hpell (m * e) (n * d) R₀ (Nat.mul_pos (mem_Icc.mp hm).1 he) (Nat.mul_pos (mem_Icc.mp hn).1 hd) hR₀ k hk0
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hη.le) hCp_pos.le)
      have hm2 : (m : ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hm).2
      have hn2 : (n : ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hn).2
      have hk2 : |(k : ℝ)| ≤ (d + e : ℝ) * M * (R₀ : ℝ) ^ 2 := by
        have := mem_Icc.mp (mem_filter.mp hk).1
        have : |k| ≤ (Kmax : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      calc ((m * e : ℕ) : ℝ) * ((n * d : ℕ) : ℝ) * R₀ * |k|
          ≤ ((M * e : ℝ) * (M * d) * R₀) * ((d + e : ℝ) * M * (R₀ : ℝ) ^ 2) := by push_cast; gcongr
        _ = (M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3 := by ring
    let K₀ := ⌊B1 / Δ⌋₊
    have hsplit_K : Kset ⊆ Kset.filter (fun k => k.natAbs ≤ K₀) ∪ Kset.filter (fun k => K₀ < k.natAbs ∧ k ≠ 0) := fun k hk => by
      by_cases hle : k.natAbs ≤ K₀
      · exact mem_union_left _ (mem_filter.mpr ⟨hk, hle⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hk, by omega, (mem_filter.mp hk).2⟩)
    let PC := Cp * ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η
    have hK_low : ∑ k ∈ Kset.filter (fun k => k.natAbs ≤ K₀),
        ((((Icc 1 R₀) ×ˢ (Icc 1 R₀)).filter (fun p => ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) *
          min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3)) ≤
        32 * (d : ℝ) * e * ((b - a) / Δ) * (R₀ : ℝ) ^ 4 * PC := by
      have hcard_low : (Kset.filter (fun k => k.natAbs ≤ K₀)).card ≤ 2 * K₀ := by
        have hsub : Kset.filter (fun k => k.natAbs ≤ K₀) ⊆ (Icc 1 K₀).image Int.ofNat ∪ (Icc 1 K₀).image (fun u : ℕ => -(u : ℤ)) := fun k hk => by
          have hk0 := (mem_filter.mp (mem_filter.mp hk).1).2
          have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
          have hk2 : k.natAbs ≤ K₀ := (mem_filter.mp hk).2
          rcases Int.natAbs_eq k with hp | hn
          · exact mem_union_left _ (mem_image.mpr ⟨k.natAbs, mem_Icc.mpr ⟨hk1, hk2⟩, hp.symm⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨k.natAbs, mem_Icc.mpr ⟨hk1, hk2⟩, hn.symm⟩)
        calc (Kset.filter (fun k => k.natAbs ≤ K₀)).card
            ≤ ((Icc 1 K₀).image Int.ofNat ∪ (Icc 1 K₀).image (fun u : ℕ => -(u : ℤ))).card := card_le_card hsub
          _ ≤ ((Icc 1 K₀).image Int.ofNat).card + ((Icc 1 K₀).image (fun u : ℕ => -(u : ℤ))).card := card_union_le _ _
          _ ≤ K₀ + K₀ := Nat.add_le_add (card_image_le.trans (by simp [Nat.card_Icc])) (card_image_le.trans (by simp [Nat.card_Icc]))
          _ = 2 * K₀ := by omega
      calc _ ≤ ∑ _k ∈ Kset.filter (fun k => k.natAbs ≤ K₀), PC * (b - a) :=
            sum_le_sum fun k hk => mul_le_mul (hP_le k (mem_filter.mp hk).1) (min_le_left _ _)
              (le_min (sub_nonneg.mpr hab) (by positivity)) (by positivity)
        _ = ((Kset.filter (fun k => k.natAbs ≤ K₀)).card : ℝ) * (PC * (b - a)) := by simp [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (K₀ : ℝ)) * (PC * (b - a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_low) (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
        _ ≤ (2 * (B1 / Δ)) * (PC * (b - a)) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)) (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
        _ = 2 * B1 * ((b - a) / Δ) * PC := by ring
        _ ≤ 32 * (d : ℝ) * e * ((b - a) / Δ) * (R₀ : ℝ) ^ 4 * PC := by
            have : 2 * B1 ≤ 32 * (d : ℝ) * e * (R₀ : ℝ) ^ 4 := by linarith
            nlinarith [show (0 : ℝ) ≤ ((b - a) / Δ) * PC by exact mul_nonneg (div_nonneg (sub_nonneg.mpr hab) hΔ.le) (by positivity)]
    have hK_high : ∑ k ∈ Kset.filter (fun k => K₀ < k.natAbs ∧ k ≠ 0),
        ((((Icc 1 R₀) ×ˢ (Icc 1 R₀)).filter (fun p => ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) *
          min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3)) ≤
        16 * (d : ℝ) * e * (R₀ : ℝ) ^ 4 * PC := by
      have htail := sum_inv_cube_tail Kset K₀
      have hB1_max : B1 / (Δ * ((max 1 K₀ : ℕ) : ℝ)) ≤ 2 := by
        by_cases hK0 : K₀ = 0
        · have hlt : B1 / Δ < 1 := by simpa [K₀, hK0] using Nat.lt_floor_add_one (B1 / Δ)
          calc B1 / (Δ * ((max 1 K₀ : ℕ) : ℝ)) = B1 / Δ := by rw [hK0]; norm_num
            _ ≤ 2 := by linarith
        · have hK1 : 1 ≤ K₀ := Nat.pos_of_ne_zero hK0
          rw [max_eq_right hK1]
          have hlt : B1 / Δ < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one (B1 / Δ)
          have hK1R : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK1
          calc B1 / (Δ * (K₀ : ℝ)) = (B1 / Δ) / (K₀ : ℝ) := by ring
            _ ≤ ((K₀ : ℝ) + 1) / (K₀ : ℝ) := div_le_div_of_nonneg_right hlt.le (by positivity)
            _ = 1 + 1 / (K₀ : ℝ) := by field_simp
            _ ≤ 2 := by have : 1 / (K₀ : ℝ) ≤ 1 := div_le_one_of_le₀ hK1R (by positivity); linarith
      calc _ ≤ ∑ k ∈ Kset.filter (fun k => K₀ < k.natAbs ∧ k ≠ 0),
              (PC * (B1 ^ 3 / (27 * Δ ^ 2))) * ((1 : ℝ) / (k.natAbs : ℝ) ^ 3) :=
            sum_le_sum fun k hk => by
              have hnat : |(k : ℝ)| = (k.natAbs : ℝ) := by simp [Int.cast_abs]
              calc _ ≤ PC * (B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3)) :=
                    mul_le_mul (hP_le k (mem_filter.mp hk).1) (min_le_right _ _) (by positivity) (by positivity)
                _ = (PC * (B1 ^ 3 / (27 * Δ ^ 2))) * ((1 : ℝ) / (k.natAbs : ℝ) ^ 3) := by rw [hnat]; ring
        _ ≤ (PC * (B1 ^ 3 / (27 * Δ ^ 2))) * (4 / ((max 1 K₀ : ℕ) : ℝ) ^ 2) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (4 / 27 : ℝ) * B1 * (B1 / (Δ * ((max 1 K₀ : ℕ) : ℝ))) ^ 2 * PC := by ring
        _ ≤ (4 / 27 : ℝ) * B1 * 4 * PC := by
            have hp2 : (B1 / (Δ * ((max 1 K₀ : ℕ) : ℝ))) ^ 2 ≤ 4 :=
              (pow_le_pow_left₀ (by positivity) hB1_max 2).trans_eq (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) (by positivity)
        _ ≤ B1 * PC := by
            have hle_b : (4 / 27 : ℝ) * B1 * 4 ≤ B1 := by linarith
            exact mul_le_mul_of_nonneg_right hle_b (by positivity)
        _ ≤ 16 * (d : ℝ) * e * (R₀ : ℝ) ^ 4 * PC := mul_le_mul_of_nonneg_right hB1_le (by positivity)
    let fk : ℤ → ℝ := fun k => ((((Icc 1 R₀) ×ˢ (Icc 1 R₀)).filter
      (fun p => ((m * e : ℕ) : ℤ) * (p.2 : ℤ) ^ 2 - ((n * d : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) *
      min (b - a) (B1 ^ 3 / (27 * Δ ^ 2 * |(k : ℝ)| ^ 3))
    have hfk_nn : ∀ k : ℤ, 0 ≤ fk k := fun k => mul_nonneg (Nat.cast_nonneg _)
      (le_min (sub_nonneg.mpr hab) (div_nonneg (pow_nonneg hB1_pos.le 3)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Δ)) (pow_nonneg (abs_nonneg _) 3))))
    have hK_all : ∑ k ∈ Kset, fk k ≤
        ∑ k ∈ Kset.filter (fun k => k.natAbs ≤ K₀), fk k +
        ∑ k ∈ Kset.filter (fun k => K₀ < k.natAbs ∧ k ≠ 0), fk k :=
      (sum_le_sum_of_subset_of_nonneg hsplit_K fun k _ _ => hfk_nn k).trans
        (sum_union_le_add_aux _ _ fk fun k _ => hfk_nn k)
    refine hpart.trans (hK_all.trans ?_)
    have hnn1 : 0 ≤ ((b - a) / Δ) * PC := mul_nonneg (div_nonneg (sub_nonneg.mpr hab) hΔ.le) (by positivity)
    have hnn2 : 0 ≤ (d : ℝ) * e * (R₀ : ℝ) ^ 4 * PC := by positivity
    nlinarith
  have hm_part : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
      ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (if (m : ℤ) * (e * s ^ 2 : ℕ) = (n : ℤ) * (d * r ^ 2 : ℕ) then 0 else
        ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) ≤
      288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
        ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η * ((L0 + 1 : ℕ) : ℝ) ^ 2 := fun m hm n hn => by
    have hsplit_R : Icc 1 R₀ ⊆ (range (L0 + 1)).biUnion (fun i => (Icc 1 R₀).filter (fun r => 2 ^ i ≤ r ∧ r < 2 ^ (i + 1))) := fun r hr =>
      mem_biUnion.mpr ⟨Nat.log 2 r, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hr).2)),
        mem_filter.mpr ⟨hr, Nat.pow_log_le_self 2 (Nat.pos_of_ne_zero (by have := (mem_Icc.mp hr).1; omega) |> Nat.ne_of_gt),
          Nat.lt_pow_succ_log_self (by norm_num) r⟩⟩
    calc ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, _
        ≤ ∑ i ∈ range (L0 + 1), ∑ r ∈ (Icc 1 R₀).filter (fun r => 2 ^ i ≤ r ∧ r < 2 ^ (i + 1)),
            ∑ j ∈ range (L0 + 1), ∑ s ∈ (Icc 1 R₀).filter (fun s => 2 ^ j ≤ s ∧ s < 2 ^ (j + 1)), _ := by
          refine (sum_le_sum_of_subset_of_nonneg hsplit_R fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity).trans ?_
          refine (sum_biUnion_le_aux (range (L0 + 1)) _ _ fun _ _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity).trans
            (sum_le_sum fun i _ => sum_le_sum fun r _ => ?_)
          exact (sum_le_sum_of_subset_of_nonneg hsplit_R fun _ _ _ => by split_ifs <;> positivity).trans
            (sum_biUnion_le_aux (range (L0 + 1)) _ _ fun _ _ _ _ => by split_ifs <;> positivity)
      _ = ∑ i ∈ range (L0 + 1), ∑ j ∈ range (L0 + 1),
            ∑ r ∈ (Icc 1 R₀).filter (fun r => 2 ^ i ≤ r ∧ r < 2 ^ (i + 1)),
              ∑ s ∈ (Icc 1 R₀).filter (fun s => 2 ^ j ≤ s ∧ s < 2 ^ (j + 1)), _ := by
          refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
      _ ≤ ∑ _i ∈ range (L0 + 1), ∑ _j ∈ range (L0 + 1),
            288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
              ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => hbox_le m hm n hn i hi j hj
      _ = _ := by simp [sum_const, card_range, nsmul_eq_mul]; ring
  calc ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) * _
      ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
          (288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
            ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η * ((L0 + 1 : ℕ) : ℝ) ^ 2) :=
        sum_le_sum fun m hm => sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hm_part m hm n hn) (by positivity)
    _ = ((1 / Real.pi ^ 2) * (288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η * ((L0 + 1 : ℕ) : ℝ) ^ 2)) *
          (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ)) * (∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ)) := by
        symm; simp only [sum_mul, mul_sum]
        refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
    _ ≤ ((1 / 9 : ℝ) * (288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η * ((L0 + 1 : ℕ) : ℝ) ^ 2)) *
          (1 + Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) := by
        have hpi_le : (1 : ℝ) / Real.pi ^ 2 ≤ 1 / 9 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi2
        have hm_le : ∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := sum_inv_le_log hM
        have hm_nn : 0 ≤ ∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) := sum_nonneg fun _ _ => by positivity
        have hc_nn : 0 ≤ 288 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
            ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η * ((L0 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hpi_le hc_nn) hm_le hm_nn (by positivity))
          hm_le hm_nn (mul_nonneg (by positivity) (by linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)]))
    _ ≤ _ := by
        have : (1 / 9 : ℝ) * 288 = 32 := by norm_num
        nlinarith [show (0 : ℝ) ≤ Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η * ((L0 + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 by
          exact mul_nonneg (by positivity) (sq_nonneg _)]

def sawS (d R₀ : ℕ) (H x : ℝ) : ℝ :=
  ∑ r ∈ Icc 1 R₀, (ArithmeticFunction.moebius r : ℝ) * saw H (d * r ^ 2) x

def polyS (d R₀ M : ℕ) (H x : ℝ) : ℂ :=
  ∑ r ∈ Icc 1 R₀, ((ArithmeticFunction.moebius r : ℝ) : ℂ) * polySaw M H (d * r ^ 2) x

set_option maxHeartbeats 800000 in
lemma window_cov_bound (d e M R₀ : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hM : 1 ≤ M) (hR₀ : 1 ≤ R₀)
    {a b Δ H : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) {η Cp : ℝ} (hη : 0 < η) (hCp_pos : 0 < Cp)
    (hpell : ∀ a' b' R' : ℕ, 1 ≤ a' → 1 ≤ b' → 1 ≤ R' → ∀ k : ℤ, k ≠ 0 →
      ((((Icc 1 R') ×ˢ (Icc 1 R')).filter (fun p => (a' : ℤ) * (p.2 : ℤ) ^ 2 - (b' : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) ≤
        Cp * ((a' : ℝ) * b' * R' * |k|) ^ η) :
    |(∫ x in Set.Icc (a - Δ) (b + Δ), tentW a b Δ x * (sawS d R₀ H x * sawS e R₀ H x)) -
      (b - a) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
        (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) *
          ((Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ) ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (e * s ^ 2 : ℕ)) *
            Int.fract (H / (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ)) *
            (1 - Int.fract (H / (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ))))| ≤
      4 * (R₀ : ℝ) ^ 2 * (b - a + 2 * Δ + (d + e) * (R₀ : ℝ) ^ 2) / Real.sqrt (M : ℝ) +
        (b - a) * (R₀ : ℝ) ^ 2 * (2 / Real.sqrt (M : ℝ)) +
        2 * (d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 +
        120 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η *
          ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by
  let a' := a - Δ; let b' := b + Δ
  have ha'b' : a' ≤ b' := by linarith
  have hm_Sd : Measurable (sawS d R₀ H) := Finset.measurable_sum _ fun r _ => Measurable.const_mul (measurable_saw H _) _
  have hm_Se : Measurable (sawS e R₀ H) := Finset.measurable_sum _ fun s _ => Measurable.const_mul (measurable_saw H _) _
  have hm_Pd : Measurable (polyS d R₀ M H) := Finset.measurable_sum _ fun r _ => Measurable.const_mul (measurable_polySaw M H _) _
  have hm_Pe : Measurable (polyS e R₀ M H) := Finset.measurable_sum _ fun s _ => Measurable.const_mul (measurable_polySaw M H _) _
  have bS_all (c : ℕ) (hc : 1 ≤ c) : ∀ x, ‖(sawS c R₀ H x : ℂ)‖ ≤ R₀ := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold sawS
    calc |∑ r ∈ Icc 1 R₀, (ArithmeticFunction.moebius r : ℝ) * saw H (c * r ^ 2) x|
        ≤ ∑ r ∈ Icc 1 R₀, |(ArithmeticFunction.moebius r : ℝ) * saw H (c * r ^ 2) x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Icc 1 R₀, (1 : ℝ) := sum_le_sum fun r hr => by
          rw [abs_mul]
          exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)) (abs_nonneg _)
            (abs_saw_le_one H (by have := (mem_Icc.mp hr).1; positivity) x)
      _ = R₀ := by simp [Nat.card_Icc]
  have bSd : ∀ x, ‖(sawS d R₀ H x : ℂ)‖ ≤ R₀ := bS_all d hd
  have bSe : ∀ x, ‖(sawS e R₀ H x : ℂ)‖ ≤ R₀ := bS_all e he
  let CPd := ∑ r ∈ Icc 1 R₀, ∑ m ∈ freqSet M, ‖cCoeff H (d * r ^ 2) m‖
  let CPe := ∑ s ∈ Icc 1 R₀, ∑ n ∈ freqSet M, ‖cCoeff H (e * s ^ 2) n‖
  have bPd : ∀ x, ‖polyS d R₀ M H x‖ ≤ CPd := fun x => (norm_sum_le _ _).trans (sum_le_sum fun r _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)) (norm_polySaw_le M H _ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have bPe : ∀ x, ‖polyS e R₀ M H x‖ ≤ CPe := fun x => (norm_sum_le _ _).trans (sum_le_sum fun s _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)) (norm_polySaw_le M H _ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hS_L2 (c : ℕ) (hc : 1 ≤ c) : ∫ x in Set.Icc a' b', ‖(sawS c R₀ H x : ℂ)‖ ^ 2 ≤ (b - a + 2 * Δ) * (R₀ : ℝ) ^ 2 := by
    have bSc : ∀ x, ‖(sawS c R₀ H x : ℂ)‖ ≤ R₀ := bS_all c hc
    refine (setIntegral_mono_on (int_bdd ((Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun r _ =>
      Measurable.const_mul (measurable_saw H _) _)).norm.pow_const 2) (C := (R₀ : ℝ) ^ 2) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (bSc x) 2)
      (integrableOn_const (C := (R₀ : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ =>
        pow_le_pow_left₀ (norm_nonneg _) (bSc x) 2).trans_eq ?_
    rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hE_L2 (c : ℕ) (hc : 1 ≤ c) : ∫ x in Set.Icc a' b', ‖(sawS c R₀ H x : ℂ) - polyS c R₀ M H x‖ ^ 2 ≤
      (R₀ : ℝ) ^ 2 * (2 * (b - a + 2 * Δ + c * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ))) := by
    have hpt : ∀ x, ‖(sawS c R₀ H x : ℂ) - polyS c R₀ M H x‖ ^ 2 ≤
        (R₀ : ℝ) * ∑ r ∈ Icc 1 R₀, ‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖ ^ 2 := fun x => by
      have hsub : (sawS c R₀ H x : ℂ) - polyS c R₀ M H x =
          ∑ r ∈ Icc 1 R₀, ((ArithmeticFunction.moebius r : ℝ) : ℂ) * ((saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x) := by
        simp only [sawS, polyS, Complex.ofReal_sum, Complex.ofReal_mul, ← sum_sub_distrib, ← mul_sub]
      rw [hsub]
      have h1 : ‖∑ r ∈ Icc 1 R₀, ((ArithmeticFunction.moebius r : ℝ) : ℂ) * ((saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x)‖ ≤
          ∑ r ∈ Icc 1 R₀, ‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖ := (norm_sum_le _ _).trans (sum_le_sum fun r _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)) le_rfl (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 R₀) (f := fun r => ‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    have hm_r (r : ℕ) : Measurable (fun x => ‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖ ^ 2) :=
      ((Complex.continuous_ofReal.measurable.comp (measurable_saw H _)).sub (measurable_polySaw M H _)).norm.pow_const 2
    have hbr (r : ℕ) (hr : r ∈ Icc 1 R₀) : ∀ x, ‖‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖ ^ 2‖ ≤
        (1 + ∑ m ∈ freqSet M, ‖cCoeff H (c * r ^ 2) m‖) ^ 2 := fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
        (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one H (by have := (mem_Icc.mp hr).1; positivity) x)
        (norm_polySaw_le M H _ x))) 2
    have hi_sum := (integrableOn_finset_sum_aux (Icc 1 R₀) _ (Set.Icc a' b') fun r hr => int_bdd (hm_r r) (hbr r hr) (a := a') (b := b')).const_mul (R₀ : ℝ)
    have hm_l : Measurable (fun x => ‖(sawS c R₀ H x : ℂ) - polyS c R₀ M H x‖ ^ 2) :=
      ((Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum (Icc 1 R₀) fun r _ => Measurable.const_mul (measurable_saw H (c * r ^ 2)) _)).sub
        (Finset.measurable_sum (Icc 1 R₀) fun r _ => Measurable.const_mul (measurable_polySaw M H (c * r ^ 2)) _)).norm.pow_const 2
    have hi_l := int_bdd hm_l (C := ((R₀ : ℝ) + ∑ r ∈ Icc 1 R₀, ∑ m ∈ freqSet M, ‖cCoeff H (c * r ^ 2) m‖) ^ 2) (a := a') (b := b') fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sub_le _ _).trans (add_le_add (bS_all c hc x) ?_)
      · unfold polyS
        refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r))
          (norm_polySaw_le M H _ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc _ ≤ ∫ x in Set.Icc a' b', (R₀ : ℝ) * ∑ r ∈ Icc 1 R₀, ‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖ ^ 2 :=
          setIntegral_mono_on hi_l hi_sum measurableSet_Icc fun x _ => hpt x
      _ = (R₀ : ℝ) * ∑ r ∈ Icc 1 R₀, ∫ x in Set.Icc a' b', ‖(saw H (c * r ^ 2) x : ℂ) - polySaw M H (c * r ^ 2) x‖ ^ 2 := by
          rw [integral_const_mul, setIntegral_finset_sum_aux _ _ _ fun r hr => int_bdd (hm_r r) (hbr r hr)]
      _ ≤ (R₀ : ℝ) * ∑ r ∈ Icc 1 R₀, (2 * (b - a + 2 * Δ + (c * r ^ 2 : ℕ)) / (Real.pi ^ 2 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => by
            have hcr : 0 < c * r ^ 2 := by have := (mem_Icc.mp hr).1; positivity
            have hsub := integral_Icc_saw_sub_polySaw_le M hM H hcr ha'b'
            rw [show b' - a' = b - a + 2 * Δ by dsimp only [a', b']; ring] at hsub
            exact hsub) (by positivity)
      _ ≤ (R₀ : ℝ) * ∑ _r ∈ Icc 1 R₀, (2 * (b - a + 2 * Δ + c * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => by
            have : (r : ℝ) ≤ R₀ := by exact_mod_cast (mem_Icc.mp hr).2
            push_cast; gcongr) (by positivity)
      _ = _ := by simp [Nat.card_Icc]; ring
  have hP_L2 : ∫ x in Set.Icc a' b', ‖polyS d R₀ M H x‖ ^ 2 ≤
      2 * ((b - a + 2 * Δ) * (R₀ : ℝ) ^ 2 + (R₀ : ℝ) ^ 2 * (2 * (b - a + 2 * Δ + d * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ)))) := by
    have hpt : ∀ x, ‖polyS d R₀ M H x‖ ^ 2 ≤ 2 * ‖(sawS d R₀ H x : ℂ)‖ ^ 2 + 2 * ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖ ^ 2 := fun x => by
      have : ‖polyS d R₀ M H x‖ ≤ ‖(sawS d R₀ H x : ℂ)‖ + ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (sawS d R₀ H x : ℂ) ((sawS d R₀ H x : ℂ) - polyS d R₀ M H x)
      nlinarith [sq_nonneg (‖(sawS d R₀ H x : ℂ)‖ - ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖), norm_nonneg (polyS d R₀ M H x)]
    have i1 : IntegrableOn (fun x => 2 * ‖(sawS d R₀ H x : ℂ)‖ ^ 2) (Set.Icc a' b') :=
      (int_bdd ((Complex.continuous_ofReal.measurable.comp hm_Sd).norm.pow_const 2) (C := (R₀ : ℝ) ^ 2) (a := a') (b := b') fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (bSd x) 2).const_mul 2
    have i2 : IntegrableOn (fun x => 2 * ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖ ^ 2) (Set.Icc a' b') :=
      (int_bdd (((Complex.continuous_ofReal.measurable.comp hm_Sd).sub hm_Pd).norm.pow_const 2) (C := ((R₀ : ℝ) + CPd) ^ 2) (a := a') (b := b') fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (bSd x) (bPd x))) 2).const_mul 2
    have iP := int_bdd (hm_Pd.norm.pow_const 2) (C := CPd ^ 2) (a := a') (b := b') fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (bPd x) 2
    calc _ ≤ ∫ x in Set.Icc a' b', (2 * ‖(sawS d R₀ H x : ℂ)‖ ^ 2 + 2 * ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖ ^ 2) :=
          setIntegral_mono_on iP (i1.add i2) measurableSet_Icc fun x _ => hpt x
      _ = (2 * ∫ x in Set.Icc a' b', ‖(sawS d R₀ H x : ℂ)‖ ^ 2) + 2 * ∫ x in Set.Icc a' b', ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖ ^ 2 := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith [hS_L2 d hd, hE_L2 d hd]
  have hl2 := l2_w_prod_sub_le ha'b' (measurable_tentW a b Δ) (tentW_nonneg a b Δ) (tentW_le_one a b hΔ)
    (Complex.continuous_ofReal.measurable.comp hm_Sd) (Complex.continuous_ofReal.measurable.comp hm_Se) hm_Pd hm_Pe
    bSd bSe bPd bPe
  -- Bound hl2 cleanly by 4 * R₀^2 * √((b-a+2Δ)(b-a+2Δ+(d+e)R₀^2)/M)
  have hdiff_SP : ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) *
      ((sawS d R₀ H x : ℂ) * conj (sawS e R₀ H x : ℂ) - polyS d R₀ M H x * conj (polyS e R₀ M H x))‖ ≤
      4 * (R₀ : ℝ) ^ 2 * (b - a + 2 * Δ + (d + e) * (R₀ : ℝ) ^ 2) / Real.sqrt (M : ℝ) := by
    let B := b - a + 2 * Δ + (d + e) * (R₀ : ℝ) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hS_bd (c : ℕ) (hc : 1 ≤ c) : ∫ x in Set.Icc a' b', ‖(sawS c R₀ H x : ℂ)‖ ^ 2 ≤ (R₀ : ℝ) ^ 2 * B :=
      (hS_L2 c hc).trans (by nlinarith [show 0 ≤ (d + e : ℝ) * (R₀ : ℝ) ^ 2 by positivity])
    have hE_bd (c : ℕ) (hc : 1 ≤ c) (hc_le : (c : ℝ) ≤ d + e) :
        ∫ x in Set.Icc a' b', ‖(sawS c R₀ H x : ℂ) - polyS c R₀ M H x‖ ^ 2 ≤ (R₀ : ℝ) ^ 2 * B / (M : ℝ) := by
      have hsub : b - a + 2 * Δ + c * (R₀ : ℝ) ^ 2 ≤ B := by
        dsimp only [B]; nlinarith [show 0 ≤ (R₀ : ℝ) ^ 2 by positivity]
      have h2B : 2 * (b - a + 2 * Δ + c * (R₀ : ℝ) ^ 2) ≤ Real.pi ^ 2 * B := by nlinarith [hpi9, hsub]
      have hdiv : 2 * (b - a + 2 * Δ + c * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ)) ≤ B / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [h2B, show (0 : ℝ) ≤ M by positivity]
      calc _ ≤ (R₀ : ℝ) ^ 2 * (2 * (b - a + 2 * Δ + c * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ))) := hE_L2 c hc
        _ ≤ (R₀ : ℝ) ^ 2 * (B / (M : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (R₀ : ℝ) ^ 2 * B / (M : ℝ) := by ring
    have hP_bd : ∫ x in Set.Icc a' b', ‖polyS d R₀ M H x‖ ^ 2 ≤ 4 * (R₀ : ℝ) ^ 2 * B := by
      have hsub_d : b - a + 2 * Δ + d * (R₀ : ℝ) ^ 2 ≤ B := by
        dsimp only [B]; nlinarith [show 0 ≤ (R₀ : ℝ) ^ 2 by positivity]
      have h2B_d : 2 * (b - a + 2 * Δ + d * (R₀ : ℝ) ^ 2) ≤ Real.pi ^ 2 * B := by nlinarith [hpi9, hsub_d]
      have hdiv_d : 2 * (b - a + 2 * Δ + d * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ)) ≤ B := by
        rw [div_le_iff₀ (by positivity)]
        calc 2 * (b - a + 2 * Δ + d * (R₀ : ℝ) ^ 2) ≤ Real.pi ^ 2 * B := h2B_d
          _ ≤ Real.pi ^ 2 * B * (M : ℝ) := le_mul_of_one_le_right (by positivity) hM1
          _ = B * (Real.pi ^ 2 * (M : ℝ)) := by ring
      have hba_le : (b - a + 2 * Δ) * (R₀ : ℝ) ^ 2 ≤ (R₀ : ℝ) ^ 2 * B := by
        dsimp only [B]; nlinarith [show 0 ≤ (d + e : ℝ) * (R₀ : ℝ) ^ 2 by positivity]
      calc _ ≤ 2 * ((b - a + 2 * Δ) * (R₀ : ℝ) ^ 2 + (R₀ : ℝ) ^ 2 * (2 * (b - a + 2 * Δ + d * (R₀ : ℝ) ^ 2) / (Real.pi ^ 2 * (M : ℝ)))) := hP_L2
        _ ≤ 2 * ((R₀ : ℝ) ^ 2 * B + (R₀ : ℝ) ^ 2 * B) := by gcongr
        _ = 4 * (R₀ : ℝ) ^ 2 * B := by ring
    have ht1 : Real.sqrt (∫ x in Set.Icc a' b', ‖(sawS d R₀ H x : ℂ) - polyS d R₀ M H x‖ ^ 2) *
        Real.sqrt (∫ x in Set.Icc a' b', ‖(sawS e R₀ H x : ℂ)‖ ^ 2) ≤ (R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ) := by
      calc _ ≤ Real.sqrt ((R₀ : ℝ) ^ 2 * B / (M : ℝ)) * Real.sqrt ((R₀ : ℝ) ^ 2 * B) :=
            mul_le_mul (Real.sqrt_le_sqrt (hE_bd d hd (by linarith))) (Real.sqrt_le_sqrt (hS_bd e he)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (((R₀ : ℝ) ^ 2 * B) ^ 2 / (M : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
        _ = ((R₀ : ℝ) ^ 2 * B) / Real.sqrt (M : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have ht2 : Real.sqrt (∫ x in Set.Icc a' b', ‖polyS d R₀ M H x‖ ^ 2) *
        Real.sqrt (∫ x in Set.Icc a' b', ‖(sawS e R₀ H x : ℂ) - polyS e R₀ M H x‖ ^ 2) ≤ 2 * ((R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ)) := by
      calc _ ≤ Real.sqrt (4 * (R₀ : ℝ) ^ 2 * B) * Real.sqrt ((R₀ : ℝ) ^ 2 * B / (M : ℝ)) :=
            mul_le_mul (Real.sqrt_le_sqrt hP_bd) (Real.sqrt_le_sqrt (hE_bd e he (by linarith))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (4 * (((R₀ : ℝ) ^ 2 * B) ^ 2 / (M : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
        _ = 2 * ((R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
              show Real.sqrt 4 = 2 by norm_num]
    dsimp only [Function.comp_apply] at hl2
    have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ) := by positivity
    calc _ ≤ (R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ) + 2 * ((R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ)) :=
          hl2.trans (add_le_add ht1 ht2)
      _ ≤ 4 * ((R₀ : ℝ) ^ 2 * B / Real.sqrt (M : ℝ)) := by linarith
      _ = 4 * (R₀ : ℝ) ^ 2 * (b - a + 2 * Δ + (d + e) * (R₀ : ℝ) ^ 2) / Real.sqrt (M : ℝ) := by
          dsimp only [B]; ring
  have hP_exp : ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x)) =
      ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ freqSet M, ∑ n ∈ freqSet M, (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)) *
          ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) *
            eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x := by
    have hfun : (fun x => (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x))) =
        fun x => ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ freqSet M, ∑ n ∈ freqSet M,
          ((((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n))) *
          ((tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) := by
      ext x; unfold polyS polySaw
      rw [map_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [map_mul, Complex.conj_ofReal, map_sum, mul_sum (a := ((ArithmeticFunction.moebius r : ℝ) : ℂ)), sum_mul, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp_rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold eExp
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_intCast, map_intCast]
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((x / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * (-Complex.I) * (n : ℂ) * ((x / ((e * s ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_comm (tentW a b Δ x : ℂ), mul_assoc, mul_assoc]
      calc _ = (((ArithmeticFunction.moebius r : ℤ) : ℂ) * ((ArithmeticFunction.moebius s : ℤ) : ℂ) *
            (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n))) *
            ((tentW a b Δ x : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((x / ((d * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * (-Complex.I) * (n : ℂ) * ((x / ((e * s ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [hexp]; push_cast; ring
    rw [hfun]
    have hi_term (r s : ℕ) (m n : ℤ) : IntegrableOn (fun x =>
        ((((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
          (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n))) *
        ((tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x)) (Set.Icc a' b') :=
      int_bdd (Measurable.const_mul ((Complex.continuous_ofReal.measurable.comp (measurable_tentW a b Δ)).mul (measurable_eExp _)) _)
        (C := ‖cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)‖) fun x => by
          rw [norm_mul, norm_mul (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ),
            Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_mul (tentW a b Δ x : ℂ),
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentW_nonneg a b Δ x), norm_eExp, mul_one]
          have hm1 : |(ArithmeticFunction.moebius r : ℝ)| * |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 :=
            mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)) (abs_nonneg _)
              (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s))
          calc _ ≤ 1 * ‖cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)‖ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)) (tentW_le_one a b hΔ x) (tentW_nonneg a b Δ x) (by positivity)
            _ = _ := by ring
    rw [setIntegral_finset_sum_aux _ _ _ fun r _ => integrableOn_finset_sum_aux _ _ _ fun s _ =>
      integrableOn_finset_sum_aux _ _ _ fun m _ => integrableOn_finset_sum_aux _ _ _ fun n _ => hi_term r s m n]
    refine sum_congr rfl fun r _ => ?_
    rw [setIntegral_finset_sum_aux _ _ _ fun s _ => integrableOn_finset_sum_aux _ _ _ fun m _ => integrableOn_finset_sum_aux _ _ _ fun n _ => hi_term r s m n]
    refine sum_congr rfl fun s _ => ?_
    rw [setIntegral_finset_sum_aux _ _ _ fun m _ => integrableOn_finset_sum_aux _ _ _ fun n _ => hi_term r s m n]
    trans ∑ m ∈ freqSet M, ∑ n ∈ freqSet M,
        ((((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
          (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n))) *
        ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x
    · refine sum_congr rfl fun m _ => ?_
      rw [setIntegral_finset_sum_aux _ _ _ fun n _ => hi_term r s m n]
      refine sum_congr rfl fun n _ => ?_
      exact integral_const_mul _ _
    · simp_rw [mul_assoc, ← mul_sum]
  let Jfn := fun r s : ℕ => (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ) ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (e * s ^ 2 : ℕ)) *
    Int.fract (H / (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ)) * (1 - Int.fract (H / (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ)))
  let Dsum := fun r s : ℕ => ∑ m ∈ freqSet M, ∑ n ∈ freqSet M,
    if m * ((e * s ^ 2 : ℕ) : ℤ) = n * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n) else 0
  have hterm_split : ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀,
      (∑ m ∈ freqSet M, ∑ n ∈ freqSet M, (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)) *
        ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) *
          eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) -
      ((b - a : ℝ) : ℂ) * ((Jfn r s : ℝ) : ℂ) =
      ((b - a : ℝ) : ℂ) * (Dsum r s - (Jfn r s : ℂ)) +
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
        ((cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
          (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
        (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
          (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) +
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
        (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
          (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
          (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) := by
    intro r hr s hs
    have hA : 0 < d * r ^ 2 := by have := (mem_Icc.mp hr).1; positivity
    have hB : 0 < e * s ^ 2 := by have := (mem_Icc.mp hs).1; positivity
    have hfreq_bij : ∀ f : ℤ → ℂ, ∑ m ∈ freqSet M, f m =
        ∑ m ∈ Icc 1 M, (f (m : ℤ) + f (-(m : ℤ))) := fun f => by
      have hdisj : Disjoint ((Icc 1 M).image (fun m : ℕ => (m : ℤ))) ((Icc 1 M).image (fun m : ℕ => -(m : ℤ))) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          obtain ⟨a, ha, rfl⟩ := mem_image.mp h1; obtain ⟨b, hb, hba⟩ := mem_image.mp h2
          have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega
      have heq : freqSet M = (Icc 1 M).image (fun m : ℕ => (m : ℤ)) ∪ (Icc 1 M).image (fun m : ℕ => -(m : ℤ)) := by
        ext k; simp only [freqSet, mem_filter, mem_Icc, mem_union, mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, hk0⟩
          by_cases hkpos : 0 < k
          · left; exact ⟨k.natAbs, ⟨Int.natAbs_pos.mpr hk0, by omega⟩, Int.natAbs_of_nonneg hkpos.le⟩
          · right; exact ⟨k.natAbs, ⟨Int.natAbs_pos.mpr hk0, by omega⟩, by omega⟩
        · rintro (⟨a, ⟨ha1, ha2⟩, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
      rw [heq, sum_union hdisj, sum_image (fun _ _ _ _ h => Nat.cast_inj.mp h),
        sum_image (fun _ _ _ _ h => Nat.cast_inj.mp (neg_inj.mp h)), sum_add_distrib]
    have hdiag_int : ∀ m ∈ freqSet M, ∀ n ∈ freqSet M,
        m * ((e * s ^ 2 : ℕ) : ℤ) = n * ((d * r ^ 2 : ℕ) : ℤ) →
        ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x =
        ((b - a : ℝ) : ℂ) := fun m _ n _ heq => by
      have h0 : (m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ) = 0 := by
        have h1 : (0 : ℝ) < d * r ^ 2 := by exact_mod_cast hA
        have h2 : (0 : ℝ) < e * s ^ 2 := by exact_mod_cast hB
        have heqR : (m : ℝ) * ((e * s ^ 2 : ℕ) : ℝ) = (n : ℝ) * ((d * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast heq
        field_simp; linarith
      rw [h0]; simp only [eExp, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      exact tentWhat_zero hab hΔ
    have hopp_ne : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
        (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) ≠ -(n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) ∧
        -(m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) ≠ (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) := fun m hm n hn => by
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1; have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hA' : (0 : ℤ) < (d * r ^ 2 : ℕ) := by exact_mod_cast hA
      have hB' : (0 : ℤ) < (e * s ^ 2 : ℕ) := by exact_mod_cast hB
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have hsame_neg : ∀ m n : ℕ, (-(m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = -(n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ)) ↔
        ((m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ)) := fun m n => by
      constructor <;> intro h <;> linarith
    have hex1 : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
        (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = -(n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) (-n)) else 0) = 0 :=
      fun m hm n hn => if_neg (hopp_ne m hm n hn).1
    have hex2 : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
        (if -(m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) (-m) * conj (cCoeff H (e * s ^ 2) n) else 0) = 0 :=
      fun m hm n hn => if_neg (hopp_ne m hm n hn).2
    have hpush : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
        (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)) * (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
        (cCoeff H (d * r ^ 2) (-m) * conj (cCoeff H (e * s ^ 2) (-n))) * (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x) =
        ((b - a : ℝ) : ℂ) * ((if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n) else 0) +
          (if -(m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = -(n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) (-m) * conj (cCoeff H (e * s ^ 2) (-n)) else 0)) +
        (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
          (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
          (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) := fun m hm n hn => by
      simp only [hsame_neg m n]
      by_cases heq : (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ)
      · rw [if_pos heq, if_pos heq, if_pos heq]
        have h0 : (m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ) = 0 := by
          have h1 : (0 : ℝ) < ((d * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hA
          have h2 : (0 : ℝ) < ((e * s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hB
          have heqR : (m : ℝ) * ((e * s ^ 2 : ℕ) : ℝ) = (n : ℝ) * ((d * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast heq
          field_simp; linarith
        rw [h0, neg_zero]
        dsimp only [a', b']
        simp only [eExp, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, tentWhat_zero hab hΔ]
        ring
      · rw [if_neg heq, if_neg heq, if_neg heq]; ring
    dsimp only [Dsum]
    simp_rw [hfreq_bij, sum_add_distrib]
    have hzero1 : ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
        (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = -(n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) (-n)) else 0) = 0 := by
      rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => hex1 m hm n hn]; simp
    have hzero2 : ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
        (if -(m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) (-m) * conj (cCoeff H (e * s ^ 2) n) else 0) = 0 := by
      rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => hex2 m hm n hn]; simp
    rw [hzero1, hzero2, add_zero, zero_add]
    have hneg_add : ∀ u v : ℝ, -u - v = -(u + v) := fun u v => by ring
    have hneg_sub : ∀ u v : ℝ, -u + v = -(u - v) := fun u v => by ring
    simp_rw [Int.cast_neg, Int.cast_natCast, neg_div, sub_neg_eq_add, hneg_add, hneg_sub]
    have hdiag_same :
        (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x)) +
        (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) =
        ((b - a : ℝ) : ℂ) *
          ((∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n) else 0) +
           (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, if -(m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = -(n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then cCoeff H (d * r ^ 2) (-m) * conj (cCoeff H (e * s ^ 2) (-n)) else 0)) +
        ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
            (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
            (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) := by
      simp_rw [← sum_add_distrib]
      rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => hpush m hm n hn]
      simp_rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
    linear_combination hdiag_same
  have hP_diff : ‖(∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x))) -
      ((b - a : ℝ) : ℂ) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
        (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ)‖ ≤
      (b - a) * (R₀ : ℝ) ^ 2 * (2 / Real.sqrt (M : ℝ)) + 2 * (d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 +
        120 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η *
          ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by
    have hsplit_all : (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x))) -
        ((b - a : ℝ) : ℂ) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
          (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ) =
        ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
          (((b - a : ℝ) : ℂ) * (Dsum r s - (Jfn r s : ℂ))) +
        ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
            ((cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
            (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) +
        ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
            (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
              (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
                (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
              (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
                (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)) := by
      have hsub_in : ((b - a : ℝ) : ℂ) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
            (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ) =
          ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ((b - a : ℝ) : ℂ) *
            (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ) := by
        rw [mul_sum]; refine sum_congr rfl fun r _ => mul_sum ..
      rw [hP_exp, hsub_in, ← sum_sub_distrib]
      have hs : ∑ r ∈ Icc 1 R₀, ((∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ freqSet M, ∑ n ∈ freqSet M, (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)) *
              ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) -
          (∑ s ∈ Icc 1 R₀, ((b - a : ℝ) : ℂ) * (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ))) =
          ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            ((∑ m ∈ freqSet M, ∑ n ∈ freqSet M, (cCoeff H (d * r ^ 2) m * conj (cCoeff H (e * s ^ 2) n)) *
              ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) -
              ((b - a : ℝ) : ℂ) * (Jfn r s : ℂ)) := by
        refine sum_congr rfl fun r _ => ?_; rw [← sum_sub_distrib]
        refine sum_congr rfl fun s _ => ?_; push_cast; ring
      rw [hs]
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
      rw [hterm_split r hr s hs, mul_add, mul_add]
    have hmu_le (r s : ℕ) : ‖(((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)) (abs_nonneg _)
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s))
    have hdiag_norm : ‖∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
        (((b - a : ℝ) : ℂ) * (Dsum r s - (Jfn r s : ℂ)))‖ ≤ (b - a) * (R₀ : ℝ) ^ 2 * (2 / Real.sqrt (M : ℝ)) := by
      calc ‖∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            (((b - a : ℝ) : ℂ) * (Dsum r s - (Jfn r s : ℂ)))‖
          ≤ ∑ r ∈ Icc 1 R₀, ‖∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            (((b - a : ℝ) : ℂ) * (Dsum r s - (Jfn r s : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ‖(((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            (((b - a : ℝ) : ℂ) * (Dsum r s - (Jfn r s : ℂ)))‖ := sum_le_sum fun r _ => norm_sum_le _ _
        _ ≤ ∑ _r ∈ Icc 1 R₀, ∑ _s ∈ Icc 1 R₀, ((b - a) * (2 / Real.sqrt (M : ℝ))) := by
            refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
            rw [norm_mul, norm_mul, show ‖((b - a : ℝ) : ℂ)‖ = b - a from by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]]
            have hd_j : ‖Dsum r s - (Jfn r s : ℂ)‖ ≤ 2 * Real.sqrt (2 / (Real.pi ^ 2 * (M : ℝ))) :=
              diag_fourier_eq_J (A := d * r ^ 2) (B := e * s ^ 2) M hM H
                (by have := (mem_Icc.mp hr).1; positivity) (by have := (mem_Icc.mp hs).1; positivity)
            have hsq : 2 * Real.sqrt (2 / (Real.pi ^ 2 * (M : ℝ))) ≤ 2 / Real.sqrt (M : ℝ) := by
              have hpi2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
              have h1 : 2 / (Real.pi ^ 2 * (M : ℝ)) ≤ 1 / (M : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < M by exact_mod_cast hM]
              calc 2 * Real.sqrt (2 / (Real.pi ^ 2 * (M : ℝ))) ≤ 2 * Real.sqrt (1 / (M : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)
                _ = 2 / Real.sqrt (M : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
            calc ‖(((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ)‖ * ((b - a) * ‖Dsum r s - (Jfn r s : ℂ)‖)
                ≤ 1 * ((b - a) * (2 / Real.sqrt (M : ℝ))) := mul_le_mul (hmu_le r s)
                  (mul_le_mul_of_nonneg_left (hd_j.trans hsq) (sub_nonneg.mpr hab)) (by positivity) zero_le_one
              _ = (b - a) * (2 / Real.sqrt (M : ℝ)) := one_mul _
        _ = (b - a) * (R₀ : ℝ) ^ 2 * (2 / Real.sqrt (M : ℝ)) := by simp [Nat.card_Icc]; ring
    have hneg_exp (ξ : ℝ) : ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-ξ) x‖ =
        ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ξ x‖ := by
      have hconj : conj (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ξ x) =
          ∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-ξ) x := by
        rw [← integral_conj]; refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
        rw [map_mul, Complex.conj_ofReal]; congr 1
        unfold eExp; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]; ring
      rw [← hconj, Complex.norm_conj]
    have hopp_norm : ‖∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          ((cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
          (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x))‖ ≤
        2 * (d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 := by
      have hopp := opp_sign_bound (H := H) d e M R₀ hd he hab hΔ
      have hterm : ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀, ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
          ‖(cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
          (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
            (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)‖ ≤
          2 * ((1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
            ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) := by
        intro r _ s _ m hm n hn
        have hm0 : (m : ℤ) ≠ 0 := by have := (mem_Icc.mp hm).1; omega
        have hn0 : (n : ℤ) ≠ 0 := by have := (mem_Icc.mp hn).1; omega
        have hnm0 : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr hn0
        have hmm0 : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr hm0
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, hneg_exp]
        have hc1 : ‖cCoeff H (d * r ^ 2) (m : ℤ)‖ * ‖cCoeff H (e * s ^ 2) (-(n : ℤ))‖ ≤
            (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) :=
          mul_le_mul (by simpa using norm_cCoeff_le H (d * r ^ 2) hm0)
            (by simpa using norm_cCoeff_le H (e * s ^ 2) hnm0) (norm_nonneg _) (by positivity)
        have hc2 : ‖cCoeff H (d * r ^ 2) (-(m : ℤ))‖ * ‖cCoeff H (e * s ^ 2) (n : ℤ)‖ ≤
            (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) :=
          mul_le_mul (by simpa using norm_cCoeff_le H (d * r ^ 2) hmm0)
            (by simpa using norm_cCoeff_le H (e * s ^ 2) hn0) (norm_nonneg _) (by positivity)
        have h1 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x))
        have h2 := mul_le_mul_of_nonneg_right hc2 (norm_nonneg (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x))
        linarith
      calc ‖∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
              ((cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
                (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
              (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
                (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x))‖
          ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
              ‖(((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
                ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
                  ((cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
                    (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
                  (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
                    (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x))‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)
        _ ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
              2 * ((1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
                ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) := by
            refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
            refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hmu_le r s)).trans ?_)
            exact (norm_sum_le _ _).trans (sum_le_sum fun m hm => (norm_sum_le _ _).trans (sum_le_sum fun n hn => hterm r hr s hs m hm n hn))
        _ = 2 * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
              (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
                ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) + (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖ := by
            simp_rw [← mul_sum]
        _ ≤ 2 * ((d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2) := mul_le_mul_of_nonneg_left hopp (by norm_num)
        _ = 2 * (d : ℝ) ^ 2 * e ^ 2 * (R₀ : ℝ) ^ 8 / Δ ^ 2 := by ring
    have hsame_norm : ‖∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
            (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
            (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x))‖ ≤
        120 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
          ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η *
          ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by
      have hss := same_sign_bound (H := H) d e M R₀ hd he hM hR₀ hab hΔ hη hCp_pos hpell
      have hterm : ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀, ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M,
          ‖if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
            (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
            (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
              (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x)‖ ≤
          2 * ((1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
            (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
              ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖)) := by
        intro r _ s _ m hm n hn
        split_ifs with heq
        · simp
        · have hm0 : (m : ℤ) ≠ 0 := by have := (mem_Icc.mp hm).1; omega
          have hn0 : (n : ℤ) ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, hneg_exp]
          have hc1 : ‖cCoeff H (d * r ^ 2) (m : ℤ)‖ * ‖cCoeff H (e * s ^ 2) (n : ℤ)‖ ≤
              (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) :=
            mul_le_mul (by simpa using norm_cCoeff_le H (d * r ^ 2) hm0)
              (by simpa using norm_cCoeff_le H (e * s ^ 2) hn0) (norm_nonneg _) (by positivity)
          have hc2 : ‖cCoeff H (d * r ^ 2) (-(m : ℤ))‖ * ‖cCoeff H (e * s ^ 2) (-(n : ℤ))‖ ≤
              (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) :=
            mul_le_mul (by simpa using norm_cCoeff_le H (d * r ^ 2) (neg_ne_zero.mpr hm0))
              (by simpa using norm_cCoeff_le H (e * s ^ 2) (neg_ne_zero.mpr hn0)) (norm_nonneg _) (by positivity)
          have h1 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x))
          have h2 := mul_le_mul_of_nonneg_right hc2 (norm_nonneg (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x))
          linarith
      calc ‖∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
              (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
                (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
                  (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
                (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
                  (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x))‖
          ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
              ‖(((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) : ℝ) : ℂ) *
                ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
                  (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
                    (cCoeff H (d * r ^ 2) (m : ℤ) * conj (cCoeff H (e * s ^ 2) (n : ℤ))) *
                      (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x) +
                    (cCoeff H (d * r ^ 2) (-(m : ℤ)) * conj (cCoeff H (e * s ^ 2) (-(n : ℤ)))) *
                      (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp (-((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ))) x))‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)
        _ ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
              2 * ((1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
                (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
                  ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖)) := by
            refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
            refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hmu_le r s)).trans ?_)
            exact (norm_sum_le _ _).trans (sum_le_sum fun m hm => (norm_sum_le _ _).trans (sum_le_sum fun n hn => hterm r hr s hs m hm n hn))
        _ = 2 * ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
              ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (if (m : ℤ) * (e * s ^ 2 : ℕ) = (n : ℤ) * (d * r ^ 2 : ℕ) then 0 else
                ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖) := by
            simp_rw [← mul_sum]
            congr 1
            let G : ℕ → ℕ → ℕ → ℕ → ℝ := fun r s m n =>
              (1 / (Real.pi * (m : ℝ))) * (1 / (Real.pi * (n : ℝ))) *
                (if (m : ℤ) * ((e * s ^ 2 : ℕ) : ℤ) = (n : ℤ) * ((d * r ^ 2 : ℕ) : ℤ) then 0 else
                  ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * eExp ((m : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) - (n : ℝ) / ((e * s ^ 2 : ℕ) : ℝ)) x‖)
            have hswap : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, G r s m n =
                ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, G r s m n := by
              calc ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, G r s m n
                  = ∑ r ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ s ∈ Icc 1 R₀, ∑ n ∈ Icc 1 M, G r s m n :=
                    sum_congr rfl fun r _ => sum_comm
                _ = ∑ r ∈ Icc 1 R₀, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ s ∈ Icc 1 R₀, G r s m n :=
                    sum_congr rfl fun r _ => sum_congr rfl fun m _ => sum_comm
                _ = ∑ m ∈ Icc 1 M, ∑ r ∈ Icc 1 R₀, ∑ n ∈ Icc 1 M, ∑ s ∈ Icc 1 R₀, G r s m n := sum_comm
                _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, G r s m n :=
                    sum_congr rfl fun m _ => sum_comm
            refine hswap.trans (sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_)
            dsimp only [G]
            simp_rw [← mul_sum]
        _ ≤ 2 * (60 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
              ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η *
              ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hss (by norm_num)
        _ = 120 * Cp * (d : ℝ) * e * ((b - a) / Δ + 1) * (R₀ : ℝ) ^ 4 *
              ((M : ℝ) ^ 3 * d * e * (d + e) * (R₀ : ℝ) ^ 3) ^ η *
              ((Nat.log 2 R₀ + 1 : ℕ) : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by ring
    rw [hsplit_all]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hdiag_norm hopp_norm)) hsame_norm)
  have hcomb : ‖(((∫ x in Set.Icc a' b', tentW a b Δ x * (sawS d R₀ H x * sawS e R₀ H x)) -
      (b - a) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ)‖ ≤
      ‖∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * ((sawS d R₀ H x : ℂ) * conj (sawS e R₀ H x : ℂ) - polyS d R₀ M H x * conj (polyS e R₀ M H x))‖ +
      ‖(∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x))) -
        ((b - a : ℝ) : ℂ) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ)‖ := by
    have h1 : (((∫ x in Set.Icc a' b', tentW a b Δ x * (sawS d R₀ H x * sawS e R₀ H x)) -
        (b - a) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ) =
        (∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * ((sawS d R₀ H x : ℂ) * conj (sawS e R₀ H x : ℂ) - polyS d R₀ M H x * conj (polyS e R₀ M H x))) +
        ((∫ x in Set.Icc a' b', (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x))) -
          ((b - a : ℝ) : ℂ) * ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) * Jfn r s : ℝ) : ℂ)) := by
      have hi1 : IntegrableOn (fun x => (tentW a b Δ x : ℂ) * ((sawS d R₀ H x : ℂ) * conj (sawS e R₀ H x : ℂ))) (Set.Icc a' b') :=
        int_bdd ((Complex.continuous_ofReal.measurable.comp (measurable_tentW a b Δ)).mul
          ((Complex.continuous_ofReal.measurable.comp hm_Sd).mul (Complex.continuous_conj.measurable.comp (Complex.continuous_ofReal.measurable.comp hm_Se))))
          (C := R₀ * R₀) fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentW_nonneg a b Δ x), norm_mul, Complex.norm_conj]
            calc tentW a b Δ x * (‖(sawS d R₀ H x : ℂ)‖ * ‖(sawS e R₀ H x : ℂ)‖) ≤ 1 * (R₀ * R₀) :=
                  mul_le_mul (tentW_le_one a b hΔ x) (mul_le_mul (bSd x) (bSe x) (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
              _ = R₀ * R₀ := one_mul _
      have hi2 : IntegrableOn (fun x => (tentW a b Δ x : ℂ) * (polyS d R₀ M H x * conj (polyS e R₀ M H x))) (Set.Icc a' b') :=
        int_bdd ((Complex.continuous_ofReal.measurable.comp (measurable_tentW a b Δ)).mul
          (hm_Pd.mul (Complex.continuous_conj.measurable.comp hm_Pe))) (C := CPd * CPe) fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentW_nonneg a b Δ x), norm_mul, Complex.norm_conj]
            exact (mul_le_mul (tentW_le_one a b hΔ x) (mul_le_mul (bPd x) (bPe x) (norm_nonneg _) (by positivity)) (by positivity) zero_le_one).trans_eq (one_mul _)
      simp_rw [mul_sub]
      rw [integral_sub hi1 hi2, sub_add_sub_cancel, Complex.ofReal_sub, Complex.ofReal_mul]
      congr 1
      · exact (integral_ofReal (𝕜 := ℂ) (f := fun x => tentW a b Δ x * (sawS d R₀ H x * sawS e R₀ H x))).symm.trans
          (setIntegral_congr_fun measurableSet_Icc fun x _ => by simp [Complex.conj_ofReal])
      · simp only [Complex.ofReal_sum]
    rw [h1]; exact norm_add_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at hcomb
  exact hcomb.trans (by linarith)


end
end Conjectures.TriangleLogSaving.Fr4Aux
