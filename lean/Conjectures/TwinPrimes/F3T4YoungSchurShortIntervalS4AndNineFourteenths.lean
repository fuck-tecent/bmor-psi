import Mathlib

-- T4 finite estimates: apply Cauchy twice on pairs, then use translation
-- invariance for the two marginals. The two rational sums telescope.
open Finset

theorem Conjectures.TwinPrimes.F3T4YoungSchurShortIntervalS4AndNineFourteenths : (
(∀ (G : Type) [Group G] [Fintype G] (a K b : G → ℝ),
  ((Finset.univ : Finset G).sum (fun x =>
    (Finset.univ : Finset G).sum (fun y => a x ^ 3 * K (x⁻¹ * y) * b y ^ 3))) ^ 4 ≤
    ((Finset.univ : Finset G).sum (fun x => a x ^ 4)) ^ 3 *
    ((Finset.univ : Finset G).sum (fun z => K z ^ 2)) ^ 2 *
    ((Finset.univ : Finset G).sum (fun y => b y ^ 4)) ^ 3) ∧
(∀ (H : Type) [Group H] [Fintype H] [DecidableEq H] (W v : H → ℝ),
  (∀ eta : H, eta ≠ 1 → 0 ≤ W eta) →
  (Finset.univ : Finset H).sum (fun t1 =>
    ((Finset.univ : Finset H).erase t1).sum (fun t2 => W (t1⁻¹ * t2) * v t1 * v t2)) ≤
    (((Finset.univ : Finset H).erase (1 : H)).sum (fun eta => W eta)) *
    ((Finset.univ : Finset H).sum (fun t => v t ^ 2))) ∧
(∀ (q : ℚ) (h s : ℕ),
  q ≠ 0 → 1 ≤ s → s ≤ h →
  (∀ d : ℕ, d < h →
    (Finset.range (d + 1)).sum (fun k =>
      q ^ k * (q ^ (2 * (h - k)) - q ^ (2 * (h - k) - 1)) * q ^ k * ((q - 1) * q ^ (d - k))) =
      (q - 1) * (q ^ (2 * h + d) - q ^ (2 * h - 1))) ∧
  (q ^ (2 * h) + (h : ℚ) * (1 - 1 / q) * q ^ (2 * h) +
    (Finset.range (h - s)).sum (fun d => (q - 1) * (q ^ (2 * h + d) - q ^ (2 * h - 1))) =
      q ^ (3 * h - s) + (s : ℚ) * (1 - 1 / q) * q ^ (2 * h)) ∧
  ((3 : ℚ) ^ s / ((3 : ℚ) ^ h) ^ 3 *
    ((3 : ℚ) ^ (3 * h - s) + (s : ℚ) * (1 - 1 / (3 : ℚ)) * ((3 : ℚ) ^ h) ^ 2) - 1 =
      2 * (s : ℚ) * (3 : ℚ) ^ (s - 1) / (3 : ℚ) ^ h)) ∧
(∀ (h K : ℝ),
  0 < h →
  (-h / 3 + (7 / 6) * (2 * K - h) < 0 ↔ K < (9 / 14) * h) ∧
  ((3 : ℝ) / 5 < 9 / 14 ∧ (2 : ℝ) / 11 < 11 / 60 ∧ (11 : ℝ) / 60 < 1 / 5) ∧
  (K = (3 / 5) * h →
    2 * (-K / 6) = -(1 / 5) * h ∧
    2 * (-h / 6 + (2 * K - h) / 3) = -(1 / 5) * h ∧
    2 * (-h / 3 + (7 / 6) * (2 * K - h)) = -(1 / 5) * h) ∧
  (∀ m : ℕ, 2 ≤ m →
    (-(1 / 2 - 1 / (3 * (m : ℝ))) * h + (1 + 1 / (3 * (m : ℝ))) * (2 * K - h) < 0 ↔
      K < ((9 * (m : ℝ)) / (12 * (m : ℝ) + 4)) * h) ∧
    (9 * (m : ℝ)) / (12 * (m : ℝ) + 4) < 3 / 4 ∧
    3 / 4 - (9 * (m : ℝ)) / (12 * (m : ℝ) + 4) = 3 / (12 * (m : ℝ) + 4)))
) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ a K b
    let f := fun p : G × G => a p.1 ^ 2 * b p.2 ^ 2
    let g := fun p : G × G => a p.1 * K (p.1⁻¹ * p.2) * b p.2
    let l := fun p : G × G => a p.1 ^ 2 * K (p.1⁻¹ * p.2)
    let r := fun p : G × G => b p.2 ^ 2 * K (p.1⁻¹ * p.2)
    have hfg : (∑ p, f p * g p) = ∑ x, ∑ y, a x ^ 3 * K (x⁻¹ * y) * b y ^ 3 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      dsimp only [f,g]
      ring
    have hf : (∑ p, f p ^ 2) = (∑ x, a x ^ 4) * ∑ y, b y ^ 4 := by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [f]
      ring
    have hl : (∑ p, l p ^ 2) = (∑ x, a x ^ 4) * ∑ z, K z ^ 2 := by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun z => K z ^ 2), mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change (a x ^ 2 * K (x⁻¹ * y)) ^ 2 = a x ^ 4 * K (x⁻¹ * y) ^ 2
      ring
    have hr : (∑ p, r p ^ 2) = (∑ y, b y ^ 4) * ∑ z, K z ^ 2 := by
      rw [Fintype.sum_prod_type, sum_comm, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [← ((Equiv.inv G).trans (Equiv.mulRight y)).sum_comp (fun z => K z ^ 2), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change (b y ^ 2 * K (x⁻¹ * y)) ^ 2 = b y ^ 4 * K (x⁻¹ * y) ^ 2
      ring
    have hlr : (∑ p, l p * r p) = ∑ p, g p ^ 2 := by
      refine sum_congr rfl fun p _ => ?_
      unfold l r g
      ring
    have h1 := sum_mul_sq_le_sq_mul_sq univ f g
    have h2 := sum_mul_sq_le_sq_mul_sq univ l r
    rw [hfg, hf] at h1
    rw [hlr, hl, hr] at h2
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    ring
  · intro H _ _ _ W v hW
    have shift (x : H) :
        (∑ y ∈ univ.erase x, W (x⁻¹ * y) * v x * v y) =
        ∑ z ∈ univ.erase (1 : H), W z * v x * v (x * z) := by
      rw [sum_erase_eq_sub (mem_univ x), sum_erase_eq_sub (mem_univ (1 : H))]
      rw [← Equiv.sum_comp (Equiv.mulLeft x) (fun y => W (x⁻¹ * y) * v x * v y)]
      simp
    simp_rw [shift]
    rw [sum_comm, sum_mul]
    apply sum_le_sum
    intro z hz
    have hw := hW z (mem_erase.mp hz).1
    have h : ∑ x, W z * v x * v (x*z) ≤ ∑ x, W z * (v x ^ 2 + v (x*z) ^ 2) / 2 := by
      apply sum_le_sum
      intro x _
      linarith only [mul_nonneg hw (sq_nonneg (v x - v (x*z)))]
    refine h.trans_eq ?_
    rw [← sum_div, ← mul_sum, sum_add_distrib]
    have he : (∑ x, v (x*z) ^ 2) = ∑ x, v x ^ 2 := Equiv.sum_comp (Equiv.mulRight z) (fun x => v x ^ 2)
    rw [he]
    ring
  · intro q h s hq hs hsh
    have eh : q * q ^ (2*h-1) = q ^ (2*h) := by
      rw [← pow_succ', show 2*h-1+1 = 2*h by omega]
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      let F := fun k : ℕ => (q-1) * q ^ (2*h+d-k)
      calc
        _ = ∑ k ∈ range (d+1), (F k - F (k+1)) := by
          apply sum_congr rfl
          intro k hk
          have hk' := mem_range.mp hk
          have e1 : q ^ k * q ^ (2*(h-k)) * q ^ k = q ^ (2*h) := by
            rw [← pow_add, ← pow_add, show k + 2*(h-k)+k = 2*h by omega]
          have e2 : q ^ k * q ^ (2*(h-k)-1) * q ^ k = q ^ (2*h-1) := by
            rw [← pow_add, ← pow_add, show k + (2*(h-k)-1)+k = 2*h-1 by omega]
          rw [mul_sub, sub_mul, e1, e2]
          unfold F
          rw [show 2*h+d-k = 2*h+(d-k) by omega, show 2*h+d-(k+1) = 2*h-1+(d-k) by omega,
            pow_add q (2*h) (d-k), pow_add q (2*h-1) (d-k)]
          ring
        _ = _ := by
          rw [sum_range_sub']
          unfold F
          rw [Nat.sub_zero, show 2*h+d-(d+1) = 2*h-1 by omega]
          ring
    · let F := fun d : ℕ => q ^ (2*h+d) - (d:ℚ) * (1-1/q) * q ^ (2*h)
      have hbase : (1-1/q) * q ^ (2*h) = (q-1) * q ^ (2*h-1) := by
        rw [← eh]
        field_simp
      have he : (∑ d ∈ range (h-s), (q - 1) * (q ^ (2*h+d) - q ^ (2*h-1))) =
          F (h-s) - F 0 := by
        rw [← sum_range_sub F]
        apply sum_congr rfl
        intro d _
        unfold F
        rw [← Nat.add_assoc, pow_succ]
        push_cast
        linarith only [hbase]
      rw [he]
      unfold F
      rw [show 2*h+(h-s) = 3*h-s by omega, Nat.cast_sub hsh, Nat.add_zero, Nat.cast_zero]
      ring
    · have he : (3:ℚ) ^ s * 3 ^ (3*h-s) = (3 ^ h)^3 := by
        rw [← pow_add, ← pow_mul, show s+(3*h-s) = h*3 by omega]
      have es : (3:ℚ) ^ s = 3 ^ (s-1) * 3 := by
        rw [← pow_succ, show s-1+1 = s by omega]
      rw [div_mul_eq_mul_div, mul_add, he, es]
      field_simp
      ring
  · intro h K _
    refine ⟨?_, by norm_num, ?_, ?_⟩
    · constructor <;> intro he <;> linarith
    · intro he
      rw [he]
      exact ⟨by ring, by ring, by ring⟩
    · intro m hm
      have hp : 0 < (m:ℝ) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        constructor <;> intro he <;> linarith
      · field_simp
        linarith
      · field_simp
        ring

