import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KloostermanLargeSieve

/-!
Large X half, helpers: the Kloosterman bilinear form `Kf` of the frozen target with general
ranges, the complex-weighted Kloosterman large sieve, linearity and range restriction of `Kf`,
and a crude bound for `Nat.log 2`.
-/

open Finset

namespace DISoft

/-- The Kloosterman sum, as in the frozen target. -/
noncomputable def klS (m n c : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))

/-- The bilinear form of the frozen target, with general summation ranges. -/
noncomputable def Kf (X : ℝ) (φ : ℝ → ℝ) (D M N : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 D, ((1 : ℂ) / (c : ℂ)) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
    a m * b n * klS m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)

/-- Weighted Kloosterman large sieve with complex weights. -/
theorem kl_weighted_complex (hLS : LargeSieveStmt) (a b : ℕ → ℂ) (M N C : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (w : ℕ → ℂ) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ c ∈ Finset.Icc 1 C, ‖w c‖ ≤ W) :
    ‖∑ c ∈ Finset.Icc 1 C, w c * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * klS m n c‖ ≤
      W * Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt ((C : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  unfold klS
  simp_rw [kl_open]
  have hbil := ls_bilinear hLS (fun c x => Nat.gcdA x c) gcdA_inv a b M N C hM hN
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ c ∈ Finset.Icc 1 C, W * ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
        ‖∑ m ∈ Finset.Icc 1 M, a m *
          Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ *
        ‖∑ n ∈ Finset.Icc 1 N, b n *
          Complex.exp (2 * Real.pi * Complex.I * (((Nat.gcdA x c : ℂ) * (n : ℂ)) / (c : ℂ)))‖ := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        rw [norm_mul]
        refine mul_le_mul (hw c hc) ?_ (norm_nonneg _) hW
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun x _ => norm_mul _ _)
    _ = W * _ := by rw [← Finset.mul_sum]
    _ ≤ W * (Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt ((C : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := mul_le_mul_of_nonneg_left hbil hW
    _ = _ := by ring

/-- Changing the upper end of an `Icc 1 _` sum when the summand vanishes beyond both ends. -/
lemma sum_Icc_eq_of_support {β : Type*} [AddCommMonoid β] (f : ℕ → β) (A B : ℕ)
    (h : ∀ m, 1 ≤ m → f m ≠ 0 → m ≤ A ∧ m ≤ B) :
    ∑ m ∈ Finset.Icc 1 A, f m = ∑ m ∈ Finset.Icc 1 B, f m := by
  have h1 : ∑ m ∈ Finset.Icc 1 (min A B), f m = ∑ m ∈ Finset.Icc 1 A, f m := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (min_le_left _ _)) ?_
    intro m hm hnot
    by_contra hne
    rw [Finset.mem_Icc] at hm
    exact hnot (Finset.mem_Icc.mpr ⟨hm.1, le_min (h m hm.1 hne).1 (h m hm.1 hne).2⟩)
  have h2 : ∑ m ∈ Finset.Icc 1 (min A B), f m = ∑ m ∈ Finset.Icc 1 B, f m := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (min_le_right _ _)) ?_
    intro m hm hnot
    by_contra hne
    rw [Finset.mem_Icc] at hm
    exact hnot (Finset.mem_Icc.mpr ⟨hm.1, le_min (h m hm.1 hne).1 (h m hm.1 hne).2⟩)
  rw [← h1, h2]

lemma Kf_sum_left {ι : Type*} (X : ℝ) (φ : ℝ → ℝ) (D M N : ℕ) (s : Finset ι)
    (f : ι → ℕ → ℂ) (b : ℕ → ℂ) :
    Kf X φ D M N (fun m => ∑ k ∈ s, f k m) b = ∑ k ∈ s, Kf X φ D M N (f k) b := by
  unfold Kf
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [Finset.sum_mul]

lemma Kf_sum_right {ι : Type*} (X : ℝ) (φ : ℝ → ℝ) (D M N : ℕ) (s : Finset ι)
    (a : ℕ → ℂ) (g : ι → ℕ → ℂ) :
    Kf X φ D M N a (fun n => ∑ l ∈ s, g l n) = ∑ l ∈ s, Kf X φ D M N a (g l) := by
  unfold Kf
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [Finset.sum_mul, Finset.mul_sum]

lemma Kf_congr (X : ℝ) (φ : ℝ → ℝ) (D M N : ℕ) (a a' b b' : ℕ → ℂ)
    (ha : ∀ m ∈ Finset.Icc 1 M, a m = a' m) (hb : ∀ n ∈ Finset.Icc 1 N, b n = b' n) :
    Kf X φ D M N a b = Kf X φ D M N a' b' := by
  unfold Kf
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
  rw [ha m hm, hb n hn]

lemma Kf_restrict (X : ℝ) (φ : ℝ → ℝ) (D M N M' N' : ℕ) (a b : ℕ → ℂ)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0 → m ≤ M ∧ m ≤ M')
    (hb : ∀ n, 1 ≤ n → b n ≠ 0 → n ≤ N ∧ n ≤ N') :
    Kf X φ D M N a b = Kf X φ D M' N' a b := by
  unfold Kf
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  have h1 : ∀ m, ∑ n ∈ Finset.Icc 1 N, a m * b n * klS m n c *
      (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N', a m * b n * klS m n c *
      (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ) := by
    intro m
    refine sum_Icc_eq_of_support _ N N' (fun n hn hne => hb n hn (fun h => hne ?_))
    simp [h]
  rw [Finset.sum_congr rfl (fun m _ => h1 m)]
  refine sum_Icc_eq_of_support _ M M' (fun m hm hne => ha m hm (fun h => hne ?_))
  simp [h]

/-- Crude bound for the binary logarithm. -/
lemma natlog_bound (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (2 / ε + 1) * (n : ℝ) ^ ε := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlr : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn0 hε.le
  have hk0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hk1 := mul_le_mul_of_nonneg_left hl2.le hk0
  have hk : (Nat.log 2 n : ℝ) ≤ 2 * ((n : ℝ) ^ ε / ε) := by linarith
  have heq : (2 / ε + 1) * (n : ℝ) ^ ε = 2 * ((n : ℝ) ^ ε / ε) + (n : ℝ) ^ ε := by ring
  rw [heq]
  linarith

end DISoft
