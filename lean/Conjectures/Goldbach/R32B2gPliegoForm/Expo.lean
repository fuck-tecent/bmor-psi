import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.CaseB
import Conjectures.Goldbach.R32B2gPliegoForm.TriBound
import Conjectures.Goldbach.R32B2gPliegoForm.Params

/-!
Exponent bookkeeping: the explicit bound for `lpexp` (pieces `TT`, `B1b`, `B2b`) is at most
`C n^(-η)` with `η = 1/(2(2g+1))`, for `α = (g+1)/(2g+1)`, `v = ⌊n^e⌋`, `u = v/2+1`, `1/g < e < 1`.
Pure real inequalities.
-/

namespace PliegoExpo

open Finset Real PliegoTriples PliegoCfg PliegoCaseB PliegoAnalytic

/-- `α = (g+1)/(2g+1)`. -/
noncomputable def al (g : ℕ) : ℝ := ((g : ℝ) + 1) / (2 * (g : ℝ) + 1)

/-- `s = 2g+5`. -/
def ss (g : ℕ) : ℕ := 2 * g + 5

/-- `κ = 1/(2(2g+1))`. -/
noncomputable def ka (g : ℕ) : ℝ := 1 / (2 * (2 * (g : ℝ) + 1))

/-- The bound of `tri_touch_le` as a function of the size of `W` (same as `PliegoLBound.TT`). -/
noncomputable def TT (c α : ℝ) (u v n : ℕ) (k : ℝ) : ℝ :=
  k * ((n + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2) +
    2 * (k * ((c * ((n / 4 : ℕ) : ℝ) ^ (-α)) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))))) +
    3 * k ^ 2 * (c * (u : ℝ) ^ (-α))

/-- The right side of `B1_le` with `N = 2n` and `|W| ≤ s`. -/
noncomputable def B1b (α κ : ℝ) (g s n : ℕ) : ℝ :=
  KD α ^ (g + 1) * (2 + zeta2 α + 2 * (s : ℝ) + ((2 * n : ℕ) : ℝ) ^ κ / κ)

/-- The right side of `B2_sum` with `|W| ≤ s` and `SP c α n ≤ c (2n)^(1-α)/(1-α)`. -/
noncomputable def B2b (c α : ℝ) (u v n s : ℕ) : ℝ :=
  (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 *
    ((4 + 3 * (s : ℝ)) * (c * ((2 * n : ℕ) : ℝ) ^ (1 - α) / (1 - α) + s + 3) *
        (c * ((v : ℝ) ^ (1 - α) / (1 - α))) +
      (n + 1) * (c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) *
        (c * ((v : ℝ) ^ (1 - α) / (1 - α))) + 3 * (c * (u : ℝ) ^ (-α) * s)))

/-- `SP c α n ≤ c (2n)^(1-α)/(1-α)`. -/
theorem SP_le {c α : ℝ} (hc0 : 0 ≤ c) (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    SP c α n ≤ c * ((2 * n : ℕ) : ℝ) ^ (1 - α) / (1 - α) := by
  unfold SP
  have hsub : Icc 1 (2 * n) ⊆ range (2 * n + 1) := by
    intro x hx; rw [mem_Icc] at hx; rw [mem_range]; omega
  rw [← Finset.sum_subset hsub (fun x hx hx' => by
    rw [mem_range] at hx; rw [mem_Icc] at hx'
    have : x = 0 := by omega
    subst this; simp [pw])]
  rw [Finset.sum_congr rfl (fun x hx => pw_pos_eq (c := c) (α := α) (mem_Icc.mp hx).1),
    ← Finset.mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_rpow_neg_le α hα0 hα1 (2 * n)) hc0

/-- `y ≥ X/K`, `K ≥ 1`, `0 ≤ α ≤ 1` ⇒ `y^(-α) ≤ K X^(-α)`. -/
lemma rpow_neg_div_le {K α X y : ℝ} (hK : 1 ≤ K) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hX : 0 < X)
    (hy : X / K ≤ y) : y ^ (-α) ≤ K * X ^ (-α) := by
  have hK0 : 0 < K := by linarith
  have h1 := rpow_neg_le_of_le α hα0 (div_pos hX hK0) hy
  rw [div_rpow hX.le hK0.le, rpow_neg hK0.le, div_inv_eq_mul] at h1
  have h2 : K ^ α ≤ K := by
    calc K ^ α ≤ K ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hK hα1
      _ = K := rpow_one K
  have h3 : 0 ≤ X ^ (-α) := rpow_nonneg hX.le _
  nlinarith

/-- `(K X)^a ≤ K X^a` for `1 ≤ K`, `0 ≤ a ≤ 1`. -/
lemma mul_rpow_le {K a X : ℝ} (hK : 1 ≤ K) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hX : 0 ≤ X) :
    (K * X) ^ a ≤ K * X ^ a := by
  rw [mul_rpow (by linarith) hX]
  have h2 : K ^ a ≤ K := by
    calc K ^ a ≤ K ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hK ha1
      _ = K := rpow_one K
  exact mul_le_mul_of_nonneg_right h2 (rpow_nonneg hX _)

lemma TT_le {c α : ℝ} {u v n : ℕ} {k R θ : ℝ} (hk : 0 ≤ k)
    (h1 : ((n : ℝ) + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 ≤ 128 * R)
    (h2 : (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))) ≤ 8 / θ * R)
    (h3 : c * (u : ℝ) ^ (-α) ≤ 2 * R) :
    TT c α u v n k ≤ (128 * k + 16 * k / θ + 6 * k ^ 2) * R := by
  unfold TT
  have e1 := mul_le_mul_of_nonneg_left h1 hk
  have e2 := mul_le_mul_of_nonneg_left h2 hk
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 3 * k ^ 2)
  have : (128 * k + 16 * k / θ + 6 * k ^ 2) * R =
      k * (128 * R) + 2 * (k * (8 / θ * R)) + 3 * k ^ 2 * (2 * R) := by ring
  rw [this]
  linarith

lemma KG_nonneg {α : ℝ} (hα1 : α < 1) (hZ : 0 ≤ zeta2 α) (g s : ℕ) : 0 ≤ KG α g s := by
  unfold KG
  have hK := (KD_pos hα1).le
  have h1 : 0 < 1 - α := by linarith
  have : 0 ≤ KD α ^ g / (1 - α) := div_nonneg (pow_nonneg hK _) h1.le
  have : 0 ≤ (s : ℝ) ^ g * zeta2 α := mul_nonneg (by positivity) hZ
  have : 0 ≤ ((s : ℝ) + KD α) ^ g := pow_nonneg (by positivity) _
  positivity

set_option maxHeartbeats 1000000 in
/-- **The exponent bookkeeping for the `lpexp` bound.** -/
theorem lp_pieces_le (g : ℕ) (hg : 2 ≤ g) (e : ℝ) (he1 : 1 / (g : ℝ) < e) (he2 : e < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∃ N0 : ℕ, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ n : ℕ, N0 ≤ n →
      2 ≤ vv e n ∧ vv e n < n / 8 ∧
      3 * KG (al g) g (ss g + 3) * TT c (al g) (uu e n) (vv e n) n (ss g) +
          TT c (al g) (uu e n) (vv e n) n (2 * g + 2) * B1b (al g) (ka g) g (ss g) n +
        3 * KD (al g) ^ (g + 1) * B2b c (al g) (uu e n) (vv e n) n (ss g) ≤
        C * (n : ℝ) ^ (-η) := by
  -- constants
  set α := al g with hαd
  set κ := ka g with hκd
  set s := ss g with hsd
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hG : (0 : ℝ) < 2 * g + 1 := by linarith
  have ha : 2 * α - 1 = 1 / (2 * g + 1) := by
    rw [hαd, al]; field_simp; ring
  have hθ : 1 - α = g / (2 * g + 1) := by
    rw [hαd, al]; field_simp; ring
  have hκ : κ = (2 * α - 1) / 2 := by
    rw [hκd, ka, ha]; field_simp
  have ha0 : 0 < 2 * α - 1 := by rw [ha]; positivity
  have hθ0 : 0 < 1 - α := by rw [hθ]; positivity
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hα1' : α < 1 := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have heg : 1 < e * g := by
    have hg0 : (0 : ℝ) < g := by linarith
    rw [div_lt_iff₀ hg0] at he1; linarith
  have heα : 2 * α - 1 ≤ e * α := by
    have : e * α - (2 * α - 1) = ((g + 1) * e - 1) / (2 * g + 1) := by
      rw [hαd, al]; field_simp; ring
    have h2 : 0 ≤ ((g + 1) * e - 1) / (2 * g + 1) := by
      apply div_nonneg _ hG.le; nlinarith
    linarith
  have he0 : 0 < e := by
    have : (0 : ℝ) < 1 / g := by positivity
    linarith
  have hZ : 0 ≤ zeta2 α :=
    tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hKD := (KD_pos hα1').le
  set θ := 1 - α with hθd
  set sR : ℝ := (s : ℝ) with hsR
  have hs0 : 0 ≤ sR := Nat.cast_nonneg _
  set k2 : ℝ := 2 * (g : ℝ) + 2 with hk2
  have hk20 : 0 ≤ k2 := by positivity
  -- the constants of the pieces
  set Ts := 128 * sR + 16 * sR / θ + 6 * sR ^ 2 with hTs
  set T2 := 128 * k2 + 16 * k2 / θ + 6 * k2 ^ 2 with hT2
  set D := KD α ^ (g + 1) * (2 + zeta2 α + 2 * sR + 2 / κ) with hD
  set K2 := (4 + 3 * sR) * (2 / θ + sR + 3) / θ + (32 * (1 + zeta2 α) / θ + 12 * sR) with hK2
  have hTs0 : 0 ≤ Ts := by positivity
  have hT20 : 0 ≤ T2 := by positivity
  have hD0 : 0 ≤ D := by
    have : 0 ≤ 2 + zeta2 α + 2 * sR + 2 / κ := by positivity
    exact mul_nonneg (pow_nonneg hKD _) this
  have hKG := KG_nonneg hα1' hZ g (s + 3)
  refine ⟨κ, hκ0, 3 * KG α g (s + 3) * Ts + T2 * D + 3 * KD α ^ (g + 1) * (64 * K2), ?_⟩
  refine ⟨⌈(32 : ℝ) ^ (1 / (1 - e)) + (2 : ℝ) ^ (1 / e) + 32⌉₊, ?_⟩
  intro c hc0 hc1 n hn
  set X : ℝ := (n : ℝ) with hXd
  have hXc : (32 : ℝ) ^ (1 / (1 - e)) + (2 : ℝ) ^ (1 / e) + 32 ≤ X := by
    rw [hXd]; exact (Nat.ceil_le).mp hn
  have h32a : 0 ≤ (32 : ℝ) ^ (1 / (1 - e)) := rpow_nonneg (by norm_num) _
  have h2a : 0 ≤ (2 : ℝ) ^ (1 / e) := rpow_nonneg (by norm_num) _
  have hX32 : 32 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hn32 : 32 ≤ n := by rw [hXd] at hX32; exact_mod_cast hX32
  -- X^(1-e) ≥ 32 and X^e ≥ 2
  have hXe1 : 32 ≤ X ^ (1 - e) := by
    have h := rpow_le_rpow h32a (show (32 : ℝ) ^ (1 / (1 - e)) ≤ X by linarith)
      (show 0 ≤ 1 - e by linarith)
    rwa [← rpow_mul (by norm_num), div_mul_cancel₀ _ (by linarith), rpow_one] at h
  have hXe2 : 2 ≤ X ^ e := by
    have h := rpow_le_rpow h2a (show (2 : ℝ) ^ (1 / e) ≤ X by linarith) he0.le
    rwa [← rpow_mul (by norm_num), div_mul_cancel₀ _ he0.ne', rpow_one] at h
  have hXsplit : X = X ^ e * X ^ (1 - e) := by
    rw [← rpow_add hX0]; simp
  have hXeX : X ^ e ≤ X / 32 := by
    have h0 : 0 ≤ X ^ e := rpow_nonneg hX0.le _
    have h1 := mul_le_mul_of_nonneg_left hXe1 h0
    rw [← hXsplit] at h1
    linarith
  -- v
  set v := vv e n with hvd
  have hv_le : (v : ℝ) ≤ X ^ e := Nat.floor_le (rpow_nonneg hX0.le _)
  have hv_gt : X ^ e < v + 1 := Nat.lt_floor_add_one _
  have hv2 : 2 ≤ v := Nat.le_floor (by exact_mod_cast hXe2)
  have hv8 : v < n / 8 := by
    have h : (8 * v + 8 : ℝ) ≤ X := by linarith
    have h' : 8 * v + 8 ≤ n := by rw [hXd] at h; exact_mod_cast h
    omega
  refine ⟨hv2, hv8, ?_⟩
  -- u
  set u := uu e n with hud
  have hu2 : 2 * u ≥ v + 1 := by rw [hud, uu]; omega
  have hu_ge : X ^ e / 2 ≤ (u : ℝ) := by
    have : ((v : ℝ) + 1) ≤ 2 * (u : ℝ) := by exact_mod_cast hu2
    linarith
  -- atoms
  set P := X ^ (-α) with hPd
  set Q := X ^ θ with hQd
  set R := X ^ (-(2 * α - 1)) with hRd
  set S := X ^ κ with hSd
  set M := X ^ (-κ) with hMd
  have hP0 : 0 ≤ P := rpow_nonneg hX0.le _
  have hQ0 : 0 ≤ Q := rpow_nonneg hX0.le _
  have hR0 : 0 ≤ R := rpow_nonneg hX0.le _
  have hXP : X * P = Q := by
    rw [hPd, hQd, hθd, show 1 - α = 1 + -α by ring, rpow_add hX0, rpow_one]
  have hPQ : P * Q = R := by
    rw [hPd, hQd, hRd, hθd, ← rpow_add hX0]; congr 1; ring
  have hXR : X * R = Q * Q := by
    have e1 : X * R = X ^ ((1 : ℝ) + -(2 * α - 1)) := by rw [rpow_add hX0, rpow_one]
    have e2 : Q * Q = X ^ (θ + θ) := by rw [rpow_add hX0]
    rw [e1, e2]; congr 1; rw [hθd]; ring
  have hRS : R * S = M := by
    rw [hRd, hSd, hMd, ← rpow_add hX0]; congr 1; rw [hκ]; ring
  have hRM : R ≤ M := by
    rw [hRd, hMd]; apply rpow_le_rpow_of_exponent_le hX1; rw [hκ]; linarith
  have hS1 : 1 ≤ S := one_le_rpow hX1 hκ0.le
  have hQ1 : 1 ≤ Q := one_le_rpow hX1 hθ0.le
  have hR1 : R ≤ 1 := by
    rw [hRd]; apply rpow_le_one_of_one_le_of_nonpos hX1; linarith
  have hM0 : 0 ≤ M := by linarith
  -- primitive bounds
  have hB0 : 0 ≤ c * ((n / 4 : ℕ) : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hB : c * ((n / 4 : ℕ) : ℝ) ^ (-α) ≤ 8 * P := by
    have h4 : X / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
      have : n ≤ 8 * (n / 4) := by omega
      have : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have := rpow_neg_div_le (by norm_num) hα0 hα1 hX0 h4
    have h0 : 0 ≤ ((n / 4 : ℕ) : ℝ) ^ (-α) := rpow_nonneg (Nat.cast_nonneg _) _
    exact (mul_le_of_le_one_left h0 hc1).trans this
  have hb0 : 0 ≤ c * ((n / 8 : ℕ) : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hb : c * ((n / 8 : ℕ) : ℝ) ^ (-α) ≤ 16 * P := by
    have h4 : X / 16 ≤ ((n / 8 : ℕ) : ℝ) := by
      have : n ≤ 16 * (n / 8) := by omega
      have : (n : ℝ) ≤ 16 * ((n / 8 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have := rpow_neg_div_le (by norm_num) hα0 hα1 hX0 h4
    have h0 : 0 ≤ ((n / 8 : ℕ) : ℝ) ^ (-α) := rpow_nonneg (Nat.cast_nonneg _) _
    exact (mul_le_of_le_one_left h0 hc1).trans this
  have hSa0 : 0 ≤ c * ((v : ℝ) ^ θ / θ) :=
    mul_nonneg hc0 (div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hθ0.le)
  have hSa : c * ((v : ℝ) ^ θ / θ) ≤ Q / θ := by
    have hvX : (v : ℝ) ≤ X := by
      have : X ^ e ≤ X ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hX1 he2.le
      rw [rpow_one] at this; linarith
    have h1 : (v : ℝ) ^ θ ≤ Q := rpow_le_rpow (Nat.cast_nonneg _) hvX hθ0.le
    have h2 : (v : ℝ) ^ θ / θ ≤ Q / θ := div_le_div_of_nonneg_right h1 hθ0.le
    have h3 : 0 ≤ (v : ℝ) ^ θ / θ := div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hθ0.le
    exact (mul_le_of_le_one_left h3 hc1).trans h2
  have hSP0 : 0 ≤ c * ((2 * n : ℕ) : ℝ) ^ θ / θ :=
    div_nonneg (mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)) hθ0.le
  have hSP : c * ((2 * n : ℕ) : ℝ) ^ θ / θ ≤ 2 * Q / θ := by
    have h1 : ((2 * n : ℕ) : ℝ) ^ θ ≤ 2 * Q := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_rpow_le (by norm_num) hθ0.le (by linarith) hX0.le
    have h0 : 0 ≤ ((2 * n : ℕ) : ℝ) ^ θ := rpow_nonneg (Nat.cast_nonneg _) _
    apply div_le_div_of_nonneg_right _ hθ0.le
    exact (mul_le_of_le_one_left h0 hc1).trans h1
  have hU0 : 0 ≤ c * (u : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hU : c * (u : ℝ) ^ (-α) ≤ 2 * R := by
    have h1 := rpow_neg_div_le (by norm_num) hα0 hα1 (rpow_pos_of_pos hX0 e) hu_ge
    rw [← rpow_mul hX0.le] at h1
    have h2 : X ^ (e * -α) ≤ R := by
      rw [hRd]; apply rpow_le_rpow_of_exponent_le hX1; linarith
    have h0 : 0 ≤ (u : ℝ) ^ (-α) := rpow_nonneg (Nat.cast_nonneg _) _
    have h3 := (mul_le_of_le_one_left h0 hc1).trans h1
    linarith
  have hN1 : X + 1 ≤ 2 * X := by linarith
  have hκpow : ((2 * n : ℕ) : ℝ) ^ κ ≤ 2 * S := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_rpow_le (by norm_num) hκ0.le (by rw [hκ]; linarith) hX0.le
  -- TT pieces
  have h1 : (X + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 ≤ 128 * R := by
    calc (X + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 ≤ (2 * X) * (8 * P) ^ 2 := by
          apply mul_le_mul hN1 (pow_le_pow_left₀ hB0 hB 2) (sq_nonneg _) (by linarith)
      _ = 128 * ((X * P) * P) := by ring
      _ = 128 * R := by rw [hXP, mul_comm Q P, hPQ]
  have h2 : (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) * (c * ((v : ℝ) ^ θ / θ)) ≤ 8 / θ * R := by
    calc (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) * (c * ((v : ℝ) ^ θ / θ)) ≤ (8 * P) * (Q / θ) :=
          mul_le_mul hB hSa hSa0 (by linarith)
      _ = 8 / θ * (P * Q) := by ring
      _ = 8 / θ * R := by rw [hPQ]
  have hTTs := TT_le (u := u) (v := v) (n := n) (k := sR) hs0 h1 h2 hU
  have hTT2 := TT_le (u := u) (v := v) (n := n) (k := k2) hk20 h1 h2 hU
  -- B1b
  have hB1 : B1b α κ g s n ≤ D * S := by
    unfold B1b
    rw [hD]
    have hK0 : 0 ≤ KD α ^ (g + 1) := pow_nonneg hKD _
    have e1 : ((2 * n : ℕ) : ℝ) ^ κ / κ ≤ 2 / κ * S := by
      rw [div_le_iff₀ hκ0]
      have : 2 / κ * S * κ = 2 * S := by field_simp
      rw [this]; exact hκpow
    have e2 : 2 + zeta2 α + 2 * sR ≤ (2 + zeta2 α + 2 * sR) * S := by
      have : 0 ≤ 2 + zeta2 α + 2 * sR := by positivity
      exact le_mul_of_one_le_right this hS1
    have : KD α ^ (g + 1) * (2 + zeta2 α + 2 * sR + 2 / κ) * S =
        KD α ^ (g + 1) * ((2 + zeta2 α + 2 * sR) * S + 2 / κ * S) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hK0
    linarith
  have hB10 : 0 ≤ B1b α κ g s n := by
    unfold B1b
    have : 0 ≤ ((2 * n : ℕ) : ℝ) ^ κ / κ := div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hκ0.le
    exact mul_nonneg (pow_nonneg hKD _) (by positivity)
  -- B2b
  have hB2 : B2b c α u v n s ≤ 64 * K2 * M := by
    have hEq : B2b c α u v n s = (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 *
        ((4 + 3 * sR) * (c * ((2 * n : ℕ) : ℝ) ^ θ / θ + sR + 3) * (c * ((v : ℝ) ^ θ / θ)) +
        (X + 1) * (c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) * (c * ((v : ℝ) ^ θ / θ)) +
          3 * (c * (u : ℝ) ^ (-α) * sR))) := rfl
    rw [hEq]
    have hbr : (4 + 3 * sR) * (c * ((2 * n : ℕ) : ℝ) ^ θ / θ + sR + 3) * (c * ((v : ℝ) ^ θ / θ)) +
        (X + 1) * (c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) * (c * ((v : ℝ) ^ θ / θ)) +
          3 * (c * (u : ℝ) ^ (-α) * sR)) ≤ K2 * (Q * Q) := by
      have f1 : c * ((2 * n : ℕ) : ℝ) ^ θ / θ + sR + 3 ≤ (2 / θ + sR + 3) * Q := by
        have : 2 * Q / θ = 2 / θ * Q := by ring
        have h3 := le_mul_of_one_le_right (show (0 : ℝ) ≤ sR + 3 by linarith) hQ1
        have : (2 / θ + sR + 3) * Q = 2 / θ * Q + (sR + 3) * Q := by ring
        linarith
      have f2 : (4 + 3 * sR) * (c * ((2 * n : ℕ) : ℝ) ^ θ / θ + sR + 3) *
          (c * ((v : ℝ) ^ θ / θ)) ≤ (4 + 3 * sR) * ((2 / θ + sR + 3) * Q) * (Q / θ) := by
        apply mul_le_mul _ hSa hSa0 (by positivity)
        exact mul_le_mul_of_nonneg_left f1 (by positivity)
      have f3 : c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) * (c * ((v : ℝ) ^ θ / θ)) +
          3 * (c * (u : ℝ) ^ (-α) * sR) ≤ 16 * P * (1 + zeta2 α) * (Q / θ) + 3 * (2 * R * sR) := by
        have g1 : c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) ≤ 16 * P * (1 + zeta2 α) :=
          mul_le_mul_of_nonneg_right hb (by linarith)
        have g2 := mul_le_mul g1 hSa hSa0 (by positivity)
        have g3 := mul_le_mul_of_nonneg_right hU hs0
        linarith
      have f4 : 0 ≤ c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) * (c * ((v : ℝ) ^ θ / θ)) +
          3 * (c * (u : ℝ) ^ (-α) * sR) := by
        have := mul_nonneg hU0 hs0
        have : 0 ≤ c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) := mul_nonneg hb0 (by linarith)
        have := mul_nonneg this hSa0
        linarith
      have f5 := mul_le_mul hN1 f3 f4 (by linarith)
      have e1 : (4 + 3 * sR) * ((2 / θ + sR + 3) * Q) * (Q / θ) =
          (4 + 3 * sR) * (2 / θ + sR + 3) / θ * (Q * Q) := by ring
      have e2 : 2 * X * (16 * P * (1 + zeta2 α) * (Q / θ) + 3 * (2 * R * sR)) =
          32 * (1 + zeta2 α) / θ * ((X * P) * Q) + 12 * sR * (X * R) := by ring
      rw [hXP, hXR] at e2
      have e3 : K2 * (Q * Q) = (4 + 3 * sR) * (2 / θ + sR + 3) / θ * (Q * Q) +
          (32 * (1 + zeta2 α) / θ * (Q * Q) + 12 * sR * (Q * Q)) := by rw [hK2]; ring
      linarith
    have hK20 : 0 ≤ K2 := by positivity
    have hBB : (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 ≤ (8 * P) ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have hbr0 : 0 ≤ (4 + 3 * sR) * (c * ((2 * n : ℕ) : ℝ) ^ θ / θ + sR + 3) *
        (c * ((v : ℝ) ^ θ / θ)) +
        (X + 1) * (c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) * (c * ((v : ℝ) ^ θ / θ)) +
          3 * (c * (u : ℝ) ^ (-α) * sR)) := by
      have : 0 ≤ c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) := mul_nonneg hb0 (by linarith)
      have := mul_nonneg this hSa0
      have := mul_nonneg hU0 hs0
      have : 0 ≤ c * ((2 * n : ℕ) : ℝ) ^ θ / θ + sR + 3 := by linarith
      refine add_nonneg (mul_nonneg (mul_nonneg (by linarith) this) hSa0)
        (mul_nonneg (by linarith) (by linarith))
    calc _ ≤ (8 * P) ^ 2 * (K2 * (Q * Q)) := mul_le_mul hBB hbr hbr0 (by positivity)
      _ = 64 * K2 * ((P * Q) * (P * Q)) := by ring
      _ = 64 * K2 * (R * R) := by rw [hPQ]
      _ ≤ 64 * K2 * M := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_of_le_one_right hR0 hR1).trans hRM
  -- assemble
  have hTs' : TT c α u v n sR ≤ Ts * M := by
    refine hTTs.trans ?_; rw [hTs]; exact mul_le_mul_of_nonneg_left hRM hTs0
  have hT2' : TT c α u v n k2 * B1b α κ g s n ≤ T2 * D * M := by
    calc TT c α u v n k2 * B1b α κ g s n ≤ (T2 * R) * (D * S) := by
          apply mul_le_mul hTT2 hB1 hB10 (by positivity)
      _ = T2 * D * (R * S) := by ring
      _ = T2 * D * M := by rw [hRS]
  have hfin1 := mul_le_mul_of_nonneg_left hTs' (by positivity : 0 ≤ 3 * KG α g (s + 3))
  have hfin3 := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ 3 * KD α ^ (g + 1))
  have : (3 * KG α g (s + 3) * Ts + T2 * D + 3 * KD α ^ (g + 1) * (64 * K2)) * M =
      3 * KG α g (s + 3) * (Ts * M) + T2 * D * M + 3 * KD α ^ (g + 1) * (64 * K2 * M) := by ring
  rw [this]
  linarith

end PliegoExpo
