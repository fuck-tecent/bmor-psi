import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.MinorScale
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Arithmetic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Coordinates
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Generators

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MinorReduction (Apache-2.0). -/


open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.Minor

/- Dyadic intervals and the corresponding real lengths -/

section Blocks

variable {K : Type} [Field K] [NumberField K]

/-- The outer norm cutoff retains every possible factorization with large cofactor. -/
theorem exists_cut {X d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) (hUX : U < X)
    {N : ℝ} (hN : 1 ≤ N) :
    ∃ M : ℕ, N * (X : ℝ) ^ d ≤ (M : ℝ) * U ∧
      (M : ℝ) * U ≤ (N + 1) * (X : ℝ) ^ d ∧ (M : ℝ) ≤ (N + 1) * (X : ℝ) ^ d := by
  have hUp : (0 : ℝ) < U := by exact_mod_cast hU
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hU.trans hUX.le
  have hUd : (U : ℝ) ≤ (X : ℝ) ^ d := by
    have h : (U : ℝ) ≤ X := by exact_mod_cast hUX.le
    exact h.trans (le_self_pow₀ hX1 hd.ne')
  let M : ℕ := ⌈N * (X : ℝ) ^ d / U⌉₊
  have hlo : N * (X : ℝ) ^ d ≤ (M : ℝ) * U :=
    (div_le_iff₀ hUp).mp (Nat.le_ceil _)
  have hhi : (M : ℝ) * U ≤ (N + 1) * (X : ℝ) ^ d := by
    have hc : (M : ℝ) < N * (X : ℝ) ^ d / U + 1 :=
      Nat.ceil_lt_add_one (div_nonneg
        (mul_nonneg (zero_le_one.trans hN) (by positivity)) hUp.le)
    have hm := mul_le_mul_of_nonneg_right hc.le hUp.le
    rw [add_mul, div_mul_cancel₀ _ hUp.ne'] at hm
    linarith
  exact ⟨M, hlo, hhi, (le_mul_of_one_le_right (Nat.cast_nonneg M) hU1).trans hhi⟩

/-- From one nonempty dyadic norm block, recover the two real length scales. -/
theorem block_lengths {d X L U M j : ℕ} (hd : 0 < d) (hL : 1 ≤ L)
    {C : ℝ} (hC : 1 ≤ C)
    (hU : 2 * C * (L : ℝ) ^ d ≤ U)
    (hM : (M : ℝ) * U ≤ C * (X : ℝ) ^ d)
    {n : ℕ} (hUn : U < n) (hnM : n ≤ M) (hj : Nat.log 2 n = j) :
    ∃ R S : ℝ, (L : ℝ) ≤ R ∧ (L : ℝ) ≤ S ∧ R * S = X ∧
      ∀ m : ℕ, 0 < m → Nat.log 2 m = j → R ^ d ≤ m ∧ (m : ℝ) ≤ 2 * R ^ d := by
  let R : ℝ := ((2 : ℝ) ^ j) ^ ((d : ℝ)⁻¹)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRd : R ^ d = (2 : ℝ) ^ j := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  have hblock (m : ℕ) (hm : 0 < m) (hmj : Nat.log 2 m = j) :
      R ^ d ≤ m ∧ (m : ℝ) ≤ 2 * R ^ d := by
    rw [hRd, ← hmj, mul_comm, ← pow_succ]
    exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 hm.ne',
      by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le⟩
  obtain ⟨hlo, hhi⟩ := hblock n (by omega) hj
  have hCpos := zero_lt_one.trans_le hC
  have hLR : (L : ℝ) ≤ R := by
    apply le_of_pow_le_pow_left₀ hd.ne' hR.le
    have hUn' : (U : ℝ) ≤ n := by exact_mod_cast hUn.le
    linarith only [hU, hhi, hUn', mul_le_mul_of_nonneg_right hC
      (show 0 ≤ (L : ℝ) ^ d by positivity)]
  have hRM : R ^ d ≤ (M : ℝ) := hlo.trans (by exact_mod_cast hnM)
  have hLU : C * (L : ℝ) ^ d ≤ (U : ℝ) := by
    linarith only [hU, show 0 ≤ C * (L : ℝ) ^ d by positivity]
  have hLRX : (L : ℝ) * R ≤ (X : ℝ) := by
    apply le_of_pow_le_pow_left₀ hd.ne' (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left _ hCpos
    rw [mul_pow, ← mul_assoc]
    exact (mul_le_mul hLU hRM (by positivity) (by positivity)).trans
      (by rw [mul_comm (U : ℝ)]; exact hM)
  exact ⟨R, (X : ℝ) / R, hLR, (le_div_iff₀ hR).mpr hLRX, mul_div_cancel₀ _ hR.ne', hblock⟩

/-- Rounding the two lengths only costs a fixed constant in their product. -/
theorem block_radii {X L : ℕ} {R S H : ℝ} (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hLR : (L : ℝ) ≤ R) (hLS : (L : ℝ) ≤ S) (hRS : R * S = X) :
    ∃ P Y : ℕ, L ≤ P ∧ L ≤ Y ∧ (P : ℝ) * Y ≤ (H + 1) ^ 2 * X ∧
      H * R ≤ (P : ℝ) ∧ H * S ≤ (Y : ℝ) ∧ (Y : ℝ) ≤ (H + 1) * S := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hr := hl.trans hLR
  have hs := hl.trans hLS
  have round (A : ℝ) (hA : 1 ≤ A) (hle : (L : ℝ) ≤ A) :
      L ≤ ⌈H * A⌉₊ ∧ (⌈H * A⌉₊ : ℝ) ≤ (H + 1) * A := by
    have hA0 := zero_le_one.trans hA
    have h1 := (hle.trans (le_mul_of_one_le_left hA0 hH)).trans (Nat.le_ceil (H * A))
    have h2 := Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hH) hA0)
    exact ⟨by exact_mod_cast h1, by linarith⟩
  obtain ⟨hr1, hr2⟩ := round R hr hLR
  obtain ⟨hs1, hs2⟩ := round S hs hLS
  refine ⟨⌈H * R⌉₊, ⌈H * S⌉₊, hr1, hs1, ?_, Nat.le_ceil _, Nat.le_ceil _, hs2⟩
  have hpos := zero_le_one.trans hr
  have hm := mul_le_mul hr2 hs2 (Nat.cast_nonneg _) (hr2.trans' (Nat.cast_nonneg _))
  rw [← hRS]
  convert hm using 1
  ring

/-- Grouping by the integer logarithm loses at most three logarithmic powers. -/
theorem dyadic_sum {B X U M L : ℕ} (hL : 1 ≤ L) (hX : 0 < Real.log (X : ℝ))
    {C : ℝ} (hC : 1 ≤ C) (hU : 2 * C * (L : ℝ) ^ deg K ≤ U)
    (hM : (M : ℝ) * U ≤ C * (X : ℝ) ^ deg K)
    (hcount : (Nat.log 2 M : ℝ) + 1 ≤ Real.log (X : ℝ) ^ 3)
    (T : Finset (Ideal (𝓞 K))) (F : Ideal (𝓞 K) → ℂ)
    (hcut : ∀ I ∈ T, U < Ideal.absNorm I ∧ Ideal.absNorm I ≤ M)
    (hblock : ∀ (R S : ℝ), (L : ℝ) ≤ R → (L : ℝ) ≤ S → R * S = X →
      ∀ W ⊆ T, (∀ I ∈ W, R ^ deg K ≤ Ideal.absNorm I ∧
        (Ideal.absNorm I : ℝ) ≤ 2 * R ^ deg K) →
        ‖∑ I ∈ W, F I‖ ≤ skipBound K (B + 3) X) :
    ‖∑ I ∈ T, F I‖ ≤ skipBound K B X := by
  let J := Finset.range (Nat.log 2 M + 1)
  let g := fun I : Ideal (𝓞 K) => Nat.log 2 (Ideal.absNorm I)
  have hg : ∀ I ∈ T, g I ∈ J := fun I hI =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hcut I hI).2))
  rw [← Finset.sum_fiberwise_of_maps_to hg F]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _j ∈ J, skipBound K (B + 3) X) ?_ ?_)
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases hem : (T.filter fun I => g I = j).Nonempty
    · obtain ⟨I, hI⟩ := hem
      obtain ⟨hIT, hIJ⟩ := Finset.mem_filter.mp hI
      obtain ⟨hlo, hhi⟩ := hcut I hIT
      obtain ⟨R, S, hr, hs, hprod, hb⟩ :=
        block_lengths (deg_pos K) hL hC hU hM hlo hhi hIJ
      apply hblock R S hr hs hprod _ (Finset.filter_subset _ _)
      intro I hI
      obtain ⟨hIT, hIJ⟩ := Finset.mem_filter.mp hI
      exact hb _ (lt_of_le_of_lt (Nat.zero_le U) (hcut I hIT).1) hIJ
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty, norm_zero]
      exact skip_nonneg _ _ _
  · simp only [Finset.sum_const, J, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right hcount (skip_nonneg K (B + 3) X)).trans_eq
      (skip_mul K B 3 hX)

end Blocks

/- The two coefficient sequences and their second moments -/

section Weights

variable {K : Type} [Field K] [NumberField K]

/-- Only balanced cofactors can contribute in a fixed norm block. -/
def cofactor (U Y : ℕ) (H : ℝ) (y : 𝓞 K) : Prop :=
  U < nrm y ∧ (Y : ℝ) ^ deg K ≤ H * nrm y

def rightWeight (b : Ideal (𝓞 K) → ℂ) (U Y : ℕ) (H : ℝ) (y : 𝓞 K) : ℂ :=
  if cofactor U Y H y then b (spanI y) else 0

/-- Group cofactors by their principal ideals. This counts every unit associate. -/
theorem rightWeight_sum {U Y D : ℕ} {G H : ℝ} (hY : 1 ≤ Y)
    (hG : 1 ≤ G) (hH : 1 ≤ H)
    (hmag : ∀ y : 𝓞 K, (nrm y : ℝ) ≤ (G * ht y) ^ deg K)
    (hcount : ∀ (R : ℝ), 1 ≤ R → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ y ∈ s, spanI y = I ∧ ht y ≤ H * R ∧ R ^ deg K ≤ H * nrm y) → s.card ≤ D)
    (b : Ideal (𝓞 K) → ℂ) (hb : ∀ I, ‖b I‖ ≤ ((idealDivisors I).card : ℝ)) :
    (∑ y ∈ cube K Y, ‖rightWeight b U Y H y‖ ^ 2) ≤
      (D : ℝ) * ∑ I ∈ idealBall K ⌊(G * (Y : ℝ)) ^ deg K⌋₊, ((idealDivisors I).card : ℝ) ^ 2 := by
  let s := (cube K Y).filter (cofactor U Y H)
  let T := idealBall K ⌊(G * (Y : ℝ)) ^ deg K⌋₊
  have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hmap : ∀ y ∈ s, spanI y ∈ T := by
    intro y hy
    obtain ⟨hyY, hyU, _⟩ := Finset.mem_filter.mp hy
    rw [mem_idealBall, absNorm_spanI]
    refine ⟨?_, Nat.le_floor ((hmag y).trans ?_)⟩
    · intro h0
      have : nrm y = 0 := nrm_eq_zero.mpr (spanI_eq_zero.mp h0)
      omega
    · exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hG) (ht_nonneg y))
        (mul_le_mul_of_nonneg_left (mem_cube.mp hyY) (zero_le_one.trans hG)) _
  have hsum : (∑ y ∈ cube K Y, ‖rightWeight b U Y H y‖ ^ 2) =
      ∑ y ∈ s, ‖b (spanI y)‖ ^ 2 := by
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : cofactor U Y H y <;> simp [rightWeight, hy]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmap (fun y => ‖b (spanI y)‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  let F := s.filter (fun y => spanI y = I)
  have hF : F.card ≤ D := by
    refine hcount Y hy1 I F ?_
    intro y hy
    obtain ⟨hys, hI⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyY, _, hl⟩ := Finset.mem_filter.mp hys
    exact ⟨hI, (mem_cube.mp hyY).trans (le_mul_of_one_le_left (by positivity) hH), hl⟩
  calc
    _ ≤ ∑ _y ∈ F, ((idealDivisors I).card : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb I) _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (sq_nonneg _)

/-- A logarithmic divisor moment over ideals gives a uniform cube bound. -/
theorem rightWeight_bound {C D : ℕ} (hC : 7 ≤ C)
    {G H A : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H) (hA : 0 < A)
    (hmag : ∀ y : 𝓞 K, (nrm y : ℝ) ≤ (G * ht y) ^ deg K)
    (hcount : ∀ (R : ℝ), 1 ≤ R → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ y ∈ s, spanI y = I ∧ ht y ≤ H * R ∧ R ^ deg K ≤ H * nrm y) → s.card ≤ D)
    (hmoment : ∀ V : ℕ, (∑ I ∈ idealBall K V, ((idealDivisors I).card : ℝ) ^ 2) ≤
      A * V * (1 + Real.log (V : ℝ)) ^ 3) :
    ∀ᶠ X : ℕ in atTop, ∀ U Y : ℕ, 1 ≤ Y → Y ≤ C * X →
      ∀ b : Ideal (𝓞 K) → ℂ, (∀ I, ‖b I‖ ≤ ((idealDivisors I).card : ℝ)) →
        (∑ y ∈ cube K Y, ‖rightWeight b U Y H y‖ ^ 2) ≤
          (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C := by
  have hc1 : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have hGC : 1 ≤ (G * (C : ℝ)) ^ deg K := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hG hc1)
  filter_upwards [log_bound (deg K) hGC, log_ge ((D : ℝ) * A * G ^ deg K), log_ge 1]
    with X hlog hconst hL
  intro U Y hY hYX b hb
  have hG0 := zero_le_one.trans hG
  have hyx : (Y : ℝ) ≤ (C : ℝ) * X := by exact_mod_cast hYX
  set V := ⌊(G * (Y : ℝ)) ^ deg K⌋₊
  have hV : (V : ℝ) ≤ (G * (Y : ℝ)) ^ deg K := Nat.floor_le (by positivity)
  have hVlog : 1 + Real.log (V : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
    apply hlog V
    rw [← mul_pow, mul_assoc]
    exact hV.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hyx hG0) _)
  calc
    _ ≤ (D : ℝ) * ∑ I ∈ idealBall K V, ((idealDivisors I).card : ℝ) ^ 2 :=
      rightWeight_sum hY hG hH hmag hcount b hb
    _ ≤ (D : ℝ) * (A * (G * (Y : ℝ)) ^ deg K * (Real.log (X : ℝ) ^ 2) ^ 3) := by
      refine mul_le_mul_of_nonneg_left ((hmoment V).trans ?_) (Nat.cast_nonneg _)
      have hn := add_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one) (Real.log_natCast_nonneg V)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hV hA.le) (pow_le_pow_left₀ hn hVlog _)
        (pow_nonneg hn _) (by positivity)
    _ = (Y : ℝ) ^ deg K * (((D : ℝ) * A * G ^ deg K) * Real.log (X : ℝ) ^ 6) := by
      rw [mul_pow G]; ring
    _ ≤ (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ 7 := by
      rw [pow_succ' (Real.log (X : ℝ)) 6]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hC) (by positivity)

variable [IsPrincipalIdealRing (𝓞 K)]

def leftWeight (W : Finset (Ideal (𝓞 K))) (m : 𝓞 K) : ℂ :=
  if m ∈ W.image gen then (wt m : ℂ) else 0

theorem leftWeight_bound {C X P : ℕ} (hC : 7 ≤ C) (hP : 1 ≤ P)
    (hL : 1 ≤ Real.log (X : ℝ)) (hlarge : (3 : ℝ) ^ deg K ≤ Real.log (X : ℝ))
    (W : Finset (Ideal (𝓞 K)))
    (hW : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2) :
    (∑ m ∈ cube K P, ‖leftWeight W m‖ ^ 2) ≤
      (P : ℝ) ^ deg K * Real.log (X : ℝ) ^ C := by
  have hm (m : 𝓞 K) : ‖leftWeight W m‖ ≤ Real.log (X : ℝ) ^ 2 := by
    unfold leftWeight
    split_ifs with h
    · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h
      rw [wt, spanI_gen, Complex.norm_real, Real.norm_of_nonneg (vm_nonneg _)]
      exact (vm_le_log_absNorm I).trans (hW I hI)
    · rw [norm_zero]
      exact sq_nonneg _
  have hc : ((cube K P).card : ℝ) ≤ (3 : ℝ) ^ deg K * (P : ℝ) ^ deg K := by
    rw [card_cube, ← mul_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 2 * P + 1 ≤ 3 * P by omega)) _
  calc
    _ ≤ ∑ _m ∈ cube K P, (Real.log (X : ℝ) ^ 2) ^ 2 :=
      Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hm m) _
    _ ≤ (Real.log (X : ℝ) * (P : ℝ) ^ deg K) * (Real.log (X : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_right hlarge (by positivity))) (sq_nonneg _)
    _ = (P : ℝ) ^ deg K * Real.log (X : ℝ) ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)

/-- A block of the Type II sum is a bilinear form on two independent cubes.
The bump vanishes on the extra pairs introduced by passing to cubes. -/
theorem expand {c : ℤ} {X U P Y : ℕ} {H : ℝ} (t : Fr K) (hX : 0 < X)
    (W : Finset (Ideal (𝓞 K))) (G : Ideal (𝓞 K) → Finset (𝓞 K))
    (b : Ideal (𝓞 K) → ℂ)
    (hG : ∀ I ∈ W, ∀ y : 𝓞 K, y ∈ G I ↔ gen I * y ∈ box K c X)
    (hP : ∀ I ∈ W, gen I ∈ cube K P)
    (hY : ∀ I ∈ W, ∀ y ∈ G I, y ∈ cube K Y ∧ (Y : ℝ) ^ deg K ≤ H * nrm y) :
    (∑ I ∈ W, (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => U < nrm y),
      b (spanI y) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y)) =
    ∑ m ∈ cube K P, ∑ y ∈ cube K Y, leftWeight W m * rightWeight b U Y H y *
      (bump c X (m * y) : ℂ) * wave t (m * y) := by
  have hsub : W.image gen ⊆ cube K P := by
    intro m hm
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm
    exact hP I hI
  rw [← Finset.sum_subset hsub, Finset.sum_image gen_injective.injOn]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hleft : leftWeight W (gen I) = (vm I : ℂ) := by
      rw [leftWeight, ite_eq_left (Finset.mem_image_of_mem gen hI), wt, spanI_gen]
    have hsubY : (G I).filter (fun y => U < nrm y) ⊆ cube K Y := by
      intro y hy
      exact (hY I hI y (Finset.mem_filter.mp hy).1).1
    rw [Finset.mul_sum, ← Finset.sum_subset hsubY]
    · refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyG, hyU⟩ := Finset.mem_filter.mp hy
      have hco : cofactor U Y H y := ⟨hyU, (hY I hI y hyG).2⟩
      rw [hleft, rightWeight, ite_eq_left hco]
      ring
    · intro y _ hy
      by_cases hyG : y ∈ G I
      · have hco : ¬ cofactor U Y H y := fun h => hy (Finset.mem_filter.mpr ⟨hyG, h.1⟩)
        simp [rightWeight, hco]
      · have hn : gen I * y ∉ box K c X := mt (hG I hI y).mpr hyG
        simp [bump_eq_zero_of_notMem_box hX hn]
  · intro m _ hm
    simp [leftWeight, hm]

end Weights

/- Geometric support in a fixed norm block -/

section Dyadic

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

/-- The geometry required of a norm block, uniform in both length scales. -/
def Fits (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (c : ℤ) (H : ℝ) : Prop :=
  ∀ (R S : ℝ) (X : ℕ), 0 < R → 0 < S → R * S = X →
    ∀ I : Ideal (𝓞 K), R ^ deg K ≤ Ideal.absNorm I → (Ideal.absNorm I : ℝ) ≤ 2 * R ^ deg K →
      ht (gen I) ≤ H * R ∧ ∀ y : 𝓞 K, gen I * y ∈ box K c X →
        ht y ≤ H * S ∧ S ^ deg K ≤ 2 * nrm y

theorem exists_size (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {c : ℤ} (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    ∃ H : ℝ, 1 ≤ H ∧ Fits K c H := by
  obtain ⟨A, hA, ha⟩ := gen_ht_le K
  obtain ⟨D, hD, hd⟩ := gen_div_bound K
  let E := 1 + |(c : ℝ)| * ht (1 : 𝓞 K)
  let H := max (2 * A) (D * E)
  have h1 : 1 ≤ H := le_trans (by linarith : 1 ≤ 2 * A) (le_max_left _ _)
  refine ⟨H, h1, ?_⟩
  intro R S X hR hS hRS I hlo hhi
  let r := (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrpow : r ^ deg K = (Ideal.absNorm I : ℝ) := by
    unfold r
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hlow : R ≤ r := le_of_pow_le_pow_left₀ (deg_pos K).ne' hr (hrpow.symm ▸ hlo)
  have hhigh : r ≤ 2 * R := by
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    rw [hrpow, mul_pow]
    exact hhi.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (deg_pos K).ne') (by positivity))
  constructor
  · calc
      _ ≤ A * r := ha I
      _ ≤ A * (2 * R) := mul_le_mul_of_nonneg_left hhigh (zero_le_one.trans hA)
      _ = 2 * A * R := by ring
      _ ≤ H * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le
  intro y hy
  constructor
  · apply le_of_mul_le_mul_left _ hR
    calc
      R * ht y ≤ r * ht y := mul_le_mul_of_nonneg_right hlow (ht_nonneg _)
      _ ≤ D * ht (gen I * y) := hd I y
      _ ≤ D * (E * X) := mul_le_mul_of_nonneg_left (ht_le_of_mem_box hy) (zero_le_one.trans hD)
      _ = D * E * X := (mul_assoc _ _ _).symm
      _ ≤ H * X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = R * (H * S) := by rw [← hRS]; ring
  · have hn := (nrm_box_bounds hc hy).1
    rw [nrm_mul, nrm_gen, Nat.cast_mul, ← hRS, mul_pow] at hn
    apply le_of_mul_le_mul_left _ (pow_pos hR (deg K))
    calc
      _ ≤ (Ideal.absNorm I : ℝ) * nrm y := hn
      _ ≤ 2 * R ^ deg K * nrm y := mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
      _ = R ^ deg K * (2 * nrm y) := by ring

/-- The constant needed in the cofactor norm condition after rounding the radii. -/
def factor (K : Type) [Field K] [NumberField K] (H : ℝ) : ℝ :=
  2 * (H + 1) ^ deg K

theorem factor_ge (K : Type) [Field K] [NumberField K] {H : ℝ} (hH : 1 ≤ H) :
    1 ≤ factor K H :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))

/-- A complete reduction of one norm block to a pair of coordinate cubes. -/
theorem block_bound {B C X U L : ℕ} {c : ℤ} {H : ℝ} (hH : 1 ≤ H) (hfit : Fits K c H)
    (hC : 7 ≤ C) (hHC : (H + 1) ^ 2 ≤ (C : ℝ))
    (hL : 1 ≤ L) (hX : 0 < X) (hlog : 1 ≤ Real.log (X : ℝ))
    (hlarge : (3 : ℝ) ^ deg K ≤ Real.log (X : ℝ))
    (t : Fr K) (W : Finset (Ideal (𝓞 K)))
    (G : Ideal (𝓞 K) → Finset (𝓞 K)) (b : Ideal (𝓞 K) → ℂ)
    (hG : ∀ I ∈ W, ∀ y : 𝓞 K, y ∈ G I ↔ gen I * y ∈ box K c X)
    (hW : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2)
    {R S : ℝ} (hLR : (L : ℝ) ≤ R) (hLS : (L : ℝ) ≤ S) (hRS : R * S = X)
    (hblock : ∀ I ∈ W, R ^ deg K ≤ Ideal.absNorm I ∧ (Ideal.absNorm I : ℝ) ≤ 2 * R ^ deg K)
    (hright : ∀ Y : ℕ, 1 ≤ Y → Y ≤ C * X →
      (∑ y ∈ cube K Y, ‖rightWeight b U Y (factor K H) y‖ ^ 2) ≤
        (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C)
    (hbil : ∀ P Y : ℕ, L ≤ P → L ≤ Y → P * Y ≤ C * X →
      ∀ a b : 𝓞 K → ℂ,
      (∑ m ∈ cube K P, ‖a m‖ ^ 2) ≤ (P : ℝ) ^ deg K * Real.log (X : ℝ) ^ C →
      (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C →
      ‖∑ m ∈ cube K P, ∑ y ∈ cube K Y, a m * b y *
        (bump c X (m * y) : ℂ) * wave t (m * y)‖ ≤ skipBound K B X) :
    ‖∑ I ∈ W, (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => U < nrm y),
      b (spanI y) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y)‖ ≤ skipBound K B X := by
  obtain ⟨P, Y, hP, hY, hPY, hPr, hYs, hYmax⟩ := block_radii hL hH hLR hLS hRS
  have hPY' : P * Y ≤ C * X := by
    exact_mod_cast hPY.trans (mul_le_mul_of_nonneg_right hHC (Nat.cast_nonneg X))
  have hY' : Y ≤ C * X := (Nat.le_mul_of_pos_left Y (hL.trans hP)).trans hPY'
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hgeom := hfit R S X (hl.trans_le hLR) (hl.trans_le hLS) hRS
  have hgen : ∀ I ∈ W, gen I ∈ cube K P := by
    intro I hI
    obtain ⟨h1, h2⟩ := hblock I hI
    exact mem_cube.mpr ((hgeom I h1 h2).1.trans hPr)
  have hco : ∀ I ∈ W, ∀ y ∈ G I, y ∈ cube K Y ∧ (Y : ℝ) ^ deg K ≤ factor K H * nrm y := by
    intro I hI y hy
    obtain ⟨h1, h2⟩ := hblock I hI
    obtain ⟨hht, hn⟩ := (hgeom I h1 h2).2 y ((hG I hI y).mp hy)
    refine ⟨mem_cube.mpr (hht.trans hYs), ?_⟩
    calc
      _ ≤ ((H + 1) * S) ^ deg K := pow_le_pow_left₀ (Nat.cast_nonneg _) hYmax _
      _ = (H + 1) ^ deg K * S ^ deg K := mul_pow _ _ _
      _ ≤ (H + 1) ^ deg K * (2 * nrm y) :=
        mul_le_mul_of_nonneg_left hn (pow_nonneg (by linarith) _)
      _ = factor K H * nrm y := by unfold factor; ring
  rw [expand (U := U) t hX W G b hG hgen hco]
  exact hbil P Y hP hY hPY' _ _ (leftWeight_bound hC (hL.trans hP) hlog hlarge W hW)
    (hright Y (hL.trans hY) hY')

end Dyadic

/- Summing the norm blocks -/

section Reduction

variable {K : Type} [Field K] [NumberField K]

/-- Cube estimates with independent coefficient sequences. -/
def BilinearEstimate (K : Type) [Field K] [NumberField K] (c : ℤ) : Prop :=
  ∀ B C : ℕ, ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ,
    scale D X ≤ M → scale D X ≤ Y → M * Y ≤ C * X →
    ∀ a b : 𝓞 K → ℂ,
    (∑ m ∈ cube K M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K * Real.log (X : ℝ) ^ C →
    (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C →
    ∀ t : Fr K, ¬ major (scale A X) X t →
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ≤ skipBound K B X

/-- The three pieces of the identity fit within the original budget. -/
theorem combine (K : Type) [Field K] [NumberField K] (B : ℕ) {X : ℕ}
    (hX : 3 ≤ Real.log (X : ℝ)) {u v w : ℂ}
    (hu : ‖u‖ ≤ skipBound K (B + 1) X) (hv : ‖v‖ ≤ skipBound K (B + 1) X)
    (hw : ‖w‖ ≤ skipBound K (B + 1) X) :
    ‖u - v - w‖ ≤ skipBound K B X := by
  have hs := skip_mul K B 1 (by linarith : 0 < Real.log (X : ℝ))
  rw [pow_one] at hs
  calc
    _ ≤ ‖u - v‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ (‖u‖ + ‖v‖) + ‖w‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ 3 * skipBound K (B + 1) X := by linarith only [hu, hv, hw]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hX (skip_nonneg K (B + 1) X)).trans_eq hs

variable [IsPrincipalIdealRing (𝓞 K)]

/-- Uniformly bound the large-factor contribution, choosing the two truncations
before the frequency and coefficient sequence are specified. -/
theorem factor_bound {c : ℤ} (hc : geoConst K + 1 ≤ |(c : ℝ)|)
    (hmoment : ∃ A : ℝ, 0 < A ∧ ∀ V : ℕ,
      (∑ I ∈ idealBall K V, ((idealDivisors I).card : ℝ) ^ 2) ≤
        A * V * (1 + Real.log (V : ℝ)) ^ 3)
    (hbil : BilinearEstimate K c) (B : ℕ) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, 1 ≤ scale D X ∧
      (∀ x ∈ box K c X, scale D X < nrm x ∧ nrm x ≤ M * scale D X) ∧
      ∀ (G : Ideal (𝓞 K) → Finset (𝓞 K)) (b : Ideal (𝓞 K) → ℂ),
      (∀ I : Ideal (𝓞 K), I ≠ 0 → ∀ y : 𝓞 K, y ∈ G I ↔ gen I * y ∈ box K c X) →
      (∀ I, ‖b I‖ ≤ ((idealDivisors I).card : ℝ)) →
      ∀ t : Fr K, ¬ major (scale A X) X t →
      ‖∑ I ∈ (idealBall K M).filter (fun I => scale D X < Ideal.absNorm I),
        (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => scale D X < nrm y),
        b (spanI y) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y)‖ ≤ skipBound K B X := by
  obtain ⟨H, hH, hfit⟩ := exists_size K hc
  let C := 7 + ⌈(H + 1) ^ 2⌉₊
  have hC : 7 ≤ C := Nat.le_add_right _ _
  have hHC : (H + 1) ^ 2 ≤ (C : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  obtain ⟨A₀, hA₀, hm⟩ := hmoment
  obtain ⟨D₀, hcount⟩ := gen_fiber_bound K (factor_ge K hH)
  have hweight := rightWeight_bound hC (one_le_geoConst K) (factor_ge K hH) hA₀
    nrm_le_ht hcount hm
  obtain ⟨E, A, hstep⟩ := hbil (B + 3) C
  let D := E * deg K + 1
  let N := (|(c : ℝ)| + geoConst K) ^ deg K
  have hN : 1 ≤ N := one_le_pow₀ (by linarith [one_le_geoConst K, abs_nonneg (c : ℝ)])
  have hN1 : 1 ≤ N + 1 := by linarith
  have hgrowth := scale_growth E (deg K) (C := 2 * (N + 1)) (by linarith)
  refine ⟨D, A, ?_⟩
  filter_upwards [hweight, hstep, hgrowth, scale_small D, log_ge 1, log_ge ((3 : ℝ) ^ deg K),
    log_bound (deg K) hN1, dyadic_count (deg K) hN1] with X hright hbilX hg hus hlog hlarge hlogs hdy
  let U := scale D X
  have hU : 1 ≤ U := scale_pos D hlog
  have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le U) hus
  obtain ⟨M, hMlo, hMhi, hMX⟩ := exists_cut (deg_pos K) hU hus hN
  refine ⟨M, hU, ?_, ?_⟩
  · intro x hx
    obtain ⟨hlo, hhi⟩ := nrm_box_bounds hc hx
    rw [mul_pow] at hhi
    refine ⟨hus.trans_le ?_, by exact_mod_cast hhi.trans hMlo⟩
    exact (Nat.le_self_pow (deg_pos K).ne' X).trans (by exact_mod_cast hlo)
  intro G b hG hb t ht
  apply dyadic_sum (B := B) (scale_pos E hlog) (zero_lt_one.trans_le hlog) hN1 hg hMhi
    (hdy M hMX)
  · intro I hI
    obtain ⟨hI', hIu⟩ := Finset.mem_filter.mp hI
    exact ⟨hIu, (mem_idealBall.mp hI').2⟩
  intro R S hr hs hRS W hWT hw
  have hWG : ∀ I ∈ W, ∀ y : 𝓞 K, y ∈ G I ↔ gen I * y ∈ box K c X := by
    intro I hI
    exact hG I (mem_idealBall.mp (Finset.mem_filter.mp (hWT hI)).1).1
  have hWlog : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
    intro I hI
    have hn := (mem_idealBall.mp (Finset.mem_filter.mp (hWT hI)).1).2
    have hl := hlogs (Ideal.absNorm I) ((Nat.cast_le.mpr hn).trans hMX)
    linarith
  refine block_bound hH hfit hC hHC (scale_pos E hlog) hX hlog hlarge t W G b hWG hWlog
    hr hs hRS hw (fun Y hy hyx => hright U Y hy hyx b hb) ?_
  intro P Y hp hy hlen a b ha hb
  exact hbilX P Y hp hy hlen a b ha hb t ht

end Reduction

end CMGold.Minor
end
