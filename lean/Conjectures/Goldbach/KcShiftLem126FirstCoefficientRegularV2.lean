import Mathlib
import Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter

namespace KcLem126V2

private lemma uniform_main_le (δ E eps C₀ : ℝ) (hδ : 0 < δ) (hE : 2 ≤ E)
    (heps0 : 0 < eps) (heps1 : E * eps ≤ δ / 16) (heps2 : eps ≤ 1 / 64) (hC₀ : 0 < C₀)
    (x : ℝ) (hx : 1 ≤ x) (q y T : ℕ) (τ : ℝ)
    (hq : (q : ℝ) ≤ x ^ 2) (hτ : |τ| ≤ 2 * x ^ (E - 2)) (hy : x ^ δ ≤ (y : ℝ))
    (hT : (T : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16)) :
    C₀ * ((q : ℝ) * ((1 : ℕ) : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) *
        (y : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + eps) ≤
      (y : ℝ) * (C₀ * (4 : ℝ) ^ eps * Real.exp (-(7 * δ / 64) * Real.log x)) := by
  have hq0 : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
    unfold GoldbachQuasiRh.q0a
    norm_num
  rw [hq0, Nat.cast_one, mul_one]
  have hx0 : 0 < x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hxδ0 : 0 < x ^ δ := by linarith
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := le_trans hxδ1 hy
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hbase : (q : ℝ) * (2 + |τ|) ≤ 4 * x ^ E := by
    have h2 : 2 + |τ| ≤ 4 * x ^ (E - 2) := by
      have hxE : 1 ≤ x ^ (E - 2) := Real.one_le_rpow hx (by linarith)
      linarith
    calc (q : ℝ) * (2 + |τ|) ≤ x ^ 2 * (4 * x ^ (E - 2)) :=
          mul_le_mul hq h2 (by positivity) (by positivity)
      _ = 4 * (x ^ (2 : ℝ) * x ^ (E - 2)) := by
          rw [show x ^ 2 = x ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast x 2).symm]
          ring
      _ = 4 * x ^ E := by
          rw [← Real.rpow_add hx0]
          congr 2
          ring
  have hxE : (x ^ E) ^ eps ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := by
    calc (x ^ E) ^ eps = x ^ (E * eps) := by rw [← Real.rpow_mul hx0.le]
      _ ≤ x ^ (δ / 16) := Real.rpow_le_rpow_of_exponent_le hx heps1
      _ = (x ^ δ) ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_mul hx0.le]; ring_nf
      _ ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow hxδ0.le hy (by norm_num)
  have h4e : 0 ≤ (4 : ℝ) ^ eps := Real.rpow_nonneg (by norm_num) _
  have hXe : ((q : ℝ) * (2 + |τ|)) ^ eps ≤ (4 : ℝ) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ((q : ℝ) * (2 + |τ|)) ^ eps ≤ (4 * x ^ E) ^ eps :=
          Real.rpow_le_rpow (by positivity) hbase heps0.le
      _ = (4 : ℝ) ^ eps * (x ^ E) ^ eps := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (4 : ℝ) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_left hxE h4e
  have hye : (y : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hUexp : (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)
      = (y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64) := by
    calc (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)
        = (y : ℝ) ^ ((1 : ℝ) / 16 + (1 : ℝ) / 16 + ((3 : ℝ) / 4 + 1 / 64)) := by
          rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
      _ = (y : ℝ) ^ ((1 : ℝ) + (-(7 : ℝ) / 64)) := by norm_num
      _ = (y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64) := by
          rw [Real.rpow_add hy0, Real.rpow_one]
  have hUneg : (y : ℝ) ^ (-(7 : ℝ) / 64) ≤ Real.exp (-(7 * δ / 64) * Real.log x) := by
    calc (y : ℝ) ^ (-(7 : ℝ) / 64) ≤ (x ^ δ) ^ (-(7 : ℝ) / 64) :=
          Real.rpow_le_rpow_of_nonpos hxδ0 hy (by norm_num)
      _ = x ^ (δ * (-(7 : ℝ) / 64)) := by rw [← Real.rpow_mul hx0.le]
      _ = Real.exp (Real.log x * (δ * (-(7 : ℝ) / 64))) := by rw [Real.rpow_def_of_pos hx0]
      _ = Real.exp (-(7 * δ / 64) * Real.log x) := by ring_nf
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hy34 : 0 ≤ (y : ℝ) ^ ((3 : ℝ) / 4 + eps) := Real.rpow_nonneg hy0.le _
  have hstep1 : C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ C₀ * ((4 : ℝ) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) := by
    have ha : C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps ≤ C₀ * ((4 : ℝ) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) :=
      mul_le_mul_of_nonneg_left hXe hC₀.le
    have hb : C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) ≤
        C₀ * ((4 : ℝ) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) :=
      mul_le_mul ha hT hT0 (by positivity)
    exact mul_le_mul hb hye hy34 (by positivity)
  calc C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ C₀ * ((4 : ℝ) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) := hstep1
    _ = C₀ * (4 : ℝ) ^ eps * ((y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)) := by ring
    _ = C₀ * (4 : ℝ) ^ eps * ((y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64)) := by rw [hUexp]
    _ ≤ C₀ * (4 : ℝ) ^ eps * ((y : ℝ) * Real.exp (-(7 * δ / 64) * Real.log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUneg hy0.le)
          (mul_nonneg hC₀.le h4e)
    _ = (y : ℝ) * (C₀ * (4 : ℝ) ^ eps * Real.exp (-(7 * δ / 64) * Real.log x)) := by ring

private lemma char_zero_of_not_coprime_mul {q N κ : ℕ} [NeZero q] (hq : q = N * κ)
    (ξ : DirichletCharacter ℂ q) {m : ℕ} (hnc : ¬ Nat.Coprime m N) :
    ξ (m : ZMod q) = 0 := by
  have hncq : ¬ Nat.Coprime m q := by
    rw [hq]
    intro h
    exact hnc h.coprime_mul_right_right
  have hnu : ¬ IsUnit (m : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hncq
  exact MulChar.map_nonunit ξ hnu

theorem core : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ (ζ A₀ δ A₁ : ℝ), 5 / 6 ≤ ζ → ζ < 1 → 0 < A₀ → 0 < δ → 0 < A₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let z := Real.exp (L ^ ζ);
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) → ¬ bad x ζ A₀ N.natAbs →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs * κ) →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) := by
  intro bad ζ A₀ δ A₁ hζlo hζ1 hA₀ hδ hA₁
  have hζ0 : 0 < ζ := by linarith
  let E : ℝ := 5
  have hE : 2 ≤ E := by norm_num
  let eps : ℝ := min (δ / 80) (1 / 64)
  have heps0 : 0 < eps := lt_min (by positivity) (by norm_num)
  have heps1 : E * eps ≤ δ / 16 := by
    have h1 : eps ≤ δ / 80 := min_le_left _ _
    dsimp only [E]
    linarith
  have heps2 : eps ≤ 1 / 64 := min_le_right _ _
  obtain ⟨C₁, hC₁, hdec⟩ := ChowlaMajorArcRM.cm_qdp (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps0
  obtain ⟨K, hK, hrk⟩ := ChowlaMajorArcRM.cm_rankin
  have hC₁pos : 0 < C₁ := by linarith
  have hc₀ : 0 < C₁ * (4 : ℝ) ^ eps := mul_pos hC₁pos (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨L₀, hL₀1, hev⟩ := KCS22.eventually_bounds δ ζ A₀ (A₁ + 1)
    (C₁ * (4 : ℝ) ^ eps) K hδ hζ0 hζ1 hc₀ hK
  refine ⟨max 3 (Real.exp (max L₀ 8)), le_max_left _ _, ?_⟩
  intro x hx L z N hN hNx _hnb M₁ hM₁lo hM₁hi u v hu hv σ hσ0 hσ1 w hw q _ ξ hqex t ht
  obtain ⟨κ, hκ1, hκL, hqeq⟩ := hqex
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLge : max L₀ 8 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (le_max_right _ _) hx
  have hL_L0 : L₀ ≤ Real.log x := le_trans (le_max_left _ _) hLge
  have hL8 : 8 ≤ Real.log x := le_trans (le_max_right _ _) hLge
  obtain ⟨hz8, hLA, hmainev, htailev⟩ := hev (Real.log x) hL_L0
  have hL1 : 1 ≤ Real.log x := le_trans hL₀1 hL_L0
  have hL0 : 0 < Real.log x := by linarith
  have hLpow0 : 0 ≤ (Real.log x) ^ (-(A₁ + 1)) := Real.rpow_nonneg hL0.le _
  have hz0 : 0 ≤ Real.exp ((Real.log x) ^ ζ) := (Real.exp_pos _).le
  have hZ8 : 8 ≤ ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ := Nat.le_floor (by exact_mod_cast hz8)
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ.le
  have hM1r : (1 : ℝ) ≤ (M₁ : ℝ) := le_trans hxδ1 hM₁lo
  have hM0 : (0 : ℝ) < (M₁ : ℝ) := by linarith
  have hM1 : 1 ≤ M₁ := by exact_mod_cast hM1r
  have hNx' : (N.natAbs : ℝ) ≤ x := le_trans hNx (by
      calc x ^ (3 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x)
  have hqx : (q : ℝ) ≤ x ^ 2 := by
    rw [hqeq, Nat.cast_mul]
    have hLx : (Real.log x) ^ A₀ ≤ x := by rwa [Real.exp_log hx0] at hLA
    calc (N.natAbs : ℝ) * (κ : ℝ) ≤ x * (Real.log x) ^ A₀ :=
          mul_le_mul hNx' hκL (Nat.cast_nonneg _) hx0.le
      _ ≤ x * x := mul_le_mul_of_nonneg_left hLx hx0.le
      _ = x ^ 2 := by ring
  have hτ : |w + t| ≤ 2 * x ^ (E - 2) := by
    have hE3 : E - 2 = (3 : ℝ) := by dsimp only [E]; norm_num
    rw [hE3, show x ^ (3 : ℝ) = x ^ 3 by exact_mod_cast Real.rpow_natCast x 3]
    calc |w + t| ≤ |w| + |t| := abs_add_le w t
      _ ≤ 2 * x ^ 3 := by linarith
  have hS : ∀ y : ℕ, M₁ ≤ y → y ≤ 2 * M₁ →
      ‖∑ n ∈ Finset.Icc 1 y, ξ (n : ZMod q) * (if n.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ n * (n : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I)‖
        ≤ 4 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1)) := by
    intro y hy1 hy2
    have hyr : x ^ δ ≤ (y : ℝ) := le_trans hM₁lo (by exact_mod_cast hy1)
    have hy1r : (1 : ℝ) ≤ (y : ℝ) := le_trans hxδ1 hyr
    have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
    have hyge1 : 1 ≤ y := by exact_mod_cast hy1r
    have hpow1 : (1 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Real.one_le_rpow hy1r (by norm_num)
    have hpowle : (y : ℝ) ^ ((1 : ℝ) / 16) ≤ (y : ℝ) := by
      calc (y : ℝ) ^ ((1 : ℝ) / 16) ≤ (y : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy1r (by norm_num)
        _ = (y : ℝ) := Real.rpow_one _
    have hT1 : 1 ≤ ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ := Nat.le_floor (by exact_mod_cast hpow1)
    have hTy : ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ ≤ y := by
      have h := Nat.floor_le_floor (R := ℝ) hpowle
      rwa [Nat.floor_natCast] at h
    have hTle : ((⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ : ℕ) : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16) :=
      Nat.floor_le (by linarith)
    have hb := hdec q 1 y ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ hyge1 hT1 hTy ξ
      (w + t) _ (hrk ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ y hZ8 hT1)
    have hm := uniform_main_le δ E eps C₁ hδ hE heps0 heps1 heps2 hC₁pos x hx1 q y
      ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ (w + t) hqx hτ hyr hTle
    have htl := KCS22.tail_le δ ζ K hδ hζ0 hζ1 hK x hx1 hL1 y ⌊Real.exp ((Real.log x) ^ ζ)⌋₊
      ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ rfl hZ8 rfl hyr
    have hyM : (y : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hy2
    have h1 : (y : ℝ) * (C₁ * (4 : ℝ) ^ eps * Real.exp (-(7 * δ / 64) * Real.log x)) ≤
        (y : ℝ) * (Real.log x) ^ (-(A₁ + 1)) :=
      mul_le_mul_of_nonneg_left hmainev hy0.le
    have h2 : (y : ℝ) * (K * (Real.log x) ^ 6 * (2 * Real.exp (-(δ / 16) * (Real.log x) ^ (1 - ζ))))
        ≤ (y : ℝ) * (Real.log x) ^ (-(A₁ + 1)) := mul_le_mul_of_nonneg_left htailev hy0.le
    have h3 : (y : ℝ) * (Real.log x) ^ (-(A₁ + 1)) ≤ 2 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1)) :=
      mul_le_mul_of_nonneg_right hyM hLpow0
    refine le_trans hb ?_
    linarith
  have hB : ∀ y, u < y → y ≤ v →
      ‖∑ m ∈ Finset.Ioc u y, ξ (m : ZMod q) * (if m.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ m * (m : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I)‖
        ≤ 8 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1)) := by
    intro y hy1 hy2
    have e1 : Finset.Icc 1 y = Finset.Ioc 0 y := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have e2 : Finset.Icc 1 u = Finset.Ioc 0 u := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hSy := hS y (by omega) (by omega)
    have hSu := hS u hu (by omega)
    rw [e1] at hSy
    rw [e2] at hSu
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le u) hy1.le] at hSy
    have hsub : ∀ P Q : ℂ, Q = (P + Q) - P := fun P Q => by ring
    rw [hsub (∑ m ∈ Finset.Ioc 0 u, ξ (m : ZMod q) * (if m.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ m * (m : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I))
      (∑ m ∈ Finset.Ioc u y, ξ (m : ZMod q) * (if m.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ m * (m : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I))]
    refine le_trans (norm_sub_le _ _) ?_
    linarith
  have hfpos : ∀ m : ℕ, u < m → 0 ≤ (M₁ : ℝ) ^ σ * (m : ℝ) ^ (-σ) := fun m _ =>
    mul_nonneg (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hfanti : ∀ m : ℕ, u < m →
      (M₁ : ℝ) ^ σ * ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤ (M₁ : ℝ) ^ σ * (m : ℝ) ^ (-σ) := by
    intro m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm0 hle (by linarith))
      (Real.rpow_nonneg hM0.le _)
  have hf1 : (M₁ : ℝ) ^ σ * ((u + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 := by
    have hle : (M₁ : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₁ ≤ u + 1)
    calc (M₁ : ℝ) ^ σ * ((u + 1 : ℕ) : ℝ) ^ (-σ) ≤ (M₁ : ℝ) ^ σ * (M₁ : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM0 hle (by linarith))
            (Real.rpow_nonneg hM0.le _)
      _ = 1 := by rw [← Real.rpow_add hM0, add_neg_cancel, Real.rpow_zero]
  have hB0 : 0 ≤ 8 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1)) := by positivity
  have hsum :
      (∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ Real.exp ((Real.log x) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ))
      = ∑ m ∈ Finset.Ioc u v, (((fun k : ℕ => (M₁ : ℝ) ^ σ * (k : ℝ) ^ (-σ)) m : ℝ) : ℂ) *
        (fun k : ℕ => ξ (k : ZMod q) * (if k.Coprime 1 then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
          GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ k * (k : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I)) m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hdrop : (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) = ξ (m : ZMod q) := by
      by_cases hcop : Nat.Coprime m N.natAbs
      · rw [if_pos hcop, one_mul]
      · rw [if_neg hcop, zero_mul, char_zero_of_not_coprime_mul hqeq ξ hcop]
    have hrew : (if m = 1 ∨ Real.exp ((Real.log x) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ) =
        (if m = 1 ∨ Real.exp ((Real.log x) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ) := by
      calc _ = (if m = 1 ∨ Real.exp ((Real.log x) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * ((if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q)) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ) := by ring
        _ = _ := by rw [hdrop]
    rw [hrew]
    exact KCS22.term_eq q ξ (Real.exp ((Real.log x) ^ ζ)) σ (w + t) (M₁ : ℝ) hz0 m hm1
  rw [hsum]
  have habel := KCS22.abel_bound
    (fun k : ℕ => ξ (k : ZMod q) * (if k.Coprime 1 then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
      GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ k * (k : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I))
    (fun k : ℕ => (M₁ : ℝ) ^ σ * (k : ℝ) ^ (-σ)) (8 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1))) u v hB0
    hfpos hfanti hB
  have h8L : 8 * (Real.log x) ^ (-(A₁ + 1)) ≤ (Real.log x) ^ (-A₁) := by
    have hsplit : (Real.log x) ^ (-(A₁ + 1)) = (Real.log x) ^ (-A₁) * (Real.log x)⁻¹ := by
      rw [show -(A₁ + 1) = -A₁ + (-1) by ring, Real.rpow_add hL0, Real.rpow_neg_one]
    rw [hsplit]
    have hinv : 8 * (Real.log x)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hL0]; exact hL8
    have hpow : 0 ≤ (Real.log x) ^ (-A₁) := Real.rpow_nonneg hL0.le _
    nlinarith
  calc ‖∑ m ∈ Finset.Ioc u v, _‖
      ≤ (M₁ : ℝ) ^ σ * ((u + 1 : ℕ) : ℝ) ^ (-σ) * (8 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1))) := habel
    _ ≤ 1 * (8 * (M₁ : ℝ) * (Real.log x) ^ (-(A₁ + 1))) := mul_le_mul_of_nonneg_right hf1 hB0
    _ = (M₁ : ℝ) * (8 * (Real.log x) ^ (-(A₁ + 1))) := by ring
    _ ≤ (M₁ : ℝ) * (Real.log x) ^ (-A₁) := mul_le_mul_of_nonneg_left h8L hM0.le

end KcLem126V2

theorem Conjectures.Goldbach.KcShiftLem126FirstCoefficientRegularV2 : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ (ζ A₀ δ A₁ : ℝ), 5 / 6 ≤ ζ → ζ < 1 → 0 < A₀ → 0 < δ → 0 < A₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let z := Real.exp (L ^ ζ);
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) → ¬ bad x ζ A₀ N.natAbs →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs * κ) →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) := by
  exact KcLem126V2.core
