import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

namespace KcTargetMplus

theorem abel_aux (a : ℕ → ℂ) (f : ℕ → ℝ) (B : ℝ) (u V : ℕ)
    (hanti : ∀ m, u < m → f (m + 1) ≤ f m)
    (hB : ∀ y, u < y → y ≤ V → ‖∑ m ∈ Finset.Ioc u y, a m‖ ≤ B) :
    ∀ v, u + 1 ≤ v → v ≤ V →
      ‖∑ m ∈ Finset.Ioc u v, ((f m : ℝ) : ℂ) * a m -
          ((f v : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m‖
        ≤ (f (u + 1) - f v) * B := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.sum_Ioc_succ_top (le_refl u), Finset.sum_Ioc_succ_top (le_refl u), Finset.Ioc_self,
      Finset.sum_empty, Finset.sum_empty, zero_add, zero_add, sub_self, sub_self, zero_mul, norm_zero]
  | succ v hv ih =>
    intro hV
    have ih' := ih (by omega)
    have huv : u ≤ v := by omega
    rw [Finset.sum_Ioc_succ_top huv, Finset.sum_Ioc_succ_top huv]
    have hA := hB v (by omega) (by omega)
    have hd : 0 ≤ f v - f (v + 1) := sub_nonneg.mpr (hanti v (by omega))
    have heq : (∑ m ∈ Finset.Ioc u v, ((f m : ℝ) : ℂ) * a m + ((f (v + 1) : ℝ) : ℂ) * a (v + 1)) -
        ((f (v + 1) : ℝ) : ℂ) * (∑ m ∈ Finset.Ioc u v, a m + a (v + 1)) =
        (∑ m ∈ Finset.Ioc u v, ((f m : ℝ) : ℂ) * a m - ((f v : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m) +
        ((f v - f (v + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m := by
      push_cast
      ring
    rw [heq]
    calc ‖(∑ m ∈ Finset.Ioc u v, ((f m : ℝ) : ℂ) * a m - ((f v : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m) +
          ((f v - f (v + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m‖
        ≤ ‖∑ m ∈ Finset.Ioc u v, ((f m : ℝ) : ℂ) * a m - ((f v : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m‖ +
          ‖((f v - f (v + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m‖ := norm_add_le _ _
      _ ≤ (f (u + 1) - f v) * B + (f v - f (v + 1)) * B := by
        refine add_le_add ih' ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left hA hd
      _ = (f (u + 1) - f (v + 1)) * B := by ring

theorem abel_bound (a : ℕ → ℂ) (f : ℕ → ℝ) (B : ℝ) (u V : ℕ) (hB0 : 0 ≤ B)
    (hf0 : ∀ m, u < m → 0 ≤ f m)
    (hanti : ∀ m, u < m → f (m + 1) ≤ f m)
    (hB : ∀ y, u < y → y ≤ V → ‖∑ m ∈ Finset.Ioc u y, a m‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc u V, ((f m : ℝ) : ℂ) * a m‖ ≤ f (u + 1) * B := by
  by_cases hV : u + 1 ≤ V
  · have h1 := abel_aux a f B u V hanti hB V hV le_rfl
    have h2 := hB V (by omega) le_rfl
    have hfV := hf0 V (by omega)
    have hsplit : ∑ m ∈ Finset.Ioc u V, ((f m : ℝ) : ℂ) * a m =
        (∑ m ∈ Finset.Ioc u V, ((f m : ℝ) : ℂ) * a m - ((f V : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u V, a m) +
          ((f V : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u V, a m := by ring
    rw [hsplit]
    calc ‖(∑ m ∈ Finset.Ioc u V, ((f m : ℝ) : ℂ) * a m - ((f V : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u V, a m) +
          ((f V : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u V, a m‖
        ≤ ‖∑ m ∈ Finset.Ioc u V, ((f m : ℝ) : ℂ) * a m - ((f V : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u V, a m‖ +
          ‖((f V : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u V, a m‖ := norm_add_le _ _
      _ ≤ (f (u + 1) - f V) * B + f V * B := by
        refine add_le_add h1 ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfV]
        exact mul_le_mul_of_nonneg_left h2 hfV
      _ = f (u + 1) * B := by ring
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact mul_nonneg (hf0 (u + 1) (by omega)) hB0

theorem eventually_bounds (δ ζ A₀ A₁ c₀ K : ℝ) (hδ : 0 < δ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      8 ≤ Real.exp (L ^ ζ) ∧
      L ^ A₀ ≤ Real.exp L ∧
      L ^ A₁ ≤ Real.exp L ∧
      4 ≤ Real.exp (δ * L) ∧
      c₀ * Real.exp (-(7 * δ / 64) * L) ≤ L ^ (-A₁) / 16 ∧
      K * L ^ 6 * (4 * Real.exp (-(δ / 16) * L ^ (1 - ζ))) ≤ L ^ (-A₁) / 16 := by
  have h1ζ : 0 < 1 - ζ := by linarith
  have h1 : ∀ᶠ L in Filter.atTop, (7 : ℝ) ≤ L ^ ζ :=
    (tendsto_rpow_atTop hζ0).eventually_ge_atTop 7
  have h2 : ∀ᶠ L in Filter.atTop, L ^ A₁ * Real.exp (-(7 * δ / 64) * L) ≤ 1 / (16 * c₀) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A₁ (7 * δ / 64) (by positivity)).eventually
      (ge_mem_nhds (by positivity))
  have h3 : ∀ᶠ L in Filter.atTop,
      (L ^ (1 - ζ)) ^ ((6 + A₁) / (1 - ζ)) * Real.exp (-(δ / 16) * L ^ (1 - ζ)) ≤ 1 / (64 * K) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6 + A₁) / (1 - ζ)) (δ / 16)
      (by positivity)).comp (tendsto_rpow_atTop h1ζ)).eventually (ge_mem_nhds (by positivity))
  have h4 : ∀ᶠ L in Filter.atTop, L ^ A₀ * Real.exp (-(1 : ℝ) * L) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A₀ 1 one_pos).eventually (ge_mem_nhds one_pos)
  have h5 : ∀ᶠ L in Filter.atTop, L ^ A₁ * Real.exp (-(1 : ℝ) * L) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A₁ 1 one_pos).eventually (ge_mem_nhds one_pos)
  have h6 : ∀ᶠ L in Filter.atTop, 3 / δ ≤ L := Filter.eventually_ge_atTop (3 / δ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((h1.and h2).and (h3.and h4)).and ((h5.and h6).and (Filter.eventually_ge_atTop (1 : ℝ))))
  refine ⟨max N 1, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩, ⟨e5, e6⟩, e7⟩ := hN L (le_trans (le_max_left _ _) hL)
  have hL0 : 0 < L := by linarith
  have hd : 0 < L ^ A₁ := Real.rpow_pos_of_pos hL0 A₁
  have hneg : L ^ (-A₁) = 1 / L ^ A₁ := by rw [Real.rpow_neg hL0.le A₁, one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (L ^ ζ)
    linarith
  · have hexp : Real.exp (-(1 : ℝ) * L) = (Real.exp L)⁻¹ := by rw [neg_one_mul, Real.exp_neg]
    rw [hexp] at e4
    have hpos := Real.exp_pos L
    calc L ^ A₀ = L ^ A₀ * (Real.exp L)⁻¹ * Real.exp L := by field_simp
      _ ≤ 1 * Real.exp L := mul_le_mul_of_nonneg_right e4 hpos.le
      _ = Real.exp L := one_mul _
  · have hexp : Real.exp (-(1 : ℝ) * L) = (Real.exp L)⁻¹ := by rw [neg_one_mul, Real.exp_neg]
    rw [hexp] at e5
    have hpos := Real.exp_pos L
    calc L ^ A₁ = L ^ A₁ * (Real.exp L)⁻¹ * Real.exp L := by field_simp
      _ ≤ 1 * Real.exp L := mul_le_mul_of_nonneg_right e5 hpos.le
      _ = Real.exp L := one_mul _
  · have h3le : 3 ≤ δ * L := by
      have := mul_le_mul_of_nonneg_left e6 hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    have := Real.add_one_le_exp (δ * L)
    linarith
  · rw [hneg, div_div, le_div_iff₀ (by positivity : 0 < L ^ A₁ * 16)]
    calc c₀ * Real.exp (-(7 * δ / 64) * L) * (L ^ A₁ * 16)
        = (16 * c₀) * (L ^ A₁ * Real.exp (-(7 * δ / 64) * L)) := by ring
      _ ≤ (16 * c₀) * (1 / (16 * c₀)) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 1 := by field_simp
  · have hyt : (L ^ (1 - ζ)) ^ ((6 + A₁) / (1 - ζ)) = L ^ 6 * L ^ A₁ := by
      rw [← Real.rpow_mul hL0.le, show (1 - ζ) * ((6 + A₁) / (1 - ζ)) = (6 : ℝ) + A₁ by field_simp,
        Real.rpow_add hL0]
      congr 1
      exact_mod_cast Real.rpow_natCast L 6
    rw [hneg, div_div, le_div_iff₀ (by positivity : 0 < L ^ A₁ * 16)]
    calc K * L ^ 6 * (4 * Real.exp (-(δ / 16) * L ^ (1 - ζ))) * (L ^ A₁ * 16)
        = (64 * K) * ((L ^ (1 - ζ)) ^ ((6 + A₁) / (1 - ζ)) * Real.exp (-(δ / 16) * L ^ (1 - ζ))) := by
          rw [hyt]
          ring
      _ ≤ (64 * K) * (1 / (64 * K)) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = 1 := by field_simp

theorem main_le (δ P eps C₀ : ℝ) (hδ : 0 < δ) (hP : 1 ≤ P) (heps0 : 0 < eps)
    (heps1 : eps ≤ δ / (16 * P)) (heps2 : eps ≤ 1 / 64) (hC₀ : 0 < C₀)
    (N q y T : ℕ) (τ : ℝ) (hN : 3 ≤ N) (hNδ : 4 ≤ (N : ℝ) ^ δ)
    (hq : (q : ℝ) * (N : ℝ) * (2 + |τ|) ≤ 4 * (N : ℝ) ^ P)
    (hy : (N : ℝ) ^ δ / 2 ≤ (y : ℝ)) (hT : (T : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16)) :
    C₀ * ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) *
        (y : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + eps) ≤
      (y : ℝ) * (16 * C₀ * Real.exp (-(7 * δ / 64) * Real.log (N : ℝ))) := by
  have hq0 : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
    unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq0]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hNδpos : (0 : ℝ) < (N : ℝ) ^ δ := by positivity
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by linarith
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by linarith
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have h2y : (N : ℝ) ^ δ ≤ 2 * (y : ℝ) := by linarith
  have hPeps : P * eps ≤ δ / 16 := by
    have hP0 : 0 < P := by linarith
    have h1 := mul_le_mul_of_nonneg_left heps1 hP0.le
    have h2 : P * (δ / (16 * P)) = δ / 16 := by field_simp [hP0.ne']
    linarith
  have hNP : ((N : ℝ) ^ P) ^ eps ≤ 2 * (y : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ((N : ℝ) ^ P) ^ eps = (N : ℝ) ^ (P * eps) := (Real.rpow_mul hN0.le P eps).symm
      _ ≤ (N : ℝ) ^ (δ / 16) := Real.rpow_le_rpow_of_exponent_le hN1 hPeps
      _ = ((N : ℝ) ^ δ) ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ (2 * (y : ℝ)) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow hNδpos.le h2y (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) := Real.mul_rpow (by norm_num) hy0.le
      _ ≤ 2 * (y : ℝ) ^ ((1 : ℝ) / 16) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy0.le _)
          calc (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h4e : (4 : ℝ) ^ eps ≤ 4 := by
    calc (4 : ℝ) ^ eps ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one 4
  have hXe : ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps ≤ 8 * (y : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps
        ≤ (4 * (N : ℝ) ^ P) ^ eps := Real.rpow_le_rpow (by positivity) hq heps0.le
      _ = (4 : ℝ) ^ eps * ((N : ℝ) ^ P) ^ eps := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 4 * (2 * (y : ℝ) ^ ((1 : ℝ) / 16)) :=
          mul_le_mul h4e hNP (by positivity) (by norm_num)
      _ = 8 * (y : ℝ) ^ ((1 : ℝ) / 16) := by ring
  have hye : (y : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hUexp : (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)
      = (y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64) := by
    calc (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)
        = (y : ℝ) ^ ((1 : ℝ) / 16 + (1 : ℝ) / 16 + ((3 : ℝ) / 4 + 1 / 64)) := by
          rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
      _ = (y : ℝ) ^ ((1 : ℝ) + (-(7 : ℝ) / 64)) := by norm_num
      _ = (y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64) := by rw [Real.rpow_add hy0, Real.rpow_one]
  have hUneg : (y : ℝ) ^ (-(7 : ℝ) / 64) ≤ 2 * Real.exp (-(7 * δ / 64) * Real.log (N : ℝ)) := by
    have h2pos : (0 : ℝ) < (N : ℝ) ^ δ / 2 := by positivity
    calc (y : ℝ) ^ (-(7 : ℝ) / 64) ≤ ((N : ℝ) ^ δ / 2) ^ (-(7 : ℝ) / 64) :=
          Real.rpow_le_rpow_of_nonpos h2pos hy (by norm_num)
      _ = ((N : ℝ) ^ δ) ^ (-(7 : ℝ) / 64) / (2 : ℝ) ^ (-(7 : ℝ) / 64) :=
          Real.div_rpow hNδpos.le (by norm_num) _
      _ = (2 : ℝ) ^ ((7 : ℝ) / 64) * ((N : ℝ) ^ δ) ^ (-(7 : ℝ) / 64) := by
          have h2neg : (2 : ℝ) ^ (-(7 : ℝ) / 64) = ((2 : ℝ) ^ ((7 : ℝ) / 64))⁻¹ := by
            rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
          rw [h2neg, div_inv_eq_mul, mul_comm]
      _ ≤ 2 * ((N : ℝ) ^ δ) ^ (-(7 : ℝ) / 64) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNδpos.le _)
          calc (2 : ℝ) ^ ((7 : ℝ) / 64) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
      _ = 2 * Real.exp (-(7 * δ / 64) * Real.log (N : ℝ)) := by
          rw [← Real.rpow_mul hN0.le, Real.rpow_def_of_pos hN0]
          congr 2; ring
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hy34 : 0 ≤ (y : ℝ) ^ ((3 : ℝ) / 4 + eps) := Real.rpow_nonneg hy0.le _
  have hstep1 : C₀ * ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ C₀ * (8 * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) := by
    have ha : C₀ * ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps ≤ C₀ * (8 * (y : ℝ) ^ ((1 : ℝ) / 16)) :=
      mul_le_mul_of_nonneg_left hXe hC₀.le
    have hb : C₀ * ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) ≤
        C₀ * (8 * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) :=
      mul_le_mul ha hT hT0 (by positivity)
    exact mul_le_mul hb hye hy34 (by positivity)
  calc C₀ * ((q : ℝ) * (N : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ C₀ * (8 * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) := hstep1
    _ = 8 * C₀ * ((y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)) := by ring
    _ = 8 * C₀ * ((y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64)) := by rw [hUexp]
    _ ≤ 8 * C₀ * ((y : ℝ) * (2 * Real.exp (-(7 * δ / 64) * Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUneg hy0.le) (by positivity)
    _ = (y : ℝ) * (16 * C₀ * Real.exp (-(7 * δ / 64) * Real.log (N : ℝ))) := by ring

theorem tail_le (δ ζ K : ℝ) (_hδ : 0 < δ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hK : 0 < K)
    (N : ℕ) (hN : 3 ≤ N) (hL : 1 ≤ Real.log (N : ℝ)) (hNδ : 4 ≤ (N : ℝ) ^ δ)
    (y Zeff T : ℕ) (hZ8 : 8 ≤ Zeff) (hZle : (Zeff : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ))
    (hT : T = ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊) (hy : (N : ℝ) ^ δ / 2 ≤ (y : ℝ)) :
    (y : ℝ) * (K * (Real.log (Zeff : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ)))) ≤
      (y : ℝ) * (K * (Real.log (N : ℝ)) ^ 6 * (4 * Real.exp (-(δ / 16) * (Real.log (N : ℝ)) ^ (1 - ζ)))) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hZ8r : (8 : ℝ) ≤ (Zeff : ℝ) := by exact_mod_cast hZ8
  have hZpos : (0 : ℝ) < (Zeff : ℝ) := by linarith
  have hlogZpos : 0 < Real.log (Zeff : ℝ) := Real.log_pos (by linarith)
  have hlogZle : Real.log (Zeff : ℝ) ≤ L ^ ζ :=
    calc Real.log (Zeff : ℝ) ≤ Real.log (Real.exp (L ^ ζ)) := Real.log_le_log hZpos hZle
      _ = L ^ ζ := Real.log_exp _
  have hMleL : L ^ ζ ≤ L :=
    calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hζ1.le
      _ = L := Real.rpow_one _
  have hpow : (Real.log (Zeff : ℝ)) ^ 6 ≤ L ^ 6 :=
    pow_le_pow_left₀ hlogZpos.le (hlogZle.trans hMleL) 6
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by linarith
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by linarith
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlogy : δ * L - Real.log 2 ≤ Real.log (y : ℝ) := by
    have h1 : Real.log ((N : ℝ) ^ δ / 2) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by positivity) hy
    rw [Real.log_div (Real.rpow_pos_of_pos hN0 δ).ne' (by norm_num), Real.log_rpow hN0] at h1
    linarith
  have hy16 : (1 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Real.one_le_rpow hy1 (by norm_num)
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact Nat.le_floor (by simpa using hy16)
  have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hTlt : (y : ℝ) ^ ((1 : ℝ) / 16) < (T : ℝ) + 1 := by
    rw [hT]
    exact Nat.lt_floor_add_one _
  have h2T : (y : ℝ) ^ ((1 : ℝ) / 16) < 2 * (T : ℝ) := by linarith
  have hlogT : δ * L / 16 - 2 * Real.log 2 ≤ Real.log (T : ℝ) := by
    have h1 : Real.log ((y : ℝ) ^ ((1 : ℝ) / 16)) ≤ Real.log (2 * (T : ℝ)) :=
      Real.log_le_log (Real.rpow_pos_of_pos hypos _) h2T.le
    rw [Real.log_rpow hypos, Real.log_mul (by norm_num) hTpos.ne'] at h1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1r
  have hMN : L ^ ζ * L ^ (1 - ζ) = L := by
    rw [← Real.rpow_add hL0, show ζ + (1 - ζ) = 1 by ring, Real.rpow_one]
  have hM1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL hζ0.le
  have hMpos : 0 < L ^ ζ := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : δ * L ^ (1 - ζ) / 16 - 2 * Real.log 2 ≤ Real.log (T : ℝ) / Real.log (Zeff : ℝ) :=
    calc δ * L ^ (1 - ζ) / 16 - 2 * Real.log 2
        ≤ δ * L ^ (1 - ζ) / 16 - (2 * Real.log 2) / L ^ ζ := by
          have h3 : (2 * Real.log 2) / L ^ ζ ≤ 2 * Real.log 2 :=
            div_le_self (by linarith) hM1
          linarith
      _ = (δ * (L ^ ζ * L ^ (1 - ζ)) / 16 - 2 * Real.log 2) / L ^ ζ := by field_simp
      _ = (δ * L / 16 - 2 * Real.log 2) / L ^ ζ := by rw [hMN]
      _ ≤ Real.log (T : ℝ) / L ^ ζ := div_le_div_of_nonneg_right hlogT hMpos.le
      _ ≤ Real.log (T : ℝ) / Real.log (Zeff : ℝ) :=
          div_le_div_of_nonneg_left hlogT0 hlogZpos hlogZle
  have hexpo : Real.log (T : ℝ) * (-(1 / Real.log (Zeff : ℝ))) ≤
      Real.log 4 + (-(δ / 16) * L ^ (1 - ζ)) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    calc Real.log (T : ℝ) * (-(1 / Real.log (Zeff : ℝ)))
        = -(Real.log (T : ℝ) / Real.log (Zeff : ℝ)) := by ring
      _ ≤ -(δ * L ^ (1 - ζ) / 16 - 2 * Real.log 2) := neg_le_neg key
      _ = Real.log 4 + (-(δ / 16) * L ^ (1 - ζ)) := by rw [hlog4]; ring
  have hTbound : (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ))) ≤ 4 * Real.exp (-(δ / 16) * L ^ (1 - ζ)) :=
    calc (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ)))
        = Real.exp (Real.log (T : ℝ) * (-(1 / Real.log (Zeff : ℝ)))) := Real.rpow_def_of_pos hTpos _
      _ ≤ Real.exp (Real.log 4 + (-(δ / 16) * L ^ (1 - ζ))) := Real.exp_le_exp.mpr hexpo
      _ = 4 * Real.exp (-(δ / 16) * L ^ (1 - ζ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hmain : (Real.log (Zeff : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ))) ≤
      L ^ 6 * (4 * Real.exp (-(δ / 16) * L ^ (1 - ζ))) :=
    mul_le_mul hpow hTbound (Real.rpow_nonneg hTpos.le _) (pow_nonneg hL0.le 6)
  have hUK : 0 ≤ (y : ℝ) * K := mul_nonneg hypos.le hK.le
  calc (y : ℝ) * (K * (Real.log (Zeff : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ))))
      = (y : ℝ) * K * ((Real.log (Zeff : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ)))) := by ring
    _ ≤ (y : ℝ) * K * (L ^ 6 * (4 * Real.exp (-(δ / 16) * L ^ (1 - ζ)))) :=
        mul_le_mul_of_nonneg_left hmain hUK
    _ = (y : ℝ) * (K * L ^ 6 * (4 * Real.exp (-(δ / 16) * L ^ (1 - ζ)))) := by ring

theorem core (δ C₀ A₀ A₁ ζ : ℝ) (hδ : 0 < δ) (hC₀ : 0 < C₀) (_hA₀ : 0 < A₀) (_hA₁ : 0 < A₁)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ);
      ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (L ^ ζ) →
        ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
          ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
            ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ C₀ → 0 ≤ σ → σ ≤ 1 →
              ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
                ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
                  ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
                    ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                        ∀ p ∈ m.primeFactors, Z < (p : ℝ)),
                      (((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ)) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                        (χ (m : ZMod (N * κ))) *
                        ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤
                      M₁ * L ^ (-A₁) := by
  let P : ℝ := 3 + max C₀ 1
  have hP1 : 1 ≤ P := by
    have : 1 ≤ max C₀ 1 := le_max_right _ _
    dsimp [P]; linarith
  have hPpos : 0 < P := by linarith
  let eps : ℝ := min (δ / (16 * P)) (1 / 64)
  have heps0 : 0 < eps := lt_min (by positivity) (by norm_num)
  have heps1 : eps ≤ δ / (16 * P) := min_le_left _ _
  have heps2 : eps ≤ 1 / 64 := min_le_right _ _
  obtain ⟨C₁, hC₁, hdec⟩ := ChowlaMajorArcRM.cm_qdp (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps0
  obtain ⟨K, hK, hrk⟩ := ChowlaMajorArcRM.cm_rankin
  have hC₁pos : 0 < C₁ := by linarith
  obtain ⟨L₀, hL₀1, hev⟩ := eventually_bounds δ ζ A₀ A₁ (16 * C₁) K hδ hζ0 hζ1 (by positivity) hK
  refine ⟨max 3 (Nat.ceil (Real.exp L₀)), le_max_left _ _, ?_⟩
  intro N hN L Z hZ2 hZhi M₁ hM₁lo hM₁hi u₁ v₁ hu₁ hv₁ hu₁v₁ v σ hv hσ0 hσ1 κ hκ1 hκA hNk χ t ht u w huw hu hw
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNexp : Real.exp L₀ ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp L₀) ≤ N := le_trans (le_max_right _ _) hN
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hLge : L₀ ≤ L := by
    change L₀ ≤ Real.log (N : ℝ)
    rw [Real.le_log_iff_exp_le hNpos]
    exact hNexp
  obtain ⟨hz8, hLA₀, hLA₁, hNδ4, hmainev, htailev⟩ := hev L hLge
  have hL1 : 1 ≤ L := le_trans hL₀1 hLge
  have hL0 : 0 < L := by linarith
  have hLpow0 : 0 ≤ L ^ (-A₁) := Real.rpow_nonneg hL0.le _
  have hNδ4' : 4 ≤ (N : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos hNpos, mul_comm]
    exact hNδ4
  have hM₁4 : 4 ≤ M₁ := le_trans hNδ4' hM₁lo
  have hM₁pos : 0 < M₁ := by linarith
  have hqH : ((N * κ : ℕ) : ℝ) * (N : ℝ) * (2 + |v + t|) ≤ 4 * (N : ℝ) ^ P := by
    have hκN : (κ : ℝ) ≤ (N : ℝ) := by
      have h1 : L ^ A₀ ≤ (N : ℝ) := by
        calc L ^ A₀ ≤ Real.exp L := hLA₀
          _ = (N : ℝ) := Real.exp_log hNpos
      exact le_trans hκA h1
    have htN : |t| ≤ (N : ℝ) := by
      have h1 : L ^ A₁ ≤ (N : ℝ) := by
        calc L ^ A₁ ≤ Real.exp L := hLA₁
          _ = (N : ℝ) := Real.exp_log hNpos
      exact le_trans ht h1
    have hNC : (N : ℝ) ^ C₀ ≤ (N : ℝ) ^ (max C₀ 1) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
    have hN1m : (N : ℝ) ≤ (N : ℝ) ^ (max C₀ 1) := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ (max C₀ 1) := Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)
    have h1m : (1 : ℝ) ≤ (N : ℝ) ^ (max C₀ 1) := le_trans hN1 hN1m
    have htau : 2 + |v + t| ≤ 4 * (N : ℝ) ^ (max C₀ 1) := by
      have hab : |v + t| ≤ |v| + |t| := abs_add_le v t
      linarith
    have hN3_eq : (N : ℝ) * (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (max C₀ 1) = (N : ℝ) ^ P := by
      dsimp [P]
      rw [Real.rpow_add hNpos]
      have : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) * (N : ℝ) * (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this]
    have hNk_le : ((N * κ : ℕ) : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by
      push_cast
      have h1 : (N : ℝ) * (κ : ℝ) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hκN hNpos.le
      exact mul_le_mul_of_nonneg_right h1 hNpos.le
    calc ((N * κ : ℕ) : ℝ) * (N : ℝ) * (2 + |v + t|)
        ≤ ((N : ℝ) * (N : ℝ) * (N : ℝ)) * (4 * (N : ℝ) ^ (max C₀ 1)) :=
          mul_le_mul hNk_le htau (by positivity) (by positivity)
      _ = 4 * ((N : ℝ) * (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (max C₀ 1)) := by ring
      _ = 4 * (N : ℝ) ^ P := by rw [hN3_eq]
  set Znat := ⌊Z⌋₊ with hZnat
  set Zeff := max 8 Znat with hZeff
  have hZ8 : 8 ≤ Zeff := le_max_left _ _
  have hZnat_le : Znat ≤ Zeff := le_max_right _ _
  have hZeff_le : (Zeff : ℝ) ≤ Real.exp (L ^ ζ) := by
    have h1 : (Znat : ℝ) ≤ Z := Nat.floor_le (by linarith)
    have h2 : (Znat : ℝ) ≤ Real.exp (L ^ ζ) := le_trans h1 hZhi
    rw [hZeff, Nat.cast_max]
    exact max_le (by exact_mod_cast hz8) h2
  have hS : ∀ y : ℕ, M₁ / 2 ≤ (y : ℝ) → (y : ℝ) ≤ 2 * M₁ →
      ‖∑ m ∈ Finset.Icc 1 y, χ (m : ZMod (N * κ)) * (if m.Coprime N then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Znat m *
        (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)‖ ≤ M₁ * L ^ (-A₁) / 4 := by
    intro y hy1 hy2
    have hyr : (N : ℝ) ^ δ / 2 ≤ (y : ℝ) := le_trans (by linarith) hy1
    have hy2r : (2 : ℝ) ≤ (y : ℝ) := by linarith
    have hy1r : (1 : ℝ) ≤ (y : ℝ) := by linarith
    have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
    have hyge1 : 1 ≤ y := by exact_mod_cast hy1r
    have hpow1 : (1 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Real.one_le_rpow hy1r (by norm_num)
    have hpowle : (y : ℝ) ^ ((1 : ℝ) / 16) ≤ (y : ℝ) := by
      calc (y : ℝ) ^ ((1 : ℝ) / 16) ≤ (y : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy1r (by norm_num)
        _ = (y : ℝ) := Real.rpow_one _
    set T := ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ with hTdef
    have hT1 : 1 ≤ T := Nat.le_floor (by exact_mod_cast hpow1)
    have hTy : T ≤ y := by
      have h := Nat.floor_le_floor (R := ℝ) hpowle
      rwa [Nat.floor_natCast] at h
    have hTle : (T : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Nat.floor_le (by positivity)
    have hsub_q3i : (Finset.Ioc T y).filter (GoldbachQuasiRh.q3i Znat) ⊆
        (Finset.Ioc T y).filter (GoldbachQuasiRh.q3i Zeff) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1, fun p hp => le_trans (ha.2.2 p hp) hZnat_le⟩
    have hR : (∑ a ∈ (Finset.Ioc T y).filter (GoldbachQuasiRh.q3i Znat), (1 / (a : ℝ))) ≤
        K * (Real.log (Zeff : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Zeff : ℝ))) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_q3i (fun a _ _ => by positivity)) ?_
      exact hrk Zeff T y hZ8 hT1
    have hb := hdec (N * κ) N y Znat T hyge1 hT1 hTy χ (v + t) _ hR
    have hm := main_le δ P eps C₁ hδ hP1 heps0 heps1 heps2 hC₁pos N (N * κ) y T (v + t)
      hN3 hNδ4' hqH hyr hTle
    have htl := tail_le δ ζ K hδ hζ0 hζ1 hK N hN3 hL1 hNδ4' y Zeff T hZ8 hZeff_le rfl hyr
    have h1 : (y : ℝ) * (16 * C₁ * Real.exp (-(7 * δ / 64) * L)) ≤ (y : ℝ) * (L ^ (-A₁) / 16) :=
      mul_le_mul_of_nonneg_left hmainev hy0.le
    have h2 : (y : ℝ) * (K * L ^ 6 * (4 * Real.exp (-(δ / 16) * L ^ (1 - ζ)))) ≤
        (y : ℝ) * (L ^ (-A₁) / 16) :=
      mul_le_mul_of_nonneg_left htailev hy0.le
    have h3 : (y : ℝ) * (L ^ (-A₁) / 8) ≤ M₁ * L ^ (-A₁) / 4 := by
      have := mul_le_mul_of_nonneg_right hy2 (show 0 ≤ L ^ (-A₁) / 8 by positivity)
      linarith
    refine le_trans hb ?_
    linarith
  set a := max u u₁
  set b := min w v₁
  by_cases hab : a ≤ b
  · have haM : M₁ < (a : ℝ) := by
      have : u ≤ a := le_max_left _ _
      exact lt_of_lt_of_le hu (by exact_mod_cast this)
    have hbM : (b : ℝ) ≤ 2 * M₁ := by
      have : b ≤ w := min_le_left _ _
      exact le_trans (by exact_mod_cast this) hw
    have ha4 : 4 < a := by
      have : (4 : ℝ) < (a : ℝ) := lt_of_le_of_lt hM₁4 haM
      exact_mod_cast this
    have ha1 : 1 ≤ a := by omega
    set a' := a - 1
    have ha'lo : M₁ / 2 ≤ (a' : ℝ) := by
      have ha'r : (a' : ℝ) = (a : ℝ) - 1 := by
        dsimp [a']; rw [Nat.cast_sub ha1, Nat.cast_one]
      linarith
    have ha'hi : (a' : ℝ) ≤ 2 * M₁ := by
      have : a' ≤ b := by omega
      exact le_trans (by exact_mod_cast this) hbM
    have hB : ∀ y, a' < y → y ≤ b →
        ‖∑ m ∈ Finset.Ioc a' y, χ (m : ZMod (N * κ)) * (if m.Coprime N then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Znat m *
          (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)‖ ≤ M₁ * L ^ (-A₁) := by
      intro y hy1 hy2
      have hylo : M₁ / 2 ≤ (y : ℝ) := le_trans ha'lo (by exact_mod_cast hy1.le)
      have hyhi : (y : ℝ) ≤ 2 * M₁ := le_trans (by exact_mod_cast hy2) hbM
      have hSy := hS y hylo hyhi
      have hSa := hS a' ha'lo ha'hi
      have e1 : Finset.Icc 1 y = Finset.Ioc 0 y := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have e2 : Finset.Icc 1 a' = Finset.Ioc 0 a' := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [e1] at hSy
      rw [e2] at hSa
      rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a') hy1.le] at hSy
      have hsub : ∀ X Y : ℂ, Y = (X + Y) - X := fun X Y => by ring
      rw [hsub (∑ m ∈ Finset.Ioc 0 a', χ (m : ZMod (N * κ)) * (if m.Coprime N then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Znat m *
          (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I))
        (∑ m ∈ Finset.Ioc a' y, χ (m : ZMod (N * κ)) * (if m.Coprime N then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Znat m *
          (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I))]
      refine le_trans (norm_sub_le _ _) ?_
      have hnn : 0 ≤ M₁ * L ^ (-A₁) := by positivity
      linarith
    have hsum_eq :
        (∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, Z < (p : ℝ)),
          (((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ)) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
            (χ (m : ZMod (N * κ))) *
            ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))) =
        ∑ m ∈ Finset.Ioc a' b,
          (((M₁ ^ σ * (m : ℝ) ^ (-σ) : ℝ) : ℂ)) *
            (χ (m : ZMod (N * κ)) * (if m.Coprime N then (1 : ℂ) else 0) *
              ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Znat m *
              (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)) := by
      have hfilt : (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, Z < (p : ℝ)) =
          (Finset.Ioc a' b).filter (fun m : ℕ => Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, Z < (p : ℝ)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        dsimp [a', a, b]
        constructor
        · rintro ⟨⟨hm1, hm2⟩, hm3, hm4, hc, hr⟩
          exact ⟨⟨by omega, by omega⟩, hc, hr⟩
        · rintro ⟨⟨hm1, hm2⟩, hc, hr⟩
          exact ⟨⟨by omega, by omega⟩, by omega, by omega, hc, hr⟩
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmpos : 0 < m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
      have hZiff : (∀ p ∈ m.primeFactors, Z < (p : ℝ)) ↔ (∀ p ∈ m.primeFactors, Znat < p) := by
        refine forall₂_congr fun p _ => ?_
        rw [hZnat, Nat.floor_lt (by linarith : 0 ≤ Z)]
      have hcpM : ((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ) = (((M₁ ^ σ : ℝ)) : ℂ) :=
        (Complex.ofReal_cpow hM₁pos.le σ).symm
      have hcpm : (m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.cpow_add _ _ hmC, show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow (Nat.cast_nonneg m) (-σ)]
      unfold GoldbachQuasiRh.q25
      by_cases hc : m.Coprime N
      · by_cases hr : ∀ p ∈ m.primeFactors, Z < (p : ℝ)
        · rw [ite_eq_left ⟨hc, hr⟩, ite_eq_left hc, ite_eq_left (hZiff.mp hr), hcpM, hcpm]
          push_cast; ring
        · rw [ite_eq_right (fun h => hr h.2), ite_eq_left hc, ite_eq_right (fun h => hr (hZiff.mpr h))]
          simp
      · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc]
        simp
    rw [hsum_eq]
    have habel := abel_bound
      (fun m => χ (m : ZMod (N * κ)) * (if m.Coprime N then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Znat m *
        (m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I))
      (fun m => M₁ ^ σ * (m : ℝ) ^ (-σ)) (M₁ * L ^ (-A₁)) a' b (by positivity)
      (fun m _ => mul_nonneg (Real.rpow_nonneg hM₁pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (fun m hm => by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm0 hle (by linarith))
          (Real.rpow_nonneg hM₁pos.le _))
      hB
    refine le_trans habel ?_
    have ha'succ : a' + 1 = a := by dsimp [a']; omega
    rw [ha'succ]
    have hf1 : M₁ ^ σ * (a : ℝ) ^ (-σ) ≤ 1 := by
      calc M₁ ^ σ * (a : ℝ) ^ (-σ) ≤ M₁ ^ σ * M₁ ^ (-σ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM₁pos haM.le (by linarith))
              (Real.rpow_nonneg hM₁pos.le _)
        _ = 1 := by rw [← Real.rpow_add hM₁pos, add_neg_cancel, Real.rpow_zero]
    calc M₁ ^ σ * (a : ℝ) ^ (-σ) * (M₁ * L ^ (-A₁))
        ≤ 1 * (M₁ * L ^ (-A₁)) := mul_le_mul_of_nonneg_right hf1 (by positivity)
      _ = M₁ * L ^ (-A₁) := one_mul _
  · have hempty : (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
        ∀ p ∈ m.primeFactors, Z < (p : ℝ)) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      dsimp [a, b] at hab
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

end KcTargetMplus

theorem Conjectures.Goldbach.KcTargetLem136MplusGoodTargets : (∀ (ε B A₀ A₁ Υ K δ A' G₀ ζ : ℝ), 0 < ε → ε < 1 → 2 ≤ B → 0 < A₀ → 0 < A₁ → 0 < Υ → 1 ≤ K →
  0 < δ → δ ≤ 1 → 0 < A' → 0 < G₀ → max A' G₀ + 2 ≤ K → (5 : ℝ) / 6 ≤ ζ → ζ < 1 →
  ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 3 ≤ X →
    let ℓ := Real.log X;
    let Kc := Nat.ceil (ℓ ^ K);
    let Υ' := 8 * (K + 1) / ε;
    ∀ (N : ℕ), X ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
      let L := Real.log (N : ℝ);
      let z := Real.exp (L ^ ζ);
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (ℓ + 1) ^ A₀ → q ∣ N * κ →
          ¬ ((ℓ ^ Υ < (q : ℝ) ∧
              ∃ n₁ n₂ : ℕ, n₁ ≤ n₂ ∧ n₂ < 2 * n₁ ∧ (1 / 4 : ℝ) * ℓ ^ B ≤ (n₁ : ℝ) ∧
                (n₂ : ℝ) ≤ 2 * (ℓ + 1) ^ (2 * B) ∧
                (1 / 2 : ℝ) * (n₁ : ℝ) * (ℓ + 1) ^ (-A₁ - 1) <
                  ‖∑ p ∈ (Finset.Icc n₁ n₂).filter (fun p : ℕ => p.Prime), χ (p : ZMod q)‖) ∨
            (ℓ ^ Υ' < (q : ℝ) ∧
              ∃ (i : ℤ) (k₁ k₂ : ℕ) (j : ℤ),
                (1 / 2 : ℝ) * Real.exp (ℓ ^ ((4 : ℝ) / 5)) < (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ 4 * X ∧
                k₁ < k₂ ∧ k₂ ≤ Kc ∧ |(j : ℝ)| ≤ ℓ ^ (2 * K + 1) + 1 ∧
                (2 : ℝ) ^ i * ℓ ^ (-K) <
                  ‖∑ p ∈ (Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧
                      (2 : ℝ) ^ i * (1 + (k₁ : ℝ) / (Kc : ℝ)) < (p : ℝ) ∧
                      (p : ℝ) ≤ (2 : ℝ) ^ i * (1 + (k₂ : ℝ) / (Kc : ℝ))),
                    χ (p : ZMod q) *
                      (p : ℂ) ^ ((((j : ℝ) * ℓ ^ (-K - 1) : ℝ) : ℂ) * Complex.I)‖))) →
      ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
        ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
          ∀ v σ : ℝ, |v| ≤ L ^ G₀ → 0 ≤ σ → σ ≤ 1 →
            ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
              ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
                ∀ t : ℝ, |t| ≤ L ^ A' → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
                  ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                      ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                    (((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ)) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                      (χ (m : ZMod (N * κ))) *
                      ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A')) := by
  intro _ _ A₀ _ _ _ δ A' G₀ ζ _ _ _ hA₀ _ _ _ hδ _ hA' hG₀ _ hζ56 hζ1
  obtain ⟨N₀, _, hcore⟩ := KcTargetMplus.core δ 1 A₀ A' ζ hδ one_pos hA₀ hA' (by linarith) hζ1
  have hG : ∀ᶠ L in Filter.atTop, L ^ G₀ * Real.exp (-(1 : ℝ) * L) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero G₀ 1 one_pos).eventually (ge_mem_nhds one_pos)
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 hG
  refine ⟨max (max (N₀ : ℝ) 3) (Real.exp L₁), fun X hX _ N hXN _ _ M₁ hM₁lo hM₁hi u₁ v₁ hu₁ hv₁ hu₁v₁ v σ hv => ?_⟩
  have hN0_le : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hX hXN)
    exact_mod_cast this
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hX hXN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]; linarith [Real.exp_one_lt_three]
  have h2z : 2 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) := by
    have h1 : 1 ≤ (Real.log (N : ℝ)) ^ ζ := Real.one_le_rpow hL1 (by linarith)
    linarith [Real.add_one_le_exp ((Real.log (N : ℝ)) ^ ζ)]
  have hvN : |v| ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hLge : L₁ ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le hNpos]
      exact le_trans (le_max_right _ _) (le_trans hX hXN)
    have e := hL₁ (Real.log (N : ℝ)) hLge
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hNpos] at e
    have hLN : (Real.log (N : ℝ)) ^ G₀ ≤ (N : ℝ) := by
      calc (Real.log (N : ℝ)) ^ G₀ = (Real.log (N : ℝ)) ^ G₀ * (N : ℝ)⁻¹ * (N : ℝ) := by field_simp
        _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right e hNpos.le
        _ = (N : ℝ) := one_mul _
    exact le_trans hv hLN
  exact hcore N hN0_le (Real.exp ((Real.log (N : ℝ)) ^ ζ)) h2z le_rfl M₁ hM₁lo hM₁hi u₁ v₁ hu₁ hv₁ hu₁v₁ v σ hvN
