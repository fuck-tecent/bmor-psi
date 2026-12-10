import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

/- Original component Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter.
Source SHA256 e0a4306b95f760b9f482be97e658309d94a4b64c74a1c5c1c3299709f74a8057; Git blob 99b1ae61b27e92e56c9ef2f60068c3bf95b828e8.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
L-goldbach-kc-shift-lem22-rough-moebius-character.

Route: GRH (a theorem of Main) gives GoldbachQuasiRh.q7f (1/2).  The verified module
Conjectures.Goldbach.ChowlaMajorArcRoughMoebius contains the rough twisted Moebius decomposition
ChowlaMajorArcRM.cm_qdp (uniform in modulus and in the archimedean twist, with a polynomial loss
of arbitrarily small exponent) and the Rankin tail bound ChowlaMajorArcRM.cm_rankin.  Complete sums
over [1, y] with y in [M, 2M] are bounded by these two results; the weight (M/m)^sigma and the
restriction to (u, v] are removed by discrete Abel summation; the rest is asymptotics in L = log x.
-/

namespace KCS22

/-- Discrete Abel summation, inductive form. -/
theorem abel_aux (a : ℕ → ℂ) (f : ℕ → ℝ) (B : ℝ) (u V : ℕ)
    (hanti : ∀ m, u < m → f (m + 1) ≤ f m)
    (hB : ∀ y, u < y → y ≤ V → ‖∑ m ∈ Finset.Ioc u y, a m‖ ≤ B) :
    ∀ v, u + 1 ≤ v → v ≤ V →
      ‖∑ m ∈ Finset.Ioc u v, ((f m : ℝ) : ℂ) * a m - ((f v : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc u v, a m‖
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

/-- Discrete Abel summation bound for nonnegative antitone weights. -/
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

/-- The summand of the frozen statement, rewritten as a real weight times the summand of cm_qdp. -/
theorem term_eq (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q) (z σ τ M : ℝ) (hz : 0 ≤ z)
    (m : ℕ) (hm : 1 ≤ m) :
    (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((τ : ℝ) : ℂ))) * (((M ^ σ : ℝ)) : ℂ)
      = ((M ^ σ * (m : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (ξ (m : ZMod q) * (if m.Coprime 1 then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          GoldbachQuasiRh.q25 ⌊z⌋₊ m * (m : ℂ) ^ ((τ : ℂ) * Complex.I)) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have key := ChowlaMajorArcRM.cm_bridge_a_key z hz m hm
  have hcp : (m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((τ : ℝ) : ℂ)) =
      (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * (m : ℂ) ^ ((τ : ℂ) * Complex.I) := by
    rw [Complex.cpow_add _ _ hm0, Complex.ofReal_cpow (Nat.cast_nonneg m), mul_comm Complex.I]
    simp only [Complex.ofReal_natCast, Complex.ofReal_neg]
  have hc1 : m.Coprime 1 := Nat.coprime_one_right m
  rw [hcp, ite_eq_left hc1]
  unfold GoldbachQuasiRh.q25
  by_cases hr : ∀ p ∈ m.primeFactors, ⌊z⌋₊ < p
  · rw [ite_eq_left (key.mpr hr), ite_eq_left hr]
    push_cast
    ring
  · rw [ite_eq_right (fun h => hr (key.mp h)), ite_eq_right hr]
    push_cast
    ring

theorem eventually_bounds (δ ζ A₀ A₁ c₀ K : ℝ) (hδ : 0 < δ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      8 ≤ Real.exp (L ^ ζ) ∧ L ^ A₀ ≤ Real.exp L ∧
      c₀ * Real.exp (-(7 * δ / 64) * L) ≤ L ^ (-A₁) ∧
      K * L ^ 6 * (2 * Real.exp (-(δ / 16) * L ^ (1 - ζ))) ≤ L ^ (-A₁) := by
  have h1ζ : 0 < 1 - ζ := by linarith
  have h1 : ∀ᶠ L in Filter.atTop, (7 : ℝ) ≤ L ^ ζ :=
    (tendsto_rpow_atTop hζ0).eventually_ge_atTop 7
  have h2 : ∀ᶠ L in Filter.atTop, L ^ A₁ * Real.exp (-(7 * δ / 64) * L) ≤ 1 / c₀ :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A₁ (7 * δ / 64) (by positivity)).eventually
      (ge_mem_nhds (by positivity))
  have h3 : ∀ᶠ L in Filter.atTop,
      (L ^ (1 - ζ)) ^ ((6 + A₁) / (1 - ζ)) * Real.exp (-(δ / 16) * L ^ (1 - ζ)) ≤ 1 / (2 * K) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6 + A₁) / (1 - ζ)) (δ / 16)
      (by positivity)).comp (tendsto_rpow_atTop h1ζ)).eventually (ge_mem_nhds (by positivity))
  have h4 : ∀ᶠ L in Filter.atTop, L ^ A₀ * Real.exp (-(1 : ℝ) * L) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A₀ 1 one_pos).eventually (ge_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and ((h3.and h4).and (Filter.eventually_ge_atTop (1 : ℝ))))
  refine ⟨max N 1, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := hN L (le_trans (le_max_left _ _) hL)
  have hL0 : 0 < L := by linarith
  have hd : 0 < L ^ A₁ := Real.rpow_pos_of_pos hL0 A₁
  have hneg : L ^ (-A₁) = 1 / L ^ A₁ := by rw [Real.rpow_neg hL0.le A₁, one_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Real.add_one_le_exp (L ^ ζ)
    linarith
  · have hexp : Real.exp (-(1 : ℝ) * L) = (Real.exp L)⁻¹ := by rw [neg_one_mul, Real.exp_neg]
    rw [hexp] at e4
    have hpos := Real.exp_pos L
    calc L ^ A₀ = L ^ A₀ * (Real.exp L)⁻¹ * Real.exp L := by field_simp
      _ ≤ 1 * Real.exp L := mul_le_mul_of_nonneg_right e4 hpos.le
      _ = Real.exp L := one_mul _
  · rw [hneg, le_div_iff₀ hd]
    calc c₀ * Real.exp (-(7 * δ / 64) * L) * L ^ A₁
        = c₀ * (L ^ A₁ * Real.exp (-(7 * δ / 64) * L)) := by ring
      _ ≤ c₀ * (1 / c₀) := mul_le_mul_of_nonneg_left e2 hc₀.le
      _ = 1 := by field_simp
  · have hyt : (L ^ (1 - ζ)) ^ ((6 + A₁) / (1 - ζ)) = L ^ 6 * L ^ A₁ := by
      rw [← Real.rpow_mul hL0.le, show (1 - ζ) * ((6 + A₁) / (1 - ζ)) = (6 : ℝ) + A₁ by field_simp,
        Real.rpow_add hL0]
      congr 1
      exact_mod_cast Real.rpow_natCast L 6
    rw [hneg, le_div_iff₀ hd]
    calc K * L ^ 6 * (2 * Real.exp (-(δ / 16) * L ^ (1 - ζ))) * L ^ A₁
        = 2 * K * ((L ^ (1 - ζ)) ^ ((6 + A₁) / (1 - ζ)) * Real.exp (-(δ / 16) * L ^ (1 - ζ))) := by
          rw [hyt]
          ring
      _ ≤ 2 * K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = 1 := by field_simp

theorem main_le (δ eps C₀ nN : ℝ) (hδ : 0 < δ) (heps0 : 0 < eps) (heps1 : eps ≤ δ / 64)
    (heps2 : eps ≤ 1 / 64) (hC₀ : 0 < C₀) (hnN : 1 ≤ nN) (x : ℝ) (hx : 1 ≤ x) (q y T : ℕ) (τ : ℝ)
    (hq : (q : ℝ) ≤ nN * x) (hτ : |τ| ≤ 2 * x ^ 3) (hy : x ^ δ ≤ (y : ℝ))
    (hT : (T : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 16)) :
    C₀ * ((q : ℝ) * ((1 : ℕ) : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) *
        (y : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + eps) ≤
      (y : ℝ) * (C₀ * (4 * nN) ^ eps * Real.exp (-(7 * δ / 64) * Real.log x)) := by
  have hq0 : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
    unfold GoldbachQuasiRh.q0a
    norm_num
  rw [hq0, Nat.cast_one, mul_one]
  have hnN0 : 0 < nN := by linarith
  have hx0 : 0 < x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hxδ0 : 0 < x ^ δ := by linarith
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := le_trans hxδ1 hy
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have habs : 0 ≤ |τ| := abs_nonneg τ
  have hbase : (q : ℝ) * (2 + |τ|) ≤ (4 * nN) * x ^ 4 := by
    have h2 : 2 + |τ| ≤ 4 * x ^ 3 := by linarith
    calc (q : ℝ) * (2 + |τ|) ≤ (nN * x) * (4 * x ^ 3) :=
          mul_le_mul hq h2 (by positivity) (by positivity)
      _ = (4 * nN) * x ^ 4 := by ring
  have hx4 : (x ^ 4) ^ eps ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := by
    calc (x ^ 4) ^ eps = x ^ (4 * eps) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num
      _ ≤ x ^ (δ / 16) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = (x ^ δ) ^ ((1 : ℝ) / 16) := by
          rw [← Real.rpow_mul hx0.le]
          ring_nf
      _ ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow hxδ0.le hy (by norm_num)
  have h4n : 0 ≤ (4 * nN) ^ eps := Real.rpow_nonneg (by positivity) _
  have hXe : ((q : ℝ) * (2 + |τ|)) ^ eps ≤ (4 * nN) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ((q : ℝ) * (2 + |τ|)) ^ eps ≤ ((4 * nN) * x ^ 4) ^ eps :=
          Real.rpow_le_rpow (by positivity) hbase heps0.le
      _ = (4 * nN) ^ eps * (x ^ 4) ^ eps := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (4 * nN) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_left hx4 h4n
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
  have hy16 : 0 ≤ (y : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_nonneg hy0.le _
  have hy34 : 0 ≤ (y : ℝ) ^ ((3 : ℝ) / 4 + eps) := Real.rpow_nonneg hy0.le _
  have hstep1 : C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ C₀ * ((4 * nN) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) := by
    have ha : C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps ≤ C₀ * ((4 * nN) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) :=
      mul_le_mul_of_nonneg_left hXe hC₀.le
    have hb : C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) ≤
        C₀ * ((4 * nN) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) :=
      mul_le_mul ha hT hT0 (by positivity)
    exact mul_le_mul hb hye hy34 (by positivity)
  calc C₀ * ((q : ℝ) * (2 + |τ|)) ^ eps * (T : ℝ) * (y : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ C₀ * ((4 * nN) ^ eps * (y : ℝ) ^ ((1 : ℝ) / 16)) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64) := hstep1
    _ = C₀ * (4 * nN) ^ eps * ((y : ℝ) ^ ((1 : ℝ) / 16) * (y : ℝ) ^ ((1 : ℝ) / 16) *
        (y : ℝ) ^ ((3 : ℝ) / 4 + 1 / 64)) := by ring
    _ = C₀ * (4 * nN) ^ eps * ((y : ℝ) * (y : ℝ) ^ (-(7 : ℝ) / 64)) := by rw [hUexp]
    _ ≤ C₀ * (4 * nN) ^ eps * ((y : ℝ) * Real.exp (-(7 * δ / 64) * Real.log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUneg hy0.le)
          (mul_nonneg hC₀.le h4n)
    _ = (y : ℝ) * (C₀ * (4 * nN) ^ eps * Real.exp (-(7 * δ / 64) * Real.log x)) := by ring

theorem tail_le (δ ζ K : ℝ) (hδ : 0 < δ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hK : 0 < K) (x : ℝ)
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x)
    (y Z T : ℕ) (hZ : Z = ⌊Real.exp ((Real.log x) ^ ζ)⌋₊) (hZ8 : 8 ≤ Z)
    (hT : T = ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊) (hy : x ^ δ ≤ (y : ℝ)) :
    (y : ℝ) * (K * (Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) ≤
      (y : ℝ) * (K * (Real.log x) ^ 6 * (2 * Real.exp (-(δ / 16) * (Real.log x) ^ (1 - ζ)))) := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hZ8r : (8 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ8
  have hZpos : (0 : ℝ) < (Z : ℝ) := by linarith
  have hlogZpos : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  have hZle : (Z : ℝ) ≤ Real.exp (L ^ ζ) := by
    rw [hZ]
    exact Nat.floor_le (Real.exp_pos _).le
  have hlogZle : Real.log (Z : ℝ) ≤ L ^ ζ :=
    calc Real.log (Z : ℝ) ≤ Real.log (Real.exp (L ^ ζ)) := Real.log_le_log hZpos hZle
      _ = L ^ ζ := Real.log_exp _
  have hMleL : L ^ ζ ≤ L :=
    calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hζ1.le
      _ = L := Real.rpow_one _
  have hpow : (Real.log (Z : ℝ)) ^ 6 ≤ L ^ 6 :=
    pow_le_pow_left₀ hlogZpos.le (hlogZle.trans hMleL) 6
  have hxδ1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := le_trans hxδ1 hy
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlogy : δ * L ≤ Real.log (y : ℝ) :=
    calc δ * L = Real.log (x ^ δ) := (Real.log_rpow hx0 _).symm
      _ ≤ Real.log (y : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hy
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
  have hlogT : δ * L / 16 - Real.log 2 ≤ Real.log (T : ℝ) := by
    have h1 : Real.log ((y : ℝ) ^ ((1 : ℝ) / 16)) ≤ Real.log (2 * (T : ℝ)) :=
      Real.log_le_log (Real.rpow_pos_of_pos hypos _) h2T.le
    rw [Real.log_rpow hypos, Real.log_mul (by norm_num) hTpos.ne'] at h1
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1r
  have hMN : L ^ ζ * L ^ (1 - ζ) = L := by
    rw [← Real.rpow_add hL0, show ζ + (1 - ζ) = 1 by ring, Real.rpow_one]
  have hM1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL hζ0.le
  have hMpos : 0 < L ^ ζ := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : δ * L ^ (1 - ζ) / 16 - Real.log 2 ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) :=
    calc δ * L ^ (1 - ζ) / 16 - Real.log 2 ≤ δ * L ^ (1 - ζ) / 16 - Real.log 2 / L ^ ζ := by
          have h3 : Real.log 2 / L ^ ζ ≤ Real.log 2 := div_le_self hlog2 hM1
          linarith
      _ = (δ * (L ^ ζ * L ^ (1 - ζ)) / 16 - Real.log 2) / L ^ ζ := by
          field_simp
      _ = (δ * L / 16 - Real.log 2) / L ^ ζ := by rw [hMN]
      _ ≤ Real.log (T : ℝ) / L ^ ζ := div_le_div_of_nonneg_right hlogT hMpos.le
      _ ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) :=
          div_le_div_of_nonneg_left hlogT0 hlogZpos hlogZle
  have hexpo : Real.log (T : ℝ) * (-(1 / Real.log (Z : ℝ))) ≤
      Real.log 2 + (-(δ / 16) * L ^ (1 - ζ)) :=
    calc Real.log (T : ℝ) * (-(1 / Real.log (Z : ℝ))) = -(Real.log (T : ℝ) / Real.log (Z : ℝ)) := by
          ring
      _ ≤ -(δ * L ^ (1 - ζ) / 16 - Real.log 2) := neg_le_neg key
      _ = Real.log 2 + (-(δ / 16) * L ^ (1 - ζ)) := by ring
  have hTbound : (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤ 2 * Real.exp (-(δ / 16) * L ^ (1 - ζ)) :=
    calc (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))
        = Real.exp (Real.log (T : ℝ) * (-(1 / Real.log (Z : ℝ)))) := Real.rpow_def_of_pos hTpos _
      _ ≤ Real.exp (Real.log 2 + (-(δ / 16) * L ^ (1 - ζ))) := Real.exp_le_exp.mpr hexpo
      _ = 2 * Real.exp (-(δ / 16) * L ^ (1 - ζ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hmain : (Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤
      L ^ 6 * (2 * Real.exp (-(δ / 16) * L ^ (1 - ζ))) :=
    mul_le_mul hpow hTbound (Real.rpow_nonneg hTpos.le _) (pow_nonneg hL0.le 6)
  have hUK : 0 ≤ (y : ℝ) * K := mul_nonneg hypos.le hK.le
  calc (y : ℝ) * (K * (Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))))
      = (y : ℝ) * K * ((Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) := by ring
    _ ≤ (y : ℝ) * K * (L ^ 6 * (2 * Real.exp (-(δ / 16) * L ^ (1 - ζ)))) :=
        mul_le_mul_of_nonneg_left hmain hUK
    _ = (y : ℝ) * (K * L ^ 6 * (2 * Real.exp (-(δ / 16) * L ^ (1 - ζ)))) := by ring

theorem core (δ A₀ A₁ ζ : ℝ) (hδ : 0 < δ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (N : ℤ) (hN : N ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
        ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
            ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ (N.natAbs : ℝ) * (Real.log x) ^ A₀ →
              ∀ t : ℝ, |t| ≤ x ^ 3 →
                ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ Real.exp ((Real.log x) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ C * (M₁ : ℝ) * (Real.log x) ^ (-A₁) := by
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have heps0 : 0 < min δ 1 / 64 := by positivity
  have heps1 : min δ 1 / 64 ≤ δ / 64 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have heps2 : min δ 1 / 64 ≤ 1 / 64 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨C₀, hC₀, hdec⟩ := ChowlaMajorArcRM.cm_qdp (Θ := (1 / 2 : ℝ)) (eps := min δ 1 / 64)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps0
  obtain ⟨K, hK, hrk⟩ := ChowlaMajorArcRM.cm_rankin
  have hC₀pos : 0 < C₀ := by linarith
  have hnN : (1 : ℝ) ≤ (N.natAbs : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  have hc₀ : 0 < C₀ * (4 * (N.natAbs : ℝ)) ^ (min δ 1 / 64) :=
    mul_pos hC₀pos (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨L₀, hL₀1, hev⟩ := eventually_bounds δ ζ A₀ A₁
    (C₀ * (4 * (N.natAbs : ℝ)) ^ (min δ 1 / 64)) K hδ hζ0 hζ1 hc₀ hK
  refine ⟨8, by norm_num, max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx M₁ hM₁lo hM₁hi u v hu hv σ hσ0 hσ1 w hw q _ ξ hq t ht
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (le_max_right _ _) hx
  obtain ⟨hz8, hLA, hmainev, htailev⟩ := hev (Real.log x) hLge
  have hL1 : 1 ≤ Real.log x := le_trans hL₀1 hLge
  have hL0 : 0 < Real.log x := by linarith
  have hLpow0 : 0 ≤ (Real.log x) ^ (-A₁) := Real.rpow_nonneg hL0.le _
  have hz0 : 0 ≤ Real.exp ((Real.log x) ^ ζ) := (Real.exp_pos _).le
  have hZ8 : 8 ≤ ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ := Nat.le_floor (by exact_mod_cast hz8)
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ.le
  have hM1r : (1 : ℝ) ≤ (M₁ : ℝ) := le_trans hxδ1 hM₁lo
  have hM0 : (0 : ℝ) < (M₁ : ℝ) := by linarith
  have hM1 : 1 ≤ M₁ := by exact_mod_cast hM1r
  have hτ : |w + t| ≤ 2 * x ^ 3 := by
    calc |w + t| ≤ |w| + |t| := abs_add_le w t
      _ ≤ 2 * x ^ 3 := by linarith
  have hqx : (q : ℝ) ≤ (N.natAbs : ℝ) * x := by
    have hLx : (Real.log x) ^ A₀ ≤ x := by
      rw [Real.exp_log hx0] at hLA
      exact hLA
    exact le_trans hq (mul_le_mul_of_nonneg_left hLx (by linarith))
  have hS : ∀ y : ℕ, M₁ ≤ y → y ≤ 2 * M₁ →
      ‖∑ n ∈ Finset.Icc 1 y, ξ (n : ZMod q) * (if n.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ n * (n : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I)‖
        ≤ 4 * (M₁ : ℝ) * (Real.log x) ^ (-A₁) := by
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
    have hm := main_le δ (min δ 1 / 64) C₀ (N.natAbs : ℝ) hδ heps0 heps1 heps2 hC₀pos hnN x hx1 q y
      ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ (w + t) hqx hτ hyr hTle
    have htl := tail_le δ ζ K hδ hζ0 hζ1 hK x hx1 hL1 y ⌊Real.exp ((Real.log x) ^ ζ)⌋₊
      ⌊(y : ℝ) ^ ((1 : ℝ) / 16)⌋₊ rfl hZ8 rfl hyr
    have hyM : (y : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hy2
    have h1 : (y : ℝ) * (C₀ * (4 * (N.natAbs : ℝ)) ^ (min δ 1 / 64) *
        Real.exp (-(7 * δ / 64) * Real.log x)) ≤ (y : ℝ) * (Real.log x) ^ (-A₁) :=
      mul_le_mul_of_nonneg_left hmainev hy0.le
    have h2 : (y : ℝ) * (K * (Real.log x) ^ 6 * (2 * Real.exp (-(δ / 16) * (Real.log x) ^ (1 - ζ))))
        ≤ (y : ℝ) * (Real.log x) ^ (-A₁) := mul_le_mul_of_nonneg_left htailev hy0.le
    have h3 : (y : ℝ) * (Real.log x) ^ (-A₁) ≤ 2 * (M₁ : ℝ) * (Real.log x) ^ (-A₁) :=
      mul_le_mul_of_nonneg_right hyM hLpow0
    refine le_trans hb ?_
    linarith
  have hB : ∀ y, u < y → y ≤ v →
      ‖∑ m ∈ Finset.Ioc u y, ξ (m : ZMod q) * (if m.Coprime 1 then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ m * (m : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I)‖
        ≤ 8 * (M₁ : ℝ) * (Real.log x) ^ (-A₁) := by
    intro y hy1 hy2
    have e1 : Finset.Icc 1 y = Finset.Ioc 0 y := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have e2 : Finset.Icc 1 u = Finset.Ioc 0 u := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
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
  have hB0 : 0 ≤ 8 * (M₁ : ℝ) * (Real.log x) ^ (-A₁) :=
    mul_nonneg (mul_nonneg (by norm_num) hM0.le) hLpow0
  have hsum : ∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ Real.exp ((Real.log x) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)
      = ∑ m ∈ Finset.Ioc u v, (((fun k : ℕ => (M₁ : ℝ) ^ σ * (k : ℝ) ^ (-σ)) m : ℝ) : ℂ) *
        (fun k : ℕ => ξ (k : ZMod q) * (if k.Coprime 1 then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
          GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ k * (k : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I)) m := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    exact term_eq q ξ (Real.exp ((Real.log x) ^ ζ)) σ (w + t) (M₁ : ℝ) hz0 m hm1
  rw [hsum]
  have habel := abel_bound
    (fun k : ℕ => ξ (k : ZMod q) * (if k.Coprime 1 then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
          GoldbachQuasiRh.q25 ⌊Real.exp ((Real.log x) ^ ζ)⌋₊ k * (k : ℂ) ^ (((w + t : ℝ) : ℂ) * Complex.I))
    (fun k : ℕ => (M₁ : ℝ) ^ σ * (k : ℝ) ^ (-σ)) (8 * (M₁ : ℝ) * (Real.log x) ^ (-A₁)) u v hB0
    hfpos hfanti hB
  refine le_trans habel ?_
  calc (M₁ : ℝ) ^ σ * ((u + 1 : ℕ) : ℝ) ^ (-σ) * (8 * (M₁ : ℝ) * (Real.log x) ^ (-A₁))
      ≤ 1 * (8 * (M₁ : ℝ) * (Real.log x) ^ (-A₁)) := mul_le_mul_of_nonneg_right hf1 hB0
    _ = 8 * (M₁ : ℝ) * (Real.log x) ^ (-A₁) := one_mul _

end KCS22

theorem Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter : (∀ (δ A₀ A₁ ζ : ℝ), 0 < δ → 0 < A₀ → 0 < A₁ → 0 < ζ → ζ < 1 → ∀ N : ℤ, N ≠ 0 →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    let L := Real.log x;
    let z := Real.exp (L ^ ζ);
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ (N.natAbs : ℝ) * L ^ A₀ →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ C * (M₁ : ℝ) * L ^ (-A₁)) := by
  intro δ A₀ A₁ ζ hδ _ _ hζ0 hζ1 N hN
  obtain ⟨C, hC, x₀, hx₀, h⟩ := KCS22.core δ A₀ A₁ ζ hδ hζ0 hζ1 N hN
  exact ⟨C, hC, x₀, hx₀, fun x hx => h x hx⟩

end SourcePart001

