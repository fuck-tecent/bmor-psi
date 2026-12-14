import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.ProductLength
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleRat

/-! The exact prime-denominator mean square from uniform estimates on
nonempty dyadic layers. No estimate on a large layer is proved here. -/

namespace Worst23.Target

open AddCircle Finset Filter WnqmGoldbach19.Sample
open WnqmGoldbach19.Boxes (depth depth_bound)

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def S (N : ℕ) (t : (AddCircle (1:ℝ))) : ℂ :=
  ∑ j ∈ range N, (ArithmeticFunction.vonMangoldt j : ℂ) * fourier (j : ℤ) t

def moduli (N : ℕ) : Finset ℕ :=
  (Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2)

structure Layer (N : ℕ) (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ) : Prop where
  nonempty : Q.Nonempty
  subset : Q ⊆ moduli N
  rational : ∃ a : ℕ → ℕ, θ = ratPoint id a ∧ ∀ q ∈ Q, a q < q ∧ (a q).Coprime q
  dyadic : ∃ b : ℕ, V = 2^b
  threshold : (N : ℝ)^(17/24 : ℝ) ≤ V
  lower : ∀ q ∈ Q, V ≤ ‖S N (θ q)‖
  upper : ∀ q ∈ Q, ‖S N (θ q)‖ < 2*V

/-- A common bound, independent of the selected numerators, rows and height. -/
def Bound (N : ℕ) (B : ℝ) : Prop :=
  ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ), Layer N Q θ V → (Q.card : ℝ)*V^2 ≤ B

def LargeValues : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Bound N (C * (N : ℝ)^(23/12 + ε))

theorem LargeValues.of_one (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Bound N ((N : ℝ)^(23/12 + ε))) : LargeValues := by
  intro ε hε
  exact ⟨1, zero_lt_one, by simpa only [one_mul] using h ε hε⟩

variable {N : ℕ} {Q : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {V B : ℝ}

theorem Layer.order (h : Layer N Q θ V) {q : ℕ} (hq : q ∈ Q) : addOrderOf (θ q) = q := by
  obtain ⟨a, rfl, ha⟩ := h.rational
  exact ratPoint_order (q := id) (c := a) (i := q)
    (mem_filter.mp (h.subset hq)).2.1.pos (ha q hq).2

theorem card_le (hQ : Q ⊆ moduli N) : (Q.card : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) := by
  have h := card_le_card (hQ.trans (filter_subset _ _))
  rw [Nat.card_Icc] at h
  rw [← Real.sqrt_eq_rpow]
  exact (Nat.cast_le.mpr (show Q.card ≤ N.sqrt by omega)).trans Real.nat_sqrt_le_real_sqrt

theorem S_coe (N : ℕ) (x : ℝ) : S N x =
    ∑ m ∈ range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I) := by
  unfold S
  refine sum_congr rfl fun m _ => ?_
  rw [fourier_coe_apply]
  push_cast
  congr 2
  ring

theorem S_le (N : ℕ) (t : (AddCircle (1:ℝ))) : ‖S N t‖ ≤ (N : ℝ)^2 := by
  unfold S
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range N, (N : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, fourier_apply, Circle.norm_coe, mul_one]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_self (Nat.cast_nonneg j)).trans (Nat.cast_le.mpr (mem_range.mp hj).le))
    _ = _ := by simp [sq]

private noncomputable def bin (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊

private theorem bin_upper (x : ℝ) : x < 2 * (2 : ℝ)^bin x := by
  have h : ⌊x⌋₊ < 2 * 2^bin x := by
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact_mod_cast Nat.lt_of_floor_lt h

-- Bin zero also contains all heights below one. It is never a high layer.
private theorem bin_lower {x : ℝ} (hx : 0 ≤ x) (hb : 1 < (2 : ℝ)^bin x) :
    (2 : ℝ)^bin x ≤ x := by
  have h : ⌊x⌋₊ ≠ 0 := by
    intro he
    simp [bin, he] at hb
  apply le_trans _ (Nat.floor_le hx)
  exact_mod_cast Nat.pow_log_le_self 2 h

private theorem bin_mem (t : (AddCircle (1:ℝ))) : bin ‖S N t‖ ∈ range (depth (N^2)) := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.log_mono_right
  simpa only [← Nat.cast_pow, Nat.floor_natCast] using Nat.floor_mono (S_le N t)

private theorem low_bound (hN : 2 ≤ N) (hQ : Q ⊆ moduli N) (hV : 0 ≤ V)
    (ht : V ≤ (N : ℝ)^(17/24 : ℝ)) : (Q.card : ℝ)*V^2 ≤ (N : ℝ)^(23/12 : ℝ) := by
  have hx : 0 < (N : ℝ) := by positivity
  apply (mul_le_mul (card_le hQ) (pow_le_pow_left₀ hV ht 2) (sq_nonneg _) (by positivity)).trans_eq
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
  norm_num

private theorem bin_bound (hN : 2 ≤ N) (hB : (N : ℝ)^(23/12 : ℝ) ≤ B) (h : Bound N B)
    {a : ℕ → ℕ} (ha : ∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) (b : ℕ) :
    (∑ q ∈ moduli N with bin ‖S N (ratPoint id a q)‖ = b, ‖S N (ratPoint id a q)‖^2) ≤ 4*B := by
  let θ := ratPoint id a
  let Q := (moduli N).filter (fun q => bin ‖S N (θ q)‖ = b)
  let V := (2 : ℝ)^b
  have hs : Q ⊆ moduli N := filter_subset _ _
  have hu (q : ℕ) (hq : q ∈ Q) : ‖S N (θ q)‖ < 2*V := by
    unfold V
    rw [← (mem_filter.mp hq).2]
    exact bin_upper _
  have hc : (Q.card : ℝ)*V^2 ≤ B := by
    rcases Q.eq_empty_or_nonempty with he | hn
    · rw [he, card_empty, Nat.cast_zero, zero_mul]
      exact le_trans (by positivity) hB
    rcases le_total ((N : ℝ)^(17/24 : ℝ)) V with ht | ht
    · refine h Q θ V ⟨hn, hs, ⟨a, rfl, fun q hq => ha q (mem_filter.mp (hs hq)).2.1⟩,
        ⟨b, rfl⟩, ht, ?_, hu⟩
      have h1 : 1 < (N : ℝ) := by exact_mod_cast hN
      have hv := (Real.one_lt_rpow h1 (by norm_num : (0 : ℝ) < 17/24)).trans_le ht
      intro q hq
      unfold V at hv ⊢
      rw [← (mem_filter.mp hq).2] at hv ⊢
      exact bin_lower (norm_nonneg _) hv
    · exact (low_bound hN hs (by unfold V; positivity) ht).trans hB
  calc
    _ ≤ ∑ _q ∈ Q, (2*V)^2 := sum_le_sum fun q hq =>
      pow_le_pow_left₀ (norm_nonneg _) (hu q hq).le 2
    _ = 4*((Q.card : ℝ)*V^2) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

/-- At a fixed scale the cost is four times the number of dyadic levels. -/
theorem finite_bound (hN : 2 ≤ N) (hB : (N : ℝ)^(23/12 : ℝ) ≤ B) (h : Bound N B)
    {a : ℕ → ℕ} (ha : ∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) :
    (∑ q ∈ moduli N, ‖S N (ratPoint id a q)‖^2) ≤ (depth (N^2) : ℝ) * (4*B) := by
  have hm (q : ℕ) (_ : q ∈ moduli N) :
      bin ‖S N (ratPoint id a q)‖ ∈ range (depth (N^2)) := bin_mem _
  rw [← sum_fiberwise_of_maps_to (g := fun q => bin ‖S N (ratPoint id a q)‖) hm]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range (depth (N^2))) (fun b _ => bin_bound hN hB h ha b)

private theorem budget {η : ℝ} (hη : 0 < η) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → 2 ≤ N →
      (depth (N^2) : ℝ) * (4*((1+C) * (N : ℝ)^(23/12 + η/2))) ≤ (N : ℝ)^(23/12 + η) := by
  let d := η/8
  have hd : 0 < d := by unfold d; positivity
  let A := (1 + 1/d / Real.log 2) * (4*(1+C))
  have ht := (tendsto_rpow_atTop (show 0 < η/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop A))
  refine ⟨M, ?_⟩
  intro N hNM hN
  have hx : 0 < (N : ℝ) := by positivity
  have ha : A ≤ (N : ℝ)^(η/4) := hM N hNM
  apply (mul_le_mul_of_nonneg_right (depth_bound hd (show 0 < N^2 by positivity))
    (by positivity : 0 ≤ 4*((1+C) * (N : ℝ)^(23/12 + η/2)))).trans
  calc
    _ = A * ((N : ℝ)^(2*d) * (N : ℝ)^(23/12 + η/2)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx.le, Nat.cast_ofNat]
      unfold A
      ring
    _ ≤ (N : ℝ)^(η/4) * ((N : ℝ)^(2*d) * (N : ℝ)^(23/12 + η/2)) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      unfold d
      ring

theorem of_large_values (h : LargeValues) :
    let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η) := by
  intro S' η hη
  obtain ⟨C, hC, M, hM⟩ := h (η/2) (by positivity)
  obtain ⟨L, hL⟩ := budget hη hC
  refine ⟨max M L, ?_⟩
  intro N hNM hN a ha
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  let B := (1+C) * (N : ℝ)^(23/12 + η/2)
  have hB : (N : ℝ)^(23/12 : ℝ) ≤ B := by
    apply (Real.rpow_le_rpow_of_exponent_le hx (show (23/12 : ℝ) ≤ 23/12 + η/2 by linarith)).trans
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hb : Bound N B := fun Q θ V hv => (hM N (by omega) hN Q θ V hv).trans
    (mul_le_mul_of_nonneg_right (show C ≤ 1+C by linarith) (by positivity))
  unfold S'
  simp_rw [← S_coe]
  exact (finite_bound hN hB hb ha).trans (hL N (by omega) hN)


end Worst23.Target
