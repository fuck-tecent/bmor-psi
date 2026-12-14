import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs



open scoped Classical
open Finset Filter IwaniecLaborde
namespace Conjectures.Goldbach.OaildLegRough_aux
noncomputable section

/-- A positive smoothed sum in the terminal strip of a square gap suffices. -/
theorem in_gap (hr : ∀ᶠ x : ℝ in atTop, ∃ r z : ℕ, 1 ≤ r ∧ x ^ ((1 : ℝ)/4) ≤ (z : ℝ) ∧
    0 < siftSum (fWeight r x (Real.sqrt x)) ⌊x⌋₊ 1 z) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
      0 < ((Finset.Ioo (N^2) ((N+1)^2)).filter (fun n : ℕ =>
        1 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → n < p^4)).card := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hr
  refine ⟨⌈x₀⌉₊ + 2, ?_⟩
  intro N hN
  let x : ℝ := ((N : ℝ) + 1)^2
  have hn : x₀ ≤ (N : ℝ) :=
    (Nat.le_ceil x₀).trans (by exact_mod_cast (show ⌈x₀⌉₊ ≤ N by omega))
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hx : x₀ ≤ x := hn.trans (by dsimp [x]; nlinarith)
  have hx0 : 0 < x := by dsimp [x]; positivity
  obtain ⟨r,z,hr1,hz,hs⟩ := hx₀ x hx
  unfold siftSum at hs
  obtain ⟨m,hm,hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
  have hc := (Finset.mem_filter.mp hm).2.2
  have hstrip := (fWeight_props (x := x) hr1 (Real.sqrt_pos.mpr hx0)).2.2.1 (m : ℝ)
  have hg : x - Real.sqrt x < (m : ℝ) ∧ (m : ℝ) < x := by
    by_contra! h
    have hu : (m : ℝ) ≤ x - Real.sqrt x ∨ x ≤ (m : ℝ) := by
      by_cases a : x - Real.sqrt x < (m : ℝ)
      · exact Or.inr (h a)
      · exact Or.inl (not_lt.mp a)
    exact hpos (hstrip hu)
  have hroot : Real.sqrt x = (N : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hlow : N^2 < m := by
    have hl := hg.1
    rw [hroot] at hl
    dsimp [x] at hl
    exact_mod_cast (show (N : ℝ)^2 < (m : ℝ) by nlinarith)
  have hhigh : m < (N+1)^2 := by
    have h := hg.2
    dsimp [x] at h
    exact_mod_cast h
  refine Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨hlow,hhigh⟩, ?_, ?_⟩⟩
  · have : 2 ≤ N := by omega
    nlinarith
  intro p hp hd
  have hpz := coprime_primorial_iff.mp hc p hp hd
  have hpx : x ^ ((1 : ℝ)/4) ≤ (p : ℝ) := hz.trans (by exact_mod_cast hpz)
  have he := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hpx 4
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le] at he
  norm_num at he
  exact_mod_cast hg.2.trans_le he

end
end Conjectures.Goldbach.OaildLegRough_aux

open Filter IwaniecLaborde
namespace Conjectures.Goldbach.OaildLegRough_aux
noncomputable section

/-- At square-root length, the available level D exceeds x^(5/8).
The lower sieve with parameter 5/2 therefore reaches the fourth root. -/
theorem strip_pos {f : ℝ} (hf : 0 < f)
    (strip : ∀ ε η : ℝ, 0 < ε → ε < 1/100 → 0 < η →
      let r : ℕ := ⌈4 / ε⌉₊ + 4
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x y D : ℝ, X₀ ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
          D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) →
          ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) *
            (f - η) ≤ siftSum (fWeight r x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / (5/2))⌉₊) :
    ∀ᶠ x : ℝ in atTop, ∃ r z : ℕ, 1 ≤ r ∧ x ^ ((1 : ℝ)/4) ≤ (z : ℝ) ∧
      0 < siftSum (fWeight r x (Real.sqrt x)) ⌊x⌋₊ 1 z := by
  let ε : ℝ := 1/1000
  let δ : ℝ := 9/14 - 3 * ε
  obtain ⟨X₀,hX,h⟩ := strip ε (f/2) (by norm_num [ε]) (by norm_num [ε]) (by positivity)
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have h1 : 1 < x := by linarith
  have h0 : 0 < x := by linarith
  let D : ℝ := x ^ δ
  have he : D = (Real.sqrt x)^2 * x ^ (-(5 : ℝ)/14 - 3*ε) := by
    rw [Real.sq_sqrt h0.le]
    calc
      D = x ^ ((1 : ℝ) + (-(5 : ℝ)/14 - 3*ε)) := by
        dsimp [D,δ]; congr 1; ring
      _ = _ := by rw [Real.rpow_add h0, Real.rpow_one]
  have hl : x ^ ((2 : ℝ)/5) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
  have hb := h x (Real.sqrt x) D hx hl (Real.sqrt_eq_rpow x).le he
  have hd : x ^ ((1 : ℝ)/4) ≤ D ^ ((1 : ℝ)/(5/2)) := by
    dsimp [D]
    rw [← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num [δ,ε])
  have hp : 0 < Real.log (D ^ ((1 : ℝ)/(5/2))) :=
    Real.log_pos ((Real.one_lt_rpow h1 (by norm_num : (0:ℝ) < 1/4)).trans_le hd)
  refine ⟨⌈4 / ε⌉₊ + 4, ⌈D ^ ((1 : ℝ)/(5/2))⌉₊, by omega, hd.trans (Nat.le_ceil _), ?_⟩
  exact lt_of_lt_of_le (mul_pos (mul_pos (by positivity)
    (div_pos (Real.exp_pos _) hp)) (show 0 < f - f/2 by linarith)) hb

end
end Conjectures.Goldbach.OaildLegRough_aux
