import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothCut
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanCenter
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothShift

/-! Paying the smoothing, zero-frequency and truncation errors on one
dyadic interval of moduli. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

variable {a : ℤ} {X Q q u U v V w W H L m : ℕ} {e D : ℝ}

lemma trivial_err (a : ℤ) (hq : 0 < q) (hp : U * V * W ≤ X) (u v w : ℕ) :
    err a q u U v V w W ≤ (X : ℝ) := by
  have hn (b : ℕ) :
      N q b (Ioc u U) (Ioc v V) (Ioc w W) ∈ Set.Icc (0 : ℝ) X := by
    unfold N
    constructor
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split <;> norm_num
    · refine le_trans (b := ∑ _x ∈ Ioc u U, ∑ _y ∈ Ioc v V, ∑ _z ∈ Ioc w W, (1 : ℝ)) ?_ ?_
      · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
          split <;> norm_num
      · simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_one, ← mul_assoc]
        exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le U u)
          (Nat.sub_le V v)) (Nat.sub_le W w)).trans hp
  apply abs_dev_le hq
  intro b _
  have h1 := hn (res a q)
  have h2 := hn b
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

namespace Cut

lemma tail {I : Finset ℕ} [NeZero q]
    (cut : Cut X Q W H L m e) (hX : 3 ≤ X) (he : e ≤ 1)
    (hQ : Q ≤ X) (hq : q ∈ Ioc (Q / 2) Q)
    (hp : U * V * W ≤ X) (hi : I.card ≤ (m+1)*W) :
    ‖full a q u U v V I L m‖ ≤
      ((m : ℝ) + 1) * (X : ℝ)^(1-e) / Q + 2 * low a q u U v V I L m H := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0 : ℝ) < X := by positivity
  obtain ⟨hq1,hq2⟩ := mem_Ioc.mp hq
  have hqr : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hg := cut.gap
  refine (full_le_low cut.height (by omega : 2 * H < q)).trans ?_
  apply add_le_add_left
  have hc : (I.card : ℝ) ≤ ((m : ℝ) + 1) * W := by exact_mod_cast hi
  have hr : (U : ℝ) * V * W ≤ X := by exact_mod_cast hp
  have hd : ((q : ℝ) / H / L)^m ≤ (X : ℝ)^(-2 : ℝ) :=
    le_trans (by gcongr) cut.decay
  calc
    _ ≤ (((m : ℝ) + 1) * W) * ((X : ℝ)^(-2 : ℝ)) * (U * (V : ℝ)) := by gcongr
    _ = (m + 1 : ℝ) * ((U:ℝ) * V * W) / (X : ℝ)^2 := by
      rw [Real.rpow_neg hx0.le, Real.rpow_two]; ring
    _ ≤ (m + 1 : ℝ) * X / (X : ℝ)^2 := by gcongr
    _ = (m + 1 : ℝ) / X := by field_simp
    _ ≤ ((m : ℝ) + 1) * (X : ℝ)^(1-e) / Q := by
      have hh : 1 ≤ (X : ℝ)^(1-e) := Real.one_le_rpow hx (by linarith)
      exact (div_le_div_of_nonneg_left (by positivity) hqr (by exact_mod_cast hQ)).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hh)
          (by positivity))

lemma cost (cut : Cut X Q W H L m e) (hX : 3 ≤ X) (he : e ≤ 1 / 1000000)
    (hq : q ∈ Ioc (Q / 2) Q) (hp : U * V * W ≤ X)
    (hW : (X : ℝ)^(7 / 17 : ℝ) ≤ W) (hd : 0 < D) :
    (U : ℝ) * V * (m * L : ℕ) / q + D * (X : ℝ)^e * U * V / q ≤
      (4 * m + 2 * D) * (X : ℝ)^(1-e) / Q := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0 : ℝ) < X := by positivity
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hq
  have h3 : (Q : ℝ) ≤ 2 * q := by exact_mod_cast (show Q ≤ 2 * q by omega)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQr : (0 : ℝ) < Q := hqr.trans_le (by exact_mod_cast h2)
  have hr : (U : ℝ) * V * W ≤ X := by exact_mod_cast hp
  have hh : (X : ℝ)^e ≤ W * (X : ℝ)^(-e) := calc
    _ = (X : ℝ)^(2*e) * (X : ℝ)^(-e) := by
      rw [← Real.rpow_add hx0, show 2*e + -e = e by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans hW) (by positivity)
  have hl := cut.span
  push_cast
  rw [← add_div, div_le_div_iff₀ hqr hQr]
  calc
    _ ≤ ((U : ℝ) * V * (m * (2 * W * (X : ℝ)^(-e))) +
        D * (W * (X : ℝ)^(-e)) * U * V) * (2 * q) := by gcongr
    _ = (4 * m + 2 * D) * ((U:ℝ) * V * W) * (X:ℝ)^(-e) * q := by ring
    _ ≤ (4 * m + 2 * D) * X * (X:ℝ)^(-e) * q := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one, mul_assoc _ (X : ℝ)]

end Cut

theorem cut_le (cut : Cut X Q W H L m e) (hX : 3 ≤ X) (he : e ≤ 1 / 1000000)
    (hQ : Q ≤ X) (hq : q ∈ Ioc (Q / 2) Q) (ha : a.natAbs.Coprime q)
    (hbox : CoreBox X u U v V w W) (hd : 0 < D)
    (herr : err a q u U v V w W ≤ osc a q u U v V w W + D * (X : ℝ)^e * U * V / q) :
    err a q u U v V w W ≤
      (6 * m + 2 + 2 * D) * (X : ℝ)^(1-e) / Q +
      2 * low a q u U v V (Ioc w (W + m * L)) L m H +
      2 * low a q u U v V (Ioc (w + m * L) W) L m H := by
  have h0 : 0 < q := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hq).1
  have : NeZero q := ⟨h0.ne'⟩
  obtain ⟨_, _, _, _, _, hp, _, hW, _⟩ := hbox
  have hi : W + m * L ≤ (m + 1) * W := by
    rw [Nat.add_mul, one_mul, add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cut.fit) _
  have ht {I : Finset ℕ} := cut.tail (I := I) (a := a) (u := u) (v := v) hX (by linarith) hQ hq hp
  have h₁ := ht (I := Ioc w (W + m * L)) (by rw [Nat.card_Ioc]; omega)
  have h₂ := ht (I := Ioc (w + m * L) W) (by rw [Nat.card_Ioc]; omega)
  have h₃ := cut.cost hX he hq hp hW hd
  have h₄ := osc_le_full (u := u) (U := U) (v := v) (V := V) (w := w) (W := W)
    (m := m) ha cut.len
  have hm : (6 * m + 2 + 2 * D) * (X : ℝ)^(1-e) / Q =
      2 * (((m : ℝ) + 1) * (X : ℝ)^(1-e) / Q) +
      (4 * m + 2 * D) * (X : ℝ)^(1-e) / Q := by ring
  rw [hm]
  linarith only [herr,h₁,h₂,h₃,h₄]

end Dwork.Tau.Mean
