import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle001
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle004
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle010
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle013
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle015

section
namespace SmoothPred

open scoped BigOperators Classical

private theorem truncatedCircleInv_mono {U V : ℝ} (hUV : U ≤ V) (x : ℝ) :
    truncatedCircleInv U x ≤ truncatedCircleInv V x := by
  by_cases hx : circleDist x = 0
  · simpa only [truncatedCircleInv_of_zero _ hx] using hUV
  · simp only [truncatedCircleInv, hx, ↓reduceIte]
    exact min_le_min hUV le_rfl

private theorem card_gap_mul_fiber_le (B G : Finset ℕ) (a k : ℕ) (hk : 0 < k)
    (hG : ∀ g ∈ G, 0 < g) :
    ((B.product G).filter (fun p => Nat.dist a p.1 * p.2 = k)).card ≤ k.divisors.card * 2 := by
  let C := (B.product G).filter (fun p => Nat.dist a p.1 * p.2 = k)
  let key (p : ℕ × ℕ) : ℕ × Bool := (p.2, decide (a ≤ p.1))
  let T := k.divisors.product (Finset.univ : Finset Bool)
  have hmaps : ∀ p ∈ C, key p ∈ T := by
    intro p hp
    have heq := (Finset.mem_filter.mp hp).2
    have hd : p.2 ∣ k := ⟨Nat.dist a p.1, heq.symm.trans (mul_comm _ _)⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hk.ne'⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn key ↑C := by
    intro p hp q hq heq
    have hmod : p.2 = q.2 := congrArg Prod.fst heq
    have hside : decide (a ≤ p.1) = decide (a ≤ q.1) := congrArg Prod.snd heq
    have hpG : p.2 ∈ G := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hd : Nat.dist a p.1 * p.2 = Nat.dist a q.1 * q.2 :=
      (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    rw [← hmod] at hd
    have hdist : Nat.dist a p.1 = Nat.dist a q.1 := mul_right_cancel₀ (hG p.2 hpG).ne' hd
    apply Prod.ext ?_ hmod
    by_cases hpa : a ≤ p.1
    · have hqa : a ≤ q.1 := of_decide_eq_true (hside.symm.trans (decide_eq_true hpa))
      rw [Nat.dist_eq_sub_of_le hpa, Nat.dist_eq_sub_of_le hqa] at hdist
      omega
    · have hqa : ¬ a ≤ q.1 := fun h => hpa (of_decide_eq_true (hside.trans (decide_eq_true h)))
      rw [Nat.dist_eq_sub_of_le_right (by omega : p.1 ≤ a),
        Nat.dist_eq_sub_of_le_right (by omega : q.1 ≤ a)] at hdist
      omega
  calc
    C.card = (C.image key).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = k.divisors.card * 2 := by simp [T, Finset.card_product]

private theorem gap_scale_le {H g d : ℕ} {X : ℝ} (hg : 0 < g) (hd : 0 < d)
    (hdH : (d : ℝ) * (H : ℝ) ≤ X) (hgH : (g : ℝ) ≤ (H : ℝ)) :
    1 + (H : ℝ) / (g : ℝ) ≤ 2 * X / ((d * g : ℕ) : ℝ) := by
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkR := mul_pos hdR hgR
  have hprod : (d : ℝ) * (g : ℝ) ≤ X :=
    (mul_le_mul_of_nonneg_left hgH hdR.le).trans hdH
  have hone : 1 ≤ X / ((d : ℝ) * (g : ℝ)) := (one_le_div hkR).mpr hprod
  have hquot : (H : ℝ) / (g : ℝ) ≤ X / ((d : ℝ) * (g : ℝ)) := by
    rw [div_le_div_iff₀ hgR hkR]
    nlinarith only [mul_le_mul_of_nonneg_right hdH hgR.le]
  rw [Nat.cast_mul, mul_div_assoc]
  linarith only [hone, hquot]

set_option maxHeartbeats 650000 in

theorem typeI_grouped_kernel_difference_bound (α : ℝ) (A : Finset ℕ) (M H D R : ℕ)
    {X : ℝ} (hA : A ⊆ Finset.Icc 1 M) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hMH : (M : ℝ) * (H : ℝ) ≤ X) (hDH : ((D ^ 2 : ℕ) : ℝ) ≤ (H : ℝ)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ g ∈ Finset.Icc 1 (D ^ 2), (g.divisors.card : ℝ) ^ R *
      truncatedCircleInv (1 + (H : ℝ) / (g : ℝ)) (α * (Nat.dist a b : ℝ) * (g : ℝ))) ≤
      2 * X * (1 + Real.log ((D ^ 2 : ℕ) : ℝ)) ^ (2 ^ R) +
        2 * (M : ℝ) * ∑ k ∈ Finset.Icc 1 (M * D ^ 2),
          (k.divisors.card : ℝ) ^ (R + 1) *
            truncatedCircleInv (2 * X / (k : ℝ)) (α * (k : ℝ)) := by
  let G := Finset.Icc 1 (D ^ 2)
  let K := Finset.Icc 1 (M * D ^ 2)
  let τ (k : ℕ) : ℝ := k.divisors.card
  let V (k : ℕ) : ℝ := truncatedCircleInv (2 * X / (k : ℝ)) (α * (k : ℝ))
  let E (a b g : ℕ) : ℝ := τ g ^ R *
    truncatedCircleInv (1 + (H : ℝ) / (g : ℝ)) (α * (Nat.dist a b : ℝ) * (g : ℝ))
  let P : ℝ := (1 + Real.log ((D ^ 2 : ℕ) : ℝ)) ^ (2 ^ R)
  let B : ℝ := ∑ k ∈ K, τ k ^ (R + 1) * V k
  have hX : 0 ≤ X := (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg H)).trans hMH
  have hτ (k : ℕ) : 0 ≤ τ k := Nat.cast_nonneg _
  have hV (k : ℕ) : 0 ≤ V k := truncatedCircleInv_nonneg (by positivity) _
  have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg (hτ k) _) (hV k))
  have hcard : (A.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_le_card hA).trans_eq (by simp : (Finset.Icc 1 M).card = M)
  have hDsq : 1 ≤ D ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ (by decide : 0 ≤ (1 : ℕ)) hD 2
  have hP : 0 ≤ P := by
    have hDreal : (1 : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hDsq
    exact pow_nonneg (by linarith only [Real.log_nonneg hDreal]) _
  have hdiag (a : ℕ) : ∑ g ∈ G, E a a g ≤ 2 * (H : ℝ) * P := by
    have hzero : circleDist 0 = 0 := by simp [circleDist]
    calc
      _ = ∑ g ∈ G, τ g ^ R * (1 + (H : ℝ) / (g : ℝ)) := by
        simp only [E, Nat.dist_self, Nat.cast_zero, mul_zero, zero_mul,
          truncatedCircleInv_of_zero _ hzero]
      _ ≤ ∑ g ∈ G, (2 * (H : ℝ)) * (τ g ^ R / (g : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro g hg
        have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).1
        have hgR : (g : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).2
        have hone : 1 ≤ (H : ℝ) / (g : ℝ) := (one_le_div hgpos).mpr (hgR.trans hDH)
        calc
          _ ≤ τ g ^ R * (2 * ((H : ℝ) / (g : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith only [hone]) (pow_nonneg (hτ g) _)
          _ = _ := by simp only [div_eq_mul_inv]; ring
      _ = (2 * (H : ℝ)) * ∑ g ∈ G, τ g ^ R / (g : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le R hDsq) (by positivity)
  have hoff (a : ℕ) (ha : a ∈ A) : ∑ b ∈ A.erase a, ∑ g ∈ G, E a b g ≤ 2 * B := by
    let T := (A.erase a).product G
    let idx (p : ℕ × ℕ) := Nat.dist a p.1 * p.2
    have hdist (p : ℕ × ℕ) (hp : p ∈ T) : 0 < Nat.dist a p.1 ∧ Nat.dist a p.1 ≤ M := by
      have hberase : p.1 ∈ A.erase a := (Finset.mem_product.mp hp).1
      have hb : p.1 ∈ A := Finset.mem_of_mem_erase hberase
      have hne : p.1 ≠ a := Finset.ne_of_mem_erase hberase
      have haM := (Finset.mem_Icc.mp (hA ha)).2
      have hbM := (Finset.mem_Icc.mp (hA hb)).2
      unfold Nat.dist
      constructor <;> omega
    have hmaps : ∀ p ∈ T, idx p ∈ K := by
      intro p hp
      have hgp : p.2 ∈ G := (Finset.mem_product.mp hp).2
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hdist p hp).1 (Finset.mem_Icc.mp hgp).1,
        Nat.mul_le_mul (hdist p hp).2 (Finset.mem_Icc.mp hgp).2⟩
    have hrepl (p : ℕ × ℕ) (hp : p ∈ T) : E a p.1 p.2 ≤ τ p.2 ^ R * V (idx p) := by
      have hgp : p.2 ∈ G := (Finset.mem_product.mp hp).2
      have hdR : (Nat.dist a p.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hdist p hp).2
      have hgR : (p.2 : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hgp).2
      have hdH := (mul_le_mul_of_nonneg_right hdR (Nat.cast_nonneg H)).trans hMH
      have hscale := gap_scale_le (Finset.mem_Icc.mp hgp).1 (hdist p hp).1 hdH (hgR.trans hDH)
      have hphase : α * (Nat.dist a p.1 : ℝ) * (p.2 : ℝ) = α * (idx p : ℝ) := by
        dsimp only [idx]
        rw [Nat.cast_mul, mul_assoc]
      dsimp only [E, V]
      rw [hphase]
      exact mul_le_mul_of_nonneg_left (truncatedCircleInv_mono hscale _) (pow_nonneg (hτ _) _)
    have hfiber (k : ℕ) (hk : k ∈ K) :
        ∑ p ∈ T.filter (fun p => idx p = k), τ p.2 ^ R * V (idx p) ≤
          2 * (τ k ^ (R + 1) * V k) := by
      let C := T.filter (fun p => idx p = k)
      have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
      have hCp : C.card ≤ k.divisors.card * 2 :=
        card_gap_mul_fiber_le (A.erase a) G a k hkpos (fun g hg => (Finset.mem_Icc.mp hg).1)
      have hCpR : (C.card : ℝ) ≤ τ k * 2 := by dsimp only [τ]; exact_mod_cast hCp
      calc
        _ ≤ ∑ _p ∈ C, τ k ^ R * V k := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          have hdvd : p.2 ∣ k := ⟨Nat.dist a p.1, heq.symm.trans (mul_comm _ _)⟩
          have hcd : τ p.2 ≤ τ k := Nat.cast_le.mpr (dvd_divisors_card_le hdvd hkpos)
          rw [heq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hτ _) hcd R) (hV k)
        _ = (C.card : ℝ) * (τ k ^ R * V k) := by simp
        _ ≤ (τ k * 2) * (τ k ^ R * V k) :=
          mul_le_mul_of_nonneg_right hCpR (mul_nonneg (pow_nonneg (hτ k) _) (hV k))
        _ = _ := by rw [pow_succ]; ring
    calc
      _ = ∑ p ∈ T, E a p.1 p.2 := (Finset.sum_product (A.erase a) G (fun p => E a p.1 p.2)).symm
      _ ≤ ∑ p ∈ T, τ p.2 ^ R * V (idx p) := Finset.sum_le_sum hrepl
      _ = ∑ k ∈ K, ∑ p ∈ T.filter (fun p => idx p = k), τ p.2 ^ R * V (idx p) :=
        (Finset.sum_fiberwise_of_maps_to hmaps (fun p => τ p.2 ^ R * V (idx p))).symm
      _ ≤ ∑ k ∈ K, 2 * (τ k ^ (R + 1) * V k) := Finset.sum_le_sum hfiber
      _ = _ := by dsimp only [B]; rw [Finset.mul_sum]
  have htotalDiag : (∑ a ∈ A, ∑ g ∈ G, E a a g) ≤ 2 * X * P := by
    calc
      _ ≤ ∑ _a ∈ A, 2 * (H : ℝ) * P := Finset.sum_le_sum (fun a _ => hdiag a)
      _ = (A.card : ℝ) * (2 * (H : ℝ) * P) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (2 * (H : ℝ) * P) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg H)) hP)
      _ = 2 * ((M : ℝ) * (H : ℝ)) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMH (by norm_num)) hP
  have htotalOff : (∑ a ∈ A, ∑ b ∈ A.erase a, ∑ g ∈ G, E a b g) ≤ 2 * (M : ℝ) * B := by
    calc
      _ ≤ ∑ _a ∈ A, 2 * B := Finset.sum_le_sum hoff
      _ = (A.card : ℝ) * (2 * B) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hcard (mul_nonneg zero_le_two hB)
      _ = _ := by rw [← mul_assoc, mul_comm (M : ℝ) (2 : ℝ)]
  change (∑ a ∈ A, ∑ b ∈ A, ∑ g ∈ G, E a b g) ≤ 2 * X * P + 2 * (M : ℝ) * B
  calc
    _ = (∑ a ∈ A, ∑ b ∈ A.erase a, ∑ g ∈ G, E a b g) + ∑ a ∈ A, ∑ g ∈ G, E a a g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha
      exact (Finset.sum_erase_add A (fun b => ∑ g ∈ G, E a b g) ha).symm
    _ ≤ 2 * (M : ℝ) * B + 2 * X * P := add_le_add htotalOff htotalDiag
    _ = _ := add_comm _ _

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


theorem typeI_marked_kernel_sq_bound {ι : Type*} (α x : ℝ) (M H D r : ℕ)
    (A : Finset ℕ) (s : Finset ι) (W : ι → ℂ) (y : ι → ℕ)
    (l u : ℕ → ℕ) (c : ℕ → ℂ) {L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hM : 1 ≤ M) (hD : 1 ≤ D) (hA : A ⊆ Finset.Icc 1 M)
    (hMH : (M : ℝ) * (H : ℝ) ≤ 4 * x) (hDH : D ^ 2 ≤ H)
    (hy : ∀ i ∈ s, 0 < y i ∧ y i ≤ D) (hu : ∀ a ∈ A, u a ≤ H)
    (hc : ∀ h ∈ Finset.Icc 1 H, ‖c h‖ ≤ 1)
    (hmass : ∀ d : ℕ, 1 ≤ d →
      ∑ i ∈ s.filter (fun i => y i = d), ‖W i‖ ≤ L * (d.divisors.card : ℝ) ^ r) :
    ‖∑ h ∈ Finset.Icc 1 H, c h *
        (∑ a ∈ A, ∑ i ∈ s, if h ∈ Finset.Ioc (l a) (u a) ∧ y i ∣ a * h + 1 then
          W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0)‖ ^ 2 ≤
      8 * x * L ^ 2 *
        ((H : ℝ) * (1 + Real.log ((D ^ 2 : ℕ) : ℝ)) ^ (2 ^ (2 * r + 2)) +
          ∑ k ∈ Finset.Icc 1 (M * D ^ 2), (k.divisors.card : ℝ) ^ (2 * r + 3) *
            truncatedCircleInv (8 * x / (k : ℝ)) (α * (k : ℝ))) := by
  let P := (1 + Real.log ((D ^ 2 : ℕ) : ℝ)) ^ (2 ^ (2 * r + 2))
  let B := ∑ k ∈ Finset.Icc 1 (M * D ^ 2), (k.divisors.card : ℝ) ^ (2 * r + 3) *
    truncatedCircleInv (8 * x / (k : ℝ)) (α * (k : ℝ))
  have hgroup := typeI_marked_kernel_grouped_bound α H D r A s W y l u c hL hy hu hc hmass
  have hdiff :
      (∑ a ∈ A, ∑ b ∈ A, ∑ g ∈ Finset.Icc 1 (D ^ 2), (g.divisors.card : ℝ) ^ (2 * r + 2) *
        truncatedCircleInv (1 + (H : ℝ) / (g : ℝ)) (α * (Nat.dist a b : ℝ) * (g : ℝ))) ≤
        8 * x * P + 2 * (M : ℝ) * B := by
    have hDH' : ((D ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hDH
    have h8 : 2 * (4 * x) = 8 * x := by ring
    have hexp : 2 * r + 2 + 1 = 2 * r + 3 := by omega
    simpa only [P, B, h8, hexp] using
      typeI_grouped_kernel_difference_bound α A M H D (2 * r + 2) hA hD hM hMH hDH'
  have hB : 0 ≤ B := by
    dsimp only [B]
    refine Finset.sum_nonneg ?_
    intro k _
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (truncatedCircleInv_nonneg (by positivity : 0 ≤ 8 * x / (k : ℝ)) _)
  have hcoeff : 2 * (H : ℝ) * (M : ℝ) ≤ 8 * x := by nlinarith only [hMH]
  have hoff : 2 * (H : ℝ) * (M : ℝ) * L ^ 2 * B ≤ 8 * x * L ^ 2 * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg L)) hB
  change _ ≤ 8 * x * L ^ 2 * ((H : ℝ) * P + B)
  calc
    _ ≤ (H : ℝ) * L ^ 2 * (8 * x * P + 2 * (M : ℝ) * B) :=
      hgroup.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    _ = 8 * x * L ^ 2 * ((H : ℝ) * P) + 2 * (H : ℝ) * (M : ℝ) * L ^ 2 * B := by ring
    _ ≤ 8 * x * L ^ 2 * ((H : ℝ) * P) + 8 * x * L ^ 2 * B := add_le_add le_rfl hoff
    _ = _ := by ring

end SmoothPred

end


section
namespace SmoothPred

open Finset
open scoped BigOperators Classical

private theorem cap_mono {U V : ℝ} (huv : U ≤ V) (y : ℝ) :
    truncatedCircleInv U y ≤ truncatedCircleInv V y := by
  unfold truncatedCircleInv
  split
  · exact huv
  · exact min_le_min_right _ huv

private theorem distance_moment_algebra {x T q r : ℝ}
    (hx : 0 < x) (ht : 2 ≤ T) (hq : T ^ 2 ≤ q) (hq' : q ≤ x / T ^ 2)
    (hr : T ^ 4 ≤ r) (hr' : r ≤ x / T ^ 4) :
    q * (32 * (q / r + 1) * ((16 * x / q) ^ 2 + r * (16 * x / q))) ≤
        (140 * x / T) ^ 2 := by
  have ht0 : 0 < T := by linarith
  have ht2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide)
  have hr2 := ht2.trans hr
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr2
  have ha := div_le_div_of_nonneg_left (sq_nonneg x) (by positivity : 0 < T ^ 2) hr2
  have hb := div_le_div_of_nonneg_left (sq_nonneg x) (by positivity : 0 < T ^ 2) hq
  have hc := mul_le_mul_of_nonneg_left hq' hx.le
  have hd := mul_le_mul_of_nonneg_left
    (hr'.trans (div_le_div_of_nonneg_left hx.le (by positivity) ht2)) hx.le
  calc
    _ = 32 * (256 * (x ^ 2 / r) + 256 * (x ^ 2 / q) + 16 * (x * q) + 16 * (x * r)) := by
      field_simp
      ring
    _ ≤ 32 * (256 * (x ^ 2 / T ^ 2) + 256 * (x ^ 2 / T ^ 2) +
        16 * (x * (x / T ^ 2)) + 16 * (x * (x / T ^ 2))) := by
      gcongr
    _ = 17408 * (x / T) ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_div_assoc (140 : ℝ), mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem divisors_moment_on_block (p : ℕ) {Q : ℕ} {x : ℝ} (hQ : 1 ≤ Q)
    (hQx : (Q : ℝ) ≤ x) :
    ∑ k ∈ Ioc (Q / 2) Q, (k.divisors.card : ℝ) ^ p ≤
      (Q : ℝ) * (1 + Real.log x) ^ (2 ^ p) := by
  have hsub : Ioc (Q / 2) Q ⊆ Icc 1 Q := by
    intro k hk
    obtain ⟨a,b⟩ := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega,b⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)).trans
    ((sum_divisors_pow_le p hQ).trans ?_)
  have h := Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) hQx
  have h0 := Real.log_natCast_nonneg Q
  gcongr

private theorem distance_block_large (p Q : ℕ) {x T a : ℝ} {b : ℤ} {r : ℕ}
    (hx : 0 < x) (hT : 2 ≤ T) (hQ : 1 ≤ Q)
    (hqx : (Q : ℝ) ≤ x) (hq : T ^ 2 ≤ (Q : ℝ)) (hq' : (Q : ℝ) ≤ x / T ^ 2)
    (hr0 : 0 < r) (hcop : Int.gcd b (r : ℤ) = 1)
    (hr : T ^ 4 ≤ (r : ℝ)) (hr' : (r : ℝ) ≤ x / T ^ 4)
    (ha : |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2) :
    ∑ k ∈ Ioc (Q / 2) Q, (k.divisors.card : ℝ) ^ p *
      truncatedCircleInv (8 * x / (k : ℝ)) (a * (k : ℝ)) ≤
        (140 * x / T) * (1 + Real.log x) ^ (2 ^ (2 * p)) := by
  let U := 16 * x / (Q : ℝ)
  let L := 1 + Real.log x
  let F (k : ℕ) := (k.divisors.card : ℝ) ^ p
  let G (k : ℕ) := truncatedCircleInv U (a * (k : ℝ))
  have ht : 0 < T := by linarith
  have hqpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hU : 1 ≤ U := (le_div_iff₀ hqpos).mpr (by linarith)
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg
    ((show (1 : ℝ) ≤ Q by exact_mod_cast hQ).trans hqx))
  have hl0 : 0 < L := by linarith
  have h1 : ∑ k ∈ Ioc (Q / 2) Q, F k ^ 2 ≤ (Q : ℝ) * L ^ (2 ^ (2 * p)) := by
    simpa only [F, L, ← pow_mul, mul_comm p 2] using divisors_moment_on_block (2*p) hQ hqx
  have h2 : ∑ k ∈ Ioc (Q / 2) Q, G k ^ 2 ≤
      32 * ((Q : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U) := by
    have hsub : Ioc (Q / 2) Q ⊆ Icc 1 Q := by
      intro k hk
      obtain ⟨u,v⟩ := mem_Ioc.mp hk
      exact mem_Icc.mpr ⟨by omega,v⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (sum_Icc_truncatedCircleInv_sq_le hr0 hcop ha Q hU)
  have h3 := distance_moment_algebra hx hT hq hq' hr hr'
  have h4 : (∑ k ∈ Ioc (Q / 2) Q, F k * G k) ^ 2 ≤
      ((140 * x / T) * L ^ (2 ^ (2 * p))) ^ 2 := by
    calc
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ F G
      _ ≤ (Q : ℝ) * L ^ (2 ^ (2 * p)) *
          (32 * ((Q : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U)) :=
        mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (Q : ℝ) * (32 * ((Q : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U)) *
          L ^ (2 ^ (2 * p)) := by ring
      _ ≤ (140 * x / T) ^ 2 * (L ^ (2 ^ (2 * p))) ^ 2 := by
        have hpow := one_le_pow₀ hl (n := 2 ^ (2 * p))
        exact mul_le_mul h3 (le_self_pow₀ hpow (by decide)) (by positivity) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  refine le_trans ?_ (le_of_sq_le_sq h4 (by positivity))
  apply sum_le_sum
  intro k hk
  obtain ⟨hk1, -⟩ := mem_Ioc.mp hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkq : (Q : ℝ) ≤ 2 * k := by exact_mod_cast (show Q ≤ 2 * k by omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply cap_mono
  exact (div_le_div_iff₀ hkpos hqpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hkq hx.le])

theorem typeI_distance_block (p Q : ℕ) {x T a : ℝ} (hx : 0 < x) (hT : 2 ≤ T)
    (hQ : 1 ≤ Q) (hq' : (Q : ℝ) ≤ x / T ^ 2) (ha : TypeIApproximation x (T ^ 4) a) :
    ∑ k ∈ Ioc (Q / 2) Q, (k.divisors.card : ℝ) ^ p *
      truncatedCircleInv (8 * x / (k : ℝ)) (a * (k : ℝ)) ≤
        (140 * x / T) * (1 + Real.log x) ^ (2 ^ (2 * p)) := by
  obtain ⟨b,r,hr0,hcop,hr,hr',he⟩ := ha
  have ht : 0 < T := by linarith
  have ht1 : 1 ≤ T := by linarith
  have hqx := hq'.trans (div_le_self hx.le (one_le_pow₀ ht1))
  rcases le_total (T ^ 2) (Q : ℝ) with hq|hq
  · exact distance_block_large p Q hx hT hQ hqx hq hq' hr0 hcop hr hr' he
  have hL : 1 ≤ 1 + Real.log x := le_add_of_nonneg_right (Real.log_nonneg
    ((show (1 : ℝ) ≤ Q by exact_mod_cast hQ).trans hqx))
  have hL0 : 0 < 1 + Real.log x := by linarith
  have hrp : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hsmall : 2 * (Q : ℝ) ≤ (r : ℝ) := by
    have h2 : 2 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg T)]
  have hprod : (Q : ℝ) * (2 * (r : ℝ)) ≤ 140 * x / T := by
    calc
      _ ≤ T ^ 2 * (2 * (x / T ^ 4)) := by gcongr
      _ = (2 * x / T) / T := by field_simp
      _ ≤ 2 * x / T := div_le_self (by positivity) ht1
      _ ≤ _ := by gcongr; norm_num
  calc
    _ ≤ ∑ k ∈ Ioc (Q / 2) Q, (k.divisors.card : ℝ) ^ p * (2 * r) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk1,hkQ⟩ := mem_Ioc.mp hk
      have hkr : 2 * k ≤ r := by
        have hqr : 2 * Q ≤ r := by exact_mod_cast hsmall
        omega
      have hh := circleDist_mul_ge_of_approx hr0 hcop he (by omega : 0 < k) hkr
      have hp := lt_of_lt_of_le (by positivity) hh
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [truncatedCircleInv, ite_eq_right hp.ne']
      exact (min_le_right _ _).trans (by
        simpa using one_div_le_one_div_of_le (by positivity) hh)
    _ = (∑ k ∈ Ioc (Q / 2) Q, (k.divisors.card : ℝ) ^ p) * (2 * r) := (sum_mul ..).symm
    _ ≤ ((Q : ℝ) * (1 + Real.log x) ^ (2 ^ p)) * (2 * r) :=
      mul_le_mul_of_nonneg_right (divisors_moment_on_block p hQ hqx) (by positivity)
    _ = ((Q : ℝ) * (2 * r)) * (1 + Real.log x) ^ (2 ^ p) := by ring
    _ ≤ _ := mul_le_mul hprod (pow_le_pow_right₀ hL
      (Nat.pow_le_pow_right (by decide) (by omega : p ≤ 2 * p))) (by positivity) (by positivity)

end SmoothPred

end


section
namespace SmoothPred

open Finset Filter
open scoped BigOperators Classical

theorem typeI_distance_bound (p Z : ℕ) {x T a : ℝ} (hx : 1 ≤ x) (hT : 2 ≤ T)
    (hz : (Z : ℝ) ≤ x / T ^ 2) (ha : TypeIApproximation x (T ^ 4) a) :
    ∑ k ∈ Icc 1 Z, (k.divisors.card : ℝ) ^ p *
      truncatedCircleInv (8 * x / (k : ℝ)) (a * (k : ℝ)) ≤
        (140 * x / T) * (1 + Real.log x) ^ (2 ^ (2 * p)) *
          (1 + Real.log x / Real.log 2) := by
  have ht : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rcases Z.eq_zero_or_pos with hz0|hz0
  · subst Z
    rw [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),sum_empty]
    positivity
  let f (k : ℕ) := (k.divisors.card : ℝ) ^ p *
      truncatedCircleInv (8 * x / (k : ℝ)) (a * (k : ℝ))
  have hf (k : ℕ) : 0 ≤ f k := mul_nonneg (by positivity)
    (truncatedCircleInv_nonneg (by positivity) _)
  let B := (140 * x / T) * (1 + Real.log x) ^ (2 ^ (2 * p))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpiece (m : ℕ) (hm : 1 ≤ m) (hmz : m ≤ Z) :
      ‖∑ k ∈ Icc 1 Z ∩ Ioc (m / 2) m, f k‖ ≤ B := by
    have sub : Ioc (m / 2) m ⊆ Icc 1 Z := by
      intro k hk
      obtain ⟨h1,h2'⟩ := mem_Ioc.mp hk
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [inter_eq_right.mpr sub, Real.norm_of_nonneg (sum_nonneg fun k _ => hf k)]
    exact typeI_distance_block p m hx0 hT hm ((Nat.cast_le.mpr hmz).trans hz) ha
  have hrest := norm_sum_le_dyadic f hz0 (Subset.rfl : Icc 1 Z ⊆ Icc 1 Z) hpiece
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ => hf k)] at hrest
  refine hrest.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ h2.le)) hB)
  exact Real.log_le_log (by exact_mod_cast hz0)
    (hz.trans (div_le_self hx0.le (one_le_pow₀ (by linarith : 1 ≤ T))))

theorem polylog_le_band {κ : ℝ} (hκ : 0 < κ) (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, L ^ p ≤ Real.exp (L ^ κ) := by
  have hp : 0 < (p : ℝ) + 1 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop hκ).bound (show 0 < 1 / ((p : ℝ) + 1) by positivity)]
      with L hL hg
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  change ‖Real.log L‖ ≤ 1 / ((p : ℝ) + 1) * ‖L ^ κ‖ at hg
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le κ),
    one_div_mul_eq_div, le_div_iff₀ hp] at hg
  rw [← Real.exp_log (by positivity : 0 < L ^ p), Real.log_pow]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem eventually_nat_polylog_le_rpow (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ p ≤ (x : ℝ) ^ δ := by
  have hh := (isLittleO_log_rpow_rpow_atTop (p : ℝ) hδ).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with x hx
  change ‖Real.log (x : ℝ) ^ (p : ℝ)‖ ≤ (1 : ℝ) * ‖(x : ℝ) ^ δ‖ at hx
  simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg x) p),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) δ), one_mul] using hx

theorem dyadic_cost_le {L : ℝ} (hL : 1 ≤ L) (hbig : 1 + 1 / Real.log 2 ≤ L) :
    1 + L / Real.log 2 ≤ L ^ 2 := by
  have hl : 0 < L := by linarith
  have hs := mul_le_mul_of_nonneg_left hbig hl.le
  rw [mul_add,mul_one,mul_one_div] at hs
  nlinarith only [hL,hs]

theorem typeI_distance_saving (p t : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x : ℕ in atTop, ∀ Z : ℕ, (Z : ℝ) ≤ (x : ℝ) ^ (9 / 10 : ℝ) →
      ∀ a : ℝ, TypeIApproximation x (Real.log x ^ A) a →
        ∑ k ∈ Icc 1 Z, (k.divisors.card : ℝ) ^ p *
            truncatedCircleInv (8 * x / (k : ℝ)) (a * (k : ℝ)) ≤ x / Real.log (x : ℝ) ^ t := by
  let e : ℕ := 2 ^ (2 * p)
  let P : ℕ := 1 + 2 * e + 2 + t
  have hp : 1 ≤ P := by dsimp [P]; omega
  refine ⟨((P * 4 : ℕ) : ℝ), by exact_mod_cast (show 1 ≤ P * 4 by omega), ?_⟩
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), hlog.eventually_ge_atTop 140,
    hlog.eventually_ge_atTop (1 + 1 / Real.log 2),
    eventually_nat_polylog_le_rpow (P * 2) (by norm_num : (0:ℝ) < 1 / 10)]
      with x hx hL hb hpoly Z hZ a ha
  let L := Real.log (x : ℝ)
  change 140 ≤ L at hL
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have ht : 2 ≤ L ^ P := le_trans (by linarith : 2 ≤ L) (le_self_pow₀ h1 (by omega : P ≠ 0))
  have hzx : (Z : ℝ) ≤ (x : ℝ) / (L ^ P) ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← pow_mul]
    refine (mul_le_mul hZ hpoly (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx0, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,Real.rpow_one]
  rw [Real.rpow_natCast, pow_mul] at ha
  have hL' : 1 + L ≤ L ^ 2 := by nlinarith
  have hh := typeI_distance_bound p Z hx1 ht hzx ha
  calc
    _ ≤ (140 * (x : ℝ) / L ^ P) * (1 + L) ^ e * (1 + L / Real.log 2) := hh
    _ ≤ (L * (x : ℝ) / L ^ P) * (L ^ 2) ^ e * L ^ 2 := by
      have hcost := dyadic_cost_le h1 hb
      have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      gcongr
    _ = (x : ℝ) / L ^ t := by
      dsimp [P]
      rw [pow_add,pow_add,pow_add,pow_one,pow_mul]
      field_simp

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

private theorem bandChoice_prime_injective {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} (f : BandChoice B T) :
    Function.Injective (fun i : ↥T => (f i : ℕ)) := by
  intro i j hij
  have hm : (f i : ℕ) ∈ B j := by
    change (f i : ℕ) = (f j : ℕ) at hij
    rw [hij]
    exact (f j).property
  exact Subtype.ext (hB.index_eq (f i).property hm)

private def choicePrimes {B : ℕ → Finset ℕ} {T : Finset ℕ} (f : BandChoice B T) :
    Finset ℕ :=
  Finset.univ.image (fun i : ↥T => (f i : ℕ))

private theorem card_choicePrimes {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} (f : BandChoice B T) : (choicePrimes f).card = T.card := by
  rw [choicePrimes, Finset.card_image_of_injective _ (bandChoice_prime_injective hB f),
    Finset.card_univ, Fintype.card_coe]

private theorem markedProduct_eq_prod_choicePrimes {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} (f : BandChoice B T) :
    markedProduct T (fun i => f i) = ∏ p ∈ choicePrimes f, p := by
  rw [choicePrimes, Finset.prod_image (bandChoice_prime_injective hB f).injOn]
  rfl



theorem mem_markingProducts_iff {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {T : Finset ℕ} {a : ℕ} :
    a ∈ markingProducts B T ↔
      Squarefree a ∧ a.primeFactors.card = T.card ∧
        ∀ i ∈ T, (a.primeFactors.filter (fun p => p ∈ B i)).card = 1 := by
  constructor
  · intro ha
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp ha
    have hprimes (p : ℕ) (hp : p ∈ choicePrimes f) : p.Prime := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact hB.prime _ _ (f i).property
    have hprod := markedProduct_eq_prod_choicePrimes hB f
    have hfac : (markedProduct T (fun i => f i)).primeFactors = choicePrimes f := by
      rw [hprod, Nat.primeFactors_prod hprimes]
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ choicePrimes f, p)
    rw [Nat.primeFactors_prod hprimes, ← hprod] at hsq
    refine ⟨hsq, by rw [hfac, card_choicePrimes hB f], ?_⟩
    intro i hi
    let j : ↥T := ⟨i, hi⟩
    have hs : (choicePrimes f).filter (fun p => p ∈ B i) = {(f j : ℕ)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpB⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
        have hkj : k = j := Subtype.ext (hB.index_eq (f k).property hpB)
        rw [hkj]
      · rintro rfl
        exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, (f j).property⟩
    rw [hfac, hs, Finset.card_singleton]
  · rintro ⟨hsq, hcard, hband⟩
    have hex (i : ↥T) : ∃ p, p ∈ a.primeFactors ∧ p ∈ B i := by
      have hpos : 0 < (a.primeFactors.filter (fun p => p ∈ B (i : ℕ))).card := by
        rw [hband i i.property]
        exact Nat.one_pos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, Finset.mem_filter.mp hp⟩
    choose p hp using hex
    let f : BandChoice B T := fun i => ⟨p i, (hp i).2⟩
    have hsub : choicePrimes f ⊆ a.primeFactors := by
      intro q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      exact (hp i).1
    have hP : choicePrimes f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub (hcard.trans (card_choicePrimes hB f).symm).le
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    rw [markedProduct_eq_prod_choicePrimes hB f, hP]
    exact Nat.prod_primeFactors_of_squarefree hsq

theorem exists_markedBand_index {T : Finset ℕ} {K : ℕ} (hK : T.card = K) :
    ∃ f : Fin K → ℕ, StrictMono f ∧ Finset.univ.image f = T ∧
      ∀ (w : ℝ), 0 < w → ∀ i j : Fin K, i < j →
        16 * canonicalBandScale w (f i) ≤ canonicalBandScale w (f j) := by
  let e := T.orderEmbOfFin hK
  refine ⟨e, e.strictMono, T.image_orderEmbOfFin_univ hK, ?_⟩
  intro w hw i j hij
  have he : e i + 1 ≤ e j := e.strictMono hij
  calc
    _ = (16 : ℝ) ^ (e i + 1) * w := by
      rw [canonicalBandScale, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) hw.le

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter Real
open scoped BigOperators Classical

def kcBand (x : ℕ) (lam : ℕ → ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (⌊5 * (x : ℝ)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ Real.exp (lam i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * lam i))

def kcBandVolume (x : ℕ) (lam : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∏ i : Fin K, ∑ p ∈ kcBand x lam (i.val + 1), (1 : ℝ) / (p : ℝ)

theorem kcBand_eq_localBands {κ : ℝ} {x i j : ℕ} {lam : ℕ → ℝ}
    (hparam : lam i = canonicalBandScale (bandWidth κ x) j)
    (hx : ∀ p ∈ localBands κ x j, p ≤ x) :
    kcBand x lam i = localBands κ x j := by
  have hfloor : x ≤ ⌊5 * (x : ℝ)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) x]
  ext p
  have hmem : p ∈ localBands κ x j ↔ p.Prime ∧
      Real.exp (lam i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * lam i) := by
    rw [hparam]
    exact mem_canonicalBand
  simp only [kcBand, Finset.mem_filter]
  constructor
  · exact fun h => hmem.mpr h.2
  · intro hp
    have hp' := hmem.mp hp
    exact ⟨Finset.mem_Icc.mpr ⟨hp'.1.one_lt.le, (hx p hp).trans (by omega)⟩, hp'⟩

private theorem kcBandVolume_bounds {x K : ℕ} {lam : ℕ → ℝ}
    (hrec : ∀ i : Fin K,
      Real.log 2 / 2 ≤ (∑ p ∈ kcBand x lam (i.val + 1), (p : ℝ)⁻¹) ∧
        (∑ p ∈ kcBand x lam (i.val + 1), (p : ℝ)⁻¹) ≤ 2 * Real.log 2) :
    (Real.log 2 / 2) ^ K ≤ kcBandVolume x lam K ∧
      kcBandVolume x lam K ≤ (2 * Real.log 2) ^ K := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hhalf : 0 ≤ Real.log 2 / 2 := by positivity
  simp only [kcBandVolume, one_div]
  constructor
  · calc
      _ = ∏ _i : Fin K, (Real.log 2 / 2) := by simp [div_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hhalf) (fun i _ => (hrec i).1)
  · calc
      _ ≤ ∏ _i : Fin K, (2 * Real.log 2) :=
        Finset.prod_le_prod₀ (fun i _ => hhalf.trans (hrec i).1) (fun i _ => (hrec i).2)
      _ = _ := by simp



theorem eventually_kcBand_parameters {κ θ B : ℝ}
    (hκ : 0 < κ) (hκθ : κ < θ) (hθ : θ < 1) (hB : 0 < B)
    (N K : ℕ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ∀ T ∈ (Finset.range N).powersetCard K, ∃ lam : ℕ → ℝ,
      B * Real.log (Real.log (x : ℝ)) ≤ lam 1 ∧
      lam K ≤ (Real.log (x : ℝ)) ^ θ ∧
      (∀ i : ℕ, 1 ≤ i → i < K → 7 * lam i ≤ lam (i + 1)) ∧
      (∑ i ∈ Finset.Icc 1 K, lam i) ≤ (K : ℝ) * (Real.log (x : ℝ)) ^ θ ∧
      ∃ f : Fin K → ℕ, StrictMono f ∧ Finset.univ.image f = T ∧
        (∀ i : Fin K, lam (i.val + 1) = canonicalBandScale (bandWidth κ x) (f i)) ∧
        (∀ i : Fin K, kcBand x lam (i.val + 1) = localBands κ x (f i)) ∧
        (Real.log 2 / 2) ^ K ≤ kcBandVolume x lam K ∧
        kcBandVolume x lam K ≤ (2 * Real.log 2) ^ K := by
  have htLog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htGap := tendsto_bandWidth_atTop (sub_pos.mpr hκθ)
  have hSmall := (isLittleO_log_rpow_atTop hκ).bound (inv_pos.mpr hB)
  filter_upwards [eventually_ge_atTop (2 : ℕ), htLog.eventually hSmall,
    htGap.eventually_ge_atTop ((16 : ℝ) ^ N),
    eventually_localBands_bounds hκ (hκθ.trans hθ) N,
    (tendsto_bandWidth_atTop hκ).eventually eventually_canonicalBand_reciprocals_bounds]
    with x hx hsmall hGap hlocal hrec T hT
  let L := Real.log (x : ℝ)
  let w := bandWidth κ x
  have hx₁ : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hL : 0 < L := Real.log_pos hx₁
  have hw : 0 < w := Real.rpow_pos_of_pos hL κ
  have hsmall' : |Real.log L| ≤ B⁻¹ * |w| := by
    simpa only [Real.norm_eq_abs, w, bandWidth, L] using hsmall
  have hfirst : B * Real.log L ≤ w := calc
    _ ≤ B * (B⁻¹ * w) := by
      rw [abs_of_pos hw] at hsmall'
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall') hB.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  have hcap : (16 : ℝ) ^ N * w ≤ L ^ θ := calc
    _ ≤ bandWidth (θ - κ) x * w := mul_le_mul_of_nonneg_right hGap hw.le
    _ = _ := by
      change L ^ (θ - κ) * L ^ κ = L ^ θ
      rw [← Real.rpow_add hL, show θ - κ + κ = θ by ring]
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
  obtain ⟨f, hf, hImage, hsep⟩ := exists_markedBand_index hcard
  have hfRange (i : Fin K) : f i ∈ Finset.range N := by
    apply hsub
    rw [← hImage]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let lam (i : ℕ) : ℝ := if hi : 1 ≤ i ∧ i ≤ K then
    canonicalBandScale w (f ⟨i - 1, by omega⟩) else 0
  have hlam (i : Fin K) : lam (i.val + 1) = canonicalBandScale w (f i) := by
    have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ K := by omega
    simp [lam, hi]
  have hlamBound (i : ℕ) (hi : i ∈ Finset.Icc 1 K) : lam i ≤ L ^ θ := by
    obtain ⟨hi₀, hiK⟩ := Finset.mem_Icc.mp hi
    let j : Fin K := ⟨i - 1, by omega⟩
    have hj : j.val + 1 = i := by dsimp [j]; omega
    rw [← hj, hlam]
    have hpow : (16 : ℝ) ^ f j ≤ (16 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp (hfRange j)).le
    exact (mul_le_mul_of_nonneg_right hpow hw.le).trans hcap
  have h1 : B * Real.log L ≤ lam 1 := by
    let j : Fin K := ⟨0, hK⟩
    have hj : lam 1 = canonicalBandScale w (f j) := hlam j
    rw [hj]
    exact hfirst.trans (le_canonicalBandScale hw.le (f j))
  have hGap' (i : ℕ) (hi : 1 ≤ i) (hiK : i < K) : 7 * lam i ≤ lam (i + 1) := by
    let j : Fin K := ⟨i - 1, by omega⟩
    let k : Fin K := ⟨i, hiK⟩
    have hj : j.val + 1 = i := by dsimp [j]; omega
    have hjk : j < k := by change i - 1 < i; omega
    have hjLam : lam i = canonicalBandScale w (f j) := by simpa only [hj] using hlam j
    have hkLam : lam (i + 1) = canonicalBandScale w (f k) := hlam k
    rw [hjLam, hkLam]
    have hscale : 0 ≤ canonicalBandScale w (f j) := by
      unfold canonicalBandScale
      exact mul_nonneg (by positivity) hw.le
    exact (mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 16) hscale).trans (hsep w hw j k hjk)
  have hSum : (∑ i ∈ Finset.Icc 1 K, lam i) ≤ (K : ℝ) * L ^ θ := calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 K, L ^ θ := Finset.sum_le_sum hlamBound
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hband (i : Fin K) : kcBand x lam (i.val + 1) = localBands κ x (f i) := by
    apply kcBand_eq_localBands (hlam i)
    intro p hp
    have hpSq := (hlocal.2 (f i) (hfRange i) p hp).2.2
    have hpPrime := (mem_canonicalBand.mp (show p ∈ canonicalBand w (f i) from hp)).1
    have hdiv : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    exact (Nat.le_of_dvd (pow_pos hpPrime.pos _) hdiv).trans hpSq
  have hvol := kcBandVolume_bounds (x := x) (K := K) (lam := lam) (fun i => by
    rw [hband i]
    exact hrec (f i))
  exact ⟨lam, h1, hlamBound K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩), hGap', hSum,
    f, hf, hImage, hlam, hband, hvol⟩

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open Filter
open scoped BigOperators Classical

def kcAset (x : ℕ) (lam : ℕ → ℝ) (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (⌊5 * (x : ℝ)⌋₊ + 1)).filter (fun a =>
    Squarefree a ∧ a.primeFactors.card = K ∧
      ∀ i : Fin K, (a.primeFactors.filter (fun p => p ∈ kcBand x lam (i.val + 1))).card = 1)

theorem kcAset_eq_markingProducts {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {x K : ℕ} {lam : ℕ → ℝ} {T : Finset ℕ} {f : Fin K → ℕ} (hcard : T.card = K)
    (hImage : Finset.univ.image f = T)
    (hband : ∀ i : Fin K, kcBand x lam (i.val + 1) = B (f i))
    (hsize : ∀ a ∈ markingProducts B T, 1 ≤ a ∧ a ≤ x) :
    kcAset x lam K = markingProducts B T := by
  have hfloor : x ≤ ⌊5 * (x : ℝ)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) x]
  have hrec (a : ℕ) :
      (∀ i : Fin K, (a.primeFactors.filter (fun p => p ∈ kcBand x lam (i.val + 1))).card = 1) ↔
        ∀ j ∈ T, (a.primeFactors.filter (fun p => p ∈ B j)).card = 1 := by
    constructor
    · intro h j hj
      rw [← hImage] at hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
      simpa only [hband i] using h i
    · intro h i
      have hi : f i ∈ T := by
        rw [← hImage]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [hband i]
      exact h (f i) hi
  ext a
  simp only [kcAset, Finset.mem_filter]
  constructor
  · rintro ⟨_, hsq, hc, hr⟩
    exact (mem_markingProducts_iff hB).mpr ⟨hsq, hc.trans hcard.symm, (hrec a).mp hr⟩
  · intro h
    obtain ⟨hsq, hc, hr⟩ := (mem_markingProducts_iff hB).mp h
    obtain ⟨h₁, hx⟩ := hsize a h
    exact ⟨Finset.mem_Icc.mpr ⟨h₁, hx.trans (by omega)⟩, hsq, hc.trans hcard,
      (hrec a).mpr hr⟩

theorem eventually_kcBand_compatible {κ θ B : ℝ}
    (hκ : 0 < κ) (hκθ : κ < θ) (hθ : θ < 1) (hB : 0 < B)
    (N K : ℕ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ∀ T ∈ (Finset.range N).powersetCard K, ∃ lam : ℕ → ℝ,
      B * Real.log (Real.log (x : ℝ)) ≤ lam 1 ∧
      lam K ≤ (Real.log (x : ℝ)) ^ θ ∧
      (∀ i : ℕ, 1 ≤ i → i < K → 7 * lam i ≤ lam (i + 1)) ∧
      (∑ i ∈ Finset.Icc 1 K, lam i) ≤ (K : ℝ) * (Real.log (x : ℝ)) ^ θ ∧
      kcAset x lam K = markingProducts (localBands κ x) T ∧
      (Real.log 2 / 2) ^ K ≤ kcBandVolume x lam K ∧
      kcBandVolume x lam K ≤ (2 * Real.log 2) ^ K ∧
      ∃ f : Fin K → ℕ, StrictMono f ∧ Finset.univ.image f = T ∧
        (∀ i : Fin K, lam (i.val + 1) = canonicalBandScale (bandWidth κ x) (f i)) ∧
        (∀ i : Fin K, kcBand x lam (i.val + 1) = localBands κ x (f i)) := by
  have hκ₁ := hκθ.trans hθ
  filter_upwards [
    eventually_kcBand_parameters hκ hκθ hθ hB N K hK,
    eventually_markingProducts_bounds hκ hκ₁ N (ε := 1) zero_lt_one,
    eventually_localBands_bounds hκ hκ₁ N] with x hparams hsize hlocal T hT
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
  have hne : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hK)
  obtain ⟨lam, h1, hlast, hsep, hsum, f, hf, hImage, hlam, hband, hvol₁, hvol₂⟩ := hparams T hT
  have hx (a : ℕ) (ha : a ∈ markingProducts (localBands κ x) T) : 1 ≤ a ∧ a ≤ x := by
    obtain ⟨ha₀, hau⟩ := hsize T hsub hne a ha
    have haPos : 0 < (a : ℝ) := (Real.exp_pos _).trans ha₀
    have haNat : 0 < a := by exact_mod_cast haPos
    rw [Real.rpow_one] at hau
    exact ⟨haNat, by exact_mod_cast hau⟩
  have hset := kcAset_eq_markingProducts hlocal.1 hcard hImage hband hx
  exact ⟨lam, h1, hlast, hsep, hsum, hset, hvol₁, hvol₂, f, hf, hImage, hlam, hband⟩


def markedBandCoeff (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ) (η : ℝ) (h : ℕ) : ℂ :=
  if h ∈ Finset.Icc 1 Y then ((markingWeight B I T h * (F Y η h - CI Y η) : ℝ) : ℂ) else 0

theorem norm_markedBandCoeff_le (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Y : ℕ) (η : ℝ) (h : ℕ) :
    ‖markedBandCoeff B I T Y η h‖ ≤ 1 + |CI Y η| := by
  unfold markedBandCoeff
  split
  · next hh =>
      obtain ⟨hh₁, hhY⟩ := Finset.mem_Icc.mp hh
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_markingWeight_mul_centered_le B I T hh₁ hhY η
  · rw [norm_zero]
    positivity

def normalizedMarkedBandCoeff (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Y : ℕ) (η : ℝ) (h : ℕ) : ℂ :=
  markedBandCoeff B I T Y η h / ((1 + |CI Y η| : ℝ) : ℂ)

theorem norm_normalizedMarkedBandCoeff_le_one (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Y : ℕ) (η : ℝ) (h : ℕ) :
    ‖normalizedMarkedBandCoeff B I T Y η h‖ ≤ 1 := by
  have hc : 0 < 1 + |CI Y η| := by positivity
  rw [normalizedMarkedBandCoeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact (div_le_one hc).mpr (norm_markedBandCoeff_le B I T Y η h)

theorem markedBandPhase_eq_coeff_sum (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    {n Y : ℕ} (hn : 2 ≤ n) (hnY : n ≤ Y) (η a : ℝ) :
    markedBandPhase B I T Y η a n =
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
        (∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
          markedBandCoeff B I T Y η ((n - 1) / d)) := by
  have hn₀ : 0 < n - 1 := by omega
  rw [markedBandPhase_eq_sum_products, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv := (Finset.mem_filter.mp hd).2
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hdiv hn₀
  have hh₁ : 1 ≤ (n - 1) / d :=
    (Nat.le_div_iff_mul_le hd₀).mpr (by simpa only [one_mul] using Nat.le_of_dvd hn₀ hdiv)
  have hhY : (n - 1) / d ≤ Y := (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hnY)
  rw [markedBandCoeff, ite_eq_left (Finset.mem_Icc.mpr ⟨hh₁, hhY⟩)]

theorem markedBandPhase_eq_normalizedCoeff_sum (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    {n Y : ℕ} (hn : 2 ≤ n) (hnY : n ≤ Y) (η a : ℝ) :
    markedBandPhase B I T Y η a n =
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
        (((1 + |CI Y η| : ℝ) : ℂ) *
          ∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
            normalizedMarkedBandCoeff B I T Y η ((n - 1) / d)) := by
  have hcR : (1 + |CI Y η| : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hc : ((1 + |CI Y η| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcR
  rw [markedBandPhase_eq_coeff_sum B I T hn hnY η a, Finset.mul_sum _ _ ((1 + |CI Y η| : ℝ) : ℂ)]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  unfold normalizedMarkedBandCoeff
  exact (mul_div_cancel₀ _ hc).symm

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def markedConv (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (n : ℕ) : ℂ :=
  addPhase (α * (n : ℝ)) *
    ∑ a ∈ A.filter (fun a => a ∣ n - 1), c ((n - 1) / a)

private theorem mem_quotient_Ioc_iff {x X y k : ℕ} (hy : 0 < y) :
    k ∈ Finset.Ioc (x / y) (X / y) ↔ y * k ∈ Finset.Ioc x X := by
  simp only [Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hy, Nat.le_div_iff_mul_le hy, Nat.mul_comm k y]

private theorem predecessor_division_recovers {a y k : ℕ} (hdiv : a ∣ y * k - 1) (hpos : 0 < y * k) :
    y * k = a * ((y * k - 1) / a) + 1 := by
  rw [Nat.mul_comm a ((y * k - 1) / a), Nat.div_mul_cancel hdiv]
  omega

private theorem typeI_fixed_divisor_reindex {x X a y H : ℕ} (hx : 1 ≤ x) (hxX : x ≤ X)
    (ha : 0 < a) (hy : 0 < y) (hH : (X - 1) / a ≤ H) (c : ℕ → ℂ) (α : ℝ) :
    (∑ k ∈ (Finset.Ioc (x / y) (X / y)).filter (fun k => a ∣ y * k - 1),
      addPhase (α * ((y * k : ℕ) : ℝ)) * c ((y * k - 1) / a)) =
      ∑ h ∈ Finset.Icc 1 H,
        if h ∈ Finset.Ioc ((x - 1) / a) ((X - 1) / a) ∧ y ∣ a * h + 1 then
          addPhase α * (c h * addPhase (α * (a : ℝ) * (h : ℝ))) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => (y * k - 1) / a) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk, hdiv⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp ((mem_quotient_Ioc_iff hy).mp hk)
    have hmul : a * ((y * k - 1) / a) = y * k - 1 := by
      rw [Nat.mul_comm a ((y * k - 1) / a), Nat.div_mul_cancel hdiv]
    have hIoc : (y * k - 1) / a ∈ Finset.Ioc ((x - 1) / a) ((X - 1) / a) := by
      apply (mem_quotient_Ioc_iff ha).mpr
      rw [hmul]
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hIoc' := Finset.mem_Ioc.mp hIoc
    have hyDiv : y ∣ a * ((y * k - 1) / a) + 1 := by
      rw [← predecessor_division_recovers hdiv (by omega)]
      exact Nat.dvd_mul_right _ _
    have hOne : 1 ≤ (y * k - 1) / a :=
      lt_of_le_of_lt (Nat.zero_le ((x - 1) / a)) hIoc'.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hOne, hIoc'.2.trans hH⟩, hIoc, hyDiv⟩
  · intro k hk k' hk' heq
    obtain ⟨hk, hkd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk', hkd'⟩ := Finset.mem_filter.mp hk'
    have hkn := (Finset.mem_Ioc.mp ((mem_quotient_Ioc_iff hy).mp hk)).1
    have hkn' := (Finset.mem_Ioc.mp ((mem_quotient_Ioc_iff hy).mp hk')).1
    have hprod : y * k = y * k' := by
      calc
        _ = a * ((y * k - 1) / a) + 1 := predecessor_division_recovers hkd (by omega)
        _ = a * ((y * k' - 1) / a) + 1 := congrArg (fun n : ℕ => a * n + 1) heq
        _ = _ := (predecessor_division_recovers hkd' (by omega)).symm
    exact mul_left_cancel₀ hy.ne' hprod
  · intro h hh
    obtain ⟨_, hhIoc, hyDiv⟩ := Finset.mem_filter.mp hh
    let k := (a * h + 1) / y
    have hprod : y * k = a * h + 1 := by
      simpa only [k, Nat.mul_comm y] using Nat.div_mul_cancel hyDiv
    have hInterval := Finset.mem_Ioc.mp ((mem_quotient_Ioc_iff ha).mp hhIoc)
    have hk : k ∈ Finset.Ioc (x / y) (X / y) := by
      apply (mem_quotient_Ioc_iff hy).mpr
      rw [hprod]
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hdiv : a ∣ y * k - 1 := by
      rw [hprod, Nat.add_sub_cancel]
      exact Nat.dvd_mul_right _ _
    refine ⟨k, Finset.mem_filter.mpr ⟨hk, hdiv⟩, ?_⟩
    rw [hprod, Nat.add_sub_cancel, Nat.mul_div_cancel_left h ha]
  · intro k hk
    obtain ⟨hk, hdiv⟩ := Finset.mem_filter.mp hk
    have hkn := (Finset.mem_Ioc.mp ((mem_quotient_Ioc_iff hy).mp hk)).1
    let h := (y * k - 1) / a
    have hrep : y * k = a * h + 1 := predecessor_division_recovers hdiv (by omega)
    have hreal : ((y * k : ℕ) : ℝ) = (a : ℝ) * (h : ℝ) + 1 := by exact_mod_cast hrep
    have hphase : α * ((y * k : ℕ) : ℝ) = α + α * (a : ℝ) * (h : ℝ) := by
      rw [hreal]
      ring
    change addPhase (α * ((y * k : ℕ) : ℝ)) * c h =
      addPhase α * (c h * addPhase (α * (a : ℝ) * (h : ℝ)))
    rw [hphase, addPhase_add]
    ring

theorem typeI_reindex {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) {x X H : ℕ} (hx : 1 ≤ x) (hxX : x ≤ X)
    (hy : ∀ i ∈ s, 0 < y i) (ha : ∀ a ∈ A, 0 < a) (hH : ∀ a ∈ A, (X - 1) / a ≤ H) :
    (∑ i ∈ s, W i * ∑ k ∈ Finset.Ioc (x / y i) (X / y i), markedConv A c α (y i * k)) =
      addPhase α * ∑ h ∈ Finset.Icc 1 H, c h * (∑ a ∈ A, ∑ i ∈ s,
        if h ∈ Finset.Ioc ((x - 1) / a) ((X - 1) / a) ∧ y i ∣ a * h + 1 then
          W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0) := by
  let Q := Finset.Icc 1 H
  let r (i : ι) (a h : ℕ) : ℂ :=
    if h ∈ Finset.Ioc ((x - 1) / a) ((X - 1) / a) ∧ y i ∣ a * h + 1 then
      addPhase α * (c h * addPhase (α * (a : ℝ) * (h : ℝ))) else 0
  calc
    _ = ∑ i ∈ s, W i * ∑ a ∈ A, ∑ k ∈
        (Finset.Ioc (x / y i) (X / y i)).filter (fun k => a ∣ y i * k - 1),
          addPhase (α * ((y i * k : ℕ) : ℝ)) * c ((y i * k - 1) / a) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp only [markedConv, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hdiv : a ∣ y i * k - 1 <;> simp [hdiv]
    _ = ∑ i ∈ s, W i * ∑ a ∈ A, ∑ h ∈ Q, r i a h := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply Finset.sum_congr rfl
      intro a hmem
      exact typeI_fixed_divisor_reindex hx hxX (ha a hmem) (hy i hi) (hH a hmem) c α
    _ = ∑ i ∈ s, ∑ a ∈ A, ∑ h ∈ Q, W i * r i a h := by
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ A, ∑ i ∈ s, ∑ h ∈ Q, W i * r i a h := Finset.sum_comm
    _ = ∑ a ∈ A, ∑ h ∈ Q, ∑ i ∈ s, W i * r i a h :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ h ∈ Q, ∑ a ∈ A, ∑ i ∈ s, W i * r i a h := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      unfold r
      split <;> ring

theorem markedBandPhase_eq_markedConv (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    {n Y : ℕ} (hn : 2 ≤ n) (hnY : n ≤ Y) (η α : ℝ) :
    markedBandPhase B I T Y η α n =
      markedConv (markingProducts B T) (markedBandCoeff B I T Y η) α n := by
  have hphase : addPhase (α * (n : ℝ)) =
      Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold addPhase
    congr 1
    push_cast
    ring
  rw [markedBandPhase_eq_coeff_sum B I T hn hnY η α, markedConv, hphase]

set_option maxHeartbeats 600000 in
theorem typeI_markedBandPhase_reindex {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    {B : ℕ → Finset ℕ} (hB : PrimeBands B) (I T : Finset ℕ) (η α : ℝ)
    {x X Y H : ℕ} (hx : 1 ≤ x) (hxX : x ≤ X) (hXY : X ≤ Y)
    (hy : ∀ i ∈ s, 0 < y i) (hH : ∀ a ∈ markingProducts B T, (X - 1) / a ≤ H) :
    (∑ i ∈ s, W i * ∑ k ∈ Finset.Ioc (x / y i) (X / y i), markedBandPhase B I T Y η α (y i * k)) =
      addPhase α * ∑ h ∈ Finset.Icc 1 H, markedBandCoeff B I T Y η h *
        (∑ a ∈ markingProducts B T, ∑ i ∈ s,
          if h ∈ Finset.Ioc ((x - 1) / a) ((X - 1) / a) ∧ y i ∣ a * h + 1 then
            W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0) := by
  have ha (a : ℕ) (haMem : a ∈ markingProducts B T) : 0 < a := by
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp haMem
    exact markedProduct_pos hB f
  calc
    _ = ∑ i ∈ s, W i * ∑ k ∈ Finset.Ioc (x / y i) (X / y i),
        markedConv (markingProducts B T) (markedBandCoeff B I T Y η) α (y i * k) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp ((mem_quotient_Ioc_iff (hy i hi)).mp hk)
      exact markedBandPhase_eq_markedConv B I T (by omega) (hnhi.trans hXY) η α
    _ = _ := typeI_reindex s y W (markingProducts B T) (markedBandCoeff B I T Y η) α hx hxX hy ha hH

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def typeIConvSum {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (x X : ℕ) : ℂ :=
  ∑ i ∈ s, W i * ∑ k ∈ Finset.Ioc (x / y i) (X / y i), markedConv A c α (y i * k)

def typeICofactorSum {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (x X H : ℕ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 H, c h * (∑ a ∈ A, ∑ i ∈ s,
    if h ∈ Finset.Ioc ((x - 1) / a) ((X - 1) / a) ∧ y i ∣ a * h + 1 then
      W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0)

private theorem markedConv_eq_sum_singleton (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (n : ℕ) :
    markedConv A c α n = ∑ a ∈ A, markedConv {a} c α n := by
  simp only [markedConv, Finset.sum_filter, Finset.sum_singleton, Finset.mul_sum]

theorem typeIConvSum_eq_sum_singleton {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (x X : ℕ) :
    typeIConvSum s y W A c α x X = ∑ a ∈ A, typeIConvSum s y W {a} c α x X := by
  calc
    _ = ∑ i ∈ s, ∑ k ∈ Finset.Ioc (x / y i) (X / y i), ∑ a ∈ A,
        W i * markedConv {a} c α (y i * k) := by
      simp only [typeIConvSum, markedConv_eq_sum_singleton A c α, Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ a ∈ A, ∑ k ∈ Finset.Ioc (x / y i) (X / y i),
        W i * markedConv {a} c α (y i * k) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a ∈ A, ∑ i ∈ s, ∑ k ∈ Finset.Ioc (x / y i) (X / y i),
        W i * markedConv {a} c α (y i * k) := Finset.sum_comm
    _ = _ := by simp only [typeIConvSum, Finset.mul_sum]

theorem sum_singleton_typeI_eq_cofactorSum {ι : Type*} (s : Finset ι) (y : ι → ℕ)
    (W : ι → ℂ) (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) {x X H : ℕ}
    (hx : 1 ≤ x) (hxX : x ≤ X) (hy : ∀ i ∈ s, 0 < y i)
    (ha : ∀ a ∈ A, 0 < a) (hH : ∀ a ∈ A, (X - 1) / a ≤ H) :
    (∑ a ∈ A, typeIConvSum s y W {a} c α x X) =
      addPhase α * typeICofactorSum s y W A c α x X H := by
  calc
    _ = typeIConvSum s y W A c α x X := (typeIConvSum_eq_sum_singleton s y W A c α x X).symm
    _ = _ := typeI_reindex s y W A c α hx hxX hy ha hH

set_option maxHeartbeats 600000 in
theorem typeI_markedBandPhase_eq_sum_singleton {ι : Type*} (s : Finset ι) (y : ι → ℕ)
    (W : ι → ℂ) (B : ℕ → Finset ℕ) (I T : Finset ℕ) (η α : ℝ)
    {x X Y : ℕ} (hx : 1 ≤ x) (hXY : X ≤ Y) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, W i * ∑ k ∈ Finset.Ioc (x / y i) (X / y i), markedBandPhase B I T Y η α (y i * k)) =
      ∑ a ∈ markingProducts B T, typeIConvSum s y W {a} (markedBandCoeff B I T Y η) α x X := by
  calc
    _ = typeIConvSum s y W (markingProducts B T) (markedBandCoeff B I T Y η) α x X := by
      unfold typeIConvSum
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk₀ := (Finset.mem_Ioc.mp hk).1
      have hk₁ := (Finset.mem_Ioc.mp hk).2
      have hlow := (Nat.div_lt_iff_lt_mul (hy i hi)).mp hk₀
      have hhigh := (Nat.le_div_iff_mul_le (hy i hi)).mp hk₁
      have hn₀ : 2 ≤ y i * k := by rw [Nat.mul_comm]; omega
      have hn₁ : y i * k ≤ Y := by rw [Nat.mul_comm]; exact hhigh.trans hXY
      exact markedBandPhase_eq_markedConv B I T hn₀ hn₁ η α
    _ = _ := typeIConvSum_eq_sum_singleton s y W (markingProducts B T) (markedBandCoeff B I T Y η) α x X

set_option maxHeartbeats 600000 in
theorem norm_typeI_markedBandPhase_le_dyadic {ι : Type*} (s : Finset ι) (y : ι → ℕ)
    (W : ι → ℂ) (B : ℕ → Finset ℕ) (I T : Finset ℕ) (η α : ℝ)
    {x X Y M : ℕ} (hx : 1 ≤ x) (hxX : x ≤ X) (hXY : X ≤ Y) (hy : ∀ i ∈ s, 0 < y i)
    (hM : 1 ≤ M) (hProduct : markingProducts B T ⊆ Finset.Icc 1 M)
    {R : ℝ} (hR : 0 ≤ R)
    (hblock : ∀ m : ℕ, 1 ≤ m → m ≤ M →
      (dyadicBandSlice (markingProducts B T) m).Nonempty →
        ‖typeICofactorSum s y W (dyadicBandSlice (markingProducts B T) m)
          (markedBandCoeff B I T Y η) α x X (dyadicCofactorCap X m)‖ ≤ R) :
    ‖∑ i ∈ s, W i * ∑ k ∈ Finset.Ioc (x / y i) (X / y i),
        markedBandPhase B I T Y η α (y i * k)‖ ≤ R * (1 + Real.log (M : ℝ) / Real.log 2) := by
  let A := markingProducts B T
  let c := markedBandCoeff B I T Y η
  let f (a : ℕ) := typeIConvSum s y W {a} c α x X
  have hfull := typeI_markedBandPhase_eq_sum_singleton s y W B I T η α hx hXY hy
  rw [hfull]
  change ‖∑ a ∈ A, f a‖ ≤ R * (1 + Real.log (M : ℝ) / Real.log 2)
  refine norm_sum_le_dyadic f hM hProduct ?_
  intro m hm₀ hm₁
  let S := dyadicBandSlice A m
  change ‖∑ a ∈ S, f a‖ ≤ R
  by_cases hS : S.Nonempty
  · have ha (a : ℕ) (haMem : a ∈ S) : 0 < a :=
      (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_inter.mp haMem).2).1
    have hH (a : ℕ) (haMem : a ∈ S) : (X - 1) / a ≤ dyadicCofactorCap X m :=
      div_pred_le_dyadicCofactorCap_of_mem haMem
    calc
      _ = ‖addPhase α * typeICofactorSum s y W S c α x X (dyadicCofactorCap X m)‖ :=
        congrArg norm (sum_singleton_typeI_eq_cofactorSum s y W S c α hx hxX hy ha hH)
      _ = ‖typeICofactorSum s y W S c α x X (dyadicCofactorCap X m)‖ := by
        rw [norm_mul, norm_addPhase, one_mul]
      _ ≤ R := hblock m hm₀ hm₁ hS
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa only [hEmpty, Finset.sum_empty, norm_zero] using hR

end

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset
open scoped BigOperators Classical

set_option maxRecDepth 2500 in
private theorem typeI_diagonal_save {x m H : ℝ} {D : ℕ}
    (hx : 1 ≤ x) (hl : 8 ≤ Real.log x) (hD : 1 ≤ D) (hdx : ((D ^ 2 : ℕ) : ℝ) ≤ x)
    (hm : Real.log x ^ (1 + 2 * 64 + 24 : ℕ) ≤ m) (hh : 0 ≤ H) (hmh : m * H ≤ 4 * x) :
    H * (1 + Real.log ((D ^ 2 : ℕ) : ℝ)) ^ (2 ^ (2 * 2 + 2) : ℕ) ≤
      x / Real.log x ^ (24:ℕ) := by
  let L := Real.log x
  change 8 ≤ L at hl
  have hl0 : 0 < L := by linarith
  have hD1 : 1 ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hD
  have hlog := Real.log_le_log (zero_lt_one.trans_le hD1) hdx
  have hlog0 := Real.log_nonneg hD1
  have h1 : 1 + Real.log ((D ^ 2 : ℕ) : ℝ) ≤ L ^ 2 := by
    change _ ≤ L at hlog
    nlinarith only [hl,hlog]
  have hbound : (4 * (L ^ 2) ^ (64:ℕ)) * L ^ (24:ℕ) ≤ m := by
    refine le_trans ?_ hm
    rw [pow_add L (1 + 2 * 64) 24, pow_add L 1 (2 * 64),pow_one,pow_mul]
    gcongr
    linarith only [hl]
  have hb := mul_le_mul_of_nonneg_right hbound hh
  change H * (1 + Real.log ((D ^ 2 : ℕ) : ℝ)) ^ (64:ℕ) ≤ x / L ^ (24:ℕ)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ H * (L ^ 2) ^ (64:ℕ) * L ^ (24:ℕ) := by gcongr
    _ = ((4 * (L ^ 2) ^ (64:ℕ)) * L ^ (24:ℕ) * H) / 4 := by ring
    _ ≤ (4 * x) / 4 := div_le_div_of_nonneg_right (hb.trans hmh) (by norm_num)
    _ = x := by ring

private theorem typeI_square_save {x L : ℝ} (hx : 0 < x) (hl : 8 ≤ L) :
    8 * x * (1 + L) ^ 2 * (x / L ^ (24:ℕ) + x / L ^ (24:ℕ)) ≤
      (x / L ^ (10:ℕ)) ^ 2 := by
  have hl0 : 0 < L := by linarith
  have h : 8 * (1 + L) ^ 2 * 2 ≤ L ^ 4 := by
    have hb : 4 * (1 + L) ≤ L ^ 2 := by nlinarith
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (1 + L)) hb 2]
  calc
    _ = (8 * (1 + L) ^ 2 * 2) * (x ^ 2 / L ^ (24:ℕ)) := by ring
    _ ≤ L ^ 4 * (x ^ 2 / L ^ (24:ℕ)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

theorem typeI_cofactor_saving :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x : ℕ in atTop, ∀ α : ℝ, TypeIApproximation x (Real.log x ^ A) α →
      ∀ (m D X : ℕ), 1 ≤ m → 1 ≤ D →
      Real.log (x : ℝ) ^ (1 + 2 * 64 + 24 : ℕ) ≤ (m : ℝ) →
      ((m * D ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ (9/10 : ℝ) →
      D ^ 2 ≤ dyadicCofactorCap X m → m * dyadicCofactorCap X m ≤ 4 * x →
      ∀ {ι : Type} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ) (Aset : Finset ℕ) (c : ℕ → ℂ),
      (∀ i ∈ s, 0 < y i ∧ y i ≤ D) →
      (∀ d : ℕ, 1 ≤ d → ∑ i ∈ s.filter (fun i => y i = d), ‖W i‖ ≤
        (1 + Real.log x) * (d.divisors.card : ℝ) ^ 2) →
      (∀ h : ℕ, ‖c h‖ ≤ 1) →
      ‖typeICofactorSum s y W (dyadicBandSlice Aset m) c α x X (dyadicCofactorCap X m)‖ ≤
        (x : ℝ) / Real.log (x : ℝ) ^ (10 : ℕ) := by
  obtain ⟨A,hA,hfreq⟩ := typeI_distance_saving 7 24
  refine ⟨A,hA,?_⟩
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hfreq,hlog.eventually_ge_atTop 8,eventually_ge_atTop (1 : ℕ)]
    with x hp hL hx α ha m D X hm hd hlarge hscale hDH hMH ι s y W Aset c hy hw hc
  let H := dyadicCofactorCap X m
  have hmx : (m : ℝ) * H ≤ 4 * (x : ℝ) := by exact_mod_cast hMH
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx1
  have hdx : ((D ^ 2 : ℕ) : ℝ) ≤ x := by
    calc
      _ ≤ ((m * D ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hm
      _ ≤ _ := hscale.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hdiag := typeI_diagonal_save hx1 hL hd hdx hlarge (Nat.cast_nonneg H) hmx
  have hoff := hp (m * D ^ 2) hscale α ha
  have hsub : dyadicBandSlice Aset m ⊆ Icc 1 m := by
    intro a h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_inter.mp h).2
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hb := typeI_marked_kernel_sq_bound α (x:ℝ) m H D 2
    (dyadicBandSlice Aset m) s W y (fun a => (x-1)/a) (fun a => (X-1)/a)
    c hx0.le (by linarith : 0 ≤ 1 + Real.log (x:ℝ)) hm hd hsub hmx hDH hy
    (fun _ h => div_pred_le_dyadicCofactorCap_of_mem h) (fun h _ => hc h) hw
  apply le_of_sq_le_sq _ (by positivity)
  exact hb.trans ((mul_le_mul_of_nonneg_left (add_le_add hdiag hoff)
    (by positivity)).trans (typeI_square_save hx0 hL))

theorem typeICofactorSum_normalize {ι : Type} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (A : Finset ℕ) (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ) (η α : ℝ) (x X H : ℕ) :
    ‖typeICofactorSum s y W A (markedBandCoeff B I T Y η) α x X H‖ =
      (1 + |CI Y η|) *
      ‖typeICofactorSum s y W A (normalizedMarkedBandCoeff B I T Y η) α x X H‖ := by
  have hcR : 0 < 1 + |CI Y η| := by positivity
  have hc : ((1 + |CI Y η| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
  have h : typeICofactorSum s y W A (markedBandCoeff B I T Y η) α x X H =
      ((1 + |CI Y η| : ℝ) : ℂ) *
      typeICofactorSum s y W A (normalizedMarkedBandCoeff B I T Y η) α x X H := by
    unfold typeICofactorSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, normalizedMarkedBandCoeff,mul_div_cancel₀ _ hc]
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcR]

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset
open scoped BigOperators Classical

private theorem typeI_dyadic_cost {x M : ℕ} (hM : 1 ≤ M) (hmx : M ≤ x)
    (hl : 1 ≤ Real.log (x : ℝ)) (h2 : 1 + 1 / Real.log 2 ≤ Real.log (x : ℝ)) (C : ℝ)
    (hc : 0 ≤ C) :
    C * ((x:ℝ) / Real.log x ^ (10:ℕ)) * (1 + Real.log M / Real.log 2) ≤
      C * ((x:ℝ) / Real.log x ^ (8:ℕ)) := by
  have hL : 0 < Real.log (x : ℝ) := by linarith
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < M by omega))
    (Nat.cast_le.mpr hmx : (M:ℝ) ≤ x)
  have hcost := (add_le_add le_rfl (div_le_div_of_nonneg_right hlog
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)).trans (dyadic_cost_le hl h2)
  refine (mul_le_mul_of_nonneg_left hcost (by positivity :
    0 ≤ C * ((x:ℝ) / Real.log x ^ (10:ℕ)))).trans_eq ?_
  field_simp

set_option maxHeartbeats 700000 in
theorem exists_minorIReady : ∃ A : ℝ, 1 ≤ A ∧ MinorIReady A := by
  obtain ⟨A,ha,hco⟩ := typeI_cofactor_saving
  refine ⟨A,ha,?_⟩
  intro κ hκ hκ₁ N
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hco, eventually_typeIScales hκ hκ₁ N,
    eventually_exp_bandWidth_le_of_dyadicBandSlice_nonempty hκ hκ₁ N,
    hlog.eventually (polylog_le_band hκ (1 + 2 * 64 + 24)),
    hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (1 + 1 / Real.log 2),
    eventually_ge_atTop (1:ℕ)] with x hs hscale hlow hpow hl h2 hx
  intro X Y hxX hX hXY T hT hne η α hα ι s y W hy hw
  obtain ⟨hD,hM,hmx,hprod,hbound⟩ := hscale
  let B := localBands κ x
  let C := 1 + |CI Y η|
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hl0 : 0 < Real.log (x:ℝ) := by linarith
  have hR : 0 ≤ C * ((x:ℝ) / Real.log x ^ (10:ℕ)) := by positivity
  refine le_trans (norm_typeI_markedBandPhase_le_dyadic s y W B (range N) T η α
    hx hxX hXY (fun i hi => (hy i hi).1) hM (hprod T hT hne) hR ?_)
    (typeI_dyadic_cost hM hmx hl h2 C hc)
  intro m hm hmM hnon
  obtain ⟨hmd,hDH,hMH⟩ := hbound X (mem_Icc.mpr ⟨hxX,hX⟩) m (mem_Icc.mpr ⟨hm,hmM⟩)
  rw [typeICofactorSum_normalize]
  apply mul_le_mul_of_nonneg_left _ hc
  exact hs α hα m (typeICut κ x) X hm hD (hpow.trans (hlow T hT hne m hnon))
    hmd hDH hMH s y W (markingProducts B T)
    (normalizedMarkedBandCoeff B (range N) T Y η) hy hw
    (norm_normalizedMarkedBandCoeff_le_one B (range N) T Y η)

end SmoothPred

end


section
namespace SmoothPred
open Filter

theorem minor_ready_mono {A B : ℝ} (h : MinorIReady A) (hab : A ≤ B) : MinorIReady B := by
  intro κ hκ hk N
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h κ hκ hk N, hl.eventually_ge_atTop 1] with x hx hlog
  intro X Y hxX hX hY T hT ht η α ha
  apply hx X Y hxX hX hY T hT ht η α
  obtain ⟨b,r,hr,hcop,hlo,hhi,he⟩ := ha
  have hm := Real.rpow_le_rpow_of_exponent_le hlog hab
  have hp : 0 < Real.log x := by linarith
  exact ⟨b,r,hr,hcop,hm.trans hlo,hhi.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hm),he⟩

theorem uniform_rect {η : ℝ} (A₀ : ℝ)
    (major : ∀ A : ℝ, A₀ ≤ A → ∃ K : ℕ, ∃ κ ∈ Set.Ioo (0 : ℝ) 1, MajorArcAssembly η κ K A)
    (transition : ∀ A : ℝ, A₀ ≤ A → ∃ K : ℕ, 1 ≤ K ∧
      RectSmall η (1/10) K (TransitionZone A) (77/100))
    (deep : ∀ A : ℝ, A₀ ≤ A → ∃ K : ℕ, 1 ≤ K ∧
      RectSmall η (1/200) K (DeepZone A) (77/100)) :
    Small (fun Y a => ‖mangoldtSum Y η a‖) := by
  obtain ⟨B,hB,hb⟩ := exists_minorIReady
  let A := max A₀ B
  have hA : A₀ ≤ A := le_max_left _ _
  have hbA : B ≤ A := le_max_right _ _
  obtain ⟨K,κ,hκ,hm⟩ := major A hA
  obtain ⟨J,hJ,hj⟩ := transition A hA
  obtain ⟨I,hI,hi⟩ := deep A hA
  have h : ZoneAssembly η A K κ J (1/10) (77/100) I (1/200) (77/100) :=
    ⟨hm,far_box_of_rect hj,far_box_of_rect hi⟩
  exact uniform_of_zoneAssembly (hB.trans hbA) hκ (by constructor <;> norm_num)
    (by constructor <;> norm_num) (minor_ready_mono hb hbA) h
    (by norm_num) (by norm_num) hJ (by norm_num) (by norm_num) hI

end SmoothPred

end


section
namespace SmoothPred
open Finset ArithmeticFunction
noncomputable section

def markGamma (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ) (η : ℝ) (h : ℕ) : ℂ :=
  if 1 ≤ h ∧ h ≤ Y then
    ((markingWeight B I T h * (F Y η h - CI Y η) : ℝ) : ℂ) else 0

theorem gamma_bound (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ) (η : ℝ) (h : ℕ) :
    ‖markGamma B I T Y η h‖ ≤ 1 + |CI Y η| := by
  unfold markGamma
  split
  · rename_i h1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_markingWeight_mul_centered_le B I T h1.1 h1.2 η
  · rw [norm_zero]; positivity

def markConv (A : Finset ℕ) (γ : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ d ∈ A.filter (fun d => d ∣ j), γ (j / d)

theorem marked_eq_conv (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ) (η t : ℝ)
    {j : ℕ} (hj : 2 ≤ j) (hY : ∀ d ∈ markingProducts B T, j ≤ d * Y) :
    markedBandPhase B I T Y η t j =
      addPhase (t * j) * markConv (markingProducts B T) (markGamma B I T Y η) (j-1) := by
  rw [markedBandPhase_eq_sum_products, markConv, mul_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd,hdv⟩ := mem_filter.mp hd
  have hpos : 0 < j-1 := by omega
  have hd0 := Nat.pos_of_dvd_of_pos hdv hpos
  have hmul := Nat.mul_div_cancel' hdv
  have hlo : 1 ≤ (j-1)/d := Nat.div_pos (Nat.le_of_dvd hpos hdv) hd0
  have hhi : (j-1)/d ≤ Y := le_of_mul_le_mul_left
    (by rw [hmul]; exact (Nat.sub_le _ _).trans (hY d hd)) hd0
  rw [markGamma, if_pos ⟨hlo,hhi⟩, addPhase, mul_assoc (2 * Real.pi) t]

def rectLeft (κ : ℝ) (x : ℕ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  if vaughanCut x < m then a m * ((moebius m : ℤ) : ℂ) * rough (roughCut κ x) m else 0

def rectRight (κ : ℝ) (x : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if vaughanCut x < n then b n * (vaughanTail (vaughanCut x) n : ℂ) * rough (roughCut κ x) n else 0

theorem rect_left_bound (κ : ℝ) (x : ℕ) (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ = 1) (m : ℕ) :
    ‖rectLeft κ x a m‖ ≤ 1 := by
  have h : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
  unfold rectLeft rough
  split_ifs <;> simp [ha]
  simpa using h

theorem rect_right_bound (κ : ℝ) (x : ℕ) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ = 1)
    {n : ℕ} (hn : 1 ≤ n) : ‖rectRight κ x b n‖ ≤ Real.log n := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  unfold rectRight rough
  split_ifs <;> simp [hb, abs_of_nonneg (vaughanTail_nonneg _ _), vaughanTail_le_log, hlog]

theorem rect_term_conv {κ : ℝ} {x Y m n : ℕ} (I T : Finset ℕ) (η t : ℝ) (a b : ℕ → ℂ)
    (hx : 1 ≤ x) (hy : x ≤ Y) (hmn : m*n ≤ 8*x)
    (hd : ∀ d ∈ markingProducts (localBands κ x) T, 8 ≤ d) :
    a m * b n * rectTerm κ x (markedBandPhase (localBands κ x) I T Y η t) (m,n) =
      rectLeft κ x a m * rectRight κ x b n * addPhase (t * ((m*n : ℕ) : ℝ)) *
        markConv (markingProducts (localBands κ x) T)
          (markGamma (localBands κ x) I T Y η) (m*n-1) := by
  simp only [rectTerm, rectLeft, rectRight]
  by_cases hm : vaughanCut x < m
  · by_cases hn : vaughanCut x < n
    · have hv : 1 ≤ vaughanCut x := Nat.le_floor
        (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ x by exact_mod_cast hx) (by norm_num : (0 : ℝ) ≤ 1/5))
      have hj : 2 ≤ m*n := by
        exact (show 2 ≤ 2*2 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
      have hdY : ∀ d ∈ markingProducts (localBands κ x) T, m*n ≤ d * Y :=
        fun d h => hmn.trans (Nat.mul_le_mul (hd d h) hy)
      rw [if_pos (And.intro hm hn), if_pos hm, if_pos hn, marked_eq_conv _ _ _ _ _ _ hj hdY]
      ring
    · simp [hn]
  · simp [hm]

end
end SmoothPred

end


section
open Finset
open scoped BigOperators

namespace SmoothPred.TransitionMarkFibre

noncomputable section

variable {P : Type*}




def fibre (S : Finset P) (A : Finset ℕ) (m : P → ℕ) (z : P → ℕ → ℂ) (h : ℕ) : ℂ :=
  ∑ p ∈ S, ∑ d ∈ A, if d * h + 1 = m p then z p d else 0

theorem atMostOne {d h j n : ℕ} (hd : 0 < d)
    (hh : d*h+1 = n) (hj : d*j+1 = n) : h = j := by
  apply Nat.eq_of_mul_eq_mul_left hd
  omega



theorem regroup (S : Finset P) (A : Finset ℕ) (m : P → ℕ)
    (z : P → ℕ → ℂ) (g : ℕ → ℂ) {B H : ℕ} (hB : 0 < B)
    (hd : ∀ d ∈ A, B ≤ d)
    (hm : ∀ p ∈ S, 2 ≤ m p ∧ m p ≤ B*H+1) :
    (∑ p ∈ S, ∑ d ∈ A.filter (fun d => d ∣ m p - 1),
      g ((m p - 1) / d) * z p d) =
    ∑ h ∈ Icc 1 H, g h * fibre S A m z h := by
  classical
  unfold fibre
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [Finset.sum_comm, Finset.sum_filter]
  apply sum_congr rfl
  intro d hda
  have hdp : 0 < d := hB.trans_le (hd d hda)
  obtain ⟨hmlo, hmhi⟩ := hm p hp
  by_cases hv : d ∣ m p - 1
  · have hmul := Nat.mul_div_cancel' hv
    have he : d * ((m p - 1) / d) + 1 = m p := by omega
    have hq1 : 1 ≤ (m p - 1) / d := by
      have hh := Nat.div_pos (Nat.le_of_dvd (by omega) hv) hdp
      omega
    have hq2 : (m p - 1) / d ≤ H := by
      by_contra! hn
      have hlt := Nat.mul_lt_mul_of_pos_left hn hdp
      have hle := Nat.mul_le_mul_right H (hd d hda)
      omega
    rw [ite_eq_left hv]
    symm
    rw [Finset.sum_eq_single_of_mem ((m p - 1) / d) (Finset.mem_Icc.mpr ⟨hq1, hq2⟩)]
    · simp [he]
    · intro h hh hne
      rw [ite_eq_right (fun hh' => hne (atMostOne hdp hh' he)), mul_zero]
  · rw [ite_eq_right hv]
    symm
    apply sum_eq_zero
    intro h hh
    have he : d * h + 1 ≠ m p := by
      intro he
      apply hv
      refine ⟨h, ?_⟩
      omega
    rw [ite_eq_right he, mul_zero]



theorem fibre_sq (S : Finset P) (A : Finset ℕ) (m : P → ℕ)
    (z : P → ℕ → ℂ) (h : ℕ) :
    (‖fibre S A m z h‖ ^ 2 : ℝ) =
      (∑ p ∈ S, ∑ d ∈ A, ∑ q ∈ S, ∑ e ∈ A,
        if d*h+1 = m p ∧ e*h+1 = m q then z p d * star (z q e) else 0).re := by
  classical
  have hp := Complex.mul_conj (fibre S A m z h)
  rw [← Complex.sq_norm] at hp
  have hre := congrArg Complex.re hp
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  unfold fibre
  change ((∑ p ∈ S, ∑ d ∈ A, if d * h + 1 = m p then z p d else 0) *
    (starRingEnd ℂ) (∑ q ∈ S, ∑ e ∈ A, if e * h + 1 = m q then z q e else 0)).re = _
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply congrArg Complex.re
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro e he
  by_cases h1 : d*h+1 = m p <;> by_cases h2 : e*h+1 = m q <;>
    simp [h1,h2]




theorem cauchy (S : Finset P) (A : Finset ℕ) (m : P → ℕ)
    (z : P → ℕ → ℂ) (g : ℕ → ℂ) {B H : ℕ} (hB : 0 < B)
    (hd : ∀ d ∈ A, B ≤ d)
    (hm : ∀ p ∈ S, 2 ≤ m p ∧ m p ≤ B*H+1)
    {G : ℝ} (hg : ∀ h ∈ Icc 1 H, ‖g h‖ ≤ G) :
    ‖∑ p ∈ S, ∑ d ∈ A.filter (fun d => d ∣ m p - 1),
      g ((m p - 1) / d) * z p d‖ ^ 2 ≤
    (H : ℝ) * G ^ 2 * ∑ h ∈ Icc 1 H, ‖fibre S A m z h‖ ^ 2 := by
  classical
  rw [regroup S A m z g hB hd hm]
  have hnorm := norm_sum_le (Icc 1 H) (fun h => g h * fibre S A m z h)
  simp_rw [norm_mul] at hnorm
  have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 H) (fun h => ‖g h‖)
    (fun h => ‖fibre S A m z h‖)
  have hcoef : (∑ h ∈ Icc 1 H, ‖g h‖ ^ 2) ≤ (H : ℝ) * G ^ 2 := by
    calc
      _ ≤ ∑ h ∈ Icc 1 H, G ^ 2 :=
        sum_le_sum fun h hh => pow_le_pow_left₀ (norm_nonneg _) (hg h hh) 2
      _ = _ := by simp [Nat.card_Icc]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right hcoef (sum_nonneg fun _ _ => sq_nonneg _)))

end

end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre

open Finset
open scoped BigOperators Classical

noncomputable section


def rectSupport (x M N : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (M / 2) M ×ˢ Ioc (N / 2) N).filter
    (fun p => vaughanCut x < p.1 ∧ vaughanCut x < p.2)

private theorem cut_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ vaughanCut x := by
  exact Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ x by exact_mod_cast hx) (by norm_num : (0 : ℝ) ≤ 1/5))

private theorem two_le_product {x M N : ℕ} (hx : 1 ≤ x)
    {p : ℕ × ℕ} (hp : p ∈ rectSupport x M N) : 2 ≤ p.1*p.2 := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hv := cut_pos hx
  exact (show 2 ≤ 2*2 by decide).trans (Nat.mul_le_mul (by omega) (by omega))

private theorem product_le_box {x M N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ rectSupport x M N) : p.1*p.2 ≤ M*N := by
  have hs := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  exact Nat.mul_le_mul (Finset.mem_Ioc.mp hs.1).2 (Finset.mem_Ioc.mp hs.2).2



def rectCoefficient (κ : ℝ) (x : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (p : ℕ × ℕ) (d : ℕ) : ℂ :=
  rectLeft κ x a p.1 * rectRight κ x b p.2 *
    addPhase (t * ((p.1*p.2 : ℕ) : ℝ)) * ξ d


def rectanglePiece (κ : ℝ) (x Y M N : ℕ) (I T A : Finset ℕ) (η t : ℝ)
    (a b ξ : ℕ → ℂ) : ℂ :=
  ∑ p ∈ rectSupport x M N, ∑ d ∈ A.filter (fun d => d ∣ p.1*p.2 - 1),
    markGamma (localBands κ x) I T Y η ((p.1*p.2-1)/d) *
      rectCoefficient κ x t a b ξ p d



theorem rect_eq_full_piece (κ : ℝ) {x Y M N : ℕ} (I T : Finset ℕ) (η t : ℝ)
    (a b : ℕ → ℂ) (hx : 1 ≤ x) (hy : x ≤ Y) (hMN : M*N ≤ 8*x)
    (hd : ∀ d ∈ markingProducts (localBands κ x) T, 8 ≤ d) :
    (∑ p ∈ (Ioc (M/2) M ×ˢ Ioc (N/2) N), a p.1 * b p.2 *
      rectTerm κ x (markedBandPhase (localBands κ x) I T Y η t) p) =
    rectanglePiece κ x Y M N I T (markingProducts (localBands κ x) T) η t
      a b (fun _ => 1) := by
  classical
  symm
  trans (∑ p ∈ rectSupport x M N, a p.1 * b p.2 *
      rectTerm κ x (markedBandPhase (localBands κ x) I T Y η t) p)
  · unfold rectanglePiece
    apply sum_congr rfl
    intro p hp
    rw [rect_term_conv I T η t a b hx hy ((product_le_box hp).trans hMN) hd, markConv, Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    unfold rectCoefficient
    ring
  · apply sum_subset (Finset.filter_subset _ _)
    intro p hp hnp
    have hbad : ¬ (vaughanCut x < p.1 ∧ vaughanCut x < p.2) := by
      exact fun h => hnp (mem_filter.mpr ⟨hp, h⟩)
    simp [rectTerm, hbad]




theorem rectanglePiece_cauchy (κ : ℝ) {x Y M N : ℕ}
    (I T A : Finset ℕ) (η t : ℝ) (a b ξ : ℕ → ℂ)
    (hx : 1 ≤ x) {B H : ℕ} (hB : 0 < B) (hd : ∀ d ∈ A, B ≤ d)
    (hH : M*N ≤ B*H+1) :
    ‖rectanglePiece κ x Y M N I T A η t a b ξ‖ ^ 2 ≤
    (H : ℝ) * (1 + |CI Y η|) ^ 2 * ∑ h ∈ Icc 1 H,
      ‖fibre (rectSupport x M N) A (fun p => p.1*p.2)
        (rectCoefficient κ x t a b ξ) h‖ ^ 2 := by
  unfold rectanglePiece
  exact cauchy (rectSupport x M N) A (fun p => p.1*p.2)
    (rectCoefficient κ x t a b ξ) (markGamma (localBands κ x) I T Y η) hB hd
    (fun p hp => ⟨two_le_product hx hp, (product_le_box hp).trans hH⟩)
    (fun h _ => gamma_bound (localBands κ x) I T Y η h)

end

end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D5
open scoped BigOperators Classical
noncomputable section


def liftPoint (D b m s : ℕ) : Point := ((D:ℤ) * b * m, (s:ℤ))

def detGate (D a b : ℕ) (p q : ℕ × ℕ) : Prop :=
  crossV (liftPoint D b p.1 q.2) (liftPoint D a q.1 p.2) =
    ((D*b : ℕ):ℤ) - ((D*a : ℕ):ℤ)

theorem detGate_iff {D a b : ℕ} {p q : ℕ × ℕ} (hD : 0 < D)
    (hp : 2 ≤ p.1*p.2) (hq : 2 ≤ q.1*q.2) :
    detGate D a b p q ↔ b * (p.1*p.2-1) = a * (q.1*q.2-1) := by
  have hd : (D:ℤ) ≠ 0 := by positivity
  have h₁ : 1 ≤ p.1*p.2 := by omega
  have h₂ : 1 ≤ q.1*q.2 := by omega
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [detGate, crossV, liftPoint, Nat.cast_mul, Nat.cast_sub h₁,
    Nat.cast_sub h₂, Nat.cast_one]
  constructor
  · intro h
    apply mul_left_cancel₀ hd
    linear_combination h
  · intro h
    linear_combination (D:ℤ) * h



theorem commonIndex_iff {D a b H : ℕ} {p q : ℕ × ℕ} (hD : 0 < D)
    (ha : 0 < a) (hp : 2 ≤ p.1*p.2) (hq : 2 ≤ q.1*q.2)
    (hH : p.1*p.2 ≤ a*H+1) :
    (∃ h ∈ Icc 1 H, a*h+1 = p.1*p.2 ∧ b*h+1 = q.1*q.2) ↔
      detGate D a b p q ∧ (a.Coprime b ∨ a ∣ p.1*p.2-1) := by
  rw [detGate_iff hD hp hq]
  constructor
  · rintro ⟨h, _, h₁, h₂⟩
    rw [← h₁, ← h₂, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact ⟨by ring, Or.inr (dvd_mul_right a h)⟩
  · rintro ⟨he, hos⟩
    have hd : a ∣ p.1*p.2-1 := hos.elim
      (fun hc => hc.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right a (q.1*q.2-1))) id
    obtain ⟨h, hh⟩ := hd
    rw [hh, mul_left_comm] at he
    have hb := Nat.eq_of_mul_eq_mul_left ha he
    have hlo : 1 ≤ h := by
      by_contra! hlt
      have : h = 0 := by omega
      simp [this] at hh
      omega
    have hhi : h ≤ H := by
      by_contra! hlt
      have := Nat.mul_lt_mul_of_pos_left hlt ha
      omega
    exact ⟨h, mem_Icc.mpr ⟨hlo,hhi⟩, by omega, by omega⟩

theorem elimIndex {D a b H : ℕ} {p q : ℕ × ℕ} (hD : 0 < D)
    (ha : 0 < a) (hp : 2 ≤ p.1*p.2) (hq : 2 ≤ q.1*q.2)
    (hH : p.1*p.2 ≤ a*H+1) (w : ℂ) :
    (∑ h ∈ Icc 1 H, if a*h+1 = p.1*p.2 ∧ b*h+1 = q.1*q.2 then w else 0) =
      if detGate D a b p q ∧ (a.Coprime b ∨ a ∣ p.1*p.2-1) then w else 0 := by
  split
  · rename_i hex
    obtain ⟨h, hm, he⟩ := (commonIndex_iff hD ha hp hq hH).mpr hex
    rw [sum_eq_single_of_mem h hm, if_pos he]
    intro j _ hne
    exact if_neg (fun hj => hne (atMostOne ha hj.1 he.1))
  · rename_i hno
    exact sum_eq_zero fun h hh => if_neg fun he => hno ((commonIndex_iff hD ha hp hq hH).mp ⟨h,hh,he⟩)




def liftedSquare (S : Finset (ℕ × ℕ)) (A : Finset ℕ)
    (z : ℕ × ℕ → ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ p ∈ S, ∑ a ∈ A, ∑ q ∈ S, ∑ b ∈ A,
    if detGate D a b p q ∧ (a.Coprime b ∨ a ∣ p.1*p.2-1) then
      z p a * star (z q b) else 0

theorem fibre_sq_lift (S : Finset (ℕ × ℕ)) (A : Finset ℕ)
    (z : ℕ × ℕ → ℕ → ℂ) {D B H : ℕ} (hD : 0 < D) (hB : 0 < B)
    (hd : ∀ a ∈ A, B ≤ a)
    (hm : ∀ p ∈ S, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1) :
    (∑ h ∈ Icc 1 H, ‖fibre S A (fun p => p.1*p.2) z h‖ ^ 2) =
      (liftedSquare S A z D).re := by
  simp_rw [fibre_sq]
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  unfold liftedSquare
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact elimIndex hD (hB.trans_le (hd a ha)) (hm p hp).1 (hm q hq).1
    ((hm p hp).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right H (hd a ha)) 1)) _



theorem rectanglePiece_det (κ : ℝ) {x Y M N : ℕ}
    (I T A : Finset ℕ) (η t : ℝ) (a b ξ : ℕ → ℂ)
    (hx : 1 ≤ x) {D B H : ℕ} (hD : 0 < D) (hB : 0 < B)
    (hd : ∀ d ∈ A, B ≤ d) (hH : M*N ≤ B*H+1) :
    ‖rectanglePiece κ x Y M N I T A η t a b ξ‖ ^ 2 ≤
    (H : ℝ) * (1 + |CI Y η|) ^ 2 *
      (liftedSquare (rectSupport x M N) A (rectCoefficient κ x t a b ξ) D).re := by
  have hm : ∀ p ∈ rectSupport x M N, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1 := by
    intro p hp
    obtain ⟨hb₀,hv⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp hb₀
    have hv₁ : 1 ≤ vaughanCut x := Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ x by exact_mod_cast hx) (by norm_num : (0 : ℝ) ≤ 1/5))
    exact ⟨(show 2 ≤ 2*2 by decide).trans (Nat.mul_le_mul (by omega) (by omega)),
      (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans hH⟩
  rw [← fibre_sq_lift _ _ _ hD hB hd hm]
  exact rectanglePiece_cauchy κ I T A η t a b ξ hx hB hd hH

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset Fintype
open scoped BigOperators Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allPads (s : ι → Finset ℕ) (J : ℕ) :=
  piFinset (fun i => piFinset (fun _ : Fin J => s i))

def padBad (F : ι → Finset ℕ) {J : ℕ} (z : ι → Fin J → ℕ) : Prop :=
  ∃ i, (∃ j k, j < k ∧ z i j = z i k) ∨ (∃ j, z i j ∈ F i)

def padD {J : ℕ} (z : ι → Fin J → ℕ) : ℕ := ∏ i, ∏ j, z i j

def padW (μ : ι → ℕ → ℝ) {J : ℕ} (z : ι → Fin J → ℕ) : ℝ :=
  ∏ i, ∏ j, μ i (z i j)

def padCost (s F : ι → Finset ℕ) (μ : ι → ℕ → ℝ) (J : ℕ) : ℝ :=
  ∑ i, (((J.choose 2 : ℕ) : ℝ) * (∑ p ∈ s i, (μ i p)^2) +
      (J : ℝ) * ∑ p ∈ F i, μ i p)

def padTerm (s F : ι → Finset ℕ) (μ : ι → ℕ → ℝ) (J a b : ℕ)
    (p q : ℕ × ℕ) (w : ℂ) : ℂ :=
  ∑ z ∈ (allPads s J).filter (fun z => ¬ padBad F z),
    (padW μ z : ℂ) * (if detGate (padD z) a b p q then w else 0)

theorem pad_pos {s : ι → Finset ℕ} {J : ℕ}
    (hs : ∀ i u, u ∈ s i → 0 < u)
    {z : ι → Fin J → ℕ} (hz : z ∈ allPads s J) : 0 < padD z := by
  exact prod_pos fun i _ => prod_pos fun j _ => hs i _
    (mem_piFinset.mp (mem_piFinset.mp hz i) j)



theorem padded_det_cost (s F : ι → Finset ℕ) (μ : ι → ℕ → ℝ) (J : ℕ)
    (hs : ∀ i u, u ∈ s i → 0 < u) (hF : ∀ i, F i ⊆ s i)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    {a b : ℕ} {p q : ℕ × ℕ} (hp : 2 ≤ p.1*p.2) (hq : 2 ≤ q.1*q.2)
    (w : ℂ) :
    ‖(if detGate 1 a b p q then w else 0) - padTerm s F μ J a b p q w‖ ≤
      padCost s F μ J * ‖if detGate 1 a b p q then w else 0‖ := by
  let T := allPads s J
  let g := fun z : ι → Fin J → ℕ => padBad F z
  let u := if detGate 1 a b p q then w else 0
  have hall : (∑ z ∈ T, padW μ z) = 1 := by
    unfold T allPads padW
    rw [← prod_univ_sum (κ := fun _ : ι => Fin J → ℕ)
      (fun i => piFinset (fun _ : Fin J => s i)) (fun i r => ∏ j, μ i (r j))]
    apply Finset.prod_eq_one
    intro i _
    rw [← prod_univ_sum (κ := fun _ : Fin J => ℕ) (fun _ => s i) (fun _ u => μ i u)]
    exact Finset.prod_eq_one fun _ _ => hn i
  have hmass := Finset.sum_filter_add_sum_filter_not T g (fun z => padW μ z)
  rw [hall] at hmass
  have he : padTerm s F μ J a b p q w =
      ((∑ z ∈ T.filter (fun z => ¬ g z), padW μ z : ℝ) : ℂ) * u := by
    rw [Complex.ofReal_sum, sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    have hd := pad_pos hs (mem_filter.mp hz).1
    simp only [u, detGate_iff hd hp hq, detGate_iff (Nat.zero_lt_succ 0) hp hq]
  have hbad : (∑ z ∈ T.filter g, padW μ z) ≤ padCost s F μ J :=
    by
      refine le_trans (le_of_eq ?_) (D1.pad_failure_all_bands_le (J := J) s F hF μ hw hn)
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [mem_filter, T, allPads, g, padBad]
  have hnneg : 0 ≤ ∑ z ∈ T.filter g, padW μ z :=
    sum_nonneg fun z _ => prod_nonneg fun i _ => prod_nonneg fun j _ => hw i _
  have he₂ : u - padTerm s F μ J a b p q w = ((∑ z ∈ T.filter g, padW μ z : ℝ) : ℂ) * u := by
    rw [he, sub_eq_iff_eq_add, ← add_mul, ← Complex.ofReal_add, hmass, Complex.ofReal_one, one_mul]
  change ‖u - padTerm s F μ J a b p q w‖ ≤ padCost s F μ J * ‖u‖
  rw [he₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnneg]
  exact mul_le_mul_of_nonneg_right hbad (norm_nonneg u)



theorem gate_primitive {D a b H : ℕ} {p q : ℕ × ℕ} (hD : 0 < D)
    (ha : 0 < a) (hab : a.Coprime b) (hne : a ≠ b)
    (hp : 2 ≤ p.1*p.2) (hq : 2 ≤ q.1*q.2)
    (hH : p.1*p.2 ≤ a*H+1) (hg : detGate D a b p q)
    (hs : ∀ l : ℕ, l.Prime → l ∣ q.2 → a < l ∧ b < l ∧ ¬ l ∣ D*b)
    (hn : ∀ l : ℕ, l.Prime → l ∣ p.2 → a < l ∧ b < l ∧ ¬ l ∣ D*a) :
    (D*b*p.1).Coprime q.2 ∧ (D*a*q.1).Coprime p.2 := by
  obtain ⟨h, _, h₁, h₂⟩ := (commonIndex_iff hD ha hp hq hH).mpr ⟨hg, Or.inl hab⟩
  exact D1.lifted_endpoints_primitive hne h₁.symm h₂.symm hs hn

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Pair := ℕ × ℕ

def rawEdge (a b : ℕ) (p q : Pair) (w : ℂ) : ℂ :=
  if detGate 1 a b p q ∧ (a.Coprime b ∨ a ∣ p.1*p.2-1) then w else 0

def rawPair (S : Finset Pair) (z : Pair → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ∑ p ∈ S, ∑ q ∈ S, rawEdge a b p q (z p a * star (z q b))

def costFactor (H D : ℕ) (C : ℝ) :=
  (C*C) * (8 * (H : ℝ) * (∑ d ∈ Icc 1 D, (1 : ℝ) / (d : ℝ))^3)

theorem raw_reorder (S : Finset Pair) (A : Finset ℕ)
    (z : Pair → ℕ → ℂ) :
    liftedSquare S A z 1 = ∑ u ∈ A ×ˢ A, rawPair S z u.1 u.2 := by
  unfold liftedSquare rawPair rawEdge
  rw [sum_product, sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2
    ext p
    rw [sum_comm]
  rw [sum_comm]

theorem rawEdge_abs {a b H : ℕ} {p q : Pair} (ha : 0 < a)
    (hp : 2 ≤ p.1*p.2) (hq : 2 ≤ q.1*q.2)
    (hH : p.1*p.2 ≤ a*H+1) (w : ℂ) :
    ‖rawEdge a b p q w‖ = ∑ h ∈ Icc 1 H,
      if a*h+1 = p.1*p.2 ∧ b*h+1 = q.1*q.2 then ‖w‖ else 0 := by
  unfold rawEdge
  split
  · rename_i he
    obtain ⟨h, hm, he'⟩ := (commonIndex_iff (by decide : 0 < 1) ha hp hq hH).mpr he
    rw [sum_eq_single_of_mem h hm, ite_eq_left he']
    intro j _ hne
    exact ite_eq_right (fun hj => hne (atMostOne ha hj.1 he'.1))
  · rename_i hno
    rw [norm_zero]
    symm
    exact sum_eq_zero fun h hh => ite_eq_right fun he =>
      hno ((commonIndex_iff (by decide : 0 < 1) ha hp hq hH).mp ⟨h,hh,he⟩)

theorem rawMass_bound (S : Finset Pair) (z : Pair → ℕ → ℂ)
    {a b H D N : ℕ} (ha : 0 < a) (hA : a*H+1 ≤ N) (hB : b*H+1 ≤ N)
    (hND : N^3 ≤ D^4) (hDH : D ≤ H)
    (hm : ∀ p ∈ S, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ a*H+1)
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ p ∈ S, ‖z p a‖ ≤ C ∧ ‖z p b‖ ≤ C) :
    (∑ p ∈ S, ∑ q ∈ S, ‖rawEdge a b p q (z p a * star (z q b))‖) ≤
      costFactor H D C := by
  have hf := D1.progression_weighted_factor_fibers hA hB hND hDH S S
    (fun _ _ => C) (fun _ _ => C) hC hC (fun _ _ => ⟨hC, le_rfl⟩)
    (fun _ _ => ⟨hC, le_rfl⟩)
  refine le_trans ?_ hf
  simp_rw [sum_filter, sum_mul, mul_sum]
  rw [sum_comm (s := Icc 1 H)]
  refine sum_le_sum fun p hp => ?_
  rw [sum_comm (s := Icc 1 H)]
  refine sum_le_sum fun q hq => ?_
  rw [rawEdge_abs ha (hm p hp).1 (hm q hq).1 (hm p hp).2]
  refine sum_le_sum fun h _ => ?_
  by_cases hl : a*h+1 = p.1*p.2
  · by_cases hr : b*h+1 = q.1*q.2
    · simp only [hl,hr, and_self, ↓reduceIte, norm_mul, norm_star]
      exact mul_le_mul (hz p hp).1 (hz q hq).2 (norm_nonneg _) hC
    · simp [hr, Ne.symm hr]
  · simp [hl, Ne.symm hl]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def paddedPair (s : ι → Finset ℕ) (F : ℕ → ℕ → ι → Finset ℕ)
    (μ : ι → ℕ → ℝ) (J : ℕ) (S : Finset Pair) (z : Pair → ℕ → ℂ)
    (a b : ℕ) : ℂ :=
  if a.Coprime b then
    ∑ p ∈ S, ∑ q ∈ S, padTerm s (F a b) μ J a b p q (z p a * star (z q b))
  else 0

def paddedSquare (s : ι → Finset ℕ) (F : ℕ → ℕ → ι → Finset ℕ)
    (μ : ι → ℕ → ℝ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ) (z : Pair → ℕ → ℂ) : ℂ :=
  ∑ u ∈ A ×ˢ A, paddedPair s F μ J S z u.1 u.2

def collisions (A : Finset ℕ) := (A ×ˢ A).filter (fun u => ¬ u.1.Coprime u.2)

theorem summed_pad_error (s : ι → Finset ℕ) (F : ℕ → ℕ → ι → Finset ℕ)
    (μ : ι → ℕ → ℝ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ) (z : Pair → ℕ → ℂ)
    (hs : ∀ i u, u ∈ s i → 0 < u) (hF : ∀ a ∈ A, ∀ b ∈ A, ∀ i, F a b i ⊆ s i)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    {ε : ℝ} (he : 0 ≤ ε) (hcost : ∀ a ∈ A, ∀ b ∈ A, padCost s (F a b) μ J ≤ ε)
    {B H D N : ℕ} (hB : 0 < B) (hA : ∀ a ∈ A, B ≤ a ∧ a*H+1 ≤ N)
    (hND : N^3 ≤ D^4) (hDH : D ≤ H)
    (hm : ∀ p ∈ S, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1)
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ p ∈ S, ∀ a ∈ A, ‖z p a‖ ≤ C) :
    ‖liftedSquare S A z 1 - paddedSquare s F μ J S A z‖ ≤
      ((collisions A).card + (A.card : ℝ)^2 * ε) * costFactor H D C := by
  have hcf : 0 ≤ costFactor H D C := by unfold costFactor; positivity
  rw [raw_reorder, paddedSquare, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ A ×ˢ A, ((if ¬ u.1.Coprime u.2 then (1 : ℝ) else 0) + ε) *
        costFactor H D C := by
      apply sum_le_sum
      rintro ⟨a,b⟩ hu
      obtain ⟨ha,hb⟩ := mem_product.mp hu
      have hmass := rawMass_bound S z (hB.trans_le (hA a ha).1) (hA a ha).2
        (hA b hb).2 hND hDH
        (fun p hp => ⟨(hm p hp).1, (hm p hp).2.trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right H (hA a ha).1) 1)⟩)
        hC (fun p hp => ⟨hz p hp a ha,hz p hp b hb⟩)
      dsimp only
      by_cases hab : a.Coprime b
      · rw [paddedPair, ite_eq_left hab, ite_eq_right (not_not.mpr hab), zero_add, rawPair, ← sum_sub_distrib]
        simp_rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hmass he))
        rw [mul_sum]
        refine sum_le_sum fun p hp => (norm_sum_le _ _).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun q hq => ?_
        have heq (v : ℂ) : rawEdge a b p q v = if detGate 1 a b p q then v else 0 := by
          unfold rawEdge
          by_cases hg : detGate 1 a b p q
          · rw [ite_eq_left (And.intro hg (Or.inl hab : a.Coprime b ∨ a ∣ p.1*p.2-1)), ite_eq_left hg]
          · rw [ite_eq_right (show ¬(detGate 1 a b p q ∧ (a.Coprime b ∨ a ∣ p.1*p.2-1)) from fun h => hg h.1), ite_eq_right hg]
        rw [heq]
        exact (padded_det_cost s (F a b) μ J hs (hF a ha b hb) hw hn
          (a := a) (b := b) (hm p hp).1 (hm q hq).1 _).trans
          (mul_le_mul_of_nonneg_right (hcost a ha b hb) (norm_nonneg _))
      · rw [paddedPair, ite_eq_right hab, ite_eq_left hab, sub_zero, rawPair]
        refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => norm_sum_le _ _).trans
          (hmass.trans ?_))
        exact le_mul_of_one_le_left hcf (by linarith)
    _ = _ := by
      rw [← sum_mul, sum_add_distrib, ← sum_filter]
      simp [collisions, sq, mul_assoc]

end
end SmoothPred.TransitionMarkFibre

end
