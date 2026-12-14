import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Lem94
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical Complex
open KcShiftP71 KcShiftP71.T2 KcSec10.Bil
noncomputable section

lemma F71_outside {H : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {W : ℝ → ℝ} {u v : ℕ → ℝ} {b x : ℝ}
    (hu : ∀ a ∈ Aset71 k lam, b ≤ u a)
    (hv : ∀ a ∈ Aset71 k lam, v a ≤ x) (n : ℕ)
    (hn : (n:ℝ) < b ∨ x < (n:ℝ)) :
    F71 H N k lam W u v n = 0 := by
  unfold F71
  rw [sum_eq_zero, mul_zero]
  intro a ha
  refine sum_eq_zero fun q _ => if_neg ?_
  rintro ⟨_,_,hu',hv'⟩
  exact hn.elim (not_lt_of_ge ((hu a ha).trans hu')) (not_lt_of_ge (hv'.trans (hv a ha)))

lemma betaR_coeff {H z V L C : ℝ} {N : ℤ} {M : ℕ}
    (hH : 0 ≤ H) (hL : 0 < L) (he : L = Real.log H) :
    (∀ n, ‖betaR H N z V L C M n‖ ≤ L^C) ∧
    (∀ n, ¬ (M < n ∧ n ≤ 2*M ∧ Nat.Coprime n N.natAbs ∧ (n=1 ∨ z < (n.minFac:ℝ))) →
      betaR H N z V L C M n = 0) := by
  constructor
  · intro n
    unfold betaR
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (cV_nonneg V n))]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hnH : (n:ℝ) ≤ H := (by exact_mod_cast hn.2.2.2.2 : (n:ℝ) ≤ (⌊H⌋₊:ℕ)).trans (Nat.floor_le hH)
      have hs : cV V n ≤ L := (cV_le_log V n).trans (he ▸ Real.log_le_log (by linarith) hnH)
      calc _ ≤ L^(C-1)*L := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [Real.rpow_sub_one hL.ne']; field_simp
    · simp; positivity
  · intro n hn
    unfold betaR
    exact if_neg fun h => hn ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

lemma cP_norm {H : ℝ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ} {u v : ℕ → ℝ}
    (hWJ : WJ71 H k lam W u v) (q : ℕ) : ‖cP W q‖ ≤ 1 := by
  unfold cP
  split_ifs
  · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hWJ.1 q).1] using (hWJ.1 q).2
  · simp

lemma box_eq_cut (H : ℕ) (N : ℤ) (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ)
    (ζ V C : ℝ) (M₁ M₂ : ℕ)
    (W : ℝ → ℝ) (u v : ℕ → ℝ) (T : ℕ → ℝ × ℝ)
    (hWJ : WJ71 (H:ℝ) k lam W u v)
    (hA : KcShiftTII.Aset (H:ℝ) N k lam = Aset71 k lam)
    (hA' : KcShiftTII.Aset (H:ℝ) N k lam = KcThm114.Aset H k lam)
    (hV : KcShiftTII.Vmass (H:ℝ) N k lam = Vmass71 k lam)
    (hV' : KcShiftTII.Vmass (H:ℝ) N k lam = KcThm26.Vmass H k lam)
    (hT : ∀ a ∈ Aset71 k lam, (T a).1 ≤ u a ∧ v a ≤ (T a).2)
    (hz : (N.natAbs:ℝ) < Real.exp (Real.log (H:ℝ)^ζ)) :
    let L := Real.log (H:ℝ)
    let z := Real.exp (L^ζ)
    (1/(KcThm26.Vmass H k lam:ℂ)) *
      cutCellBilinear H N k lam (Ioc M₁ (2*M₁)) (Ioc M₂ (2*M₂)) (roughMu (H:ℝ) ζ)
        (betaR (H:ℝ) N z V L C M₂) (fun _ => 1) (cP W) T u v =
      ((L^(C-1)*∑ d ∈ Ioc M₁ (2*M₁), ∑ r ∈ Ioc M₂ (2*M₂),
          nuz z d*cV V r*Rz z r*F71 (H:ℝ) N k lam W u v (d*r):ℝ):ℂ) := by
  dsimp only
  let L := Real.log (H:ℝ)
  let z := Real.exp (L^ζ)
  let B := betaR (H:ℝ) N z V L C M₂
  let S := KcShiftTII.Aset (H:ℝ) N k lam
  let Z := (1/(KcShiftTII.Vmass (H:ℝ) N k lam:ℂ))
  let I₁ := Ioc M₁ (2*M₁)
  let I₂ := Ioc M₂ (2*M₂)
  let U := fun a m n => u a ≤ ((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) ≤ v a
  let P := fun (a mn : ℕ) => 0 < (mn:ℤ)-N ∧ a ∣ ((mn:ℤ)-N).toNat
  have key := block_eq hN (Nat.cast_nonneg H) hWJ hA hV (u' := u) (v' := v)
    (fun _ _ => rfl) (fun _ _ => rfl) (z := z) (Vc := V) (L := L) (C := C) hz M₂ M₁ (2*M₁)
  rw [← key]
  unfold cutCellBilinear
  rw [← hA',← hV']
  change Z*(∑ a ∈ S, ∑ m ∈ I₁, ∑ n ∈ I₂, if U a m n then
      cellWeight (fun _ => 1) T a (m*n)*roughMu (H:ℝ) ζ m*B n*cofactor N (cP W) (m*n) a else 0) = _
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm,mul_sum,mul_sum,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hzero : ¬ Nat.Coprime n N.natAbs → B n = 0 := by
    intro hn'
    unfold B betaR
    exact if_neg fun h => hn' h.2.2.1
  by_cases hc : Nat.Coprime n N.natAbs
  · simp only [if_pos hc, sum_filter, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    by_cases ht : U a m n
    · have hcell := hT a (hA ▸ ha)
      have hcell' : (T a).1 ≤ ((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) ≤ (T a).2 :=
        ⟨hcell.1.trans ht.1,ht.2.trans hcell.2⟩
      have hg : cellWeight (fun _ => 1) T a (m*n) = 1 := by
        unfold cellWeight KcSec10.W.cellInd
        rw [if_pos hcell']
        norm_num
      rw [if_pos ht,hg,cofactor]
      by_cases hp : P a (m*n)
      · have hpu : P a (m*n) ∧ U a m n := ⟨hp,ht⟩
        have hpu' : 0 < ((m*n:ℕ):ℤ)-N ∧ a ∣ (((m*n:ℕ):ℤ)-N).toNat ∧ U a m n :=
          ⟨hp.1,hp.2,ht⟩
        rw [if_pos hp,if_pos hpu']
        change Z*(1*roughMu (H:ℝ) ζ m*B n*(_) : ℂ) =
          roughMu (H:ℝ) ζ m*(B n*Z*_)
        ring
      · have hnp : ¬ (0 < ((m*n:ℕ):ℤ)-N ∧ a ∣ (((m*n:ℕ):ℤ)-N).toNat ∧ U a m n) :=
          fun h => hp ⟨h.1,h.2.1⟩
        rw [if_neg hp,if_neg hnp]
        simp
    · have hn' : ¬ (0 < ((m*n:ℕ):ℤ)-N ∧ a ∣ (((m*n:ℕ):ℤ)-N).toNat ∧ U a m n) := fun h => ht h.2.2
      rw [if_neg ht,if_neg hn']
      simp
  · rw [if_neg hc]
    have hn0 := hzero hc
    simp [hn0]

lemma quarter_profile {x l X : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hX : 0 < X) :
    (x*l)^((1:ℝ)/4)*Real.sqrt X*(min 1 (l/X))^((1:ℝ)/4) ≤
      x^((1:ℝ)/4)*l^((1:ℝ)/2)*X^((1:ℝ)/4) := by
  have hq := Real.rpow_le_rpow (le_min (by norm_num) (div_nonneg hl hX.le))
    (min_le_right (1:ℝ) (l/X)) (by norm_num : (0:ℝ) ≤ 1/4)
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hx hl, Real.sqrt_eq_rpow,Real.div_rpow hl hX.le]
  have e : X^((1:ℝ)/2) = X^((1:ℝ)/4)*X^((1:ℝ)/4) := by
    rw [← Real.rpow_add hX]; norm_num
  have e' : l^((1:ℝ)/2) = l^((1:ℝ)/4)*l^((1:ℝ)/4) := by
    rw [← Real.rpow_add' hl (by norm_num : ((1:ℝ)/4+(1:ℝ)/4) ≠ 0)]; norm_num
  rw [e,e']
  field_simp
  <;> ring
end
end KcShift95.Bilinear
