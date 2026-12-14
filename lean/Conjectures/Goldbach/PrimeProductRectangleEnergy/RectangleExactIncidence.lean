import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactLayer
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleResidueIncidence
import Conjectures.Goldbach.PrimeProductRectangleEnergy.SharpStFieldBridge

namespace RectangleExactIncidence
open Finset


theorem per_pivot {p M : ℕ} [Fact p.Prime] (G : Finset (ℤ × ℤ))
    (A B : Finset ℤ) (C : Finset (ZMod p)) (k : ℕ)
    (hA : A.card≤M) (hB : B.card≤M) (hscale : M^3*C.card≤p^3)
    (hP : ∀ z∈G,z.1∈B) (h0 : ∀ z∈B,(z:ZMod p) ≠ 0)
    (ha : Set.InjOn (fun z : ℤ => (z:ZMod p)) (↑A : Set ℤ))
    (hb : Set.InjOn (fun z : ℤ => (z:ZMod p)) (↑B : Set ℤ))
    (hk : ∀ z∈G,k≤(RectangleResidueIncidence.witnesses A z.2).card) :
    (k:ℝ)*((RectangleResidueIncidence.active p G C).card:ℝ)≤
      3*(M:ℝ)^2*(C.card:ℝ)^((2:ℝ)/3)+(M:ℝ)^2+(M:ℝ)*C.card := by
  classical
  let P := RectangleResidueIncidence.points p A B
  let L := RectangleResidueIncidence.lines p A C
  have hpc : P.card ≤ M^2 := by
    dsimp only [P]
    rw [RectangleResidueIncidence.points, Finset.card_product, pow_two]
    exact Nat.mul_le_mul (Finset.card_image_le.trans hB) (Finset.card_image_le.trans hA)
  have hlc : L.card ≤ M*C.card := by
    dsimp only [L]
    rw [RectangleResidueIncidence.lines, Finset.card_product, Nat.mul_comm M]
    exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans hA)
  have hPL : P.card*L.card ≤ M^3*C.card := by
    calc
      _ ≤ M^2*(M*C.card) := Nat.mul_le_mul hpc hlc
      _ = _ := by ring
  have hit := RectangleResidueIncidence.layer_lower p G A B C k hP h0 ha hb hk
  have hi : (RectangleResidueIncidence.inc p A B C).card =
      RectangleSTCount.I P L := by
    rw [RectanglePrimeField.count_pairs]
    unfold RectangleResidueIncidence.inc
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter] <;> rfl
  rw [hi] at hit
  have hx : (k:ℝ)*((RectangleResidueIncidence.active p G C).card:ℝ) ≤
      (RectangleSTCount.I P L : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using hit)
  have hst := RectanglePrimeField.graphST_subcritical p (Fact.out : p.Prime).ne_zero
    P L (hPL.trans hscale)
  have hh : (P.card:ℝ)*(L.card:ℝ) ≤ (M:ℝ)^3*(C.card:ℝ) := by exact_mod_cast hPL
  have hpw := Real.rpow_le_rpow (by positivity : 0≤(P.card:ℝ)*(L.card:ℝ))
    hh (by norm_num : 0≤(2:ℝ)/3)
  have eqpow : ((M:ℝ)^3*(C.card:ℝ))^((2:ℝ)/3) =
      (M:ℝ)^2*(C.card:ℝ)^((2:ℝ)/3) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    norm_num [Real.rpow_ofNat]
  rw [eqpow] at hpw
  have hpc' : (P.card:ℝ)≤(M:ℝ)^2 := by exact_mod_cast hpc
  have hlc' : (L.card:ℝ)≤(M:ℝ)*C.card := by exact_mod_cast hlc
  exact hx.trans (hst.trans (by linarith only [hpw,hpc',hlc']))

theorem concave_sum {I : Type*} (A : Finset I) (c : I → ℝ) (hc : ∀ a ∈ A,0≤c a) :
    (∑ a∈A,(c a)^((2:ℝ)/3))^3 ≤ (A.card:ℝ)*(∑ a∈A,c a)^2 := by
  let d (a : I) := (c a)^((2:ℝ)/3)
  have hd : ∀ a ∈ A,0≤d a := fun a ha => Real.rpow_nonneg (hc a ha) _
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s:=A) (f:=d) (p:=(3:ℝ)/2) (by norm_num) hd
  have e : (∑ a∈A,(d a)^((3:ℝ)/2)) = ∑ a∈A,c a := by
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [d]
    rw [← Real.rpow_mul (hc a ha)]
    norm_num
  rw [e, show (3:ℝ)/2-1=1/2 by norm_num] at h
  have he := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg hd) _) h 2
  rw [← Real.rpow_mul_natCast (Finset.sum_nonneg hd), mul_pow,
    ←Real.rpow_mul_natCast (by positivity : 0≤(A.card:ℝ))] at he
  norm_num [Real.rpow_ofNat, d] at he ⊢
  exact he

theorem global_budget {I : Type*} (A : Finset I) (c r : I → ℝ) {M T k : ℝ}
    (hM : 1≤M) (hT : 1≤T) (hTM : T≤M) (hk : 0≤k)
    (hA : (A.card:ℝ)≤M) (hc : ∀ a∈A,0≤c a) (hr : ∀ a∈A,0≤r a)
    (hs : T*(∑ a∈A,c a)≤M^3)
    (hbound : ∀ a∈A,k*r a≤3*M^2*(c a)^((2:ℝ)/3)+M^2+M*c a) :
    (k*(∑ a∈A,r a))^3*T^2≤125*M^13 := by
  let X := M^2*(∑ a∈A,(c a)^((2:ℝ)/3))
  let Y := M^3
  let Z := M*(∑ a∈A,c a)
  have hX : 0≤X := by
    dsimp [X]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun a ha => Real.rpow_nonneg (hc a ha) _))
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hZ : 0≤Z := mul_nonneg (by linarith) (Finset.sum_nonneg hc)
  have hsum : k*(∑ a∈A,r a)≤3*X+Y+Z := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a∈A, (3*M^2*(c a)^((2:ℝ)/3)+M^2+M*c a) := Finset.sum_le_sum hbound
      _ = 3*X+(A.card:ℝ)*M^2+Z := by
        simp [Finset.sum_add_distrib,←Finset.mul_sum,X,Z,mul_assoc]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hA (sq_nonneg M)
        have hy : Y = M*M^2 := by dsimp [Y]; ring
        rw [hy]
        linarith only [h]
  have hX3 : X^3*T^2≤M^13 := by
    have hpow := concave_sum A c hc
    have hbT : 0≤T*(∑ a∈A,c a) := mul_nonneg (by linarith) (Finset.sum_nonneg hc)
    have hs2 := pow_le_pow_left₀ hbT hs 2
    calc
      X^3*T^2 = M^6*((∑ a∈A,(c a)^((2:ℝ)/3))^3)*T^2 := by dsimp [X]; ring
      _ ≤ M^6*((A.card:ℝ)*(∑ a∈A,c a)^2)*T^2 := by gcongr
      _ = M^6*(A.card:ℝ)*(T*(∑ a∈A,c a))^2 := by ring
      _ ≤ M^6*M*(M^3)^2 := by gcongr
      _ = _ := by ring
  have hY3 : Y^3*T^2 ≤ M^13 := by
    have hM2 : 1≤M^2 := one_le_pow₀ hM
    calc
      Y^3*T^2 ≤ (M^3)^3*M^2 := by dsimp [Y]; gcongr
      _ = M^11 := by ring
      _ ≤ M^11*M^2 := by
        simpa using mul_le_mul_of_nonneg_left hM2 (show 0≤M^11 by positivity)
      _ = _ := by ring
  have hZ3 : Z^3*T^2 ≤ M^13 := by
    have hbT : 0≤T*(∑ a∈A,c a) := mul_nonneg (by linarith) (Finset.sum_nonneg hc)
    have hs3 := pow_le_pow_left₀ hbT hs 3
    have h12 : Z^3*T^2*T ≤ M^12 := by
      calc
        Z^3*T^2*T = M^3*(T*(∑ a∈A,c a))^3 := by dsimp [Z]; ring
        _ ≤ M^3*(M^3)^3 := by gcongr
        _ = _ := by ring
    calc
      Z^3*T^2 ≤ Z^3*T^2*T := by
        simpa using mul_le_mul_of_nonneg_left hT (show 0≤Z^3*T^2 by positivity)
      _ ≤ M^12 := h12
      _ ≤ M^12*M := by simpa using mul_le_mul_of_nonneg_left hM (show 0≤M^12 by positivity)
      _ = _ := by ring
  let D := max X (max Y Z)
  have hD : 0≤D := hX.trans (le_max_left _ _)
  have hD3 : D^3*T^2≤M^13 := by
    dsimp [D]
    rcases le_total X (max Y Z) with h|h <;> simp only [max_eq_right h, max_eq_left h]
    · rcases le_total Y Z with gg|gg
      · rwa [max_eq_right gg]
      · rwa [max_eq_left gg]
    · exact hX3
  have hxD : X≤D := le_max_left _ _
  have hyD : Y≤D := (le_max_left Y Z).trans (le_max_right X _)
  have hzD : Z≤D := (le_max_right Y Z).trans (le_max_right X _)
  have hi : k*(∑ a∈A,r a)≤5*D := hsum.trans (by linarith only [hxD,hyD,hzD])
  calc
    _ ≤ (5*D)^3*T^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg hk (Finset.sum_nonneg hr)) hi 3
    _ = 125*(D^3*T^2) := by ring
    _ ≤ _ := by gcongr

end RectangleExactIncidence
