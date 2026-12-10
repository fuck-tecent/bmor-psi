import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFixedQuadrant
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvillePaddedDensity
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvillePowerConvert
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleCrossEnergy

namespace LiouvilleDegreeAssembly
open Polynomial Finset LiouvilleTail LiouvilleSquare LiouvilleAffine LiouvilleTupleBudget
open LiouvilleFrobeniusMatrix LiouvilleCorrelation LiouvillePaddedDensity
open Char2Chowla.Part27a1 Char2Chowla.Part27b2C Char2Chowla.Part29b Char2Chowla.Part29c1
open Char2Chowla.Part29d Char2Chowla.Part30a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

omit [Fintype K] [CharP K 2] in
private theorem masked_abs {L : ℕ} (h d : Fin L → K[X]) (f : K[X]) : |(masked h d f : ℝ)| ≤ 1 := by
  classical
  unfold masked
  split_ifs
  · rw [Int.cast_prod,abs_prod]
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    simp only [mu]
    split_ifs <;> simp [abs_pow]
  · norm_num

private theorem cap {m n s L k : ℕ} (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ 3*m) (eps : ℝ) (he : 0 ≤ eps)
    (hgap : (1:ℝ)/(qK K:ℝ)^(k+1) ≤ 1/(m:ℝ)^(2*s)) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (qK K:ℝ)^2*A*B^2*(2*(L:ℝ)^2/(qK K:ℝ)^(k+1) + eps/(m:ℝ)^(2*s)) ≤ A * (B * (((qK K:ℝ)*3^s*(2*(L:ℝ)^2+eps+1))/(n:ℝ)^s))^2 := by
  have q1 : (1:ℝ) ≤ qK K := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K:=K)))
  apply le_trans _ (LiouvillePowerConvert.gram hm hn hnm s q1 (show 0 ≤ 2*(L:ℝ)^2+eps by positivity) ha hb)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_div]
  apply add_le_add _ le_rfl
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*(L:ℝ)^2 by positivity)

/-- Rate left over after summing every short divisor tuple, identically for either parity. -/
noncomputable def cost (q : ℕ) (L : ℕ) (r e : ℝ) : ℝ :=
  (q:ℝ)^(3*L) * (3^(2*L+2)*r + q*3^(2*L+2)*(2*(L:ℝ)^2+e+1)) + L

private theorem split_bound {L N : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hLe : L ≤ N) (i : Fin L) :
    (split0K (h i)).natDegree ≤ shiftMaxDegK (pad h hL hLe) := by
  let j : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt hLe⟩
  simpa [pad,j,Nat.mod_eq_of_lt i.isLt] using (splitK_deg_le_shiftMaxDegK (pad h hL hLe) j).1

/-- Even polynomial degrees with the actual good ranks and cross-gcd tests of Part29. -/
theorem even {L N m k : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hLe : L ≤ N)
    (P : Exp2LargeMParams K (pad h hL hLe) m) (hh : ∀ i, (h i).natDegree < (2*m))
    (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hgap : (1:ℝ)/(qK K:ℝ)^(k+1) ≤ 1/(m:ℝ)^(2*(2*L+2)))
    (hrow : ∀ d ∈ divisorTuples K L (cutoff (qK K) (2*m)), ∀ x : degreeLT K m,
      ¬ isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 x.1 →
      |∑ y : MonicDegK K m, (masked h d (y.1^2+X*x.1^2):ℝ)| ≤ (qK K:ℝ)^m * (r/(m:ℝ)^(2*L+2)))
    (hpair : ∀ d ∈ divisorTuples K L (cutoff (qK K) (2*m)), ∀ y z : MonicDegK K m,
      ¬ isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 y.1 → ¬ isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 z.1 → 
      ¬ HasBadCrossGcdK (fun i => split0K (h i)) k y.1 z.1 →
      (∑ x : degreeLT K m, (masked h d (y.1^2+X*x.1^2):ℝ)*(masked h d (z.1^2+X*x.1^2):ℝ)) ≤ (qK K:ℝ)^m * (e/(m:ℝ)^(2*(2*L+2)))) :
    |weightedSum h (fun _ : Fin (2*m) → K => 1) lambda|/(qK K:ℝ)^(2*m) ≤ (badDensityConstK_30 K N * Real.log (m:ℝ)/(m:ℝ))^2 + cost (qK K) L r e / ((2*m):ℝ)^2 := by
  classical
  let R : Finset (degreeLT K m) := univ.filter (fun x => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 x.1)
  let C : Finset (MonicDegK K m) := univ.filter (fun y => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 y.1)
  let G := univ \ C
  have hm : 2 ≤ m := by have := P.hm49; omega
  have hn : 2 ≤ (2*m) := by omega
  have hnm : (2*m) ≤ 3*m := by omega
  have hcol (y : MonicDegK K m) (hy : y∈G) : ¬ isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 y.1 :=
    fun hbad => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,hbad⟩)
  let _ : Nonempty (MonicDegK K m) := ⟨⟨X^m,monic_X_pow _,natDegree_X_pow _⟩⟩
  have hcoords := LiouvilleFixedQuadrant.bound_of_coordinates hn h hh (evenCoords m)
    (fun (x : degreeLT K m) (y : MonicDegK K m) => y.1^2+X*x.1^2) (evenCoords_val m) R C
    (3^(2*L+2)*r) ((qK K:ℝ)*3^(2*L+2)*(2*(L:ℝ)^2+e+1)) (by positivity) (by positivity)
  have H := hcoords (by
    intro d hd x hx
    have hgood : ¬ isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 x.1 := fun hb => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hb⟩)
    simpa only [card_monicDegK,Nat.cast_pow] using (hrow d hd x hgood).trans
      (mul_le_mul_of_nonneg_left (LiouvillePowerConvert.rate (by omega : 0 < m) (by omega : 0 < (2*m)) hnm _ r hr) (by positivity))) (by
    intro d hd
    let W (x : degreeLT K m) (y : MonicDegK K m) := masked h d (y.1^2+X*x.1^2)
    have hM (x : degreeLT K m) (y : MonicDegK K m) : |(W x y : ℝ)| ≤ 1 := masked_abs _ _ _
    have hdeg (i : Fin L) := split_bound h hL hLe i
    have hH := P.hmH
    have hE := LiouvilleCrossEnergy.even (k:=k) (fun i => split0K (h i)) (fun i => by have := hdeg i; omega) G W
      (e/(m:ℝ)^(2*(2*L+2))) (by positivity) hM (fun y hy z hz => hpair d hd y z (hcol _ hy) (hcol _ hz))
    have hq1 : 1 ≤ (qK K:ℝ)^2 := one_le_pow₀ (by have := qK_cast_ge_two (K:=K); linarith)
    have hex := le_mul_of_one_le_left (by positivity : 0 ≤ (qK K:ℝ)^m * ((qK K:ℝ)^m)^2 *
      (2*(L:ℝ)^2/(qK K:ℝ)^(k+1) + e/(m:ℝ)^(2*(2*L+2)))) hq1
    replace hE := hE.trans hex
    simp only [← mul_assoc] at hE
    simpa only [card_degreeLTK,card_monicDegK,Nat.cast_pow] using hE.trans
      (cap (L:=L) (s:=2*L+2) (by omega : 0 < m) (by omega : 0 < (2*m)) hnm e he hgap (by positivity) (by positivity)))
  obtain ⟨hR,hC,_,_⟩ := four h hL hLe P
  simp only [card_degreeLTK,card_monicDegK,Nat.cast_pow] at H
  refine H.trans (add_le_add ?_ ?_)
  · rw [sq]
    exact mul_le_mul hR hC (by positivity) (by apply le_trans (by positivity) hR)
  · norm_num [cost,qK]


/-- Odd polynomial degrees with the actual good ranks and cross-gcd tests of Part29. -/
theorem odd {L N m k : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hLe : L ≤ N)
    (P : Exp2LargeMParams K (pad h hL hLe) m) (hh : ∀ i, (h i).natDegree < (2*m+1))
    (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hgap : (1:ℝ)/(qK K:ℝ)^(k+1) ≤ 1/(m:ℝ)^(2*(2*L+2)))
    (hrow : ∀ d ∈ divisorTuples K L (cutoff (qK K) (2*m+1)), ∀ x : MonicDegK K m,
      ¬ isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 x.1 →
      |∑ y : degreeLT K (m+1), (masked h d (y.1^2+X*x.1^2):ℝ)| ≤ (qK K:ℝ)^(m+1) * (r/(m:ℝ)^(2*L+2)))
    (hpair : ∀ d ∈ divisorTuples K L (cutoff (qK K) (2*m+1)), ∀ y z : degreeLT K (m+1),
      ¬ isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 y.1 → ¬ isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 z.1 → y.1.leadingCoeff = z.1.leadingCoeff → 
      ¬ HasBadCrossGcdK (fun i => split0K (h i)) k y.1 z.1 →
      (∑ x : MonicDegK K m, (masked h d (y.1^2+X*x.1^2):ℝ)*(masked h d (z.1^2+X*x.1^2):ℝ)) ≤ (qK K:ℝ)^m * (e/(m:ℝ)^(2*(2*L+2)))) :
    |weightedSum h (fun _ : Fin (2*m+1) → K => 1) lambda|/(qK K:ℝ)^(2*m+1) ≤ (badDensityConstK_30 K N * Real.log (m:ℝ)/(m:ℝ))^2 + cost (qK K) L r e / ((2*m+1):ℝ)^2 := by
  classical
  let R : Finset (MonicDegK K m) := univ.filter (fun x => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 x.1)
  let C : Finset (degreeLT K (m+1)) := univ.filter (fun y => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 y.1)
  let G := univ \ C
  have hm : 2 ≤ m := by have := P.hm49; omega
  have hn : 2 ≤ (2*m+1) := by omega
  have hnm : (2*m+1) ≤ 3*m := by omega
  have hcol (y : degreeLT K (m+1)) (hy : y∈G) : ¬ isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 y.1 :=
    fun hbad => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,hbad⟩)
  let _ : Nonempty (MonicDegK K m) := ⟨⟨X^m,monic_X_pow _,natDegree_X_pow _⟩⟩
  have hcoords := LiouvilleFixedQuadrant.bound_of_coordinates hn h hh (oddCoords m)
    (fun (x : MonicDegK K m) (y : degreeLT K (m+1)) => y.1^2+X*x.1^2) (oddCoords_val m) R C
    (3^(2*L+2)*r) ((qK K:ℝ)*3^(2*L+2)*(2*(L:ℝ)^2+e+1)) (by positivity) (by positivity)
  have H := hcoords (by
    intro d hd x hx
    have hgood : ¬ isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 x.1 := fun hb => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hb⟩)
    simpa only [card_degreeLTK,Nat.cast_pow] using (hrow d hd x hgood).trans
      (mul_le_mul_of_nonneg_left (LiouvillePowerConvert.rate (by omega : 0 < m) (by omega : 0 < (2*m+1)) hnm _ r hr) (by positivity))) (by
    intro d hd
    let W (x : MonicDegK K m) (y : degreeLT K (m+1)) := masked h d (y.1^2+X*x.1^2)
    have hM (x : MonicDegK K m) (y : degreeLT K (m+1)) : |(W x y : ℝ)| ≤ 1 := masked_abs _ _ _
    have hdeg (i : Fin L) := split_bound h hL hLe i
    have hH := P.hmH
    have hne (y : degreeLT K (m+1)) (hy : y ∈ G) (i : Fin L) : y.1 + split0K (h i) ≠ 0 := by
      have hg := hcol y hy
      unfold isBadColOddK at hg
      have hng : ¬ (y.1=0 ∨ y.1.natDegree < m+1-P.κ₀) := fun hb => hg (Or.inl hb)
      have hv := not_lt.mp (fun hlt => hng (Or.inr hlt))
      have hdg : (split0K (h i)).natDegree < y.1.natDegree := by have := hdeg i; omega
      intro hz
      have hdg' := natDegree_add_eq_left_of_natDegree_lt hdg
      rw [hz,natDegree_zero] at hdg'
      omega
    have hE := LiouvilleCrossEnergy.odd (k:=k) (fun i => split0K (h i)) (fun i => by have := hdeg i; omega) G hne W
      (e/(m:ℝ)^(2*(2*L+2))) (by positivity) hM (fun y hy z hz hEq => hpair d hd y z (hcol _ hy) (hcol _ hz) hEq)
    simpa only [card_degreeLTK,card_monicDegK,Nat.cast_pow] using hE.trans
      (cap (L:=L) (s:=2*L+2) (by omega : 0 < m) (by omega : 0 < (2*m+1)) hnm e he hgap (by positivity) (by positivity)))
  obtain ⟨_,_,hR,hC⟩ := four h hL hLe P
  simp only [card_degreeLTK,card_monicDegK,Nat.cast_pow] at H
  refine H.trans (add_le_add ?_ ?_)
  · rw [sq]
    exact mul_le_mul hR hC (by positivity) (by apply le_trans (by positivity) hR)
  · norm_num [cost,qK]

end LiouvilleDegreeAssembly
