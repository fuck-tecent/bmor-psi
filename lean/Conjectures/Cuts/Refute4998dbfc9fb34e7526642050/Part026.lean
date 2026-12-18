import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part025

open MeasureTheory
open PowerSeries

namespace Port322
section Source361
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem forwardKernel_succ_nat (k n : ℕ) :
    forwardKernel (k+1) n = ((k+n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem differentiated_kernel (r i j : ℕ) :
    negativeChoose r i * (r.choose j : ℤ) =
      kernelNumerator i j * forwardKernel (i+j+1) ((r : ℤ)-j) := by
  by_cases h : j ≤ r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat]
    have hn := Nat.choose_mul (n := i+j+t) (k := i+j) (s := i) (by omega)
    have hsub : i+j+t-i = j+t := by omega
    rw [hsub, Nat.add_sub_cancel_left] at hn
    have hn' : ((j+t+i).choose i : ℤ) * (j+t).choose j =
        ((i+j).choose i : ℤ) * (i+j+t).choose (i+j) := by
      exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm, mul_comm] using hn.symm :
        (j+t+i).choose i * (j+t).choose j = (i+j).choose i * (i+j+t).choose (i+j))
    simpa only [negativeChoose, kernelNumerator, mul_assoc] using congrArg ((-1:ℤ)^i * ·) hn'
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
    have he : (r : ℤ)-j = .negSucc (j-r-1) := by omega
    simp [he, forwardKernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem annihilate (k : ℕ) : (1 - (X : ℤ⟦X⟧)) * (invOneSubPow ℤ (k+1)).val =
    (invOneSubPow ℤ k).val := by
  simpa using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem difference_forwardKernel (k : ℕ) :
    kernelDifference (forwardKernel (k+1)) = forwardKernel k := by
  funext s
  cases s with
  | negSucc n =>
    have he : Int.negSucc n - 1 = .negSucc (n+1) := by omega
    simp [kernelDifference, forwardKernel, he]
  | ofNat n =>
    have h := congrArg (coeff n) (annihilate k)
    cases n with
    | zero =>
      change coeff 0 (invOneSubPow ℤ (k+1)).val - 0 = coeff 0 (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
    | succ n =>
      unfold kernelDifference
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by simp [Int.ofNat_eq_natCast]]
      change coeff (n+1) (invOneSubPow ℤ (k+1)).val - coeff n (invOneSubPow ℤ (k+1)).val =
        coeff (n+1) (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem difference_reverseKernel (k : ℕ) :
    kernelDifference (reverseKernel (k+1)) = reverseKernel k := by
  funext s
  have h := congrFun (difference_forwardKernel k) (-s-k)
  unfold kernelDifference at h
  simp only [kernelDifference, reverseKernel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show -s - ((k : ℤ)+1) = -s-k-1 by ring,
    show -(s-1) - ((k : ℤ)+1) = -s-k by ring, ← h]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem iterate_forwardKernel (n k : ℕ) :
    kernelDifference^[n] (forwardKernel (k+n)) = forwardKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (forwardKernel ((k+n)+1))) = _
    rw [difference_forwardKernel, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem iterate_reverseKernel (n k : ℕ) :
    kernelDifference^[n] (reverseKernel (k+n)) = reverseKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (reverseKernel ((k+n)+1))) = _
    rw [difference_reverseKernel, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  funext s
  unfold reverseKernel
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rcases s with (_ | n) | n
  · rfl
  · rw [show -Int.ofNat (n+1) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
  · rw [show -Int.negSucc n = Int.ofNat (n+1) by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_partial_cancellation (L k : ℕ) (h : k ≤ L) :
    kernelDifference^[L] (forwardKernel k) = kernelDifference^[L] (reverseKernel k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm k n, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [show kernelDifference^[k] (forwardKernel k) = forwardKernel 0 by
        simpa using iterate_forwardKernel k 0,
      show kernelDifference^[k] (reverseKernel k) = reverseKernel 0 by
        simpa using iterate_reverseKernel k 0, kernel_zero_equal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_full_delta (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] (forwardKernel (L+1))) s -
      (kernelDifference^[L] (reverseKernel (L+1))) s = 1 := by
  rw [add_comm L 1, iterate_forwardKernel, iterate_reverseKernel]
  rcases s with n | n
  · rw [reverseKernel, show -Int.ofNat n - (↑(1:ℕ) : ℤ) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega]
    simp [forwardKernel, invOneSubPow]
  · rw [reverseKernel, show -Int.negSucc n - (↑(1:ℕ) : ℤ) = Int.ofNat n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ) :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n
namespace PoleApprox
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atOrderZero (rev : Bool) (c : ℤ) :
    PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N) := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c*d)*coeff n (invOneSubPow ℤ (k+l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hN t ht).1, (hN t ht).2]
  unfold forwardKernel
  ring
end PoleApprox
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem trimPole_eq_embed (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) :
    trimPole rev k c n = poleEmbed rev k (approxPoly k c n) := by
  cases rev
  · simp [trimPole, poleEmbed, approxPoly, map_sum]
  · simp only [trimPole, poleEmbed, ite_true, approxPoly, map_sum, Polynomial.toLaurent_C_mul_T,
      map_mul, invert_C, invert_T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [sub_eq_add_neg, T_add]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoleApprox.trim (rev : Bool) (k : ℕ) (c : ℤ) (d : ℕ) :
    PoleApprox rev k c (fun N ↦ trimPole rev k c (N-d)) := by
  refine ⟨fun N ↦ approxPoly k c (N-d), fun N ↦ trimPole_eq_embed _ _ _ _, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (n+d+1)] with N hN
  have hn : n < N-d := by omega
  simp [approxPoly, Polynomial.coeff_monomial, Finsupp.single_apply, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a, _, ha⟩
  change (a:ℤ) = .negSucc n at ha
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoleApprox.coeff {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev k c p) (s : ℤ) :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n => exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true, reverseKernel]
    change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
      (AddMonoidAlgebra.single (-(k:ℤ)) 1 * invert (P N).toLaurent)).coeff s = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
      one_mul, invert_apply]
    rw [show -((k:ℤ)+s) = -s-k by ring, hN]
    ring
end Fermion
end
end
section
namespace Fermion
open LaurentPolynomial Finset
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contractionPolynomial_forward (N i j : ℕ) :
    contractionPolynomial N (false, i) (true, j) =
      ∑ t ∈ range (N - j), LaurentPolynomial.C (kernelNumerator i j * forwardKernel (i + j + 1) (t : ℤ)) *
        T (t : ℤ) := by
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
      congr 1
      simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
        ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
    · have h₀ : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff, h₀]
end
end Fermion
end
section
namespace Fermion
open LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem reverse_contraction_mode (i j t : ℕ) :
    -(annihilationCoeff (true,j) (i+t) * creationCoeff (false,i) (i+t)) =
      LaurentPolynomial.C (((-1) ^ (i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t : ℤ)) *
        T (-(t : ℤ) - i - j - 1) := by
  have hd := differentiated_kernel (i+t) j i
  rw [Nat.cast_add, add_sub_cancel_left, add_comm j i] at hd
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true, ite_false,
    T_zero, mul_one, Nat.cast_add]
  rw [mul_right_comm (LaurentPolynomial.C _) (T _) (LaurentPolynomial.C _), ← map_mul, ← neg_mul, ← map_neg, hd, ← neg_mul,
    reverse_kernelNumerator]
  congr 2
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg_contractionPolynomial_reverse (N i j : ℕ) :
    -contractionPolynomial N (true,j) (false,i) =
      ∑ t ∈ Finset.range (N-i),
        LaurentPolynomial.C (((-1)^(i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t:ℤ)) *
          T (-(t:ℤ)-i-j-1) := by
  unfold contractionPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r * creationCoeff (false,i) r),
    ← Finset.sum_neg_distrib]
  have hvanish (n : ℕ) (hn : n ≤ i) :
      ∑ r ∈ Finset.range n, -(annihilationCoeff (true,j) r * creationCoeff (false,i) r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [creationCoeff, Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
  rcases le_total N i with hN | hN
  · rw [hvanish N hN, Nat.sub_eq_zero_of_le hN]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, hvanish i le_rfl, zero_add, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t
end Fermion
end
section
namespace Fermion
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ) :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)) := by
  cases rev
  · simpa only [Bool.false_eq_true, ite_false, contractionPolynomial_forward, trimPole] using
      PoleApprox.trim false (i+j+1) (kernelNumerator i j) j
  · simpa only [ite_true, neg_contractionPolynomial_reverse, trimPole, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub] using PoleApprox.trim true (i+j+1) (kernelNumerator i j) i
end Fermion
end
section
namespace Fermion
variable {α : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wordWeight_eq (mode : α → ℕ) (l : List α) :
    wordWeight mode l = 2 * (l.map mode).sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega
namespace Matching
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twice_poleOrder_add_residual (mode : α → ℕ) (l r : List α) (p : Matching l r) :
    2 * p.poleOrder mode + wordWeight mode p.residual = wordWeight mode l + wordWeight mode r := by
  induction l generalizing r with
  | nil => simp [poleOrder, residual, wordWeight]
  | cons x l ih =>
    rcases p with p | ⟨j, p⟩
    · have h := ih r p
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
    · have h := ih _ p
      have h' := wordWeight_erase mode r j
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poleOrder_le_of_residual_ne_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hp : p.residual ≠ []) :
    p.poleOrder mode ≤ order (wordWeight mode l) (wordWeight mode r) := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [wordWeight_eq, wordWeight_eq mode l, wordWeight_eq mode r] at h
  have hn : 0 < p.residual.length := List.length_pos_iff.mpr hp
  simp only [order, wordWeight_eq]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poleOrder_eq_of_residual_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hl : l ≠ []) (hp : p.residual = []) :
    p.poleOrder mode = order (wordWeight mode l) (wordWeight mode r) + 1 := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [hp] at h
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  simp only [show wordWeight mode [] = 0 from rfl, add_zero, wordWeight_eq] at h
  simp only [order, wordWeight_eq]
  omega
end Matching
end Fermion
end
section
namespace Fermion.Matching
open LaurentPolynomial
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_product_estimate {α : Type*} (mode : α → ℕ)
    (R : ℕ → ℤ → (ℕ → LaurentPolynomial ℤ) → Prop)
    (hC : ∀ c, R 0 c (fun _ ↦ LaurentPolynomial.C c))
    (hmul : ∀ {i j c d f g}, R i c f → R j d g → R (i+j) (c*d) (fun N ↦ f N * g N))
    (num : α → α → ℤ) (kern : ℕ → α → α → LaurentPolynomial ℤ)
    (l r : List α) (p : Matching l r)
    (hatom : ∀ x ∈ l, ∀ y ∈ r, R (mode x + mode y + 1) (num x y) (fun N ↦ kern N x y)) :
    R (p.poleOrder mode) (p.weight num) (fun N ↦ p.weight (kern N)) := by
  induction l generalizing r with
  | nil => simpa [poleOrder, weight] using hC 1
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · exact ih _ p (fun y hy ↦ hatom y (List.mem_cons_of_mem _ hy))
    · have htail := ih _ p (fun y hy z hz ↦
        hatom y (List.mem_cons_of_mem _ hy) z (List.mem_of_mem_eraseIdx hz))
      have hpair := hatom x List.mem_cons_self _ (List.getElem_mem j.isLt)
      have hsign := hC (((-1:ℤ)^l.length) * ((-1:ℤ)^j.val))
      have hprod := hmul (hmul hsign hpair) htail
      simpa only [poleOrder, weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one,
        mul_assoc] using hprod
end
end Fermion.Matching
end
section
namespace Fermion.Matching
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weightPoleApprox (rev : Bool) (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    PoleApprox rev (p.poleOrder Prod.snd) (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
      (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
        else contractionPolynomial N x y)) := by
  apply weight_product_estimate Prod.snd (PoleApprox rev) (PoleApprox.atOrderZero rev)
    (fun h g ↦ PoleApprox.mul h g)
  intro x hx y hy
  have hxy := poleApprox_contractionPolynomial rev x.2 y.2
  obtain ⟨side, i⟩ := x
  obtain ⟨other, j⟩ := y
  have hs : side = false := hl _ hx
  have ht : other = true := hr _ hy
  subst side other
  exact hxy
end Fermion.Matching
end
section
noncomputable section
namespace Fermion
open Filter LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem laurentAction_coeff (P Q : LaurentPolynomial ℤ) (s : ℤ) :
    (Q * P).coeff s = laurentAction P Q.coeff s := by
  simpa only [laurentAction, Finsupp.sum, sub_eq_add_neg] using
    AddMonoidAlgebra.coeff_mul_apply_right Q P s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_coeff_mul_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (p N * P).coeff s = laurentAction P f s := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ t ∈ P.coeff.support, (p N).coeff (s-t) = f (s-t) :=
    (eventually_all_finset _).mpr (fun t _ => h (s-t))
  filter_upwards [hall] with N hN
  rw [laurentAction_coeff]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * P.coeff t) (hN t ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_clear_pow (Q : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * Q).coeff s = (kernelDifference^[L] Q.coeff) s := by
  induction L generalizing s with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, Function.iterate_succ_apply']
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp only [kernelDifference, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, ← ih]
    rw [show -(1 : ℤ) + s = s - 1 by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eventually_kernelDifference_iterate (p : ℕ → ℤ → ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, p N s = f s) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (kernelDifference^[L] (p N)) s = (kernelDifference^[L] f) s := by
  induction L generalizing s with
  | zero => exact h s
  | succ L ih =>
    filter_upwards [ih s, ih (s-1)] with N h₁ h₂
    simp only [Function.iterate_succ_apply', kernelDifference, h₁, h₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_coeff_clear_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      laurentAction P (kernelDifference^[L] f) s := by
  simp_rw [← mul_assoc]
  apply eventually_coeff_mul_residual
  intro t
  simp_rw [coeff_clear_pow]
  exact eventually_kernelDifference_iterate (fun N => (p N).coeff) f h L t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem laurentAction_kernel_partial_cancellation (P : LaurentPolynomial ℤ) (L k : ℕ)
    (h : k ≤ L) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel k)) s =
      laurentAction P (kernelDifference^[L] (reverseKernel k)) s := by
  rw [kernel_partial_cancellation L k h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem laurentAction_kernel_full_delta (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel (L+1))) s -
      laurentAction P (kernelDifference^[L] (reverseKernel (L+1))) s =
      ∑ t ∈ P.coeff.support, P.coeff t := by
  unfold laurentAction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← sub_mul, kernel_full_delta, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_kernelDifference_const_mul (a : ℤ) (f : ℤ → ℤ) (L : ℕ) :
    kernelDifference^[L] (fun s => a * f s) = fun s => a * (kernelDifference^[L] f) s := by
  induction L with
  | zero => rfl
  | succ L ih =>
    funext s
    simp only [Function.iterate_succ_apply', ih, kernelDifference, mul_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem laurentAction_const_mul (P : LaurentPolynomial ℤ) (a : ℤ) (f : ℤ → ℤ) (s : ℤ) :
    laurentAction P (fun t => a * f t) s = a * laurentAction P f s := by
  simp only [laurentAction, Finset.mul_sum, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_coeff_clear_residual_const_mul (p : ℕ → LaurentPolynomial ℤ)
    (a : ℤ) (f : ℤ → ℤ) (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      a * laurentAction P (kernelDifference^[L] f) s := by
  simpa only [iterate_kernelDifference_const_mul, laurentAction_const_mul] using
    eventually_coeff_clear_residual p _ h P L s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_coeff_clear_partial (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (k L : ℕ) (hk : k ≤ L)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel k s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel k s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = 0 := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, laurentAction_kernel_partial_cancellation P L k hk, sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_coeff_clear_full (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ) (L : ℕ)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel (L+1) s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel (L+1) s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = a * ∑ t ∈ P.coeff.support, P.coeff t := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, ← mul_sub, laurentAction_kernel_full_delta]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sum_empty_residual (α β : State) :
    ∑ t ∈ (mixedNormal [] α β).coeff.support, (mixedNormal [] α β).coeff t =
      (if α = β then 1 else 0) := by
  by_cases h : α = β
  · simp only [mixedNormal, ite_eq_left h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0), Finset.sum_singleton,
      Finsupp.single_eq_same]
  · simp [mixedNormal, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Matching.eventually_clear_of_coeff {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (f g : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (hf : ∀ t, ∀ᶠ N in atTop, (f N).coeff t = a * forwardKernel (p.poleOrder Prod.snd) t)
    (hg : ∀ t, ∀ᶠ N in atTop, (g N).coeff t = a * reverseKernel (p.poleOrder Prod.snd) t)
    (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (f N * P)).coeff s -
      ((1-T 1)^L * (g N * P)).coeff s =
      if p.residual = [] then a * (if α = β then 1 else 0) else 0 := by
  dsimp only
  by_cases hp : p.residual = []
  · have hk := p.poleOrder_eq_of_residual_nil Prod.snd hlen hne hp
    rw [hk] at hf hg
    simpa only [hp, ite_true, sum_empty_residual] using
      eventually_coeff_clear_full f g a _ hf hg (mixedNormal p.residual α β) s
  · simpa only [ite_eq_right hp] using eventually_coeff_clear_partial f g a _ _
      (p.poleOrder_le_of_residual_ne_nil Prod.snd hlen hp) hf hg (mixedNormal p.residual α β) s
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Matching.eventually_clear_term {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      if p.residual = [] then p.weight (fun x y => kernelNumerator x.2 y.2) *
        (if α = β then 1 else 0) else 0 := by
  apply p.eventually_clear_of_coeff hlen hne
  · intro t
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (Matching.weightPoleApprox false l r p hl hr).coeff t
  · intro t
    simpa only [↓reduceIte] using (Matching.weightPoleApprox true l r p hl hr).coeff t
end Fermion
end
end
section
namespace Fermion
open Finset LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem multiplier_succ_succ (L a : ℕ) :
    multiplier (L+1) (a+1) = multiplier L (a+1) - multiplier L a := by
  simp only [multiplier, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_kernelDifference_eq_sum (f : ℤ → ℤ) (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
  induction L generalizing s with
  | zero => simp [multiplier]
  | succ L ih =>
    rw [Function.iterate_succ_apply', kernelDifference, ih, ih, sum_range_succ' (n := L+1)]
    simp_rw [multiplier_succ_succ, sub_mul]
    rw [sum_sub_distrib]
    have hsum : (∑ a ∈ range (L+1), multiplier L (a+1) * f (s-(a+1 : ℕ))) +
        multiplier L 0 * f (s-(0 : ℕ)) = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
      rw [← sum_range_succ' (fun a ↦ multiplier L a * f (s-a))]
      rw [sum_range_succ]
      simp [multiplier]
    have hshift (a : ℕ) : s-(a+1 : ℕ) = s-1-a := by push_cast; ring
    simp only [hshift] at *
    simp only [multiplier, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero] at *
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_kernelDifference_eq_fin_sum (f : ℤ → ℤ) {L H : ℕ} (h : L ≤ H) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a : Fin (H+1), multiplier L a * f (s-a) := by
  rw [iterate_kernelDifference_eq_sum, Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ multiplier L a * f (s-a))]
  apply sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro a ha
    have hla : L < a := by simpa using (mem_sdiff.mp ha).2
    simp [multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro _ _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by
  rw [coeff_clear_pow, iterate_kernelDifference_eq_sum]
end Fermion
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end Source361
section Source362
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open Finset LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sum_fock_modes {N : ℕ} (S : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈ S.val, g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ if r ∈ S.val then g r else 0), ← Finset.sum_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp S.property))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normal_matrix_apply (N : ℕ) (l : List FieldLabel) (α β : FockState N) :
    normal (LaurentPolynomial ℤ)
      (creationField N) (annihilationField N)
      l α β = mixedNormal l α.val β.val := by
  change normal (LaurentPolynomial ℤ)
    (fun f ↦ ∑ r : Fin N, creationCoeff f r • creation (LaurentPolynomial ℤ) r)
    (fun f ↦ ∑ r : Fin N, annihilationCoeff f r • annihilation (LaurentPolynomial ℤ) r)
    l α β = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp only [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      creation_mul_apply, mul_annihilation_apply, mul_ite, mul_zero, ih, FockState.erase]
    rw [← sum_fock_modes α, ← sum_fock_modes β]
    congr 1
    · apply sum_congr rfl
      intro r _
      simp [mul_assoc]
    · apply sum_congr rfl
      intro r _
      simp [mul_left_comm, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fieldMatrix_apply (N : ℕ) (side : Bool) (I : State) (α β : FockState N) :
    fieldMatrix N side I α β =
      LaurentPolynomial.C (blockMode I (modeDegree (I.sort (· ≤ ·)) α.val β.val) α.val β.val) *
        T (fieldExponent side (modeDegree (I.sort (· ≤ ·)) α.val β.val)) := by
  rw [fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_one_variable]
  rfl
end Fermion
end
end
section
noncomputable section
namespace Fermion
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supercommutator_apply_eq_sum (N : ℕ) (l r : List FieldLabel) (α β : FockState N) :
    let _fm := @matchingFintype (α := FieldLabel)
    let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
    (n l * n r - (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) • (n r * n l)) α β =
      ∑ p : Matching l r,
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  intro _fm
  let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
  have h lr rr : n lr * n rr = wickSum (contractionPolynomial N) n lr rr :=
    finite_normal_mul_normal N lr rr
  have hrev := wickSum_reverse _ _ (creationField_anticommute N) (annihilationField_anticommute N)
    (contractionPolynomial N) r l
  rw [Nat.mul_comm r.length l.length] at hrev
  change (n l * n r - _ • (n r * n l)) α β = _
  rw [h, h, ← hrev]
  simp only [wickSum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change _ * n p.residual α β - _ * n p.residual α β = _
  rw [← sub_mul, show n p.residual α β = mixedNormal p.residual α.val β.val from normal_matrix_apply ..]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fieldMatrix_commutator_apply (N : ℕ) (i j : State) (α β : FockState N) :
    let _fm := @matchingFintype (α := FieldLabel)
    (fieldMatrix N false i * fieldMatrix N true j) α β -
        (-1 : LaurentPolynomial ℤ) ^ (i.card * j.card) *
          (fieldMatrix N true j * fieldMatrix N false i) α β =
      ∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  intro _fm
  have word_length (s : Bool) (I : State) : (fieldWord s I).length = I.card := by
    simp [fieldWord]
  simpa only [fieldMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, word_length] using
    supercommutator_apply_eq_sum N (fieldWord false i) (fieldWord true j) α β
end Fermion
end
end
section
namespace Fermion
open scoped BigOperators
variable {α k : Type*} [CommRing k]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  let _fm := @matchingFintype (α := α)
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullContractions_cons (κ : α → α → k) (x : α) (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) *
        fullContractions κ l (r.eraseIdx j.val) := by
  let _fm := @matchingFintype (α := α)
  dsimp only [fullContractions]
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eraseIdx_ofFn {n : ℕ} (r : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (j.succAbove t)) := by
  have hj : j.val < (List.ofFn r).length := by simpa using j.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hj, List.length_ofFn, List.length_ofFn]; omega
  · intro i hi hi'
    have hin : i < n := by simpa using hi'
    let t : Fin n := ⟨i,hin⟩
    by_cases h : i < j.val
    · rw [List.getElem_eraseIdx_of_lt hi h]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
    · rw [List.getElem_eraseIdx_of_ge hi (Nat.le_of_not_gt h)]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_le_castSucc t (Nat.le_of_not_gt h)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fullContractions_step (κ : α → α → k) {n : ℕ}
    (l r : Fin (n+1) → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      ∑ j : Fin (n+1), ((-1 : k)^n * ((-1 : k)^j.val * κ (l 0) (r j))) *
        fullContractions κ (List.ofFn (fun t ↦ l t.succ)) (List.ofFn (fun t ↦ r (j.succAbove t))) := by
  rw [List.ofFn_succ (f := l), fullContractions_cons]
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := r)))
  intro j
  let s : Fin (n+1) := ⟨j.val, by simpa using j.isLt⟩
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [show (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (s.succAbove t)) from
    eraseIdx_ofFn r s]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullContractions_eq_det (κ : α → α → k) (n : ℕ) (l r : Fin n → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      (-1 : k) ^ n.choose 2 * (Matrix.of (fun i j ↦ κ (l i) (r j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty, Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, mul_one]
    change (∑ _ : Unit, (1 : k)) = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, pow_add, Matrix.of_apply]
    rw [show (Matrix.of (fun i j ↦ κ (l i) (r j))).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i s ↦ κ (l i.succ) (r (j.succAbove s))) from rfl]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sorted_ofFn (S : Finset ℕ) {n : ℕ} (h : S.card = n) :
    S.sort (· ≤ ·) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp [Finset.orderEmbOfFin_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullContractions_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card) :
    fullContractions kernelNumerator (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) = pairing I J := by
  rw [sorted_ofFn I rfl, sorted_ofFn J h, fullContractions_eq_det]
  let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
    Matrix.of (fun i j ↦ ((I.orderEmbOfFin rfl i + J.orderEmbOfFin h j).choose
      (I.orderEmbOfFin rfl i) : ℤ))
  let v (i : Fin I.card) : ℤ := (-1) ^ I.orderEmbOfFin rfl i
  change _ * (Matrix.of (fun i j ↦ v i * A i j)).det = _
  rw [Matrix.det_mul_column, pairing, stateMinor, dite_eq_left h, pairingSign, pow_add]
  have hs : (∑ i : Fin I.card, I.orderEmbOfFin rfl i) = ∑ i ∈ I, i := by
    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]; rfl
  change _ * ((∏ i, (-1 : ℤ) ^ I.orderEmbOfFin rfl i) * A.det) = _ * A.det
  rw [Finset.prod_pow_eq_pow_sum, hs, mul_assoc]
end Fermion
end
section
namespace Fermion
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullContractions_map {α β R : Type*} [CommRing R] (κ : β → β → R)
    (f g : α → β) (l r : List α) :
    fullContractions κ (l.map f) (r.map g) =
      fullContractions (fun x y ↦ κ (f x) (g y)) l r := by
  induction l generalizing r with
  | nil =>
    change (∑ _ : Unit, if (r.map g).isEmpty then (1 : R) else 0) =
      ∑ _ : Unit, if r.isEmpty then (1 : R) else 0
    simp
  | cons x l ih =>
    simp only [List.map_cons, fullContractions_cons]
    apply Fintype.sum_equiv (finCongr (List.length_map (f := g)))
    intro j
    simp only [List.length_map, List.getElem_map, List.eraseIdx_map, ih]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullContractions_tagged_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card)
    (first second : Bool) :
    fullContractions (fun f g : Bool × ℕ ↦ kernelNumerator f.2 g.2)
      ((I.sort (· ≤ ·)).map (fun i ↦ (first, i)))
      ((J.sort (· ≤ ·)).map (fun j ↦ (second, j))) = pairing I J := by
  rw [fullContractions_map]
  exact fullContractions_kernelNumerator I J h
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wordWeight_fieldWord (i : State) (b : Bool) :
    wordWeight Prod.snd (fieldWord b i) = weight i := by
  simp only [wordWeight, fieldWord, List.map_map]
  change (Multiset.map (fun t : ℕ ↦ 2*t+1) (i.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_cleared_wick_sum (i j α β : State) (hij : i.card = j.card)
    (s : ℤ) (L : ℕ)
    (hterm : ∀ p : Matching (fieldWord false i) (fieldWord true j),
      ∀ᶠ N : ℕ in atTop,
        ((1 - T 1)^L * (p.weight (contractionPolynomial N) * mixedNormal p.residual α β)).coeff s -
        ((1 - T 1)^L * (p.weight (fun f g ↦ -(contractionPolynomial N g f)) *
          mixedNormal p.residual α β)).coeff s =
        (if p.residual.isEmpty then p.weight (fun f g ↦ kernelNumerator f.2 g.2) else 0) *
          (if α = β then 1 else 0)) :
    let _fm := @matchingFintype (α := FieldLabel)
    ∀ᶠ N : ℕ in atTop,
      ((1 - T 1)^L * (∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun f g ↦ -(contractionPolynomial N g f))) *
          mixedNormal p.residual α β)).coeff s = pairing i j * (if α = β then 1 else 0) := by
  intro _fm
  filter_upwards [eventually_all.mpr hterm] with N hN
  rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
  simp only [fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl (fun p _ ↦ hN p)
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem laurentCrossingIdentity : LaurentCrossingIdentity := by
  intro i j a b hi hij _ s
  have hl {x : State} (c : Bool) : (fieldWord c x).length = x.card := by simp [fieldWord]
  have htag (x : State) (c : Bool) : ∀ f ∈ fieldWord c x, f.1 = c := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl
  have hne : fieldWord false i ≠ [] := by
    intro h
    have h' := hl (x := i) false
    rw [h, List.length_nil] at h'
    exact hi.card_pos.ne h'
  have het := eventually_cleared_wick_sum i j a b hij s (order (weight i) (weight j)) fun p ↦ by
    have h := p.eventually_clear_term (by simpa only [hl] using hij) hne (htag i false)
      (htag j true) a b s
    by_cases hp : p.residual = [] <;> simpa [hp, wordWeight_fieldWord] using h
  dsimp only at het
  filter_upwards [het] with N hN
  intro α β ha hb
  rw [fieldMatrix_commutator_apply N i j α β]
  simpa only [ha, hb] using hN
end Fermion
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coeff_pair (f g : ℤ → ℤ) (d e B w : ℤ)
    (hf : ∀ b, f b ≠ 0 → d = b) (hg : ∀ b, g b ≠ 0 → e = b)
    (hs : f d ≠ 0 → g e ≠ 0 → d + e = B) :
    (LaurentPolynomial.C (f d) * (LaurentPolynomial.C (g e) * T e) : LaurentPolynomial ℤ).coeff w =
      f (B-w) * g w := by
  rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e = w
  · subst w
    rw [ite_eq_left rfl]
    by_cases hg0 : g e = 0
    · simp [hg0]
    by_cases hd : d = B-e
    · rw [hd]
    have hfd : f d = 0 := by
      by_contra hn
      have := hs hn hg0
      omega
    have hfb : f (B-e) = 0 := by
      by_contra hn
      exact hd (hf _ hn)
    simp [hfd, hfb]
  · rw [ite_eq_right he]
    have hgw : g w = 0 := by
      by_contra hn
      exact he (hg _ hn)
    simp [hgw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_field_pair {N : ℕ} (i j : State) (α β γ δ : FockState N) (L : ℕ) (w : ℤ)
    (hw : (weight α.val : ℤ) - weight β.val + (weight γ.val - weight δ.val) = 0)
    (hL : 2*(L : ℤ)+2 = (weight i : ℤ)+weight j) :
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff w =
      blockMode i (-1-L-w) α.val β.val * blockMode j w γ.val δ.val := by
  rw [fieldMatrix_apply, fieldMatrix_apply]
  simp only [fieldExponent, Bool.false_eq_true, ↓reduceIte, T_zero, mul_one]
  let di := modeDegree (i.sort (· ≤ ·)) α.val β.val
  let dj := modeDegree (j.sort (· ≤ ·)) γ.val δ.val
  apply coeff_pair (fun b ↦ blockMode i b α.val β.val) (fun b ↦ blockMode j b γ.val δ.val)
    di dj (-1-L) w
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · intro h₁ h₂
    have h₃ := weight_eq_of_blockMode_ne_zero h₁
    have h₄ := weight_eq_of_blockMode_ne_zero h₂
    omega
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Finset Filter LaurentPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coeff_sign_mul (n : ℕ) (p : LaurentPolynomial ℤ) (w : ℤ) :
    (((-1 : LaurentPolynomial ℤ)^n) * p).coeff w = ((-1 : ℤ)^n) * p.coeff w := by
  rw [show (-1 : LaurentPolynomial ℤ)^n = LaurentPolynomial.C ((-1 : ℤ)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coeff_supercomm {N : ℕ} (i j : State) (hi : i.Nonempty)
    (hij : i.card = j.card) (α β : FockState N) (hαβ : weight α.val = weight β.val)
    (s : ℤ) :
    (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) (weight j)
  have hL := two_mul_order_add hi hij
  have hb : -1-(L : ℤ)-(s-a) = -s-1-L+a := by ring
  congr 1
  · trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val *
      blockMode j (s-a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL, hb]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode i (-s-1-L+a) α.val k * blockMode j (s-a) k β.val)
  · congr 1
    trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
      blockMode i (-s-1-L+a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [mul_comm (fieldMatrix N true j α k),
        coeff_field_pair i j k β α k L (s-a) (by omega) hL, hb, mul_comm]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode j (s-a) α.val k * blockMode i (-s-1-L+a) k β.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eventually_fits (a : State) : ∀ᶠ N : ℕ in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop (weight a)] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  change ∀ᶠ N : ℕ in atTop, pairing i j * (if a = b then 1 else 0) = truncatedRhs i j a b s N
  by_cases hab : weight a = weight b
  · filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
    let α : FockState N := ⟨a,ha⟩
    let β : FockState N := ⟨b,hb⟩
    exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
  · exact Eventually.of_forall fun N ↦ by
      rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
      simp [show a ≠ b from fun he ↦ hab (congrArg weight he)]
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end Source362
section Source363
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
open Finset Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionEnergy_nonneg (s : Finset ℕ) : 0 ≤ fermionEnergy s :=
  Finset.sum_nonneg (fun i _ ↦ by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fermion.weight_eq_twice_energy (s : State) : (weight s : ℝ) = 2 * fermionEnergy s := by
  simp only [weight, fermionEnergy, Nat.cast_sum, Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_fermionStates {s : Finset ℕ} {H : ℝ} :
    s ∈ fermionStates H ↔ fermionEnergy s ≤ H := by
  rw [fermionStates, Fermion.mem_states, Int.le_floor, Int.cast_natCast,
    Fermion.weight_eq_twice_energy]
  constructor <;> intro h <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fermion.states_eq_fermionStates (B : ℤ) : states B = fermionStates ((B : ℝ) / 2) := by
  rw [fermionStates, show 2 * ((B : ℝ) / 2) = B by ring, Int.floor_intCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionCount_pos {H : ℝ} (hH : 0 ≤ H) : 0 < fermionCount H :=
  Finset.card_pos.mpr ⟨∅, mem_fermionStates.mpr (by simpa [fermionEnergy] using hH)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem summable_modeWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ Real.exp (-a * ((i : ℝ) + 1 / 2))) :=
  Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun _ ↦ by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_fermionWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun s : Finset ℕ ↦ Real.exp (-a * fermionEnergy s)) := by
  simpa only [fermionEnergy, Finset.mul_sum, Real.exp_sum] using
    summable_finsetProd_of_summable_nonneg (fun i ↦ Real.exp_nonneg _) (summable_modeWeight ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tsum_fermionWeight {a : ℝ} (ha : 0 < a) :
    ∑' s : Finset ℕ, Real.exp (-a * fermionEnergy s) = Real.exp (fermionLogPartition a) := by
  rw [fermionLogPartition, Real.rexp_tsum_eq_tprod (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable (summable_modeWeight ha)),
    tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _ ↦ Real.exp_nonneg _)
      (summable_modeWeight ha))]
  simp only [fermionEnergy, Finset.mul_sum, Real.exp_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionCount_le_exp {a : ℝ} (ha : 0 < a) (H : ℝ) :
    (fermionCount H : ℝ) ≤ Real.exp (a * H + fermionLogPartition a) := by
  have hsum := (summable_fermionWeight ha).sum_le_tsum (fermionStates H)
    (fun s _ ↦ (Real.exp_pos _).le)
  rw [tsum_fermionWeight ha] at hsum
  have hmin : ∑ s ∈ fermionStates H, Real.exp (-a * H) ≤
      ∑ s ∈ fermionStates H, Real.exp (-a * fermionEnergy s) :=
    Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_fermionStates.mp hs) (by linarith))
  have h := hmin.trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [Real.exp_add]
  simpa [fermionCount, ← Real.exp_add, mul_assoc, mul_comm (Real.exp (a * H))] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (a * H)).le
end
end
section
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_tilt_near_one {s c : ℝ} (hc : c < 2 * s) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < s * q + s * q ^ 3 := by
  have ht : Tendsto (fun q : ℝ ↦ s * q + s * q ^ 3) (𝓝[<] 1) (𝓝 (2 * s)) := by
    have h : Continuous (fun q : ℝ ↦ s * q + s * q ^ 3) := by fun_prop
    simpa [two_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
  have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  exact (hp.and (hlt.and (ht.eventually (eventually_gt_nhds hc)))).exists
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_log_fermionCount_div_sqrt_of_partition {A : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k → Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X)
      atTop (𝓝 (A / k)))
    (hlower : ∀ q : ℝ, 0 < q → q < 1 → ∀ᶠ X : ℝ in atTop,
      fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2 ≤
        log (fermionCount (X ^ 2))) :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √A)) := by
  have hs : 0 < √A := sqrt_pos.mpr hA
  have hsq := sq_sqrt hA.le
  have hX : ∀ᶠ X : ℝ in atTop, 0 < X := eventually_gt_atTop 0
  have hscaled : Tendsto (fun X : ℝ ↦ log (fermionCount (X ^ 2)) / X) atTop (𝓝 (2 * √A)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨q, hq, hq1, hqc⟩ := exists_tilt_near_one hc
      have hquot : A / (√A / q) = √A * q := by field_simp; nlinarith
      have hzero : Tendsto (fun X : ℝ ↦ log 2 / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have ht := ((hF (√A / q) (div_pos hs hq)).add_const (√A * q ^ 3)).sub hzero
      rw [hquot, sub_zero] at ht
      filter_upwards [ht.eventually (eventually_gt_nhds hqc), hlower q hq hq1, hX] with X h₁ h₂ hpos
      apply lt_of_lt_of_le h₁
      calc
        fermionLogPartition ((√A / q) / X) / X + √A * q ^ 3 - log 2 / X =
            (fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2) / X := by
              field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h₂ hpos.le
    · intro c hc
      have ht := (hF (√A) hs).const_add (√A)
      have heq : √A + A / √A = 2 * √A := by field_simp; nlinarith
      rw [heq] at ht
      filter_upwards [ht.eventually (eventually_lt_nhds hc), hX] with X hbound hpos
      apply lt_of_le_of_lt _ hbound
      have hcount : 0 < (fermionCount (X ^ 2) : ℝ) := by
        exact_mod_cast fermionCount_pos (sq_nonneg X)
      have hlog := (log_le_log hcount (fermionCount_le_exp (div_pos hs hpos) (X ^ 2)))
      rw [log_exp] at hlog
      calc
        log (fermionCount (X ^ 2)) / X ≤
            ((√A / X) * X ^ 2 + fermionLogPartition (√A / X)) / X :=
              div_le_div_of_nonneg_right hlog hpos.le
        _ = √A + fermionLogPartition (√A / X) / X := by field_simp
  apply (hscaled.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp [Function.comp_apply, sq_sqrt hH]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_logb_fermionCount_div_sqrt_of_log {L : ℝ}
    (h : Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 L)) :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop (𝓝 (L / log 2)) := by
  simpa only [logb, div_right_comm (log _) (log 2)] using h.div_const (log 2)
end
section
noncomputable section
section
open MeasureTheory Real Set Filter Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionProfile_pos (x : ℝ) : 0 < fermionProfile x :=
  log_pos (by simpa using exp_pos (-x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem antitone_fermionProfile : Antitone fermionProfile := by
  intro x y hxy
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr (neg_le_neg hxy)) 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem summable_profile_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ fermionProfile (a * i)) := by
  simpa only [fermionProfile, neg_mul] using Real.summable_log_one_add_of_summable
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun i : ℕ ↦ le_refl (i : ℝ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem integrable_profile_scaled {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ fermionProfile (a * x)) (Ioi 0) :=
  (antitone_fermionProfile.comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)).antitoneOn (Ici 0)
    |>.integrableOn_Ioi_zero_of_summable (summable_profile_nat ha) (fun x _ ↦ (fermionProfile_pos (a * x)).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionFreeEnergy_pos : 0 < fermionFreeEnergy := by
  have hi : IntegrableOn fermionProfile (Ioi 0) := by
    simpa using integrable_profile_scaled zero_lt_one
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (fermionProfile_pos x).le) hi).mpr
  have hs : Function.support fermionProfile = univ :=
    Set.eq_univ_of_forall fun x ↦ (fermionProfile_pos x).ne'
  rw [hs, univ_inter]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem antitone_midpoint_integral_bounds (F : ℝ → ℝ) (anti : Antitone F)
    (nonneg : ∀ x : ℝ, 0 ≤ F x) (hs : Summable (fun i : ℕ ↦ F i))
    (hi : IntegrableOn F (Ioi 0)) :
    (∫ x in Ioi 0, F x) - F 0 ≤ ∑' i : ℕ, F ((i : ℝ) + 1 / 2) ∧
    (∑' i : ℕ, F ((i : ℝ) + 1 / 2)) ≤ (∫ x in Ioi 0, F x) + F 0 := by
  have hm : Summable (fun i : ℕ ↦ F ((i : ℝ) + 1 / 2)) :=
    hs.of_nonneg_of_le (fun i ↦ nonneg _) (fun i ↦ anti (by linarith))
  have hl : ∑' i : ℕ, F ((i : ℝ) + 1 / 2) ≤ ∑' i : ℕ, F i :=
    hm.tsum_le_tsum (fun i ↦ anti (by linarith)) hs
  have hr : ∑' i : ℕ, F (i + 1 : ℕ) ≤ ∑' i : ℕ, F ((i : ℝ) + 1 / 2) :=
    (summable_nat_add_iff 1 |>.mpr hs).tsum_le_tsum (fun i ↦ anti (by push_cast; linarith)) hm
  have h₁ := (anti.antitoneOn (Ici 0)).tsum_le_integral hi (fun x _ ↦ nonneg x)
  have h₂ := (anti.antitoneOn (Ici 0)).integral_le_tsum hs (fun x _ ↦ nonneg x)
  have heq := hs.tsum_eq_zero_add
  change (∑' i : ℕ, F (i : ℝ)) = F (0 : ℕ) + ∑' i : ℕ, F (i + 1 : ℕ) at heq
  norm_cast at heq
  constructor <;> linarith only [h₁, h₂, hl, hr, heq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionLogPartition_integral_bounds {a : ℝ} (ha : 0 < a) :
    fermionFreeEnergy - a * fermionProfile 0 ≤ a * fermionLogPartition a ∧
    a * fermionLogPartition a ≤ fermionFreeEnergy + a * fermionProfile 0 := by
  let F (x : ℝ) := fermionProfile (a * x)
  have anti : Antitone F := antitone_fermionProfile.comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)
  have nonneg (x : ℝ) : 0 ≤ F x := (fermionProfile_pos _).le
  have hs : Summable (fun i : ℕ ↦ F i) := summable_profile_nat ha
  have hb := antitone_midpoint_integral_bounds F anti nonneg hs (integrable_profile_scaled ha)
  have hi : a * (∫ x in Ioi 0, F x) = fermionFreeEnergy := by
    unfold F
    rw [integral_comp_mul_left_Ioi fermionProfile _ ha, smul_eq_mul, mul_inv_cancel_left₀ ha.ne', mul_zero]
    rfl
  have hmEq : (∑' i : ℕ, F (i + 1 / 2)) = fermionLogPartition a := by
    simp only [F, fermionProfile, fermionLogPartition, neg_mul]
  have hF : F 0 = fermionProfile 0 := by simp [F]
  rw [← hmEq, ← hi, ← hF]
  constructor
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hb.1 ha.le
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hb.2 ha.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_fermionFreeEnergy :
    Tendsto (fun a : ℝ ↦ a * fermionLogPartition a) (𝓝[>] 0) (𝓝 fermionFreeEnergy) := by
  have h0 : Tendsto (fun a : ℝ ↦ a * fermionProfile 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
      (fermionProfile 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub fermionFreeEnergy) (by simpa using h0.const_add fermionFreeEnergy)
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).2
end
end
end
section
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exp_le_exp_div_of_rate {F G : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (h : Tendsto (fun X ↦ (F X - G X) / X) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X in atTop, exp (F X) ≤ exp (G X) / d := by
  have hz : Tendsto (fun X : ℝ ↦ -log d / X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-log d)
  filter_upwards [h.eventually_lt hz hc, eventually_gt_atTop (0 : ℝ)] with X hX hpos
  have hsub := (div_lt_div_iff_of_pos_right hpos).mp hX
  rw [← exp_log hd, ← exp_sub]
  exact exp_le_exp.mpr (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eventually_fermion_tilt {A k t w : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hgap : (t - k) * w + A / t - A / k < 0) :
    ∀ᶠ X : ℝ in atTop, exp ((t / X - k / X) * (w * X ^ 2) + fermionLogPartition (t / X)) ≤
      exp (fermionLogPartition (k / X)) / 4 := by
  apply eventually_exp_le_exp_div_of_rate hgap _ (by norm_num)
  refine (((hF t ht).const_add ((t - k) * w)).sub (hF k hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_fermion_tilt_tails {A q : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hq : 0 < q) (hq1 : q < 1) :
    let k := sqrt A / q
    let a := q * k
    let b := k / q
    ∀ᶠ X : ℝ in atTop, 0 < X ∧
      exp ((b / X - k / X) * (q ^ 4 * X ^ 2) + fermionLogPartition (b / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 ∧
      exp ((a / X - k / X) * X ^ 2 + fermionLogPartition (a / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 := by
  dsimp only
  let k := sqrt A / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr hA) hq
  have hAk : A = (q * k) ^ 2 := by
    rw [show q * k = sqrt A by dsimp [k]; field_simp, sq_sqrt hA.le]
  have gap₁ : (k / q - k) * q ^ 4 + A / (k / q) - A / k < 0 := by
    rw [show (k / q - k) * q ^ 4 + A / (k / q) - A / k = -(1 - q) ^ 2 * k * q ^ 2 by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k * q ^ 2 := by positivity
    linarith
  have gap₂ : (q * k - k) * 1 + A / (q * k) - A / k < 0 := by
    rw [show (q * k - k) * 1 + A / (q * k) - A / k = -(1 - q) ^ 2 * k by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k := by positivity
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_fermion_tilt hk (div_pos hk hq) hF gap₁,
    eventually_fermion_tilt hk (mul_pos hq hk) hF gap₂] with X hX h₁ h₂
  exact ⟨hX, h₁, by simpa only [one_mul] using h₂⟩
end
section
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fermionPartition_le_window {a w b : ℝ} (ha : 0 < a) (haw : a < w) (hwb : w < b)
    (L H : ℝ) : exp (fermionLogPartition w) ≤
    exp ((b - w) * L + fermionLogPartition b) + fermionCount H * exp (-w * L) +
      exp ((a - w) * H + fermionLogPartition a) := by
  classical
  let mid (s : Finset ℕ) := if s ∈ fermionStates H then exp (-w * L) else 0
  have hm : HasSum mid ((fermionCount H : ℝ) * exp (-w * L)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := fermionStates H) (f := mid)
      (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
    have hh : ∑ s ∈ fermionStates H, mid s = (fermionCount H : ℝ) * exp (-w * L) := calc
      _ = ∑ _s ∈ fermionStates H, exp (-w * L) :=
        Finset.sum_congr rfl (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
      _ = _ := by simp [fermionCount]
    exact hh ▸ h
  have hw (c : ℝ) (hc : 0 < c) : HasSum (fun s : Finset ℕ ↦ exp (-c * fermionEnergy s))
      (exp (fermionLogPartition c)) := tsum_fermionWeight hc ▸ (summable_fermionWeight hc).hasSum
  have hb := ((hw b (ha.trans (haw.trans hwb))).mul_left (exp ((b - w) * L)))
  have hr := ((hw a ha).mul_left (exp ((a - w) * H)))
  rw [exp_add, exp_add]
  apply hasSum_le _ (hw w (ha.trans haw)) ((hb.add hm).add hr)
  intro s
  have hmid : 0 ≤ mid s := by simp only [mid]; split <;> positivity
  have hlow : 0 ≤ exp ((b - w) * L) * exp (-b * fermionEnergy s) := by positivity
  have hhigh : 0 ≤ exp ((a - w) * H) * exp (-a * fermionEnergy s) := by positivity
  rcases le_total (fermionEnergy s) L with h | h
  · have he : -w * fermionEnergy s ≤ (b - w) * L + -b * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
  by_cases hs : fermionEnergy s ≤ H
  · have hle : exp (-w * fermionEnergy s) ≤ mid s := by
      simp only [mid, mem_fermionStates.mpr hs, ↓reduceIte]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    linarith
  · have he : -w * fermionEnergy s ≤ (a - w) * H + -a * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haw.le) (sub_nonneg.mpr (le_of_not_ge hs))]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
end
section
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_fermionLogPartition_scaled (k : ℝ) (hk : 0 < k) :
    Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (fermionFreeEnergy / k)) := by
  have ht : Tendsto (fun X : ℝ ↦ k / X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop k, (eventually_gt_atTop (0 : ℝ)).mono
      (fun _ hx ↦ div_pos hk hx)⟩
  refine ((tendsto_fermionFreeEnergy.comp ht).div_const k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  dsimp only [Function.comp_apply]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eventually_fermionCount_sqrt_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ X : ℝ in atTop, fermionLogPartition ((√fermionFreeEnergy / q) / X) +
      (√fermionFreeEnergy * q ^ 3) * X - log 2 ≤ log (fermionCount (X ^ 2)) := by
  let k := √fermionFreeEnergy / q
  let a := q * k
  let b := k / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr fermionFreeEnergy_pos) hq
  have ha : 0 < a := mul_pos hq hk
  have haw : a < k := by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hq1) hk]
  have hwb : k < b := (lt_div_iff₀ hq).mpr (by simpa [mul_comm] using haw)
  filter_upwards [eventually_fermion_tilt_tails fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled hq hq1] with X ⟨hX, hlow, hhigh⟩
  have hwindow := fermionPartition_le_window (div_pos ha hX)
    ((div_lt_div_iff_of_pos_right hX).mpr haw) ((div_lt_div_iff_of_pos_right hX).mpr hwb)
    (q ^ 4 * X ^ 2) (X ^ 2)
  have half : exp (fermionLogPartition (k / X)) / 2 ≤
      (fermionCount (X ^ 2) : ℝ) * exp (-(k / X) * (q ^ 4 * X ^ 2)) := by
    linarith only [hwindow, hlow, hhigh]
  have key : -(k / X) * (q ^ 4 * X ^ 2) = -((√fermionFreeEnergy * q ^ 3) * X) := by
    dsimp [k]
    field_simp
  rw [key, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at half
  rw [le_log_iff_exp_le (by exact_mod_cast fermionCount_pos (sq_nonneg X)), exp_sub, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [half]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_log_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √fermionFreeEnergy)) :=
  tendsto_log_fermionCount_div_sqrt_of_partition fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled eventually_fermionCount_sqrt_lower
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop
      (𝓝 (2 * √fermionFreeEnergy / log 2)) :=
  tendsto_logb_fermionCount_div_sqrt_of_log tendsto_log_fermionCount_div_sqrt
end
section
namespace Fermion
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_label_log_of_states {H : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun n : ℕ ↦ logb 2 ((states (H n)).card) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) := by
  have hcount : ∀ᶠ n : ℕ in atTop, 2 ≤ (states (H n)).card := by
    filter_upwards [h.eventually (eventually_gt_nhds ht)] with n hn
    by_contra! hsmall
    interval_cases (states (H n)).card <;> simp at hn
  have hbounds : ∀ᶠ n : ℕ in atTop,
      logb 2 (states (H n)).card - 1 ≤ logb 2 (Fintype.card (Label (H n))) ∧
      logb 2 (Fintype.card (Label (H n))) ≤ logb 2 (states (H n)).card := by
    filter_upwards [hcount] with n hn
    rw [card_label]
    have hc : (2 : ℝ) ≤ (states (H n)).card := by exact_mod_cast hn
    have hp : (0 : ℝ) < (states (H n)).card - 1 := by linarith
    rw [Nat.cast_sub (by omega : 1 ≤ (states (H n)).card), Nat.cast_one]
    constructor
    · have hhalf := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
          (show 0 < ((states (H n)).card : ℝ) / 2 by positivity)
          (show ((states (H n)).card : ℝ) / 2 ≤ (states (H n)).card - 1 by linarith)
      simpa [logb_div (show ((states (H n)).card : ℝ) ≠ 0 by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        logb_self_eq_one] using hhalf
    · exact logb_le_logb_of_le (by norm_num) hp (by linarith)
  have hlow := h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
  · filter_upwards [hbounds] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right hn.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  · filter_upwards [hbounds] with n hn
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_logb_cube_overhead {H : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hH : ∀ n : ℕ, (H n : ℝ) ≤ q * (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ ↦ logb 2 ((H n + 1 : ℕ) ^ 3) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_const_div_atTop_nhds_zero_nat (logb 2 (q + 1))).add (hlog.const_mul 2)
  have hupper := hup.const_mul 3
  simp only [mul_zero, add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg
      (logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_pow 3 _ (by omega) : 1 ≤ (H n + 1) ^ 3)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq' : 0 < q + 1 := by linarith
    have hm := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (show 0 < (H n : ℝ) + 1 by positivity)
      (show (H n : ℝ) + 1 ≤ (q + 1) * (n : ℝ) ^ 2 by nlinarith [hH n])
    rw [logb_mul hq'.ne' (by positivity), logb_pow] at hm
    push_cast
    rw [logb_pow]
    push_cast at hm ⊢
    have hh := div_le_div_of_nonneg_right hm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [add_div, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
end Fermion
end
section
noncomputable section
namespace Fermion
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem countCoefficient_pos : 0 < countCoefficient :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr fermionFreeEnergy_pos)) (log_pos (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_natCast_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_floor_scaled (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ) ^ 2⌋ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have he : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (tendsto_const_nhds (x := a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne']
    linarith [Int.lt_floor_add_one (a * (n : ℝ)^2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_states_log {B : ℕ → ℤ} {w : ℝ} (hw : 0 < w)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (w / countCoefficient ^ 2))) :
    Tendsto (fun n : ℕ ↦ logb 2 ((states (B n)).card) / n) atTop (𝓝 (√w)) := by
  have hc := countCoefficient_pos
  let X (n : ℕ) : ℝ := (B n : ℝ) / 2
  have hp : 0 < w / countCoefficient ^ 2 := by positivity
  have hX : Tendsto X atTop atTop := by
    refine (hB.pos_mul_atTop hp tendsto_natCast_sq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs : Tendsto (fun n : ℕ ↦ √(X n) / n) atTop (𝓝 (√w / countCoefficient)) := by
    simpa only [Real.sqrt_div (show 0 ≤ w from hw.le), Real.sqrt_sq hc.le,
      Real.sqrt_div' _ (sq_nonneg (_ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)] using hB.sqrt
  have ha := (tendsto_logb_fermionCount_div_sqrt.comp hX).mul hs
  change Tendsto _ _ (𝓝 (countCoefficient * (√w / countCoefficient))) at ha
  rw [show countCoefficient * (√w / countCoefficient) = √w by rw [mul_comm, div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change logb 2 (fermionCount (X n)) / √(X n) * (√(X n) / n) = _
  rw [states_eq_fermionStates]
  unfold fermionCount
  field_simp [ne_of_gt (sqrt_pos.mpr hn)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scaledCutoff_le (x : ℝ) (n : ℕ) :
    (scaledCutoff x n : ℝ) ≤ (2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ)^2 :=
  Nat.floor_le (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_scaledCutoff (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledCutoff x n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (x ^ 2 / countCoefficient ^ 2)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ 2 * x ^ 2 / countCoefficient ^ 2 by positivity)).comp tendsto_natCast_sq).div_const 2
  convert h using 1
  · funext n
    dsimp [scaledCutoff]
    ring
  · congr 1
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_scaledShift (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledShift δ n : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (δ / countCoefficient ^ 2)) :=
  tendsto_floor_scaled _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_shifted_cutoffs (t u δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n +
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 + δ) / countCoefficient ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n -
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 - δ) / countCoefficient ^ 2)) := by
  have h := (tendsto_scaledCutoff t).add (tendsto_scaledCutoff u)
  constructor
  · convert h.add (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
  · convert h.sub (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem eventually_dim_pos {D : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tendsto_logb_product {D Q : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hD : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 w))
    (hQ : Tendsto (fun n : ℕ ↦ logb 2 (Q n) / n) atTop (𝓝 0)) (hq : ∀ n, 0 < Q n) :
    Tendsto (fun n : ℕ ↦ logb 2 (Q n * D n : ℕ) / n) atTop (𝓝 w) := by
  refine (by simpa using hQ.add hD : Tendsto _ _ (𝓝 w)).congr' ?_
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp only [Nat.cast_mul, logb_mul (b := 2) (x := (Q n : ℝ)) (y := (D n : ℝ))
    (by exact_mod_cast (hq n).ne') (by exact_mod_cast hn.ne'), add_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_scaled_dimensions (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2 + u^2) < δ) (hhi : δ < t^2 + u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop, 0 < Fintype.card (Label (H n)) ∧ 0 < (states (E n)).card) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ logb 2 ((states (E n)).card) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n + 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 + δ))) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n - 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 - δ))) := by
  let H := scaledCutoff t
  let E := scaledCutoff u
  let s := scaledShift δ
  have hstate (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ ↦ logb 2 ((states (scaledCutoff x n)).card) / n) atTop (𝓝 x) := by
    have hx' := @tendsto_states_log (fun n ↦ (scaledCutoff x n : ℤ)) (x^2) (by positivity)
      (by simpa only [Int.cast_natCast] using tendsto_scaledCutoff x)
    simpa only [sqrt_sq hx.le] using hx'
  have hlabel := tendsto_label_log_of_states ht (hstate t ht)
  have htag := tendsto_logb_cube_overhead (by positivity : 0 ≤ 2 * t^2 / countCoefficient^2)
    (scaledCutoff_le t)
  obtain ⟨hp, hm⟩ := tendsto_shifted_cutoffs t u δ
  refine ⟨H, E, s, (eventually_dim_pos ht hlabel).and (eventually_dim_pos hu (hstate u hu)),
    hlabel, hstate u hu, ?_, ?_⟩
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hp)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hm)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end Source363
section Source364
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Filter Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev W (X : Type) := wire X ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev wl {S : Type} := @Layout.wire S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)
variable {X Y R R' : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure Cut (X Y R : Type) where
  left : X → Y → R → ℂ
  right : X → Y → R → ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Cut.eval [Fintype R] (f : Cut X Y R) (q : Quad X Y) : ℂ :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [tmul_apply, W, wire, Cut.eval, rev, Factors.entry, he, he'] using congrArg (Int.cast : ℤ → ℂ) (hF i j a b).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Cut.sub {X' : Type} (f : Cut X Y R) (i : X' → X) : Cut X' Y R :=
  ⟨f.left ∘ i, f.right ∘ i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Works.sub {X' : Type} [Fintype R] [Fintype R'] {f : Cut X Y R} {g : Cut X Y R'}
    (h : Works f g) {i : X' → X} (hi : Function.Injective i) :
    Works (f.sub i) (g.sub i) := by
  funext ⟨⟨a,b⟩,q⟩
  classical
  have he : W X' (a,b) = W X (i a, i b) := if_congr hi.eq_iff.symm rfl rfl
  rw [tmul_apply, he]
  exact congrFun h ((i a, i b), q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem unbalanced (X : Type) [Fintype X] (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ (Y R R' : Type) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
        (_ : Nonempty Y) (_ : Nonempty R) (_ : Nonempty R')
        (f : Cut (Fin n → X) Y R) (g : Cut (Fin n → X) Y R'),
        Works f g ∧ bits R ≤ bits Y + (c + ε)*n ∧ bits R' ≤ bits Y + (-c + ε)*n := by
  obtain ⟨t,htx,htc⟩ := exists_gt (max (bits X) |c|) |>.imp fun _ => max_lt_iff.mp
  have ht := (bits_nonneg _).trans_lt htx
  have hsq : c^2 < t^2 := by simpa using pow_lt_pow_left₀ htc (abs_nonneg c) (two_ne_zero)
  obtain ⟨u,hu⟩ := exists_gt (max t (t^2 / (2*ε)))
  rw [max_lt_iff, div_lt_iff₀ (by positivity : 0 < 2*ε)] at hu
  have hp : 0 < t^2 + u^2 + 2*u*c := by linarith only [hsq, sq_nonneg (u+c)]
  have hm : 0 < t^2 + u^2 - 2*u*c := by linarith only [hsq, sq_nonneg (u-c)]
  obtain ⟨x,y,r,r', hx,hy,hr,hr', hs⟩ := shifted t u (2*u*c) ht (ht.trans hu.1)
    (by linarith only [hp]) (by linarith only [hm])
  have hpr : Real.sqrt (t^2 + u^2 + 2*u*c) < u + (c+ε) := by
    rw [Real.sqrt_lt' (by linarith only [hu.1,(abs_lt.mp htc).1,hε])]
    linarith only [hu.2, sq_nonneg (c+ε)]
  have hmr : Real.sqrt (t^2 + u^2 - 2*u*c) < u + (-c+ε) := by
    rw [Real.sqrt_lt' (by linarith only [hu.1,(abs_lt.mp htc).2,hε])]
    linarith only [hu.2, sq_nonneg (-c+ε)]
  filter_upwards [eventually_gt_atTop 0, hs, hx.eventually_const_lt htx,
    hy.eventually_const_lt (ht.trans hu.1), hr.eventually_const_lt (Real.sqrt_pos.mpr hp),
    hr'.eventually_const_lt (Real.sqrt_pos.mpr hm),
    hr.eventually_lt (hy.add_const _) hpr, hr'.eventually_lt (hy.add_const _) hmr]
    with n hn hcut hx' hy' hr0 hr'0 hrn hr'n
  obtain ⟨Z,Y,R,R',_,_,_,_,f,g,hZ,hY,hR,hR',h⟩ := hcut
  have := nonempty_of_bits_eq hn ((bits_nonneg _).trans_lt hx') hZ
  classical
  have hc : bits (Fin n → X) ≤ bits Z := by
    rw [bits_fun, Nat.card_fin, mul_comm, hZ]
    gcongr
  have he := (card_le_rpow_bits (Fin n → X)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc)
  rw [rpow_bits] at he
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (Nat.cast_le.mp he)
  refine ⟨Y,R,R',inferInstance,_,_, nonempty_of_bits_eq hn hy' hY, nonempty_of_bits_eq hn hr0 hR,
    nonempty_of_bits_eq hn hr'0 hR', _, _, h.sub e.injective, ?_, ?_⟩
  · rw [hY,hR, ← add_mul]; exact mul_le_mul_of_nonneg_right hrn.le (by positivity)
  · rw [hY,hR', ← add_mul]; exact mul_le_mul_of_nonneg_right hr'n.le (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem w_ne (X : Type) [Nonempty X] : W X ≠ 0 := by
  intro h
  let x : X := Classical.ofNonempty
  simpa [W, wire] using congrFun h (x,x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tmul_ne {T : X → ℂ} {U : Y → ℂ} :
    tmul T U ≠ 0 ↔ T ≠ 0 ∧ U ≠ 0 := by
  simp [tmul_apply, Function.ne_iff, exists_and_right, exists_and_left]
namespace LogPrice
variable {S : Type} (P : LogPrice S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Charge [Finite X] (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  T ≠ 0 → P.val L T ≤ p
section Calculus
variable [Finite X]
variable {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ} {p q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bound (L : Layout S X) (T : X → ℂ) : P.Charge L T (P.val L T) := fun _ => le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem winner (L : Layout S X) {T' : X → ℂ} (h : T + T' ≠ 0) :
    (T ≠ 0 ∧ P.val L (T+T') ≤ P.val L T + P.penalty) ∨
    (T' ≠ 0 ∧ P.val L (T+T') ≤ P.val L T' + P.penalty) := by
  by_cases hT : T = 0
  · rw [hT, zero_add] at h ⊢
    exact Or.inr ⟨h, le_add_of_nonneg_right P.penalty_nonneg⟩
  by_cases hT' : T' = 0
  · rw [hT', add_zero]
    exact Or.inl ⟨hT, le_add_of_nonneg_right P.penalty_nonneg⟩
  have hv := P.add L hT hT' h
  rcases le_total (P.val L T') (P.val L T) with hle|hle
  · rw [max_eq_left hle] at hv; exact Or.inl ⟨hT,hv⟩
  · rw [max_eq_right hle] at hv; exact Or.inr ⟨hT',hv⟩
variable {P}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Charge.res [Finite Y] (h : P.Charge L T p) (hr : L.Res T M U) : P.Charge M U p := by
  intro hu
  apply (P.restriction hu hr).trans
  apply h
  rintro rfl
  obtain ⟨f,_,he⟩ := hr
  apply hu
  funext y
  simp [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Charge.pull [Finite Y] (h : P.Charge L T p) {f : Y → X} (hf : M.Local L f) :
    P.Charge M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Charge.contract [Fintype Y] {V : X × Y → ℂ} (h : P.Charge (L.prod M) V p) :
    P.Charge L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Charge.mul {T' : X → ℂ} (h : P.Charge L T p) (k : P.Charge L T' q) :
    P.Charge L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  intro he
  obtain ⟨he,he'⟩ := tmul_ne.mp he
  rw [P.prod _ _ he he']
  exact add_le_add (h he) (k he')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Charge.add {T' : X → ℂ} (h : P.Charge L T p) (k : P.Charge L T' q) :
    P.Charge L (T+T') (max p q + P.penalty) := by
  intro he
  rcases P.winner L he with ha|ha
  · exact ha.2.trans (add_le_add_left ((h ha.1).trans (le_max_left ..)) _)
  · exact ha.2.trans (add_le_add_left ((k ha.1).trans (le_max_right ..)) _)
variable (P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem equiv [Finite Y] {e : Y ≃ X} (he : M.Local L e) (hne : T ≠ 0)
    (h : ∀ y, U y = T (e y)) :
    U ≠ 0 ∧ P.val M U = P.val L T := by
  have hr : T = fun x => U (e.symm x) := by funext; simp [h]
  have hu : U ≠ 0 := fun hv => hne (by rw [hr, hv]; rfl)
  refine ⟨hu, le_antisymm (P.restriction hu ?_) (P.restriction hne ?_)⟩
  · rw [funext h]; exact Layout.res_pull _ he
  · rw [hr]; exact Layout.res_pull _ he.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.Charge (wl a b X) (W X) (P.d a b * bits X) :=
  fun _ => (P.wire ..).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem at_charge {a : S} (h : L.At a T) : P.Charge L T 0 := by
  have hr := Layout.res_pull_mul (W Unit) (L.local_const (wl a a Unit) ((),())) h.pure
  simpa [W, Tensor.wire, bits_subsingleton] using (P.wire_charge a a Unit).res hr
variable {P}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → ℂ}
    (h : P.Charge (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    P.Charge L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((P.wire_charge _ _ _).pull hk)).contract
end Calculus
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem move_first [Fintype X] [Nonempty X] [Finite Y] (a b : S) (L : Layout S Y)
    {T : X × Y → ℂ} (ht : T ≠ 0) :
    P.val ((Layout.atom a X).prod L) T ≤
    P.val ((Layout.atom b X).prod L) T + P.d a b * bits X := by
  have he : (((Layout.atom a X).prod L).prod (.atom b X)).Local ((Layout.atom b X).prod L)
      (fun x => (x.2, x.1.2)) := fun _ _ _ h => ⟨h.2,h.1.2⟩
  have hf : ((Layout.atom a X).prod L).At a Prod.fst := fun _ _ h => h.1 rfl
  exact (((P.bound _ T).pull he).send hf) ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem triangle (a b c : S) : P.d a c ≤ P.d a b + P.d b c := by
  have h := P.move_first a b (.atom c Bool) (w_ne Bool)
  change P.val (Layout.wire _ _ Bool) (Tensor.wire Bool ℂ) ≤ P.val (Layout.wire _ _ Bool) (Tensor.wire Bool ℂ) + _ at h
  rwa [P.wire, P.wire, bits_bool, mul_one, mul_one, mul_one, add_comm] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem comm (a b : S) : P.d a b = P.d b a := by
  have he : (Layout.wire a b Bool).Local (Layout.wire b a Bool) (Equiv.prodComm ..) :=
    fun _ _ _ h => ⟨h.2,h.1⟩
  have h := (P.equiv he (w_ne Bool) (U := W Bool)
    (fun _ => by simp [W, Tensor.wire, eq_comm])).2
  unfold W at h
  simpa [P.wire, bits_bool] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem self (a : S) : P.d a a = 0 := by
  have ha : (Layout.wire a a Bool).At a (Tensor.wire Bool ℂ) :=
    fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))
  have he := P.at_charge ha (w_ne _)
  rw [P.wire, bits_bool, mul_one] at he
  linarith only [he, P.triangle a a a]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem nonneg (a b : S) : 0 ≤ P.d a b := by
  linarith only [P.triangle a b a, P.self a, P.comm a b]
section Cut
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → ℂ)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    P.Charge L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((P.at_charge h).send (hi.pull (L.local_fst _))).send hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cut [Fintype R] [Nonempty R] (f : Cut X Y R) (x y z w p p' : S) :
    P.Charge ((wl x y X).prod (wl z w Y)) f.eval
      (P.cost x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := P.centered f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := P.centered f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cut_rev [Fintype R] [Nonempty R] (f : Cut X Y R) (x y z w p p' : S) :
    P.Charge ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (P.cost x y w z p p' (bits X) (bits Y) (bits R)) :=
  (P.cut f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
end Cut
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem crossing (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (P.cost x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (P.cost x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => P.cost x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (P.cost x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.penalty) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (P.cut f x y z w p p').add (P.cut_rev g x y z w m m')
  rw [← hw] at hq
  have hv := hq (tmul_ne.mpr ⟨w_ne _,w_ne _⟩)
  rw [P.prod _ _ (w_ne _) (w_ne _)] at hv
  unfold W wl at hv
  rw [P.wire,P.wire,hX,hY,hR,hR'] at hv
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  convert hv using 1
  · ring
  · unfold cost; ring_nf
variable {Z I : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Landscape (f : S → S → ℝ) : Prop :=
  ∃ (X Z I : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype I)
    (L : Layout S I) (T : X × Z × I → ℂ) (k b : ℝ),
    T ≠ 0 ∧ 0 < k ∧ ∀ x y, P.val (placed X Z L x y) T = k * f x y + b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem landscape_d : P.Landscape P.d := by
  let L := Layout.subsingle S Unit
  let e : Bool × Bool × Unit ≃ Bool × Bool :=
    ⟨fun v => (v.1,v.2.1), fun v => (v.1,v.2,()), fun _ => rfl, fun _ => rfl⟩
  refine ⟨_,_,_, inferInstance, inferInstance, inferInstance,
    L, W Bool ∘ e, 1, 0, ?_, zero_lt_one, ?_⟩
  · intro h
    apply w_ne Bool
    funext v
    obtain ⟨v,rfl⟩ := e.surjective v
    exact congrFun h v
  · intro x y
    have he : (placed Bool Bool L x y).Local (Layout.wire x y Bool) e :=
      fun _ _ _ h => ⟨h.1,h.2.1⟩
    simpa [W,P.wire,bits_bool] using (P.equiv he (w_ne Bool) (U := W Bool ∘ e) (fun _ => rfl)).2
variable {P} {f : S → S → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Landscape.swap [Nonempty S] (h : P.Landscape f) :
    P.Landscape (fun y x => f x y) := by
  obtain ⟨X,Z,I,_,_,_,L,T,k,b,ht,hk,h⟩ := h
  let e : Z × X × I ≃ X × Z × I :=
    ⟨fun v => (v.2.1,v.1,v.2.2), fun v => (v.2.1,v.1,v.2.2), fun _ => rfl, fun _ => rfl⟩
  have he (x y : S) := P.equiv
    (show (placed Z X L y x).Local (placed X Z L x y) e from
      fun _ _ _ h => ⟨h.2.1,h.1,h.2.2⟩)
    ht (U := T ∘ e) (fun _ => rfl)
  let s : S := Classical.ofNonempty
  exact ⟨_,_,_, inferInstance, inferInstance, inferInstance, L, T ∘ e, k, b, (he s s).1, hk,
    fun y x => (he x y).2.trans (h x y)⟩
variable (P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def PullTo (a b : S) (f g : S → S → ℝ) (c : ℝ) : Prop :=
  ∀ {x : S} {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → Between P.d a b x t → ∀ y,
    g x y ≤ f x y ∧ g x y ≤ f b y + (1-t)*c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem null_pull (h : P.Landscape f) {a b : S} (he : P.d a b = 0) {c : ℝ} (hc : 0 ≤ c) :
    P.PullTo a b f f c := by
  obtain ⟨X,Z,I,_,_,_,L,T,k,b₀,ht,hk,h⟩ := h
  have : Nonempty X := ⟨(Function.ne_iff.mp ht).choose.1⟩
  intro x t ht' hx y
  refine ⟨le_rfl, le_add_of_le_of_nonneg ?_ (mul_nonneg (by exact sub_nonneg.mpr ht'.2) hc)⟩
  have hv := P.move_first x b ((Layout.atom y Z).prod L) ht
  unfold placed at h
  rwa [h,h,hx.2,he,mul_zero,zero_mul,add_zero, add_le_add_iff_right, mul_le_mul_iff_right₀ hk] at hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem pull_of_routes {a b : S} {g : S → S → ℝ} {k u v c : ℝ}
    (hk : 0 < k) (hv : (v-u)*P.d a b ≤ k*c)
    (hr : ∀ x y z, k * g x y + P.d a b * u ≤
      k * f z y + u*(P.d a x + P.d b z) + v*P.d x z) :
    P.PullTo a b f g c := by
  intro x t ht hx y
  constructor
  · have h := hr x y x
    rw [P.self,P.comm b x,hx.1,hx.2] at h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h]
  · have h := hr x y b
    rw [P.self,hx.1,hx.2] at h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def SplitGoal (f : S → S → ℝ) (a b x y : S) (c ε : ℝ) : Prop :=
  ∃ g, P.Landscape g ∧ f x y ≤ g x y + ε ∧
    (P.PullTo a b f g (c+ε) ∨ P.PullTo b a f g (-c+ε))
section Split
variable [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def insertCut (T : X × Z × I → ℂ) (V : Quad X Y → ℂ)
    (w : X × Z × I × (Y × Y)) :=
  ∑ j, T (j,w.2.1,w.2.2.1) * V ((w.1,j),w.2.2.2)
variable [Fintype Z] [Fintype I] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem charge_insert (L : Layout S I) (T : X × Z × I → ℂ)
    {x z a b : S} (y : S) {V : Quad X Y → ℂ} {q : ℝ}
    (h : P.Charge ((wl x z X).prod (wl a b Y)) V q) :
    P.Charge (placed X Z (L.prod (wl a b Y)) x y)
      (insertCut T V) (P.val (placed X Z L z y) T + q) := by
  let M := (placed X Z (L.prod (wl a b Y)) x y).prod (.atom z X)
  have h₁ : M.Local (placed X Z L z y) (fun w => (w.2,w.1.2.1,w.1.2.2.1)) :=
    fun _ _ _ hw => ⟨hw.2,hw.1.2.1,hw.1.2.2.1⟩
  have h₂ : M.Local ((wl x z X).prod (wl a b Y)) (fun w => ((w.1.1,w.2),w.1.2.2.2)) :=
    fun _ _ _ hw => ⟨⟨hw.1.1,hw.2⟩, hw.1.2.2.2⟩
  exact (((P.bound _ T).pull h₁).mul (h.pull h₂)).contract
variable [Nonempty Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem price_insert_sum {V V' : Quad X Y → ℂ}
    (hv : tmul (W X) (W Y) = V + V')
    (L : Layout S I) {T : X × Z × I → ℂ} (ht : T ≠ 0)
    (a b x y : S) :
    insertCut T V + insertCut T V' ≠ 0 ∧
    P.val (placed X Z (L.prod (wl a b Y)) x y) (insertCut T V + insertCut T V') =
      P.val (placed X Z L x y) T + P.d a b * bits Y := by
  rw [← P.wire, ← P.prod _ _ ht (w_ne _)]
  let e : (X × Z × I × (Y × Y)) ≃ (X × Z × I) × (Y × Y) :=
    ⟨fun w => ((w.1,w.2.1,w.2.2.1),w.2.2.2),
     fun w => (w.1.1,w.1.2.1,w.1.2.2,w.2), fun _ => rfl, fun _ => rfl⟩
  refine P.equiv (e := e) (fun _ _ _ hw => ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩)
    (tmul_ne.mpr ⟨ht,w_ne _⟩) ?_
  intro w
  have he := congrFun hv
  unfold W at he
  simp only [tmul_apply, Pi.add_apply] at he
  classical
  simp only [Pi.add_apply, insertCut, ← Finset.sum_add_distrib, ← mul_add, ← he]
  simp [tmul_apply, Tensor.wire, e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem split_finite
    [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R']
    {T : X × Z × I → ℂ} (ht : T ≠ 0) {k B : ℝ} (hk : 0 < k) (L : Layout S I)
    (h : ∀ x y, P.val (placed X Z L x y) T = k * f x y + B)
    {a b : S} (x₀ y₀ : S) {F : Cut X Y R} {G : Cut X Y R'} (hw : Works F G)
    {c ε : ℝ} (hp : (bits R - bits Y) * P.d a b ≤ k*(c+ε))
    (hm : (bits R' - bits Y) * P.d a b ≤ k*(-c+ε))
    (hpen : P.penalty ≤ k*ε) :
    P.SplitGoal f a b x₀ y₀ c ε := by
  have : Nonempty X := ⟨(Function.ne_iff.mp ht).choose.1⟩
  let M := L.prod (wl a b Y)
  let B' := B + P.d a b * bits Y
  let pr := fun V x y => P.val (placed X Z M x y) (insertCut T V)
  let g := fun V x y => (pr V x y - B') / k
  have hg V x y : pr V x y = k * g V x y + B' := by
    unfold g
    rw [mul_div_cancel₀ _ hk.ne', sub_add_cancel]
  have win (V : Quad X Y → ℂ)
      (hw : insertCut T V ≠ 0 ∧
        k * f x₀ y₀ + B + P.d a b * bits Y ≤ pr V x₀ y₀ + P.penalty)
      (hp : P.PullTo a b f (g V) (c+ε) ∨ P.PullTo b a f (g V) (-c+ε)) :
      P.SplitGoal f a b x₀ y₀ c ε := by
    refine ⟨_, ⟨_,_,_, inferInstance, inferInstance, inferInstance,
      M,_,_,_,hw.1,hk,hg V⟩, ?_, hp⟩
    have hv := hg V x₀ y₀
    unfold B' at hv
    apply le_of_mul_le_mul_left _ hk
    linarith only [hw.2,hv,hpen]
  obtain ⟨hne,hv⟩ := P.price_insert_sum hw L ht a b x₀ y₀
  have hor := P.winner (placed X Z M x₀ y₀) hne
  unfold M at hor
  rw [hv,h] at hor
  rcases hor with hw | hw
  · apply win F.eval hw
    left
    apply P.pull_of_routes hk hp
    intro x y z
    have hh := P.charge_insert L T y (P.cut F x z a b x z) hw.1
    change pr F.eval x y ≤ _ at hh
    rw [hg,h] at hh
    unfold B' cost at hh
    rw [P.self,P.self] at hh
    linarith only [hh]
  · apply win (G.eval ∘ rev) hw
    right
    rw [P.comm] at hm
    apply P.pull_of_routes hk hm
    intro x y z
    have hh := P.charge_insert L T y (P.cut_rev G x z a b x z) hw.1
    change pr (G.eval ∘ rev) x y ≤ _ at hh
    rw [hg,h] at hh
    unfold B' cost at hh
    rw [P.self,P.self,P.comm a b] at hh
    linarith only [hh]
end Split
variable {P}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Landscape.split (hf : P.Landscape f) (a b x y : S) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P.SplitGoal f a b x y c ε := by
  rcases (P.nonneg a b).eq_or_lt with he|he
  · refine ⟨f,hf,le_add_of_nonneg_right hε.le, ?_⟩
    rcases le_total 0 c with h|h
    · exact Or.inl (P.null_pull hf he.symm (add_nonneg h hε.le))
    · exact Or.inr (P.null_pull hf ((P.comm _ _).trans he.symm)
        (add_nonneg (neg_nonneg.mpr h) hε.le))
  obtain ⟨X,Z,I,_,_,_,L,T,k,B,ht,hk,h⟩ := hf
  let s := k / P.d a b
  have hs : 0 < s := div_pos hk he
  obtain ⟨n,hn,hpen,Y,R,R',_,_,_,_,_,_,F,G,hw,hp,hm⟩ := (eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.penalty/(k*ε)))).and
      (unbalanced X (s*c) (mul_pos hs hε))) |>.exists
  let e : ((Fin n → X) × (Fin n → Z) × (Fin n → I)) ≃ (Fin n → X × Z × I) :=
    ⟨fun w i => (w.1 i,w.2.1 i,w.2.2 i),
     fun w => (fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2),
     fun _ => rfl, fun _ => rfl⟩
  have hne : tpow T n ≠ 0 := by
    obtain ⟨w,hw⟩ := Function.ne_iff.mp ht
    exact Function.ne_iff.mpr ⟨fun _ => w, Finset.prod_ne_zero_iff.mpr (fun _ _ => hw)⟩
  have hl (x y : S) := P.equiv
    (show (placed _ _ (L.pow n) x y).Local ((placed X Z L x y).pow n) e from
      fun _ _ _ hv i => ⟨fun h => congrFun (hv.1 h) i, fun h => congrFun (hv.2.1 h) i, hv.2.2 i⟩)
    hne (U := tpow T n ∘ e) (fun _ => rfl)
  classical
  have hdim {D u : ℝ} (hd : D ≤ bits Y + (s*u + s*ε)*n) :
      (D - bits Y)*P.d a b ≤ (n*k)*(u+ε) := by
    rw [← mul_add] at hd
    rw [← show s * P.d a b = k from div_mul_cancel₀ _ he.ne']
    linarith only [mul_le_mul_of_nonneg_right hd he.le]
  rw [← mul_neg] at hm
  refine P.split_finite (k := n*k) (B := n*B) (hl x y).1 (by positivity) (L.pow n) ?_
    x y hw (hdim hp) (hdim hm) ?_
  · intro x y
    rw [(hl x y).2,P.pow _ ht,h]
    ring
  · rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos hk hε)).mp hpen
open Set
variable {a b z a' b' z' : S} {t : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Landscape.single (hf : P.Landscape f)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Between P.d a b z t) (y : S) :
    f z y ≤ (1-t) * f a y + t * f b y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ := hf.split a b z y (f a y - f b y) (half_pos hε)
  · linarith only [h, (hp ht hz y).2, mul_nonneg ht.1 hε.le]
  · have ht' : 1-t ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hz' : Between P.d b a z (1-t) := by
      unfold Between
      rw [P.comm b z, P.comm z a, P.comm b a, sub_sub_cancel]
      exact ⟨hz.2,hz.1⟩
    linarith only [h, (hp ht' hz' y).2, mul_nonneg ht'.1 hε.le]
variable {g : S → S → ℝ} {c ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem PullTo.start (h : P.PullTo a b f g c) (y : S) :
    g a y ≤ f a y ∧ g a y ≤ f b y + c := by
  simpa using h (left_mem_Icc.mpr zero_le_one)
    (show Between P.d a b a 0 by simp [Between,P.self]) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem PullTo.stop (h : P.PullTo a b f g c) (y : S) : g b y ≤ f b y :=
  (h (right_mem_Icc.mpr zero_le_one)
    (show Between P.d a b b 1 by simp [Between,P.self]) y).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Landscape.couple (hf : P.Landscape f)
    (a b z a' b' z' : S) (hε : 0 < ε) :
    ∃ g, P.Landscape g ∧ f z z' ≤ g z z' + ε ∧
      g a a' ≤ f a a' ∧ g b b' ≤ f b b' ∧
      g a b' + g b a' ≤ (f a a' + f b b' + f a b' + f b a')/2 + ε := by
  obtain ⟨g,hg,h,hp|hp⟩ := hf.split a b z z' ((f a a' - f b a' + f a b' - f b b')/2) hε
  · refine ⟨_,hg,h,(hp.start _).1,hp.stop _, ?_⟩
    linarith only [(hp.start b').2, hp.stop a']
  · refine ⟨_,hg,h,hp.stop _,(hp.start _).1, ?_⟩
    linarith only [(hp.start a').2, hp.stop b']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Landscape.joint [Nonempty S] (hf : P.Landscape f)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Between P.d a b z t)
    (hz' : Between P.d a' b' z' t) :
    f z z' ≤ (1-t)*f a a' + t*f b b' := by
  let u := fun n : ℕ => (1-t)*t*(1/2:ℝ)^n
  let avg := fun (r : ℝ) (f : S → S → ℝ) =>
    (1-t-r)*f a a' + (t-r)*f b b' + r*(f a b' + f b a')
  suffices h : ∀ n, f z z' ≤ avg (u n) f by
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul ((1-t)*t)
    have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
    simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  intro n
  induction n generalizing f with
  | zero =>
    unfold avg u
    linarith only [hf.single ht hz z',
      mul_le_mul_of_nonneg_left (hf.swap.single ht hz' a) h1,
      mul_le_mul_of_nonneg_left (hf.swap.single ht hz' b) ht.1]
  | succ n ih =>
    have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg h1 ht.1) (by positivity)
    have hu : u n ≤ (1-t)*t := mul_le_of_le_one_right (mul_nonneg h1 ht.1)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hl : 0 ≤ 1-t-u n :=
      sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right h1 ht.2))
    have hr : 0 ≤ t-u n := by linarith only [hu, sq_nonneg t]
    have he : u n ≤ 1 := (sub_nonneg.mp hr).trans ht.2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g,hg,hz,ha,hb,hc⟩ := hf.couple a b z a' b' z' (half_pos hε)
    rw [show u (n+1) = u n * (1/2) by simp only [u,pow_succ,mul_assoc]]
    have hi := ih hg
    unfold avg at hi ⊢
    linarith only [hz, hi, mul_le_mul_of_nonneg_left ha hl, mul_le_mul_of_nonneg_left hb hr,
      mul_le_mul_of_nonneg_left hc h0, mul_le_mul_of_nonneg_right he hε.le]
end LogPrice
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PriceGeometry.assemblyStep : PriceGeometry := by
  constructor
  intro S _ _ P
  exact {
    self := P.self
    comm := P.comm
    triangle := P.triangle
    convex := fun _ _ _ _ _ _ _ => P.landscape_d.joint
    crossing := P.crossing
  }
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end Source364
end Port322

