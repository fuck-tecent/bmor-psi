import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.AtomData

namespace AquilaSpline
namespace KernelCert

def corrBase : ℤ := 2^100

def signedPack (B : ℤ) (v : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,i => v i + B*signedPack B v n (i+1)

def reflectedCorr (i : ℕ) := corrTable (if i ≤ 1024 then 1024-i else i-1024)

set_option maxRecDepth 32768 in
theorem corrPack_verified :
    signedPack corrBase (fun i ↦ diffTable (1024-i)) 1025 0 * signedPack corrBase diffTable 1025 0 =
      signedPack corrBase reflectedCorr 2049 0 := by decide +kernel

open Finset

def digitPoly (B : ℤ) (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i*B^i

theorem digitPoly_succ (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    digitPoly B f (n+1) = f 0+B*digitPoly B (fun i ↦ f (i+1)) n := by
  have he (i : ℕ) : f (i+1)*B^(i+1) = B*(f (i+1)*B^i) := by rw [pow_succ]; ring
  rw [digitPoly,Finset.sum_range_succ',digitPoly]
  simp only [he,← Finset.mul_sum,pow_zero,mul_one]
  exact add_comm _ _

theorem signedPack_poly (B : ℤ) (f : ℕ → ℤ) (n i : ℕ) :
    signedPack B f n i = digitPoly B (fun j ↦ f (i+j)) n := by
  induction n generalizing i with
  | zero => simp [signedPack,digitPoly]
  | succ n ih =>
    rw [signedPack,digitPoly_succ,ih]
    simp only [Nat.add_zero]
    have hd : (fun j : ℕ ↦ f (i+1+j)) = (fun j : ℕ ↦ f (i+(j+1))) :=
      funext (fun j ↦ congrArg f (by omega))
    rw [hd]

theorem signedPack_zero (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    signedPack B f n 0 = digitPoly B f n := by simpa only [Nat.zero_add] using signedPack_poly B f n 0

theorem digitPoly_injective {B : ℤ} (hB : 0 < B) (n : ℕ) (f g : ℕ → ℤ)
    (hbound : ∀ k < n, |f k-g k| < B)
    (heq : digitPoly B f n = digitPoly B g n) : ∀ k < n, f k = g k := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    rw [digitPoly_succ,digitPoly_succ] at heq
    have hd : B ∣ f 0-g 0 := ⟨digitPoly B (fun j ↦ g (j+1)) n-digitPoly B (fun j ↦ f (j+1)) n,by linear_combination heq⟩
    have hz := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (hbound 0 (Nat.zero_lt_succ _)))
    rw [hz,add_right_inj] at heq
    have ht := mul_left_cancel₀ hB.ne' heq
    intro k hk
    cases k with
    | zero => exact hz
    | succ k => exact ih (fun j ↦ f (j+1)) (fun j ↦ g (j+1)) (fun j hj ↦ hbound (j+1) (by omega)) ht k (by omega)

def quadraticCoeff (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range 1025, ∑ j ∈ range 1025, if 1024-i+j=k then v i*v j else 0

theorem reflected_atom_poly (B : ℤ) (f : ℕ → ℤ) :
    digitPoly B (fun i ↦ f (1024-i)) 1025 = ∑ i ∈ range 1025, f i*B^(1024-i) := by
  have ht := Finset.sum_range_reflect (fun j ↦ f j*B^(1024-j)) 1025
  apply Eq.trans _ ht
  apply Finset.sum_congr rfl
  intro i hi
  have hb := Finset.mem_range.mp hi
  have h1 : 1025-1-i=1024-i := by omega
  rw [h1,show 1024-(1024-i)=i by omega]

theorem quadraticCoeff_poly (B : ℤ) (v : ℕ → ℤ) :
    digitPoly B (fun i ↦ v (1024-i)) 1025 * digitPoly B v 1025 =
      digitPoly B (quadraticCoeff v) 2049 := by
  rw [reflected_atom_poly,digitPoly,digitPoly]
  have h := group_pairs (range 1025) (range 2049) (fun i j : ℕ ↦ 1024-i+j)
    (fun i j ↦ v i*v j) (fun k ↦ B^k) (by
      intro i hi j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega))
  apply Eq.trans _ h
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem centered_bound (x m : ℕ) (hm : 0 < m) :
    |((Nat.mod x (2*m) : ℕ):ℤ)-(m:ℤ)| ≤ (m:ℤ) := by
  have hl : 0 ≤ ((Nat.mod x (2*m):ℕ):ℤ) := Int.natCast_nonneg _
  have hh : ((Nat.mod x (2*m):ℕ):ℤ) < 2*(m:ℤ) := by exact_mod_cast Nat.mod_lt x (show 0<2*m by omega)
  rw [abs_le]
  constructor <;> linarith

theorem diffTable_bound (i : ℕ) : |diffTable i| ≤ 137438953472 := centered_bound _ 137438953472 (by decide)

theorem corrTable_bound (i : ℕ) : |corrTable i| ≤ 4722366482869645213696 := centered_bound _ 4722366482869645213696 (by decide)

theorem abs_sum_bound (n : ℕ) (f : ℕ → ℤ) {c : ℤ} (hf : ∀ i < n, |f i| ≤ c) :
    |∑ i ∈ range n, f i| ≤ (n:ℤ)*c := by
  calc
    _ ≤ ∑ i ∈ range n, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n,c := Finset.sum_le_sum (fun i hi ↦ hf i (Finset.mem_range.mp hi))
    _ = _ := by simp

theorem packed_coefficient_bound (k : ℕ) :
    |quadraticCoeff diffTable k-reflectedCorr k| < corrBase := by
  have h1 (i j : ℕ) : |if 1024-i+j=k then diffTable i*diffTable j else 0| ≤ 137438953472^2 := by
    by_cases hh : 1024-i+j=k
    · rw [ite_eq_left hh,abs_mul,sq]
      exact mul_le_mul (diffTable_bound _) (diffTable_bound _) (abs_nonneg _) (by decide)
    · rw [ite_eq_right hh,abs_zero]
      decide
  have h2 : |quadraticCoeff diffTable k| ≤ 1025*(1025*137438953472^2) :=
    abs_sum_bound 1025 _ (fun i _ ↦ abs_sum_bound 1025 _ (fun j _ ↦ h1 i j))
  have h3 : |reflectedCorr k| ≤ 4722366482869645213696 := corrTable_bound _
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans_lt
  rw [abs_neg]
  exact (add_le_add h2 h3).trans_lt (by decide : (1025*(1025*137438953472^2)+4722366482869645213696:ℤ) < corrBase)

theorem quadraticCoeff_diagonal {k : ℕ} :
    quadraticCoeff diffTable (1024+k) = diagonal (k:ℤ) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hh : 1024-i+j=1024+k ↔ (j:ℤ)-(i:ℤ)=(k:ℤ) := by omega
  simp only [diffTable_eq hi',diffTable_eq hj',hh]

theorem corrTable_eq {k : ℕ} (hk : k < 1025) : corrTable k = diagonal k := by
  have hh := corrPack_verified
  simp only [signedPack_zero,quadraticCoeff_poly] at hh
  have hc := digitPoly_injective (show 0 < corrBase by decide) 2049 _ _ (fun i _ ↦ packed_coefficient_bound i) hh (1024+k) (by omega)
  rw [quadraticCoeff_diagonal] at hc
  have he : reflectedCorr (1024+k) = corrTable k := by
    unfold reflectedCorr
    by_cases h : 1024+k ≤ 1024
    · rw [ite_eq_left h,show 1024-(1024+k)=k by omega]
    · rw [ite_eq_right h,show 1024+k-1024=k by omega]
  exact he.symm.trans hc.symm

end KernelCert
end AquilaSpline
