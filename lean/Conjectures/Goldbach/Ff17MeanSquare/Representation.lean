import Conjectures.Goldbach.Ff17MeanSquare.Frequency
open Polynomial FqMonicThree.TracePolynomial
open scoped Classical BigOperators ComplexConjugate
namespace FfBinary
noncomputable section

def Ok (n m : ℕ) (H : F) :=
  H ≠ 0 ∧ X * (X + 1) ∣ H ∧ (if m = n then H.natDegree < n else H.natDegree = n)

theorem monicK {p : F} (hp : p ≠ 0) : p.Monic := by
  have hn := leadingCoeff_ne_zero.mpr hp
  have one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by fin_cases x; exact (h rfl).elim; rfl
  exact one _ hn

theorem aligned {n m : ℕ} {H : F} (h : Ok n m H) (hm : m ≤ n) (k : ℕ) (hk : n ≤ k) :
    H.coeff k = (if k=n then 1 else 0) + (if k=m then 1 else 0) := by
  have ht := h.2.2
  split at ht
  · rw [coeff_eq_zero_of_natDegree_lt (p:=H) (by omega)]
    split_ifs <;> first | rfl | omega
  · by_cases he : k=n
    · have hne : k ≠ m := by omega
      rw [ite_eq_right hne,ite_eq_left he,add_zero,he,←ht,(monicK h.1).coeff_natDegree]
    · rw [ite_eq_right he,ite_eq_right (show k≠m by omega),coeff_eq_zero_of_natDegree_lt (by omega),add_zero]

def Reps (n m : ℕ) (H : F) : ℝ :=
  (n : ℝ) * m * (({p : F | (p.natDegree = n ∧ Irreducible p) ∧
    ((H-p).natDegree = m ∧ Irreducible (H-p))} : Set F).ncard : ℝ)

theorem reps_count (n m : ℕ) (H : F) :
    (Reps n m H : ℂ) =
    ∑ p ∈ ps n, ∑ q ∈ ps m, if p+q=H then (n:ℂ)*m else 0 := by
  let T := (ps n).filter fun p => H-p ∈ ps m
  have he : {p : F | (p.natDegree = n ∧ Irreducible p) ∧
      ((H-p).natDegree = m ∧ Irreducible (H-p))} = (T : Set F) := by
    ext; simp [T,ps_iff]
  unfold Reps
  rw [he,Set.ncard_coe_finset]
  push_cast
  rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
  unfold T
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  have h (q : F) : p+q=H ↔ H-p=q := by rw [sub_eq_iff_eq_add,add_comm q]; exact eq_comm
  simp_rw [h]
  simp

theorem reps_inv (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {n m : ℕ} (hm : m ≤ n)
    {H : F} (hh : Ok n m H) :
    invT ψ (fun a => B ψ n n a * B ψ n m a) (lowerCoeffs n H) =
      (2:ℂ)^n * Reps n m H := by
  let w := lowerCoeffs (K:=K) n
  have phase (p q : F) (hp : p ∈ ps n) (hq : q ∈ ps m) :
      w p + w q - w H = 0 ↔ p+q=H := by
    rw [sub_eq_zero]
    constructor
    · intro he; ext k;rw [coeff_add]
      by_cases hk : k<n
      · exact congrFun he ⟨k,hk⟩
      · rw [high hp (by omega),high hq (by omega),aligned hh hm k (by omega)]
    · intro he;ext i
      simp [w,lowerCoeffs,←he]
  let T (χ : AddChar (V n) ℂ) := rawCoeffFourier n (ps n) (fun _ => n) χ *
      rawCoeffFourier n (ps m) (fun _ => m) χ * χ (-w H)
  change (∑ a, T (frequencyChar ψ a)) = _
  rw [sum_frequencyCoords n ψ hψ T]
  calc
    _ = ∑ χ : AddChar (V n) ℂ, ∑ p ∈ ps n, ∑ q ∈ ps m,
        ((n:ℂ)*m) * χ (w p + w q - w H) := by
      apply Finset.sum_congr rfl;intro χ _
      unfold T rawCoeffFourier
      rw [Finset.sum_mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro q _
      simp only [w,sub_eq_add_neg,AddChar.map_add_eq_mul];ring
    _ = ∑ p ∈ ps n, ∑ q ∈ ps m, ((n:ℂ)*m) *
        ∑ χ : AddChar (V n) ℂ, χ (w p+w q-w H) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm];simp only [Finset.mul_sum]
    _ = _ := by
      rw [reps_count,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q hq
      simp only [AddChar.sum_apply_eq_ite,phase _ _ hp hq,vc]
      split <;> simp [mul_comm]
end
end FfBinary
