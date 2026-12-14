import Conjectures.LonelyRunner.TenOpenFaceCompression.Bad
import Conjectures.LonelyRunner.TenOpenFaceCompression.SmallSum
import Conjectures.LonelyRunner.TenOpenFaceCompression.Small
namespace TFace
open Finset
open scoped Classical

variable (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10))

lemma badIndicator (i : Fin 10) (k : ℕ) :
    bad 1 (x h a φ i k) = if good h a φ i k then 0 else 1 := by
  rw [badOne]; unfold good; split <;> simp_all

noncomputable def saved (i : Fin 10) (k : ℕ) : ℤ :=
  if good h a φ i k then score h a φ S k else 0

lemma savePos (hh : 0<h) (hc : S.card = 10)
    (hd : ∀ i∈S, cap S.card < d h a i) (i j : Fin 10)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hov : (h:ℤ) ≤ 1210 * ∑ k ∈ range h, bad 1 (x h a φ i k) * bad 1 (x h a φ j k)) :
    0 < ∑ k ∈ range h, saved h a φ S i k := by
  have hsum : 121010 * (∑ i ∈ S, ∑ k ∈ range h, bad 1 (x h a φ i k)) ≤ 121110 * (h:ℤ) := by
    rw [mul_sum]
    have b (l : Fin 10) (hl : l ∈ S) :
        121010 * (∑ k ∈ range h, bad 1 (x h a φ l k)) ≤ 12111 * (h:ℤ) := by
      have hd' := hd l hl
      rw [hc] at hd'
      change 12100 < d h a l at hd'
      have hdiv : 12101 * (h / d h a l) ≤ h :=
        (Nat.mul_le_mul_right _ hd').trans (Nat.mul_div_le h _)
      have he : 12101 * ((h / d h a l : ℕ) : ℤ) ≤ (h:ℤ) := by exact_mod_cast hdiv
      linarith only [he,badBound h a φ l hh]
    refine (sum_le_sum b).trans ?_
    simp only [sum_const,hc,nsmul_eq_mul]; norm_num; linarith
  have aux (k : ℕ) (_ : k ∈ range h) :
      score h a φ S k + bad 1 (x h a φ i k) * bad 1 (x h a φ j k) ≤ saved h a φ S i k := by
    rw [saved, badIndicator h a φ i]
    split
    · simp
    · have l := single_le_sum (f := fun r => bad 1 (x h a φ r k))
        (fun r _ => by rw [badOne];split <;> norm_num) (mem_erase.mpr ⟨hne.symm,hj⟩ : j ∈ S.erase i)
      rw [score, ← add_sum_erase _ _ hi, badIndicator h a φ i, ite_eq_right (by assumption)]
      linarith
  have b := sum_le_sum aux
  rw [sum_add_distrib] at b
  unfold score at b
  rw [sum_sub_distrib, sum_comm (s := range h) (t := S),sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have hh' : 0 < (h:ℤ) := by exact_mod_cast hh
  linarith only [hsum,b,hov,hh']

lemma saved_mod (hh : 0<h) (i : Fin 10) (k : ℕ) :
    saved h a φ S i (k % h) = saved h a φ S i k := by
  simp only [saved,score,badIndicator,good_mod h a φ _ k hh]

lemma rowMass {D E : ℕ} (hd : 0<D) (he : 0<E) (eq : D*E=h)
    (i : Fin 10) (hi : i∈S) (dv : E ∣ a i) (z : ℕ) :
    (∑ t ∈ range E, saved h a φ S i (z+D*t)) =
    if good h a φ i z then (E : ℤ) - ∑ j ∈ S.erase i,
      let p := E / Nat.gcd E (a j)
      ((E / p : ℕ) : ℤ) * bad p (x h a φ j z)
    else 0 := by
  have period := goodPeriod hd he eq a φ i dv z
  simp only [saved,period]
  split
  next hz =>
    simp only [score, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [sum_comm, ← add_sum_erase _ _ hi]
    have ez : (∑ t ∈ range E, bad 1 (x h a φ i (z+D*t))) = 0 :=
      sum_eq_zero fun t _ => by rw [badIndicator, ite_eq_left ((period t).mpr hz)]
    rw [ez,zero_add]
    congr 1
    apply sum_congr rfl
    intro j _
    have e (t : ℕ) : x h a φ j (z+D*t) = x h a φ j z + (t:ℚ)*a j/E := by
      unfold x
      rw [← eq]
      push_cast
      field_simp
      ring
    simp_rw [e]
    exact badSum E (a j) (x h a φ j z) he
  next => simp

end TFace
