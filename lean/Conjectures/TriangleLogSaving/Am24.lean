import Mathlib

noncomputable section
namespace AMTwentyFour
open Finset

variable {m N : ℕ}

private def move (i : Fin m) (x : ZMod N) (σ : Fin m → ZMod N) :=
  Pi.single i x + σ

private lemma stable (σ : Fin m → ZMod N) (i j : Fin m) (h : j ≠ i) (x : ZMod N) :
    move i x σ j = σ j := by
  simp [move,h]

private lemma act (σ : Fin m → ZMod N) (i : Fin m) (x : ZMod N) :
    move i x σ i = x + σ i := by simp [move]

variable [NeZero N]

private lemma averaging (i : Fin m) (F : (Fin m → ZMod N) → ℝ) (A : ℝ)
    (h : ∀ σ, (∑ x : ZMod N, F (move i x σ)) = A) :
    (∑ σ, F σ) / (N:ℝ)^m = A / N := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hu : (∑ x : ZMod N, ∑ σ : Fin m → ZMod N, F (move i x σ)) =
      (N:ℝ)*(∑ σ, F σ) := by
    have hmove (x : ZMod N) : (∑ σ, F (move i x σ)) = ∑ σ, F σ :=
      Equiv.sum_comp (Equiv.addLeft (Pi.single i x : Fin m → ZMod N)) F
    simp [hmove,ZMod.card]
  rw [sum_comm] at hu
  simp only [h,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    nsmul_eq_mul,Nat.cast_pow] at hu
  rw [div_eq_div_iff (pow_ne_zero _ hn) hn]
  simpa only [mul_comm] using hu.symm

private def B (f : Fin m → ZMod N → ℝ) (i j : Fin m) (σ : Fin m → ZMod N) :=
  (∑ t, f i (t+σ i)*f j (t+σ j))/(N:ℝ)

private lemma flipB (f : Fin m → ZMod N → ℝ) (i j : Fin m) (σ : Fin m → ZMod N) :
    B f i j σ = B f j i σ := by simp [B,mul_comm]

private lemma zeroB (f : Fin m → ZMod N → ℝ) (hf : ∀ i, ∑ t, f i t = 0)
    {i j : Fin m} (hij : i ≠ j) (σ : Fin m → ZMod N) :
    (∑ x : ZMod N, B f i j (move i x σ)) = 0 := by
  simp only [B,stable σ i j (Ne.symm hij),act,← sum_div]
  rw [sum_comm]
  have he (t : ZMod N) : (∑ x, f i (t+(x+σ i))) = 0 := by
    simp_rw [show ∀ x : ZMod N, t+(x+σ i) = (t+σ i)+x from fun x => by abel]
    exact (Equiv.sum_comp (Equiv.addLeft (t+σ i)) (f i)).trans (hf i)
  simp only [← sum_mul,he,zero_mul,sum_const_zero,zero_div]

private lemma cross (f : Fin m → ZMod N → ℝ) (hf : ∀ i, ∑ t, f i t = 0)
    {i j k l : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    (∑ σ, B f i j σ * B f k l σ) / (N:ℝ)^m = 0 := by
  refine (averaging i (fun σ => B f i j σ * B f k l σ) 0 ?_).trans (zero_div _)
  intro σ
  have e (x : ZMod N) : B f k l (move i x σ) = B f k l σ := by
    simp only [B,stable σ i k (Ne.symm hik),stable σ i l (Ne.symm hil)]
  simp only [e,← sum_mul,zeroB f hf hij,zero_mul]

private def Corr (g : ZMod N → ℝ) (h : ZMod N) := ∑ t, g t * g (t+h)

private lemma shiftCorr (g : ZMod N → ℝ) (a h : ZMod N) :
    (∑ x, g (a+x)*g (a+x+h)) = Corr g h :=
  Equiv.sum_comp (Equiv.addLeft a) (fun y => g y * g (y+h))

private lemma autocorr (f : Fin m → ZMod N → ℝ) {i j : Fin m} (hij : i ≠ j)
    (σ : Fin m → ZMod N) :
    (∑ x : ZMod N, B f i j (move i x σ)*B f i j (move i x σ)) =
      ∑ h, Corr (f i) h/(N:ℝ) * (Corr (f j) h/(N:ℝ)) := by
  let W := fun (t x : ZMod N) => f i (t+(x+σ i))*f j (t+σ j)
  have he (x : ZMod N) : (∑ t, W t x)*(∑ t, W t x) =
      ∑ t, ∑ h, W t x * W (t+h) x := by
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    rw [← mul_sum]
    exact congrArg (W t x * ·) (Equiv.sum_comp (Equiv.addLeft t) (fun u => W u x)).symm
  have hW (x : ZMod N) : B f i j (move i x σ) = (∑ t, W t x)/(N:ℝ) := by
    simp only [B,stable σ i j (Ne.symm hij),act,W]
  have hinner (t h : ZMod N) : (∑ x, W t x * W (t+h) x) =
      Corr (f i) h * (f j (t+σ j)*f j (t+σ j+h)) := by
    rw [← shiftCorr (f i) (t+σ i) h, sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [W,show t+(x+σ i) = t+σ i+x by abel,
      show t+h+(x+σ i) = t+σ i+x+h by abel,show t+h+σ j = t+σ j+h by abel]
    ring
  simp only [hW,div_mul_div_comm,he,←sum_div]
  congr 1
  rw [sum_comm]
  simp_rw [show ∀ t, (∑ x, ∑ h, W t x * W (t+h) x) =
      ∑ h, ∑ x, W t x * W (t+h) x from fun t => sum_comm,hinner]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← mul_sum,← shiftCorr (f j) (σ j) h]
  simp only [add_comm (σ j)]

private lemma offdiag (f : Fin m → ZMod N → ℝ) (hf : ∀ i, ∑ t, f i t = 0)
    {i j k l : Fin m} (hij : i < j) (hkl : k < l) (h : (k,l) ≠ (i,j)) :
    (∑ σ, B f i j σ * B f k l σ) / (N:ℝ)^m = 0 := by
  rcases lt_trichotomy i k with hi | rfl | hk
  · exact cross f hf hij.ne hi.ne (hi.trans hkl).ne
  · have hj : j ≠ l := by rintro rfl; contradiction
    simp_rw [flipB f i j]
    exact cross f hf hij.ne' hij.ne' hj
  · simp_rw [mul_comm (B f i j _)]
    exact cross f hf hkl.ne hk.ne (hk.trans hij).ne

end AMTwentyFour
end

open AMTwentyFour Finset

theorem Conjectures.TriangleLogSaving.Am24 : (open MeasureTheory in
open scoped Classical in
∀ (m N : ℕ) [NeZero N] (f : Fin m → ZMod N → ℝ),
(∀ i, ∑ t, f i t = 0) →
let R := fun i (h : ZMod N) => (∑ t, f i t * f i (t+h))/(N:ℝ)
let U := fun σ : Fin m → ZMod N =>
  ∑ i, ∑ j, if i < j then
    (∑ t, f i (t+σ i)*f j (t+σ j))/(N:ℝ) else 0
(∑ σ, U σ) = 0 ∧
(∑ σ, (U σ)^2)/(N:ℝ)^m =
  ∑ i : Fin m, ∑ j : Fin m, if i < j then
    (∑ h, R i h * R j h)/(N:ℝ) else 0) := by
  classical
  intro m N _ f hf R U
  let S := (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let V := fun (p : Fin m × Fin m) σ => B f p.1 p.2 σ
  have eU (σ : Fin m → ZMod N) : U σ = ∑ p ∈ S, V p σ := by
    simp only [S,sum_filter,Fintype.sum_prod_type]
    rfl
  constructor
  · simp_rw [eU]
    rw [sum_comm]
    apply sum_eq_zero
    rintro ⟨i,j⟩ hp
    have hij : i < j := (mem_filter.mp hp).2
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have he := averaging i (B f i j) 0 (zeroB f hf hij.ne)
    rw [zero_div,div_eq_zero_iff] at he
    exact he.resolve_right (pow_ne_zero _ hn)
  let D := fun p : Fin m × Fin m => (∑ h, R p.1 h * R p.2 h)/(N:ℝ)
  have er : (∑ p ∈ S, D p) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then (∑ h, R i h * R j h)/(N:ℝ) else 0 := by
    simp only [S,sum_filter,Fintype.sum_prod_type,D]
  rw [← er]
  simp only [eU,sq,sum_mul,mul_sum]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hp
  have hij : i < j := (mem_filter.mp hp).2
  rw [sum_comm,sum_div,sum_eq_single_of_mem (i,j) hp]
  · exact averaging i _ _ (autocorr f hij.ne)
  · rintro ⟨k,l⟩ hq hpq
    have hkl : k < l := (mem_filter.mp hq).2
    exact offdiag f hf hkl hij (Ne.symm hpq)

