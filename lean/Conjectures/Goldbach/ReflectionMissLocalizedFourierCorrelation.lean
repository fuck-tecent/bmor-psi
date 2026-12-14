import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Finset

private noncomputable def wave (N : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ n ∈ range N, (f n : ℂ) *
    Complex.exp (Complex.I * ((2*Real.pi*(k : ℝ)*(n : ℝ)/(N : ℝ) : ℝ) : ℂ))

private theorem nodes {M : Type*} [AddCommMonoid M] (N : ℕ) [NeZero N] (f : ℕ → M) :
    (∑ i ∈ range N, f i) = ∑ i : ZMod N, f i.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (Fin.sum_univ_eq_sum_range f (n+1)).symm

private theorem wave_eq (N : ℕ) [NeZero N] (f : ℕ → ℝ) (k : ZMod N) :
    wave N f k.val = ZMod.dft (fun j : ZMod N => (f j.val : ℂ)) (-k) := by
  rw [wave, nodes, ZMod.dft_apply]
  apply sum_congr rfl
  intro j _
  rw [mul_neg, neg_neg, smul_eq_mul, mul_comm]
  congr 1
  have h := ZMod.stdAddChar_coe (N := N) ((j.val : ℤ) * (k.val : ℤ))
  push_cast at h ⊢
  simpa only [ZMod.natCast_zmod_val] using
    (show Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ))) =
      ZMod.stdAddChar ((j.val : ZMod N) * (k.val : ZMod N)) from
      (congrArg Complex.exp (by ring)).trans h.symm)

private theorem transpose (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * g k) = ∑ j, f j * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [mul_comm k j]
  ring

private theorem moment (N : ℕ) [NeZero N] (f : ℕ → ℝ) :
    (∑ k ∈ range N, (wave N f k)^2) =
      (((N : ℝ) * ∑ n ∈ range N, f n * f ((N-n) % N) : ℝ) : ℂ) := by
  let F (i : ZMod N) : ℂ := f i.val
  have negval (i : ZMod N) : (-i).val = (N-i.val) % N := by
    by_cases h : i=0
    · simp [h]
    · let _ : NeZero i := ⟨h⟩
      have hp : 0 < i.val := Nat.pos_of_ne_zero (fun e => h (by simpa [e] using (ZMod.natCast_zmod_val i).symm))
      rw [ZMod.val_neg_of_ne_zero, Nat.mod_eq_of_lt (by have := NeZero.pos N; omega)]
  rw [nodes N]
  simp_rw [wave_eq]
  change (∑ k : ZMod N, (ZMod.dft F (-k))^2) = _
  calc
    _ = ∑ k : ZMod N, (ZMod.dft F k)^2 :=
      Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun _ => rfl)
    _ = ∑ k : ZMod N, F k * ZMod.dft (ZMod.dft F) k := by
      simpa only [pow_two] using transpose N F (ZMod.dft F)
    _ = _ := by
      rw [nodes N (fun n => f n * f ((N-n) % N))]
      simp only [ZMod.dft_dft, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, F, negval]
      apply sum_congr rfl
      intro i _
      push_cast
      ring

theorem Conjectures.Goldbach.ReflectionMissLocalizedFourierCorrelation : (by
  classical
  exact
    ∀ N : ℕ, 4≤N → Even N → ∀ a b : ℕ → ℝ,
        (∀ n ∈ Finset.range N, b n * b ((N-n) % N)=0) →
        let ft := fun (f : ℕ → ℝ) (k : ℕ) =>
          ∑ n ∈ Finset.range N, (f n : ℂ) *
            Complex.exp (Complex.I * ((2*Real.pi*(k : ℝ)*(n : ℝ)/(N : ℝ) : ℝ) : ℂ))
        let e := fun n => b n - a n
        (∑ k ∈ Finset.range N, (2*ft a k*ft e k+(ft e k)^2).re) =
          -(N : ℝ) * ∑ n ∈ Finset.range N, a n * a ((N-n) % N)) := by
  intro N hN _ a b hb
  let _ : NeZero N := ⟨by omega⟩
  change (∑ k ∈ range N, (2*wave N a k*wave N (fun n => b n-a n) k+
    (wave N (fun n => b n-a n) k)^2).re) = _
  have diff (k : ℕ) : wave N (fun n => b n-a n) k = wave N b k-wave N a k := by
    simp only [wave, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  have poly (k : ℕ) : 2*wave N a k*wave N (fun n => b n-a n) k+
      (wave N (fun n => b n-a n) k)^2 = (wave N b k)^2-(wave N a k)^2 := by
    rw [diff]; ring
  have hz := sum_eq_zero hb
  simp_rw [poly, Complex.sub_re]
  rw [sum_sub_distrib, ← Complex.re_sum, ← Complex.re_sum, moment N b, moment N a, hz]
  simp
