import Mathlib
import Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist
import Conjectures.Goldbach.ExploreB52GowersU2FourierL4LinfInterpolation
open Finset ComplexConjugate
namespace WindowFreq
noncomputable def E (N k n : ℕ) := Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / N * n : ℝ))
lemma orth (N x y : ℕ) (hx : x < N) (hy : y < N) :
    ∑ k ∈ range N, E N k x * conj (E N k y) = if x = y then (N : ℂ) else 0 := by
  have hn : 0 < N := by omega
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let z : ℂ := ((x : ℂ) - y) / N * (2 * Real.pi * Complex.I)
  have h (k : ℕ) : E N k x * conj (E N k y) = Complex.exp z ^ k := by
    unfold E
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp [z, div_eq_mul_inv, map_ofNat]
    ring
  simp_rw [h]
  split_ifs with he
  · simp [z, he]
  have hz : Complex.exp z ≠ 1 := by
    intro hh
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hh
    have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have eq := (div_eq_iff hc).mp (mul_right_cancel₀ hp hm)
    have hi : (x : ℤ) - y = m * N := by exact_mod_cast eq
    rcases lt_trichotomy m 0 with h|h|h
    · have := mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) (Int.natCast_nonneg N)
      omega
    · simp [h] at hi
      omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (Int.natCast_nonneg N)
      omega
  rw [geom_sum_eq hz, ← Complex.exp_nat_mul]
  have ho : (N : ℂ) * z = ((↑((x : ℤ) - y) : ℂ)) * (2 * Real.pi * Complex.I) := by
    unfold z
    push_cast
    field_simp
  rw [ho, Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma moment {ι : Type} (s : Finset ι) (a : ι → ℂ) (p : ι → ℕ) (N : ℕ)
    (hp : ∀ i ∈ s, p i < N) :
    ((∑ k ∈ range N, ‖∑ i ∈ s, a i * E N k (p i)‖ ^ 2 : ℝ) : ℂ) =
    N * ∑ w ∈ (s ×ˢ s).filter (fun w => p w.1 = p w.2), a w.1 * conj (a w.2) := by
  rw [Complex.ofReal_sum, sum_filter, sum_product, mul_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  calc
    _ = a i * conj (a j) * ∑ k ∈ range N, E N k (p i) * conj (E N k (p j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [orth N _ _ (hp i hi) (hp j hj)]; split <;> ring
noncomputable def Q (H : ℕ) :=
      let I := Finset.Icc (1 : ℤ) (H : ℤ)
      let J := Finset.Icc (-(H : ℤ)) (H : ℤ)
      (I ×ˢ J ×ˢ J).filter (fun (n,a,b) => n+a ∈ I ∧ n+b ∈ I ∧ n+a+b ∈ I)
noncomputable def F (H : ℕ) (g : ℕ → ℂ) (k : ℕ) := ∑ n ∈ Icc 1 H, g n * E (3*H) k n
noncomputable def C (H : ℕ) (g : ℕ → ℂ) :=
  ∑ w ∈ Q H, g w.1.toNat * star (g (w.1+w.2.1).toNat) *
        star (g (w.1+w.2.2).toNat) * g (w.1+w.2.1+w.2.2).toNat
set_option maxHeartbeats 1000000 in
lemma fourth (H : ℕ) (g : ℕ → ℂ) (h : 1 ≤ H) :
    ∑ k ∈ range (3*H), ‖F H g k‖ ^ 4 = (3*H : ℕ) * ‖C H g‖ := by
  let S := Icc 1 H
  have m := moment (S ×ˢ S) (fun w => g w.1 * g w.2) (fun w => w.1+w.2) (3*H)
    (by simp [S]; intros; omega)
  have f (k : ℕ) : ‖F H g k‖ ^ 4 =
      ‖∑ i ∈ S ×ˢ S, g i.1 * g i.2 * E (3*H) k (i.1+i.2)‖ ^ 2 := by
    have e (i j : ℕ) : E (3*H) k (i+j) = E (3*H) k i * E (3*H) k j := by
      unfold E
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show 4 = 2*2 from rfl, pow_mul, ← norm_pow, sq (F H g k), F, sum_mul_sum, sum_product]
    simp only [e, S]
    simp only [ mul_assoc, mul_left_comm, mul_comm]
  simp_rw [f]
  have eq : ((∑ k ∈ range (3*H), ‖∑ i ∈ S ×ˢ S, g i.1 * g i.2 * E (3*H) k (i.1+i.2)‖ ^ 2 : ℝ) : ℂ) =
      ((3*H : ℕ) : ℂ) * C H g := by
    rw [m]
    congr 1
    unfold C
    symm
    apply sum_nbij' (fun (n,a,b) => ((n.toNat,(n+a+b).toNat),((n+a).toNat,(n+b).toNat)))
      (fun ((i,j),(k,l)) => ((i : ℤ), (k : ℤ)-i, (l : ℤ)-i))
    all_goals simp [Q,S,Prod.ext_iff]
    all_goals intros
    all_goals first | omega | ring
  have hh := congrArg norm eq
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_natCast] at hh
  exact hh
lemma second (H : ℕ) (g : ℕ → ℂ) (h : 1 ≤ H) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ∑ k ∈ range (3*H), ‖F H g k‖ ^ 2 ≤ (3*H : ℕ) * (H : ℝ) := by
  have m := moment (Icc 1 H) g id (3*H) (by simp; intros; omega)
  rw [sum_filter, sum_product] at m
  simp only [id_eq] at m
  have e : ∑ k ∈ range (3*H), ‖F H g k‖ ^ 2 =
      ((3*H : ℕ) : ℝ) * ∑ i ∈ Icc 1 H, ‖g i‖ ^ 2 := by
    apply Complex.ofReal_injective
    unfold F
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, m, Complex.ofReal_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [sum_ite_eq_of_mem _ _ _ hi, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using (sum_le_sum (s := Icc 1 H) (f := fun i => ‖g i‖ ^ 2) (g := fun _ => (1 : ℝ))
    fun i _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)
end WindowFreq
open WindowFreq
theorem Conjectures.Goldbach.U2WindowFrequency : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    let U := fun (H : ℕ) (f : ℕ → ℂ) =>
      let I := Finset.Icc (1 : ℤ) (H : ℤ)
      let J := Finset.Icc (-(H : ℤ)) (H : ℤ)
      let Q := (I ×ˢ J ×ˢ J).filter (fun (n,a,b) => n+a ∈ I ∧ n+b ∈ I ∧ n+a+b ∈ I)
      (‖∑ w ∈ Q, f w.1.toNat * star (f (w.1+w.2.1).toNat) *
        star (f (w.1+w.2.2).toNat) * f (w.1+w.2.1+w.2.2).toNat‖ /
        (Q.card : ℝ)) ^ (1/4 : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ (H : ℕ) (g : ℕ → ℂ), 1 ≤ H → (∀ n, ‖g n‖ ≤ 1) →
      ∃ α : ℝ, c * H * (U H g)^2 ≤ ‖∑ n ∈ Finset.Icc 1 H, g n * e (α*n)‖) := by
  classical
  refine ⟨1/2, by norm_num, ?_⟩
  intro H g h hg
  have hH : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hN : 0 < ((3*H : ℕ) : ℝ) := by positivity
  have hz : 0 ∈ range (3*H) := mem_range.mpr (by omega)
  obtain ⟨k, hk, hm⟩ := exists_max_image _ (fun i => ‖F H g i‖) ⟨0,hz⟩
  refine ⟨(k : ℝ) / (3*H : ℕ), ?_⟩
  change 1/2 * (H : ℝ) * ((‖C H g‖ / (Q H).card) ^ (1/4 : ℝ))^2 ≤ ‖F H g k‖
  have lower : (H : ℝ)^3 ≤ 3 * (Q H).card := by
    have b := single_le_sum (f := fun i => ‖F H (fun _ => 1) i‖ ^ 4)
      (fun i _ => by positivity) hz
    rw [fourth H _ h] at b
    simp [F, E, C] at b
    apply le_of_mul_le_mul_left _ hH
    linarith
  have upper : ‖C H g‖ ≤ ‖F H g k‖^2 * H := by
    apply le_of_mul_le_mul_left _ hN
    rw [← fourth H g h]
    calc
      _ ≤ ‖F H g k‖^2 * ∑ i ∈ range (3*H), ‖F H g i‖^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        rw [show 4 = 2+2 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i hi) 2) (sq_nonneg _)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left (second H g h hg) (sq_nonneg ‖F H g k‖) using 1
        ring
  have hq : 0 < ((Q H).card : ℝ) := by linarith [pow_pos hH 3]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by positivity : 0 ≤ ‖C H g‖ / (Q H).card)]
  norm_num
  rw [← mul_div_assoc, div_le_iff₀ hq]
  nlinarith [mul_le_mul_of_nonneg_left upper (sq_nonneg (H : ℝ)),
    mul_le_mul_of_nonneg_left lower (sq_nonneg ‖F H g k‖),
    mul_nonneg (sq_nonneg ‖F H g k‖) hq.le]
