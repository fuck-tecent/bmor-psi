import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselDefs

/- Real correlation estimates on a finite set of integer translates. -/
namespace GBDiag.Bessel
open Finset Function
open scoped BigOperators
noncomputable section

theorem mass_shift (f : ℤ → ℝ) (z : ℤ) :
    mass (fun x => f (x+z)) = mass f :=
  finsum_comp_equiv (Equiv.addRight z) (f := fun x => f x * f x)

theorem pair_abs {f g : ℤ → ℝ} (hf : HasFiniteSupport f)
    (hg : HasFiniteSupport g) : |pair f g| ≤ (mass f + mass g) / 2 := by
  have hup (a : ℝ) (ha : a = 1 ∨ a = -1) :
      a * pair f g ≤ (mass f + mass g) / 2 := by
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← mul_assoc, pair, mul_finsum,
      mass, mass, pair, pair, ← finsum_add_distrib (f := fun x => f x * f x) (g := fun x => g x * g x) (hf.mul_left f) (hg.mul_left g)]
    refine finsum_le_finsum ((hf.mul_left g).mul_right (fun _ => 2*a))
      ((hf.mul_left f).add (hg.mul_left g)) ?_
    intro x
    change 2 * a * (f x * g x) ≤ f x * f x + g x * g x
    rcases ha with rfl | rfl <;> nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x)]
  exact abs_le.mpr ⟨by linarith [hup (-1) (.inr rfl)], by simpa using hup 1 (.inl rfl)⟩

theorem mass_le_pair (f g : ℤ → ℝ) (hf : HasFiniteSupport f)
    (hg : HasFiniteSupport g) : mass (f - g) ≤ 2 * (mass f + mass g) := by
  have he : mass (f - g) = mass f + mass g - 2 * pair f g := by
    rw [mass, pair_sub _ hf hg, pair_comm _ f, pair_comm _ g, pair_sub _ hf hg,
      pair_sub _ hf hg, pair_comm g f, mass, mass]
    ring
  rw [he]
  linarith [(abs_le.mp (pair_abs hf hg)).1]

theorem mass_P (N : ℕ) (k : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    mass (P N k f) ≤ mass f := by
  by_cases hN : 0 < N
  · have h : mass (P N k f) ≤ (mass (P N k f) + mass f) / 2 := by
      conv_lhs => rw [mass, pair_P _ _ (finite_P N k hf)]
      apply Finset.expect_le (seg_ne hN)
      intro i _
      refine (le_abs_self _).trans ((pair_abs (finite_P N k hf)
        (finite_shift hf (k*i))).trans ?_)
      rw [mass_shift]
    linarith
  · have hz : seg N = ∅ := card_eq_zero.mp ((seg_size N).trans (by omega))
    simpa [mass, pair, P, hz] using mass_nn f

theorem mass_res (M : ℕ) (L : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    mass (res M L f) ≤ 4 * mass f :=
  (mass_le_pair f _ hf (finite_P M L hf)).trans (by linarith [mass_P M L hf])

theorem P_comm (N M : ℕ) (k L : ℤ) (f : ℤ → ℝ) :
    P N k (P M L f) = P M L (P N k f) := by
  funext x
  simp only [P]
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by rw [add_right_comm]

theorem mass_split (N M : ℕ) (k L : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    mass (P N k f) ≤ 2 * mass (P M L f) + 2 * mass (res M L (P N k f)) := by
  have hi := finite_P N k hf
  have hr := finite_res M L hi
  have hb := finite_P M L hi
  have hsum : res M L (P N k f) - -P M L (P N k f) = P N k f := by
    simp [res]
  have hneg (g : ℤ → ℝ) : mass (-g) = mass g := by simp [mass, pair]
  have h := mass_le_pair _ _ hr hb.neg
  rw [hsum, hneg, P_comm M N] at h
  linarith [mass_P N k (finite_P M L hf)]

theorem row_eq_mass (H N : ℕ) (k : ℤ) {F : ℤ → ℝ}
    (hf : ∀ x, x ∉ seg H → F x = 0) :
    row H N k F = mass (P N k F) / (H:ℝ) := by
  have h := finite_of_sub hf
  rw [mass, ← pair_adjoint N k h (finite_P N k h), pair_P _ _ h]
  simp only [row, div_eq_mul_inv, expect_mul]
  apply expect_congr rfl
  intro s _
  have ht : (fun x => P N k F (x + -k*s)) = P N k (fun x => F (x + -k*s)) := by
    funext x
    exact expect_congr rfl fun i _ => by rw [add_right_comm]
  rw [ht, pair_P _ _ h, expect_mul]
  apply expect_congr rfl
  intro t _
  simp only [expect_eq_sum_div_card, seg_size, div_eq_mul_inv, pair]
  rw [finsum_of_sub (seg H) (fun x hx => by rw [hf x hx, zero_mul])]
  congr 1
  exact sum_congr rfl fun x _ => by rw [mul_sub, ← add_sub_assoc, neg_mul, sub_eq_add_neg]

theorem row_nonneg (H N : ℕ) (k : ℤ) (F : ℤ → ℝ)
    (hf : ∀ x, x ∉ seg H → F x = 0) : 0 ≤ row H N k F := by
  rw [row_eq_mass H N k hf]
  exact div_nonneg (mass_nn _) (by positivity)

theorem seg_to_rad {H : ℕ} {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg H → f x = 0) :
    ∀ x, x ∉ rad H → f x = 0 := by
  intro x hx
  apply hf
  simp only [seg, rad, mem_Icc] at *
  omega

theorem P_sub_rad {D K N : ℕ} {k : ℤ} {f : ℤ → ℝ}
    (hf : ∀ x, x ∉ rad D → f x = 0) (hs : k.natAbs * N ≤ K) :
    ∀ x, x ∉ rad (D+K) → P N k f x = 0 := by
  intro x hx
  unfold P
  rw [expect_eq_sum_div_card, sum_eq_zero, zero_div]
  intro t ht
  apply hf
  rw [seg, mem_Icc] at ht
  have ht' : t.natAbs ≤ N := by omega
  have hk : (k*t).natAbs ≤ K := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_left _ ht').trans hs
  simp only [rad, mem_Icc] at *
  omega

theorem res_sub_rad {D K M : ℕ} {L : ℤ} {f : ℤ → ℝ}
    (hf : ∀ x, x ∉ rad D → f x = 0) (hs : L.natAbs * M ≤ K) :
    ∀ x, x ∉ rad (D+K) → res M L f x = 0 := by
  intro x hx
  have hx' : x ∉ rad D := by simp only [rad, mem_Icc] at *; omega
  rw [res, Pi.sub_apply, hf x hx', P_sub_rad hf hs x hx, sub_zero]

theorem rad_size {H : ℕ} (hh : 0 < H) :
    ((rad (103*H)).card : ℝ) ≤ 250 * (H : ℝ) := by
  norm_cast
  rw [rad, Int.card_Icc]
  omega

end
end GBDiag.Bessel
