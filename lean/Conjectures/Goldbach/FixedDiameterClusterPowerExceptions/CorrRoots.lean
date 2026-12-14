import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Scales
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Shifts

/-!
# Integer differences between distinct families of roots

The reflected roots for N lie in [N - U*K, N]. Distinct targets in
one wheel class are farther apart than the length of this interval.
Each pair of families therefore contributes at most K² nonzero factors.
-/

namespace FixedCluster

open Finset

theorem corrRoots_swap {a b : ℤ} {V : ℕ} (h : (a-b).natAbs ∣ V) :
    (b-a).natAbs ∣ V := by
  rw [← neg_sub, Int.natAbs_neg]
  exact h

private theorem root_difference_prod {K X : ℕ} {A B : Finset ℤ}
    (hx : 100 ≤ X) (ha : A.card ≤ K) (hb : B.card ≤ K)
    (hd : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ (a-b).natAbs ≤ X^2) :
    ∃ V : ℕ, V ≠ 0 ∧ V ≤ X^(2*K^2) ∧ ∀ a ∈ A, ∀ b ∈ B, (a-b).natAbs ∣ V := by
  refine ⟨∏ a ∈ A, ∏ b ∈ B, (a-b).natAbs, ?_, ?_, ?_⟩
  · apply Nat.ne_of_gt
    exact prod_pos fun a h => prod_pos fun b k =>
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (hd a h b k).1)
  · calc
      _ ≤ ∏ _a ∈ A, ∏ _b ∈ B, X^2 := prod_le_prod fun a h =>
        prod_le_prod fun b k => (hd a h b k).2
      _ = X ^ (2 * (B.card * A.card)) := by
        simp only [prod_const, ← pow_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by
        rw [sq]
        exact Nat.mul_le_mul hb ha))
  · intro a h b k
    exact (dvd_prod_of_mem (fun b : ℤ => (a-b).natAbs) k).trans
      (dvd_prod_of_mem (fun a : ℤ => ∏ b ∈ B, (a-b).natAbs) h)

private def reflectedRoots {K k : ℕ} (U : ℕ) (ι : Fin k ↪ Fin K) (N : ℕ) : Finset ℤ :=
  (univ.image (rightRoots U ι)).image (fun t => (N : ℤ) - t)

private theorem reflected_card {K k : ℕ} (U : ℕ) (ι : Fin k ↪ Fin K) (N : ℕ)
    (hk : k ≤ K) : (reflectedRoots U ι N).card ≤ K := by
  unfold reflectedRoots
  refine card_image_le.trans (card_image_le.trans ?_)
  simpa using hk

private theorem reflected_range {K k U N : ℕ} {ι : Fin k ↪ Fin K} {a : ℤ}
    (ha : a ∈ reflectedRoots U ι N) : (N : ℤ) - ↑(U*K) ≤ a ∧ a ≤ N := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  have hs := Nat.mul_le_mul_left U (ι i).isLt.le
  unfold rightRoots
  omega

private theorem corrRoots_cross {X U K k N : ℕ} (ι : Fin k ↪ Fin K)
    (hX : 100 ≤ X) (hU : U*K ≤ X/100) (hk : k ≤ K) (hN : N ∈ Icc X (2*X)) :
    ∃ V : ℕ, V ≠ 0 ∧ V ≤ X^(2*K^2) ∧
      ∀ a ∈ univ.image (leftRoots K U), ∀ b ∈ reflectedRoots U ι N, (a-b).natAbs ∣ V := by
  refine root_difference_prod hX (card_image_le.trans (by simp))
    (reflected_card U ι N hk) ?_
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  have hs := Nat.mul_le_mul_left U i.isLt.le
  have he := reflected_range hb
  have hn := mem_Icc.mp hN
  have hx : 3 * X ≤ X^2 := by nlinarith
  unfold leftRoots
  omega

private theorem corrRoots_reflected {X U K k N M : ℕ} (ι : Fin k ↪ Fin K)
    (hX : 100 ≤ X) (hU : U*K ≤ X/100) (hw : U*K < wh X) (hk : k ≤ K)
    (hN : N ∈ Icc X (2*X)) (hM : M ∈ Icc X (2*X))
    (hmod : N % wh X = M % wh X) (hne : N ≠ M) :
    ∃ V : ℕ, V ≠ 0 ∧ V ≤ X^(2*K^2) ∧
      ∀ a ∈ reflectedRoots U ι N, ∀ b ∈ reflectedRoots U ι M, (a-b).natAbs ∣ V := by
  refine root_difference_prod hX (reflected_card U ι N hk) (reflected_card U ι M hk) ?_
  intro a ha b hb
  have hn := mem_Icc.mp hN
  have hm := mem_Icc.mp hM
  have ha' := reflected_range ha
  have hb' := reflected_range hb
  have hx : 2 * X ≤ X^2 := by nlinarith
  have hsep : wh X ≤ M - N ∨ wh X ≤ N - M := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact .inl (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp hmod))
    · exact .inr (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp hmod.symm))
  omega

theorem corrRoots_one {X U K k N : ℕ} (ι : Fin k ↪ Fin K)
    (hX : 100 ≤ X) (hU : U*K ≤ X/100) (hk : k ≤ K) (hN : N ∈ Icc X (2*X)) :
    let A := univ.image (leftRoots K U)
    let B := univ.image (rightRoots U ι)
    let BN := B.image (fun t => (N : ℤ) - t)
    ∃ V : ℕ, V ≠ 0 ∧ V ≤ X^(20*K^2) ∧
      ∀ a ∈ A, ∀ b ∈ BN, (a-b).natAbs ∣ V := by
  obtain ⟨V, hV, hsize, hdvd⟩ := corrRoots_cross ι hX hU hk hN
  exact ⟨V, hV, hsize.trans (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 20))), hdvd⟩

theorem corrRoots_two {X U K k N M : ℕ} (ι : Fin k ↪ Fin K)
    (hX : 100 ≤ X) (hU : U*K ≤ X/100) (hw : U*K < wh X) (hk : k ≤ K)
    (hN : N ∈ Icc X (2*X)) (hM : M ∈ Icc X (2*X))
    (hmod : N % wh X = M % wh X) (hne : N ≠ M) :
    let A := univ.image (leftRoots K U)
    let B := univ.image (rightRoots U ι)
    let BN := B.image (fun t => (N : ℤ) - t)
    let BM := B.image (fun t => (M : ℤ) - t)
    ∃ V : ℕ, V ≠ 0 ∧ V ≤ X^(20*K^2) ∧
      (∀ a ∈ A, ∀ b ∈ BN, (a-b).natAbs ∣ V) ∧
      (∀ a ∈ A, ∀ b ∈ BM, (a-b).natAbs ∣ V) ∧
      (∀ a ∈ BN, ∀ b ∈ BM, (a-b).natAbs ∣ V) := by
  obtain ⟨v, hv, hvx, h₁⟩ := corrRoots_cross ι hX hU hk hN
  obtain ⟨w, hw', hwx, h₂⟩ := corrRoots_cross ι hX hU hk hM
  obtain ⟨z, hz, hzx, h₃⟩ := corrRoots_reflected ι hX hU hw hk hN hM hmod hne
  refine ⟨v * w * z, mul_ne_zero (mul_ne_zero hv hw') hz, ?_,
    fun a ha b hb => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h₁ a ha b hb) w) z,
    fun a ha b hb => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h₂ a ha b hb) v) z,
    fun a ha b hb => dvd_mul_of_dvd_right (h₃ a ha b hb) (v * w)⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul hvx hwx) hzx).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end FixedCluster
