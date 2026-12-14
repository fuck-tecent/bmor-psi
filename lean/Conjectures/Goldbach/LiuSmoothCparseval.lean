import Mathlib


namespace LiuResidueSums

private def reduced (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun r => Nat.Coprime r n)

variable {n : ℕ}

private lemma residue_unit {r : ℕ} (hr : r ∈ reduced n) :
    IsUnit (r : ZMod n) :=
  (ZMod.isUnit_iff_coprime r n).mpr (Finset.mem_filter.mp hr).2

private lemma residue_inj {r s : ℕ} (hr : r ∈ Finset.range n) (hs : s ∈ Finset.range n) :
    (r : ZMod n) = (s : ZMod n) ↔ r = s := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr),
    ZMod.val_natCast_of_lt (Finset.mem_range.mp hs)] using congrArg ZMod.val h

variable [NeZero n]

private lemma character_sum {χ : DirichletCharacter ℂ n} (hχ : χ ≠ 1) :
    ∑ r ∈ reduced n, χ (r : ZMod n) = 0 := by
  unfold reduced
  rw [Finset.sum_filter_of_ne, ← MulChar.sum_eq_zero_of_ne_one hχ]
  · refine Finset.sum_bij (fun r _ => (r : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · exact fun _ hr _ hs => (residue_inj hr hs).mp
    · exact fun a _ => ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
  · intro r _ h
    exact (ZMod.isUnit_iff_coprime r n).mp (by
      by_contra hn
      exact h (χ.map_nonunit hn))

private lemma orthogonality {r s : ℕ} (hr : r ∈ reduced n) (hs : s ∈ reduced n) :
    ∑ χ : DirichletCharacter ℂ n, star (χ (r : ZMod n)) * χ (s : ZMod n) =
      if r = s then (n.totient : ℂ) else 0 := by
  have hstar (χ : DirichletCharacter ℂ n) :
      star (χ (r : ZMod n)) = χ (r : ZMod n)⁻¹ := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ZMod.mul_inv_of_unit _ (residue_unit hr), map_one]
  simp only [hstar, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (residue_unit hr),
    residue_inj (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1]

private noncomputable def transform (f : ℕ → ℂ) (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ r ∈ reduced n, χ (r : ZMod n) * f r

private lemma inversion (f : ℕ → ℂ) {r : ℕ} (hr : r ∈ reduced n) :
    ∑ χ : DirichletCharacter ℂ n, star (χ (r : ZMod n)) * transform f χ =
      (n.totient : ℂ) * f r := by
  simp only [transform, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s ∈ reduced n, if r = s then (n.totient : ℂ) * f s else 0 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.sum_mul, orthogonality hr hs, ite_mul, zero_mul]
    _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left hr]

private lemma norm_square (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma parseval (n : ℕ) [NeZero n] (f : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, ‖transform f χ‖ ^ 2) / (n.totient : ℝ) =
      ∑ r ∈ reduced n, ‖f r‖ ^ 2 := by
  have ht : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  apply (div_eq_iff ht).mpr
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, norm_square]
  have h (χ : DirichletCharacter ℂ n) :
      star (transform f χ) * transform f χ =
        ∑ r ∈ reduced n, star (f r) * (star (χ (r : ZMod n)) * transform f χ) := by
    unfold transform
    rw [star_sum, Finset.sum_mul]
    simp only [star_mul, mul_assoc]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.mul_sum, inversion f hr]
  ring

private lemma centered_transform (f : ℕ → ℂ) (χ : DirichletCharacter ℂ n) :
    transform (fun r => f r - transform f (1 : DirichletCharacter ℂ n) / (n.totient : ℂ)) χ =
      if χ = 1 then 0 else transform f χ := by
  let c := transform f (1 : DirichletCharacter ℂ n) / (n.totient : ℂ)
  have h : transform (fun r => f r - c) χ =
      transform f χ - (∑ r ∈ reduced n, χ (r : ZMod n)) * c := by
    simp only [transform, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h]
  by_cases hχ : χ = 1
  · subst χ
    have hcard : (reduced n).card = n.totient := by
      simp only [reduced, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    have hs : (∑ r ∈ reduced n, (1 : DirichletCharacter ℂ n) (r : ZMod n)) =
        (n.totient : ℂ) := by
      calc
        _ = ∑ _r ∈ reduced n, (1 : ℂ) :=
          Finset.sum_congr rfl fun _ hr => MulChar.one_apply (residue_unit hr)
        _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    have ht : (n.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    rw [hs, ite_eq_left rfl]
    unfold c
    rw [mul_div_cancel₀ _ ht, sub_self]
  · rw [character_sum hχ, zero_mul, sub_zero, ite_eq_right hχ]

private lemma group_by_residue (w : ℕ → ℂ) (s : Finset ℕ)
    (χ : DirichletCharacter ℂ n) :
    transform (fun r => ∑ m ∈ s, if m % n = r then w m else 0) χ =
      ∑ m ∈ s, χ (m : ZMod n) * w m := by
  simp only [transform, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq, ZMod.natCast_mod]
  have hmem : m % n ∈ reduced n ↔ IsUnit (m : ZMod n) := by
    rw [reduced, Finset.mem_filter, Finset.mem_range, and_iff_right (Nat.mod_lt _ (NeZero.pos n)),
      ← ZMod.isUnit_iff_coprime, ZMod.natCast_mod]
  split
  · rfl
  · rename_i hm
    rw [χ.map_nonunit (mt hmem.mpr hm), zero_mul]

private lemma transform_weights (W : ℝ → ℂ) (hW : HasCompactSupport W)
    (X : ℝ) (hX : 0 < X) (V : ℕ → ℝ) (χ : DirichletCharacter ℂ n) :
    transform (fun r => ∑' m : ℕ, if m % n = r then (V m : ℂ) * W (m / X) else 0) χ =
      ∑' m : ℕ, (V m : ℂ) * χ (m : ZMod n) * W (m / X) := by
  obtain ⟨B, hB⟩ := hW.isCompact.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (B * X)
  have hz (m : ℕ) (hm : m ∉ Finset.range N) : W (m / X) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hle : N ≤ m := le_of_not_gt (mt Finset.mem_range.mpr hm)
    exact (not_lt_of_ge ((div_le_iff₀ hX).mp (hB h)))
      (lt_of_lt_of_le hN (by exact_mod_cast hle))
  have ha (r : ℕ) :
      (∑' m : ℕ, if m % n = r then (V m : ℂ) * W (m / X) else 0) =
        ∑ m ∈ Finset.range N, if m % n = r then (V m : ℂ) * W (m / X) else 0 := by
    exact tsum_eq_sum fun m hm => by simp [hz m hm]
  simp_rw [ha]
  rw [group_by_residue (fun m => (V m : ℂ) * W (m / X)) (Finset.range N) χ,
    tsum_eq_sum (s := Finset.range N) (fun m hm => by rw [hz m hm, mul_zero])]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end LiuResidueSums

open LiuResidueSums

theorem Conjectures.Goldbach.LiuSmoothCparseval : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let ψ := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) =>
      ∑' m : ℕ, (V m:ℂ)*χ (m:ZMod n)*W (m/X)
    let Var := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] =>
      (∑ χ : DirichletCharacter ℂ n, if χ=1 then 0 else ‖ψ W X n χ‖^2)/(n.totient:ℝ)
    ∀ W, Good W → ∀ X : ℝ, 0<X → ∀ (n : ℕ) [NeZero n], 2<n →
     let A := fun r : ℕ => ∑' m : ℕ, if m % n=r then (V m:ℂ)*W (m/X) else 0
     Var W X n = ∑ r ∈ (Finset.range n).filter (fun r => Nat.Coprime r n), ‖A r - ψ W X n 1/(n.totient:ℂ)‖^2) := by
  classical
  intro V R Good Small D J ψ Var W hW X hX n hn hgt A
  have hψ (χ : DirichletCharacter ℂ n) : transform A χ = ψ W X n χ :=
    transform_weights W hW.2.1 X hX V χ
  let centered := fun r => A r - transform A (1 : DirichletCharacter ℂ n) / (n.totient : ℂ)
  have hp := parseval n centered
  unfold centered at hp
  simp_rw [centered_transform, hψ] at hp
  simpa only [apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)] using! hp

