import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.WordPairs

/-!
The constant matrix has nonnegative diagonal.  Its absolute row sum is at
most the diagonal weight times a local Euler product.  After the output
letters are forgotten, the same row estimate applies with an additional
factor for the possible assignments on those letters.
-/

namespace FixedCluster.Square
open Finset
noncomputable section

variable {D R K p : ℕ} {s d : Finset ℕ} {ε : ℝ}

private def fac (K V p : ℕ) : ℝ :=
  1 + (K:ℝ) / ((p:ℝ)-1)^2 + (if p ∣ V then (K:ℝ) / ((p:ℝ)-1) else 0)

private theorem fac_one (K V : ℕ) (hp : Nat.Prime p) : 1 ≤ fac K V p := by
  have hp1 : (0:ℝ) < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold fac
  split
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [add_zero]
    exact le_add_of_nonneg_right (by positivity)

private def dsize (K : ℕ) (d : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ d then (K:ℝ)+1 else 1

private theorem dsize_prod (K : ℕ) (hd : d ⊆ s) :
    (∏ p ∈ s, dsize K d p) = ((K:ℝ)+1)^d.card := by
  have he : s.filter (fun p => p ∈ d) = d := by
    ext p
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hd h,h⟩⟩
  unfold dsize
  rw [← prod_filter, he, prod_const]

private def letter (d : Finset ℕ) (u : SlotWord K) (p : ℕ) (b : Option (Fin K)) : ℝ :=
  if p ∈ d then 1 else |pair p (u p) b|

private theorem letter_prod (s d : Finset ℕ) (u v : SlotWord K) :
    (∏ p ∈ s, letter d u p (v p)) = |core s d u v| := by
  have he : s \ d = s.filter (fun p => p ∉ d) := by ext; simp
  rw [core, he, prod_filter, Finset.abs_prod]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ d <;> simp [letter,hp]

private theorem letter_sum (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K)
    (d : Finset ℕ) (hp : p ∈ s) :
    (∑ b, letter d u p b) ≤ dsize K d p *
      diag p (drop d u p) * fac K (wordProd s (drop d u)) p := by
  have h₁ := fac_one K (wordProd s (drop d u)) (hs p hp)
  by_cases hd : p ∈ d
  · simpa [letter, dsize, drop, diag, hd] using
      (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (K:ℝ)+1) h₁)
  simp only [letter, drop, dsize, ite_eq_right hd, one_mul]
  cases hi : u p with
  | none =>
    rw [pair_none_sum, diag, ite_eq_left rfl, one_mul]
    exact h₁
  | some i =>
    apply (pair_some_sum (hs p hp) i).trans
    have hdiv : p ∣ wordProd s (drop d u) := by
      apply Nat.dvd_of_mem_primeFactors
      rw [wordProd_factors hs]
      exact mem_filter.mpr ⟨hp, by simp [drop,hd,hi]⟩
    simp only [diag, reduceCtorEq, ite_false, fac, ite_eq_left hdiv]
    have hp' : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hs p hp).one_le
    apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (sub_nonneg.mpr hp'))
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem row_le (u : SlotWord K) (hd : d ⊆ alphabet D R) :
    (∑ v ∈ words K (alphabet D R), |core (alphabet D R) d u v|) ≤
      ((K:ℝ)+1)^d.card * (1/((wordProd (alphabet D R) (drop d u)).totient:ℝ)) *
      corrEuler D R (wordProd (alphabet D R) (drop d u)) K := by
  have hs : ∀ p ∈ alphabet D R, Nat.Prime p := fun _ hp => (alphabet_spec hp).1
  simp_rw [← letter_prod]
  rw [sum_words_prod, ← diag_prod hs, ← dsize_prod K hd]
  change _ ≤ _ * (∏ p ∈ alphabet D R, fac K (wordProd (alphabet D R) (drop d u)) p)
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun b _ => ?_) (fun _ hp => letter_sum hs u d hp)
  unfold letter
  split
  · exact zero_le_one
  · exact abs_nonneg _

theorem total_le_rows (s d : Finset ℕ) (F : SlotWord K → ℝ) :
    total s d F ≤ ∑ u ∈ words K s, F u ^ 2 * ∑ v ∈ words K s, |core s d u v| := by
  let f := fun u v => F u ^ 2 * |core s d u v|
  have hf : ∑ u ∈ words K s, ∑ v ∈ words K s, f u v =
      ∑ u ∈ words K s, F u ^ 2 * ∑ v ∈ words K s, |core s d u v| := by
    simp only [f, mul_sum]
  rw [← hf]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul (∑ u ∈ words K s, ∑ v ∈ words K s, f u v)]
  calc
    _ ≤ ∑ u ∈ words K s, ∑ v ∈ words K s, (f u v + f v u) := by
      unfold total
      simp only [mul_sum]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      have h : 2 * (|F u| * |F v|) ≤ F u ^ 2 + F v ^ 2 := by
        nlinarith only [sq_nonneg (|F u| - |F v|), sq_abs (F u), sq_abs (F v)]
      rw [abs_mul, abs_mul, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq
      rw [add_mul]
      exact congrArg (fun x => f u v + F v ^ 2 * |x|) (core_symm s d u v)
    _ = _ := by
      simp only [sum_add_distrib]
      exact congrArg (fun x => (∑ u ∈ words K s, ∑ v ∈ words K s, f u v) + x) sum_comm

variable {F : SlotWord K → ℝ}

theorem total_le (hd : d ⊆ alphabet D R)
    (hf : ∀ u ∈ words K (alphabet D R), 0 ≤ F u)
    (ha : ∀ u ∈ words K (alphabet D R), ∀ v ∈ words K (alphabet D R), subword u v → F v ≤ F u)
    (hr : ∀ u ∈ words K (alphabet D R), F u ≠ 0 → wordProd (alphabet D R) u ≤ R)
    (he : 0 ≤ ε) (hc : ∀ V : ℕ, V ≠ 0 → V ≤ R → corrEuler D R V K ≤ 1 + ε) :
    total (alphabet D R) d F ≤
      (1 + ε) * (((K:ℝ)+1)^2)^d.card * energy (alphabet D R) F := by
  let s := alphabet D R
  let B := ((K:ℝ)+1)^d.card
  let W (u : SlotWord K) := (F u)^2 / ((wordProd s u).totient : ℝ)
  have hW : ∀ u, 0 ≤ W u := fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hB : 0 ≤ B := by unfold B; positivity
  apply (total_le_rows s d F).trans
  calc
    _ ≤ ∑ u ∈ words K s, (1+ε) * B * W (drop d u) := by
      refine sum_le_sum fun u hu => ?_
      let v := drop d u
      have hv := drop_mem hu d
      have hsub : F u ≤ F v := ha v hv u hu (drop_subword d u)
      by_cases hz : F v = 0
      · have hzero : F u = 0 := (hsub.trans_eq hz).antisymm (hf u hu)
        rw [hzero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
        exact mul_nonneg (by positivity) (hW _)
      have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => (alphabet_spec hp).1
      have hprod := hc _ (wordProd_pos hs v).ne' (hr _ hv hz)
      have hz2 : F u ^ 2 ≤ F v ^ 2 := pow_le_pow_left₀ (hf _ hu) hsub _
      apply (mul_le_mul_of_nonneg_right hz2 (sum_nonneg fun _ _ => abs_nonneg _)).trans
      apply (mul_le_mul_of_nonneg_left (row_le u hd) (sq_nonneg (F v))).trans
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod
        (mul_nonneg hB (div_nonneg zero_le_one (Nat.cast_nonneg _)))) (sq_nonneg (F v))).trans_eq
      change F v ^ 2 * (B * (1 / ((wordProd s v).totient : ℝ)) * (1 + ε)) =
        (1+ε)*B*(F v ^ 2 / ((wordProd s v).totient : ℝ))
      ring
    _ ≤ (1+ε)*B * (B * ∑ u ∈ words K s, W u) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_drop_le s d W hW) (by positivity)
    _ = _ := by
      change (1+ε)*B * (B * energy s F) = (1+ε) * (((K:ℝ)+1)^2)^d.card * energy s F
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      unfold B
      ring


private theorem diagonal_le {ι : Type} (T : Finset ι) (B : ι → ι → ℝ)
    (hB : ∀ i ∈ T, 0 ≤ B i i) :
    |(∑ i ∈ T, ∑ j ∈ T, B i j) - ∑ i ∈ T, B i i| ≤
      (∑ i ∈ T, ∑ j ∈ T, |B i j|) - ∑ i ∈ T, B i i := by
  classical
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← add_sum_erase T (B i) hi]
  have ha := add_sum_erase T (fun j => |B i j|) hi
  rw [← ha, abs_of_nonneg (hB i hi), add_sub_cancel_left, add_sub_cancel_left]
  exact abs_sum_le_sum_abs _ _

theorem constant_error (hs : ∀ p ∈ s, Nat.Prime p) (F : SlotWord K → ℝ) :
    |(∑ u ∈ words K s, ∑ v ∈ words K s, F u * F v * core s ∅ u v) - energy s F| ≤
      total s ∅ F - energy s F := by
  let B (u v : SlotWord K) := F u * F v * core s ∅ u v
  have hdiag (u : SlotWord K) : B u u = (F u)^2 / ((wordProd s u).totient:ℝ) := by
    unfold B
    rw [core_diag hs]
    ring
  have heq : energy s F = ∑ u ∈ words K s, B u u :=
    sum_congr rfl fun u _ => (hdiag u).symm
  rw [heq]
  exact diagonal_le _ B (fun u _ => by rw [hdiag]; positivity)

theorem total_mass (hd : d ⊆ alphabet D R) (hd' : d.Nonempty)
    (hf : ∀ u ∈ words K (alphabet D R), 0 ≤ F u)
    (ha : ∀ u ∈ words K (alphabet D R), ∀ v ∈ words K (alphabet D R), subword u v → F v ≤ F u)
    (hr : ∀ u ∈ words K (alphabet D R), F u ≠ 0 → wordProd (alphabet D R) u ≤ R)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hc : ∀ V : ℕ, V ≠ 0 → V ≤ R → corrEuler D R V K ≤ 1 + ε) :
    total (alphabet D R) d F * 2^d.card ≤ (squareCost K)^d.card * energy (alphabet D R) F := by
  have htwo : (1:ℝ)+ε ≤ (2:ℝ)^d.card := by
    calc
      _ ≤ 2^1 := by linarith
      _ ≤ (2:ℝ)^d.card := pow_le_pow_right₀ (by norm_num) hd'.card_pos
  have hh := (total_le hd hf ha hr he hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo (by positivity)) (energy_nonneg _ _))
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^d.card)).trans_eq
  rw [squareCost, show (4:ℝ) = 2*2 by norm_num, mul_pow, mul_pow]
  ring

end
end FixedCluster.Square
