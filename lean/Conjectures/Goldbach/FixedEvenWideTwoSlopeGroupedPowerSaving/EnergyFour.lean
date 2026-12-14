import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.Elements

/-! Clear reciprocal sums with a squarefree common denominator.
Each occurring prime then sees its own multiplicity modulo itself. -/

open Finset
namespace Slope

private def cofactor (T : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ T.erase p, q

private theorem clear_four {T : Finset ℕ} {z : Fin 4 → ℕ} (hz : z ∈ vec 4 T) :
    num z * (∏ q ∈ T, q) = den z * ∑ i, cofactor T (z i) := by
  rw [num, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : z i ∈ T := Fintype.mem_piFinset.mp hz i
  rw [den, ← prod_erase_mul univ z (mem_univ i), mul_assoc,
    show z i * cofactor T (z i) = ∏ q ∈ T, q from mul_prod_erase T (fun q => q) hi]

private theorem clear_eq {T : Finset ℕ} (ht : ∀ t ∈ T, t.Prime ∧ 4 < t)
    {z w : Fin 4 → ℕ} (hz : z ∈ vec 4 T) (hw : w ∈ vec 4 T) (he : diff z w = 0) :
    ∑ i, cofactor T (z i) = ∑ i, cofactor T (w i) := by
  have hd : num z * den w = num w * den z := by
    exact_mod_cast sub_eq_zero.mp he
  have pos {v : Fin 4 → ℕ} (hv : v ∈ vec 4 T) : 0 < den v :=
    prod_pos fun i _ => (ht _ (Fintype.mem_piFinset.mp hv i)).1.pos
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos hz) (pos hw))
  calc
    _ = (num z * den w) * (∏ q ∈ T, q) := by
      rw [mul_right_comm (num z), clear_four hz]; ring
    _ = _ := by
      rw [hd, mul_right_comm (num w), clear_four hw]; ring

private theorem support_four {T : Finset ℕ} (ht : ∀ t ∈ T, t.Prime ∧ 4 < t)
    {z w : Fin 4 → ℕ} (hz : z ∈ vec 4 T) (hw : w ∈ vec 4 T) (he : diff z w = 0) :
    w ∈ vec 4 (univ.image z) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_contra hi
  let p := w i
  have hp : p ∈ T := Fintype.mem_piFinset.mp hw i
  obtain ⟨hp',h4⟩ := ht p hp
  have aux (q : ℕ) (h : q ≠ p) : p ∣ cofactor T q :=
    dvd_prod_of_mem (fun n => n) (mem_erase.mpr ⟨Ne.symm h, hp⟩)
  have hsum : p ∣ ∑ j, cofactor T (w j) := by
    rw [← clear_eq ht hz hw he]
    exact Finset.dvd_sum fun j hj => aux _ fun e => hi (mem_image.mpr ⟨j,hj,e⟩)
  let I := univ.filter (fun j => w j = p)
  have hcard : 0 < I.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hbound : I.card ≤ 4 := by
    simpa using (card_le_univ I)
  have hmod : p ∣ I.card * cofactor T p := by
    rw [← sum_filter_add_sum_filter_not _ (fun j => w j = p)] at hsum
    have hmultiple := (Nat.dvd_add_iff_left
      (Finset.dvd_sum (fun j hj => aux (w j) (mem_filter.mp hj).2))).mpr hsum
    have heq : (∑ j ∈ I, cofactor T (w j)) = I.card * cofactor T p := by
      convert (sum_congr (s₁ := I) rfl (g := fun _ => cofactor T p)
        (fun j hj => congrArg (cofactor T) (mem_filter.mp hj).2)) using 1
      simp
    exact heq ▸ hmultiple
  have hbad := (hp'.dvd_mul.mp hmod).resolve_left
    (fun h => (not_lt_of_ge (Nat.le_of_dvd hcard h)) (hbound.trans_lt h4))
  obtain ⟨q,hq,hd⟩ := (hp'.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hbad
  exact (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp'
    (ht q (mem_erase.mp hq).2).1).mp hd).symm

private theorem vec_card_four (A : Finset ℕ) : (vec 4 A).card = A.card^4 := by
  simp [vec,Fintype.card_piFinset]

theorem exact_four (T : Finset ℕ) (ht : ∀ t ∈ T, t.Prime ∧ 4 < t) :
    exactCount 4 T ≤ 256 * (T.card:ℝ)^4 := by
  unfold exactCount
  calc
    _ ≤ ∑ _z ∈ vec 4 T, (256 : ℝ) := by
      refine sum_le_sum fun z hz => ?_
      rw [sum_boole]
      have hsub : ((vec 4 T).filter (fun w => diff z w = 0)) ⊆ vec 4 (univ.image z) :=
        fun w hw => support_four ht hz (mem_filter.mp hw).1 (mem_filter.mp hw).2
      have hc : (univ.image z).card ≤ 4 := by
        simpa using (card_image_le (s := univ) (f := z))
      have hm := card_le_card hsub
      rw [vec_card_four] at hm
      have hn : ((vec 4 T).filter (fun w => diff z w = 0)).card ≤ 256 :=
        hm.trans (Nat.pow_le_pow_left hc 4)
      exact_mod_cast hn
    _ = _ := by simp [vec_card_four,mul_comm]

end Slope
