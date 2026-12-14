import Conjectures.Goldbach.OaildGoldRough.FI.FracEnergyCode

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracEnergy.lean, Apache-2.0. -/

/-!
# Even moments of reduced fractions

After fixing a common denominator L, the numerator constraints give a
factor of 1/L. Summing this estimate over L only costs a harmonic factor.
-/

open Finset
namespace FIGold
namespace Fraction

variable {D B m L : ℕ}

private theorem product_max (hB : 0 < B) (hBD : B ≤ D) (M : Fin (2*m) → ℕ)
    (hM : ∀ i, 0 < M i ∧ M i ≤ D) (hL : (∏ i, M i) ≤ D^m) :
    (∏ i, max (M i) B) ≤ (D*B)^m := by
  let S := univ.filter fun i => B ≤ M i
  have hn : S.card + Sᶜ.card = 2*m := by simp
  rw [← prod_mul_prod_compl S]
  have hs : (∏ i ∈ S, max (M i) B) = ∏ i ∈ S, M i :=
    prod_congr rfl fun i hi => max_eq_left (mem_filter.mp hi).2
  have hc : (∏ i ∈ Sᶜ, max (M i) B) = B^Sᶜ.card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => max_eq_right ?_
    by_contra! he
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,he.le⟩)
  rw [hs,hc,mul_pow]
  rcases le_total S.card m with h|h
  · have he : Sᶜ.card = m-S.card + m := by omega
    calc
      _ ≤ D^S.card * B^Sᶜ.card := Nat.mul_le_mul_right _ (prod_le_pow_card S M D (fun i _ => (hM i).2))
      _ = D^S.card * B^(m-S.card) * B^m := by rw [he,pow_add,← mul_assoc]
      _ ≤ D^S.card * D^(m-S.card) * B^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBD _))
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le h]
  · have hS : (∏ i ∈ S, M i) ≤ D^m := by
      rw [← prod_mul_prod_compl S] at hL
      have hh : 0 < ∏ i ∈ Sᶜ, M i := prod_pos fun i _ => (hM i).1
      exact (Nat.le_mul_of_pos_right _ hh).trans hL
    exact Nat.mul_le_mul hS (Nat.pow_le_pow_right hB (by omega))

private theorem bucket_size (hB : 0 < B) (hBD : B ≤ D) (M : Fin (2*m) → ℕ)
    (hM : ∀ i, 0 < M i ∧ M i ≤ D) (hL : (∏ i, M i) ≤ D^m) :
    (∏ i, (2*B/M i+1)) * (∏ i, M i) ≤ 3^(2*m) * (D*B)^m := by
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ i, 3 * max (M i) B := by
      refine prod_le_prod fun i _ => ?_
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self (2*B) (M i)
      omega
    _ = 3^(2*m) * ∏ i, max (M i) B := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := Nat.mul_le_mul_left _ (product_max hB hBD M hM hL)

private theorem fixed_numerators (hB : 0 < B) (hBD : B ≤ D)
    (d : Fin (2*m) → ℕ) (S : Finset (Fin (2*m) → ℤ × ℕ))
    (hS : ∀ t ∈ S, (∀ i, 0 < (t i).2 ∧ (t i).2 ≤ D ∧ (t i).1.natAbs ≤ B) ∧
      (∑ i, ((t i).1 : ℚ) / (t i).2 = 0) ∧
      (fun i => (t i).2) = d ∧ (univ.lcm fun i => (t i).2) = L)
    (hL : L ≤ D^m) :
    S.card * L ≤ 3^(2*m) * (D*B)^m := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨hxx,_,he,hL'⟩ := hS x hx
    have hd (i) : 0 < d i ∧ d i ≤ D := by rw [← he]; exact ⟨(hxx i).1,(hxx i).2.1⟩
    rw [he] at hL'
    obtain ⟨M,hM,hprod,hcode⟩ := code_exists univ d B (fun i _ => (hd i).1)
    have hm (i) : 0 < M i ∧ M i ≤ D :=
      ⟨(hM i (mem_univ _)).1,(hM i (mem_univ _)).2.trans (hd i).2⟩
    have hprod' := hprod.trans hL'
    have hcard : S.card ≤ ∏ i, (2*B/M i+1) := by
      let T := Fintype.piFinset fun i => Icc (0:ℤ) ((2*B/M i : ℕ) : ℤ)
      have hT : T.card = ∏ i, (2*B/M i+1) := by
        unfold T
        rw [Fintype.card_piFinset]
        have hb (q : ℕ) : (Icc (0:ℤ) (q:ℤ)).card = q + 1 := by rw [Int.card_Icc]; omega
        exact prod_congr rfl (fun i _ => hb _)
      rw [← hT]
      let code (t : Fin (2*m) → ℤ × ℕ) (i : Fin (2*m)) := ((t i).1 + B) / M i
      apply card_le_card_of_injOn code
      · intro t ht
        apply Fintype.mem_piFinset.mpr
        intro i
        have hn := ((hS t ht).1 i).2.2
        have hp : 0 < (M i : ℤ) := by exact_mod_cast (hm i).1
        unfold code
        rw [mem_Icc, Int.natCast_ediv]
        exact ⟨Int.ediv_nonneg (by omega) hp.le, Int.ediv_le_ediv hp (by omega)⟩
      · intro t ht u hu heq
        have hst := hS t ht
        have hsu := hS u hu
        have hz : (∑ i, ((t i).1:ℚ) / d i) = ∑ i, ((u i).1:ℚ) / d i := by
          refine Eq.trans ?_ (b:=0) ?_
          · rw [← hst.2.2.1]; exact hst.2.1
          · rw [← hsu.2.2.1]; exact hsu.2.1.symm
        funext i
        exact Prod.ext (hcode (fun i => (t i).1) (fun i => (u i).1) hz
          (fun j _ => congrFun heq j) i (mem_univ _))
          (congrFun (hst.2.2.1.trans hsu.2.2.1.symm) i)
    exact (Nat.mul_le_mul_right L hcard).trans (by
      rw [← hprod']
      exact bucket_size hB hBD M hm (hprod'.le.trans hL))
  · simp [not_nonempty_iff_eq_empty.mp hs]

private theorem fixed_lcm {τ : ℕ} (hB : 0 < B) (hBD : B ≤ D)
    (hτ : L.divisors.card ≤ τ) (hpos : 0 < L) (hL : L ≤ D^m)
    (S : Finset (Fin (2*m) → ℤ × ℕ))
    (hS : ∀ t ∈ S, (∀ i, 0 < (t i).2 ∧ (t i).2 ≤ D ∧ (t i).1.natAbs ≤ B) ∧
      (∑ i, ((t i).1 : ℚ) / (t i).2 = 0) ∧ (univ.lcm fun i => (t i).2) = L) :
    S.card * L ≤ (3*τ)^(2*m) * (D*B)^m := by
  let T := Fintype.piFinset fun _ : Fin (2*m) => L.divisors
  let d (t : Fin (2*m) → ℤ × ℕ) (i : Fin (2*m)) := (t i).2
  have hd (t) (ht : t ∈ S) : d t ∈ T := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Nat.mem_divisors.mpr ⟨(dvd_lcm (f:=d t) (mem_univ i)).trans
      (dvd_of_eq (hS t ht).2.2),hpos.ne'⟩
  have hT : T.card ≤ τ^(2*m) := by
    simp only [T,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left hτ _
  calc
    _ = ∑ a ∈ T, ∑ _t ∈ S with d _t = a, L := by
      rw [sum_fiberwise_of_maps_to hd]
      simp
    _ ≤ ∑ _a ∈ T, 3^(2*m) * (D*B)^m := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_const,nsmul_eq_mul]
      apply fixed_numerators hB hBD a _ _ hL
      intro t ht
      obtain ⟨hs,he⟩ := mem_filter.mp ht
      exact ⟨(hS t hs).1,(hS t hs).2.1,he,(hS t hs).2.2⟩
    _ ≤ τ^(2*m) * (3^(2*m) * (D*B)^m) := by
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hT
    _ = _ := by rw [mul_pow 3 τ]; ring

end Fraction

theorem frac_energy {D B m τ : ℕ} (hB : 0 < B) (hBD : B ≤ D)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ D^m → n.divisors.card ≤ τ)
    (A : Finset (ℤ × ℕ))
    (hA : ∀ a ∈ A, 0 < a.2 ∧ a.2 ≤ D ∧ a.1.natAbs ≤ B ∧ a.1.natAbs.Coprime a.2) :
    (((Fintype.piFinset (fun _ : Fin (2*m) => A)).filter
       (fun t => ∑ i, ((t i).1 : ℚ) / (t i).2 = 0)).card : ℝ) ≤
      (3 * (τ:ℝ))^(2*m) * ((D:ℝ)*B)^m * (1+Real.log ((D^m:ℕ):ℝ)) := by
  let S := (Fintype.piFinset (fun _ : Fin (2*m) => A)).filter
    (fun t => ∑ i, ((t i).1 : ℚ) / (t i).2 = 0)
  let L (t : Fin (2*m) → ℤ × ℕ) := univ.lcm fun i => (t i).2
  have ht (t) (hs : t ∈ S) (i) := hA (t i) (Fintype.mem_piFinset.mp (mem_filter.mp hs).1 i)
  have hl (t) (hs : t ∈ S) : L t ∈ Icc 1 (D^m) := by
    apply mem_Icc.mpr
    refine ⟨Nat.one_le_iff_ne_zero.mpr (lcm_ne_zero_iff.mpr (fun i _ => (ht t hs i).1.ne')),?_⟩
    exact Fraction.lcm_bound t (fun i => ⟨(ht t hs i).1,(ht t hs i).2.1,(ht t hs i).2.2.2⟩)
      (mem_filter.mp hs).2
  let C := (3 * (τ:ℝ))^(2*m) * ((D:ℝ)*B)^m
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    (S.card : ℝ) = ∑ l ∈ Icc 1 (D^m), ∑ _t ∈ S with L _t = l, (1:ℝ) := by
      rw [sum_fiberwise_of_maps_to hl]
      simp
    _ ≤ ∑ l ∈ Icc 1 (D^m), C * (l:ℝ)⁻¹ := by
      refine sum_le_sum fun l h => ?_
      obtain ⟨hp,hd⟩ := mem_Icc.mp h
      rw [sum_const,nsmul_eq_mul,mul_one,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < l)]
      unfold C
      norm_cast
      refine Fraction.fixed_lcm hB hBD (hτ l hp hd) hp hd _ ?_
      intro t hs
      obtain ⟨ha,he⟩ := mem_filter.mp hs
      exact ⟨fun i => ⟨(ht t ha i).1,(ht t ha i).2.1,(ht t ha i).2.2.1⟩,
        (mem_filter.mp ha).2,he⟩
    _ = C * (harmonic (D^m) : ℝ) := by
      rw [← mul_sum,harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hC

end FIGold
