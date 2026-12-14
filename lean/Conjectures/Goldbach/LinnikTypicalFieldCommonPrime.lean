import Mathlib
import Conjectures.Goldbach.LinnikTypicalFieldCommonPrime.Degree
import Conjectures.Goldbach.LinnikTypicalFieldCommonPrime.Signs
import Conjectures.Goldbach.LinnikTypicalFieldCommonPrime.Scale

theorem Conjectures.Goldbach.LinnikTypicalFieldCommonPrime : (by
  classical
  exact
    let privatePart := fun u J k : ℕ =>
      let m := u-2^k
      (m.primeFactors.filter fun p => Odd (m.factorization p) ∧
        ∀ i ∈ Finset.Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)).prod id
    let len := fun (δ : ℝ) (x : ℕ) => ⌊δ^2 * Real.log (x : ℝ) / (8 * Real.log 2)⌋₊

    let sign := fun p m : ℕ => if ∃ y : ℕ, y^2 % p=m % p then (1:ℝ) else -1
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ C : ℝ, 0 < C →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        let J := len δ X
        let good := fun u : ℕ =>
          let m := fun i : ℕ => u-2^i
          let I := (Finset.Icc 1 J).filter fun i =>
            (X:ℝ)^(1-δ) ≤ (privatePart u J i:ℝ)
          let P := (Finset.Icc 3 (Nat.sqrt X)).filter fun p =>
            Nat.Prime p ∧ ∀ i ∈ I, ¬ p ∣ m i
          (1-δ)*J ≤ (I.card:ℝ) ∧
          (∀ (K : Type*) [Field K] [NumberField K] (x : ↥I → K),
            (∀ i : ↥I, x i ^ 2 = (m i : K)) →
            IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
            Module.finrank ℚ K = 2^I.card) ∧
          ((∀ S : Finset ℕ, S ⊆ I → S.Nonempty →
            |∑ p ∈ P, Real.log p * ∏ i ∈ S, sign p (m i)| ≤
              C*(X:ℝ)^(1/4:ℝ)*Real.log X^4) →
            ∀ a : ℕ → ℝ, (∀ i ∈ I, a i=1 ∨ a i= -1) →
              ∃ p ∈ P, ∀ i ∈ I, sign p (m i)=a i)
        (((Finset.Ioc X (2*X)).filter fun u => Odd u ∧ ¬ good u).card:ℝ) ≤
          K₀ * (X:ℝ)^(1-δ/4)) := by
  classical
  intro pp len sign δ hδ hd C hC
  obtain ⟨K,hK,A,hA⟩ := Conjectures.Goldbach.LinnikTypicalPrivateSupport δ hδ hd
  obtain ⟨B,hB⟩ := LT.eventually_scale hδ hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Sesame7.Typical.enough hC))
  refine ⟨K,hK,max (max A B) (max N 4),?_⟩
  intro X hX J good
  have hx : 4 ≤ X := by omega
  obtain ⟨hl,hs⟩ := hN X (by omega)
  obtain ⟨hx1,_,_,_,hf⟩ := hB X (by omega)
  have hxr : 1 < (X:ℝ) := by exact_mod_cast hx1
  have hx0 : 0 < (X:ℝ) := by linarith
  have hJ : (J:ℝ) * (8 * Real.log 2) ≤ Real.log X := by
    exact hf.trans (mul_le_of_le_one_left (by linarith) (by nlinarith))
  apply le_trans _ (hA X (by omega))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hr,ho,hbad⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨hr,ho,?_⟩
  intro large
  apply hbad
  let m := fun i : ℕ => u - 2^i
  let I := (Finset.Icc 1 J).filter fun i => (X:ℝ)^(1-δ) ≤ (pp u J i:ℝ)
  have sub : I ⊆ Finset.Icc 1 J := Finset.filter_subset _ _
  have own : ∀ i ∈ I, (LT.own u J i).Nonempty := by
    intro i hi
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have b : (X:ℝ)^(1-δ) ≤ (↑((LT.own u J i).prod id) : ℝ) :=
      (Finset.mem_filter.mp hi).2
    rw [he,Finset.prod_empty,Nat.cast_one] at b
    exact (Real.one_lt_rpow hxr (by linarith)).not_ge b
  have hm (i : ℕ) (hi : i ∈ I) : 0 < m i ∧ m i ≤ 2*X := by
    obtain ⟨p,hp⟩ := own i hi
    exact ⟨Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.2,
      (Nat.sub_le u _).trans (Finset.mem_Ioc.mp hr).2⟩
  have hcard : (I.card:ℝ) ≤ J := by
    exact_mod_cast (show I.card ≤ J by simpa using Finset.card_le_card sub)
  have hcl : (I.card:ℝ) ≤ Real.log X := by
    have hj := mul_le_mul_of_nonneg_left
      (show 1 ≤ 8 * Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) J)
    linarith only [hcard,hj,hJ]
  have hpow : (2:ℝ)^I.card ≤ (X:ℝ)^(1/8:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_rpow hx0]
    linarith only [hJ,mul_le_mul_of_nonneg_right hcard (by linarith [Real.log_two_gt_d9] : 0 ≤ Real.log 2)]
  refine ⟨large,Sesame7.Typical.degree sub own,?_⟩
  intro bound a ha
  let D := 2 * ∏ i ∈ I, m i
  have hD : 0 < D := Nat.mul_pos (by decide) (Finset.prod_pos (fun i hi => (hm i hi).1))
  let E := C*(X:ℝ)^(1/4:ℝ)*Real.log X^4
  have hE : 0 ≤ E := by unfold E; positivity
  have mass : (2:ℝ)^I.card * E + Real.log D <
      ∑ p ∈ (Finset.Icc 2 (Nat.sqrt X)).filter Nat.Prime, Real.log p := by
    rw [← Sesame7.Typical.theta_id X]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hpow hE)
      (Sesame7.Typical.removed (by omega : 2 ≤ X) hl hcl hm)) hs
  exact Sesame7.Typical.project hD (Nat.le_sqrt.mpr hx) hE
    (fun i p => sign p (m i)) (fun i p => by unfold sign; split <;> simp)
    mass _ (Sesame7.Typical.good_primes I m _) bound a ha
