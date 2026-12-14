import Mathlib
open Finset Polynomial

theorem Conjectures.Goldbach.AgfPolyPalindromicOddDegreeUniversalObstruction : (by
  classical
  exact ∀ (k : ℕ), 1 ≤ k →
    (∀ g : Polynomial ℤ,
      g.natDegree = 2 * k + 1 →
      (∀ i : ℕ, i ≤ 2 * k + 1 → g.coeff i = g.coeff (2 * k + 1 - i)) →
      ¬ Irreducible g) ∧
    (∀ f : Polynomial ℤ,
      ¬ ∃ g h : Polynomial ℤ,
        g.natDegree = 2 * k + 1 ∧ h.natDegree = 2 * k + 1 ∧
        (∀ i : ℕ, i ≤ 2 * k + 1 → g.coeff i = g.coeff (2 * k + 1 - i)) ∧
        (∀ i : ℕ, i ≤ 2 * k + 1 → h.coeff i = h.coeff (2 * k + 1 - i)) ∧
        Irreducible g ∧ Irreducible h ∧ g + h = f)) := by
  intro k hk
  have obstruction (g : Polynomial ℤ) (hd : g.natDegree = 2*k+1)
      (hp : ∀ i : ℕ, i ≤ 2*k+1 → g.coeff i = g.coeff (2*k+1-i)) :
      ¬ Irreducible g := by
    intro hi
    let d := 2*k+1
    let f := fun i : ℕ => g.coeff i * (-1:ℤ)^i
    have he : g.eval (-1) = ∑ i ∈ range (d+1), f i := by
      rw [Polynomial.eval_eq_sum_range,hd]
    have hn (i : ℕ) (h : i ∈ range (d+1)) : f (d+1-1-i) = -f i := by
      have hle : i ≤ d := by simpa using (mem_range.mp h)
      have hadd : i+(d-i) = d := by omega
      have hD : (-1:ℤ)^d = -1 := by
        unfold d
        rw [pow_succ,pow_mul]
        norm_num
      have hab : (-1:ℤ)^i * (-1:ℤ)^(d-i) = -1 := by rw [← pow_add,hadd,hD]
      have hsq : ((-1:ℤ)^i)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      have hs : (-1:ℤ)^(d-i) = -((-1:ℤ)^i) := by
        calc
          _ = ((-1:ℤ)^i)^2 * (-1:ℤ)^(d-i) := by rw [hsq,one_mul]
          _ = (-1:ℤ)^i * ((-1:ℤ)^i * (-1:ℤ)^(d-i)) := by ring
          _ = _ := by rw [hab]; ring
      simp only [Nat.add_sub_cancel,f]
      rw [← hp i hle,hs]
      ring
    have hrefl := Finset.sum_range_reflect f (d+1)
    have hneg : (∑ i ∈ range (d+1), f (d+1-1-i)) = -(∑ i ∈ range (d+1), f i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl hn
    rw [hneg] at hrefl
    have hz : g.IsRoot (-1) := by unfold Polynomial.IsRoot; rw [he]; linarith
    obtain ⟨q,hq⟩ := (Polynomial.dvd_iff_isRoot.mpr hz : X - C (-1:ℤ) ∣ g)
    have hdeg : (X - C (-1:ℤ)).natDegree = 1 := Polynomial.natDegree_X_sub_C _
    rcases hi.isUnit_or_isUnit hq with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hm : ((X - C (-1:ℤ))*q).natDegree ≤ (X - C (-1:ℤ)).natDegree + q.natDegree := Polynomial.natDegree_mul_le
      rw [← hq,hd,hdeg,h0] at hm
      omega
  refine ⟨obstruction,?_⟩
  rintro f ⟨g,h,hg,hh,hpg,hph,hig,hih,hs⟩
  exact obstruction g hg hpg hig
