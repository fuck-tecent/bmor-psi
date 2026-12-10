import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankCoefficients

/-! Bilinear sums with the product cutoff kept inside both integer sums. -/
namespace RivatSargos2001
open Finset ArithmeticFunction
noncomputable section

def hbBilinear (X : ℕ) (K : Finset ℕ) (a b : ℕ → ℂ) (f : ℕ → ℂ) :=
  ∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 X, if m*n ∈ K then a m*b n*f (m*n) else 0

private theorem hb_conv_pairs (F G : ArithmeticFunction ℝ) {X k : ℕ} (hk : 1 ≤ k) (hkX : k ≤ X) :
    (F*G) k = ∑ p ∈ Icc 1 X ×ˢ Icc 1 X, if p.1*p.2=k then F p.1*G p.2 else 0 := by
  rw [PSScratch.HeathBrownDyadic.conv_apply_Icc _ _ hk,←sum_product']
  apply sum_subset
  · intro p hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans hkX⟩,
      mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hkX⟩⟩
  · intro p hp hp'
    apply ite_eq_right
    intro h
    apply hp'
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,Nat.le_of_dvd hk ⟨p.2,h.symm⟩⟩,
      mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_of_dvd hk ⟨p.1,by rw [mul_comm,h]⟩⟩⟩

theorem rank_box_bilinear {r s X : ℕ} (z : ℕ) (ef : FactorTuple r s) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ X) (f : ℕ → ℂ) (u : Finset (Fin (r+s))) :
    rankBoxSum z X K ef f = hbBilinear X K (fun m => (hbCoeff z ef uᶜ m:ℂ)) (fun n => (hbCoeff z ef u n:ℂ)) f := by
  rw [rank_box_convolution z ef K hK f u,mul_comm (hbCoeff z ef u),hbBilinear,←sum_product']
  let F := hbCoeff z ef uᶜ
  let G := hbCoeff z ef u
  calc
    _ = ∑ k ∈ K, ∑ p ∈ Icc 1 X ×ˢ Icc 1 X,
        if p.1*p.2=k then (F p.1:ℂ)*(G p.2:ℂ)*f k else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [hb_conv_pairs _ _ (hK k hk).1 (hK k hk).2,Complex.ofReal_sum,sum_mul]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp [F,G]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      by_cases hm : p.1*p.2 ∈ K
      · rw [ite_eq_left hm,sum_eq_single_of_mem (p.1*p.2) hm]
        · simp [F,G]
        · intro k _ h; rw [ite_eq_right (Ne.symm h)]
      · rw [ite_eq_right hm]
        exact sum_eq_zero fun k hk => ite_eq_right (fun (h : p.1*p.2=k) => hm (h ▸ hk))

/-- On a free singleton the coefficient is exactly the polynomial-free
unit weight or the original logarithmic weight, with its original bin. -/
theorem hb_singleton_free {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (i : Fin (r+s))
    (hi : r ≤ i.val) {n : ℕ} (hn : 1 ≤ n) : hbCoeff z ef {i} n =
      if Nat.log 2 n=hbExp ef i then (if i.val=r then Real.log n else 1) else 0 := by
  revert hi
  refine Fin.addCases (motive := fun i => r ≤ i.val → hbCoeff z ef {i} n =
    if Nat.log 2 n=hbExp ef i then (if i.val=r then Real.log n else 1) else 0) ?_ ?_ i
  · intro j h; exact (Nat.not_le_of_gt j.isLt h).elim
  · intro j _
    simp only [hbCoeff,prod_singleton,hbAtom,hbExp,Fin.append_right]
    change (if Nat.log 2 n=ef.2 j then hbFree j n else 0) = _
    rw [hbFree_apply]
    have hn0 : n≠0 := by omega
    simp [PSScratch.HeathBrownDyadic.vWeight,hn0]

/-- At fixed total rank at most ten each group coefficient is at most
C(delta) X^delta, uniformly over every subdivision and integer argument. -/
theorem hb_group_coefficient_growth (δ : ℝ) (hδ : 0<δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {r s X k : ℕ}, r+s≤10 → 1≤k → k≤X → ∀ (z : ℕ)
      (ef : FactorTuple r s) (u : Finset (Fin (r+s))), |hbCoeff z ef u k| ≤ B*(X:ℝ)^δ := by
  let η := δ/20
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨C,hC,hdiv⟩ := PSScratch.DivisorBound.card_divisors_le_rpow hη
  let D := (max 1 C)*(1+1/η)
  have hD : 1≤D := by
    dsimp only [D]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith [show 0≤1/η by positivity])
  refine ⟨D^10,one_le_pow₀ hD,?_⟩
  intro r s X k hdim hk hkX z ef u
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hk.trans hkX
  have hp := zero_lt_one.trans_le hX1
  have hkp := zero_lt_one.trans_le hk1
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg k) (show (k:ℝ) ≤ X by exact_mod_cast hkX) hη.le
  have h1 := Real.one_le_rpow hX1 hη.le
  have hlog : 1+Real.log k ≤ (1+1/η)*(X:ℝ)^η := by
    have h := Real.log_le_rpow_div hkp.le hη
    have h' := div_le_div_of_nonneg_right hh hη.le
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith
  have hd : (k.divisors.card:ℝ) ≤ (max 1 C)*(X:ℝ)^η := by
    exact (hdiv k hk).trans (mul_le_mul (le_max_right _ _) hh (by positivity) (by positivity))
  have hB : 1 ≤ D*((X:ℝ)^η)^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ h1)
  have hc : (k.divisors.card:ℝ)*(1+Real.log k) ≤ D*((X:ℝ)^η)^2 := by
    refine (mul_le_mul hd hlog (by linarith [Real.log_nonneg hk1]) (by positivity)).trans_eq ?_
    dsimp [D]; ring
  calc
    _ ≤ _ := hbCoeff_divisor z ef u hk
    _ ≤ (D*((X:ℝ)^η)^2)^(r+s) := pow_le_pow_left₀ (by positivity) hc _
    _ ≤ (D*((X:ℝ)^η)^2)^10 := pow_le_pow_right₀ hB hdim
    _ = D^10*(X:ℝ)^δ := by
      rw [mul_pow,←pow_mul,←Real.rpow_mul_natCast hp.le]
      congr 2
      dsimp [η]; norm_num

end
end RivatSargos2001
