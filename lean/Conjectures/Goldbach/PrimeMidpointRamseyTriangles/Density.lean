import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Iterate

/-!
We apply the pair estimate twice, with parameters 1/10000 and 1/400.
The first application leaves enough pairs to choose a nonzero shift,
even after discarding the diagonal. The second leaves more than two
pairs per vertex, so both exceptional choices can be excluded.
-/
namespace PrimeMid
open Filter Finset

private theorem eventually_power_gap (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, c * (X : ℝ) ^ a < (X : ℝ) ^ b := by
  have h : Tendsto (fun X : ℕ => (X : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop c), eventually_gt_atTop (0 : ℕ)]
    with X hX hpos
  have xp : 0 < (X : ℝ) := by exact_mod_cast hpos
  rw [Real.rpow_sub xp] at hX
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos xp _)).mp hX

private theorem of_nat_powers {X Z k : ℕ} (hk : 1 ≤ k) (h : X ^ (k-1) < Z ^ k) :
    (X : ℝ) ^ (1 - 1 / (k : ℝ)) < (Z : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have e : (1 - 1 / (k : ℝ)) * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    field_simp
  have h' : ((X : ℝ) ^ (1 - 1 / (k : ℝ))) ^ k < (Z : ℝ) ^ k := by
    rw [← Real.rpow_mul_natCast (by positivity), e, Real.rpow_natCast]
    exact_mod_cast h
  by_contra! hle
  exact h'.not_ge (pow_le_pow_left₀ (by positivity) hle k)

private theorem first_density :
    ∀ᶠ X : ℕ in atTop, ∀ Z M : ℕ, X ^ (80000 - 1 : ℕ) < Z ^ 80000 →
      Z ≤ 6 * M → (X : ℝ) ^ (1 - (1/10000 : ℝ)/4) ≤ (M : ℝ) := by
  filter_upwards [eventually_power_gap 6
    (a := 1 - (1/10000 : ℝ)/4) (b := 1 - 1 / ((80000 : ℕ) : ℝ)) (by norm_num)]
    with X hX
  intro Z M hZ hM
  have h : (Z : ℝ) ≤ 6 * (M : ℝ) := by exact_mod_cast hM
  have h' := of_nat_powers (X := X) (Z := Z) (k := 80000) (by decide) hZ
  exact (mul_le_mul_iff_right₀ (show (0:ℝ) < 6 by norm_num)).mp
    ((hX.trans h').le.trans h)

private theorem card_le_interval {X : ℕ} {A : Finset ℕ} (h : Good X A) : A.card ≤ X := by
  have hsub : A ⊆ Ioc X (2 * X) := fun x hx => mem_Ioc.mpr (h.mem x hx).2
  simpa only [Nat.card_Ioc, two_mul, Nat.add_sub_cancel] using card_le_card hsub

private theorem first_count :
    ∀ᶠ X : ℕ in atTop, ∀ M P : ℕ, M ≤ X →
      (X : ℝ) ^ (1 - (1/10000 : ℝ)/4) ≤ (M : ℝ) →
      (M : ℝ)^2 * (X : ℝ) ^ (-(4 * (1/10000 : ℝ))) ≤ (P : ℝ) →
      M + (2 * X + 1) * ⌈(X : ℝ) ^ (1 - (1/400 : ℝ)/4)⌉₊ < P := by
  let a : ℝ := 1 - (1/10000 : ℝ)/4
  let b : ℝ := 1 - (1/400 : ℝ)/4
  let c : ℝ := -(4 * (1/10000 : ℝ))
  filter_upwards [eventually_power_gap 7 (a := 1 + b) (b := a + a + c)
    (by norm_num [a, b, c]), eventually_ge_atTop (1 : ℕ)] with X hgap hX
  intro M P hM hA hP
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have xp : 0 < (X : ℝ) := zero_lt_one.trans_le hx
  have hb : 1 ≤ (X : ℝ)^b := Real.one_le_rpow hx (by norm_num [b])
  have hceil : (⌈(X : ℝ)^b⌉₊ : ℝ) ≤ 2 * (X : ℝ)^b :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hm : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hM
  have h1 : (M : ℝ) ≤ (X : ℝ) * (X : ℝ)^b :=
    hm.trans (le_mul_of_one_le_right xp.le hb)
  have h2 : (2 * (X : ℝ) + 1) * (⌈(X : ℝ)^b⌉₊ : ℝ) ≤
      (3 * (X : ℝ)) * (2 * (X : ℝ)^b) :=
    mul_le_mul (by linarith) hceil (by positivity) (by positivity)
  have hreal : (M : ℝ) + (2 * (X : ℝ) + 1) * (⌈(X : ℝ)^b⌉₊ : ℝ) < (P : ℝ) := by
    calc
      _ ≤ 7 * (X : ℝ) ^ (1 + b) := by
        rw [Real.rpow_add xp, Real.rpow_one]
        linarith only [h1, h2]
      _ < (X : ℝ) ^ (a + a + c) := hgap
      _ = ((X : ℝ)^a)^2 * (X : ℝ)^c := by
        rw [Real.rpow_add xp, Real.rpow_add xp, sq]
      _ ≤ (M : ℝ)^2 * (X : ℝ)^c := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA _) (by positivity)
      _ ≤ _ := hP
  exact_mod_cast hreal

private theorem second_count :
    ∀ᶠ X : ℕ in atTop, ∀ M P : ℕ, (X : ℝ) ^ (1 - (1/400 : ℝ)/4) ≤ (M : ℝ) →
      (M : ℝ)^2 * (X : ℝ) ^ (-(4 * (1/400 : ℝ))) ≤ (P : ℝ) → 2 * M < P := by
  let b : ℝ := 1 - (1/400 : ℝ)/4
  let c : ℝ := -(4 * (1/400 : ℝ))
  filter_upwards [eventually_power_gap 2 (a := 0) (b := b + c) (by norm_num [b, c]),
    eventually_gt_atTop (0 : ℕ)] with X hgap hX
  intro M P hM hP
  have xp : 0 < (X : ℝ) := by exact_mod_cast hX
  have mp : 0 < (M : ℝ) := (Real.rpow_pos_of_pos xp b).trans_le hM
  rw [Real.rpow_zero, mul_one, Real.rpow_add xp] at hgap
  have hreal : 2 * (M : ℝ) < (P : ℝ) := by
    calc
      _ < ((X : ℝ)^b * (X : ℝ)^c) * M := mul_lt_mul_of_pos_right hgap mp
      _ ≤ ((M : ℝ) * (X : ℝ)^c) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) mp.le
      _ = (M : ℝ)^2 * (X : ℝ)^c := by ring
      _ ≤ _ := hP
  exact_mod_cast hreal

/-- Two applications of the pair bound produce a triangle at a fixed power density. -/
theorem density (h₁ : PairBound (1 / 10000)) (h₂ : PairBound (1 / 400)) :
    ∃ C k X₀ : ℕ, 0 < C ∧ 2 ≤ k ∧ 16 ≤ X₀ ∧
      ∀ (X : ℕ) (E : Finset ℕ), X₀ ≤ X →
        (∀ m ∈ E, m.Prime ∧ X < m ∧ m ≤ 2*X) →
        C*X^(k-1) < E.card^k →
        ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E,
          a < b ∧ b < c ∧
          (a+b-c).Prime ∧ (a+c-b).Prime ∧ (b+c-a).Prime := by
  unfold PairBound at h₁ h₂
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1
    (h₁.and (h₂.and (first_density.and (first_count.and second_count))))
  refine ⟨1, 80000, max 16 X₀, by decide, by decide, le_max_left _ _, ?_⟩
  intro X E hX hE hsize
  rw [one_mul] at hsize
  obtain ⟨pair₁, pair₂, init, count₁, count₂⟩ := hX₀ X ((le_max_right _ _).trans hX)
  obtain ⟨A, hsub, hA, hcard⟩ := good_subset hE
  have hfirst := init E.card A.card hsize hcard
  have many := count₁ _ _ (card_le_interval hA) hfirst (pair₁ A hA hfirst)
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hK : 1 ≤ ⌈(X : ℝ) ^ (1 - (1/400 : ℝ)/4)⌉₊ := by
    have hb := Real.one_le_rpow hx (show (0 : ℝ) ≤ 1 - (1 / 400 : ℝ) / 4 by norm_num)
    exact_mod_cast hb.trans (Nat.le_ceil _)
  obtain ⟨B, hB, hcard', finish⟩ := iterate hA hK many.le
  have hsecond : (X : ℝ) ^ (1 - (1/400 : ℝ)/4) ≤ (B.card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hcard')
  obtain ⟨a, ha, b, hb, c, hc, rest⟩ :=
    finish (count₂ _ _ hsecond (pair₂ B hB hsecond))
  exact ⟨a, hsub ha, b, hsub hb, c, hsub hc, rest⟩

end PrimeMid
