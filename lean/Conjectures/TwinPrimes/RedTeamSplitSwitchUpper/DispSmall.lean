import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors

section PartDispLowSW

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

def lowRect (I J : Finset ℕ) (d L : ℕ) : ℂ :=
  if hd : d = 0 then 0
  else
    letI : NeZero d := ⟨hd⟩
    ∑ m ∈ J, charRow I d m (fun f => 1 < f ∧ f ≤ L)

lemma lowRect_eq (I J : Finset ℕ) (d L : ℕ) [NeZero d] :
    lowRect I J d L = ∑ m ∈ J, charRow I d m (fun f => 1 < f ∧ f ≤ L) := by
  simp [lowRect, NeZero.ne d]

/-- Induction changes the character sum only at primes dividing the bigger modulus. -/
theorem norm_sum_induced_le {f d : ℕ} (hfd : f ∣ d) (χ : DirichletCharacter ℂ f)
    (J : Finset ℕ) (Msw : ℝ) (hJ : ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖∑ m ∈ J, induced f d χ (m : ZMod d)‖ ≤ Msw + 1 := by
  have hdiff (m : ℕ) : induced f d χ (m : ZMod d) - χ (m : ZMod f) =
      if ¬ Nat.Coprime m d then -χ (m : ZMod f) else 0 := by
    unfold induced
    rw [dite_eq_left hfd]
    by_cases h : Nat.Coprime m d
    · simp [h, changeLevel_apply_nat hfd χ h]
    · rw [ite_eq_left h, MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu))]
      exact zero_sub _
  have hE : ‖(∑ m ∈ J, induced f d χ (m : ZMod d)) - (∑ m ∈ J, χ (m : ZMod f))‖ ≤ 1 := by
    rw [← sum_sub_distrib, sum_congr rfl (fun x _ => hdiff x), ← sum_filter]
    calc
      _ ≤ ∑ m ∈ J.filter (fun m => ¬ Nat.Coprime m d), ‖-χ (m : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ J.filter (fun m => ¬ Nat.Coprime m d), (1 : ℝ) := by
        apply sum_le_sum
        intro m _
        simpa only [norm_neg] using χ.norm_le_one (m : ZMod f)
      _ ≤ 1 := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hJ
  calc
    _ = ‖(∑ m ∈ J, χ (m : ZMod f)) +
        ((∑ m ∈ J, induced f d χ (m : ZMod d)) - (∑ m ∈ J, χ (m : ZMod f)))‖ := by
      rw [add_comm, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hSW hE)

/-- The low nonprincipal rectangle is small if its primitive character sums
on the long variable are small. -/
theorem norm_lowRect_le (I J : Finset ℕ) (d L : ℕ) [NeZero d] (Msw : ℝ)
    (hM : 0 ≤ Msw) (hJ : ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ∀ f, 1 < f → f ≤ L → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖lowRect I J d L‖ ≤ ((I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1)) / d.totient := by
  classical
  let A := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor ∧ χ.conductor ≤ L)
  let F (χ : DirichletCharacter ℂ d) :=
    χ ((2 : ZMod d)⁻¹) * (∑ n ∈ I, χ (n : ZMod d)) * (∑ m ∈ J, χ (m : ZMod d))
  have hex : lowRect I J d L = (1 / (d.totient : ℂ)) * ∑ χ ∈ A, F χ := by
    rw [lowRect_eq]
    unfold charRow
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr ?_ ?_
    · ext χ
      simp [A]
    · intro χ _
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
  rw [hex, norm_mul, show ‖(1 : ℂ) / d.totient‖ = 1 / (d.totient : ℝ) by simp]
  have hnorm : ∀ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
      ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖F (induced f d χ)‖ ≤ (I.card : ℝ) * (Msw + 1) := by
    intro f hf χ hχ
    obtain ⟨hfd, hf1, hfL⟩ := mem_filter.mp hf
    have hchar := mem_filter.mp hχ |>.2
    have hb := norm_sum_induced_le (Nat.dvd_of_mem_divisors hfd) χ J Msw hJ (hSW f hf1 hfL χ hchar)
    have hn : ‖∑ n ∈ I, (induced f d χ) (n : ZMod d)‖ ≤ I.card := by
      calc
        _ ≤ ∑ n ∈ I, ‖(induced f d χ) (n : ZMod d)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ I, (1 : ℝ) := sum_le_sum fun n _ => (induced f d χ).norm_le_one (n : ZMod d)
        _ = (I.card : ℝ) := by simp
    unfold F
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (1 * (I.card : ℝ)) * (Msw + 1) :=
        mul_le_mul (mul_le_mul ((induced f d χ).norm_le_one _) hn (norm_nonneg _) zero_le_one)
          hb (norm_nonneg _) (by positivity)
      _ = _ := by rw [one_mul]
  have hsum : ‖∑ χ ∈ A, F χ‖ ≤ ((I.card : ℝ) * (Msw + 1)) * (L : ℝ) ^ 2 := by
    unfold A
    rw [sum_by_conductor (d := d) (fun f : ℕ => 1 < f ∧ f ≤ L) F]
    calc
      _ ≤ ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖F (induced f d χ)‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ L),
          (f : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum
        intro f hf
        let : NeZero f := ⟨by have := (mem_filter.mp hf).2.1; omega⟩
        let S := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
        calc
          _ ≤ ∑ _χ ∈ S, ((I.card : ℝ) * (Msw + 1)) := sum_le_sum (hnorm f hf)
          _ = (S.card : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : S.card ≤ f.totient := by
              calc
                S.card ≤ (univ : Finset (DirichletCharacter ℂ f)).card := card_filter_le _ _
                _ = f.totient := by
                  rw [card_univ, ← Nat.card_eq_fintype_card]
                  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
            exact_mod_cast hcard.trans f.totient_le
      _ ≤ ∑ f ∈ Icc 1 L, (f : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        intro f hf
        obtain ⟨_, hf1, hfL⟩ := mem_filter.mp hf
        exact mem_Icc.mpr ⟨hf1.le, hfL⟩
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) * ((I.card : ℝ) * (Msw + 1)) := by
        apply sum_le_sum
        intro f hf
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hf).2) (by positivity)
      _ = _ := by simp [Nat.card_Icc, pow_two, mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)


theorem card_prime_nonunit_interval_le_one (a b d : ℕ) (hd : 0 < d)
    (hsize : d < (a + 1) ^ 2) :
    (((Ioc a b).filter Nat.Prime).filter (fun m => ¬ Nat.Coprime m d)).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  obtain ⟨hmI, hmd⟩ := mem_filter.mp hm
  obtain ⟨hnI, hnd⟩ := mem_filter.mp hn
  obtain ⟨hmab, hmp⟩ := mem_filter.mp hmI
  obtain ⟨hnab, hnp⟩ := mem_filter.mp hnI
  by_contra hne
  have hmn : Nat.Coprime m n := (Nat.coprime_primes hmp hnp).mpr hne
  have hmdiv : m ∣ d := by
    by_contra h
    exact hmd (hmp.coprime_iff_not_dvd.mpr h)
  have hndiv : n ∣ d := by
    by_contra h
    exact hnd (hnp.coprime_iff_not_dvd.mpr h)
  have hprod := Nat.le_of_dvd hd (hmn.mul_dvd_of_dvd_of_dvd hmdiv hndiv)
  have hupper : (a + 1) ^ 2 ≤ m * n := by
    rw [pow_two]
    exact Nat.mul_le_mul ((mem_Ioc.mp hmab).1) ((mem_Ioc.mp hnab).1)
  exact (not_le.mpr hsize) (hupper.trans hprod)

theorem norm_lowRect_siegelWalfisz (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∃ Y₀ : ℕ, 0 < C ∧ 16 ≤ Y₀ ∧
      ∀ (I : Finset ℕ) (Y₁ Y₂ d L : ℕ) [NeZero d],
        Y₀ ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
        d < (Y₁ + 1) ^ 2 → (L : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ B →
        ‖lowRect I ((Ioc Y₁ Y₂).filter Nat.Prime) d L‖ ≤
          ((I.card : ℝ) * (L : ℝ) ^ 2 * (C * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ A + 1)) /
            d.totient := by
  obtain ⟨C, Y₀, hC, hY₀, hSW⟩ := SwitchSqrt.prime_char_sum_sw A B hA hB
  refine ⟨C, Y₀, hC, hY₀, ?_⟩
  intro I Y₁ Y₂ d L _ hy₁ hyle hy₂ hsize hL
  have hlog : 0 ≤ Real.log (Y₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y₂ by omega))
  apply norm_lowRect_le _ _ _ _ _ (by positivity)
    (card_prime_nonunit_interval_le_one Y₁ Y₂ d (NeZero.pos d) hsize)
  intro f hf hfL χ hχ
  let : NeZero f := ⟨by omega⟩
  exact hSW Y₁ Y₂ f χ hy₁ hyle hy₂ hf
    ((by exact_mod_cast hfL : (f : ℝ) ≤ L).trans hL) hχ

/-- Summing low-conductor corrections against uniformly bounded weights only
costs the totient harmonic bound. -/
theorem norm_lowRect_weighted_le (I J D : Finset ℕ) (w : ℕ → ℂ) (B L : ℕ)
    (W Msw : ℝ) (hB : 1 ≤ B) (hW0 : 0 ≤ W) (hM : 0 ≤ Msw)
    (hD : D ⊆ Icc 1 B) (hW : ∀ d ∈ D, ‖w d‖ ≤ W)
    (hJ : ∀ d ∈ D, ((J.filter fun m => ¬ Nat.Coprime m d).card) ≤ 1)
    (hSW : ∀ f, 1 < f → f ≤ L → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ m ∈ J, χ (m : ZMod f)‖ ≤ Msw) :
    ‖∑ d ∈ D, w d * lowRect I J d L‖ ≤
      W * (I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1) *
        ((2 * Real.log (B : ℝ) + 1) * (Real.log (B : ℝ) + 1)) := by
  let C := (I.card : ℝ) * (L : ℝ) ^ 2 * (Msw + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hpt (d : ℕ) (hd : d ∈ D) : ‖w d * lowRect I J d L‖ ≤ (W * C) * ((1 : ℝ) / d.totient) := by
    let : NeZero d := ⟨by have := (mem_Icc.mp (hD hd)).1; omega⟩
    rw [norm_mul]
    have hlow := norm_lowRect_le I J d L Msw hM (hJ d hd) hSW
    exact (mul_le_mul (hW d hd) hlow (norm_nonneg _) hW0).trans_eq (by unfold C; ring)
  calc
    _ ≤ ∑ d ∈ D, (W * C) * ((1 : ℝ) / d.totient) :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = W * C * (∑ d ∈ D, (1 : ℝ) / d.totient) := by rw [mul_sum]
    _ ≤ W * C * (∑ d ∈ Icc 1 B, (1 : ℝ) / d.totient) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hD (by intros; positivity))
        (mul_nonneg hW0 hC)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (SwitchSqrt.sum_inv_totient_Icc_le B hB)
      (mul_nonneg hW0 hC)).trans_eq (by unfold C; ring)

end

end TwinSwitch.Disp

end PartDispLowSW

section PartDispSmall

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

def highRect (I J : Finset ℕ) (d L : ℕ) : ℂ :=
  (discPrimeRect I J d : ℂ) - lowRect I J d L

lemma highRect_eq (I J : Finset ℕ) (d L : ℕ) [NeZero d] (hd : Odd d) (hL : 1 ≤ L) :
    highRect I J d L = ∑ m ∈ J, charRow I d m (fun f => L < f) := by
  rw [highRect, discPrimeRect_eq_char I J hd, lowRect_eq, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold charRow
  rw [← mul_sub]
  congr 1
  simp only [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases hc : χ.conductor ≤ L
  · have hc' : ¬ L < χ.conductor := not_lt.mpr hc
    by_cases hχ : 1 < χ.conductor <;> simp [hc, hc', hχ]
  · have hc' : L < χ.conductor := lt_of_not_ge hc
    have hχ : 1 < χ.conductor := hL.trans_lt hc'
    simp [hc, hc', hχ]

def primitiveBilinear (I J : Finset ℕ) (f : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
    ‖∑ n ∈ I, χ (n : ZMod f)‖ * ‖∑ m ∈ J, χ (m : ZMod f)‖

lemma primitiveBilinear_nonneg (I J : Finset ℕ) (f : ℕ) :
    0 ≤ primitiveBilinear I J f := by
  unfold primitiveBilinear
  exact sum_nonneg fun _ _ => by positivity

theorem norm_highRect_le (I J : Finset ℕ) (d L : ℕ) [NeZero d]
    (hd : Odd d) (hL : 1 ≤ L)
    (hI : ∀ n ∈ I, Nat.Coprime n d) (hJ : ∀ m ∈ J, Nat.Coprime m d) :
    ‖highRect I J d L‖ ≤ (1 / (d.totient : ℝ)) *
      ∑ f ∈ d.divisors.filter (fun f => L < f), primitiveBilinear I J f := by
  rw [highRect_eq I J d L hd hL]
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => L < χ.conductor)
  let F (χ : DirichletCharacter ℂ d) := χ ((2 : ZMod d)⁻¹) *
    (∑ n ∈ I, χ (n : ZMod d)) * (∑ m ∈ J, χ (m : ZMod d))
  have hex : (∑ m ∈ J, charRow I d m (fun f => L < f)) =
      (1 / (d.totient : ℂ)) * ∑ χ ∈ S, F χ := by
    unfold charRow
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr ?_ ?_
    · ext χ
      simp [S]
    · intro χ _
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
  rw [hex, norm_mul, show ‖(1 : ℂ) / d.totient‖ = 1 / (d.totient : ℝ) by simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold S
  rw [sum_by_conductor (d := d) (L < ·) F]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  unfold primitiveBilinear
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  let ψ := induced f d χ
  have hfd := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
  have hψ (a : ℕ) (ha : Nat.Coprime a d) : ψ (a : ZMod d) = χ (a : ZMod f) := by
    dsimp [ψ, induced]
    rw [dite_eq_left hfd]
    exact changeLevel_apply_nat hfd χ ha
  have hi : ∑ n ∈ I, ψ (n : ZMod d) = ∑ n ∈ I, χ (n : ZMod f) :=
    sum_congr rfl fun n hn => hψ n (hI n hn)
  have hj : ∑ m ∈ J, ψ (m : ZMod d) = ∑ m ∈ J, χ (m : ZMod f) :=
    sum_congr rfl fun m hm => hψ m (hJ m hm)
  change ‖ψ ((2 : ZMod d)⁻¹) * (∑ n ∈ I, ψ (n : ZMod d)) * (∑ m ∈ J, ψ (m : ZMod d))‖ ≤ _
  rw [norm_mul, norm_mul, hi, hj]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
    (norm_nonneg _)

def conductorWeight (T : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) : ℝ :=
  ∑ d ∈ T.filter (fun d => f ∣ d), ‖w d‖ / (d.totient : ℝ)

lemma conductorWeight_nonneg (T : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) :
    0 ≤ conductorWeight T w f := by
  unfold conductorWeight
  exact sum_nonneg fun _ _ => by positivity

theorem norm_weighted_highRect_le (I J T : Finset ℕ) (w : ℕ → ℂ) (D L : ℕ) (hL : 1 ≤ L)
    (hT : T ⊆ (Icc 1 D).filter Odd)
    (hI : ∀ d ∈ T, ∀ n ∈ I, Nat.Coprime n d)
    (hJ : ∀ d ∈ T, ∀ m ∈ J, Nat.Coprime m d) :
    ‖∑ d ∈ T, w d * highRect I J d L‖ ≤
      ∑ f ∈ Ioc L D, conductorWeight T w f * primitiveBilinear I J f := by
  have hd (d : ℕ) (hdT : d ∈ T) : ‖w d * highRect I J d L‖ ≤
      (‖w d‖ / d.totient) *
        ∑ f ∈ Ioc L D, if f ∣ d then primitiveBilinear I J f else 0 := by
    obtain ⟨hdI, hodd⟩ := mem_filter.mp (hT hdT)
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
    let : NeZero d := ⟨by omega⟩
    have hs : (Ioc L D).filter (fun f => f ∣ d) = d.divisors.filter (fun f => L < f) := by
      ext f
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hfL, _⟩, hfd⟩
        exact ⟨⟨hfd, by omega⟩, hfL⟩
      · rintro ⟨⟨hfd, _⟩, hfL⟩
        exact ⟨⟨hfL, (Nat.le_of_dvd hd1 hfd).trans hdD⟩, hfd⟩
    rw [← sum_filter, hs, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_highRect_le I J d L hodd hL
      (hI d hdT) (hJ d hdT)) (norm_nonneg _)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hd).trans_eq ?_)
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter, conductorWeight, sum_mul]

/-- The character bilinear sum on two arbitrary subcollections of intervals. -/
theorem primitiveBilinear_large_sieve (I J : Finset ℕ) (a b c d F : ℕ)
    (hab : a ≤ b) (hcd : c ≤ d) (hI : I ⊆ Ioc a b) (hJ : J ⊆ Ioc c d) :
    ∑ f ∈ Icc 1 F, primitiveBilinear I J f ≤
      Real.sqrt ((Real.pi * ↑(b - a) + (F : ℝ) ^ 2) * I.card) *
        Real.sqrt ((Real.pi * ↑(d - c) + (F : ℝ) ^ 2) * J.card) := by
  let idx : Finset (Σ f : ℕ, DirichletCharacter ℂ f) :=
    (Icc 1 F).sigma (fun f => univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
  let u (x : Σ f : ℕ, DirichletCharacter ℂ f) :=
    ‖∑ n ∈ I, x.2 (n : ZMod x.1)‖
  let v (x : Σ f : ℕ, DirichletCharacter ℂ f) :=
    ‖∑ n ∈ J, x.2 (n : ZMod x.1)‖
  have hs : (∑ f ∈ Icc 1 F, primitiveBilinear I J f) = ∑ x ∈ idx, u x * v x := by
    rw [sum_sigma]
    rfl
  have hL (S : Finset ℕ) (x y : ℕ) (hxy : x ≤ y) (hS : S ⊆ Ioc x y) :
      (∑ j ∈ idx, ‖∑ n ∈ S, j.2 (n : ZMod j.1)‖ ^ 2) ≤
        (Real.pi * ↑(y - x) + (F : ℝ) ^ 2) * S.card := by
    let coeff (n : ℕ) : ℂ := if n ∈ S then 1 else 0
    have hin (f : ℕ) (χ : DirichletCharacter ℂ f) :
        (∑ n ∈ S, χ (n : ZMod f)) = ∑ n ∈ Ioc x y, coeff n * χ (n : ZMod f) := by
      calc
        _ = ∑ n ∈ (Ioc x y).filter (fun n => n ∈ S), χ (n : ZMod f) := by
          rw [filter_mem_eq_inter, inter_eq_right.mpr hS]
        _ = _ := by
          rw [sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases hn : n ∈ S <;> simp [coeff, hn]
    have hcoeff : ∑ n ∈ Ioc x y, ‖coeff n‖ ^ 2 = (S.card : ℝ) := by
      calc
        _ = ∑ n ∈ Ioc x y, if n ∈ S then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro n _
          by_cases hn : n ∈ S <;> simp [coeff, hn]
        _ = ∑ _n ∈ S, (1 : ℝ) := by rw [← sum_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr hS]
        _ = (S.card : ℝ) := by simp
    have h := SwitchSqrt.mult_large_sieve_Ioc F x y hxy coeff
    rw [hcoeff] at h
    rw [sum_sigma]
    simp_rw [hin, sum_filter]
    exact h
  rw [hs]
  have hCS : ∑ j ∈ idx, u j * v j ≤ Real.sqrt (∑ j ∈ idx, u j ^ 2) *
      Real.sqrt (∑ j ∈ idx, v j ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq idx u v)
  exact hCS.trans (mul_le_mul
    (Real.sqrt_le_sqrt (hL I a b hab hI)) (Real.sqrt_le_sqrt (hL J c d hcd hJ))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))


/-- Small-modulus branch with arbitrary modulus weights, expressed through their
mass on multiples of a primitive conductor. -/
theorem norm_weighted_highRect_dyadic_le
    (I J T : Finset ℕ) (w : ℕ → ℂ) (D L a b c d : ℕ) (U : ℕ → ℝ)
    (hL : 1 ≤ L) (hLD : L ≤ D)
    (hT : T ⊆ (Icc 1 D).filter Odd)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hI : I ⊆ Ioc a b) (hJ : J ⊆ Ioc c d)
    (hIunit : ∀ e ∈ T, ∀ n ∈ I, Nat.Coprime n e)
    (hJunit : ∀ e ∈ T, ∀ m ∈ J, Nat.Coprime m e)
    (hU : ∀ j, 0 ≤ U j)
    (hbound : ∀ j ∈ range (Nat.log 2 D + 1), ∀ f ∈ Ioc (2 ^ j * L) (2 * (2 ^ j * L)),
      conductorWeight T w f ≤ U j) :
    ‖∑ e ∈ T, w e * highRect I J e L‖ ≤
      ∑ j ∈ range (Nat.log 2 D + 1), U j *
        (Real.sqrt ((Real.pi * ↑(b - a) + ((2 * (2 ^ j * L) : ℕ) : ℝ) ^ 2) * I.card) *
          Real.sqrt ((Real.pi * ↑(d - c) + ((2 * (2 ^ j * L) : ℕ) : ℝ) ^ 2) * J.card)) := by
  let g (f : ℕ) := conductorWeight T w f * primitiveBilinear I J f
  have hg (f : ℕ) : 0 ≤ g f :=
    mul_nonneg (conductorWeight_nonneg T w f) (primitiveBilinear_nonneg I J f)
  apply (norm_weighted_highRect_le I J T w D L hL hT hIunit hJunit).trans
  apply (SwitchSqrt.sum_Ioc_le_dyadic L D hL hLD g hg).trans
  apply sum_le_sum
  intro j hj
  let F := 2 * (2 ^ j * L)
  have hsub : Ioc (2 ^ j * L) F ⊆ Icc 1 F := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_Ioc.mp hf
    exact mem_Icc.mpr ⟨by omega, hf2⟩
  calc
    _ ≤ ∑ f ∈ Ioc (2 ^ j * L) F, U j * primitiveBilinear I J f :=
      sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (hbound j hj f hf) (primitiveBilinear_nonneg I J f)
    _ ≤ ∑ f ∈ Icc 1 F, U j * primitiveBilinear I J f :=
      sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => mul_nonneg (hU _) (primitiveBilinear_nonneg I J f))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primitiveBilinear_large_sieve I J a b c d F hab hcd hI hJ) (hU j)

/-- Divisor-bounded modulus weights can be estimated by a submultiplicative
envelope and its harmonic sum. -/
theorem conductorWeight_le_submultiplicative (T : Finset ℕ) (w : ℕ → ℂ)
    (D f : ℕ) (ρ : ℕ → ℝ) (hf : 0 < f)
    (hT : T ⊆ Icc 1 D) (hρ : ∀ n, 0 ≤ ρ n)
    (hsub : ∀ a b, ρ (a * b) ≤ ρ a * ρ b)
    (hw : ∀ d ∈ T, ‖w d‖ ≤ ρ d) :
    conductorWeight T w f ≤ (ρ f / (f.totient : ℝ)) * ∑ m ∈ Icc 1 D, ρ m / (m.totient : ℝ) := by
  unfold conductorWeight
  calc
    _ ≤ ∑ d ∈ T.filter (fun d => f ∣ d), ρ d / (d.totient : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_right (hw d (mem_filter.mp hd).1) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ (Icc 1 D).filter (fun d => f ∣ d), ρ d / (d.totient : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_filter.mpr ⟨hT (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
      · intro d _ _
        exact div_nonneg (hρ _) (Nat.cast_nonneg _)
    _ = ∑ m ∈ Icc 1 (D / f), ρ (f * m) / ((f * m).totient : ℝ) := by
      symm
      refine sum_bij (fun m _ => f * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hf hm1,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hf).mp hmD⟩, dvd_mul_right f m⟩
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hf hab
      · intro d hd
        obtain ⟨hdI, ⟨m, rfl⟩⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
        have hm1 : 1 ≤ m := by
          by_contra hm
          have : m = 0 := by omega
          simp [this] at hd1
        have hmD : m ≤ D / f := (Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hdD)
        exact ⟨m, mem_Icc.mpr ⟨hm1, hmD⟩, rfl⟩
      · intros; rfl
    _ ≤ ∑ m ∈ Icc 1 (D / f), (ρ f / (f.totient : ℝ)) * (ρ m / (m.totient : ℝ)) := by
      apply sum_le_sum
      intro m hm
      have hm0 := (mem_Icc.mp hm).1
      have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
      have hφm : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm0
      have hs : (f.totient : ℝ) * m.totient ≤ (f * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative f m
      rw [div_mul_div_comm]
      exact (div_le_div_of_nonneg_right (hsub f m) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (hρ _) (hρ _)) (mul_pos hφf hφm) hs)
    _ ≤ ∑ m ∈ Icc 1 D, (ρ f / (f.totient : ℝ)) * (ρ m / (m.totient : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
        exact mem_Icc.mpr ⟨hm1, hmD.trans (Nat.div_le_self _ _)⟩
      · intro m _ _
        exact mul_nonneg (div_nonneg (hρ _) (Nat.cast_nonneg _)) (div_nonneg (hρ _) (Nat.cast_nonneg _))
    _ = _ := by rw [mul_sum]


/-- Uniformly bounded modulus weights give the usual inverse-conductor envelope. -/
theorem conductorWeight_le_uniform (T : Finset ℕ) (w : ℕ → ℂ) (D f : ℕ) (W : ℝ)
    (hD : 1 ≤ D) (hf : 0 < f) (hT : T ⊆ Icc 1 D)
    (hW : 0 ≤ W) (hw : ∀ d ∈ T, ‖w d‖ ≤ W) :
    conductorWeight T w f ≤
      W * ((2 * Real.log (D : ℝ) + 1) ^ 2 * (Real.log (D : ℝ) + 1)) / f := by
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  let ρ (_ : ℕ) : ℝ := 1
  let u (d : ℕ) : ℂ := (w d) / (W : ℂ)
  by_cases hWzero : W = 0
  · subst W
    have ht : ∀ d ∈ T, w d = 0 := by
      intro d hd
      exact norm_le_zero_iff.mp (hw d hd)
    unfold conductorWeight
    simp [show (∑ d ∈ T.filter (fun d => f ∣ d), ‖w d‖ / (d.totient : ℝ)) = 0 from
      sum_eq_zero fun d hd => by simp [ht d (mem_filter.mp hd).1]]
  have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hWzero)
  have huc (d : ℕ) (hd : d ∈ T) : ‖u d‖ ≤ ρ d := by
    unfold u ρ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW, div_le_one hWpos]
    exact hw _ hd
  have hu := conductorWeight_le_submultiplicative T u D f ρ hf hT
    (fun _ => zero_le_one) (fun _ _ => by unfold ρ; norm_num) huc
  have hweight : conductorWeight T w f = W * conductorWeight T u f := by
    unfold conductorWeight
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hW]
    field_simp
  rw [hweight]
  by_cases hfd : f ≤ D
  · have hφf : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
    have hfR : (0 : ℝ) < f := by exact_mod_cast hf
    have hphi := SwitchSqrt.div_totient_le_two_log_add_one f hf
    have hφf' : (f : ℝ) / f.totient ≤ 2 * Real.log (D : ℝ) + 1 := by
      refine hphi.trans ?_
      linarith [Real.log_le_log hfR (by exact_mod_cast hfd : (f : ℝ) ≤ D)]
    have hinv : (1 : ℝ) / f.totient ≤ (2 * Real.log (D : ℝ) + 1) / f := by
      rw [div_le_div_iff₀ hφf hfR]
      simpa only [one_mul] using (div_le_iff₀ hφf).mp hφf'
    refine (mul_le_mul_of_nonneg_left hu hW).trans ?_
    unfold ρ
    have hh := SwitchSqrt.sum_inv_totient_Icc_le D hD
    calc
      _ ≤ W * ((2 * Real.log (D : ℝ) + 1) / f *
          ((2 * Real.log (D : ℝ) + 1) * (Real.log (D : ℝ) + 1))) := by
        gcongr
      _ = _ := by ring
  · have hEmpty : T.filter (fun d => f ∣ d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdT, hdiv⟩ := mem_filter.mp hd
      exact hfd ((Nat.le_of_dvd (mem_Icc.mp (hT hdT)).1 hdiv).trans (mem_Icc.mp (hT hdT)).2)
    rw [conductorWeight, hEmpty, sum_empty, mul_zero]
    positivity

end

end TwinSwitch.Disp

end PartDispSmall
