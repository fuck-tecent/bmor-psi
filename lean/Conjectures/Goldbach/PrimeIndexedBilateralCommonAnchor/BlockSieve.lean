import Mathlib

open MeasureTheory Finset
open scoped Classical

namespace BilateralAnchor

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The generating function of the number of local bad events in a block. -/
def blockFactor (μ : Measure Ω) (B : Finset ℕ) (A : ℕ → Set Ω) : Prop :=
  ∀ c : ℝ, (∫ w, ∏ p ∈ B, (1 + c * (if w ∈ A p then (1 : ℝ) else 0)) ∂μ) =
    ∏ p ∈ B, (1 + c * μ.real (A p))

/-- Intersection factorization on the subsets of a block suffices for
the entire generating function, with no restriction on the real parameter. -/
theorem block_factor [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset ℕ) (A : ℕ → Set Ω)
    (h : ∀ S ⊆ B, μ.real (⋂ p ∈ S, A p) = ∏ p ∈ S, μ.real (A p)) :
    blockFactor μ B A := by
  intro c
  have hprod (S : Finset ℕ) (w : Ω) :
      (∏ p ∈ S, (if w ∈ A p then (1 : ℝ) else 0)) =
        (⋂ p ∈ S, A p).indicator (1 : Ω → ℝ) w := by
    by_cases hw : w ∈ ⋂ p ∈ S, A p
    · rw [Set.indicator_of_mem hw]
      exact prod_eq_one fun p hp => ite_eq_left (Set.mem_iInter₂.mp hw p hp)
    · rw [Set.indicator_of_notMem hw]
      simp only [Set.mem_iInter, not_forall] at hw
      obtain ⟨p, hp, hnot⟩ := hw
      exact prod_eq_zero hp (ite_eq_right hnot)
  simp_rw [prod_one_add]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine sum_congr rfl fun S hS => ?_
  simp_rw [prod_mul_distrib, hprod]
  rw [integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet,
    h S (mem_powerset.mp hS)]

end BilateralAnchor

open Finset
open scoped Classical

namespace BilateralAnchor

noncomputable def E (k : ℕ) (D : Finset ℕ) : ℝ :=
  ∑ t ∈ range (k+1), (-1 : ℝ)^t * (D.card.choose t : ℝ)

theorem E_empty (k : ℕ) : E k ∅ = 1 := by
  unfold E
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ k))]
  · simp
  · intro t _ ht
    rw [card_empty, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ht)]
    simp

theorem E_choose (k : ℕ) (hk : Even k) (D : Finset ℕ) (hD : D ≠ ∅) :
    E k D = ((D.card - 1).choose k : ℝ) := by
  have he := Int.alternating_sum_range_choose_eq_choose (n := D.card - 1) (m := k)
  have hd : 0 < D.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hD)
  rw [Nat.sub_add_cancel hd, hk.neg_one_pow, one_mul] at he
  unfold E
  exact_mod_cast he

theorem E_lower (k : ℕ) (hk : Even k) (D : Finset ℕ) :
    (if D = ∅ then (1 : ℝ) else 0) ≤ E k D := by
  split
  next h => rw [h, E_empty]
  next h => rw [E_choose k hk D h]; positivity

theorem E_upper (k : ℕ) (hk : Even k) (D : Finset ℕ) :
    E k D ≤ (2 : ℝ)^D.card := by
  by_cases h : D = ∅
  · simp [h, E_empty]
  rw [E_choose k hk D h]
  exact_mod_cast (Nat.choose_le_two_pow (D.card - 1) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le D.card 1))

/-- The product of the even Bonferroni polynomials differs from the
empty-hit indicator only if the union of the hit sets has size at least k. -/
theorem block_tail {ι : Type*} [Fintype ι] (B : Finset ℕ) (D : ι → Finset ℕ)
    (hD : ∀ i, D i ⊆ B) (k : ℕ) (hk : Even k) :
    (∏ i, E k (D i)) ≤ (if ∀ i, D i = ∅ then (1 : ℝ) else 0) +
      (2 : ℝ)⁻¹ ^ k * ∏ p ∈ B,
        (1 + (4 : ℝ)^Fintype.card ι * (if ∃ i, p ∈ D i then 1 else 0)) := by
  let U := B.filter (fun p => ∃ i, p ∈ D i)
  let n := U.card * Fintype.card ι
  have hU (i : ι) : (D i).card ≤ U.card :=
    card_le_card fun p hp => mem_filter.mpr ⟨hD i hp, i, hp⟩
  have hweight : (4 : ℝ)^n ≤ ∏ p ∈ B,
      (1 + (4 : ℝ)^Fintype.card ι * (if ∃ i, p ∈ D i then 1 else 0)) := by
    calc
      _ = ∏ _p ∈ U, (4 : ℝ)^Fintype.card ι := by
        rw [prod_const, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := by
        unfold U
        rw [prod_filter]
        apply prod_le_prod₀
        · intro p _
          split <;> positivity
        · intro p _
          split <;> simp
  have hrem := mul_le_mul_of_nonneg_left hweight
    (show 0 ≤ (2 : ℝ)⁻¹ ^ k by positivity)
  have hzero : 0 ≤ (2 : ℝ)⁻¹ ^ k * 4^n := by positivity
  by_cases hall : ∀ i, D i = ∅
  · rw [ite_eq_left hall, show (∏ i, E k (D i)) = 1 by simp [hall, E_empty]]
    exact le_add_of_nonneg_right (hzero.trans hrem)
  rw [ite_eq_right hall, zero_add]
  obtain ⟨i, hi⟩ := not_forall.mp hall
  by_cases hsmall : (D i).card ≤ k
  · have hz : E k (D i) = 0 := by
      have hp : 0 < (D i).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hi)
      rw [E_choose k hk _ hi, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [prod_eq_zero (mem_univ i) hz]
    exact hzero.trans hrem
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hkn : k ≤ n := (le_of_not_ge hsmall).trans
    ((hU i).trans (Nat.le_mul_of_pos_right _ hι))
  refine le_trans ?_ hrem
  calc
    _ ≤ ∏ _i : ι, (2 : ℝ)^U.card := by
      refine prod_le_prod₀ (fun j _ => le_trans ?_ (E_lower k hk (D j))) ?_
      · split <;> norm_num
      · intro j _
        exact (E_upper k hk (D j)).trans (pow_le_pow_right₀ (by norm_num) (hU j))
    _ = (2 : ℝ)^n := by rw [prod_const, card_univ, ← pow_mul]
    _ ≤ _ := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add,
        show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- The first term of Legendre's formula already accounts for a power
of every prime simultaneously in the factorial. -/
private theorem block_factorial (n : ℕ) (B : Finset ℕ) (hb : ∀ p ∈ B, p.Prime) :
    ∏ p ∈ B, p ^ (n / p) ≤ n ^ n := by
  refine le_trans (Nat.le_of_dvd (Nat.factorial_pos n) ?_) (Nat.factorial_le_pow n)
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      (Nat.coprime_pow_primes _ _ (hb p hp) (hb q hq) hpq)
  · intro p hp
    apply (Nat.Prime.pow_dvd_factorial_iff (hb p hp)
      (show Nat.log p n < Nat.log p n + 2 by omega)).mpr
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa only [pow_one] using
      (single_le_sum (f := fun i : ℕ => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem)

private theorem block_log_sum (n : ℕ) (B : Finset ℕ) (hb : ∀ p ∈ B, p.Prime) :
    ∑ p ∈ B, ((n / p : ℕ) : ℝ) * Real.log p ≤ (n : ℝ) * Real.log n := by
  have hpos (p : ℕ) (hp : p ∈ B) : (0 : ℝ) < (p : ℝ)^(n/p) :=
    pow_pos (by exact_mod_cast (hb p hp).pos) _
  have hpow : ∏ p ∈ B, (p : ℝ) ^ (n / p) ≤ (n : ℝ)^n := by
    exact_mod_cast block_factorial n B hb
  have h := Real.log_le_log (prod_pos hpos) hpow
  rw [Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_pow] at h
  simpa only [Real.log_pow] using h

/-- A uniform prime harmonic bound on any subset of the block (y,y²]. -/
theorem block_mass (y : ℝ) (hy : 2 ≤ y) (B : Finset ℕ)
    (hB : ∀ p ∈ B, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y^2) :
    ∑ p ∈ B, 1 / (p : ℝ) ≤ 4 := by
  let n := ⌊y^2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hy' : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hln : Real.log (n : ℝ) ≤ 2 * Real.log y := by
    have h := Real.log_le_log hn' (Nat.floor_le (sq_nonneg y))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  apply le_of_mul_le_mul_left _ (mul_pos hn' hlog)
  calc
    _ = ∑ p ∈ B, ((n : ℝ) * Real.log y) * (1 / (p : ℝ)) := mul_sum _ _ _
    _ ≤ ∑ p ∈ B, 2 * (((n / p : ℕ) : ℝ) * Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hprime, hpy, hpy₂⟩ := hB p hp
      have hpn : p ≤ n := Nat.le_floor hpy₂
      have hdiv : n ≤ 2 * (n / p) * p := by
        have hq : 1 ≤ n / p := Nat.div_pos hpn hprime.pos
        nlinarith [Nat.mul_le_mul_left p hq, Nat.div_add_mod n p, Nat.mod_lt n hprime.pos]
      have hq : (n : ℝ) / p ≤ 2 * ((n / p : ℕ) : ℝ) :=
        (div_le_iff₀ (hy'.trans hpy)).mpr (by exact_mod_cast hdiv)
      calc
        _ = (n : ℝ) / p * Real.log y := by ring
        _ ≤ 2 * ((n / p : ℕ) : ℝ) * Real.log p :=
          mul_le_mul hq (Real.log_le_log hy' hpy.le) hlog.le (by positivity)
        _ = _ := mul_assoc _ _ _
    _ ≤ 2 * ((n : ℝ) * Real.log n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (block_log_sum n B (fun p hp => (hB p hp).1))
        (by norm_num)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hln hn'.le]

theorem block_prod_of_mass (B : Finset ℕ) (hB : ∀ p ∈ B, Nat.Prime p)
    {C : ℝ} (hc : ∑ p ∈ B, 1 / (p : ℝ) ≤ C) :
    ∏ p ∈ B, (p : ℝ) / (p - 1 : ℝ) ≤ Real.exp (2*C) := by
  calc
    _ ≤ ∏ p ∈ B, Real.exp (2 * (1 / (p : ℝ))) := by
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        have h : 2 ≤ (p : ℝ) := by exact_mod_cast (hB p hp).two_le
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        have h : 2 ≤ (p : ℝ) := by exact_mod_cast (hB p hp).two_le
        have he : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
          rw [div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1) (by linarith : 0 < (p : ℝ))]
          linarith
        calc
          _ = 1 / ((p : ℝ) - 1) + 1 := by
            rw [div_add_one (by linarith : (p : ℝ) - 1 ≠ 0)]
            ring
          _ ≤ 2 * (1 / (p : ℝ)) + 1 := by rw [mul_one_div]; exact add_le_add he le_rfl
          _ ≤ _ := Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem block_prod (y : ℝ) (hy : 2 ≤ y) (B : Finset ℕ)
    (hB : ∀ p ∈ B, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y^2) :
    ∏ p ∈ B, (p : ℝ) / (p - 1 : ℝ) ≤ Real.exp 8 := by
  have h := block_prod_of_mass B (fun p hp => (hB p hp).1) (block_mass y hy B hB)
  rw [show (2:ℝ)*4 = 8 by norm_num] at h
  exact h

theorem exists_block_mass : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → ∀ B : Finset ℕ,
    (∀ p ∈ B, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y^2) →
    (∑ p ∈ B, 1 / (p : ℝ) ≤ C) ∧
      (∏ p ∈ B, (p : ℝ) / (p - 1 : ℝ) ≤ Real.exp (2*C)) := by
  refine ⟨4, by norm_num, fun y hy B hB => ?_⟩
  have h := block_mass y hy B hB
  exact ⟨h, block_prod_of_mass B (fun p hp => (hB p hp).1) h⟩

end BilateralAnchor

open MeasureTheory Finset

namespace BilateralAnchor

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The error from inserting one event is the difference between the mass
of its intersection with the previous union and the product of their masses. -/
theorem block_avoidance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (hm : ∀ i, MeasurableSet (E i)) (x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : ∀ i, μ.real (E i) = x)
    (hp : ∀ i j, i ≠ j → μ.real (E i ∩ E j) ≤ x^2) (s : Finset ι) :
    |1 - μ.real (⋃ i ∈ s, E i) - (1-x)^s.card| ≤ (s.card : ℝ)^2 * x^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U := ⋃ j ∈ s, E j
    have hu : μ.real U ≤ (s.card : ℝ) * x := by
      simpa only [he, sum_const, nsmul_eq_mul] using
        (measureReal_biUnion_finset_le (μ := μ) s E)
    have hv : μ.real (E i ∩ U) ≤ (s.card : ℝ) * x^2 := by
      have hsub : E i ∩ U ⊆ ⋃ j ∈ s, E i ∩ E j := by
        intro w hw
        obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hw.2
        exact Set.mem_iUnion₂.mpr ⟨j, hj, hw.1, hwj⟩
      refine (measureReal_mono hsub (measure_ne_top μ _)).trans
        ((measureReal_biUnion_finset_le s (fun j => E i ∩ E j)).trans ?_)
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun j hj => hp i j (fun h => hi (h ▸ hj))
    have hdiff : |μ.real (E i ∩ U) - μ.real U * x| ≤ (s.card : ℝ) * x^2 := by
      have hux : μ.real U * x ≤ (s.card : ℝ) * x^2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hu hx
      rw [abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := μ) (s := E i ∩ U),
        mul_nonneg (show 0 ≤ μ.real U from measureReal_nonneg) hx]
    have hunion : (⋃ j ∈ insert i s, E j) = E i ∪ U := by
      ext w
      simp [U]
    have hmass := measureReal_union_add_inter' (μ := μ) (t := U) (hm i)
      (measure_ne_top μ _) (measure_ne_top μ _)
    rw [he] at hmass
    rw [hunion, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
    have heq : 1 - μ.real (E i ∪ U) - (1-x)^s.card * (1-x) =
        (1 - μ.real U - (1-x)^s.card) * (1-x) + (μ.real (E i ∩ U) - μ.real U * x) := by
      linarith only [hmass]
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add (b := (s.card : ℝ)^2 * x^2) ?_ hdiff).trans ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx1)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ih
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg x), sq_nonneg x]

/-- Uniform local Euler factor bound for at most twenty bad events. -/
theorem block_euler [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (hc : Fintype.card ι ≤ 20) (p : ℕ) (hp : 50 < p)
    (he : ∀ i, μ.real (E i) = 1 / (p : ℝ))
    (hij : ∀ i j, i ≠ j → μ.real (E i ∩ E j) ≤ 1 / (p : ℝ)^2) :
    |μ.real (⋃ i, E i)ᶜ * ((p : ℝ)/(p-1))^(Fintype.card ι) - 1| ≤ 1000 / (p : ℝ)^2 := by
  let m := Fintype.card ι
  have h50 : (50 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) := by linarith
  have h20 : (m : ℝ) ≤ 20 := by exact_mod_cast hc
  let x := 1 / (p : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := by unfold x; rw [div_le_iff₀ hpos]; linarith
  have hx2 : x^2 = 1 / (p : ℝ)^2 := by unfold x; rw [div_pow, one_pow]
  have hv := block_avoidance μ E hm x hx hx1 he
    (fun i j h => (hij i j h).trans_eq hx2.symm) univ
  simp only [mem_univ, Set.iUnion_true, card_univ] at hv
  have hl : 1/2 ≤ (1-x)^m := by
    have hmx : (m : ℝ)*x ≤ 1/2 := by
      unfold x
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      linarith
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -x) m
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) h
  have hpow : 0 < (1-x)^m := by linarith
  have heq : (p : ℝ)/(p-1) = (1-x)⁻¹ := by
    unfold x
    rw [show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p by field_simp, inv_div]
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hm), heq, inv_pow, ← div_eq_mul_inv,
    div_sub_one hpow.ne', abs_div, abs_of_pos hpow, div_le_iff₀ hpow]
  refine hv.trans ?_
  have hm2 : (m : ℝ)^2 ≤ 400 := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg m) h20 2).trans (by norm_num)
  rw [← show m = Fintype.card ι from rfl, hx2]
  calc
    _ ≤ 400 * (1 / (p : ℝ)^2) := mul_le_mul_of_nonneg_right hm2 (by positivity)
    _ ≤ 1000 / (p : ℝ)^2 * (1/2) := by
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end BilateralAnchor

open MeasureTheory Finset
open scoped Classical

namespace BilateralAnchor

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

noncomputable def blockHits (B : Finset ℕ) (A : ℕ → ι → Set Ω) (w : Ω) (i : ι) :=
  B.filter (fun p => w ∈ A p i)

omit [MeasurableSpace Ω] in
private theorem block_hitless (B : Finset ℕ) (A : ℕ → ι → Set Ω) (w : Ω) :
    (if ∀ i, blockHits B A w i = ∅ then (1:ℝ) else 0) =
      ∏ p ∈ B, (1 + (-1:ℝ) * (if w ∈ ⋃ i, A p i then (1:ℝ) else 0)) := by
  split
  next h =>
    symm
    apply prod_eq_one
    intro p hp
    have hw : w ∉ ⋃ i, A p i := by
      intro hw
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
      have ht : p ∈ blockHits B A w i := mem_filter.mpr ⟨hp,hi⟩
      rw [h i] at ht
      exact notMem_empty _ ht
    simp [hw]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨p,hp⟩ := hi
    have hp' := mem_filter.mp hp
    have hw : w ∈ ⋃ i, A p i := Set.mem_iUnion.mpr ⟨i,hp'.2⟩
    exact (prod_eq_zero hp'.1 (by simp [hw])).symm

theorem block_mean [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset ℕ)
    (A : ℕ → ι → Set Ω) (k : ℕ) (hk : Even k)
    (hind : blockFactor μ B (fun p => ⋃ i, A p i)) :
    (∫ w, ∏ i, E k (blockHits B A w i) ∂μ) ≤
    (∏ p ∈ B, μ.real (⋃ i, A p i)ᶜ) + (2:ℝ)⁻¹ ^ k *
      ∏ p ∈ B, (1 + (4:ℝ)^Fintype.card ι * μ.real (⋃ i, A p i)) := by
  let Z (c : ℝ) (w : Ω) :=
    ∏ p ∈ B, (1 + c * (if w ∈ ⋃ i, A p i then (1:ℝ) else 0))
  have h (w : Ω) : (∏ i, E k (blockHits B A w i)) ≤
      Z (-1) w + (2:ℝ)⁻¹ ^ k * Z (4^Fintype.card ι) w := by
    have he := block_tail B (blockHits B A w) (fun i => filter_subset _ _) k hk
    rw [block_hitless] at he
    refine he.trans_eq (congrArg (_ + ·) (congrArg (_ * ·) ?_))
    apply prod_congr rfl
    intro p hp
    simp only [blockHits,mem_filter,hp,true_and,Set.mem_iUnion]
  have hf (c : ℝ) : Integrable (Z c) μ := Integrable.of_finite
  apply le_trans (integral_mono (Integrable.of_finite)
    ((hf (-1)).add ((hf _).const_mul ((2:ℝ)⁻¹ ^ k))) h)
  simp only [Pi.add_apply]
  rw [integral_add (hf _) ((hf _).const_mul _),integral_const_mul]
  unfold Z
  rw [hind (-1),hind (4^Fintype.card ι)]
  refine le_of_eq (congrArg (· + _) ?_)
  apply prod_congr rfl
  intro p _
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  ring

end BilateralAnchor

open MeasureTheory Finset
open scoped Classical
namespace BilateralAnchor

noncomputable def blockSieveError (m : ℕ) : ℝ :=
  (Real.exp 8)^m * Real.exp ((4:ℝ)^m * m * 4)

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype Ω]
  [MeasurableSingletonClass Ω] [Fintype ι]

/-- Uniform normalized upper bound for a block. The exceptional term is
summable when the truncation order increases linearly with the block index. -/
theorem block_uniform (μ : Measure Ω) [IsProbabilityMeasure μ] (y : ℝ) (hy : 50 ≤ y)
    (B : Finset ℕ) (hB : ∀ p ∈ B, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y^2)
    (A : ℕ → ι → Set Ω) (k : ℕ) (hk : Even k) (hm : Fintype.card ι ≤ 20)
    (h₁ : ∀ p ∈ B, ∀ i, μ.real (A p i) = 1/(p:ℝ))
    (h₂ : ∀ p ∈ B, ∀ i j, i ≠ j → μ.real (A p i ∩ A p j) ≤ 1/(p:ℝ)^2)
    (hind : blockFactor μ B (fun p => ⋃ i, A p i)) :
    (∫ w, ∏ i, E k (blockHits B A w i) ∂μ) *
      (∏ p ∈ B, (p:ℝ)/(p-1))^(Fintype.card ι) ≤
    Real.exp (∑ p ∈ B, (1000:ℝ)/(p:ℝ)^2) + (2:ℝ)⁻¹^k * blockSieveError (Fintype.card ι) := by
  let m := Fintype.card ι
  let Z (p : ℕ) := (p:ℝ)/(p-1)
  have hy' : 2 ≤ y := by linarith
  have hz (p : ℕ) (hp : p ∈ B) : 0 ≤ Z p :=
    div_nonneg (Nat.cast_nonneg p) (by linarith [(hB p hp).2.1])
  have hn : 0 ≤ (∏ p ∈ B, Z p)^m := pow_nonneg (prod_nonneg hz) _
  have hmain : (∏ p ∈ B, μ.real (⋃ i, A p i)ᶜ) * (∏ p ∈ B, Z p)^m ≤
      Real.exp (∑ p ∈ B, (1000:ℝ)/(p:ℝ)^2) := by
    rw [← prod_pow, ← prod_mul_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => mul_nonneg measureReal_nonneg (pow_nonneg (hz _ hp) _)) ?_
    intro p hp
    have h50 : 50 < p := by exact_mod_cast (show (50:ℝ) < p by linarith [(hB p hp).2.1])
    have h := block_euler μ (A p) (fun _ => (Set.toFinite _).measurableSet)
      hm p h50 (h₁ p hp) (h₂ p hp)
    exact (sub_le_iff_le_add.mp (abs_le.mp h).2).trans (Real.add_one_le_exp _)
  have hsum : ∑ p ∈ B, (4:ℝ)^m * μ.real (⋃ i, A p i) ≤ (4:ℝ)^m * m * 4 := by
    calc
      _ ≤ ∑ p ∈ B, (4:ℝ)^m * m * (1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (measureReal_iUnion_fintype_le (A p)).trans
        simp only [h₁ p hp,sum_const,card_univ,nsmul_eq_mul,m,le_refl]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (block_mass y hy' B hB) (by positivity)
  have he : (∏ p ∈ B, (1 + (4:ℝ)^m * μ.real (⋃ i, A p i))) ≤
      Real.exp ((4:ℝ)^m * m * 4) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hsum)
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one
      (mul_nonneg (by positivity) measureReal_nonneg)) ?_
    intro p _
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hu : (∏ p ∈ B, Z p)^m ≤ (Real.exp 8)^m :=
    pow_le_pow_left₀ (prod_nonneg hz) (block_prod y hy' B hB) _
  refine (mul_le_mul_of_nonneg_right (block_mean μ B A k hk hind) hn).trans ?_
  rw [add_mul,mul_assoc]
  apply add_le_add hmain
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold blockSieveError
  rw [mul_comm]
  exact mul_le_mul hu he (prod_nonneg fun p _ => add_nonneg zero_le_one (mul_nonneg (by positivity) measureReal_nonneg)) (by positivity)

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- The dyadic exponents used by all the truncation levels have bounded sum. -/
theorem block_exponent_sum (n : ℕ) :
    ∑ i ∈ range n, (2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i ≤ 8 := by
  have he : ∑ i ∈ range n, (2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i =
      8 - 4 * ((n : ℝ) + 2) * (1/2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem block_error_sum (n : ℕ) :
    0 ≤ ∑ i ∈ range n, ((2 : ℝ)⁻¹)^(2*(i+1)) ∧
    ∑ i ∈ range n, ((2 : ℝ)⁻¹)^(2*(i+1)) ≤ 1 := by
  refine ⟨sum_nonneg (fun i _ => by positivity), ?_⟩
  have he : ∑ i ∈ range n, ((2 : ℝ)⁻¹)^(2*(i+1)) =
      (1 - ((2 : ℝ)⁻¹)^(2*n)) / 3 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, show 2*(n+1) = 2*n+2 by omega, pow_add]
      ring
  rw [he]
  linarith [show 0 ≤ ((2 : ℝ)⁻¹)^(2*n) by positivity]

/-- Individual block size bounds combine with no dependence on the number of blocks. -/
theorem block_budget (n : ℕ) (R : ℝ) (hR : 1 ≤ R) (d : ℕ → ℕ)
    (hd : ∀ i < n, (d i : ℝ) ≤ (Real.rpow R ((1/2 : ℝ)^i))^(2*(i+1))) :
    ∏ i ∈ range n, (d i : ℝ) ≤ R^8 := by
  have hpos : 0 < R := by linarith
  calc
    _ ≤ ∏ i ∈ range n, R ^ ((2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i hi
      have he : (2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i =
          (1/2 : ℝ)^i * ((2*(i+1) : ℕ) : ℝ) := by push_cast; ring
      rw [he, Real.rpow_mul_natCast hpos.le]
      exact hd i (mem_range.mp hi)
    _ = R ^ (∑ i ∈ range n, (2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i) :=
      (Real.rpow_sum_of_pos hpos _ _).symm
    _ ≤ R ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (block_exponent_sum n)
    _ = R^8 := by norm_num

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem E_subsets (k : ℕ) (D : Finset ℕ) :
    E k D = ∑ d ∈ D.powerset.filter (fun d => d.card ≤ k), (-1 : ℝ)^d.card := by
  let A := D.powerset.filter (fun d => d.card ≤ k)
  have hm : ∀ d ∈ A, d.card ∈ range (k+1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hd).2)
  unfold E
  rw [← sum_fiberwise_of_maps_to' (g := Finset.card) hm (fun t => (-1 : ℝ)^t)]
  refine sum_congr rfl fun t ht => ?_
  have htk := Nat.le_of_lt_succ (mem_range.mp ht)
  have he : A.filter (fun d => d.card = t) = D.powersetCard t := by
    ext d
    simp only [A, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le htk⟩, h.2⟩⟩
  rw [he, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Truncated inclusion-exclusion over a finite prime block, written as a
short sum of divisibility indicators of squarefree products. -/
theorem block_expand (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) (k n : ℕ) :
    E k (B.filter fun p => p ∣ n) =
      ∑ d ∈ B.powerset.filter (fun d => d.card ≤ k),
        (-1 : ℝ)^d.card * (if (∏ p ∈ d, p) ∣ n then 1 else 0) := by
  rw [E_subsets]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun d _ => rfl
  ext d
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hd, hk⟩
    refine ⟨⟨hd.trans (filter_subset _ _), hk⟩, prod_primes_dvd n ?_ ?_⟩
    · exact fun p h => (hp p (mem_filter.mp (hd h)).1).prime
    · exact fun p h => (mem_filter.mp (hd h)).2
  · rintro ⟨⟨hd, hk⟩, hn⟩
    exact ⟨fun p h => mem_filter.mpr ⟨hd h, (dvd_prod_of_mem (fun x => x) h).trans hn⟩, hk⟩

theorem block_prod_inj (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) :
    Set.InjOn (fun d : Finset ℕ => ∏ p ∈ d, p) ↑B.powerset := by
  have h (d : Finset ℕ) (hd : d ∈ B.powerset) : (∏ p ∈ d, p).primeFactors = d :=
    Nat.primeFactors_prod fun p h => hp p (mem_powerset.mp hd h)
  intro d hd e he hde
  exact (h d hd).symm.trans ((congrArg Nat.primeFactors hde).trans (h e he))

theorem block_prod_bound (B : Finset ℕ) (k : ℕ) (X : ℝ)
    (hX : 1 ≤ X) (hb : ∀ p ∈ B, (p : ℝ) ≤ X) (d : Finset ℕ)
    (hd : d ∈ B.powerset.filter (fun d => d.card ≤ k)) :
    ((∏ p ∈ d, p : ℕ) : ℝ) ≤ X^k := by
  obtain ⟨hs, hk⟩ := mem_filter.mp hd
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _p ∈ d, X := prod_le_prod₀ (fun _ _ => by positivity)
      (fun p h => hb p (mem_powerset.mp hs h))
    _ = X^d.card := prod_const _
    _ ≤ X^k := pow_le_pow_right₀ hX hk

theorem block_count (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) (k : ℕ) (X : ℝ)
    (hX : 1 ≤ X) (hb : ∀ p ∈ B, (p : ℝ) ≤ X) :
    ((B.powerset.filter (fun d => d.card ≤ k)).card : ℝ) ≤ X^k := by
  have hc : (B.powerset.filter (fun d => d.card ≤ k)).card ≤ (Icc 1 ⌊X^k⌋₊).card := by
    apply card_le_card_of_injOn (fun d : Finset ℕ => ∏ p ∈ d, p)
    · intro d hd
      refine mem_Icc.mpr ⟨?_, Nat.le_floor (block_prod_bound B k X hX hb d hd)⟩
      change 0 < ∏ p ∈ d, p
      exact prod_pos fun p h => (hp p (mem_powerset.mp (mem_filter.mp hd).1 h)).pos
    · exact (block_prod_inj B hp).mono (fun _ h => (mem_filter.mp h).1)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (pow_nonneg (zero_le_one.trans hX) k))

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- Summable block errors can be absorbed into a single exponential,
independently of the number of blocks. -/
theorem block_product (m n : ℕ) (A e : ℕ → ℝ) (C : ℝ)
    (ha : ∀ i < n, 0 ≤ e i ∧ 0 ≤ A i ∧
      A i ≤ Real.exp (e i) + ((2 : ℝ)⁻¹)^(2*(i+1)) * blockSieveError m)
    (hc : ∑ i ∈ range n, e i ≤ C) :
    ∏ i ∈ range n, A i ≤ Real.exp (C + blockSieveError m) := by
  have hm : 0 ≤ blockSieveError m := by unfold blockSieveError; positivity
  let r (i : ℕ) := ((2 : ℝ)⁻¹)^(2*(i+1)) * blockSieveError m
  have hs : ∑ i ∈ range n, (e i + r i) ≤ C + blockSieveError m := by
    unfold r
    rw [sum_add_distrib, ← sum_mul]
    exact add_le_add hc (mul_le_of_le_one_left hm (block_error_sum n).2)
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun i hi => (ha i (mem_range.mp hi)).2.1)
  intro i hi
  obtain ⟨he, _, ha'⟩ := ha i (mem_range.mp hi)
  have hr : 0 ≤ r i := mul_nonneg (by positivity) hm
  calc
    _ ≤ Real.exp (e i) + r i := ha'
    _ ≤ Real.exp (e i) + Real.exp (e i) * r i :=
      by exact add_le_add le_rfl (le_mul_of_one_le_left hr (Real.one_le_exp he))
    _ = Real.exp (e i) * (r i + 1) := by ring
    _ ≤ Real.exp (e i) * Real.exp (r i) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

private theorem block_inverse_square (S : Finset ℕ) (hS : ∀ p ∈ S, 50 < p) :
    (∑ p ∈ S, (1000 : ℝ) / (p : ℝ)^2) ≤ 20 := by
  let N := 51 + S.sup id
  have hN : 51 ≤ N := Nat.le_add_right _ _
  have hs : S ⊆ Ico 51 N := by
    intro p hp
    have hi : p ≤ S.sup id := le_sup (f := id) hp
    have hl := hS p hp
    unfold N
    rw [mem_Ico]
    omega
  let f (p : ℕ) := (1000 : ℝ) / ((p : ℝ) - 1)
  have hf : 0 ≤ f N := by
    have hn : 51 ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by norm_num) (by linarith)
  calc
    _ ≤ ∑ p ∈ Ico 51 N, (1000 : ℝ) / (p : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico 51 N, (f p - f (p+1)) := by
      refine sum_le_sum fun p hp => ?_
      have hp' : 51 ≤ (p : ℝ) := by exact_mod_cast (mem_Ico.mp hp).1
      have h : 0 < (p : ℝ) - 1 := by linarith
      have h' : 0 < (p : ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f 51 - f N := by
      rw [sum_Ico_eq_sub _ hN, sum_range_sub', sum_range_sub']
      ring
    _ ≤ f 51 := sub_le_self _ hf
    _ = _ := by norm_num [f]

theorem block_product_sum (n : ℕ) (B : ℕ → Finset ℕ)
    (hd : Set.PairwiseDisjoint (↑(range n) : Set ℕ) B)
    (hb : ∀ i < n, ∀ p ∈ B i, 50 < p) :
    (∑ i ∈ range n, ∑ p ∈ B i, (1000 : ℝ) / (p : ℝ)^2) ≤ 20 := by
  rw [← sum_biUnion hd]
  apply block_inverse_square
  intro p hp
  obtain ⟨i, hi, hip⟩ := mem_biUnion.mp hp
  exact hb i (mem_range.mp hi) p hip

theorem block_product_bound (m n : ℕ) (A : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (hd : Set.PairwiseDisjoint (↑(range n) : Set ℕ) B)
    (hb : ∀ i < n, ∀ p ∈ B i, 50 < p)
    (ha : ∀ i < n, 0 ≤ A i ∧
      A i ≤ Real.exp (∑ p ∈ B i, (1000 : ℝ) / (p : ℝ)^2) +
        ((2 : ℝ)⁻¹)^(2*(i+1)) * blockSieveError m) :
    ∏ i ∈ range n, A i ≤ Real.exp (20 + blockSieveError m) :=
  block_product m n A _ 20
    (fun i hi => ⟨sum_nonneg fun _ _ => by positivity, ha i hi⟩)
    (block_product_sum n B hd hb)

end BilateralAnchor
