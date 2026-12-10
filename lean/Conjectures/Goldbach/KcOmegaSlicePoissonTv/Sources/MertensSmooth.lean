import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmoothCoefficients
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmoothMertensB
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmoothBounds

-- Source: KcOmegaMertensSmooth.MertensInputs by aaronzhu-dev.
section
open Finset Real Filter
open scoped BigOperators Topology
noncomputable section

namespace KcSmooth

def primeSet (x : ℝ) : Finset ℕ := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
def oddDivisors (b : ℤ) : Finset ℕ := b.natAbs.primeFactors.filter (fun p => 2 < p)
def divisorReciprocal (b : ℤ) : ℝ := ∑ p ∈ oddDivisors b, 1/(p : ℝ)

lemma primeSet_mem {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primeSet x ↔ Nat.Prime p ∧ (p : ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    exact ⟨hpP, (Nat.le_floor_iff hx).1 (mem_Ioc.mp hpI).2⟩
  · rintro ⟨hp, hpx⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, (Nat.le_floor_iff hx).2 hpx⟩, hp⟩

lemma oddDivisors_subset {b : ℤ} (hb : b ≠ 0) {x : ℝ}
    (hbx : (b.natAbs : ℝ) ≤ x) : oddDivisors b ⊆ primeSet x := by
  intro p hp
  have hd := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1)
  have hx : 0 ≤ x := (Nat.cast_nonneg b.natAbs).trans hbx
  have hpa : (p : ℝ) ≤ b.natAbs := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd.2.1
  exact (primeSet_mem hx).2 ⟨hd.1, hpa.trans hbx⟩

def delta (p : ℕ) : ℝ := 1/((p : ℝ)+1) - 1/((p : ℝ)+2)

lemma delta_nonneg (p : ℕ) : 0 ≤ delta p := by
  unfold delta
  have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < p+1)
    (by linarith : (p : ℝ)+1 ≤ p+2)
  linarith

lemma delta_sum (N : ℕ) : ∑ p ∈ range N, delta p ≤ 1 := by
  have he : (∑ p ∈ range N, delta p) = 1 - 1/((N : ℝ)+1) := by
    calc
      _ = -(∑ p ∈ range N, (1/((p : ℝ)+2) - 1/((p : ℝ)+1))) := by
        simp only [delta, ← sum_neg_distrib, neg_sub]
      _ = _ := by
        have h := Finset.sum_range_sub (fun p : ℕ => (1/((p : ℝ)+1) : ℝ)) N
        simp only [Nat.cast_add, Nat.cast_one] at h
        rw [show (∑ p ∈ range N, (1/((p : ℝ)+2) - 1/((p : ℝ)+1))) =
          1/((N : ℝ)+1)-1 by simpa only [add_assoc, one_add_one_eq_two, Nat.cast_zero,
            zero_add, div_one] using h]
        ring
  rw [he]
  linarith [show 0 ≤ 1/((N : ℝ)+1) by positivity]

lemma prime_delta_sum (x : ℝ) : ∑ p ∈ primeSet x, delta p ≤ 1 := by
  apply le_trans _ (delta_sum (⌊x⌋₊+1))
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact mem_range.mpr (by omega)
  · intro p _ _
    exact delta_nonneg p

lemma oddDivisors_mem_iff {b : ℤ} (hb : b ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∈ oddDivisors b ↔ 2 < p ∧ (p : ℤ) ∣ b := by
  simp only [oddDivisors, mem_filter, Nat.mem_primeFactors]
  rw [Int.natCast_dvd]
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  tauto

lemma prime_tp_add_divisor_le (b : ℤ) (hb : b ≠ 0) {p : ℕ} (hp : p.Prime) :
    tp b p + (if p ∈ oddDivisors b then 1/(p : ℝ) else 0) ≤
      1/(p : ℝ) + 8*delta p := by
  have hpn : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hd0 := delta_nonneg p
  by_cases h2 : p = 2
  · subst p
    simp only [tp, if_pos rfl, oddDivisors_mem_iff hb hp, lt_self_iff_false,
      false_and, if_false, add_zero]
    split_ifs <;> norm_num [delta]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hpminus : 0 < (p : ℝ)-2 := by linarith
    have hlarge : 2 < p := by omega
    by_cases hdiv : (p : ℤ) ∣ b
    · have hmem : p ∈ oddDivisors b := (oddDivisors_mem_iff hb hp).2 ⟨hlarge, hdiv⟩
      simp only [tp, if_neg h2, not_true_eq_false, hdiv, and_false, if_false, if_pos hmem,
        zero_add]
      linarith
    · have hmem : p ∉ oddDivisors b := by
        rw [oddDivisors_mem_iff hb hp]
        tauto
      simp only [tp, if_neg h2, hlarge, hdiv, not_false_eq_true, and_self, if_true,
        if_neg hmem, add_zero]
      have he : ((p : ℝ)-1)/((p : ℝ)*((p : ℝ)-2)) =
          1/(p : ℝ) + 1/((p : ℝ)*((p : ℝ)-2)) := by
        field_simp [ne_of_gt hpn, ne_of_gt hpminus]
        ring
      rw [he]
      apply add_le_add_right
      have hdelta : 8*delta p = 8/(((p : ℝ)+1)*((p : ℝ)+2)) := by
        unfold delta
        field_simp
        ring
      rw [hdelta]
      apply (div_le_div_iff₀ (mul_pos hpn hpminus)
        (by positivity : 0 < ((p : ℝ)+1)*((p : ℝ)+2))).2
      nlinarith [mul_nonneg hpn.le (sub_nonneg.mpr hp3r)]

lemma prime_tp_le (b : ℤ) {p : ℕ} (hp : p.Prime) : tp b p ≤ 2/(p : ℝ) := by
  have hpn : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases h2 : p = 2
  · subst p
    simp only [tp, if_pos rfl]
    split_ifs <;> norm_num
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have hpminus : 0 < (p : ℝ)-2 := by linarith
    unfold tp
    rw [if_neg h2]
    split_ifs
    · apply (div_le_iff₀ (mul_pos hpn hpminus)).2
      have he : 2/(p : ℝ)*((p : ℝ)*((p : ℝ)-2)) = 2*((p : ℝ)-2) := by
        field_simp
      rw [he]
      linarith
    · positivity

lemma tp_sum_le_reciprocal (b : ℤ) (hb : b ≠ 0) (x : ℝ)
    (hbx : (b.natAbs : ℝ) ≤ x) :
    (∑ p ∈ primeSet x, tp b p) + divisorReciprocal b ≤
      Erdos12Proof.primeReciprocalSum x + 8 := by
  have hsub := oddDivisors_subset hb hbx
  have hf : (primeSet x).filter (fun p => p ∈ oddDivisors b) = oddDivisors b := by
    ext p
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hp => hsub hp)
  have hs : (∑ p ∈ primeSet x, if p ∈ oddDivisors b then (1/(p : ℝ)) else 0) =
      divisorReciprocal b := by rw [← sum_filter, hf]; rfl
  calc
    _ = ∑ p ∈ primeSet x, (tp b p + if p ∈ oddDivisors b then 1/(p : ℝ) else 0) := by
      rw [sum_add_distrib, hs]
    _ ≤ ∑ p ∈ primeSet x, (1/(p : ℝ)+8*delta p) :=
      sum_le_sum (fun p hp => prime_tp_add_divisor_le b hb (mem_filter.mp hp).2)
    _ = Erdos12Proof.primeReciprocalSum x + 8*(∑ p ∈ primeSet x, delta p) := by
      rw [sum_add_distrib, mul_sum]
      rfl
    _ ≤ _ := by linarith [prime_delta_sum x]

theorem tp_mertens_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ∀ b : ℤ, b ≠ 0 → (b.natAbs : ℝ) ≤ x →
      ∑ p ∈ primeSet x, tp b p ≤ Real.log (Real.log x)-divisorReciprocal b+C := by
  obtain ⟨c, hc, h⟩ := Erdos12Proof.prime_reciprocal_error_bound
  refine ⟨c+8, by linarith, ?_⟩
  intro x hx b hb hbx
  have hs := tp_sum_le_reciprocal b hb x hbx
  have hm := (abs_le.mp (h x hx)).2
  linarith

theorem tp_log_mertens_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ b : ℤ, ∑ p ∈ primeSet y, tp b p * Real.log (p : ℝ) ≤ C*Real.log y := by
  obtain ⟨c, hc, h⟩ := Erdos12Proof.prime_log_reciprocal_bound
  refine ⟨max 1 (2*c), le_max_left _ _, ?_⟩
  intro y hy b
  calc
    _ ≤ ∑ p ∈ primeSet y, (2/(p : ℝ))*Real.log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_right (prime_tp_le b (mem_filter.mp hp).2)
        (Real.log_natCast_nonneg p)
    _ = 2*Erdos12Proof.primeLogReciprocalSum y := by
      unfold Erdos12Proof.primeLogReciprocalSum primeSet
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ 2*(c*Real.log y) := mul_le_mul_of_nonneg_left (h y hy) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by linarith))

lemma primeFactors_log_le (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma divisor_reciprocal_split (b : ℤ) (hb : b ≠ 0) (Y : ℝ) (hY : 2 ≤ Y) :
    divisorReciprocal b ≤ Erdos12Proof.primeReciprocalSum Y +
      Real.log (b.natAbs : ℝ)/(Y*Real.log 2) := by
  have hY0 : 0 < Y := by linarith
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hd0 : 0 < Y*Real.log 2 := mul_pos hY0 hl2
  have hsmall : (∑ p ∈ oddDivisors b, if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) ≤
      Erdos12Proof.primeReciprocalSum Y := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpD, hpy⟩ := mem_filter.mp hp
      have hpP := Nat.prime_of_mem_primeFactors (mem_filter.mp hpD).1
      exact (primeSet_mem hY0.le).2 ⟨hpP, hpy⟩
    · intro p _ _
      positivity
  have hlogs : (∑ p ∈ oddDivisors b, Real.log (p : ℝ)) ≤ Real.log (b.natAbs : ℝ) := by
    apply le_trans _ (primeFactors_log_le b.natAbs (Int.natAbs_ne_zero.mpr hb))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg p)
  have hpwise (p : ℕ) (hp : p ∈ oddDivisors b) :
      1/(p : ℝ) ≤ (if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) +
        Real.log (p : ℝ)/(Y*Real.log 2) := by
    have hpP := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    by_cases hpy : (p : ℝ) ≤ Y
    · rw [if_pos hpy]
      have hn := div_nonneg (Real.log_natCast_nonneg p) hd0.le
      linarith
    · rw [if_neg hpy, zero_add]
      calc
        1/(p : ℝ) ≤ 1/Y := one_div_le_one_div_of_le hY0 (le_of_not_ge hpy)
        _ = Real.log 2/(Y*Real.log 2) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
          (Real.log_le_log (by norm_num) (by exact_mod_cast hpP.two_le)) hd0.le
  calc
    _ ≤ ∑ p ∈ oddDivisors b, ((if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) +
        Real.log (p : ℝ)/(Y*Real.log 2)) := sum_le_sum hpwise
    _ = (∑ p ∈ oddDivisors b, if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) +
        (∑ p ∈ oddDivisors b, Real.log (p : ℝ))/(Y*Real.log 2) := by
      rw [sum_add_distrib, sum_div]
    _ ≤ _ := add_le_add hsmall (div_le_div_of_nonneg_right hlogs hd0.le)

theorem m_uniform_lower : ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ b : ℤ, b ≠ 0 → (b.natAbs : ℝ) ≤ x →
      Real.log (Real.log x)/3 ≤ Real.log (Real.log x)-divisorReciprocal b := by
  obtain ⟨c, hc, hrec⟩ := Erdos12Proof.prime_reciprocal_error_bound
  let K : ℝ := c + Real.log 2 + 1/Real.log 2 + 1
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ 2 ≤ Real.log x ∧ 6*K ≤ Real.log (Real.log x) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (6*K))]
      with x hx hL hz
    exact ⟨hx, hL, hz⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨x0, ?_⟩
  intro x hx b hb hbx
  obtain ⟨hx2, hL, hz⟩ := hx0 x hx
  have hL0 : 0 < Real.log x := by linarith
  have hz0 : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hz
  have hlogb : Real.log (b.natAbs : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr hb) hbx
  have htail : Real.log (b.natAbs : ℝ)/(Real.log x*Real.log 2) ≤ 1/Real.log 2 := by
    apply (div_le_iff₀ (mul_pos hL0 hl2)).2
    have he : (1/Real.log 2)*(Real.log x*Real.log 2) = Real.log x := by field_simp
    rw [he]
    exact hlogb
  have hsplit := divisor_reciprocal_split b hb (Real.log x) hL
  have hmer := (abs_le.mp (hrec (Real.log x) hL)).2
  have hscaled := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (Real.log x)/2)
  rw [Real.log_div (ne_of_gt hz0) (by norm_num : (2 : ℝ) ≠ 0)] at hscaled
  dsimp [K] at hz
  linarith

end KcSmooth

end

-- Source: KcOmegaMertensSmooth by aaronzhu-dev.
section
open Finset Real Filter KcSmooth
open scoped BigOperators Topology
noncomputable section

theorem Conjectures.Goldbach.KcOmegaMertensSmooth : (by
  classical
  exact
    ∀ R : ℝ, 0 < R → ∃ K3 : ℝ, 1 ≤ K3 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}
      let Rp : ℝ := (R + (pR:ℝ)) / 2
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
        let varpi : ℕ := if Even b then 0 else 1
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
        let m : ℝ := L2 - sb
        let tp : ℕ → ℝ := fun p => if p = 2 then (if Odd b then 1/2 else 0) else if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)-2)) else 0
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
        let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
        let Mr : (ℕ → ℝ) → ℕ → Finset ℕ → ℝ := fun w rr S => ∑ d ∈ S, if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = rr then w d / (d:ℝ) else 0
        ∀ r' : ℕ, (r':ℝ) ≤ R * m →
        let r : ℕ := r' + varpi
        let T : ℝ := m^r' / (Nat.factorial r' : ℝ)
        let rng : Finset ℕ := Finset.range (Nat.floor ((3 * x)^(r:ℝ)) + 1)
        let D1 : Finset ℕ := rng.filter (fun e => ∀ p ∈ e.primeFactors, (p:ℝ) ≤ x)
        (Mr rfl r D1 ≤ K3 * T) ∧
        (∀ X1 u : ℝ, x^(1/2:ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u → u ≤ L^(1/2:ℝ) →
          let D2 : Finset ℕ := rng.filter (fun e => X1^(1 - 1/u) ≤ (e:ℝ) ∧ ∀ p ∈ e.primeFactors, (p:ℝ) ≤ X1^(1/u))
          Mr rfl r D2 ≤ K3 * Real.exp (-u) * T) ∧
        (∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ x ∧ ¬ ((p:ℤ) ∣ b)) → γ * (m + 2) ≤ ∑ p ∈ V, tp p →
          let D3 : Finset ℕ := rng.filter (fun e => (∀ p ∈ e.primeFactors, (p:ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e))
          Mr rfl r D3 ≤ K3 * Real.exp (-γ * (r':ℝ)) * T) ∧
        ((∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
          (Mr rfun r D1 ≤ K3 * T) ∧
          (∀ X1 u : ℝ, x^(1/2:ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u → u ≤ L^(1/2:ℝ) →
            let D2 : Finset ℕ := rng.filter (fun e => X1^(1 - 1/u) ≤ (e:ℝ) ∧ ∀ p ∈ e.primeFactors, (p:ℝ) ≤ X1^(1/u))
            Mr rfun r D2 ≤ K3 * Real.exp (-u) * T) ∧
          (∀ γ : ℝ, 0 < γ → γ ≤ 1 - R / Rp → ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ x ∧ ¬ ((p:ℤ) ∣ b)) → γ * (m + 2) ≤ ∑ p ∈ V, tp p →
            let D3 : Finset ℕ := rng.filter (fun e => (∀ p ∈ e.primeFactors, (p:ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e))
            Mr rfun r D3 ≤ K3 * Real.exp (-γ * (r':ℝ)) * T))) := by
  classical
  intro R hR
  let P : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
  have hP : Nat.Prime P ∧ R < (P : ℝ) := prime_next R
  let U : ℝ := (R+(P : ℝ))/2
  have hU : 0 < U := by dsimp [U]; linarith [hP.2]
  have hRU : R < U := by dsimp [U]; linarith [hP.2]
  have hUP : U < (P : ℝ) := by dsimp [U]; linarith [hP.2]
  obtain ⟨Θ, hΘ, hΘ1, hgap⟩ := rankin_gap U (P : ℝ) hU hUP
  obtain ⟨c1, hc1, hmass⟩ := tp_mertens_upper
  obtain ⟨c2, hc2, hlog⟩ := tp_log_mertens_upper
  obtain ⟨xm, hmlower⟩ := m_uniform_lower
  let C := max c1 c2
  have hC : 1 ≤ C := hc1.trans (le_max_left _ _)
  let K := max 1 (boundConst R U Θ (3*C))
  have hev : ∀ᶠ x : ℝ in atTop, 16 ≤ x ∧ xm ≤ x ∧
      1 ≤ Real.log (Real.log x) ∧
      (∀ p : ℕ, (P : ℝ) ≤ (p : ℝ) → ∀ a : ℝ, 0 ≤ a →
        a ≤ 2/Real.sqrt (Real.log x) → rankin a p ≤ Real.exp 1 →
          rankin a p*U ≤ Θ*(p : ℝ)) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop xm,
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_atTop.eventually hgap] with x hx hxm hz hg
    exact ⟨hx, hxm, hz, hg⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K, le_max_left _ _, x0, ?_⟩
  intro x hx
  dsimp only
  intro b hb hbx r' hr
  obtain ⟨hx16, hxm, hz, hg⟩ := hx0 x hx
  have hm : 0 < Real.log (Real.log x)-divisorReciprocal b := by
    have h := hmlower x hxm b hb hbx
    linarith
  let mk (flat : Bool)
      (hsmall : flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) : Setup :=
    { flat := flat, b := b, R := R, U := U, Θ := Θ, C := C,
      m := Real.log (Real.log x)-divisorReciprocal b, x := x, P := (P : ℝ),
      hb := hb, hR := hR, hU := hU, hRU := hRU, hΘ := hΘ, hΘ1 := hΘ1,
      hC := hC, hm := hm, hx := hx16,
      hsum := by
        have h := hmass x (by linarith) b hb hbx
        have he : primes x = primeSet x := rfl
        rw [he]
        exact h.trans (by dsimp [C]; linarith [le_max_left c1 c2]),
      hlog := by
        intro y hy
        have h := hlog y hy b
        have he : primes y = primeSet y := rfl
        rw [he]
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right c1 c2)
          (Real.log_nonneg (by linarith))),
      hmin := by
        intro hf p hp ht
        exact next_le_of_tp (hsmall hf) hp ht,
      hgap := hg }
  let rng := Finset.range (Nat.floor ((3*x)^((r'+vp b : ℕ) : ℝ))+1)
  let DT := mk true (by intro h; cases h)
  have hKT : DT.K ≤ K := by
    change boundConst R U Θ (3*C) ≤ max 1 (boundConst R U Θ (3*C))
    exact le_max_right _ _
  have ht := DT.all_bounds K hKT r' (by simpa [DT, mk, divisorReciprocal, oddDivisors] using hr) rng
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [DT, mk, rng, mr, weight, fwgt, rwgt, rho, vp, divisorReciprocal, oddDivisors] using ht.1
  · simpa [DT, mk, rng, mr, weight, fwgt, rwgt, rho, vp, divisorReciprocal, oddDivisors] using ht.2.1
  · simpa [DT, mk, rng, mr, weight, fwgt, rwgt, rho, tp, vp, divisorReciprocal, oddDivisors] using ht.2.2
  · intro hsmall
    let DF := mk false (fun _ => hsmall)
    have hKF : DF.K ≤ K := by
      change boundConst R U Θ (3*C) ≤ max 1 (boundConst R U Θ (3*C))
      exact le_max_right _ _
    have hf := DF.all_bounds K hKF r' (by simpa [DF, mk, divisorReciprocal, oddDivisors] using hr) rng
    simpa [DF, mk, rng, mr, weight, fwgt, rwgt, rho, tp, vp, U, P,
      divisorReciprocal, oddDivisors] using hf

end
