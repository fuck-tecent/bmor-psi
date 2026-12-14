import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitControl
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitHead
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasNodes

/- AliasRestrictBudget -/
section

/-!
An antitone Fourier weight with a bonus on periods at most 38.
All bounds in this module have finite-set hypotheses so they can be
applied independently of how the two tail tables are certified.
-/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix

def restrictBudget (q : ℕ) : ℝ :=
  tailLambda q + if q < 16384 ∧ tailOrder q ≤ 38 then 2 else 0

theorem restrictBudget_pos (q : ℕ) : 0 < restrictBudget q := by
  unfold restrictBudget
  exact add_pos_of_pos_of_nonneg (tailLambda_pos q) (by split <;> norm_num)

private theorem tailLambda_le_one (q : ℕ) : tailLambda q ≤ 1 := by
  unfold tailLambda
  split
  · exact le_rfl
  · rename_i h
    have hp : (0:ℝ) < tailOrder q := by exact_mod_cast (show 0 < tailOrder q by omega)
    have hle : (150000:ℝ) ≤ tailOrder q := by exact_mod_cast (show 150000 ≤ tailOrder q by omega)
    have hpow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 150000 / tailOrder q)
      ((div_le_one hp).mpr hle) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [Real.one_rpow] at hpow
    linarith

private theorem lambda_anti {d q : ℕ} (ht : tailOrder d ≤ tailOrder q) :
    tailLambda q ≤ tailLambda d := by
  by_cases h : tailOrder d ≤ 150000
  · exact (tailLambda_le_one q).trans_eq (by rw [tailLambda,ite_eq_left h])
  · have hq : ¬tailOrder q ≤ 150000 := by omega
    rw [tailLambda,tailLambda,ite_eq_right h,ite_eq_right hq]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by
      exact_mod_cast (show 0 < tailOrder d by omega)) (Nat.cast_le.mpr ht)

theorem restrictBudget_anti {d q : ℕ} (ho : Odd q) (hd : d ∣ q) :
    restrictBudget q ≤ restrictBudget d := by
  have ht := Nat.le_of_dvd (tailOrder_pos ho) (tailOrder_dvd hd)
  refine add_le_add (lambda_anti ht) ?_
  have hle := Nat.le_of_dvd ho.pos hd
  split_ifs <;> norm_num
  omega

private theorem small_budget {q : ℕ} (hq : Odd q) (hs : q < 16384) :
    restrictBudget q = if orderOf (2 : ZMod q) ≤ 38 then 3 else 1 := by
  let : NeZero q := ⟨hq.pos.ne'⟩
  have hq' : tailOrder q ≤ q := by
    simpa only [tailOrder,ZMod.card] using (orderOf_le_card_univ (x := (2:ZMod q)))
  have h : tailOrder q ≤ 150000 := by omega
  rw [restrictBudget,tailLambda,ite_eq_left h]
  simp only [hs,true_and,tailOrder]
  split_ifs <;> norm_num

private theorem bonus_le (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    (∑ q ∈ S.filter (fun q => q < 16384 ∧ tailOrder q ≤ 38),
      1 / (q.totient:ℝ)) ≤ 3.46 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    AliasPack.head_harmonic_split
  intro q hq
  obtain ⟨hq,hs,ht⟩ := mem_filter.mp hq
  obtain ⟨ho,hsq⟩ := hS q hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.pos,by omega⟩,hsq,ho⟩,ht⟩

theorem restrictBudget_harmonic (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (h : (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) ≤ 23) :
    (∑ q ∈ S, restrictBudget q / (q.totient:ℝ)) ≤ 29.92 := by
  have he : (∑ q ∈ S, restrictBudget q / (q.totient:ℝ)) =
      (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) +
      2 * (∑ q ∈ S.filter (fun q => q < 16384 ∧ tailOrder q ≤ 38),
        1 / (q.totient:ℝ)) := by
    rw [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [restrictBudget,add_div]
    split <;> ring
  linarith only [he,h,bonus_le S hS]

private theorem small_moment (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hz : ∀ q ∈ S, ¬q ∣ 255*7*31*127) (hs : ∀ q ∈ S, q < 16384) :
    (∑ q ∈ S, AliasPack.g q / restrictBudget q) ≤ 0.000935 := by
  calc
    _ = ∑ q ∈ S, AliasPack.g q / (if orderOf (2 : ZMod q) ≤ 38 then 3 else 1) :=
      sum_congr rfl fun q hq => by rw [small_budget (hS q hq).1 (hs q hq)]
    _ ≤ _ := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) AliasPack.head_moment_split
      · intro q hq
        obtain ⟨ho,hsq⟩ := hS q hq
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.pos,
          Nat.le_of_lt_succ (hs q hq)⟩,hsq,ho⟩,hz q hq⟩
      · exact fun q _ _ => div_nonneg (AliasPack.g_nonneg q) (by split <;> norm_num)

theorem restrictBudget_moment
    (h : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 16384 ≤ q) →
      (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.001135)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hz : ∀ q ∈ S, ¬q ∣ 255*7*31*127) :
    (∑ q ∈ S, AliasPack.g q / restrictBudget q) ≤ 0.00207 := by
  rw [← sum_filter_add_sum_filter_not _ (fun q => q < 16384)]
  have h1 := small_moment (S.filter (fun q => q < 16384))
    (fun q hq => hS q (mem_filter.mp hq).1)
    (fun q hq => hz q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)
  have h2 : (∑ q ∈ S.filter (fun q => ¬ q < 16384), AliasPack.g q / restrictBudget q)
      ≤ 0.001135 := by
    refine le_trans ?_ (h _ (fun q hq => hS q (mem_filter.mp hq).1)
      (fun q hq => Nat.le_of_not_gt (mem_filter.mp hq).2))
    refine sum_le_sum fun q hq => ?_
    simp only [restrictBudget,(mem_filter.mp hq).2,false_and,ite_false,add_zero,le_refl]
  linarith only [h1,h2]

end GBLin.Alias

end

end

/- AliasRestrictTransfer -/
section

/-! Transfer a finite weighted collection of unrestricted moment estimates to unit classes. -/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix

theorem weighted_restriction {Q : ℕ} (hs : Squarefree Q) (b : ℕ → ℝ)
    (hb : ∀ q ∈ Q.divisors, 0 < b q)
    (hdiv : ∀ d q, d ∣ q → q ∣ Q → b q ≤ b d)
    {ι : Type*} (I : Finset ι) (W : ι → ℝ) (hW : ∀ i ∈ I, 0 ≤ W i)
    (c : ι → ℕ → ℕ → ℂ) :
    (∑ i ∈ I, W i * ((∑ r ∈ openNumerators Q, ‖∑ q ∈ Q.divisors,
      ∑ a ∈ openNumerators q, c i q a * phase ((r:ℝ)*((a:ℝ)/q))‖^2) / (Q.totient:ℝ))) ≤
    (∑ q ∈ Q.divisors, b q / (q.totient:ℝ)) *
      ∑ q ∈ Q.divisors, (∑ i ∈ I, W i * ∑ a ∈ openNumerators q, ‖c i q a‖^2) / b q := by
  let H := ∑ q ∈ Q.divisors, b q / (q.totient:ℝ)
  let P (i : ι) (q : ℕ) := ∑ a ∈ openNumerators q, ‖c i q a‖^2
  calc
    _ ≤ ∑ i ∈ I, W i * (H * ∑ q ∈ Q.divisors, P i q / b q) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (restriction hs b hb hdiv (c i)) (hW i hi)
    _ = H * ∑ q ∈ Q.divisors, (∑ i ∈ I, W i * P i q) / b q := by
      simp only [mul_left_comm (W _) H,← mul_sum]
      congr 1
      simp only [mul_sum, sum_div, mul_div_assoc]
      rw [sum_comm]

private theorem sparse_cost {Q : ℕ} (ho : Odd Q) (hs : Squarefree Q)
    (h : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 16384 ≤ q) →
      (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.001135)
    (F : ℕ → ℝ)
    (hc : ∀ q ∈ Q.divisors, F q ≤
      if q ∣ 255*7*31*127 then 0 else 84/100 * AliasPack.g q) :
    (∑ q ∈ Q.divisors, F q / restrictBudget q) ≤ 84/100 * 0.00207 := by
  let S := Q.divisors.filter (fun q => ¬q ∣ 255*7*31*127)
  have hS : ∀ q ∈ S, Odd q ∧ Squarefree q := by
    intro q hq
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
    exact ⟨ho.of_dvd_nat hd,hs.squarefree_of_dvd hd⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (restrictBudget_moment h S hS (fun _ hq => (mem_filter.mp hq).2)) (by norm_num))
  unfold S
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun q hq => ?_
  apply le_trans (div_le_div_of_nonneg_right (hc q hq) (restrictBudget_pos q).le)
  by_cases hd : q ∣ 255*7*31*127
  · simp [hd]
  · simp [hd,mul_div_assoc]

theorem restriction_combined_of_tail
    (hH : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) ≤ 23)
    (hM : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 16384 ≤ q) →
      (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.001135)
    {Q : ℕ} (ho : Odd Q) (hs : Squarefree Q)
    {ι : Type*} (I : Finset ι) (W : ι → ℝ) (hW : ∀ i ∈ I, 0 ≤ W i)
    (c : ι → ℕ → ℕ → ℂ)
    (hc : ∀ q ∈ Q.divisors, (∑ i ∈ I, W i * ∑ a ∈ openNumerators q, ‖c i q a‖^2) ≤
      if q ∣ 255*7*31*127 then 0 else 84/100 * AliasPack.g q) :
    (∑ i ∈ I, W i * ((∑ r ∈ openNumerators Q, ‖∑ q ∈ Q.divisors,
      ∑ a ∈ openNumerators q, c i q a * phase ((r:ℝ)*((a:ℝ)/q))‖^2) / (Q.totient:ℝ))) ≤
      0.0521 := by
  have hQ : ∀ q ∈ Q.divisors, Odd q ∧ Squarefree q := by
    intro q hq
    have hd := Nat.dvd_of_mem_divisors hq
    exact ⟨ho.of_dvd_nat hd,hs.squarefree_of_dvd hd⟩
  have h0 : 0 ≤ ∑ q ∈ Q.divisors, restrictBudget q / (q.totient:ℝ) :=
    sum_nonneg fun q _ => div_nonneg (restrictBudget_pos q).le (Nat.cast_nonneg _)
  refine le_trans (weighted_restriction hs restrictBudget (fun q _ => restrictBudget_pos q)
    (fun _ _ hd hq => restrictBudget_anti (ho.of_dvd_nat hq) hd) I W hW c) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (sparse_cost ho hs hM _ hc) h0) ?_
  linarith only [restrictBudget_harmonic Q.divisors hQ (hH Q.divisors hQ)]

theorem restriction_sparse_of_tail
    (hH : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) ≤ 23)
    (hM : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 16384 ≤ q) →
      (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.001135)
    {Q : ℕ} (ho : Odd Q) (hs : Squarefree Q)
    {ι : Type*} (I : Finset ι) (W : ι → ℝ) (hW : ∀ i ∈ I, 0 ≤ W i)
    (c : ι → ℕ → ℕ → ℂ)
    (hz : ∀ i ∈ I, ∀ q ∈ Q.divisors, q ∣ 255*7*31*127 →
      ∀ a ∈ openNumerators q, c i q a = 0)
    (hc : ∀ q ∈ Q.divisors, ¬q ∣ 255*7*31*127 →
      (∑ i ∈ I, W i * ∑ a ∈ openNumerators q, ‖c i q a‖^2) ≤ 84/100 * AliasPack.g q) :
    (∑ i ∈ I, W i * ((∑ r ∈ openNumerators Q, ‖∑ q ∈ Q.divisors,
      ∑ a ∈ openNumerators q, c i q a * phase ((r:ℝ)*((a:ℝ)/q))‖^2) / (Q.totient:ℝ))) ≤
      0.0521 := by
  apply restriction_combined_of_tail hH hM ho hs I W hW c
  intro q hq
  split
  · rename_i hd
    refine le_of_eq (sum_eq_zero fun i hi => ?_)
    rw [sum_eq_zero (s := openNumerators q) (f := fun a => ‖c i q a‖^2) (fun a ha => by
      rw [hz i hi q hq hd a ha,norm_zero]; norm_num),mul_zero]
  · exact hc q hq (by assumption)

end GBLin.Alias

end

end

/- AliasTailBudgetRows -/
section

/-! Fourier coefficients after subtracting the small squarefree modulus.
The nine coordinates may have different finite label spaces. -/
noncomputable section
namespace GBLin.Alias.TailRows
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

def fullSum (Q r : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q, kernelCoeff q a r * f q a

def trimmed (f : ℕ → ℕ → ℂ) (q a : ℕ) : ℂ :=
  if q ∣ 255*7*31*127 then 0
  else ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * f q a

theorem trimmed_sum {Q : ℕ} [NeZero Q] (hB : 255*7*31*127 ∣ Q)
    (f : ℕ → ℕ → ℂ) (r : ℕ) :
    (∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      trimmed f q a * phase ((r:ℝ)*((a:ℝ)/q))) =
      fullSum Q r f - fullSum (255*7*31*127) r f := by
  have hf : Q.divisors.filter (fun q => q ∣ 255*7*31*127) =
      (255*7*31*127:ℕ).divisors := by
    ext q
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, by norm_num⟩
    · exact fun h => ⟨⟨dvd_trans h.1 hB, NeZero.ne _⟩, h.1⟩
  unfold fullSum
  rw [← hf, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : q ∣ 255*7*31*127
  · simp [trimmed,h]
  · rw [ite_eq_right h,sub_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [trimmed,ite_eq_right h,kernelCoeff,mul_right_comm]

theorem trimmed_norm {q : ℕ} (hs : Squarefree q) (hb : ¬q ∣ 255*7*31*127)
    (f : ℕ → ℕ → ℂ) (a : ℕ) :
    ‖trimmed f q a‖^2 = ‖f q a‖^2 / (q.totient:ℝ)^2 := by
  have hmo : ‖(ArithmeticFunction.moebius q:ℂ)‖ = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
    simp
  rw [trimmed,ite_eq_right hb,norm_mul,norm_div,hmo,Complex.norm_natCast,mul_pow,div_pow,one_pow]
  ring

/-- A finite collection of labels for a single residual coordinate. -/
structure Row (Q : ℕ) (i : Fin 9) (U : ℕ → ℝ) where
  α : Type
  S : Finset α
  v : α → ℝ
  c : α → ℕ → ℕ → ℂ
  pos : ∀ x ∈ S, 0 ≤ v x
  vanish : ∀ x ∈ S, ∀ q ∈ Q.divisors, q ∣ 255*7*31*127 →
    ∀ a ∈ openNumerators q, c x q a = 0
  moment : ∀ q ∈ Q.divisors, ¬q ∣ 255*7*31*127 →
    (∑ x ∈ S, v x * ∑ a ∈ openNumerators q, ‖c x q a‖^2) =
    (∑ a ∈ openNumerators q, mixed (oddOrbitLimit q a) i) / (q.totient:ℝ)^2
  eval : ∀ r, U r ^ 2 = ∑ x ∈ S, v x * ‖∑ q ∈ Q.divisors,
    ∑ a ∈ openNumerators q, c x q a * phase ((r:ℝ)*((a:ℝ)/q))‖^2

theorem of_means {Q : ℕ} [NeZero Q] (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q)
    (i : Fin 9) (U : ℕ → ℝ) {α : Type} [Fintype α] (f : α → ℕ → ℕ → ℂ)
    (hc : ∀ q ∈ Q.divisors, ∀ a ∈ openNumerators q,
      (𝔼 x, ‖f x q a‖^2) = mixed (oddOrbitLimit q a) i)
    (he : ∀ r, U r ^ 2 = 𝔼 x, ‖fullSum Q r (f x) - fullSum (255*7*31*127) r (f x)‖^2) :
    Nonempty (Row Q i U) := by
  refine ⟨⟨α,univ,fun _ => (Fintype.card α : ℝ)⁻¹,fun x => trimmed (f x),
    fun _ _ => by positivity, ?_, ?_, ?_⟩⟩
  · intro x _ q _ hb a _
    simp [trimmed, hb]
  · intro q hq hb
    have hs' := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq)
    rw [← mul_sum, inv_mul_eq_div]
    simp only [trimmed_norm hs' hb]
    rw [sum_comm, sum_div, sum_div]
    refine sum_congr rfl fun a ha => ?_
    rw [← hc q hq a ha, Fintype.expect_eq_sum_div_card, ← sum_div, div_right_comm]
  · intro r
    rw [← mul_sum, inv_mul_eq_div, he r, Fintype.expect_eq_sum_div_card]
    simp only [trimmed_sum hB]

end GBLin.Alias.TailRows

end

end

/- AliasTailBudgetLabels -/
section

/-! The Gram identity supplies the seven label rows. The two scalar rows
are obtained by subtracting the same two moduli before squaring. -/
noncomputable section
namespace GBLin.Alias.TailRows
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

private theorem label_row {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q)
    (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q])
    (j A i : ℕ) (h : A ≤ j) (k : Fin 9)
    (hk : ∀ z, contraction z j A i = (mixed z k : ℂ)) :
    Nonempty (Row Q k (labelTail Q d j A i)) := by
  refine of_means hs hB k _ (fun (x : Fin i → Fin d) q a =>
    symbolK j A i (oddOrbitLimit q a) (fun t => orbitChar d q a t - oddOrbitLimit q a) x) ?_ ?_
  · intro q hq a _
    have hq' := Nat.dvd_of_mem_divisors hq
    apply Complex.ofReal_injective
    exact (symbolK_norm h i _ (orbitChar d q a)
      (orbitChar_mean (ho.of_dvd_nat hq') (h2.of_dvd hq') a)
      (orbitChar_square (ho.of_dvd_nat hq') (h2.of_dvd hq') a) (norm_orbitChar d q a)).trans (hk _)
  · intro r
    rw [labelTail, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    rfl

private theorem mix_zero {Q d : ℕ} [NeZero Q] [NeZero d]
    (ho : Odd Q) (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) (r : ℕ) :
    fullSum Q r (fun q a =>
      ((‖oddOrbitLimit q a‖^4 - 7/5 * ‖oddOrbitLimit q a‖^6 : ℝ) : ℂ)) =
      ((aliasD Q d 2 r - 7/5 * aliasD Q d 3 r : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_mul, aliasD_eq ho hs h2, aliasD_eq ho hs h2]
  unfold fullSum
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [Complex.ofReal_sub, Complex.ofReal_mul, mul_sub, mul_left_comm]

private theorem high_zero_row {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q)
    (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    Nonempty (Row Q 0 (fun r => aliasD (255*7*31*127) d 3 r - aliasD Q d 3 r)) := by
  refine of_means hs hB 0 _ (fun (_ : Unit) q a => ((‖oddOrbitLimit q a‖^(2*3) : ℝ):ℂ)) ?_ ?_
  · intro q _ a _
    rw [Fintype.expect_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change (‖oddOrbitLimit q a‖^(2*3))^2 = pairRe (oddOrbitLimit q a) 6 6
    rw [pairRe_diag, ← pow_mul]
  · intro r
    rw [Fintype.expect_const, fullSum, fullSum, ← aliasD_eq ho hs h2,
      ← aliasD_eq (ho.of_dvd_nat hB) (hs.squarefree_of_dvd hB) (h2.of_dvd hB),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring

private theorem low_zero_row {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q)
    (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    Nonempty (Row Q 6 (fun r => aliasD Q d 2 r - aliasD (255*7*31*127) d 2 r +
      7/5 * (aliasD (255*7*31*127) d 3 r - aliasD Q d 3 r))) := by
  refine of_means hs hB 6 _ (fun (_ : Unit) q a =>
    ((‖oddOrbitLimit q a‖^4 - 7/5 * ‖oddOrbitLimit q a‖^6 : ℝ) : ℂ)) ?_ ?_
  · intro q _ a _
    rw [Fintype.expect_const, Complex.norm_real, Real.norm_eq_abs, sq_abs, mixed_low_zero]
  · intro r
    rw [Fintype.expect_const, mix_zero ho hs h2,
      mix_zero (ho.of_dvd_nat hB) (hs.squarefree_of_dvd hB) (h2.of_dvd hB),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring

theorem all_rows {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q)
    (hs : Squarefree Q) (hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) (k : Fin 9) :
    Nonempty (Row Q k (fun r => residual Q d r k)) := by
  fin_cases k
  · exact high_zero_row ho hs hB h2
  · exact label_row ho hs hB h2 3 3 1 le_rfl 1 (fun z => contraction_high z (i:=1) (by decide))
  · exact label_row ho hs hB h2 3 3 2 le_rfl 2 (fun z => contraction_high z (i:=2) (by decide))
  · exact label_row ho hs hB h2 3 3 3 le_rfl 3 (fun z => contraction_high z (i:=3) (by decide))
  · exact label_row ho hs hB h2 3 3 4 le_rfl 4 (fun z => contraction_high z (i:=4) (by decide))
  · exact label_row ho hs hB h2 3 3 5 le_rfl 5 (fun z => contraction_high z (i:=5) (by decide))
  · exact low_zero_row ho hs hB h2
  · exact label_row ho hs hB h2 2 1 1 (by decide) 7
      (fun z => contraction_low z (i:=1) (by decide) (by decide))
  · exact label_row ho hs hB h2 2 1 2 (by decide) 8
      (fun z => contraction_low z (i:=2) (by decide) (by decide))

end GBLin.Alias.TailRows

end

end

/- AliasTailBudgetBridge -/
section

/-! Pool the nine weighted rows before applying the Fourier restriction bound. -/
noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix TailRows
open scoped BigOperators ComplexConjugate

theorem residual_budget_of_tail
    (hH : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) ≤ 23)
    (hM : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 16384 ≤ q) →
      (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.001135)
    {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (∑ r ∈ openNumerators Q, penalty (fun i => residual Q d r i ^ 2)) / (Q.totient:ℝ) ≤
      0.0521 := by
  let R (i : Fin 9) := Classical.choice (all_rows ho hs hB h2 i)
  let I := univ.sigma (fun i => (R i).S)
  let W (p : Σ i, (R i).α) := wt p.1 * (R p.1).v p.2
  let c (p : Σ i, (R i).α) := (R p.1).c p.2
  have hW : ∀ p ∈ I, 0 ≤ W p := fun p hp =>
    mul_nonneg (wt_pos _).le ((R p.1).pos p.2 (mem_sigma.mp hp).2)
  have hz : ∀ p ∈ I, ∀ q ∈ Q.divisors, q ∣ 255*7*31*127 →
      ∀ a ∈ openNumerators q, c p q a = 0 :=
    fun p hp => (R p.1).vanish p.2 (mem_sigma.mp hp).2
  have hc : ∀ q ∈ Q.divisors, ¬q ∣ 255*7*31*127 →
      (∑ p ∈ I, W p * ∑ a ∈ openNumerators q, ‖c p q a‖^2) ≤ 84/100 * AliasPack.g q := by
    intro q hq hb
    refine le_trans (le_of_eq ?_) (moment_budget_wt q)
    rw [show I = univ.sigma (fun i => (R i).S) from rfl, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [W,c]
    rw [← (R i).moment q hq hb, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hr (r : ℕ) :
      penalty (fun i => residual Q d r i ^ 2) = ∑ p ∈ I, W p * ‖∑ q ∈ Q.divisors,
        ∑ a ∈ openNumerators q, c p q a * phase ((r:ℝ)*((a:ℝ)/q))‖^2 := by
    rw [penalty_eq, show I = univ.sigma (fun i => (R i).S) from rfl, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [W,c]
    rw [(R i).eval r, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  refine le_trans (le_of_eq ?_) (restriction_sparse_of_tail hH hM ho hs I W hW c hz hc)
  simp_rw [hr]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, mul_div_assoc]

end GBLin.Alias

end

end

/- AliasDMeanCore -/
section

/-! Average the kernel on the units of a squarefree modulus.
The Ramanujan sum evaluation is GoldbachLiLiuCanonicalPrefix.reducedTwist_squarefree
from Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix

private theorem alias_twist {q v a : ℕ} (hs : Squarefree (q*v)) (ha : a.Coprime q) :
    (∑ r ∈ openNumerators (q*v), phase ((r:ℝ)*((a:ℝ)/q))) =
      (ArithmeticFunction.moebius q:ℂ) * (v.totient:ℂ) := by
  obtain ⟨hc,hq,hv⟩ := Nat.squarefree_mul_iff.mp hs
  have hq0 := Nat.pos_of_ne_zero hq.ne_zero
  have hv0 := Nat.pos_of_ne_zero hv.ne_zero
  have ht : (∑ r ∈ openNumerators (q*v), phase ((r:ℝ)*((a:ℝ)/q))) =
      reducedTwist (q*v) ((a*v:ℕ):ℤ) := by
    unfold reducedTwist
    refine sum_congr rfl fun r _ => ?_
    have he : ((r:ℝ)*((a:ℝ)/q)) = (((a*v:ℕ):ℤ):ℝ)*((r:ℝ)/(q*v:ℕ)) := by
      push_cast
      field_simp
    rw [he]
    rfl
  rw [ht, reducedTwist_squarefree hs, Int.natAbs_natCast,
    Nat.primeFactors_mul hq.ne_zero hv.ne_zero, prod_union hc.disjoint_primeFactors]
  congr 1
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hq,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq.ne_zero).mpr hq,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Int.cast_pow, Int.cast_neg,
      Int.cast_one, ← prod_const]
    refine prod_congr rfl fun p hp => ?_
    have hnd : ¬p ∣ a*v := by
      intro hp'
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,
        hp',Nat.dvd_of_mem_primeFactors hp⟩ (ha.mul_left hc.symm)
    rw [ite_eq_right hnd, zero_sub]
  · have he := Nat.totient_mul_prod_primeFactors v
    rw [Nat.prod_primeFactors_of_squarefree hv, mul_comm] at he
    rw [Nat.eq_of_mul_eq_mul_left hv0 he, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [ite_eq_left ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left v a)),
      Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

theorem kernelCoeff_mean {Q q a : ℕ} (hs : Squarefree Q) (hq : q ∣ Q)
    (ha : a ∈ openNumerators q) :
    (∑ r ∈ openNumerators Q, kernelCoeff q a r) / (Q.totient:ℂ) = 1 / (q.totient:ℂ)^2 := by
  obtain ⟨v,rfl⟩ := hq
  obtain ⟨hc,hq,hv⟩ := Nat.squarefree_mul_iff.mp hs
  have hv0 : (v.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  have hμ : (ArithmeticFunction.moebius q:ℂ)^2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
  unfold kernelCoeff
  rw [← mul_sum, alias_twist hs (mem_filter.mp ha).2, Nat.totient_mul hc, Nat.cast_mul,
    div_mul_eq_mul_div, ← mul_assoc, ← sq, hμ, one_mul, div_div, ← mul_assoc, ← sq]
  simpa only [one_mul] using mul_div_mul_right (1:ℂ) ((q.totient:ℂ)^2) hv0

theorem aliasD_mean_eq {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (j : ℕ) :
    (∑ r ∈ openNumerators Q, aliasD Q d j r) / (Q.totient:ℝ) =
      ∑ q ∈ Q.divisors, tailMoment q j := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, aliasD_eq ho hs h2]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm, sum_div, tailMoment, AliasPack.prim, sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_mul, mul_div_right_comm, kernelCoeff_mean hs (Nat.dvd_of_mem_divisors hq) ha,
    Complex.ofReal_div, one_div, inv_mul_eq_div]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]

theorem aliasD_mean_of_first
    (hfirst : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∑ q ∈ S, tailMoment q 1) ≤ 1.27915)
    {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (∑ r ∈ openNumerators Q, aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606 := by
  let S := Q.divisors ∪ oddSquarefreeDenominators 16383
  have hS (q : ℕ) (hq : q ∈ S) : Odd q ∧ Squarefree q := by
    rcases mem_union.mp hq with h|h
    · have hd := Nat.dvd_of_mem_divisors h
      exact ⟨Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right hd),
        hs.squarefree_of_dvd hd⟩
    exact (mem_filter.mp h).2.symm
  have hgap : 0.26309 ≤ ∑ q ∈ S, (tailMoment q 1 - tailMoment q 3) := by
    simp only [tailMoment, ← sub_div]
    exact AliasPack.head_saving.trans (sum_le_sum_of_subset_of_nonneg subset_union_right
      (fun q _ _ => div_nonneg (AliasPack.prim_gap_nonneg q) (sq_nonneg _)))
  rw [sum_sub_distrib] at hgap
  rw [aliasD_mean_eq ho hs h2]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show Q.divisors ⊆ S from subset_union_left)
    (fun q _ _ => tailMoment_nonneg q 3)) ?_
  linarith only [hgap, hfirst S hS]

end GBLin.Alias

end

/- AliasDiagMean -/
section

/-! The unit normalization of the physical diagonal. -/

namespace GBLin.Alias
open Finset GoldbachLiLiuCanonicalPrefix
open scoped BigOperators

theorem baseWeight_mean {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    (𝔼 r : ZMod Q, baseWeight Q r * f r.val) =
      (∑ r ∈ openNumerators Q, f r) / (Q.totient:ℝ) := by
  have he : (Q:ℝ) / (Q.totient:ℝ) * (∑ r ∈ openNumerators Q, f r) =
      ∑ r : ZMod Q, baseWeight Q r * f r.val := by
    rw [mul_sum, openNumerators, sum_filter]
    refine sum_bij (fun r _ => (r:ZMod Q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro r hr s hs heq
      have h := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hr),
        Nat.mod_eq_of_lt (mem_range.mp hs)] using h
    · intro r _
      exact ⟨r.val, mem_range.mpr r.val_lt, ZMod.natCast_zmod_val r⟩
    · intro r hr
      simp only [baseWeight, ZMod.isUnit_iff_coprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (mem_range.mp hr)]
      split <;> simp
  rw [Fintype.expect_eq_sum_div_card, ← he, ZMod.card, div_mul_eq_mul_div, div_right_comm,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne Q))]

theorem diag_nonneg {Q d : ℕ} [NeZero Q] [NeZero d] (r : ZMod Q) :
    0 ≤ diagonal (aliasD Q d 3 r.val) (residual Q d r.val) := by
  rw [diagonal, penalty_eq]
  refine add_nonneg (add_nonneg ?_ (by norm_num))
    (sum_nonneg fun i _ => mul_nonneg (wt_pos i).le (sq_nonneg _))
  unfold aliasD walk
  refine expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
  unfold baseWeight
  split <;> positivity

theorem diag_mean {Q d : ℕ} [NeZero Q] [NeZero d]
    (hD : (∑ r ∈ openNumerators Q, aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606)
    (hR : (∑ r ∈ openNumerators Q, penalty (fun i => residual Q d r i ^ 2)) /
      (Q.totient:ℝ) ≤ 0.0521) :
    (𝔼 r : ZMod Q, baseWeight Q r * diagonal (aliasD Q d 3 r.val) (residual Q d r.val)) ≤
      1.06896 := by
  have hc : (openNumerators Q).card = Q.totient := by
    unfold openNumerators
    simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime Q).symm
  have hp : (Q.totient:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  rw [baseWeight_mean (fun r => diagonal (aliasD Q d 3 r) (residual Q d r))]
  simp only [diagonal, sum_add_distrib, sum_const, hc, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hp]
  linarith only [hD,hR]

end GBLin.Alias

end
