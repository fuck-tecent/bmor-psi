import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Graph

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

abbrev Flags (P : Finset G) := (↥P → Bool)
def flags (P : Finset G) (n : G) : Flags P := fun p => decide (p.val ∣ n)
def occupied {P : Finset G} (a : Flags P) := (univ.filter (fun p : P => a p = true)).image
  (fun p => p.val)

theorem mem_occupied {P : Finset G} {a : Flags P} {p : G} :
    p ∈ occupied a ↔ ∃ hp : p ∈ P, a ⟨p,hp⟩ = true := by
  simp [occupied]

theorem occupied_sub {P : Finset G} (a : Flags P) : occupied a ⊆ P :=
  fun _ hp => (mem_occupied.mp hp).choose

theorem occupied_coe {P : Finset G} (a : Flags P) (p : P) :
    p.val ∈ occupied a ↔ a p = true := by simp [mem_occupied]

theorem occupied_size {P : Finset G} (a : Flags P) :
    booleanCount a = ((occupied a).card : ℝ) := by
  rw [booleanCount_eq_card,occupied,card_image_of_injective _ Subtype.val_injective]

theorem occupied_inj (P : Finset G) : Function.Injective (@occupied P) := by
  intro a b he
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [← occupied_coe,← occupied_coe,he]

theorem occupied_flags (P : Finset G) (n : G) :
    occupied (flags P n) = P.filter fun p => p ∣ n := by
  ext p
  simp [mem_occupied,flags]

theorem flag_count (P : Finset G) (n : G) :
    booleanCount (flags P n) = actualPaddingDegree P n := by
  rw [occupied_size,occupied_flags,actualPaddingDegree]

lemma zmod_flag_avg (n : ℕ) (hn : 2 ≤ n) [NeZero n] (x : ZMod n) (b : Bool) :
    uniformAverage (fun z : ZMod n => if decide (z = x) = b then 1 else 0) =
      (paddingOriginalPrimeLaw n hn).weight b := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  cases b
  · have he (z : ZMod n) : (if decide (z = x) = false then (1:ℝ) else 0) =
        1 - (if z = x then 1 else 0) := by by_cases h : z = x <;> simp [h]
    simp only [uniformAverage,he,sum_sub_distrib,sum_const, sum_ite_eq',mem_univ,ite_true,
      nsmul_eq_mul,mul_one,card_univ,ZMod.card,paddingOriginalPrimeLaw,booleanLaw, Bool.false_eq_true,
      ite_false]
    rw [sub_div,div_self hpos.ne']
  · simp [uniformAverage,ZMod.card,paddingOriginalPrimeLaw,booleanLaw]

lemma pi_flag_avg {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hs : ∀ i, 2 ≤ s i) (x : ∀ i, ZMod (s i)) (a : ι → Bool) :
    uniformAverage (fun z : ∀ i, ZMod (s i) =>
      if ∀ i, decide (z i = x i) = a i then 1 else 0) =
    ∏ i, (paddingOriginalPrimeLaw (s i) (hs i)).weight (a i) := by
  let F (i : ι) (y : ZMod (s i)) : ℝ := if decide (y = x i) = a i then 1 else 0
  have he (z : ∀ i, ZMod (s i)) : (if ∀ i, decide (z i = x i) = a i then (1:ℝ) else 0) =
      ∏ i, F i (z i) := by
    by_cases h : ∀ i, decide (z i = x i) = a i
    · simp [h,F]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (by simp [F,hi])).symm
  rw [uniformAverage]
  simp_rw [he]
  rw [← Fintype.prod_sum F,Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]
  exact prod_congr rfl fun i _ => zmod_flag_avg (s i) (hs i) (x i) (a i)

def flagTest (P : Finset G) (a : Flags P) (i : Fin (Fintype.card P))
    (z : ZMod (primeResidueModuli P i)) : Bool :=
  decide (decide (z = primeCode P 0 i) = a ((Fintype.equivFin P).symm i))

def allCircuit (m : ℕ) : AC0Circuit m := .andGate (fun i => .literal i true)

lemma flag_event (P : Finset G) (a : Flags P) (z : ∀ i, ZMod (primeResidueModuli P i)) :
    eventIndicator (residueCircuitEvent (primeResidueModuli P) id (flagTest P a)
      (allCircuit _)) z =
    if ∀ i, decide (z i = primeCode P 0 i) = a ((Fintype.equivFin P).symm i) then 1 else 0 := by
  simp [eventIndicator,residueCircuitEvent,residueCircuitInputs,flagTest,allCircuit,AC0Circuit.eval]

lemma flag_real (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p) (a : Flags P) (n : G) :
    eventIndicator (residueCircuitEvent (primeResidueModuli P) id (flagTest P a)
      (allCircuit _)) (primeCode P n) =
    if flags P n = a then 1 else 0 := by
  rw [flag_event]
  have he (i : Fin (Fintype.card P)) : primeCode P n i = primeCode P 0 i ↔ primeAt P i ∣ n := by
    have h := gcode_eq_iff (primeAt_prime P hp i).ne_zero n 0
    rw [sub_zero] at h
    exact h
  have eq : (∀ i, decide (primeCode P n i = primeCode P 0 i) =
      a ((Fintype.equivFin P).symm i)) ↔ flags P n = a := by
    rw [funext_iff,← (Fintype.equivFin P).symm.forall_congr_right]
    simp only [he,flags,primeAt]
  simp only [eq]

lemma flag_model (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p) (a : Flags P)
    [∀ i, NeZero (primeResidueModuli P i)] :
    uniformAverage (eventIndicator (residueCircuitEvent (primeResidueModuli P) id (flagTest P a)
      (allCircuit _))) =
    (paddingOriginalLaw P (fun p h => (hp p h).two_le)).weight a := by
  have he : eventIndicator (residueCircuitEvent (primeResidueModuli P) id (flagTest P a)
      (allCircuit _)) = fun z =>
      if ∀ i, decide (z i = primeCode P 0 i) = a ((Fintype.equivFin P).symm i) then 1 else 0 :=
    funext (flag_event P a)
  rw [he]
  refine Eq.trans ?_ ((pi_flag_avg (primeResidueModuli P) (fun i => (primeAt_prime P hp i).two_le)
    (primeCode P 0) (fun i => a ((Fintype.equivFin P).symm i))).trans ?_)
  · apply congrArg
    funext z
    congr 1
    <;> apply Subsingleton.elim
  unfold paddingOriginalLaw FiniteLaw.independent
  dsimp only
  exact Fintype.prod_equiv (Fintype.equivFin P).symm _ _ (fun _ => rfl)

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

section Patterns
variable {α β : Type} [Fintype α] [Fintype β]

def imageLaw [DecidableEq β] (μ : FiniteLaw α) (f : α → β) : FiniteLaw β where
  weight b := μ.average fun a => if f a = b then 1 else 0
  nonneg _ := μ.average_nonneg (fun _ => by split <;> norm_num)
  total := by
    rw [← μ.average_sum (fun b a => if f a = b then 1 else 0)]
    simp

theorem image_average [DecidableEq β] (μ : FiniteLaw α) (f : α → β) (F : β → ℝ) :
    (imageLaw μ f).average F = μ.average (fun a => F (f a)) := by
  simp only [FiniteLaw.average,imageLaw,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul,mul_ite]

lemma finite_comparison (μ ν : FiniteLaw α) (good : Finset α) (F : α → ℝ) (R ε : ℝ)
    (hR : 0 ≤ R) (he : 0 ≤ ε) (hF : ∀ a, 0 ≤ F a) (hu : ∀ a, F a ≤ R)
    (h : ∀ a, |μ.weight a - ν.weight a| ≤ ε) :
    μ.average F ≤ ν.average F +
      R * (good.card * ε + ν.probability (fun a => a ∉ good)) := by
  let D := fun a => R - F a
  have hD : ∀ a, 0 ≤ D a := fun a => sub_nonneg.mpr (hu a)
  have move (ρ : FiniteLaw α) : ρ.average D = R - ρ.average F := by
    simp only [FiniteLaw.average,D,mul_sub,sum_sub_distrib,← sum_mul,ρ.total,one_mul]
  have hS : ∑ a ∈ good, ν.weight a * D a ≤ μ.average D + R * (good.card * ε) := by
    calc
      _ ≤ ∑ a ∈ good, (μ.weight a * D a + R * ε) := by
        apply sum_le_sum
        intro a _
        have hb : ν.weight a - μ.weight a ≤ ε := by linarith [(abs_le.mp (h a)).1]
        have ht := mul_le_mul hb (sub_le_self R (hF a)) (hD a) he
        unfold D at *
        linarith only [ht]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_left_comm _ R]
        exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _ => mul_nonneg (μ.nonneg a) (hD a))) _
  have hT : ν.average D ≤ (∑ a ∈ good, ν.weight a * D a) +
      R * ν.probability (fun a => a ∉ good) := by
    unfold FiniteLaw.probability FiniteLaw.average
    rw [← sum_filter_add_sum_filter_not univ (fun a => a ∈ good) (fun a => ν.weight a * D a)]
    simp only [filter_mem_eq_inter,univ_inter,mul_ite,mul_one,mul_zero,← sum_filter,mul_sum]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro a _
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hF a)) (ν.nonneg _)
  rw [move] at hS hT
  linarith only [hS,hT]

end Patterns

def original (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p) :=
  paddingOriginalLaw P (fun p h => (hp p h).two_le)

set_option maxHeartbeats 550000 in
theorem eventually_pattern :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p),
      P.Nonempty → (P.card : ℝ) ≤ exp L → (∀ p ∈ P, N p ≤ exp L) →
      ∀ (X : ℝ), exp (L ^ 200000 / 2) ≤ X → ∀ a : Flags P,
        |uniformAverage (fun x : disk X => if flags P x.val = a then 1 else 0) -
          (original P hp).weight a| ≤ exp (-(L^10)) := by
  obtain ⟨A,ha,hA,hcomp⟩ := circuitBound.eventually_residue_comparison
  filter_upwards [hcomp,eventually_ge_atTop (1000:ℝ)] with L ht hl
  intro P hp hn hc hu X hx a
  let m := Fintype.card P
  let s := primeResidueModuli P
  let (i : Fin m) : NeZero (s i) := ⟨(primeAt_prime P hp i).pos.ne'⟩
  have hm : 0 < m := by rw [show m = P.card from Fintype.card_coe _]; exact card_pos.mpr hn
  have hm' : (m:ℝ) ≤ exp L := by simpa only [m,Fintype.card_coe] using hc
  have hs : ∀ i, (s i : ℝ) ≤ exp L := by
    intro i
    have h := hu _ ((Fintype.equivFin P).symm i).property
    rw [N_nat] at h
    exact h
  have hd : (allCircuit m).depth ≤ 20 := by
    simp only [allCircuit,AC0Circuit.depth]
    exact (Nat.add_le_add_left (Finset.sup_le (fun i _ => le_rfl : ∀ _i : Fin m, _i ∈ univ → (0:ℕ) ≤ 0)) 1).trans (by decide)
  have hsize : ((allCircuit m).size:ℝ) ≤ exp (L^6) := by
    have hL : 1 ≤ L := by linarith
    have h1 : L+1 ≤ L^6 := by
      exact le_trans (by nlinarith : L+1 ≤ L^2) (pow_le_pow_right₀ hL (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos L).le
    have h3 := exp_le_exp.mpr h1
    rw [exp_add] at h3
    simp only [allCircuit,AC0Circuit.size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one,Nat.cast_add,Nat.cast_one]
    linarith [one_le_exp (show 0 ≤ L by linarith)]
  have hx0 := (exp_pos _).le.trans hx
  have : Nonempty ↥(disk X) := ⟨⟨0,mem_disk.mpr (N_zero.le.trans hx0)⟩⟩
  have hn' : 0 < ⌈exp (L ^ A / 2)⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  have hspr := disk_spread hn' (ShiftGraph.disk_room (show A < 200000 by omega) hl hx)
    hx0 P hp 0
  have h := ht m s hm (by linarith) hs m id (flagTest P a) (allCircuit m) hd hsize
    (fun x : disk X => primeCode P (x.val+0)) _ hspr (Nat.le_ceil _)
  rw [flag_model P hp] at h
  have he : (fun x : disk X => eventIndicator (residueCircuitEvent (primeResidueModuli P) id
      (flagTest P a) (allCircuit _)) (primeCode P (x.val+0))) =
      (fun x : disk X => if flags P x.val = a then (1:ℝ) else 0) := by
    funext x
    rw [add_zero,flag_real P hp]
  rw [he] at h
  exact h

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def sparse (P : Finset G) (L : ℝ) :=
  (univ : Finset (Flags P)).filter (fun a => booleanCount a ≤ L^2)

lemma sparse_card (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p) {L : ℝ} (hl : 1 ≤ L)
    (hu : ∀ p ∈ P, N p ≤ exp L) :
    ((sparse P L).card : ℝ) ≤ 47 * exp (L^3) := by
  have hinj : Set.InjOn (fun a : Flags P => prodG (occupied a)) ↑(sparse P L) := by
    intro a _ b _ he
    exact occupied_inj P (prodG_inj hp (mem_powerset.mpr (occupied_sub a))
      (mem_powerset.mpr (occupied_sub b)) he)
  have hs : (sparse P L).image (fun a => prodG (occupied a)) ⊆ disk (exp (L^3)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have he := (mem_filter.mp ha).2
    rw [occupied_size] at he
    rw [mem_disk,pow_succ L 2]
    apply (prodG_room hl (fun p h => hu p (occupied_sub a h))).trans
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (zero_le_one.trans hl))
  rw [← card_image_of_injOn hinj]
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (disk_le
    (one_le_exp (pow_nonneg (zero_le_one.trans hl) _)))

lemma sparse_tail (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {L : ℝ} (hl : 1000 ≤ L) (ht : primeHarmonicMass P ≤ 2 * log L) :
    (paddingOriginalLaw P (fun p h => (hp p h).two_le)).probability (fun a => a ∉ sparse P L)
      ≤ exp (-(L^2 / 2)) := by
  let q (p : P) := 1 / (gnorm p.val : ℝ)
  have hq0 (p : P) : 0 ≤ q p := by unfold q; positivity
  have hq1 (p : P) : q p ≤ 1 := by
    have h : (1:ℝ) ≤ gnorm p.val := by exact_mod_cast (hp p.val p.property).one_lt.le
    exact (div_le_one (by linarith : (0:ℝ) < gnorm p.val)).mpr h
  have hsum : ∑ i, q i ≤ 2 * log L := by simpa only [q,one_div,primeHarmonicMass] using ht
  have he := independent_boolean_tail q hq0 hq1 1 (2 * log L) (L^2) zero_le_one hsum
  have hpm : (fun a : Flags P => a ∉ sparse P L) = (fun a => L^2 < booleanCount a) := by
    funext a
    simp only [sparse,mem_filter,mem_univ,true_and,not_le]
  rw [hpm]
  apply he.trans
  apply exp_le_exp.mpr
  have h1 : exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_d9]
  have hll : log L ≤ L := log_le_self (by linarith)
  have hlog := log_nonneg (by linarith : 1 ≤ L)
  nlinarith [mul_le_mul_of_nonneg_right h1 hlog]

lemma sparse_error {L : ℝ} (hl : 1000 ≤ L) :
    exp (110 * L) * (47 * exp (L^3) * exp (-(L^10)) + exp (-(L^2 / 2))) ≤ exp (-L) := by
  have hL : 1 ≤ L := by linarith
  have h0 := zero_le_one.trans hL
  have h4 : L^4 ≤ L^10 := pow_le_pow_right₀ hL (by norm_num)
  have h3 : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by norm_num)
  have h42 : L^3 + L^2/2 ≤ L^10 := by
    have h := mul_le_mul_of_nonneg_right hL (pow_nonneg h0 3)
    have h' := mul_le_mul_of_nonneg_right hl (pow_nonneg h0 3)
    linarith
  have h1 : exp (L^3) * exp (-(L^10)) ≤ exp (-(L^2 / 2)) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have h2 : 48 ≤ exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ exp (110*L) * (48 * exp (-(L^2/2))) := by
      rw [mul_assoc 47]
      exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (exp_pos _).le
    _ ≤ exp (110*L) * (exp L * exp (-(L^2/2))) := by gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add]
      apply exp_le_exp.mpr
      nlinarith

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

theorem eventually_flags :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset G) (hp : ∀ p ∈ P, IsPrimaryPrime p),
      P.Nonempty → (P.card : ℝ) ≤ exp L → (∀ p ∈ P, N p ≤ exp L) →
      primeHarmonicMass P ≤ 2 * log L →
      ∀ (X : ℝ), exp (L ^ 200000 / 2) ≤ X → ∀ F : Flags P → ℝ,
      (∀ a, 0 ≤ F a) → (∀ a, F a ≤ exp (110*L)) →
      (∑ n ∈ disk X, F (flags P n)) ≤ 47 * X * ((original P hp).average F + exp (-L)) := by
  filter_upwards [eventually_pattern,eventually_ge_atTop (1000:ℝ)] with L ht hl
  intro P hp hn hcard hu hm X hx F hf hF
  have hL : 0 ≤ L := by linarith
  have hx0 := (exp_pos _).le.trans hx
  have hx1 : 1 ≤ X := (one_le_exp (by positivity)).trans hx
  have : Nonempty ↥(disk X) := ⟨⟨0,mem_disk.mpr (N_zero.le.trans hx0)⟩⟩
  let μ := FiniteLaw.uniform ↥(disk X)
  let ν := original P hp
  let f : (disk X) → Flags P := fun n => flags P n.val
  have hfreq (a) : |(imageLaw μ f).weight a - ν.weight a| ≤ exp (-(L^10)) := by
    change |(FiniteLaw.uniform ↥(disk X)).average
      (fun x => if f x = a then 1 else 0) - ν.weight a| ≤ _
    rw [FiniteLaw.uniform_average]
    exact ht _ hp hn hcard hu X hx a
  have h := finite_comparison _ _ (sparse P L) F _ _ (exp_pos _).le (exp_pos _).le hf hF hfreq
  rw [image_average] at h
  have he := le_trans h (add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (sparse_card P hp (by linarith : 1 ≤ L) hu)
      (exp_pos _).le) (sparse_tail P hp hl hm)) (exp_pos _).le) (sparse_error hl)))
  have hn' : 0 < ((disk X).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0,mem_disk.mpr (N_zero.le.trans hx0)⟩
  unfold μ at he
  rw [FiniteLaw.uniform_average,uniformAverage,Fintype.card_coe,div_le_iff₀' hn'] at he
  rw [← sum_coe_sort (disk X) (fun n => F (flags P n))]
  exact he.trans (mul_le_mul_of_nonneg_right (disk_le hx1)
    (add_nonneg (ν.average_nonneg hf) (exp_pos _).le))

variable {P Q R : Finset G}

def restrictFlag (h : P ⊆ R) (a : Flags R) : Flags P :=
  fun p => a ⟨p.val,h p.property⟩

def flagPair (hd : Disjoint P Q) : Flags (P ∪ Q) ≃ Flags P × Flags Q where
  toFun a := (restrictFlag subset_union_left a, restrictFlag subset_union_right a)
  invFun b p := if h : p.val ∈ P then b.1 ⟨p.val,h⟩
    else b.2 ⟨p.val,(mem_union.mp p.property).resolve_left h⟩
  left_inv a := by
    funext p
    dsimp only [restrictFlag]
    split <;> rfl
  right_inv b := by
    apply Prod.ext
    · funext p
      exact dite_eq_left p.property
    · funext p
      exact dite_eq_right (fun h => disjoint_left.mp hd h p.property)

def pointWeight (a : Flags R) (p : G) : ℝ :=
  if p ∈ occupied a then 1/N p else 1-1/N p

lemma original_weight (h : P ⊆ R) (hp : ∀ p ∈ P, IsPrimaryPrime p) (a : Flags R) :
    (original P hp).weight (restrictFlag h a) = ∏ p ∈ P, pointWeight a p := by
  rw [← prod_coe_sort]
  unfold original paddingOriginalLaw FiniteLaw.independent
  dsimp only
  refine prod_congr rfl ?_
  intro p _
  unfold pointWeight
  have he : p.val ∈ occupied a ↔ a ⟨p.val,h p.property⟩ = true :=
    occupied_coe a ⟨p.val,h p.property⟩
  simp only [he,paddingOriginalPrimeLaw,booleanLaw,restrictFlag,N_nat]

lemma flag_pair_weight (hd : Disjoint P Q) (hp : ∀ p ∈ P, IsPrimaryPrime p)
    (hq : ∀ p ∈ Q, IsPrimaryPrime p) (hu : ∀ p ∈ P ∪ Q, IsPrimaryPrime p) (a : Flags (P ∪ Q)) :
    (original (P ∪ Q) hu).weight a =
    (original P hp).weight (flagPair hd a).1 * (original Q hq).weight (flagPair hd a).2 := by
  change (original (P ∪ Q) hu).weight (restrictFlag (Subset.refl (P ∪ Q)) a) =
    (original P hp).weight (restrictFlag subset_union_left a) *
      (original Q hq).weight (restrictFlag subset_union_right a)
  rw [original_weight,original_weight,original_weight,prod_union hd]

lemma flag_pair_average (hd : Disjoint P Q) (hp : ∀ p ∈ P, IsPrimaryPrime p)
    (hq : ∀ p ∈ Q, IsPrimaryPrime p) (hu : ∀ p ∈ P ∪ Q, IsPrimaryPrime p)
    (F : Flags P → Flags Q → ℝ) :
    (original (P ∪ Q) hu).average (fun a => F (flagPair hd a).1 (flagPair hd a).2) =
    (original P hp).average (fun a => (original Q hq).average (F a)) := by
  simp only [FiniteLaw.average, mul_sum]
  rw [← Fintype.sum_prod_type' (fun a b => (original P hp).weight a *
    ((original Q hq).weight b * F a b))]
  apply Fintype.sum_equiv (flagPair hd)
  intro a
  rw [flag_pair_weight hd hp hq hu, mul_assoc]

namespace Columns

lemma pool_nonempty {L : ℝ} (c : Columns L) (hc : c.Regular) : (c.pool ∪ c.pads).Nonempty :=
  (c.graph hc (h:=1) ⟨one_ne_zero, N_one.le.trans c.large⟩
    (j:=0) (mem_Icc.mpr ⟨le_rfl,Int.floor_nonneg.mpr
      (div_nonneg (mul_nonneg (by norm_num) c.positive.le) c.eps_pos.le)⟩)).pool_ne

abbrev muP {L : ℝ} (c : Columns L) := original c.pool (fun _ hp => c.pool_prime hp)
abbrev muQ {L : ℝ} (c : Columns L) := original c.pads c.pads_prime

theorem eventually_rows :
    ∀ᶠ L : ℝ in atTop, ∀ (c : Columns L), c.Regular →
      ∀ X : ℝ, exp (L ^ 200000 / 2) ≤ X →
      ∀ F : Flags c.pool → Flags c.pads → ℝ,
      (∀ a b, 0 ≤ F a b) → (∀ a b, F a b ≤ exp (110*L)) →
      (∑ n ∈ disk X, F (flags c.pool n) (flags c.pads n)) ≤
        47 * X * (c.muP.average (fun a => c.muQ.average (F a)) + exp (-L)) := by
  filter_upwards [eventually_flags] with L ht
  intro c hc X hx F hf hF
  have hu : ∀ p ∈ c.pool ∪ c.pads, IsPrimaryPrime p := fun _ hp => (mem_band.mp (c.union_sub hp)).1
  have h := ht _ hu (c.pool_nonempty hc) c.card_pool (fun _ hp => c.upper hp)
    hc.tot X hx (fun a => F (flagPair c.dis a).1 (flagPair c.dis a).2)
    (fun _ => hf _ _) (fun _ => hF _ _)
  rw [flag_pair_average c.dis (fun _ hp => c.pool_prime hp) c.pads_prime hu] at h
  exact h

end Columns
