import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack061
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartActualRows

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate
namespace Chen1715.High.Actual

def spoiled (w : ℝ) (e q m i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ i*(m*i+2) ∧ w ≤ (p:ℝ) ∧ j ≡ i [MOD q*e*p]

lemma hit_cp {m i d : ℕ} (hod : Odd d) (h : d ∣ m*i+2) : (m*i).Coprime d := by
  by_contra hc
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(Nat.dvd_add_iff_right ha).mpr (hb.trans h),hb⟩)
    (Nat.coprime_two_left.mpr hod)

lemma hit_pair {m i j d : ℕ} (hod : Odd d) (hi : d ∣ m*i+2) (hj : d ∣ m*j+2) :
    j ≡ i [MOD d] := by
  have h := Nat.ModEq.add_right_cancel' 2 (hj.modEq_zero_nat.trans hi.zero_modEq_nat)
  exact Nat.ModEq.cancel_left_of_coprime
    ((hit_cp hod hi).of_dvd_left (dvd_mul_right m i)).symm.gcd_eq_one h

lemma spoiled_of_hits {q t u e i j m : ℕ} {w : ℝ} (hqi : q*t ∣ m*i+2) (hqj : q*u ∣ m*j+2)
    (hqo : Odd q) (hto : Odd t) (huo : Odd u)
    (hqe : q.Coprime e) (hte : t.Coprime e) (hie : i.Coprime e) (he : j ≡ i [MOD e])
    (hi : 1 < i) (hir : RoughAt w i) (htr : RoughAt w t)
    (hbad : ¬ (pairCond q i j ∧ modCond i j t u)) :
    spoiled w e q m i j := by
  have hiq := (dvd_mul_right q t).trans hqi
  have hjq := (dvd_mul_right q u).trans hqj
  have hq := hit_pair hqo hiq hjq
  by_cases hij : i.Coprime j
  · have hne : i ≠ j := by
      rintro rfl
      have hh : i = 1 := by simpa using hij
      omega
    have hit := (hit_cp (hqo.mul hto) hqi).of_dvd (dvd_mul_left i m) (dvd_mul_left t q)
    have hju := (hit_cp (hqo.mul huo) hqj).of_dvd (dvd_mul_left j m) (dvd_mul_left u q)
    have htu : ¬ t.Coprime u := fun h => hbad ⟨⟨hne,hij,hq.symm⟩,⟨h,hto,huo,hit,hju⟩⟩
    obtain ⟨p,hp,hpt,hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp htu
    have hpt' := (Nat.mul_dvd_mul_left q hpt).trans hqi
    have hpu' := (Nat.mul_dvd_mul_left q hpu).trans hqj
    have hpo := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr hto).of_dvd_right hpt)
    have hqp := hit_pair (hqo.mul hpo) hpt' hpu'
    refine ⟨p,hp,dvd_mul_of_dvd_right ((dvd_mul_left p q).trans hpt') i,htr p hp hpt,?_⟩
    rw [mul_right_comm]
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (hqe.mul_left (hte.of_dvd_left hpt))).mp ⟨hqp,he⟩
  · obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hij
    refine ⟨p,hp,dvd_mul_of_dvd_left hpi _,hir p hp hpi,?_⟩
    have hqei := ((hit_cp hqo hiq).of_dvd_left (dvd_mul_left i m)).mul_right hie
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hqei.of_dvd_left hpi).symm).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hqe).mp ⟨hq,he⟩,
        hpj.modEq_zero_nat.trans hpi.zero_modEq_nat⟩

end Chen1715.High.Actual
end

end PartActualRows

section PartActualEnergy

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate
namespace Chen1715.High.Actual

def hits (T : Finset ℕ) (e q m i : ℕ) : Finset ℕ :=
  (inner T e).filter (fun t => q*t ∣ m*i+2)

def entry (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (e q m i j : ℕ) : ℂ :=
  if i.Coprime e ∧ j.Coprime e ∧ i % e = j % e then
    ∑ t ∈ hits T e q m i, ∑ u ∈ hits T e q m j,
      if g q i j t u then ((F i:ℂ)*β t) * conj ((F j:ℂ)*β u) else 0
  else 0

def energy (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) *
      ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), entry T β F g e q m i j

def retained (q i j t u : ℕ) : Prop := pairCond q i j ∧ modCond i j t u

lemma join_rows (N e : ℕ) (he : 0 < e) (G : ℕ → ℕ → ℂ) :
    ∑ v ∈ range e, ∑ i ∈ row N e v, ∑ j ∈ row N e v, G i j =
    ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      if i.Coprime e ∧ j.Coprime e ∧ i % e = j % e then G i j else 0 := by
  simp only [row, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (i % e) (mem_range.mpr (Nat.mod_lt i he))]
  · by_cases hi : i.Coprime e
    · rw [ite_eq_left ⟨hi,rfl⟩]
      refine sum_congr rfl fun j _ => ?_
      have hh : (j.Coprime e ∧ j % e = i % e) ↔ (i.Coprime e ∧ j.Coprime e ∧ i % e = j % e) :=
        ⟨fun h => ⟨hi,h.1,h.2.symm⟩,fun h => ⟨h.2.1,h.2.2.symm⟩⟩
      exact if_congr hh rfl rfl
    · simp [hi]
  · intro v _ hv
    simp [Ne.symm hv]

lemma exact_energy (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    {e : ℕ} (he : 0 < e) :
    smooth M Q e (count N T β F e) (count N T β F e) =
    energy M N Q T β F e (fun _ _ _ _ _ => True) := by
  unfold smooth energy
  refine sum_congr rfl fun q _ => congrArg (_ * ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum]
  apply congrArg (_ * ·)
  have h (v : ℕ) : count N T β F e q v m =
      ∑ i ∈ row N e v, ∑ t ∈ hits T e q m i, (F i:ℂ)*β t := by
    simp only [count,hits,sum_filter]
  simp_rw [h, map_sum]
  let W (i : ℕ) := ∑ t ∈ hits T e q m i, (F i:ℂ)*β t
  let V (j : ℕ) := ∑ u ∈ hits T e q m j, conj ((F j:ℂ)*β u)
  change (∑ v ∈ range e, (∑ i ∈ row N e v, W i)*(∑ j ∈ row N e v, V j)) = _
  simp only [sum_mul_sum]
  rw [join_rows N e he (fun i j => W i * V j)]
  simp only [entry, ite_true, W, V, sum_mul_sum]

lemma swap_sums {α β : Type} (A : Finset α) (B : Finset β) (f : α → β → ℂ) (w : α → ℂ) :
    ∑ a ∈ A, w a * ∑ b ∈ B, f a b = ∑ b ∈ B, ∑ a ∈ A, w a * f a b := by
  simp only [mul_sum]
  rw [sum_comm]

lemma kept_energy (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) :
    energy M N Q T β F e retained = weightedPairs N Q T β F e (pairCount M) := by
  unfold energy weightedPairs
  refine sum_congr rfl fun q _ => congrArg (_ * ·) ?_
  rw [swap_sums]
  refine sum_congr rfl fun i _ => ?_
  rw [swap_sums]
  refine sum_congr rfl fun j _ => ?_
  by_cases hc : i.Coprime e ∧ j.Coprime e ∧ i % e = j % e
  · by_cases h : pairCond q i j
    · rw [ite_eq_left ⟨hc.1,hc.2.1,hc.2.2,h⟩]
      have aux (P : Prop) [Decidable P] (G : ℕ → ℂ) :
          (if P then ∑ u ∈ inner T e, G u else 0) =
          ∑ u ∈ inner T e, if P then G u else 0 := by by_cases hP : P <;> simp [hP]
      simp only [entry, ite_eq_left hc, retained, h, true_and, hits, sum_filter, aux]
      rw [swap_sums, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [swap_sums, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      by_cases htu : modCond i j t u
      · simp only [htu, ite_true, pairCount, sum_filter, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        by_cases h1 : q*t ∣ m*i+2 <;> by_cases h2 : q*u ∣ m*j+2 <;>
          simp [h1,h2] <;> ring
      · simp [htu]
    · simp [h,entry,retained]
  · simp [hc, entry, show ¬ (i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j)
      from fun h => hc ⟨h.1,h.2.1,h.2.2.1⟩]

end Chen1715.High.Actual
end

end PartActualEnergy

section PartActualEntry

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate
namespace Chen1715.High.Actual

def tau (z : ℕ) : ℝ := z.divisors.card

lemma tau_pos {z : ℕ} (hz : 0 < z) : 1 ≤ tau z := by
  unfold tau
  exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hz.ne'⟩⟩)

lemma tau_nn (z : ℕ) : 0 ≤ tau z := Nat.cast_nonneg _

lemma tau_mono {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : tau a ≤ tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' h))

def size (H B z : ℕ) : ℝ := (log H*tau z)^4 * tau (z+2)^B

def losses (H B : ℕ) (w : ℝ) (e q m i j : ℕ) : ℝ :=
  if q ∣ m*i+2 ∧ spoiled w e q m i j then (tau (m*i+2) * size H B (m*i))^2 else 0

lemma losses_nn (H B : ℕ) (w : ℝ) (e q m i j : ℕ) :
    0 ≤ losses H B w e q m i j := by unfold losses; split <;> positivity

lemma size_nn (H B z : ℕ) : 0 ≤ size H B z := by
  exact mul_nonneg (by positivity) (pow_nonneg (tau_nn _) _)

lemma hits_card (T : Finset ℕ) (e q m i : ℕ) :
    ((hits T e q m i).card:ℝ) ≤ tau (m*i+2) := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro t ht
  exact Nat.mem_divisors.mpr ⟨(dvd_mul_left t q).trans (mem_filter.mp ht).2, by omega⟩

lemma hits_size {H N K B R S e q m i t : ℕ} {u : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S B u β)
    (hm : 0 < m) (hi : i ∈ Ioc N (2*N)) (ht : t ∈ hits (bulkT R S) e q m i) :
    ‖(F i:ℂ)*β t‖ ≤ size H B (m*i) := by
  have hi' : 0 < i := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have ht' := (mem_filter.mp (mem_filter.mp ht).1).1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul ((hF.size i hi).trans ?_) ((hβ.size t ht').trans ?_) (by positivity)
    (pow_nonneg (mul_nonneg (log_natCast_nonneg _) (tau_nn _)) _)
  · exact pow_le_pow_left₀ (mul_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (tau_mono (Nat.mul_pos hm hi') (dvd_mul_left i m))
        (log_natCast_nonneg _)) _
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (tau_mono (by omega) ((dvd_mul_left t q).trans (mem_filter.mp ht).2)) _

lemma retained_symm {q i j t u : ℕ} (h : retained q i j t u) :
    retained q j i u t :=
  ⟨⟨Ne.symm h.1.1,h.1.2.1.symm,h.1.2.2.symm⟩,
    ⟨h.2.1.symm,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩⟩

lemma entry_norm {H N K B Q R S e q m i j : ℕ} {u w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S B u β)
    (hf : w ≤ log H ^ K) (hb : w ≤ (H:ℝ)^u)
    (hN : 0 < N) (hq : q ∈ outer Q e) (hm : 0 < m)
    (hi : i ∈ Ioc N (2*N)) (hj : j ∈ Ioc N (2*N)) :
    ‖entry (bulkT R S) β F (fun _ _ _ _ _ => True) e q m i j -
      entry (bulkT R S) β F retained e q m i j‖ ≤
      losses H B w e q m i j + losses H B w e q m j i := by
  let a := fun i t => (F i:ℂ)*β t
  let T := bulkT R S
  let D := fun i j => q ∣ m*i+2 ∧ spoiled w e q m i j
  have hpos := add_nonneg (losses_nn H B w e q m i j) (losses_nn H B w e q m j i)
  by_cases hrow : i.Coprime e ∧ j.Coprime e ∧ i % e = j % e
  · simp only [entry, ite_eq_left hrow, ite_true, ← sum_sub_distrib]
    by_cases hd : D i j ∧ D j i
    · have hmj := size_nn H B (m*j)
      have hmi := size_nn H B (m*i)
      have ha : 0 ≤ size H B (m*i)*size H B (m*j) := mul_nonneg hmi hmj
      unfold losses
      rw [ite_eq_left hd.1, ite_eq_left hd.2]
      refine (norm_sum_le _ _).trans ?_
      apply le_trans (b := ∑ _t ∈ hits T e q m i,
        ∑ _s ∈ hits T e q m j, size H B (m*i)*size H B (m*j))
      · refine sum_le_sum fun t ht => (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
        split
        · simpa using ha
        · rw [sub_zero, norm_mul, RCLike.norm_conj]
          exact mul_le_mul (hits_size hF hβ hm hi ht) (hits_size hF hβ hm hj hs)
            (norm_nonneg _) hmi
      · simp only [sum_const,nsmul_eq_mul]
        calc
          _ ≤ tau (m*i+2) * (tau (m*j+2) * (size H B (m*i)*size H B (m*j))) :=
            mul_le_mul (hits_card ..)
              (mul_le_mul_of_nonneg_right (hits_card ..) ha)
              (mul_nonneg (Nat.cast_nonneg _) ha) (tau_nn _)
          _ ≤ _ := by
            nlinarith only [sq_nonneg (tau (m*i+2) * size H B (m*i) - tau (m*j+2) * size H B (m*j)),
              sq_nonneg (tau (m*i+2) * size H B (m*i)),sq_nonneg (tau (m*j+2) * size H B (m*j))]
    · suffices hz : ∀ t ∈ hits T e q m i, ∀ s ∈ hits T e q m j,
          a i t * conj (a j s) - (if retained q i j t s then a i t * conj (a j s) else 0) = 0 by
        rw [sum_eq_zero (fun t ht => sum_eq_zero (hz t ht)), norm_zero]
        exact hpos
      intro t ht s hs
      by_cases h : retained q i j t s
      · simp [h]
      by_cases hfi : F i = 0
      · simp [a,hfi,h]
      by_cases hfj : F j = 0
      · simp [a,hfj,h]
      by_cases hbt : β t = 0
      · simp [a,hbt,h]
      by_cases hbs : β s = 0
      · simp [a,hbs,h]
      obtain ⟨hqt,hti⟩ := mem_filter.mp ht
      obtain ⟨hqs,hsj⟩ := mem_filter.mp hs
      obtain ⟨htT,hte⟩ := mem_filter.mp hqt
      obtain ⟨hsT,hse⟩ := mem_filter.mp hqs
      have hto := (mem_filter.mp htT).2
      have hso := (mem_filter.mp hsT).2
      have hqo := (mem_filter.mp (mem_filter.mp hq).1).2.2
      have hqe := (mem_filter.mp hq).2
      have hr (k) (hk : k ∈ Ioc N (2*N)) (hn : F k ≠ 0) : RoughAt w k :=
        fun p hp hd => hf.trans (hF.rough k hk hn p hp hd)
      have hc (t) (ht : t ∈ T) (hn : β t ≠ 0) : RoughAt w t :=
        fun p hp hd => hb.trans (hβ.rough t ht hn p hp hd)
      exact (hd ⟨⟨(dvd_mul_right q t).trans hti,spoiled_of_hits hti hsj hqo hto hso hqe hte
        hrow.1 hrow.2.2.symm (lt_of_le_of_lt hN (mem_Ioc.mp hi).1) (hr i hi hfi) (hc t htT hbt) h⟩,
        ⟨(dvd_mul_right q s).trans hsj,spoiled_of_hits hsj hti hqo hso hto hqe hse
          hrow.2.1 hrow.2.2 (lt_of_le_of_lt hN (mem_Ioc.mp hj).1) (hr j hj hfj) (hc s hsT hbs)
          (fun h' => h (retained_symm h'))⟩⟩).elim
  · simpa [entry,hrow] using hpos

end Chen1715.High.Actual
end

end PartActualEntry
