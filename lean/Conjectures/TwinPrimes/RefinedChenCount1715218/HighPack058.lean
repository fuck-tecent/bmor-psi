import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack020

section PartHighRows

namespace Chen1715.High

open Finset TwinSwitch.RChenETwo
open scoped Classical

noncomputable section

def exactMain (q t m i : ℕ) : ℝ :=
  if (m*i).Coprime (q*t) then (1:ℝ)/((q*t).totient:ℝ) else 0

def rowMain (q t m i : ℕ) : ℝ :=
  if m.Coprime q ∧ i.Coprime q ∧ i.Coprime t then
    (1:ℝ)/((q.totient:ℝ)*t) else 0

def rowKernel (q t m i : ℕ) : ℝ :=
  (if q*t ∣ m*i+2 then 1 else 0) - rowMain q t m i

theorem aux_pos {E e : ℕ} (he : e ∈ aux E) : 0 < e := by
  unfold aux at he
  split_ifs at he with h
  · rw [mem_singleton.mp he]
    decide
  · exact (mem_filter.mp he).2.pos

private theorem sum_rows {N e : ℕ} (he : 0<e) (g : ℕ → ℂ) :
    (∑ v ∈ range e, ∑ i ∈ row N e v, g i) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), g i := by
  let I := (Ioc N (2*N)).filter (fun i => i.Coprime e)
  have hEq (v : ℕ) : row N e v = I.filter (fun i => i % e = v) := by
    simp [row,I,filter_filter]
  simp_rw [hEq]
  exact sum_fiberwise_of_maps_to
    (fun i (_hi : i ∈ I) => mem_range.mpr (Nat.mod_lt i he)) g

theorem sum_count_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, count N T β F e q v m) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(if q*t ∣ m*i+2 then 1 else 0) := by
  unfold count
  rw [sum_rows he]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem sum_center_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, center N T β F e q v m) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(rowMain q t m i:ℂ) := by
  unfold center
  by_cases hm : m.Coprime q
  · simp only [ite_eq_left hm]
    have heq (v : ℕ) : expected N T β F e q v =
        ∑ i ∈ row N e v, (if i.Coprime q then link T β F e i else 0)/(q.totient:ℂ) := by
      rw [expected, Finset.sum_div, Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i.Coprime q
      · simp only [ite_eq_left hi]
      · simp [hi]
    simp_rw [heq]
    rw [sum_rows he]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Coprime q
    · rw [ite_eq_left hi,link,Finset.sum_div]
      apply sum_congr rfl
      intro t _
      unfold rowMain
      by_cases ht : i.Coprime t
      · rw [ite_eq_left ht,ite_eq_left (⟨hm,hi,ht⟩ : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t)]
        push_cast
        ring
      · rw [ite_eq_right ht,ite_eq_right (fun h : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t => ht h.2.2)]
        simp
    · rw [ite_eq_right hi,zero_div]
      symm
      exact sum_eq_zero fun t _ => by simp [rowMain,hi]
  · simp only [ite_eq_right hm,sum_const_zero]
    symm
    refine sum_eq_zero fun i _ => sum_eq_zero fun t _ => ?_
    simp [rowMain,hm]

theorem sum_centered_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, (count N T β F e q v m - center N T β F e q v m)) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(rowKernel q t m i:ℂ) := by
  rw [sum_sub_distrib,sum_count_rows he,sum_center_rows he,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  unfold rowKernel
  rw [Complex.ofReal_sub, mul_sub]
  by_cases h : q*t ∣ m*i+2 <;> simp [h]

theorem coprime_conditions_iff {e q t i : ℕ} (he : e.Prime) :
    (q.Coprime e ∧ i.Coprime e ∧ t.Coprime e) ↔ ¬e ∣ q*t*i := by
  calc
    _ ↔ (¬e ∣ q) ∧ (¬e ∣ i) ∧ (¬e ∣ t) :=
      and_congr (Nat.coprime_comm.trans he.coprime_iff_not_dvd)
        (and_congr (Nat.coprime_comm.trans he.coprime_iff_not_dvd)
          (Nat.coprime_comm.trans he.coprime_iff_not_dvd))
    _ ↔ _ := by simp only [he.dvd_mul]; tauto

end
end Chen1715.High

end PartHighRows

section PartHighCenterLoss

namespace Chen1715.High

open Finset Real
open scoped Classical

noncomputable section

def primeMass (t : ℕ) : ℝ := ∑ p ∈ t.primeFactors, (1:ℝ)/p

theorem cast_totient_product (t : ℕ) :
    (t.totient : ℝ) = (t:ℝ) * ∏ p ∈ t.primeFactors, (1-(1:ℝ)/p) := by
  have h := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors t)
  simpa only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_inv, one_div] using h

private theorem one_sub_prod_le_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ p ∈ S, f p ∈ Set.Icc 0 1) :
    1 - (∏ p ∈ S, (1-f p)) ≤ ∑ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have hS : ∀ q ∈ S, f q ∈ Set.Icc 0 1 := fun q hq => hf q (mem_insert_of_mem hq)
    have hP : (∏ q ∈ S, (1-f q)) ≤ 1 := prod_le_one₀ (fun q hq => sub_nonneg.mpr (hS q hq).2)
      (fun q hq => sub_le_self _ (hS q hq).1)
    have hM := mul_le_mul_of_nonneg_left hP (hf p (mem_insert_self ..)).1
    linarith only [ih hS,hM]

private theorem prime_inverse_interval {q p : ℕ} (hp : p ∈ q.primeFactors) :
    (1:ℝ)/p ∈ Set.Icc 0 1 := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp' : 0 < (p:ℝ) := by linarith
  exact ⟨div_nonneg zero_le_one hp'.le,(div_le_one hp').mpr (by linarith)⟩

theorem primeMass_nonneg (t : ℕ) : 0 ≤ primeMass t :=
  sum_nonneg fun _ hp => (prime_inverse_interval hp).1

theorem primeMass_le_card_divisors {t : ℕ} {W : ℝ} (hW : 0 < W)
    (hw : ∀ p ∈ t.primeFactors, W ≤ (p:ℝ)) :
    primeMass t ≤ (t.divisors.card:ℝ)/W := by
  have hsub : t.primeFactors ⊆ t.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,by
      intro h
      simp [h] at hp⟩
  calc
    _ ≤ ∑ _p ∈ t.primeFactors, (1:ℝ)/W :=
      sum_le_sum fun p hp => one_div_le_one_div_of_le hW (hw p hp)
    _ = (t.primeFactors.card:ℝ)/W := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hW.le

theorem totient_mixed {q t : ℕ} (hq : 0 < q) (ht : 0 < t) :
    ((q*t).totient:ℝ) =
      ((q.totient:ℝ)*t) * ∏ p ∈ t.primeFactors \ q.primeFactors, (1-(1:ℝ)/p) := by
  let S := t.primeFactors \ q.primeFactors
  have hS : (q*t).primeFactors = q.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hq.ne' ht.ne']
    ext p
    simp only [S,mem_union,mem_sdiff]
    tauto
  have hdis : Disjoint q.primeFactors S :=
    disjoint_left.mpr fun p hp hp' => (mem_sdiff.mp hp').2 hp
  rw [cast_totient_product (q*t),hS,prod_union hdis,cast_totient_product q,Nat.cast_mul]
  ring

 
theorem reciprocal_totient_loss {q t : ℕ} (hq : 0<q) (ht : 0<t) :
    (1:ℝ)/((q*t).totient) - 1/((q.totient:ℝ)*t) ∈
      Set.Icc 0 (primeMass t/((q*t).totient:ℝ)) := by
  let S := t.primeFactors \ q.primeFactors
  let P : ℝ := ∏ p ∈ S, (1-(1:ℝ)/p)
  let D : ℝ := (q*t).totient
  let D₀ : ℝ := (q.totient:ℝ)*t
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hq ht))
  have hD₀ : 0 < D₀ := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr ht)
  have he : D = D₀*P := totient_mixed hq ht
  have hP : P ≤ 1 := prod_le_one₀
    (fun p hp => sub_nonneg.mpr (prime_inverse_interval (mem_sdiff.mp hp).1).2)
    (fun p hp => sub_le_self _ (prime_inverse_interval (mem_sdiff.mp hp).1).1)
  have hP' : 1-P ≤ primeMass t := by
    refine (one_sub_prod_le_sum S (fun p hp => prime_inverse_interval (mem_sdiff.mp hp).1)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (sdiff_subset) (fun p hp _ => (prime_inverse_interval hp).1)
  have he' : (1:ℝ)/D - 1/D₀ = (1-P)/D := by
    field_simp [hD.ne',hD₀.ne']; nlinarith only [he]
  change (1:ℝ)/D - 1/D₀ ∈ Set.Icc 0 (primeMass t/D)
  rw [he']
  exact ⟨div_nonneg (sub_nonneg.mpr hP) hD.le,div_le_div_of_nonneg_right hP' hD.le⟩

theorem count_bad_coprime {U t : ℕ} (ht : 0<t) :
    (((Icc 1 U).filter (fun m => ¬ m.Coprime t)).card:ℝ) ≤ (U:ℝ)*primeMass t := by
  let M := (Icc 1 U).filter (fun m => ¬ m.Coprime t)
  let F := fun p : ℕ => (Icc 1 U).filter (fun m => p ∣ m)
  have hsub : M ⊆ t.primeFactors.biUnion F := by
    intro m hm
    obtain ⟨hl,hc⟩ := mem_filter.mp hm
    obtain ⟨p,hp,hpm,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpt,ht.ne'⟩,mem_filter.mpr ⟨hl,hpm⟩⟩
  have hcard (p : ℕ) : (F p).card = U/p := by
    have he : F p = (range (U+1)).filter (fun m => m ≠ 0 ∧ p ∣ m) := by
      ext m
      simp only [F,mem_filter,mem_Icc,mem_range]
      constructor
      · exact fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨by omega,by omega,h₃⟩
      · exact fun ⟨h₁,h₂,h₃⟩ => ⟨⟨by omega,by omega⟩,h₃⟩
    rw [he]
    exact Nat.card_multiples' ..
  have h' := (card_le_card hsub).trans card_biUnion_le
  change M.card ≤ ∑ p ∈ t.primeFactors, (F p).card at h'
  simp_rw [hcard] at h'
  calc
    _ ≤ (∑ p ∈ t.primeFactors, ((U/p:ℕ):ℝ)) := by exact_mod_cast h'
    _ ≤ ∑ p ∈ t.primeFactors, (U:ℝ)/p := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = _ := by unfold primeMass; rw [mul_sum]; simp_rw [mul_one_div]

 
theorem sum_center_loss (M : Finset ℕ) {U q t : ℕ} (hM : M ⊆ Icc 1 U)
    (hq : 0 < q) (ht : 0 < t) :
    (∑ m ∈ M, |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) -
      1/((q.totient:ℝ)*t)|) ≤ (2*(U:ℝ))*primeMass t/((q*t).totient:ℝ) := by
  let d : ℝ := (q*t).totient
  let d₀ : ℝ := (q.totient:ℝ)*t
  let c : ℝ := primeMass t / d
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hq ht))
  have hd₀ : 0 < d₀ := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr ht)
  have hc : 0 ≤ c := div_nonneg (primeMass_nonneg t) hd.le
  obtain ⟨hdiff,hB⟩ := reciprocal_totient_loss hq ht
  change 0 ≤ 1/d - 1/d₀ at hdiff
  change 1/d - 1/d₀ ≤ c at hB
  have hpoint (m : ℕ) :
      |(if m.Coprime t then 1/d else 0) - 1/d₀| ≤
        c + if ¬m.Coprime t then 1/d else 0 := by
    by_cases h : m.Coprime t
    · rw [ite_eq_left h,ite_eq_right (not_not_intro h),add_zero,abs_of_nonneg hdiff]
      exact hB
    · simp only [h,ite_false,not_false_eq_true,ite_true,zero_sub,abs_neg,
        abs_of_nonneg (div_nonneg zero_le_one hd₀.le)]
      linarith only [hc,hdiff]
  have hCard : (M.card:ℝ) ≤ U := by
    have h := card_le_card hM
    rw [Nat.card_Icc] at h
    exact_mod_cast (show M.card ≤ U by omega)
  have hCoprime : ((M.filter (fun m => ¬m.Coprime t)).card:ℝ) ≤ (U:ℝ)*primeMass t :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hM))).trans (count_bad_coprime ht)
  calc
    _ ≤ ∑ m ∈ M, (c + if ¬m.Coprime t then 1/d else 0) := sum_le_sum fun m _ => hpoint m
    _ = (M.card:ℝ)*c + (M.filter (fun m => ¬m.Coprime t)).card*(1/d) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ (U:ℝ)*c + ((U:ℝ)*primeMass t)*(1/d) := add_le_add
      (mul_le_mul_of_nonneg_right hCard hc)
      (mul_le_mul_of_nonneg_right hCoprime (div_nonneg zero_le_one hd.le))
    _ = _ := by dsimp [c,d]; ring

end
end Chen1715.High

end PartHighCenterLoss

section PartHighDiscard

namespace Chen1715.High

open Finset
open scoped Classical

noncomputable section

 
def badAuxiliary (A T R : Finset ℕ) (m i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (T ×ˢ R)).filter (fun p => p.1*p.2.1 ∣ m*i+2 ∧ p.2.2 ∣ p.1*p.2.1*i)

theorem badAuxiliary_subset (A T R : Finset ℕ) {m i : ℕ} (hm : 0 < m) (hi : 0 < i) :
    badAuxiliary A T R m i ⊆
      (m*i+2).divisors ×ˢ ((m*i+2).divisors ×ˢ ((m*i+2)*(m*i)).divisors) := by
  intro p hp
  obtain ⟨_,hqt,he⟩ := mem_filter.mp hp
  have hz : 0 < m*i := Nat.mul_pos hm hi
  have hz' : 0 < m*i+2 := by omega
  have hq : p.1 ∣ m*i+2 := (dvd_mul_right p.1 p.2.1).trans hqt
  have ht : p.2.1 ∣ m*i+2 := (dvd_mul_left p.2.1 p.1).trans hqt
  have hi' : i ∣ m*i := dvd_mul_left i m
  have he' : p.2.2 ∣ (m*i+2)*(m*i) := he.trans (Nat.mul_dvd_mul hqt hi')
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq,hz'.ne'⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hz'.ne'⟩,
      Nat.mem_divisors.mpr ⟨he',(Nat.mul_pos hz' hz).ne'⟩⟩⟩

theorem card_badAuxiliary_le (A T R : Finset ℕ) {m i : ℕ} (hm : 0 < m) (hi : 0 < i) :
    (badAuxiliary A T R m i).card ≤
      (m*i+2).divisors.card^2 * ((m*i+2)*(m*i)).divisors.card := by
  apply (card_le_card (badAuxiliary_subset A T R hm hi)).trans_eq
  rw [card_product,card_product,pow_two,mul_assoc]

theorem norm_sum_badAuxiliary_le (A T R M I : Finset ℕ)
    (hm : ∀ m ∈ M, 0 < m) (hi : ∀ i ∈ I, 0 < i)
    (g : ℕ → ℕ → (ℕ × ℕ × ℕ) → ℂ) {C D : ℝ} (hC : 0 ≤ C)
    (hg : ∀ m ∈ M, ∀ i ∈ I, ∀ p ∈ badAuxiliary A T R m i, ‖g m i p‖ ≤ C)
    (hD : ∀ m ∈ M, ∀ i ∈ I,
      ((m*i+2).divisors.card:ℝ) ≤ D ∧ (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D) :
    ‖∑ m ∈ M, ∑ i ∈ I, ∑ p ∈ badAuxiliary A T R m i, g m i p‖ ≤
      (M.card:ℝ)*I.card*(D^3*C) := by
  have hRow (m : ℕ) (hM : m ∈ M) (i : ℕ) (hI : i ∈ I) :
      ‖∑ p ∈ badAuxiliary A T R m i, g m i p‖ ≤ D^3*C := by
    have hcard : ((badAuxiliary A T R m i).card:ℝ) ≤
        ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) := by
      exact_mod_cast card_badAuxiliary_le A T R (hm m hM) (hi i hI)
    obtain ⟨h₁,h₂⟩ := hD m hM i hI
    have hD' : 0 ≤ D := (Nat.cast_nonneg _).trans h₁
    have hD₃ : ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D^3 := by
      rw [pow_succ D 2]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ _) h₂ (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ ∑ p ∈ badAuxiliary A T R m i, ‖g m i p‖ := norm_sum_le ..
      _ ≤ ∑ _p ∈ badAuxiliary A T R m i, C := sum_le_sum (hg m hM i hI)
      _ = ((badAuxiliary A T R m i).card:ℝ)*C := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard.trans hD₃) hC
  calc
    _ ≤ ∑ m ∈ M, ‖∑ i ∈ I, ∑ p ∈ badAuxiliary A T R m i, g m i p‖ := norm_sum_le ..
    _ ≤ ∑ m ∈ M, ∑ i ∈ I, D^3*C := by
      refine sum_le_sum fun m hm => (norm_sum_le ..).trans (sum_le_sum (hRow m hm))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

theorem norm_average_badAuxiliary_le (A T R M I : Finset ℕ)
    (hm : ∀ m ∈ M, 0 < m) (hi : ∀ i ∈ I, 0 < i)
    (g : ℕ → ℕ → (ℕ × ℕ × ℕ) → ℂ) {C D : ℝ} (hC : 0 ≤ C)
    (hg : ∀ m ∈ M, ∀ i ∈ I, ∀ p ∈ badAuxiliary A T R m i, ‖g m i p‖ ≤ C)
    (hD : ∀ m ∈ M, ∀ i ∈ I,
      ((m*i+2).divisors.card:ℝ) ≤ D ∧ (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D) :
    ‖(∑ m ∈ M, ∑ i ∈ I, ∑ p ∈ badAuxiliary A T R m i, g m i p)/(R.card:ℂ)‖ ≤
      ((M.card:ℝ)*I.card*(D^3*C))/(R.card:ℝ) := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_badAuxiliary_le A T R M I hm hi g hC hg hD)
    (Nat.cast_nonneg _)

end
end Chen1715.High

end PartHighDiscard

section PartHighAverage

namespace Chen1715.High

open Finset Goldbach.Dyadic2k.HighModulus TwinSwitch.RChenETwo
open scoped Classical

noncomputable section

def shortRow (N : ℕ) : Finset ℕ := Ioc N (2*N)
def longRow (M : ℕ) : Finset ℕ := (Ioc M (2*M)).filter Odd
def sharpMods (Q : ℕ) : Finset ℕ := (Icc Q (2*Q)).filter Odd

def accepted (q t i e : ℕ) : Prop := q.Coprime e ∧ i.Coprime e ∧ t.Coprime e

def cellSum (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (K : ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T,
    (B m:ℂ)*(F i:ℂ)*α q*β t*K q t m i

def exactColumn (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => (if q*t ∣ m*i+2 then 1 else 0) - (exactMain q t m i : ℂ))

def rowColumn (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => if accepted q t i e then (rowKernel q t m i:ℂ) else 0)

def mainColumn (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) : ℂ :=
  cellSum M N Q T α β B F (fun q t m i => ((rowMain q t m i - exactMain q t m i : ℝ):ℂ))

def discardedCount (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then 1 else 0)

def discardedMain (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) : ℂ :=
  cellSum M N Q T α β B F
    (fun q t m i => if ¬ accepted q t i e then (rowMain q t m i:ℂ) else 0)

theorem exactMain_sub_rowMain {q t m i : ℕ} :
    |exactMain q t m i - rowMain q t m i| ≤
      |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) - 1/((q.totient:ℝ)*t)| := by
  unfold exactMain rowMain
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  by_cases h : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t
  · obtain ⟨hm,hi,ht⟩ := h
    by_cases ht' : m.Coprime t
    · rw [ite_eq_left ⟨⟨hm,hi⟩,ht',ht⟩,ite_eq_left ⟨hm,hi,ht⟩,ite_eq_left ht']
    · rw [ite_eq_right (fun hh => ht' hh.2.1),ite_eq_left ⟨hm,hi,ht⟩,ite_eq_right ht']
  · rw [ite_eq_right h, ite_eq_right (fun hh => h ⟨hh.1.1,hh.1.2,hh.2.2⟩), sub_self, abs_zero]
    exact abs_nonneg _

theorem cellSum_sub {M N : ℕ} {Q T : Finset ℕ} {α β : ℕ → ℂ} {B F : ℕ → ℝ}
    (K L : ℕ → ℕ → ℕ → ℕ → ℂ) :
    cellSum M N Q T α β B F (fun q t m i => K q t m i - L q t m i) =
      cellSum M N Q T α β B F K - cellSum M N Q T α β B F L := by
  unfold cellSum
  simp only [mul_sub,sum_sub_distrib]

theorem cellSum_add {M N : ℕ} {Q T : Finset ℕ} {α β : ℕ → ℂ} {B F : ℕ → ℝ}
    (K L : ℕ → ℕ → ℕ → ℕ → ℂ) :
    cellSum M N Q T α β B F (fun q t m i => K q t m i + L q t m i) =
      cellSum M N Q T α β B F K + cellSum M N Q T α β B F L := by
  unfold cellSum
  simp only [mul_add,sum_add_distrib]

theorem exact_sub_row (M N : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) (e : ℕ) :
    exactColumn M N Q T α β B F - rowColumn M N Q T α β B F e =
      mainColumn M N Q T α β B F + discardedCount M N Q T α β B F e -
        discardedMain M N Q T α β B F e := by
  unfold exactColumn rowColumn mainColumn discardedCount discardedMain
  rw [← cellSum_sub, ← cellSum_add, ← cellSum_sub]
  apply congrArg (cellSum M N Q T α β B F)
  funext q t m i
  unfold rowKernel
  by_cases h : accepted q t i e <;> by_cases hh : q*t ∣ m*i+2 <;> simp [h,hh] <;> ring

theorem exactColumn_eq_rect {M N : ℕ} (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (hq : ∀ q ∈ Q, 0 < q) (ht : ∀ t ∈ T, 0 < t) :
    exactColumn M N Q T α β B F =
      ∑ q ∈ Q, ∑ t ∈ T, α q * β t *
        (∑ m ∈ longRow M, ∑ i ∈ shortRow N, B m * F i *
          hbKernel (Prime.residue (q*t)) (q*t) (m*i) : ℝ) := by
  unfold exactColumn cellSum
  simp only [Complex.ofReal_sum,mul_sum]
  let g (m i q t : ℕ) : ℂ :=
    (B m:ℂ)*(F i:ℂ)*α q*β t*((if q*t ∣ m*i+2 then 1 else 0) - (exactMain q t m i:ℂ))
  have hswap : (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, g m i q t) =
      ∑ q ∈ Q, ∑ t ∈ T, ∑ m ∈ longRow M, ∑ i ∈ shortRow N, g m i q t := by
    calc
      _ = ∑ m ∈ longRow M, ∑ q ∈ Q, ∑ t ∈ T, ∑ i ∈ shortRow N, g m i q t := by
        apply sum_congr rfl
        intro m _
        calc
          _ = ∑ q ∈ Q, ∑ i ∈ shortRow N, ∑ t ∈ T, g m i q t := sum_comm
          _ = _ := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q ∈ Q, ∑ m ∈ longRow M, ∑ t ∈ T, ∑ i ∈ shortRow N, g m i q t := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  change (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, g m i q t) = _
  rw [hswap]
  apply sum_congr rfl
  intro q hq'
  apply sum_congr rfl
  intro t ht'
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro i _
  unfold g
  simp only [hbKernel, ← Prime.dvd_shift_iff (Nat.mul_pos (hq q hq') (ht t ht'))]
  unfold exactMain
  push_cast
  by_cases h : q*t ∣ m*i+2 <;> by_cases h' : (m*i).Coprime (q*t) <;> simp [h,h'] <;> ring

set_option maxHeartbeats 1000000 in
theorem rowColumn_eq {M N : ℕ} (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) {e : ℕ} (he : 0<e) :
    rowColumn M N Q T α β B F e =
      ∑ q ∈ Q, ∑ m ∈ longRow M,
        ∑ v ∈ range e, if q.Coprime e then α q * (B m:ℂ) *
          (count N T β F e q v m - center N T β F e q v m) else 0 := by
  unfold rowColumn cellSum
  have hswap : (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T,
      (B m:ℂ)*(F i:ℂ)*α q*β t*(if accepted q t i e then (rowKernel q t m i:ℂ) else 0)) =
    ∑ q ∈ Q, ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ t ∈ T,
      (B m:ℂ)*(F i:ℂ)*α q*β t*(if accepted q t i e then (rowKernel q t m i:ℂ) else 0) := by
    calc
      _ = ∑ m ∈ longRow M, ∑ q ∈ Q, ∑ i ∈ shortRow N, ∑ t ∈ T,
          (B m:ℂ)*(F i:ℂ)*α q*β t*(if accepted q t i e then (rowKernel q t m i:ℂ) else 0) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [hswap]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro m _
  by_cases hq : q.Coprime e
  · simp only [ite_eq_left hq,← mul_sum,sum_centered_rows he]
    rw [mul_sum,shortRow,Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Coprime e
    · rw [ite_eq_left hi,mul_sum,inner,Finset.sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases ht : t.Coprime e
      · have hy : accepted q t i e := ⟨hq,hi,ht⟩
        rw [ite_eq_left hy,ite_eq_left ht]
        ring
      · rw [ite_eq_right (fun h : accepted q t i e => ht h.2.2),ite_eq_right ht,mul_zero]
    · rw [ite_eq_right hi]
      exact sum_eq_zero fun t _ => by
        rw [ite_eq_right (fun h : accepted q t i e => hi h.2.1),mul_zero]
  · simp only [ite_eq_right hq,sum_const_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun t _ => by
      rw [ite_eq_right (fun h : accepted q t i e => hq h.1),mul_zero]

end
end Chen1715.High

end PartHighAverage
