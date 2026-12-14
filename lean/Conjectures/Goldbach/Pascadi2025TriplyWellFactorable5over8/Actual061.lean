import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve034

-- Fixed-residue adaptation of ActualRows, ActualEnergy, ActualEntry, ActualLoss, ActualCollect.
section SourceActualRows

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

def spoiled (a : ℕ) (w : ℝ) (q m i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ i*(m*i-a) ∧ w ≤ (p:ℝ) ∧ j ≡ i [MOD q*p]

lemma hit_dvd {a d m i : ℕ} (h : hit a d m i) : d ∣ m*i-a := by
  exact (Nat.ModEq.symm h).dvd'

lemma hit_cp {a m i d : ℕ} (had : d.Coprime a) (h : hit a d m i) :
    (m*i).Coprime d := by
  change m*i % d = a % d at h
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,h,← Nat.gcd_rec]
  exact had.gcd_eq_one

lemma hit_pair {a m i j d : ℕ} (had : d.Coprime a) (hi : hit a d m i)
    (hj : hit a d m j) : j ≡ i [MOD d] := by
  exact Nat.ModEq.cancel_left_of_coprime
    ((hit_cp had hi).of_dvd_left (dvd_mul_right m i)).symm.gcd_eq_one
    (Nat.ModEq.trans hj (Nat.ModEq.symm hi))

lemma spoiled_of_hits {a q t u i j m : ℕ} {w : ℝ} (hqi : hit a (q*t) m i)
    (hqj : hit a (q*u) m j) (haq : q.Coprime a) (hat : t.Coprime a) (hau : u.Coprime a)
    (hto : Odd t) (huo : Odd u) (hi : 1 < i) (hir : RoughAt w i) (htr : RoughAt w t)
    (hbad : ¬ (pairCond q i j ∧ modCond i j t u)) :
    spoiled a w q m i j := by
  have hiq : hit a q m i := Nat.ModEq.of_dvd (dvd_mul_right q t) hqi
  have hjq : hit a q m j := Nat.ModEq.of_dvd (dvd_mul_right q u) hqj
  have hq := hit_pair haq hiq hjq
  by_cases hij : i.Coprime j
  · have hne : i ≠ j := by
      rintro rfl
      have hh : i = 1 := by simpa using hij
      omega
    have hit₁ := (hit_cp (haq.mul_left hat) hqi).of_dvd (dvd_mul_left i m) (dvd_mul_left t q)
    have hit₂ := (hit_cp (haq.mul_left hau) hqj).of_dvd (dvd_mul_left j m) (dvd_mul_left u q)
    have htu : ¬ t.Coprime u := fun h => hbad ⟨⟨hne,hij,hq.symm⟩,⟨h,hto,huo,hit₁,hit₂⟩⟩
    obtain ⟨p,hp,hpt,hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp htu
    have hpt' : hit a (q*p) m i := Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left q hpt) hqi
    have hpu' : hit a (q*p) m j := Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left q hpu) hqj
    have hqp := hit_pair (haq.mul_left (hat.of_dvd_left hpt)) hpt' hpu'
    exact ⟨p,hp,dvd_mul_of_dvd_right ((dvd_mul_left p q).trans (hit_dvd hpt')) i,
      htr p hp hpt,hqp⟩
  · obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hij
    refine ⟨p,hp,dvd_mul_of_dvd_left hpi _,hir p hp hpi,?_⟩
    have hiq' := (hit_cp haq hiq).of_dvd_left (dvd_mul_left i m)
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hiq'.of_dvd_left hpi).symm).mp
      ⟨hq,hpj.modEq_zero_nat.trans hpi.zero_modEq_nat⟩

end Pascal.Actual
end

end SourceActualRows

section SourceActualEnergy

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

def hits (a : ℕ) (T : Finset ℕ) (q m i : ℕ) : Finset ℕ :=
  T.filter (fun t => hit a (q*t) m i)

def entry (a : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (q m i j : ℕ) : ℂ :=
  ∑ t ∈ hits a T q m i, ∑ u ∈ hits a T q m j,
    if g q i j t u then ((F i:ℂ)*β t) * conj ((F j:ℂ)*β u) else 0

def energy (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
  ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) *
    ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), entry a T β F g q m i j

def retained (q i j t u : ℕ) : Prop := pairCond q i j ∧ modCond i j t u

lemma exact_energy (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    smooth M (count a N T β F q) (count a N T β F q) =
    energy a M N T β F q (fun _ _ _ _ _ => True) := by
  unfold smooth energy
  refine sum_congr rfl fun m _ => congrArg (_ * ·) ?_
  have h : count a N T β F q m =
      ∑ i ∈ Ioc N (2*N), ∑ t ∈ hits a T q m i, (F i:ℂ)*β t := by
    simp only [count,hits,sum_filter]
  rw [h]
  simp only [map_sum,entry,ite_true,sum_mul_sum]

lemma swap_sums {α β : Type} (A : Finset α) (B : Finset β) (f : α → β → ℂ) (w : α → ℂ) :
    ∑ a ∈ A, w a * ∑ b ∈ B, f a b = ∑ b ∈ B, ∑ a ∈ A, w a * f a b := by
  simp only [mul_sum]
  rw [sum_comm]

lemma kept_energy (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    energy a M N T β F q retained = weightedPairs N T β F q (pairCount a M) := by
  unfold energy weightedPairs
  rw [swap_sums]
  refine sum_congr rfl fun i _ => ?_
  rw [swap_sums]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : pairCond q i j
  · rw [ite_eq_left h]
    have aux (P : Prop) [Decidable P] (G : ℕ → ℂ) :
        (if P then ∑ u ∈ T, G u else 0) =
        ∑ u ∈ T, if P then G u else 0 := by by_cases hP : P <;> simp [hP]
    simp only [entry,retained,h,true_and,hits,sum_filter,aux]
    rw [swap_sums,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [swap_sums,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases htu : modCond i j t u
    · simp only [htu,ite_true,pairCount,sum_filter,mul_sum]
      refine sum_congr rfl fun m _ => ?_
      by_cases h1 : hit a (q*t) m i <;> by_cases h2 : hit a (q*u) m j <;>
        simp [h1,h2]; ring
    · simp [htu]
  · simp [h,entry,retained]

end Pascal.Actual
end

end SourceActualEnergy

section SourceActualEntry

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

def tau (z : ℕ) : ℝ := z.divisors.card

lemma tau_nn (z : ℕ) : 0 ≤ tau z := Nat.cast_nonneg _

lemma tau_mono {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : tau a ≤ tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' h))

lemma shifted_pos {a N i m : ℕ} (hNa : a ≤ N) (hm : 0 < m) (hi : i ∈ Ioc N (2*N)) :
    0 < m*i-a := Nat.sub_pos_of_lt <| (hNa.trans_lt (mem_Ioc.mp hi).1).trans_le
      (Nat.le_mul_of_pos_left _ hm)

def size (a H J z : ℕ) : ℝ := (log H*tau z)^6 * tau (z-a)^J

def losses (a H J : ℕ) (w : ℝ) (q m i j : ℕ) : ℝ :=
  if q ∣ m*i-a ∧ spoiled a w q m i j then (tau (m*i-a) * size a H J (m*i))^2 else 0

lemma losses_nn (a H J : ℕ) (w : ℝ) (q m i j : ℕ) :
    0 ≤ losses a H J w q m i j := by unfold losses; split <;> positivity

lemma size_nn (a H J z : ℕ) : 0 ≤ size a H J z := by
  exact mul_nonneg (by positivity) (pow_nonneg (tau_nn _) _)

lemma hits_card (T : Finset ℕ) {a m i : ℕ} (q : ℕ) (hp : 0 < m*i-a) :
    ((hits a T q m i).card:ℝ) ≤ tau (m*i-a) := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro t ht
  exact Nat.mem_divisors.mpr ⟨(dvd_mul_left t q).trans (hit_dvd (mem_filter.mp ht).2),hp.ne'⟩

lemma hits_size {a H N K J R S q m i t : ℕ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S J K β)
    (hNa : a ≤ N) (hm : 0 < m) (hi : i ∈ Ioc N (2*N))
    (ht : t ∈ hits a (bulkT R S) q m i) : ‖(F i:ℂ)*β t‖ ≤ size a H J (m*i) := by
  have hi' : 0 < i := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have ht' := (mem_filter.mp ht).1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul ((hF.size i hi).trans ?_) ((hβ.size t ht').trans ?_) (by positivity)
    (pow_nonneg (mul_nonneg (log_natCast_nonneg _) (tau_nn _)) _)
  · exact pow_le_pow_left₀ (mul_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (tau_mono (Nat.mul_pos hm hi') (dvd_mul_left i m))
        (log_natCast_nonneg _)) _
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (tau_mono (shifted_pos hNa hm hi) ((dvd_mul_left t q).trans (hit_dvd (mem_filter.mp ht).2))) _

lemma retained_symm {q i j t u : ℕ} (h : retained q i j t u) :
    retained q j i u t :=
  ⟨⟨Ne.symm h.1.1,h.1.2.1.symm,h.1.2.2.symm⟩,
    ⟨h.2.1.symm,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩⟩

lemma entry_norm {a H N K J R S q m i j : ℕ} {w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S J K β) (hf : w ≤ log H ^ K)
    (hq : q.Coprime a) (ha : ∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a)
    (hN : 0 < N) (hNa : a ≤ N) (hm : 0 < m)
    (hi : i ∈ Ioc N (2*N)) (hj : j ∈ Ioc N (2*N)) :
    ‖entry a (bulkT R S) β F (fun _ _ _ _ _ => True) q m i j -
      entry a (bulkT R S) β F retained q m i j‖ ≤
      losses a H J w q m i j + losses a H J w q m j i := by
  let U := fun i t => (F i:ℂ)*β t
  let T := bulkT R S
  let D := fun i j => q ∣ m*i-a ∧ spoiled a w q m i j
  have hpos := add_nonneg (losses_nn a H J w q m i j) (losses_nn a H J w q m j i)
  simp only [entry,ite_true,← sum_sub_distrib]
  by_cases hd : D i j ∧ D j i
  · have hmj := size_nn a H J (m*j)
    have hmi := size_nn a H J (m*i)
    have hnn : 0 ≤ size a H J (m*i)*size a H J (m*j) := mul_nonneg hmi hmj
    unfold losses
    rw [ite_eq_left hd.1,ite_eq_left hd.2]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans (b := ∑ _t ∈ hits a T q m i,
      ∑ _s ∈ hits a T q m j, size a H J (m*i)*size a H J (m*j))
    · refine sum_le_sum fun t ht => (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      split
      · simpa using hnn
      · rw [sub_zero,norm_mul,RCLike.norm_conj]
        exact mul_le_mul (hits_size hF hβ hNa hm hi ht) (hits_size hF hβ hNa hm hj hs)
          (norm_nonneg _) hmi
    · simp only [sum_const,nsmul_eq_mul]
      calc
        _ ≤ tau (m*i-a) * (tau (m*j-a) * (size a H J (m*i)*size a H J (m*j))) :=
          mul_le_mul (hits_card _ q (shifted_pos hNa hm hi))
            (mul_le_mul_of_nonneg_right (hits_card _ q (shifted_pos hNa hm hj)) hnn)
            (mul_nonneg (Nat.cast_nonneg _) hnn) (tau_nn _)
        _ ≤ _ := by
          nlinarith only [sq_nonneg (tau (m*i-a)*size a H J (m*i) - tau (m*j-a)*size a H J (m*j)),
            sq_nonneg (tau (m*i-a)*size a H J (m*i)),sq_nonneg (tau (m*j-a)*size a H J (m*j))]
  · suffices hz : ∀ t ∈ hits a T q m i, ∀ s ∈ hits a T q m j,
        U i t * conj (U j s) - (if retained q i j t s then U i t * conj (U j s) else 0) = 0 by
      rw [sum_eq_zero (fun t ht => sum_eq_zero (hz t ht)),norm_zero]
      exact hpos
    intro t ht s hs
    by_cases h : retained q i j t s
    · simp [h]
    by_cases hfi : F i = 0
    · simp [U,hfi,h]
    by_cases hfj : F j = 0
    · simp [U,hfj,h]
    by_cases hbt : β t = 0
    · simp [U,hbt,h]
    by_cases hbs : β s = 0
    · simp [U,hbs,h]
    obtain ⟨htT,hti⟩ := mem_filter.mp ht
    obtain ⟨hsT,hsj⟩ := mem_filter.mp hs
    have hto := (mem_filter.mp htT).2
    have hso := (mem_filter.mp hsT).2
    have hr (k) (hk : k ∈ Ioc N (2*N)) (hn : F k ≠ 0) : RoughAt w k :=
      fun p hp hd => hf.trans (hF.rough k hk hn p hp hd)
    have hc (t) (ht : t ∈ T) (hn : β t ≠ 0) : RoughAt w t :=
      fun p hp hd => hf.trans (hβ.rough t ht hn p hp hd)
    exact (hd ⟨⟨(dvd_mul_right q t).trans (hit_dvd hti),
      spoiled_of_hits hti hsj hq (ha t htT hbt) (ha s hsT hbs) hto hso
        (lt_of_le_of_lt hN (mem_Ioc.mp hi).1) (hr i hi hfi) (hc t htT hbt) h⟩,
      ⟨(dvd_mul_right q s).trans (hit_dvd hsj),
        spoiled_of_hits hsj hti hq (ha s hsT hbs) (ha t htT hbt) hso hto
          (lt_of_le_of_lt hN (mem_Ioc.mp hj).1) (hr j hj hfj) (hc s hsT hbs)
          (fun h' => h (retained_symm h'))⟩⟩).elim

end Pascal.Actual
end

end SourceActualEntry

section SourceActualLoss

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

lemma tau_mul_le (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [← Nat.cast_mul,Nat.divisors_mul]
  exact Nat.cast_le.mpr card_mul_le

def badRow (a : ℕ) (w : ℝ) (q m i N : ℕ) :=
  (Ioc N (2*N)).filter (fun j => spoiled a w q m i j)

lemma badRow_le {w : ℝ} {a i m q Q N : ℕ} (hi : i ∈ Ioc N (2*N)) (hm : 0 < m)
    (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hq : Q ≤ q) (hgeom : (Q:ℝ)*w ≤ N) :
    ((badRow a w q m i N).card:ℝ) ≤ tau (m*i) * tau (m*i-a) * (3*N/(Q*w)) := by
  have hi' := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have hp := shifted_pos hNa hm hi
  have hcount : ((badRow a w q m i N).card:ℝ) ≤
      tau (i*(m*i-a)) * (((2*N:ℕ):ℝ)/((q:ℝ)*w)+1) := by
    apply DistributionSieve.High.rough_row_card (i := i) (Nat.mul_pos hi' hp) (hQ.trans_le hq) hw
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2,h⟩
  have ht := (tau_mul_le i (m*i-a)).trans (mul_le_mul_of_nonneg_right
    (tau_mono (Nat.mul_pos hm hi') (dvd_mul_left i m)) (tau_nn _))
  refine hcount.trans (mul_le_mul ht ?_ (by positivity) (mul_nonneg (tau_nn _) (tau_nn _)))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 2*(N:ℝ)/(Q*w)+1 := by gcongr
    _ ≤ _ := by
      rw [← le_sub_iff_add_le',← sub_div,← sub_mul]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hgeom])

lemma row_le {a H J Q N m i q : ℕ} {w : ℝ} (hi : i ∈ Ioc N (2*N)) (hm : 0 < m)
    (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hq : Q ≤ q) (hgeom : (Q:ℝ)*w ≤ N) :
    ∑ j ∈ Ioc N (2*N), losses a H J w q m i j ≤
      if q ∣ m*i-a then tau (m*i) * tau (m*i-a) * (3*N/(Q*w)) *
        (tau (m*i-a)*size a H J (m*i))^2 else 0 := by
  by_cases h : q ∣ m*i-a
  · simp only [losses,h,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (badRow_le hi hm hNa hQ hw hq hgeom) (sq_nonneg _)
  · simp [losses,h]

lemma multiplicity_le {ι : Type} [DecidableEq ι] {Q B z : ℕ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) (hz : 0 < z) {C : ℝ} (hC : 0 ≤ C) :
    (∑ b ∈ I,∑ q ∈ mods b, if q ∣ z then C else 0) ≤ tau z * (tau z ^ B * C) := by
  let U := (Icc Q (2*Q)).filter (fun q => q ∣ z)
  have hd : (U.card:ℝ) ≤ tau z := Nat.cast_le.mpr (card_le_card
    (fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hz.ne'⟩))
  calc
    _ = ∑ b ∈ I, ∑ q ∈ Icc Q (2*Q), if q ∈ mods b then (if q ∣ z then C else 0) else 0 := by
      refine sum_congr rfl fun b hb => ?_
      symm
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
    _ = ∑ q ∈ U, ((I.filter (fun b => q ∈ mods b)).card:ℝ)*C := by
      rw [sum_comm]
      unfold U
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      split <;> simp
    _ ≤ ∑ _q ∈ U, tau z ^ B * C := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ hC
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      exact (hmult q h₁).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hz h₂) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd (mul_nonneg (pow_nonneg (tau_nn _) _) hC)

lemma sum_losses_le {ι : Type} [DecidableEq ι] {a H J B Q N m i : ℕ} {w : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hi : i ∈ Ioc N (2*N)) (hm : 0 < m)
    (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hgeom : (Q:ℝ)*w ≤ N) :
    (∑ b ∈ I, ∑ q ∈ mods b, ∑ j ∈ Ioc N (2*N), losses a H J w q m i j) ≤
      (3*N/(Q*w) * log H ^ 12) * (tau (m*i)^13 * tau (m*i-a)^(2*J+B+4)) := by
  refine (sum_le_sum fun b hb => sum_le_sum fun q hq => row_le hi hm hNa hQ hw
    (mem_Icc.mp (hW b hb hq)).1 hgeom).trans ?_
  have ht := tau_nn (m*i)
  have hu := tau_nn (m*i-a)
  refine (multiplicity_le I mods hW hmult (shifted_pos hNa hm hi) (by positivity)).trans_eq ?_
  unfold size
  rw [pow_add,pow_add,mul_comm 2 J,pow_mul]
  ring

end Pascal.Actual
end

end SourceActualLoss

section SourceActualCollect

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

lemma norm_weighted {ι : Type} (I : Finset ι) (g f f' : ι → ℂ)
    (h : ∀ i ∈ I, ‖g i‖ ≤ 1) :
    ‖(∑ i ∈ I, g i * f i) - (∑ i ∈ I, g i * f' i)‖ ≤
      ∑ i ∈ I, ‖f i - f' i‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i hi)

lemma bump_norm (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma two_rows {a H J N R S q m K : ℕ} {w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S J K β) (hf : w ≤ log H ^ K)
    (hq : q.Coprime a) (ha : ∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a)
    (hN : 0 < N) (hNa : a ≤ N) (hm : 0 < m) :
    ‖(∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      entry a (bulkT R S) β F (fun _ _ _ _ _ => True) q m i j) -
      ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), entry a (bulkT R S) β F retained q m i j‖ ≤
    2 * ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses a H J w q m i j := by
  simp only [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => entry_norm hF hβ hf hq ha hN hNa hm hi hj)).trans_eq ?_
  simp only [sum_add_distrib]
  rw [two_mul (∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses a H J w q m i j)]
  exact congrArg (fun x => (∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses a H J w q m i j) + x) sum_comm

lemma sum_comm_groups {ι : Type} (I : Finset ι) (mods : ι → Finset ℕ)
    (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ b ∈ I,∑ q ∈ mods b,∑ s ∈ S,f q s) =
      ∑ s ∈ S,∑ b ∈ I,∑ q ∈ mods b,f q s := by
  have h (b : ι) : (∑ q ∈ mods b,∑ s ∈ S,f q s) = ∑ s ∈ S,∑ q ∈ mods b,f q s := sum_comm
  simp_rw [h]
  rw [sum_comm]

lemma all_moduli {ι : Type} [DecidableEq ι] {a H J B Q M N R S K : ℕ} {w : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) (hq : ∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a)
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (β : ι → ℕ → ℂ) (F : ℕ → ℝ)
    (hβ : ∀ b ∈ I, ColumnWeight H R S J K (β b))
    (ha : ∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a)
    (hF : ShortWeight H N K F) (hf : w ≤ log H ^ K)
    (hN : 0 < N) (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hgeom : (Q:ℝ)*w ≤ N) :
    (∑ b ∈ I, ∑ q ∈ mods b,
      ‖smooth M (count a N (bulkT R S) (β b) F q) (count a N (bulkT R S) (β b) F q) -
        weightedPairs N (bulkT R S) (β b) F q (pairCount a M)‖) ≤
    2 * ((3*N/(Q*w) * log H ^ 12) *
      ∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), tau (m*i)^13 * tau (m*i-a)^(2*J+B+4)) := by
  simp only [exact_energy,← kept_energy,energy]
  refine (sum_le_sum fun b hb => sum_le_sum fun q hq' =>
    (norm_weighted _ _ _ _ (fun _ _ => bump_norm _)).trans
      (sum_le_sum fun m hm => two_rows hF (hβ b hb) hf (hq b hb q hq') (ha b hb)
        hN hNa (mem_Icc.mp hm).1)).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm_groups,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm_groups,mul_sum]
  exact sum_le_sum fun i hi => sum_losses_le I mods hW hmult hi
    (mem_Icc.mp hm).1 hNa hQ hw hgeom

end Pascal.Actual
end

end SourceActualCollect
