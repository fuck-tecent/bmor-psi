import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JMass
import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JOptimal
open Real Finset RootPrime
open scoped Classical
noncomputable section
namespace RootPrime
variable {p : ℕ} {s : Finset ℕ}
-- Reuse of our CoinRoot11/Euler module, including the totient cost.
lemma miss (hp : p.Prime) (hs : V s) (hm : p ∉ s) : ¬ p ∣ D s := by
  induction s using Finset.induction_on with
  | empty => simpa [D] using hp.not_dvd_one
  | @insert q s hq ih =>
    rw [D,prod_insert hq,hp.dvd_mul]
    simp only [mem_insert,not_or] at hm
    exact not_or.mpr ⟨fun hd => hm.1 ((Nat.prime_dvd_prime_iff_eq hp
      (hs q (mem_insert_self _ _)).1).mp hd),ih (hs.mono (subset_insert _ _)) hm.2⟩

lemma phi (hs : V s) : ((D s).totient:ℝ)=∏ p ∈ s, ((p:ℝ)-1) := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert p s h ih =>
    have h' := hs.mono (subset_insert p s)
    have hp := (hs p (mem_insert_self _ _)).1
    rw [show D (insert p s) = p*D s by rw [D,D,prod_insert h],
      Nat.totient_mul_of_prime_of_not_dvd hp (miss hp h' h),Nat.cast_mul,ih h',prod_insert h,
      Nat.cast_sub hp.pos,Nat.cast_one]

lemma sum_cost (x : ℝ) : (∑ t ∈ small x, w t/((D t).totient:ℝ)) ≤ J := by
  let u := fun p : ℕ => (5/(p:ℝ))/((p:ℝ)-1)
  apply le_trans (b:=∑ t ∈ (P x).powerset, w t/((D t).totient:ℝ))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun t _ _ => div_nonneg (wn t) (Nat.cast_nonneg _))
  have e : (∑ t ∈ (P x).powerset, w t/((D t).totient:ℝ)) = ∏ p ∈ P x, (1+u p) := by
    rw [prod_one_add]
    refine sum_congr rfl fun t ht => ?_
    rw [phi ((valid x).mono (mem_powerset.mp ht)),w,←prod_div_distrib]
  rw [e]
  have hc := (Real.summable_one_div_nat_pow.mpr (show 1<2 by decide)).sum_le_tsum
    (P x) (fun p _ => by positivity)
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤10)))
  rw [mul_sum,Real.exp_sum]
  have hp (p : ℕ) (h : p ∈ P x) : (5:ℝ)≤p := by exact_mod_cast (valid x p h).2
  apply prod_le_prod₀
  · intro p h
    have ht : 0<(p:ℝ)-1 := by linarith [hp p h]
    unfold u
    positivity
  intro p h
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_comm]
  apply add_le_add_left
  have hh := hp p h
  have ht : 0<(p:ℝ)-1 := by linarith
  unfold u
  field_simp
  linarith

end RootPrime
namespace JT
variable {T S : Finset ℕ} {y : ℝ} {h : ℕ → ℝ}

lemma fs (hs : S ∈ fam T y) : S ⊆ T := mem_powerset.mp (mem_filter.mp hs).1
lemma fe (T : Finset ℕ) (hy : 0<y) : ∅ ∈ fam T y := by
  simp [fam,D,one_le_exp_iff,hy.le]

lemma family_card (ht : T ⊆ pool y) : ((fam T y).card:ℝ) ≤ exp (12*y) := by
  have hv := (valid _).mono ht
  have hc : (fam T y).card ≤ (Icc 1 ⌊exp (12*y)⌋₊).card := by
    apply card_le_card_of_injOn D
    · intro S hs
      exact mem_Icc.mpr ⟨dpos (hv.mono (fs hs)),Nat.le_floor (mem_filter.mp hs).2⟩
    intro S hs U hu he
    have sub (A B : Finset ℕ) (ha : A⊆T) (hb : B⊆T) (hd : D A = D B) : A⊆B := by
      intro p hp
      by_contra hn
      apply miss (hv _ (ha hp)).1 (hv.mono hb) hn
      rw [← hd]
      exact dvd_prod_of_mem _ hp
    exact Subset.antisymm (sub _ _ (fs hs) (fs hu) he) (sub _ _ (fs hu) (fs hs) he.symm)
  simp [Nat.card_Icc] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)

lemma error_cost (ht : T ⊆ pool y) {c : Finset ℕ → ℝ} (hc : ∀ S ∈ fam T y, |c S|≤1) :
    (∑ B ∈ fam T y, ∑ C ∈ fam T y, |c B * c C| * (3 : ℝ)^(B ∪ C).card) ≤ exp (48*y) := by
  let z := exp (12*y)
  have hv := (valid _).mono ht
  apply le_trans (b:= ∑ _B ∈ fam T y, ∑ _C ∈ fam T y, z*z)
  · refine sum_le_sum fun B hb => sum_le_sum fun C hd => ?_
    have hn : 3^(B∪C).card ≤ D B*D C := by
      apply le_trans (b:=D (B∪C))
      · rw [←prod_const]
        exact prod_le_prod fun p hp => (by decide : 3≤5).trans (hv p (union_subset (fs hb) (fs hd) hp)).2
      have hu : D (B∪C)*D (B∩C)=D B*D C := prod_union_inter
      rw [←hu]
      exact Nat.le_mul_of_pos_right _ (dpos (hv.mono ((inter_subset_left).trans (fs hb))))
    have hr : (3:ℝ)^(B∪C).card ≤ (D B:ℝ)*(D C:ℝ) := by exact_mod_cast hn
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hc _ hb) (hc _ hd) (abs_nonneg _) zero_le_one) (by positivity))
    rw [one_mul,one_mul]
    exact hr.trans (mul_le_mul (mem_filter.mp hb).2 (mem_filter.mp hd).2 (by positivity) (exp_pos _).le)
  simp only [sum_const,nsmul_eq_mul]
  apply le_trans (b:=z * (z * (z*z)))
  · have hz := family_card ht
    have hp : 0<z := exp_pos _
    exact mul_le_mul hz (mul_le_mul_of_nonneg_right hz (by positivity)) (by positivity) hp.le
  unfold z
  rw [←exp_add,←exp_add,←exp_add]
  apply le_of_eq
  ring_nf

lemma sel (hy : 0<y) (ht : T ⊆ pool y) (ha : good T h) :
    ∃ c : Finset ℕ → ℝ, c ∅ = 1 ∧ (∀ S ∈ fam T y, |c S| ≤ 1) ∧
    (∑ B ∈ fam T y, ∑ C ∈ fam T y, c B * c C * ∏ l ∈ B ∪ C, h l) ≤ 2*main T h := by
  have hv := (valid _).mono ht
  have hd (S : Finset ℕ) (hs : S∈fam T y) (U : Finset ℕ) (hu : U⊆S) : U∈fam T y := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (hu.trans (fs hs)), le_trans ?_ (mem_filter.mp hs).2⟩
    exact Nat.cast_le.mpr (Nat.le_of_dvd (dpos (hv.mono (fs hs))) (prod_dvd_prod_of_subset _ _ _ hu))
  have hg : 0 < ∑ S ∈ fam T y, odds h S := sum_pos (fun S hs =>
    prod_pos fun p hp => div_pos (ha _ (fs hs hp)).1 (sub_pos.mpr (ha _ (fs hs hp)).2.1)) ⟨∅,fe _ hy⟩
  have hl : 1/(∑ S ∈ fam T y, odds h S) ≤ 2*main T h := by
    rw [div_le_iff₀ hg]
    linarith only [den_lower hy ht ha]
  have opt := optimal T (fam T y) h (fe _ hy) (filter_subset _ _) hd (fun p hp => ⟨(ha _ hp).1,(ha _ hp).2.1⟩)
  exact ⟨_,opt.2.1,opt.2.2.2.1,opt.2.2.1.le.trans hl⟩

end JT
