import Conjectures.OddPerfect.RedASoleHubAndWindow.RedATwoLifts

/-! One heavy column forces many distinct pure powers of its prime. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

theorem row_strict (h : 1 < P) : StrictMono (cycleSum P) := by
  intro x y hxy
  exact sum_lt_sum (fun i _ => Nat.pow_le_pow_left hxy.le i)
    ⟨1,mem_range.mpr h,by simpa only [pow_one]⟩

theorem pure_power {x : ℕ} (hx : x ≠ 0)
    (h : ¬ ∃ t ∈ x.primeFactors, t ≠ q) :
    x = q ^ x.factorization q := by
  calc
    x = ∏ t ∈ x.primeFactors, t ^ x.factorization t :=
      Nat.prod_primeFactors_pow_factorization hx
    _ = _ := by
      apply prod_eq_single
      · intro t ht hne
        exact (h ⟨t,ht,hne⟩).elim
      · intro hn
        rw [absent_val hn,pow_zero]

theorem many_values {U : Finset ℕ} {k : ℕ} {f : ℕ → ℕ}
    (hi : Set.InjOn f U) (hc : 2*k ≤ U.card) :
    k*k ≤ ∑ p ∈ U, f p := by
  have hs : (U.filter fun p => f p < k).card ≤ k := by
    conv_rhs => rw [← card_range k]
    apply card_le_card_of_injOn f
    · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
    · exact hi.mono (filter_subset _ U)
  have hh := card_filter_add_card_filter_not (s := U) (fun p => f p < k)
  have ht : k ≤ (U.filter fun p => ¬ f p < k).card := by omega
  calc
    _ ≤ _ := Nat.mul_le_mul_right k ht
    _ = ∑ _ ∈ U.filter (fun p => ¬ f p < k), k := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := (sum_le_sum (fun p hp => le_of_not_gt (mem_filter.mp hp).2)).trans
      (sum_le_sum_of_subset (filter_subset _ U))

theorem hub_square (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) (hq : q ∈ m.primeFactors) {k : ℕ}
    (hc : 2*k + 1 + (∑ t ∈ (largeSet P m).erase q, (m/s).factorization t) ≤
      (K.filter fun p => m.factorization p = P-1).card) :
    k*k ≤ (m/s).factorization q := by
  let U := K.filter fun p => m.factorization p = P-1
  let bad := fun p => ∃ t ∈ (outRow m p).primeFactors, t ≠ q
  have hu : U ⊆ m.primeFactors := (filter_subset _ K).trans
    (b.sub.trans (Nat.primeFactors_mono (s_dvd d a) a.pos.ne'))
  have he (p : ℕ) (hp : p ∈ U) : outRow m p = cycleSum P p := by
    rw [outRow,(mem_filter.mp hp).2,Nat.sub_add_cancel b.prime.pos]
    rfl
  let Z := insert r ((largeSet P m).erase q)
  have ht : ∀ p ∈ U.filter bad, ∃ t ∈ Z, t.Prime ∧ t ∣ outRow m p := by
    intro p h
    obtain ⟨hp,t,ht,hne⟩ := mem_filter.mp h
    obtain ⟨pt,hd,_⟩ := Nat.mem_primeFactors.mp ht
    refine ⟨t,?_,pt,hd⟩
    have hs : t ∣ sig m := by
      rw [row_prod a.pos]
      exact hd.trans (dvd_prod_of_mem (outRow m) (hu hp))
    rw [paid_balance d a] at hs
    rcases pt.dvd_mul.mp hs with hl|hr
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pt d.hr).mp hl))
    have hm := hr.trans (Nat.div_dvd_of_dvd (s_dvd d a))
    refine mem_insert_of_mem (mem_erase.mpr ⟨hne,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pt,hm,a.pos.ne'⟩,?_⟩⟩)
    rw [he p hp] at hd
    rcases prime_length_output b.prime pt (Nat.prime_of_mem_primeFactors (hu hp)) hd with h|h
    · omega
    · have := Nat.le_of_dvd (show 0 < t-1 by have := pt.one_lt; omega) h
      omega
  have hrm : ¬r ∣ m := fun h =>
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,d.hr,d.hrn,h⟩ a.cop
  have hr0 := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ r ∣ m/s from fun h => hrm (h.trans (Nat.div_dvd_of_dvd (s_dvd d a))))
  have hpos := Nat.div_pos (Nat.le_of_dvd a.pos (s_dvd d a)) d.hs
  have hrne (t : ℕ) (h : t ∈ m.primeFactors) : t ≠ r := by
    rintro rfl
    exact hrm (Nat.dvd_of_mem_primeFactors h)
  have hval (t : ℕ) (h : t ∈ m.primeFactors) :
      (sig m).factorization t = (m/s).factorization t := by
    rw [paid_balance d a,Nat.factorization_mul d.hr.ne_zero hpos.ne',d.hr.factorization,
      Finsupp.add_apply,Finsupp.single_eq_of_ne (hrne t h),zero_add]
  have hb := incidence a.pos ((filter_subset bad U).trans hu) ht
  have hsub : (largeSet P m).erase q ⊆ m.primeFactors :=
    (erase_subset _ _).trans (filter_subset _ _)
  have hrt : r ∉ (largeSet P m).erase q := fun h => hrm (Nat.dvd_of_mem_primeFactors (hsub h))
  have hv : (sig m).factorization r = 1 := by
    rw [paid_balance d a,Nat.factorization_mul d.hr.ne_zero hpos.ne',d.hr.factorization,
      Finsupp.add_apply,Finsupp.single_eq_same,hr0,add_zero]
  unfold Z at hb
  rw [sum_insert hrt,hv,sum_congr rfl (fun t h => hval t (hsub h))] at hb
  change (U.filter bad).card ≤ 1 + (∑ t ∈ (largeSet P m).erase q, (m/s).factorization t) at hb
  let V := U.filter fun p => ¬bad p
  have hcard : 2*k ≤ V.card := by
    change 2*k+1+_ ≤ U.card at hc
    have := card_filter_add_card_filter_not (s := U) bad
    unfold V
    omega
  have hvu : V ⊆ U := filter_subset _ _
  have eqv (p : ℕ) (hp : p ∈ V) :
      cycleSum P p = q ^ (outRow m p).factorization q := by
    rw [← he p (hvu hp)]
    exact pure_power (lt_trans Nat.zero_lt_one (row_gt (hu (hvu hp)))).ne' (mem_filter.mp hp).2
  have hi : Set.InjOn (fun p => (outRow m p).factorization q) V := by
    intro x hx y hy hxy
    apply (row_strict b.prime.one_lt).injective
    rw [eqv x hx,eqv y hy]
    exact congrArg (fun k => q^k) hxy
  rw [← hval q hq,row_prod a.pos,Nat.factorization_prod_apply
    (fun p hp => (lt_trans Nat.zero_lt_one (row_gt hp)).ne')]
  exact (many_values hi hcard).trans (sum_le_sum_of_subset (hvu.trans hu))

theorem sole_large_hub (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) (hq : q ∈ m.primeFactors)
    (hk : (2*j+5)*C ≤ K.card) (ho : 2*(oddSet s).card ≤ C) (hC : 0 < C)
    (honly : ∀ t ∈ largeSet P m, t ≠ q → raisedAt s m t = 0) :
    (j*C)*(j*C) ≤ (m/s).factorization q := by
  apply hub_square d a b hq
  have he := sum_le_sum (s := (largeSet P m).erase q) fun p _ => gain_compare_val (s_dvd d a) p
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,
    sum_eq_zero (fun p hp => honly p (mem_erase.mp hp).2 (mem_erase.mp hp).1),zero_add] at he
  have h1 := he.trans (card_le_card inter_subset_right)
  have hsub : (K.filter fun t => ¬ m.factorization t = P-1) ⊆ {q} := by
    intro t ht
    obtain ⟨ht,hne⟩ := mem_filter.mp ht
    apply mem_singleton.mpr
    by_contra hx
    have hts := b.sub ht
    have hg := honly t (mem_filter.mpr
      ⟨Nat.primeFactors_mono (s_dvd d a) a.pos.ne' hts,b.big t ht⟩) hx
    have hle : s.factorization t ≤ m.factorization t :=
      (Nat.factorization_le_iff_dvd d.hs.ne' a.pos.ne').mpr (s_dvd d a) t
    unfold raisedAt at hg
    rw [cover_val hts] at hg
    obtain ⟨v,hv⟩ := b.prime.even_sub_one (ne_of_gt b.lower)
    have := b.old t ht
    omega
  have h2 := card_le_card hsub
  rw [card_singleton] at h2
  have h3 := card_filter_add_card_filter_not (s := K) (fun t => m.factorization t = P-1)
  linarith only [h1,h2,h3,hk,ho,hC]

end
end RedAMulti

