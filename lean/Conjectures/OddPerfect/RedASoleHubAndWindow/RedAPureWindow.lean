import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAPair

/-! Expose the pure rows of the heavy-column argument and use their order.
The incidence subargument follows RedAHeavyHub.hub_square. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

theorem sole_pure_rows (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) (hk : (2*j+5)*C ≤ K.card)
    (ho : 2*(oddSet s).card ≤ C) (hC : 0 < C)
    (honly : ∀ t ∈ largeSet P m, t ≠ q → raisedAt s m t = 0) :
    ∃ V ⊆ K, 2*(j*C) ≤ V.card ∧
      ∀ t ∈ V, ∃ k : ℕ, 0 < k ∧ cycleSum P t = q^k := by
  have hc : 2*(j*C) + 1 + (∑ t ∈ (largeSet P m).erase q, (m/s).factorization t) ≤
      (K.filter fun p => m.factorization p = P-1).card := by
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
  have hcard : 2*(j*C) ≤ V.card := by
    change 2*(j*C)+1+_ ≤ U.card at hc
    have := card_filter_add_card_filter_not (s := U) bad
    unfold V
    omega
  have hvu : V ⊆ U := filter_subset _ _
  have eqv (p : ℕ) (hp : p ∈ V) :
      cycleSum P p = q ^ (outRow m p).factorization q := by
    rw [← he p (hvu hp)]
    exact pure_power (lt_trans Nat.zero_lt_one (row_gt (hu (hvu hp)))).ne' (mem_filter.mp hp).2
  refine ⟨V,hvu.trans (filter_subset _ _),hcard,fun t ht =>
    ⟨_,?_,eqv t ht⟩⟩
  have hgt := row_gt (hu (hvu ht))
  rw [he t (hvu ht),eqv t ht] at hgt
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hgt
  omega

theorem pure_order {t k : ℕ} (pp : P.Prime) (hP : 2 < P) (pt : t.Prime)
    (hPt : P ≤ t) (pq : q.Prime) (hk : 0 < k) (he : cycleSum P t = q^k) :
    P ∣ q-1 ∧ 2*P < q := by
  have hd : q ∣ cycleSum P t := he.symm ▸ dvd_pow_self q hk.ne'
  have hne : q ≠ P := by
    rintro rfl
    let : Fact q.Prime := ⟨pq⟩
    have hlt := pt.one_lt
    have hmul : cycleSum q t * (t-1) = t^q-1 := by
      simpa only [cycleSum] using geom_sum_mul_of_one_le hlt.le q
    have hv : q ∣ t^q-1 := hmul ▸ dvd_mul_of_dvd_left hd (t-1)
    have hpow := one_lt_pow₀ hlt pq.ne_zero
    have h1 : q ∣ t-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hpow.le,Nat.cast_pow,
        ZMod.pow_card,Nat.cast_one] at hv
      rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,Nat.cast_one]
    have hnot : ¬q ∣ t := by
      intro ht
      have ht' : q ∣ 1 := by simpa only [Nat.sub_sub_self hlt.le] using Nat.dvd_sub ht h1
      exact pq.not_dvd_one ht'
    have hx : (t^q-1).factorization q = (t-1).factorization q + q.factorization q := by
      have h := Nat.multiplicity_pow_sub_pow (pq.odd_of_ne_two (by omega)) hlt h1 hnot pq.ne_zero
      simpa only [Nat.factorization_def _ pq,one_pow] using h
    rw [← hmul,he,Nat.factorization_mul (pow_ne_zero _ pq.ne_zero)
      (Nat.sub_pos_of_lt hlt).ne',Finsupp.add_apply,pq.factorization_pow,
      Finsupp.single_eq_same,pq.factorization_self] at hx
    have hk1 : k = 1 := by omega
    have hl := row_strict pq.one_lt (show 1 < t from hlt)
    rw [he,hk1,pow_one] at hl
    simp [cycleSum] at hl
  have hdiv := (prime_length_output pp pq pt hd).resolve_left hne
  have hpq := Nat.le_of_dvd (show 0 < q-1 by have := pq.one_lt;omega) hdiv
  have h2 := pq.even_sub_one (by omega)
  have he2 : 2*P ∣ q-1 := (Nat.coprime_two_left.mpr (pp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp h2) hdiv
  have := Nat.le_of_dvd (by omega : 0 < q-1) he2
  exact ⟨hdiv,by omega⟩

theorem narrow_pair (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (b : LargeBlock P s K) (hj : 24 ≤ j) (hP : 48*j ≤ P)
    (he : liftSupport s m = {p,q}) (hpq : p < q)
    (hk : (2*j+5)*C ≤ K.card) (ho : 2*(oddSet s).card ≤ C) (hC : 0 < C) :
    p ∈ freshSet s m ∧ ¬ p ∣ n*s ∧ 2*j < p ∧ 37*p < 960*j ∧ p < 26*j ∧
      P ∣ q-1 ∧ 2*P < q ∧ (j*C)^2 ≤ (m/s).factorization q := by
  have hk' : 1 + (oddSet s).card < K.card := by nlinarith
  obtain ⟨hnew,hcop,hlo,_,hl,_⟩ := pair_window d hd room a b hk' hj hP he hpq
  have hq := (mem_filter.mp (show q ∈ liftSupport s m by rw [he]; simp)).1
  have honly : ∀ t ∈ largeSet P m, t ≠ q → raisedAt s m t = 0 := by
    intro t ht hne
    obtain ⟨htm,hpt⟩ := mem_filter.mp ht
    by_contra h
    have hh : (sqCover s).factorization t < m.factorization t := by unfold raisedAt at h; omega
    have hm : t ∈ liftSupport s m := mem_filter.mpr ⟨htm,hh⟩
    rw [he,mem_insert,mem_singleton] at hm
    omega
  obtain ⟨V,hV,hcard,hpure⟩ := sole_pure_rows d a b hk ho hC honly
  obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by positivity : 0 < 2*(j*C)) hcard)
  obtain ⟨k,hk0,hpow⟩ := hpure t ht
  have qp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨hdiv,hbig⟩ := pure_order b.prime b.lower
    (Nat.prime_of_mem_primeFactors (b.sub (hV ht))) (b.big t (hV ht)) qp hk0 hpow
  have h := lift_mass d hd room a hj
  rw [he,sum_pair hpq.ne,loss,ite_eq_right (mem_sdiff.mp hnew).2] at h
  have hj0 : (0:ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hb : loss s q ≤ 1/(96*(j:ℚ)) := by
    apply (loss_le_recip s qp).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (show 96*j ≤ q by omega)
  have low : 37/(960*(j:ℚ)) < 1/(p:ℚ) := by
    have h1 : 47/(960*(j:ℚ)) - 1/(96*(j:ℚ)) = 37/(960*(j:ℚ)) := by ring
    linarith only [h,hb,h1]
  field_simp at low
  have lt : 37*p < 960*j := by exact_mod_cast low
  exact ⟨hnew,hcop,hlo,lt,by omega,hdiv,hbig,pair_heavy d hd room a b hj hP he hpq hk ho hC⟩

end
end RedAMulti

