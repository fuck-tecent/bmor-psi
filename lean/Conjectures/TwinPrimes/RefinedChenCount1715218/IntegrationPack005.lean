import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001
import Conjectures.TwinPrimes.RefinedChenCount1715218.CoverPack003
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack004

open Finset Real ChenCore Dyadic2k.RI
open scoped Classical

namespace Chen1715.Join

noncomputable section

def refined (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      p+2 = r*q ∧ r^500000 ≤ q^357609

def squareLoss (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun p =>
    p = 2 ∨ ∃ r : ℕ, (X:ℝ)^Base.z ≤ r ∧ r^2 ∣ p+2

def alive (X p : ℕ) : Prop :=
  ∀ r ∈ siftPrimes 2 1 ((X:ℝ)^Base.z), ¬ r ∣ p+2

def markCount (X p : ℕ) : ℕ :=
  ((Base.marks X).filter (fun r => r ∣ p+2)).card

def pointBound (X p : ℕ) : ℝ :=
  (if p ∈ refined X then 1 else 0) + (if p ∈ Tail.bad X then 1 else 0) +
    (if p ∈ Cover.sourcePrimes X false then 1/2 else 0) +
    (if p ∈ Cover.sourcePrimes X true then 1 else 0) +
    (if p ∈ squareLoss X then 1 else 0)

theorem pointBound_nonneg (X p : ℕ) : 0 ≤ pointBound X p := by
  unfold pointBound
  positivity

private theorem sieve_mem {r : ℕ} {w : ℝ} (hr : r.Prime) (h₂ : 2 < r)
    (h : (r:ℝ) < w) : r ∈ siftPrimes 2 1 w := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr h),hr,h₂,?_⟩
  intro hdiv
  have hh := Nat.le_of_dvd (by norm_num : 0 < 2*1) hdiv
  omega

private theorem factor_large {X p r : ℕ} (hp : p.Prime) (hp' : p ≠ 2)
    (h : alive X p) (hr : r.Prime) (hd : r ∣ p+2) :
    2 < r ∧ (X:ℝ)^Base.z ≤ r := by
  have hp₂ : Odd p := hp.odd_of_ne_two hp'
  have hn : Odd (p+2) := hp₂.add_even (by decide : Even 2)
  have hr₂ : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)
  have h₂ : 2 < r := lt_of_le_of_ne hr.two_le hr₂.symm
  exact ⟨h₂, le_of_not_gt fun hx => h r (sieve_mem hr h₂ hx) hd⟩

private theorem mem_mark {X r : ℕ} (hr : r.Prime) (h₂ : 2 < r)
    (hlo : (X:ℝ)^Base.z ≤ r) (hhi : (r:ℝ) < (X:ℝ)^Base.b) :
    r ∈ Base.marks X := by
  exact mem_filter.mpr ⟨sieve_mem hr h₂ hhi, hlo⟩

private theorem exponent_lower {X r : ℕ} {a : ℝ} (hX : 1 < (X:ℝ))
    (hr : 0 < (r:ℝ)) (ha : (X:ℝ)^a ≤ r) : a ≤ Base.size X r := by
  have h := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hX) a) ha
  rw [log_rpow (zero_lt_one.trans hX)] at h
  exact (le_div_iff₀ (log_pos hX)).mpr h

private theorem exponent_lt {X r : ℕ} {a : ℝ} (hX : 1 < (X:ℝ))
    (hr : 0 < (r:ℝ)) (ha : Base.size X r < a) : (r:ℝ) < (X:ℝ)^a := by
  apply (log_lt_log_iff hr (rpow_pos_of_pos (zero_lt_one.trans hX) a)).mp
  rw [log_rpow (zero_lt_one.trans hX)]
  exact (div_lt_iff₀ (log_pos hX)).mp ha

private theorem nonexception_squarefree {X p : ℕ} (hpX : p ∈ range (X+1)) (hp : p.Prime)
    (h : alive X p) (hs : p ∉ squareLoss X) : Squarefree (p+2) := by
  have hp₂ : p ≠ 2 := fun h₂ => hs (mem_filter.mpr ⟨hpX,Or.inl h₂⟩)
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r hr hrd
  have hd : r ∣ p+2 := (dvd_mul_right r r).trans hrd
  have hlo := (factor_large hp hp₂ h hr hd).2
  exact hs (mem_filter.mpr ⟨hpX,Or.inr ⟨r,hlo,by simpa only [pow_two] using hrd⟩⟩)

private theorem exponent_sum {X n : ℕ} (hs : Squarefree n) :
    (∑ r ∈ n.primeFactors, Base.size X r) = log n / log X := by
  have hn (r : ℕ) (hr : r ∈ n.primeFactors) : (r:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hr).ne_zero
  simp only [Base.size, ← sum_div]
  rw [← log_prod hn, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

private theorem mark_if_small {X p r : ℕ} (hX : 1 < (X:ℝ))
    (hp : p.Prime) (hp₂ : p ≠ 2) (h : alive X p) (hr : r ∈ (p+2).primeFactors)
    (hlt : Base.size X r < Base.b) : r ∈ (Base.marks X).filter (fun r => r ∣ p+2) := by
  have hd := Nat.mem_primeFactors.mp hr
  have ⟨h₂,hlo⟩ := factor_large hp hp₂ h hd.1 hd.2.1
  exact mem_filter.mpr ⟨mem_mark hd.1 h₂ hlo (exponent_lt hX (Nat.cast_pos.mpr hd.1.pos) hlt),hd.2.1⟩

private theorem smaller_size {X r q : ℕ} (hX : 1 < (X:ℝ)) (hr : r.Prime) (hord : r ≤ q) :
    Base.size X r ≤ Base.size X q :=
  div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hord)) (log_pos hX).le

theorem eventually_totalExponent :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ p ∈ range (X+1), log (p+2 : ℕ) / log X < 11/10 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2, ht.eventually_gt_atTop (10*log 2)]
    with X hX hlog
  intro p hp
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hX0 := zero_lt_one.trans hx
  have hP : p+2 ≤ 2*X := by have := mem_range.mp hp; omega
  have hlogP := log_le_log (show 0 < ((p+2:ℕ):ℝ) by positivity) (Nat.cast_le.mpr hP)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hX0.ne'] at hlogP
  refine (div_lt_iff₀ (log_pos hx)).mpr ?_
  change 10*log 2 < log X at hlog
  linarith only [hlog,hlogP]

private theorem large_degree_marks {X p : ℕ} (hX : 1 < (X:ℝ))
    (hp : p.Prime) (hp₂ : p ≠ 2) (h : alive X p) (hs : Squarefree (p+2))
    (ht : log (p+2:ℕ) / log X < 11/10) (hc : 4 ≤ (p+2).primeFactors.card) :
    2 ≤ markCount X p := by
  let F := (p+2).primeFactors
  let G := F.filter (fun r => Base.b ≤ Base.size X r)
  let H := F.filter (fun r => Base.size X r < Base.b)
  by_contra! hmarks
  have hH : H.card ≤ markCount X p := by
    refine card_le_card ?_
    intro r hr
    have hm := mem_filter.mp hr
    exact mark_if_small hX hp hp₂ h hm.1 hm.2
  have hGH : G.card + H.card = F.card := by
    classical
    simpa only [G,H, not_le] using
      Finset.card_filter_add_card_filter_not (s := F) (p := fun r => Base.b ≤ Base.size X r)
  have hG : 3 ≤ G.card := by
    change 4 ≤ F.card at hc
    omega
  have hall (r : ℕ) (hr : r ∈ F) : Base.z ≤ Base.size X r := by
    have hd := Nat.mem_primeFactors.mp hr
    exact exponent_lower hX (Nat.cast_pos.mpr hd.1.pos) (factor_large hp hp₂ h hd.1 hd.2.1).2
  have hh (r : ℕ) (hr : r ∈ F) :
      Base.z + (if Base.b ≤ Base.size X r then Base.b - Base.z else 0) ≤ Base.size X r := by
    split
    · linarith
    · simpa using hall r hr
  have hsum := Finset.sum_le_sum (s:=F) hh
  rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    sum_const, nsmul_eq_mul, exponent_sum hs] at hsum
  have hG' : (3:ℝ) ≤ G.card := by exact_mod_cast hG
  have hF' : (4:ℝ) ≤ F.card := by exact_mod_cast hc
  change (F.card:ℝ)*Base.z + (G.card:ℝ)*(Base.b-Base.z) ≤ _ at hsum
  push_cast at ht
  norm_num [Base.z,Base.b] at hsum
  linarith only [hsum,ht,hG',hF']

private theorem small_degree_semiprime {X p : ℕ} (hpX : p ∈ range (X+1)) (hp : p.Prime)
    (hs : Squarefree (p+2)) (hc : (p+2).primeFactors.card ≤ 2) :
    p ∈ refined X ∨ p ∈ Tail.bad X := by
  have hn : p + 2 ≠ 0 := by omega
  have hF := Nat.prod_primeFactors_of_squarefree hs
  have hcard : (p+2).primeFactors.card = 1 ∨ (p+2).primeFactors.card = 2 := by
    by_cases he : (p+2).primeFactors.card = 0
    · rw [card_eq_zero.mp he, prod_empty] at hF
      omega
    · omega
  rcases hcard with hc | hc
  · obtain ⟨q,hq⟩ := card_eq_one.mp hc
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hq ▸ mem_singleton_self q)
    rw [hq, prod_singleton] at hF
    refine Or.inl (mem_filter.mpr ⟨hpX,hp,1,q,Or.inl rfl,hqp,by omega,?_⟩)
    simp only [one_pow]
    exact Nat.one_le_pow _ _ hqp.one_le
  · obtain ⟨r,q,hrq,he⟩ := card_eq_two.mp hc
    have hr : r.Prime := Nat.prime_of_mem_primeFactors (he ▸ mem_insert_self _ _)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (he ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [he,prod_insert (by simpa using hrq),prod_singleton] at hF
    have orient (r q : ℕ) (hr : r.Prime) (hq : q.Prime) (ho : r ≤ q) (he : p+2 = r*q) :
        p ∈ refined X ∨ p ∈ Tail.bad X := by
      rcases le_or_gt (r^500000) (q^357609) with h | h
      · exact Or.inl (mem_filter.mpr ⟨hpX,hp,r,q,Or.inr hr,hq,he,h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hpX,hp,r,q,hr,hq,ho,he,h⟩)
    rcases le_total r q with ho | ho
    · exact orient r q hr hq ho hF.symm
    · exact orient q r hq hr ho (by rw [mul_comm]; exact hF.symm)

private theorem sorted_three {P : Finset ℕ} (h : P.card = 3) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ P = {r,s,t} := by
  obtain ⟨r,s,t,hrs,hrt,hst,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne hrs with hrs | hrs
  · rcases lt_or_gt_of_ne hst with hst | hst
    · exact ⟨r,s,t,hrs,hst,rfl⟩
    · rcases lt_or_gt_of_ne hrt with hrt | hrt
      · refine ⟨r,t,s,hrt,hst,?_⟩
        ext x
        simp only [mem_insert,mem_singleton]
        tauto
      · refine ⟨t,r,s,hrt,hrs,?_⟩
        ext x
        simp only [mem_insert,mem_singleton]
        tauto
  · rcases lt_or_gt_of_ne hrt with hrt | hrt
    · refine ⟨s,r,t,hrs,hrt,?_⟩
      ext x
      simp only [mem_insert,mem_singleton]
      tauto
    · rcases lt_or_gt_of_ne hst with hst | hst
      · refine ⟨s,t,r,hst,hrt,?_⟩
        ext x
        simp only [mem_insert,mem_singleton]
        tauto
      · refine ⟨t,s,r,hst,hrs,?_⟩
        ext x
        simp only [mem_insert,mem_singleton]
        tauto

private theorem triple_degree_marks {X p : ℕ} (hX : 1 < (X:ℝ))
    (hpX : p ∈ range (X+1)) (hp : p.Prime) (hp₂ : p ≠ 2) (h : alive X p)
    (hs : Squarefree (p+2)) (hc : (p+2).primeFactors.card = 3) :
    2 ≤ markCount X p ∨
      (1 ≤ markCount X p ∧ p ∈ Cover.sourcePrimes X false) ∨
      p ∈ Cover.sourcePrimes X true := by
  obtain ⟨r,s,t,hrs,hst,he⟩ := sorted_three hc
  have hrm : r ∈ (p+2).primeFactors := he ▸ mem_insert_self _ _
  have hsm : s ∈ (p+2).primeFactors := he ▸ mem_insert_of_mem (mem_insert_self _ _)
  have htm : t ∈ (p+2).primeFactors := he ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hr := Nat.prime_of_mem_primeFactors hrm
  have hs' := Nat.prime_of_mem_primeFactors hsm
  have ht := Nat.prime_of_mem_primeFactors htm
  have hrt := hrs.trans hst
  have hsv := smaller_size hX hr hrs.le
  let S := (Base.marks X).filter (fun r => r ∣ p+2)
  have hm : S.card = markCount X p := rfl
  have hprod : p+2 = r*(s*t) := by
    have hp := Nat.prod_primeFactors_of_squarefree hs
    rw [he, prod_insert, prod_insert, prod_singleton] at hp
    · exact hp.symm
    · simpa using hst.ne
    · simp [hrs.ne,hrt.ne]
  have hrL : Base.z ≤ Base.size X r :=
    exponent_lower hX (Nat.cast_pos.mpr hr.pos)
      (factor_large hp hp₂ h hr (Nat.mem_primeFactors.mp hrm).2.1).2
  by_cases hsb : Base.size X s < Base.b
  · have hTmp : ({r,s}:Finset ℕ) ⊆ S := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mark_if_small hX hp hp₂ h hrm (hsv.trans_lt hsb)
      · exact mark_if_small hX hp hp₂ h hsm hsb
    left
    rw [← hm, ← card_pair hrs.ne]
    exact card_le_card hTmp
  have hsb' : Base.b ≤ Base.size X s := le_of_not_gt hsb
  have hSource (high : Bool) (hh : if high then Base.b ≤ Base.size X r else Base.size X r < Base.b) :
      p ∈ Cover.sourcePrimes X high := by
    refine mem_filter.mpr ⟨hpX,hp,⟨r,s,t⟩,?_,?_⟩
    · refine ⟨hr,hs',ht,hrs,hst,hrL,?_,?_⟩
      · norm_num [Cover.beta,Base.b,Base.size] at hsb' ⊢
        exact hsb'
      · cases high <;> norm_num [Cover.beta,Base.b,Base.size] at hh ⊢ <;> exact hh
    · exact hprod.trans (mul_assoc r s t).symm
  rcases lt_or_ge (Base.size X r) Base.b with h | h
  · have hmR : r ∈ S := mark_if_small hX hp hp₂ ‹alive X p› hrm h
    exact Or.inr (Or.inl ⟨hm ▸ card_pos.mpr ⟨r,hmR⟩, hSource false h⟩)
  · exact Or.inr (Or.inr (hSource true h))

theorem pointwise {X p : ℕ} (hX : 1 < (X:ℝ)) (hpX : p ∈ range (X+1)) (hp : p.Prime)
    (ht : log (p+2:ℕ) / log X < 11/10) :
    sieveSetIndicator (siftPrimes 2 1 ((X:ℝ)^Base.z)) (p+2) * (1 - (markCount X p:ℝ)/2) ≤
      pointBound X p := by
  by_cases h : alive X p
  · have hl : sieveSetIndicator (siftPrimes 2 1 ((X:ℝ)^Base.z)) (p+2) = 1 := ite_eq_left h
    rw [hl,one_mul]
    have hmc : 0 ≤ (markCount X p:ℝ) := Nat.cast_nonneg _
    by_cases he : p ∈ squareLoss X
    · unfold pointBound
      rw [ite_eq_left he]
      have h₁ : (0:ℝ) ≤ if p ∈ refined X then 1 else 0 := by positivity
      have h₂ : (0:ℝ) ≤ if p ∈ Tail.bad X then 1 else 0 := by positivity
      have h₃ : (0:ℝ) ≤ if p ∈ Cover.sourcePrimes X false then 1/2 else 0 := by positivity
      have h₄ : (0:ℝ) ≤ if p ∈ Cover.sourcePrimes X true then 1 else 0 := by positivity
      linarith only [hmc,h₁,h₂,h₃,h₄]
    have hp₂ : p ≠ 2 := fun hh => he (mem_filter.mpr ⟨hpX,Or.inl hh⟩)
    have hs := nonexception_squarefree hpX hp h he
    have nonneg := pointBound_nonneg X p
    have low_marks (h : 2 ≤ markCount X p) : (1:ℝ) - (markCount X p:ℝ)/2 ≤ pointBound X p := by
      have hz : (2:ℝ) ≤ markCount X p := by exact_mod_cast h
      linarith only [hz,nonneg]
    by_cases hd : (p+2).primeFactors.card ≤ 2
    · rcases small_degree_semiprime hpX hp hs hd with hr | hb
      · unfold pointBound
        rw [ite_eq_left hr]
        split_ifs <;> norm_num <;> linarith only [hmc]
      · unfold pointBound
        rw [ite_eq_left hb]
        split_ifs <;> norm_num <;> linarith only [hmc]
    by_cases hd' : (p+2).primeFactors.card = 3
    · rcases triple_degree_marks hX hpX hp hp₂ h hs hd' with hl | ⟨hm,hs⟩ | hs
      · exact low_marks hl
      · have hm' : (1:ℝ) ≤ markCount X p := by exact_mod_cast hm
        unfold pointBound
        rw [ite_eq_left hs]
        split_ifs <;> norm_num <;> linarith only [hm']
      · unfold pointBound
        rw [ite_eq_left hs]
        split_ifs <;> norm_num <;> linarith only [hmc]
    exact low_marks (large_degree_marks hX hp hp₂ h hs ht (by omega))
  · have hl : sieveSetIndicator (siftPrimes 2 1 ((X:ℝ)^Base.z)) (p+2) = 0 := ite_eq_right h
    simpa only [hl,zero_mul] using pointBound_nonneg X p

end

end Chen1715.Join
