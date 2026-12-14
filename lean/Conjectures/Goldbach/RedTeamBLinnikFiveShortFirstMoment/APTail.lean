import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APTailOrder

/-!
Ramanujan errors over arbitrary finite sets of rough denominators.
The divisor splitting and the order-class injection are adapted from
GBLin.ShiftRamTail and GBLin.TupleShift in BlueLinnikSubpowerTripleVariance
(ShiftRamTailPoint and TupleShiftCount, bundled in ShiftAverage and FiberTests).
Deleting the diagonal removes the incomplete-period error for every class.
-/

noncomputable section
namespace Five.AP
open Finset GBLin GBLin.ShiftDisp GBLin.ShiftRamTail
open GBLin.FiberTail (ord oddMod oddMod_dvd oddMod_coprime)

private def parts (n q : ℕ) := (q.primeFactors ∩ n.primeFactors, q.primeFactors \ n.primeFactors)

private theorem parts_prod (n : ℕ) {q : ℕ} (hs : Squarefree q) :
    (∏ p ∈ (parts n q).1, p) * (∏ p ∈ (parts n q).2, p) = q := by
  unfold parts
  exact (prod_inter_mul_prod_sdiff q.primeFactors n.primeFactors id).trans
    (Nat.prod_primeFactors_of_squarefree hs)

private theorem ram_le {n q : ℕ} (hn : n ≠ 0) (hs : Squarefree q) :
    |(ramSum q n : ℝ)| ≤ ((∏ p ∈ (parts n q).1, p : ℕ):ℝ) := by
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have hu : (parts n q).1 = (Nat.gcd q n).primeFactors :=
    (Nat.primeFactors_gcd hs.ne_zero hn).symm
  rw [← one_mul |(ramSum q n : ℝ)|, ← hμ, ← abs_mul, shiftDispRam_moebius_mul_ramSum hs,
    shiftDispRam_sum_moebius_mul_self (Nat.gcd_ne_zero_left hs.ne_zero), hu,
    Finset.abs_prod, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem ram_term (d : ℕ) {z : ℤ} (hz : z ≠ 0) {q : ℕ} (hs : Squarefree q) :
    (9:ℝ)^q.primeFactors.card / (q.totient:ℝ)^2 * |(ramSum q z.natAbs:ℝ)| ≤
      hit (parts z.natAbs q).1 z * rate d (parts z.natAbs q).2 := by
  let t := (parts z.natAbs q).1
  let u := (parts z.natAbs q).2
  have hu : ∀ p ∈ u, p.Prime := fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have he : oddMod t ∣ z.natAbs := (oddMod_dvd t).trans
    ((prod_dvd_prod_of_subset t z.natAbs.primeFactors id inter_subset_right).trans
      (Nat.prod_primeFactors_dvd _))
  have hp : ((∏ p ∈ t, p : ℕ):ℝ) * ((∏ p ∈ u, p : ℕ):ℝ) = q := by
    exact_mod_cast parts_prod z.natAbs hs
  have hwt : (9:ℝ)^q.primeFactors.card * ((q:ℝ) / (q.totient:ℝ)^2) ≤ wt t * wt u := by
    refine (mul_le_mul_of_nonneg_left (FiberTail.weight_le hs) (by positivity)).trans_eq ?_
    have hh : wt t * wt u = wt q.primeFactors :=
      prod_inter_mul_prod_sdiff q.primeFactors z.natAbs.primeFactors (fun p => 36 / (p:ℝ))
    rw [hh, wt, pow_card_mul_prod]
    exact prod_congr rfl fun p _ => by ring
  rw [hit, ite_eq_left he, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wt_div_le_rate d hu) (wt_nonneg t))
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (prod_pos fun p hp => (hu p hp).pos))]
  refine le_trans ?_ hwt
  have hr := mul_le_mul_of_nonneg_right (ram_le (mt Int.natAbs_eq_zero.mp hz) hs)
    (show (0:ℝ) ≤ ((∏ p ∈ u, p : ℕ):ℝ) by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hr.trans_eq hp) (by positivity)).trans_eq ?_
  ring

private theorem parts_bound {s S : Finset ℕ}
    (hS : ∀ q ∈ S, 1 < q ∧ Squarefree q ∧ q.primeFactors ⊆ s)
    {z : ℤ} (hz : z ≠ 0) :
    (∑ q ∈ S, ((3:ℝ)^q.primeFactors.card / q.totient)^2 *
      |(ramSum q z.natAbs:ℝ)|) ≤
    (∑ t ∈ s.powerset.erase ∅, hit t z) * (∑ u ∈ s.powerset, rate 1 u) +
    (∑ t ∈ s.powerset, hit t z) * (∑ u ∈ s.powerset.erase ∅, rate 1 u) := by
  let A := s.powerset.erase ∅ ×ˢ s.powerset
  let B := s.powerset ×ˢ s.powerset.erase ∅
  let F := fun v : Finset ℕ × Finset ℕ => hit v.1 z * rate 1 v.2
  have hn (v : Finset ℕ × Finset ℕ) : 0 ≤ F v := mul_nonneg (hit_nn _ _) (rate_nn _ _)
  have hi : Set.InjOn (parts z.natAbs) S := by
    intro q hq r hr he
    have e := parts_prod z.natAbs (hS q hq).2.1
    rw [he] at e
    exact e.symm.trans (parts_prod z.natAbs (hS r hr).2.1)
  have sub : S.image (parts z.natAbs) ⊆ A ∪ B := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hg,hsq,hs⟩ := hS q hq
    have ht : (parts z.natAbs q).1 ∈ s.powerset :=
      mem_powerset.mpr (Subset.trans inter_subset_left hs)
    have hu : (parts z.natAbs q).2 ∈ s.powerset :=
      mem_powerset.mpr (Subset.trans sdiff_subset hs)
    by_cases he : (parts z.natAbs q).1 = ∅
    · refine mem_union_right _ (mem_product.mpr ⟨ht, mem_erase.mpr ⟨?_,hu⟩⟩)
      intro hf
      have := parts_prod z.natAbs hsq
      rw [he,hf,prod_empty,one_mul] at this
      exact hg.ne this
    exact mem_union_left _ (mem_product.mpr ⟨mem_erase.mpr ⟨he,ht⟩, hu⟩)
  have hu : (∑ v ∈ A ∪ B, F v) ≤ (∑ v ∈ A, F v) + ∑ v ∈ B, F v := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hn _)).trans
    (hu.trans_eq ?_))
  · rw [sum_image hi]
    refine sum_le_sum fun q hq => ?_
    rw [div_pow, ← pow_mul, mul_comm q.primeFactors.card, pow_mul, show (3:ℝ)^2 = 9 by norm_num]
    exact ram_term 1 hz (hS q hq).2.1
  · simp only [A, B, F, sum_product, sum_mul_sum]

private def diff (i j : ℕ) := (2:ℤ)^(i+1) - 2^(j+1)

/-- Injection by quotient in a fixed residue class. The omitted index i
itself is in that class and uses up one of the possible quotients. -/
private theorem div_count {l i q : ℕ} (hi : i ∈ range l)
    (hq : 0 < q) (hc : Nat.Coprime 2 q) :
    ((range l).erase i |>.filter fun j => q ∣ (diff i j).natAbs).card ≤
      l / orderOf ((2 : ZMod q)^1) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr hc
  let r := orderOf ((2 : ZMod q)^1)
  let T := (range l).filter fun j => q ∣ (diff i j).natAbs
  have eqv (j : ℕ) (hj : j ∈ T) :
      ((2 : ZMod q)^1)^i = ((2 : ZMod q)^1)^j := by
    have hd := (mem_filter.mp hj).2
    have he : (q : ℤ) ∣ diff i j := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr he
    rw [diff, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, sub_eq_zero,
      pow_succ, pow_succ] at he'
    rw [pow_one]
    exact hu.mul_left_inj.mp he'
  have hcT : T.card ≤ l / r + 1 := by
    rw [← card_range (l / r + 1)]
    refine card_le_card_of_injOn (fun j => j / r) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hj).1).le))
    intro j hj j' hj' he
    have hr : j % r = j' % r := (hu.pow 1).isOfFinOrder.pow_eq_pow_iff_modEq.mp
      ((eqv j hj).symm.trans (eqv j' hj'))
    change j / r = j' / r at he
    calc
      _ = j % r + r*(j / r) := (Nat.mod_add_div _ _).symm
      _ = j' % r + r*(j' / r) := by rw [hr, he]
      _ = _ := Nat.mod_add_div _ _
  have hit' : i ∈ T := mem_filter.mpr ⟨hi, by simp [diff]⟩
  rw [filter_erase]
  exact Nat.le_of_succ_le_succ ((card_erase_add_one hit').le.trans hcT)

private theorem hit_sum {l i : ℕ} (hi : i ∈ range l) {t : Finset ℕ}
    (ht : ∀ p ∈ t, p.Prime) :
    (∑ j ∈ (range l).erase i, hit t (diff i j)) ≤ (l:ℝ) * rate 1 t := by
  obtain ⟨hq,hc⟩ := oddMod_coprime ht
  have h := div_count hi hq hc
  have hr : (((range l).erase i |>.filter fun j => oddMod t ∣ (diff i j).natAbs).card : ℝ)
      ≤ (l:ℝ) / ord 1 t := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (order_pos 1 ht))]
    exact_mod_cast (Nat.mul_le_mul_right (ord 1 t) h).trans (Nat.div_mul_le_self _ _)
  unfold hit
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_left hr (wt_nonneg t)).trans_eq ?_
  rw [rate]
  ring

private theorem hit_total {l i : ℕ} (hi : i ∈ range l) {T : Finset (Finset ℕ)}
    (hT : ∀ t ∈ T, ∀ p ∈ t, p.Prime) :
    (∑ j ∈ (range l).erase i, ∑ t ∈ T, hit t (diff i j)) ≤
      (l:ℝ) * ∑ t ∈ T, rate 1 t := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun t ht => hit_sum hi (hT t ht)

private theorem row {s S : Finset ℕ}
    (hS : ∀ q ∈ S, 1 < q ∧ Squarefree q ∧ q.primeFactors ⊆ s)
    (hs : ∀ p ∈ s, p.Prime) {l i : ℕ} (hi : i ∈ range l) :
    (∑ j ∈ range l, if i = j then (0:ℝ) else
      ∑ q ∈ S, ((3:ℝ)^q.primeFactors.card / q.totient)^2 *
        |(ramSum q (diff i j).natAbs:ℝ)|) ≤
      2 * (l:ℝ) * (∑ t ∈ s.powerset, rate 1 t) *
        ∑ t ∈ s.powerset.erase ∅, rate 1 t := by
  have h₁ := hit_total (T := s.powerset) hi fun _ ht p hp => hs p (mem_powerset.mp ht hp)
  have h₂ := hit_total (T := s.powerset.erase ∅) hi fun _ ht p hp =>
    hs p (mem_powerset.mp (mem_erase.mp ht).2 hp)
  rw [← sum_erase_add _ _ hi, ite_eq_left rfl, add_zero]
  refine le_trans (sum_le_sum (g := fun j =>
    (∑ t ∈ s.powerset.erase ∅, hit t (diff i j)) * (∑ u ∈ s.powerset, rate 1 u) +
    (∑ t ∈ s.powerset, hit t (diff i j)) * (∑ u ∈ s.powerset.erase ∅, rate 1 u))
    fun j hj => ?_) ?_
  · have hn : j ≠ i := (mem_erase.mp hj).1
    rw [ite_eq_right hn.symm]
    apply parts_bound hS
    exact sub_ne_zero.mpr (fun e => hn (Nat.add_right_cancel
      ((pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective e.symm)))
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₂
    (sum_nonneg fun _ _ => rate_nn _ _)) (mul_le_mul_of_nonneg_right h₁
      (sum_nonneg fun _ _ => rate_nn _ _))).trans_eq ?_
  ring

theorem ram_tail : ∃ C : ℝ, 0 < C ∧ ∀ P l : ℕ, 2 ≤ P → ∀ S : Finset ℕ,
    (∀ q ∈ S, 1 < q ∧ Odd q ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, P < p) →
    (∑ i ∈ range l, ∑ j ∈ range l, if i = j then (0:ℝ) else
      ∑ q ∈ S, ((3:ℝ)^q.primeFactors.card / q.totient)^2 *
        |(ramSum q ((2:ℤ)^(i+1) - 2^(j+1)).natAbs:ℝ)|) ≤
        C * (P:ℝ)^(-(1:ℝ)/8) * (l:ℝ)^2 := by
  obtain ⟨A,hA,hfull⟩ := rate_total (d := 1) (by decide)
  obtain ⟨B,hB,hrough⟩ := rough_rate
  refine ⟨2*A*B, by positivity, ?_⟩
  intro P l hP S hS
  let s := S.biUnion Nat.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ P < p := by
    obtain ⟨q,hq,hpq⟩ := mem_biUnion.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpq, (hS q hq).2.2.2 p hpq⟩
  have hs' (p : ℕ) (hp : p ∈ s) : p.Prime := (hs p hp).1
  have hq (q : ℕ) (hq : q ∈ S) : 1 < q ∧ Squarefree q ∧ q.primeFactors ⊆ s :=
    ⟨(hS q hq).1, (hS q hq).2.2.1, fun _ hp => mem_biUnion.mpr ⟨q, hq, hp⟩⟩
  refine (sum_le_sum fun _ hi => (row hq hs' hi).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hfull s hs') (by positivity)) (hrough P hP s hs)
    (sum_nonneg fun _ _ => rate_nn _ _) (by positivity))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end Five.AP
