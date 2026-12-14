import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleMain

/- TwoRamTailWheel -/
section

/-! We apply the exact Ramanujan orthogonality formula of the #2753 team
(ShiftAverage, ShiftRamEnergyCore) before taking absolute values. This
retains the arithmetic information from primes on the wheel. -/
namespace Lin2.Wheel
open Finset GBLin.ShiftDisp GBLin.ShiftSel LinnikK3Outside.SteppedVariance
noncomputable section

namespace Tail

def term (q n : ℕ) : ℝ := |(ramSum q n:ℝ)| / (q.totient:ℝ)^2

theorem term_nonneg (q n : ℕ) : 0 ≤ term q n := by unfold term; positivity

private theorem model_int (H : ℕ) [NeZero H] (z : ℤ) :
    model H (z : ZMod H).val = model H z.natAbs := by
  have h : IsUnit ((z.natAbs:ℕ) : ZMod H) ↔ IsUnit (z : ZMod H) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, Int.cast_neg, IsUnit.neg_iff]
  simp only [model, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, h]

private theorem model_corr {H : ℕ} [NeZero H] (hH : Squarefree H) (i j : ℕ) :
    (H:ℝ)⁻¹ * (∑ x : ZMod H, model H (x - jump i).val * model H (x - jump j).val) =
    ∑ q ∈ H.divisors, ((ArithmeticFunction.moebius q:ℝ)/(q.totient:ℝ))^2 *
      (ramSum q (diff i j):ℝ) := by
  have hc := RamEnergy.diagonalize (T := H) (NeZero.pos H) (S := H.divisors)
    (fun q hq => Nat.dvd_of_mem_divisors hq)
    (fun q => (ArithmeticFunction.moebius q:ℝ)/(q.totient:ℝ))
    (g := fun x => model H x.natAbs) (fun x => model_eq_ram hH x.natAbs)
    (-(jump i:ℤ)) (-(jump j:ℤ))
  rw [show -(jump i:ℤ) - -(jump j:ℤ) = -((jump i:ℤ) - jump j) by ring,
    Int.natAbs_neg, RamEnergy.corr, one_div] at hc
  refine Eq.trans ?_ hc
  congr 1
  refine sum_nbij' (fun x : ZMod H => x.val) (fun x : ℕ => (x:ZMod H))
    (fun x _ => mem_range.mpr x.val_lt) (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ hx => ZMod.val_natCast_of_lt (mem_range.mp hx)) ?_
  intro x _
  rw [← model_int H ((x.val:ℤ) + -(jump i:ℤ)), ← model_int H ((x.val:ℤ) + -(jump j:ℤ))]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_add_neg]

theorem pair_le {H : ℕ} [NeZero H] (hH : Squarefree H) {W : ℕ → ℝ} {C : ℝ}
    (hw : ∀ n, |W n| ≤ C) (i j : ℕ) :
    pair H W i j ≤ (C^2+1) * ∑ q ∈ H.divisors, term q (diff i j) := by
  have hn (n : ℕ) : 0 ≤ model H n := by unfold model; split <;> positivity
  have hq (q : ℕ) (hq : q ∈ H.divisors) :
      ((ArithmeticFunction.moebius q:ℝ)/(q.totient:ℝ))^2 *
        (ramSum q (diff i j):ℝ) ≤ term q (diff i j) := by
    have hm : (ArithmeticFunction.moebius q:ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
        (hH.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq))
    rw [div_pow, hm, one_div, inv_mul_eq_div, term]
    exact div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  calc
    _ ≤ (C^2+1) * ((H:ℝ)⁻¹ * ∑ x : ZMod H,
        model H (x - jump i).val * model H (x - jump j).val) := by
      rw [pair, mul_left_comm, mul_left_comm (C^2+1)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg H))
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have hx : 1 / 2 * W x.val ^ 2 ≤ C^2 + 1 := by
        have hs := pow_le_pow_left₀ (abs_nonneg _) (hw x.val) 2
        rw [sq_abs] at hs
        nlinarith only [hs, sq_nonneg C]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc (C^2+1)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (hn _)) (hn _)
    _ ≤ _ := by
      rw [model_corr hH]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hq) (by positivity)

end Tail
end
end Lin2.Wheel

end

/- TwoRamTailProduct -/
section

/-! The absolute local coefficients multiply on disjoint sets of primes.
The squarefree factorization is adapted from the #2753 team's
ShiftDispRam and ShiftRamTailPoint. -/
namespace Lin2.Wheel
open Finset GBLin.ShiftDisp
noncomputable section

namespace Tail

private theorem abs_ram {n q : ℕ} (hn : n ≠ 0) (hq : Squarefree q) :
    |(ramSum q n : ℝ)| = ∏ p ∈ q.primeFactors.filter (· ∣ n), ((p:ℝ)-1) := by
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq
  rw [← one_mul |(ramSum q n : ℝ)|, ← hμ, ← abs_mul, shiftDispRam_moebius_mul_ramSum hq,
    shiftDispRam_sum_moebius_mul_self (Nat.gcd_ne_zero_left hq.ne_zero),
    shiftDispRam_primeFactors_gcd hq.ne_zero hn, Finset.abs_prod, hμ]
  refine prod_congr rfl fun p hp => ?_
  have hp' : 1 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt
  rw [abs_of_nonpos (by linarith)]
  ring

theorem term_mul {n d q : ℕ} (hn : n ≠ 0) (hd : Squarefree d) (hq : Squarefree q)
    (hc : d.Coprime q) : term d n * term q n = term (d*q) n := by
  have h := (Nat.squarefree_mul hc).mpr ⟨hd,hq⟩
  unfold term
  rw [abs_ram hn hd, abs_ram hn hq, abs_ram hn h, Nat.totient_mul hc, Nat.cast_mul,
    Nat.primeFactors_mul hd.ne_zero hq.ne_zero, filter_union,
    prod_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hc.disjoint_primeFactors),
    mul_pow, div_mul_div_comm]

private theorem term_divisor {n q : ℕ} (hn : n ≠ 0) (hq : Squarefree q) (hd : q ∣ n) :
    term q n = ∏ p ∈ q.primeFactors, (1:ℝ)/((p:ℝ)-1) := by
  have hf : q.primeFactors.filter (· ∣ n) = q.primeFactors := by
    exact filter_true_of_mem fun p hp => (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))
  rw [term, abs_ram hn hq, hf, prod_div_distrib, prod_const_one,
    ← shiftDispRam_totient_of_squarefree hq]
  field_simp

end Tail
open Tail

theorem extra_nonneg (H i j : ℕ) : 0 ≤ extra H i j := by
  apply sub_nonneg.mpr
  refine one_le_prod₀ ?_
  intro p hp
  have h : 1 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt
  exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)

theorem extra_le_ram {H R i j : ℕ} (hn : diff i j ≠ 0) (hR : diff i j ≤ R) :
    extra H i j ≤ ramExtra H R i j := by
  let n := diff i j
  let s := n.primeFactors.filter (fun p => ¬ p ∣ H)
  let f (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
  let Q (t : Finset ℕ) := ∏ p ∈ t, p
  have hs (t : Finset ℕ) (ht : t ∈ s.powerset.erase ∅) : t ⊆ s :=
    mem_powerset.mp (mem_erase.mp ht).2
  have hp (t : Finset ℕ) (ht : t ∈ s.powerset.erase ∅) : (Q t).primeFactors = t :=
    Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp (hs t ht h)).1
  have hd (t : Finset ℕ) (ht : t ∈ s.powerset.erase ∅) :
      Q t ∣ ∏ p ∈ n.primeFactors, p :=
    prod_dvd_prod_of_subset _ _ id ((hs t ht).trans (filter_subset _ _))
  have hsq (t : Finset ℕ) (ht : t ∈ s.powerset.erase ∅) : Squarefree (Q t) :=
    (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd (hd t ht)
  have hx : extra H i j = ∑ t ∈ s.powerset.erase ∅, ∏ p ∈ t, f p := by
    have he : (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)) = ∏ p ∈ s, (1 + f p) := by
      refine prod_congr rfl fun p hp' => ?_
      have h : 1 < (p:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp').1).one_lt
      unfold f
      field_simp
      ring
    change (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)) - 1 = _
    rw [he, prod_one_add, ← sum_erase_add _ _ (show ∅ ∈ s.powerset from mem_powerset.mpr
      (empty_subset s)), prod_empty, add_sub_cancel_right]
  rw [hx, ramExtra]
  refine sum_le_sum_of_injOn Q ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro t ht u hu h
    exact (hp t ht).symm.trans ((congrArg Nat.primeFactors h).trans (hp u hu))
  · intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨p,htp⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1
    have hlt : 1 < Q t := by
      have hpt : p ∈ (Q t).primeFactors := (hp t ht).symm ▸ htp
      exact (Nat.prime_of_mem_primeFactors hpt).one_lt.trans_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq t ht).ne_zero) (Nat.dvd_of_mem_primeFactors hpt))
    have hle : Q t ≤ R :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((hd t ht).trans (Nat.prod_primeFactors_dvd n))).trans hR
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlt.le,hle⟩,hlt,?_,hsq t ht⟩
    exact Nat.coprime_prod_left_iff.mpr fun p hpt =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs t ht hpt)).1).coprime_iff_not_dvd.mpr
        (mem_filter.mp (hs t ht hpt)).2
  · intro t ht
    change _ ≤ term (Q t) n
    rw [term_divisor hn (hsq t ht) ((hd t ht).trans (Nat.prod_primeFactors_dvd n)), hp t ht]

end
end Lin2.Wheel

end

/- TwoRamTailJoin -/
section

/-! The wheel and exterior moduli can be recovered separately from their
product, so discarding the wheel restriction introduces no divisor loss.
The final majorant is the #2753 ShiftRamTail tail with cutoff H * R. -/
namespace Lin2.Wheel.Tail
open Finset GBLin.ShiftDisp GBLin.ShiftRamTail
noncomputable section

theorem diff_ne {i j : ℕ} (hij : i ≠ j) : diff i j ≠ 0 := by
  intro he
  have hz := sub_eq_zero.mp (Int.natAbs_eq_zero.mp he)
  have hj : (2:ℕ)^(i+1) = 2^(j+1) := Int.ofNat_injective hz
  exact hij (Nat.succ.inj ((Nat.pow_right_injective (by decide : 1 < 2)) hj))

private theorem high {q H Y : ℕ} (hf : full H Y) (hq : 1 < q) (hc : q.Coprime H) :
    Y < q := by
  by_contra! he
  have hp := Nat.minFac_prime hq.ne'
  have hd := Nat.minFac_dvd q
  exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
    (hf _ hp ((Nat.le_of_dvd (by omega) hd).trans he))

private theorem join_le {Y H i j : ℕ} (hH : Squarefree H) (hf : full H Y)
    (hij : i ≠ j) (R : ℕ) :
    (∑ q ∈ H.divisors, term q (diff i j)) * ramExtra H R i j ≤
    tail (H*R) Y ((jump i:ℤ) - jump j) := by
  let B := (Icc 1 R).filter (fun q => 1 < q ∧ q.Coprime H ∧ Squarefree q)
  let S := H.divisors ×ˢ B
  let f (x : ℕ × ℕ) := x.1*x.2
  have hf₁ (x : ℕ × ℕ) (hx : x ∈ S) : Nat.gcd (f x) H = x.1 := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    rw [show f x = x.2*x.1 from Nat.mul_comm _ _]
    exact Nat.gcd_mul_of_coprime_of_dvd (mem_filter.mp hb).2.2.1 (Nat.dvd_of_mem_divisors ha)
  have hne : (jump i:ℤ)-jump j ≠ 0 :=
    fun h => diff_ne hij (Int.natAbs_eq_zero.mpr h)
  change (∑ q ∈ H.divisors, term q (diff i j)) * (∑ q ∈ B, term q (diff i j)) ≤ _
  rw [tail, ite_eq_right hne, sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro x hx y hy hxy
    have e := (hf₁ x hx).symm.trans ((congrArg (fun n => n.gcd H) hxy).trans (hf₁ y hy))
    have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_product.mp hx).1)
      (Nat.pos_of_ne_zero hH.ne_zero)
    change x.1 * x.2 = y.1 * y.2 at hxy
    rw [← e] at hxy
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_left hp hxy)
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hr,hl,hc,hs⟩ := mem_filter.mp hb
    have hd := Nat.dvd_of_mem_divisors ha
    have hp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hH.ne_zero)
    have hlt : Y < f x := (high hf hl hc).trans_le (Nat.le_mul_of_pos_left _ hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero hH.ne_zero) hd) (mem_Icc.mp hr).2⟩,
      (Nat.squarefree_mul (hc.of_dvd_right hd).symm).mpr ⟨hH.squarefree_of_dvd hd, hs⟩,hlt⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨_,_,hc,hs⟩ := mem_filter.mp hb
    have hd := Nat.dvd_of_mem_divisors ha
    rw [term_mul (diff_ne hij) (hH.squarefree_of_dvd hd) hs (hc.of_dvd_right hd).symm]
    change term (f x) (diff i j) ≤
      (9:ℝ)^(f x).primeFactors.card / ((f x).totient:ℝ)^2 * |(ramSum (f x) (diff i j):ℝ)|
    rw [term, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))) (sq_nonneg _)

theorem pair_ram_le {Y H i j : ℕ} [NeZero H] (hH : Squarefree H) (hf : full H Y)
    {W : ℕ → ℝ} {C : ℝ} (hw : ∀ n, |W n| ≤ C) (hij : i ≠ j) (R : ℕ) :
    pair H W i j * ramExtra H R i j ≤
      (C^2+1) * tail (H*R) Y ((jump i:ℤ) - jump j) := by
  have hn : 0 ≤ ramExtra H R i j := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right (pair_le hH hw i j) hn).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (join_le hH hf hij R) (by positivity)

end
end Lin2.Wheel.Tail

end

/- TwoRamTailCount -/
section

/-! One-coordinate variant of the #2753 team's TupleShiftCount and
ShiftRamTail. A hit forces equality of the remainders modulo the order.
Since the diagonal is omitted, the quotient of the fixed index can be
removed too. In particular no incomplete-period term is needed. -/
namespace Lin2.Wheel.Tail
open Finset GBLin.ShiftRamTail
open GBLin.FiberTail (oddMod ord oddMod_coprime)
noncomputable section

private theorem count_hits {q L i : ℕ} (hq : 0 < q) (hc : Nat.Coprime 2 q) (hi : i ≤ L) :
    (((Icc 1 L).erase i).filter (fun j => q ∣ diff i j)).card ≤
      L / orderOf ((2 : ZMod q)^1) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr hc
  let r := orderOf ((2 : ZMod q)^1)
  have same (j : ℕ) (hj : q ∣ diff i j) : j % r = i % r := by
    have hd : (q:ℤ) ∣ (jump i:ℤ) - jump j := Int.natCast_dvd.mpr hj
    have he : (2:ZMod q)^i * 2 = (2:ZMod q)^j * 2 := by
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at hh
      unfold jump at hh
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_succ] at hh
      exact hh
    simpa only [r, pow_one] using
      (show j % orderOf (2:ZMod q) = i % orderOf (2:ZMod q) from
        hu.isOfFinOrder.pow_eq_pow_iff_modEq.mp (hu.mul_left_inj.mp he.symm))
  have eq_of_div {j k : ℕ} (hj : j % r = i % r) (hk : k % r = i % r)
      (he : j / r = k / r) : j = k := by
    calc
      j = j % r + r*(j/r) := (Nat.mod_add_div _ _).symm
      _ = k % r + r*(k/r) := by rw [hj, hk, he]
      _ = k := Nat.mod_add_div _ _
  have hs : ((range (L/r + 1)).erase (i/r)).card = L / r := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi))),
      card_range]
    rfl
  refine le_trans ?_ hs.le
  refine card_le_card_of_injOn (fun j => j/r) ?_ ?_
  · intro j hj
    obtain ⟨hij,hl⟩ := mem_erase.mp (mem_filter.mp hj).1
    exact mem_erase.mpr ⟨fun he => hij (eq_of_div (same j (mem_filter.mp hj).2) rfl he),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hl).2))⟩
  · intro j hj k hk he
    exact eq_of_div (same j (mem_filter.mp hj).2) (same k (mem_filter.mp hk).2) he

private theorem sum_hit {L i : ℕ} (hi : i ≤ L) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {T : Finset (Finset ℕ)} (ht : T ⊆ s.powerset) :
    (∑ j ∈ (Icc 1 L).erase i, ∑ t ∈ T, hit t ((jump i:ℤ) - jump j)) ≤
      (L:ℝ) * ∑ t ∈ T, rate 1 t := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun t h => ?_
  obtain ⟨hq,hc⟩ := oddMod_coprime (t := t) (fun p hp => hs p (mem_powerset.mp (ht h) hp))
  have he : ((((Icc 1 L).erase i).filter (fun j => oddMod t ∣ diff i j)).card:ℝ) ≤
      (L:ℝ) / ord 1 t :=
    (Nat.cast_le.mpr (count_hits hq hc hi)).trans Nat.cast_div_le
  rw [rate]
  unfold hit
  rw [← mul_sum, sum_boole]
  refine (mul_le_mul_of_nonneg_left he (wt_nonneg t)).trans_eq ?_
  ring

theorem tail_sum {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ L i : ℕ, i ≤ L → ∀ R : ℕ,
      (∑ j ∈ (Icc 1 L).erase i, tail R Y ((jump i:ℤ) - jump j)) ≤ L * ε := by
  obtain ⟨C,hC,hC'⟩ := rate_total (d := 1) one_pos
  let δ := ε / (2*C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hY'⟩ := order_tail (d := 1) one_pos hδ
  refine ⟨Y^2, Nat.one_le_pow _ _ hY, ?_⟩
  intro L i hi R
  let J := (Icc 1 L).erase i
  let s := J.biUnion (fun j => (diff i j).primeFactors)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hj
  have hR (p : ℕ) (hp : p ∈ Nat.primesLE R) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hf := (sum_hit hi hs (show terms s Y ⊆ s.powerset from filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_left (hY' s hs) (Nat.cast_nonneg L))
  have hg := (sum_hit hi hs (Subset.refl s.powerset)).trans
    (mul_le_mul_of_nonneg_left (hC' s hs) (Nat.cast_nonneg L))
  refine le_trans (sum_le_sum fun j hj => point
    (show (diff i j).primeFactors ⊆ s from fun _ hx => mem_biUnion.mpr ⟨j, hj, hx⟩) 1 R Y) ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  refine (add_le_add (mul_le_mul hf (hC' _ hR) (sum_nonneg fun _ _ => rate_nn _ _)
    (by positivity)) (mul_le_mul hg (hY' _ hR) (sum_nonneg fun _ _ => rate_nn _ _)
    (by positivity))).trans_eq ?_
  unfold δ
  field_simp
  ring

end
end Lin2.Wheel.Tail

end

/- TwoRamTail -/
section

/-! Uniform exterior tails for the two-power shifts. The wheel and the
weights may vary after the small primes have been fixed. We use the
#2753 team's ShiftAverage order estimate through TwoRamTailCount. -/
namespace Lin2.Wheel
open Finset Filter LinnikK3Outside.SteppedVariance
noncomputable section

private theorem pair_nn {H : ℕ} [NeZero H] (W : ℕ → ℝ) (i j : ℕ) :
    0 ≤ pair H W i j := by
  have hn (n : ℕ) : 0 ≤ model H n := by unfold model; split <;> positivity
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hn _)) (hn _)))

theorem ram_tail_all (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ H : ℕ, ∀ [NeZero H], Squarefree H → full H Y →
      ∀ W : ℕ → ℝ, (∀ n, |W n| ≤ C) → ∀ L R : ℕ,
        (L:ℝ)⁻¹ ^ 2 * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
          if i = j then 0 else pair H W i j * ramExtra H R i j) ≤ ε := by
  have hC : 0 < C^2 + 1 := by positivity
  obtain ⟨Y,hY,hy⟩ := Tail.tail_sum (div_pos he hC)
  refine ⟨Y,hY,?_⟩
  intro H _ hH hf W hw L R
  by_cases hL : L = 0
  · simpa [hL] using he.le
  have hs (i : ℕ) (hi : i ∈ Icc 1 L) :
      (∑ j ∈ Icc 1 L, if i = j then 0 else pair H W i j * ramExtra H R i j) ≤ L * ε := by
    rw [← sum_erase_add _ _ hi, ite_eq_left rfl, add_zero]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left
      (hy L i (mem_Icc.mp hi).2 (H*R)) hC.le).trans_eq ?_)
    · rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hij := Ne.symm (mem_erase.mp hj).1
      rw [ite_eq_right hij]
      exact Tail.pair_ram_le hH hf hw hij R
    · field_simp
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hs) (sq_nonneg _)).trans_eq ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp

theorem ram_tail (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ H : ℕ, ∀ [NeZero H], Squarefree H → 2 ∣ H → full H Y →
      ∀ W : ℕ → ℝ, (∀ n, |W n| ≤ C) → ∀ᶠ L : ℕ in atTop, ∀ R : ℕ,
        (L:ℝ)⁻¹ ^ 2 * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
          if i = j then 0 else pair H W i j * ramExtra H R i j) ≤ ε := by
  obtain ⟨Y,hY,hy⟩ := ram_tail_all C he
  refine ⟨Y,hY,?_⟩
  intro H _ hH _ hf W hw
  exact Eventually.of_forall (hy H hH hf W hw)

theorem product_tail (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ H : ℕ, ∀ [NeZero H], Squarefree H → 2 ∣ H → full H Y →
      ∀ W : ℕ → ℝ, (∀ n, |W n| ≤ C) → ∀ᶠ L : ℕ in atTop,
        (L:ℝ)⁻¹ ^ 2 * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
          if i = j then 0 else pair H W i j * extra H i j) ≤ ε := by
  obtain ⟨Y,hY,hy⟩ := ram_tail_all C he
  refine ⟨Y,hY,?_⟩
  intro H _ hH _ hf W hw
  refine Eventually.of_forall fun L => le_trans ?_ (hy H hH hf W hw L (jump L + jump L))
  have hj (i : ℕ) (hi : i ∈ Icc 1 L) : (jump i:ℤ).natAbs ≤ jump L := by
    rw [Int.natAbs_natCast]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (mem_Icc.mp hi).2)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => sum_le_sum fun j hj' => ?_)
    (sq_nonneg _)
  split
  · exact le_rfl
  · rename_i hij
    exact mul_le_mul_of_nonneg_left (extra_le_ram (Tail.diff_ne hij)
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hj i hi) (hj j hj')))) (pair_nn W i j)

end
end Lin2.Wheel

end
