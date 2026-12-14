import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Geometry

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Windows.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

structure Stage (F D : Idl) (r : R) (B L : ℝ) : Prop where
  line : Channel F D r
  small : ell F ≤ 1
  data : Local (F*D) B L
  large : B ≤ L
  sound : Sound L
  law : Channel.Ready F D L
  ray : ∀ ⦃J⦄, Rough L J → ∀ m : ℝ, L ≤ m →
    |window F D r J L m - residueDensity D * (exp m - exp L)| ≤
      residueDensity D * exp m / 10000

theorem stage (h : Channel F D r) (hb : Sieve.Base B) (hf : ell F ≤ 1)
    (hd : Below B (F*D)) : ∀ᶠ L in atTop, Stage F D r B L := by
  have hp := (residueDensity_bounds h.modulus).1
  filter_upwards [local_ok hb h.full hd,eventually_ge_atTop B,sound,Channel.ready F D,
    accurate 1 (by norm_num : (0:ℝ) ≤ 1),eventually_ge_atTop (mass D),
      eventually_ge_atTop (10000/residueDensity D)] with L h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨h,hf,h₁,h₂,h₃,h₄,?_⟩
  intro J hj m hm
  have hL := h₃.pos
  have hD : mass D ≤ exp (1*log L) := by rwa [one_mul,exp_log hL]
  apply (h₅ m hm h hD hj.1 ((hd.sub (dvd_mul_left ..)).coprime hj h₂)).trans
  have he : loss L 1 ≤ residueDensity D / 10000 := by
    rw [loss,Nat.cast_one,neg_one_mul,exp_neg,exp_log hL,← one_div]
    rw [div_le_div_iff₀ hL (by norm_num)]
    rw [div_le_iff₀ hp] at h₇
    linarith
  linarith [mul_le_mul_of_nonneg_left he (exp_pos m).le]

namespace Stage

theorem pow_limit (h : Stage F D r B L) (hj : Rough L J) :
    residueDensity D * exp (limitLog F J L) = source F D L * invN J := by
  rw [exp_limit h.line.fixed hj.1,source,mul_assoc (residueDensity D)]

theorem sky (h : Stage F D r B L) (hj : Rough L J) :
    pay F D r L J ≤ 1001/1000 * source F D L * invN J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  unfold pay
  rcases le_total L (limitLog F J L) with hm|hm
  · have hh := (abs_le.mp (h.ray hj _ hm)).2
    rw [max_eq_right hm]
    linarith [mul_pos hv (exp_pos L),mul_pos hv (exp_pos (limitLog F J L))]
  rw [max_eq_left hm,window,band_empty le_rfl,sum_empty]
  exact mul_nonneg (mul_nonneg (by norm_num) (h.line.source_pos _).le) (invN_nonneg _)

theorem floor (h : Stage F D r B L) (hj : Rough L J) (hb : ell J ≤ 693/100*L) :
    999/1000 * source F D L * invN J ≤ pay F D r L J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  have hm : L + 10 ≤ limitLog F J L := by unfold limitLog;linarith [h.small,h.data.big]
  have hh := (abs_le.mp (h.ray hj _ (show L ≤ limitLog F J L by linarith))).1
  have hx : (2000:ℝ) ≤ exp 10 := by
    have hy := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 10
    rw [← exp_nat_mul] at hy
    norm_num at hy
    linarith
  have hz := (mul_le_mul_of_nonneg_left hx (exp_pos L).le).trans
    ((exp_add L 10).ge.trans (exp_le_exp.mpr hm))
  rw [pay,max_eq_right (by linarith : L ≤ limitLog F J L)]
  linarith [mul_le_mul_of_nonneg_left hz hv.le,mul_pos hv (exp_pos L)]

theorem widen (h : Stage F D r B L) (hj : Rough L J) (hm : L ≤ m)
    (hm' : exp m ≤ 1001/1000 * exp (limitLog F J L)) :
    window F D r J L m ≤ pay F D r L J + 2/1000 * source F D L * invN J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  have hu := (abs_le.mp (h.ray hj _ hm)).2
  have hi := mul_le_mul_of_nonneg_left hm' hv.le
  have hp := mul_pos hv (exp_pos (limitLog F J L))
  rcases le_total L (limitLog F J L) with h₁|h₁
  · have hl := (abs_le.mp (h.ray hj _ h₁)).1
    rw [pay,max_eq_right h₁]
    linarith
  linarith [pay_nonneg F D r L J,mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hv.le]

theorem savings (h : Stage F D r B L) (ht : T ⊆ lot L) (ha : ∀ J ∈ T, ¬ Favor u J)
    {v : Idl → ℝ} (hv : ∀ J ∈ T, L ≤ v J)
    (hx : ∀ J ∈ T, exp (v J) ≤ 1001/1000 * exp (limitLog F J L)) :
    (∑ J ∈ T, window F D r J L (v J)) ≤ allowance u * ∑ J ∈ lot L, pay F D r L J := by
  refine budget_bound h.sound (h.line.source_pos _).le ht ha
    (fun _ _ => pay_nonneg ..) (fun _ hj => h.sky (lot_rough hj)) ?_ ?_
  · exact fun _ hj => h.floor (lot_rough (mem_filter.mp hj).1) (mem_filter.mp hj).2.2
  exact fun J hj => h.widen (lot_rough (ht hj)) (hv J hj) (hx J hj)

end Stage
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Tickets.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

abbrev Pick := Σ _ : Idl, Idl
def entry (F : Idl) (t : Pick) := t.2 * (F*t.1)
def tickets (L : ℝ) (T : Finset Idl) (v : Idl → ℝ) :=
  T.sigma (fun J => band L (v J))

def occurrences (F : Idl) (U : Finset Pick) (a : R) :=
  U.filter (fun t => prin a = entry F t)
def totalLog (F : Idl) (U : Finset Pick) (a : R) :=
  ∑ t ∈ occurrences F U a, ell t.2
def income (F D : Idl) (r : R) (U : Finset Pick) (f : R → ℝ) :=
  ∑ t ∈ U, ell t.2 * inClass (F*D) r (entry F t) f

variable {U : Finset Pick} {s : Finset R} {v : Idl → ℝ} {t : Pick}

theorem ticket_prime (h : t ∈ tickets L T v) : Prime t.2 :=
  (mem_band.mp (mem_sigma.mp h).2).1

theorem log_sum (s : Finset R) (F : Idl) (U : Finset Pick) :
    ∑ a ∈ s, totalLog F U a =
      ∑ t ∈ U, ell t.2 * ((s ∩ gens (entry F t)).card:ℝ) := by
  have he (t : Pick) :
      (s.filter (fun a => prin a = entry F t)) = s ∩ gens (entry F t) := by
    ext x
    rw [mem_filter,mem_inter,mem_gens]
  unfold totalLog occurrences
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,he,mul_comm]

theorem income_le (h : ∀ t ∈ U, Prime t.2)
    (hs : ∀ t ∈ U, ∀ a ∈ gens (entry F t), red (F*D) a = red (F*D) r → a ∈ s) :
    income F D r U (fun _ => 1) ≤ ∑ a ∈ s, totalLog F U a := by
  rw [log_sum]
  apply sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (ell_pos (h t ht)).le
  change inClass (F*D) r (entry F t) (fun _ => 1) ≤ _
  rw [inClass,sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun x hx => mem_inter.mpr
    ⟨hs t ht x (mem_filter.mp hx).1 (mem_filter.mp hx).2,(mem_filter.mp hx).1⟩)

theorem le_income (h : ∀ t ∈ U, Prime t.2)
    {f : R → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : ∀ a ∈ s, red (F*D) a = red (F*D) r ∧ f a = 1) :
    (∑ a ∈ s, totalLog F U a) ≤ income F D r U f := by
  rw [log_sum]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (ell_pos (h t ht)).le
  calc
    _ = ∑ _x ∈ s ∩ gens (entry F t), (1:ℝ) := by simp
    _ = ∑ x ∈ s ∩ gens (entry F t), (if red (F*D) x = red (F*D) r then f x else 0) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hr,hx⟩ := hs _ (mem_inter.mp hx).1
      rw [ite_eq_left hr,hx]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ =>
      by split;exact hf _;exact le_rfl

theorem md_dvd {q : Finset Idl} (hq : Primes q) (h : ∀ p ∈ q, p ∣ I) :
    md q ∣ I :=
  Finset.prod_dvd_of_coprime (s:=id)
    (fun _ hp _ hp' hn => coprime_distinct (hq _ hp) (hq _ hp') hn) h

theorem log_total_le (hf : F ≠ 0) (h : ∀ t ∈ U, Prime t.2)
    (hI : prin a ≠ 0) : totalLog F U a ≤ ell (prin a) := by
  have hi : Set.InjOn (fun t : Pick => t.2) (occurrences F U a) := by
    rintro ⟨j,p⟩ hp ⟨k,q⟩ hq (e : p=q)
    subst q
    have he : p*(F*j) = p*(F*k) := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
    have := mul_left_cancel₀ hf (mul_left_cancel₀ (h _ (mem_filter.mp hp).1).ne_zero he)
    subst k
    rfl
  let q := (occurrences F U a).image (fun t : Pick => t.2)
  have hq : Primes q := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact h t (mem_filter.mp ht).1
  have hd : md q ∣ prin a := by
    refine md_dvd hq ?_
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    rw [(mem_filter.mp ht).2]
    exact dvd_mul_right ..
  have hb := ell_mono hd hI
  rw [md_log hq] at hb
  unfold q at hb
  rwa [sum_image hi] at hb

theorem distributed (F D : Idl) (r : R) (T : Finset Idl) (v : Idl → ℝ) (L : ℝ) :
    income F D r (tickets L T v) (fun _ => 1) = ∑ J ∈ T, window F D r J L (v J) := by
  rw [income,tickets,sum_sigma]
  rfl

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Marginal.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

def normalTickets (F : Idl) (L : ℝ) :=
  tickets L (lot L) (fun J => max L (limitLog F J L))

namespace Stage

variable {t : Pick}

theorem proper (h : Stage F D r B L) (ht : t ∈ normalTickets F L) :
    entry F t ≠ 0 ∧ ell (entry F t) ≤ 794/100*L ∧ Avoid (band B L) (entry F t) := by
  obtain ⟨hj,hp⟩ := mem_sigma.mp ht
  have hi := lot_rough hj
  have hq := band_rough hp
  have hf := h.line.fixed
  have hz := mul_ne_zero hf hi.1
  refine ⟨mul_ne_zero hq.1 hz,?_,?_⟩
  · rw [entry,ell_mul hq.1 hz,ell_mul hf hi.1]
    obtain ⟨_,ha,hu⟩ := mem_band.mp hp
    rcases le_max_iff.mp hu with h'|h'
    · exact False.elim (ha.not_ge h')
    unfold limitLog at h'
    linarith
  have he : Avoid (band B L) F := (h.data.low.sub (dvd_mul_right ..)).absent Subset.rfl
  exact Avoid.mul (primes_band B L) (avoid_of_rough hq)
    (Avoid.mul (primes_band B L) he (avoid_of_rough hi))

theorem normal_support (h : Stage F D r B L) (ht : t ∈ normalTickets F L)
    (ha : a ∈ gens (entry F t)) (hr : red (F*D) a = red (F*D) r) :
    a ∈ solo (F*D) r B L := by
  obtain ⟨he,hl,hh⟩ := h.proper ht
  rw [mem_solo,mem_disk (radius_pos _).le,mem_gens.mp ha]
  exact ⟨(ell_le he).mp hl,hr,hh⟩

theorem normal_upper (h : Stage F D r B L) (ha : a ∈ solo (F*D) r B L) :
    totalLog F (normalTickets F L) a ≤ 794/100*L := by
  by_cases he : prin a = 0
  · have hx : occurrences F (normalTickets F L) a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht,hq⟩ := mem_filter.mp ht
      exact (h.proper ht).1 (hq.symm.trans he)
    rw [totalLog,hx,sum_empty]
    linarith [h.sound.pos]
  exact (log_total_le h.line.fixed (fun _ ht => ticket_prime ht) he).trans
    ((ell_le he).mpr ((mem_disk (radius_pos _).le).mp (mem_solo.mp ha).1))

theorem marginal (h : Stage F D r B L) :
    (∑ J ∈ lot L, pay F D r L J) ≤
      794/100*L*(mainTerm (F*D) B L * (10005/10000)) := by
  have hl : 0 ≤ 794/100*L := by linarith [h.sound.pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.data.solo r) hl)
  unfold pay
  rw [← distributed]
  change income F D r (normalTickets F L) (fun _ => 1) ≤ _
  apply le_trans (income_le (fun _ ht => ticket_prime ht)
    (fun _ ht _ ha hr => h.normal_support ht ha hr))
  apply le_trans (sum_le_sum fun _ ha => h.normal_upper ha)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem mainLower (h : Stage F D r B L) :
    source F D L ≤ 9*L*mainTerm (F*D) B L := by
  have hp := main_pos h.line.full h.data.source.low L
  have hw := h.floor (lot_rough (one_lot L)) (by rw [ell_one];linarith [h.sound.pos])
  rw [invN_one,mul_one] at hw
  have hh : pay F D r L 1 ≤ ∑ J ∈ lot L, pay F D r L J :=
    single_le_sum (fun _ _ => pay_nonneg ..) (one_lot _)
  linarith [hh.trans h.marginal,mul_pos h.sound.pos hp]

end Stage
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Cells.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def rejected (F : Idl) (L : ℝ) (u : Bool) :=
  (lot L).filter (fun J => ¬ Favor u J ∧ L ≤ topLog F J L)

def tag (J : Idl) := ⌊10000*ell J⌋₊
def start (i : ℕ) : ℝ := i/10000
def stop (i : ℕ) : ℝ := start i + 1/10000
def endAt (F : Idl) (L : ℝ) (i : ℕ) := log (extent L) - ell F - start i
def liftMax (F : Idl) (L : ℝ) (J : Idl) := endAt F L (tag J)
def batch (F : Idl) (L : ℝ) (u : Bool) := tickets L (rejected F L u) (liftMax F L)

theorem tag_bounds (h : J ≠ 0) : start (tag J) ≤ ell J ∧ ell J < stop (tag J) := by
  have he := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ 10000 by norm_num) (ell_nonneg h))
  have hu := Nat.lt_floor_add_one (10000*ell J)
  unfold stop start tag
  constructor <;> linarith

theorem log_extent (L : ℝ) :
    794/100*L ≤ log (extent L) ∧ log (extent L) ≤ 794/100*L+1/2000 := by
  rw [extent,radius,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 10003/10000)
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10003/10000)
  constructor <;> linarith

theorem top_le_lift (h : J ≠ 0) : topLog F J L ≤ liftMax F L J :=
  sub_le_sub_left (tag_bounds h).1 _

theorem lift_upper (h : J ≠ 0) (F : Idl) (L : ℝ) :
    exp (liftMax F L J) ≤ 1001/1000 * exp (limitLog F J L) := by
  have he : liftMax F L J ≤ 1/2000 + limitLog F J L := by
    have ht := (tag_bounds h).2
    unfold stop at ht
    unfold liftMax endAt limitLog
    rw [extent,radius,log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10003/10000)]
  refine (exp_le_exp.mpr he).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_line (by norm_num : (0:ℝ) ≤ 1/2000) (by norm_num)]) (exp_pos _).le

theorem reject_data (hj : J ∈ rejected F L u) :
    J ∈ lot L ∧ Rough L J ∧ ¬ Favor u J ∧ L < ell J ∧ L ≤ liftMax F L J := by
  obtain ⟨hj,hn,he⟩ := mem_filter.mp hj
  have h := lot_rough hj
  exact ⟨hj,h,hn,lot_large hj (fun e => hn (Or.inl e)),he.trans (top_le_lift h.1)⟩

namespace Stage

variable {i : ℕ}

theorem bounds (h : Stage F D r B L) (hi : i ∈ (rejected F L u).image tag) :
    L ≤ endAt F L i ∧ endAt F L i ≤ 10*L ∧ L ≤ stop i ∧
    790/100*L ≤ endAt F L i + stop i ∧ endAt F L i + stop i ≤ 794/100*L+1/1000 := by
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨_,hr,_,hl,ht⟩ := reject_data hj
  refine ⟨ht,?_,(hl.trans (tag_bounds hr.1).2).le,?_,?_⟩
  · unfold endAt start
    linarith [(log_extent L).2,ell_nonneg h.line.fixed,Nat.cast_nonneg (α:=ℝ) (tag J),h.data.big]
  · unfold endAt stop
    linarith [(log_extent L).1,h.small,h.data.big]
  unfold endAt stop
  linarith [(log_extent L).2,ell_nonneg h.line.fixed]

theorem box_total (h : Stage F D r B L) (hi : i ∈ (rejected F L u).image tag) :
    exp (endAt F L i) * exp (stop i) ≤ 2*radius L := by
  rw [← exp_add]
  apply (exp_le_exp.mpr (h.bounds hi).2.2.2.2).trans
  rw [exp_add,mul_comm,radius]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_line (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)]) (exp_pos _).le

theorem batches (h : Stage F D r B L) (u : Bool) :
    (((rejected F L u).image tag).card:ℝ) ≤ L^2 := by
  have hs : (rejected F L u).image tag ⊆ range ⌈90000*L⌉₊ := by
    intro i hi
    have hh := (h.bounds hi).1
    rw [mem_range,Nat.lt_ceil]
    unfold endAt start at hh
    linarith [(log_extent L).2,ell_nonneg h.line.fixed,h.data.big]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_range] at he
  exact he.trans ((Nat.ceil_lt_add_one (show 0 ≤ 90000*L by linarith [h.data.big])).le.trans
    (by nlinarith [h.data.big]))

end Stage
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Payout.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

def outgoing (B L : ℝ) (z a : R) := bit (safe (meetZ z) (band B L) a)

theorem batch_sum (F D : Idl) (r : R) (L : ℝ) (u : Bool) (f : R → ℝ) :
    income F D r (batch F L u) f =
      ∑ i ∈ (rejected F L u).image tag,
        law F D r ((rejected F L u).filter (fun J => tag J = i)) L (endAt F L i) f := by
  let T := rejected F L u
  rw [income,batch,tickets,sum_sigma,← sum_fibers_eq T (T.image tag) tag _
    (fun J hJ => mem_image_of_mem tag hJ)]
  refine sum_congr rfl fun i hi => ?_
  change _ = pairs _ _ _ _ _ _ _
  rw [pairs]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J hJ => ?_
  simp only [liftMax,(mem_filter.mp hJ).2,entry]

namespace Stage

theorem batch_sieve (h : Stage F D r B L) (hz : Good (band B L) z) (u : Bool) :
    income F D r (batch F L u) (outgoing B L z) ≤
      income F D r (batch F L u) (fun _ => 1) * V freq (band B L) * (1035/1000) +
      radius L * loss L 20 := by
  let U := (rejected F L u).image tag
  let Z (i : ℕ) := Channel.law F D r ((rejected F L u).filter (fun J => tag J = i)) L (endAt F L i)
  have hl : 2 ≤ L := by linarith [h.data.big]
  have hp := h.sound.pos
  have hh (i) (hi : i ∈ U) : Z i (outgoing B L z) ≤
      Z i (fun _ => 1)* V freq (band B L)*(1035/1000)+ radius L * loss L 22 := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.bounds hi
    have hr (j) (hj : j ∈ (rejected F L u).filter (fun J => tag J = i)) :=
      (reject_data (mem_filter.mp hj).1).2.1
    have ht (j) (hj : j ∈ (rejected F L u).filter (fun J => tag J = i)) :
        mass j ≤ exp (stop i) := by
      rw [← (mem_filter.mp hj).2]
      exact (ell_le (hr j hj).1).mp (tag_bounds (hr j hj).1).2.le
    apply le_trans (h.line.paid h.law h.large h.data.source h.data.low hz hr ht h₁ h₂ h₃ h₄)
    refine add_le_add le_rfl ?_
    have he := mul_le_mul (h.box_total hi)
      (loss_anti (by linarith : 1 ≤ L) (show 22+1 ≤ 1750 by decide)) (loss_pos _ _).le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_pos L).le)
    rw [mul_assoc 2] at he
    exact he.trans (loss_pay hp (radius_pos L).le 22 hl)
  rw [batch_sum,batch_sum]
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  apply le_trans (mul_le_mul_of_nonneg_right (h.batches u)
    (mul_nonneg (radius_pos _).le (loss_pos _ _).le))
  rw [mul_left_comm,loss_mul hp 2 20]

theorem payout (h : Stage F D r B L) (hz : Good (band B L) z) (u : Bool) :
    income F D r (batch F L u) (outgoing B L z) ≤
      allowance u * (794/100*L*(mainTerm (F*D) B L * (10005/10000))) *
        V freq (band B L) * (1035/1000) + radius L * loss L 20 := by
  apply (h.batch_sieve hz u).trans
  have ht : rejected F L u ⊆ lot L := filter_subset _ _
  have hc := h.savings (u:=u) (v:=liftMax F L) ht
    (fun _ hj => (mem_filter.mp hj).2.1) (fun _ hj => (reject_data hj).2.2.2.2)
    (fun _ hj => lift_upper (lot_rough (ht hj)).1 _ _)
  rw [batch,distributed]
  have hv := (Sieve.switched_dim.regular h.data.source.low L).V_pos
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left h.marginal (allowance_pos u).le)) hv.le)
      (by norm_num)) le_rfl

end Stage
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Representation.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open UniqueFactorizationMonoid

theorem prime_set (h : Squarefree I) : ∃ q : Finset Idl, Primes q ∧ md q = I := by
  have hd := (squarefree_iff_nodup_normalizedFactors h.ne_zero).mp h
  refine ⟨⟨normalizedFactors I,hd⟩,fun _ hp => prime_of_normalized_factor _ hp,?_⟩
  have he := associated_iff_eq.mp (prod_normalizedFactors h.ne_zero)
  rw [md,prod_eq_multiset_prod]
  simpa using he

theorem unclean (hi : I ≠ 0) (h : ¬ Squarefree I) : ∃ p : Idl, Prime p ∧ p*p ∣ I := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hi] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,irreducible_iff_prime.mp hp,hd⟩

theorem sf_in_lot (hL : 0 < L) (h : Rough L J) (hs : Squarefree J)
    (ht : ell J ≤ 6941/1000*L) : J ∈ lot L := by
  obtain ⟨q,hq,rfl⟩ := prime_set hs
  apply into_lot hL _ ht
  intro p hp
  have hd := (hq.mem (hq _ hp)).mpr hp
  exact mem_band.mpr ⟨hq _ hp,h.2 _ (hq _ hp) hd,
    (ell_mono hd h.1).trans (by linarith)⟩

theorem Rough.sub (h : Rough L I) (hd : J ∣ I) : Rough L J :=
  ⟨ne_zero_of_dvd_ne_zero h.1 hd,fun p hp hx => h.2 p hp (hx.trans hd)⟩

theorem decompose_log (hI : Rough L I) (hF : F ≠ 0)
    (h : prin a = F*I) (ha : a ∈ disk (extent L)) (hp : Prime p) (he : I = p*J) :
    ell p ≤ topLog F J L := by
  have hj := (hI.sub (show J ∣ I by rw [he];exact dvd_mul_left ..)).1
  have hn : prin a ≠ 0 := h.trans_ne (mul_ne_zero hF hI.1)
  have hh := log_le_log (mass_pos hn) ((mem_disk (extent_pos L).le).mp ha)
  change ell (prin a) ≤ _ at hh
  rw [h,ell_mul hF hI.1,he,ell_mul hp.ne_zero hj] at hh
  unfold topLog
  linarith

theorem earns (hL : 100000 ≤ L) (hI : Rough L I) (hs : Squarefree I)
    (hF : F ≠ 0) (hf : Mode u F) (h : prin a = F*I)
    (ha : a ∈ disk (extent L)) (hb : ¬Irreducible a)
    (hp : Prime p) (he : I = p*J) :
    (⟨J,p⟩ : Pick) ∈ occurrences F (batch F L u) a := by
  have hd : J ∣ I := by rw [he];exact dvd_mul_left ..
  have hj := hI.sub hd
  have hx := decompose_log hI hF h ha hp he
  have hh := hI.2 p hp (by rw [he]; exact dvd_mul_right ..)
  have ht : ell J ≤ 6941/1000*L := by
    unfold topLog at hx
    linarith [(log_extent L).2,ell_nonneg hF]
  have hq := sf_in_lot (by linarith) hj (hs.squarefree_of_dvd hd) ht
  have hv : prin a = p*(F*J) := by rw [h,he,mul_left_comm]
  have hr : J ∈ rejected F L u := mem_filter.mpr
    ⟨hq, fun hg => hb (favor_irred hf hp hv hg),hh.le.trans hx⟩
  exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hr,mem_band.mpr
    ⟨hp,hh,hx.trans (top_le_lift hj.1)⟩⟩,hv⟩

theorem earns_total (hL : 100000 ≤ L) (hI : Rough L I) (hs : Squarefree I)
    (hF : F ≠ 0) (hf : Mode u F) (h : prin a = F*I)
    (ha : a ∈ disk (extent L)) (hb : ¬Irreducible a) :
    ell I ≤ totalLog F (batch F L u) a := by
  obtain ⟨q,hq,hq'⟩ := prime_set hs
  conv_lhs => rw [← hq',md_log hq]
  apply sum_le_sum_of_injOn (fun p => (⟨md (q.erase p),p⟩ : Pick))
  · exact fun _ _ _ _ he => congrArg (fun t : Pick => t.2) he
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    apply earns hL hI hs hF hf h ha hb (hq p hp)
    rw [← hq',md,md,mul_prod_erase q (fun x => x) hp]
  · exact fun _ _ => le_rfl
  exact fun _ ht _ => (ell_pos (ticket_prime (mem_filter.mp ht).1)).le

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Exceptions.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def multiples (I : Idl) (X : ℝ) :=
  (ball (X * invN I)).biUnion fun J => gens (I*J)

def repetitive (L : ℝ) := (band L (8*L)).biUnion fun p => multiples (p*p) (extent L)
def exceptions (L : ℝ) := multiples 1 (exp (7931/1000*L)) ∪ repetitive L

theorem mem_multiples (hx : mass (prin a) ≤ X) (ha : prin a ≠ 0) (hd : I ∣ prin a) :
    a ∈ multiples I X := by
  have hi := ne_zero_of_dvd_ne_zero ha hd
  have hp := mass_pos hi
  have hX := (mass_pos ha).le.trans hx
  obtain ⟨J,hj⟩ := hd
  have hn : J ≠ 0 := fun he => ha (by rw [hj,he,mul_zero])
  rw [hj,mass_mul] at hx
  have he : mass J ≤ X * invN I := by
    rw [invN,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm];exact hx
  exact mem_biUnion.mpr ⟨J,(mem_ball (mul_nonneg hX (invN_nonneg _))).mpr ⟨hn,he⟩,
    mem_gens.mpr hj⟩

theorem card_multiples {C : ℝ}
    (hc : ∀ X : ℝ, 0 ≤ X → ((ball X).card:ℝ) ≤ C*X) (I : Idl) (hx : 0 ≤ X) :
    ((multiples I X).card:ℝ) ≤ 2*C*X*invN I := by
  have hu : (multiples I X).card ≤ ∑ _J ∈ ball (X * invN I), 2 :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => gens_card _)
  rw [sum_const,smul_eq_mul] at hu
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hh
  linarith [hc _ (mul_nonneg hx (invN_nonneg I))]

theorem small_or_clean (hL : 100000 ≤ L) (ha : a ∈ disk (extent L)) (hf : F ≠ 0)
    (hb : ell F ≤ 1) (hi : Rough L I) (he : prin a = F*I) (hu : a ∉ exceptions L) :
    793/100*L ≤ ell I ∧ Squarefree I := by
  have hn := he.trans_ne (mul_ne_zero hf hi.1)
  have hv := (mem_disk (extent_pos _).le).mp ha
  have hl : ell (prin a) = ell F + ell I := by rw [he,ell_mul hf hi.1]
  constructor
  · by_contra! hh
    exact hu (mem_union_left _ (mem_multiples ((ell_le hn).mp (by linarith)) hn (one_dvd _)))
  by_contra hh
  obtain ⟨p,hp,hd⟩ := unclean hi.1 hh
  have hd' := (dvd_mul_right p p).trans hd
  have hi' : I ∣ prin a := by rw [he];exact dvd_mul_left ..
  have h₁ := ell_mono (hd'.trans hi') hn
  have h₂ := log_le_log (mass_pos hn) hv
  change ell (prin a) ≤ _ at h₂
  have hs : p ∈ band L (8*L) := mem_band.mpr
    ⟨hp,hi.2 _ hp hd',by linarith [(log_extent L).2]⟩
  exact hu (mem_union_right _ (mem_biUnion.mpr
    ⟨p,hs,mem_multiples hv hn (hd.trans hi')⟩))

theorem large_inverse (hp : p ∈ band L (8*L)) :
    invN p ≤ exp (-L) := by
  obtain ⟨hp,h,_⟩ := mem_band.mp hp
  rw [exp_neg,invN]
  exact inv_anti₀ (exp_pos _) (by rw [← exp_ell hp.ne_zero];exact exp_le_exp.mpr h.le)

theorem card_repetitive {C : ℝ} (hp : 1 ≤ C)
    (hc : ∀ X : ℝ, 0 ≤ X → ((ball X).card:ℝ) ≤ C*X)
    (hl : (∑ p ∈ band L (8*L), invN p) ≤ 4) :
    ((repetitive L).card:ℝ) ≤ 16*C*radius L*exp (-L) := by
  have hh : (repetitive L).card ≤ ∑ p ∈ band L (8*L), (multiples (p*p) (extent L)).card :=
    card_biUnion_le
  have he := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_sum] at he
  have hp' : 0 ≤ C := by linarith
  have hx : extent L ≤ 2*radius L := by unfold extent;linarith [radius_pos L]
  apply he.trans
  calc
    _ ≤ ∑ p ∈ band L (8*L), 2*C*extent L*(exp (-L)*invN p) := by
      refine sum_le_sum fun p h => (card_multiples hc _ (extent_pos _).le).trans ?_
      rw [invN_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (large_inverse h) (invN_nonneg _))
        (mul_nonneg (by positivity) (extent_pos L).le)
    _ = 2*C*extent L*(exp (-L) * ∑ p ∈ band L (8*L), invN p) := by rw [← mul_sum,← mul_sum]
    _ ≤ 2*C*(2*radius L)*(exp (-L)*4) := by
      have h₀ : 0 ≤ ∑ p ∈ band L (8*L), invN p := sum_nonneg fun _ _ => invN_nonneg _
      have h₁ := radius_pos L
      have h₂ := extent_pos L
      gcongr
    _ = _ := by ring

theorem exceptions_small :
    ∀ᶠ L in atTop, ((exceptions L).card:ℝ) ≤ radius L * loss L 20 := by
  obtain ⟨C,hp,hc⟩ := ball_count
  have hh := prime_band (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 8)
  have hlog : log ((8:ℝ)/1) < 4 := by
    rw [div_one,log_lt_iff_lt_exp (by norm_num)]
    have hx := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 4
    rw [← exp_nat_mul] at hx
    norm_num at hx
    linarith
  filter_upwards [hh.eventually_lt_const hlog,loss_small 21 (9/1000) (by norm_num),
    eventually_ge_atTop (18*C)] with L hL hl h
  rw [one_mul] at hL
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (multiples 1 (exp (7931/1000*L)))
    (repetitive L))
  rw [Nat.cast_add] at h₀
  have h₁ := card_multiples hc 1 (exp_pos (7931/1000*L)).le
  rw [invN_one,mul_one] at h₁
  have h₂ := card_repetitive hp hc hL.le
  have h₃ : exp (7931/1000*L) = radius L * exp (-(9/1000)*L) := by
    rw [radius,← exp_add];congr 1;ring
  rw [h₃] at h₁
  have h₄ := (exp_le_exp.mpr (show -L ≤ -(9/1000)*L by linarith)).trans hl
  have h₅ := mul_nonneg (zero_le_one.trans hp) (radius_pos L).le
  apply h₀.trans
  rw [h₃]
  apply le_trans _ (loss_pay (by linarith : 0 < L) (radius_pos L).le 20 h)
  rw [show (20:ℕ)+1 = 21 from rfl]
  linarith [mul_le_mul_of_nonneg_left hl h₅,mul_le_mul_of_nonneg_left h₄ h₅]

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, BadSide.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def Complete (B : ℝ) (I : Idl) := ∀ p : Idl, Prime p → ell p ≤ B → p ∣ I

theorem Channel.reduce (h : Channel F D r) (hB : 2 ≤ B) (hd : Complete B D)
    (hr : red (F*D) a = red (F*D) r) (hh : Avoid (band B L) (prin a)) :
    ∃ I, prin a = F*I ∧ Rough L I := by
  have same (J : Idl) (hj : J ∣ F*D) : J ∣ prin a ↔ J ∣ prin r := by
    rw [← red_iff_dvd,← red_iff_dvd,red_lower (Ideal.dvd_iff_le.mp hj) hr]
  obtain ⟨I,hi⟩ := (same F (dvd_mul_right ..)).mpr h.common
  have avoid (p : Idl) (hp : Prime p) (he : ell p ≤ B) : ¬ p ∣ I := by
    intro h₁
    have hx := hd _ hp he
    exact h.exactness _ hp hx ((same (F*p) (mul_dvd_mul_left _ hx)).mp
      (by rw [hi];exact mul_dvd_mul_left _ h₁))
  have hn : I ≠ 0 := fun he => avoid _ ram_prime (by linarith [ell_ram]) (by rw [he];simp)
  refine ⟨I,hi,hn,?_⟩
  intro p hp hv
  by_contra! hu
  have hb := lt_of_not_ge fun hh => avoid p hp hh hv
  exact hh p (mem_band.mpr ⟨hp,hb,hu⟩) (hv.trans (by rw [hi];exact dvd_mul_left ..))

def deficient (H : Idl) (r z : R) (B L : ℝ) :=
  (disk (extent L)).filter (fun a => red H a = red H r ∧
    Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) ∧ ¬Irreducible a)

theorem mem_deficient : a ∈ deficient H r z B L ↔
    a ∈ disk (extent L) ∧ red H a = red H r ∧
      Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) ∧ ¬Irreducible a := mem_filter

namespace Stage

theorem weighted_bad (h : Stage F D r B L) (hd : Complete B D) (hf : Mode u F) (z : R) :
    793/100*L*((deficient (F*D) r z B L \ exceptions L).card:ℝ) ≤
      income F D r (batch F L u) (outgoing B L z) := by
  have hl (a) (ha : a ∈ deficient (F*D) r z B L \ exceptions L) :
      793/100*L ≤ totalLog F (batch F L u) a := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    obtain ⟨ha,hr,hh,_,hb⟩ := mem_deficient.mp ha
    obtain ⟨I,hi,hI⟩ := h.line.reduce h.data.source.low hd hr hh
    obtain ⟨hs,hs'⟩ := small_or_clean h.data.big ha h.line.fixed h.small hI hi he
    exact hs.trans (earns_total h.data.big hI hs' h.line.fixed hf hi ha hb)
  have hs (a) (ha : a ∈ deficient (F*D) r z B L \ exceptions L) :
      red (F*D) a = red (F*D) r ∧ outgoing B L z a = 1 := by
    obtain ⟨_,hr,_,hh,_⟩ := mem_deficient.mp (mem_sdiff.mp ha).1
    exact ⟨hr,bit_yes ((safe_meetZ ..).mpr hh)⟩
  have he := (sum_le_sum hl).trans (le_income (fun _ ht => ticket_prime ht)
    (fun _ => bit_nonneg _) hs)
  rwa [sum_const,nsmul_eq_mul,mul_comm] at he

theorem lower_joint (h : Stage F D r B L) :
    source F D L ≤ 9 * L^5 * jointTerm (F*D) B L := by
  have hm := main_pos h.line.full h.data.source.low L
  have hv := (Sieve.switched_dim.regular h.data.source.low L).V_pos
  have hi := h.data.source.inv Sieve.switched_dim (by linarith [h.data.big] : 1 ≤ L)
  rw [inv_le_iff_one_le_mul₀ hv] at hi
  apply h.mainLower.trans
  rw [jointTerm]
  have hh := mul_le_mul_of_nonneg_left hi (mul_pos h.sound.pos hm).le
  linarith

def Budgeted (F D : Idl) (L : ℝ) :=
  9000 / (residueDensity D * invN F) ≤ L ∧ ((exceptions L).card:ℝ) ≤ radius L * loss L 20

theorem budgeted (F D : Idl) : ∀ᶠ L in atTop, Budgeted F D L :=
  (eventually_ge_atTop _).and exceptions_small

theorem residual (h : Stage F D r B L) (he : Budgeted F D L) :
    radius L * loss L 20 ≤ jointTerm (F*D) B L / 1000 := by
  have hv := joint_pos h.line.full h.data.source.low L
  have hp := h.sound.pos
  have hc := mul_pos (residueDensity_bounds h.line.modulus).1 (invN_pos h.line.fixed)
  have hx := h.lower_joint
  rw [source,show residueDensity D * (radius L * invN F) =
    (residueDensity D * invN F)*radius L by ring] at hx
  have hl := (div_le_iff₀ hc).mp he.1
  have h₁ : 9000 ≤ (residueDensity D * invN F) * L := by linarith
  apply (mul_le_mul_iff_right₀ (mul_pos hc hp)).mp
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (loss_anti (by linarith [h.data.big] : 1 ≤ L) (by decide : 6 ≤ 20)) (radius_pos L).le)
      (mul_pos hc hp).le)
  have ht : L^6 * loss L 6 = 1 := by
    rw [loss_mul hp 6 0]
    simp [loss]
  have hr := mul_le_mul_of_nonneg_right hx (mul_pos hp (loss_pos L 6)).le
  have hs := congrArg (fun y => y * jointTerm (F*D) B L) ht
  linarith [mul_le_mul_of_nonneg_right h₁ hv.le]


theorem deficiency (h : Stage F D r B L) (hd : Complete B D) (hf : Mode u F)
    (he : Budgeted F D L) (hz : Good (band B L) z) :
    ((deficient (F*D) r z B L).card:ℝ) ≤
      (104/100*allowance u+2/1000) * jointTerm (F*D) B L := by
  let S := deficient (F*D) r z B L
  have hw := (h.weighted_bad hd hf z).trans ((h.payout hz u).trans
    (add_le_add le_rfl (h.residual he)))
  have hv := joint_pos h.line.full h.data.source.low L
  have hl := h.sound.pos
  have hs : ((S \ exceptions L).card:ℝ) ≤
      (104/100*allowance u+1/1000)*jointTerm (F*D) B L := by
    apply (mul_le_mul_iff_right₀ hl).mp
    have hi := mul_le_mul_of_nonneg_right h.data.big hv.le
    unfold jointTerm at hi hw hv ⊢
    unfold S
    cases u <;> norm_num [allowance] at hw ⊢ <;> linarith
  have hh : S ⊆ (S \ exceptions L) ∪ exceptions L := by
    intro x hx
    by_cases he : x ∈ exceptions L
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  change (S.card:ℝ) ≤ _
  linarith [he.2.trans (h.residual he)]

end Stage
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Alignment.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def Aligned (H : Idl) (r : R) (B : ℝ) (u : Bool) : Prop :=
  ∃ F D : Idl, H=F*D ∧ Channel F D r ∧ Complete B D ∧ Mode u F

theorem Complete.not_two (h : Complete B D) (hb : 2 ≤ B) : ¬ D ∣ prin 2 := by
  let q := rootId (0 : ZMod 3) (by decide)
  have hn : q.absNorm = 3 := norm_rootId _ _
  have hp := prime_of_norm (show q.absNorm.Prime by rw [hn];decide)
  have he : ell q ≤ B := by
    rw [ell,mass,hn]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  intro hd
  have hs := Ideal.absNorm.map_dvd ((h q hp he).trans hd)
  change q.absNorm ∣ (prin 2).absNorm at hs
  rw [hn,prin,map_ofNat,show (Ideal.span {(2:O)}).absNorm = 4 by simpa using norm_int 2] at hs
  exact absurd hs (by decide)

theorem free_line (hn : H ≠ 0) (hb : 2 ≤ B) (ha : Below B H) (hc : Complete B H)
    (hr : ∀ p : Idl, Prime p → ell p ≤ B → ¬p ∣ prin r) (u : Bool) :
    Aligned H r B u := by
  refine ⟨1,H,(one_mul _).symm,⟨one_ne_zero,hn,one_dvd _,?_,hc.not_two hb⟩,
    hc,Or.inl rfl⟩
  intro p hp hd
  rw [one_mul]
  exact hr p hp (ha p hp hd)

theorem pick (z : R) (hb : 2 ≤ B) :
    ∃ (H : Idl) (r : R), H ≠ 0 ∧ Below B H ∧
      Aligned H r B false ∧ Aligned H (z-r) B true := by
  let s := (primes B).erase ram
  let H := modulus s
  let D := ram * md s
  have hs : ∀ p ∈ s, Prime p ∧ p ≠ ram :=
    fun _ hp => ⟨(mem_primes.mp (mem_erase.mp hp).2).1,(mem_erase.mp hp).1⟩
  have hq (p : Idl) (hp : Prime p) (he : ell p ≤ B) (hn : p ≠ ram) : p ∈ s :=
    mem_erase.mpr ⟨hn,mem_primes.mpr ⟨hp,he⟩⟩
  have hn : H ≠ 0 := modulus_nz hs
  have he : H = ram*D := by unfold H D modulus md;rw [sq,mul_assoc]
  have hd : D ∣ H := he.symm ▸ dvd_mul_left D ram
  have hp : Primes s := fun _ h => (hs _ h).1
  have hc : Complete B D := by
    intro p h ht
    by_cases ha : p = ram
    · rw [ha];exact dvd_mul_right ..
    exact ((hp.mem h).mpr (hq _ h ht ha)).trans (dvd_mul_left ..)
  have hc' : Complete B H := fun p h ht => (hc p h ht).trans hd
  have ht : Below B H := by
    intro p h hv
    by_contra! hx
    have hne : p ≠ ram := by rintro rfl; linarith [ell_ram]
    have hu := modulus_coprime hs h hne (fun hc => hx.not_ge (mem_primes.mp
      (mem_erase.mp hc).2).2)
    exact h.not_isUnit (hu.symm.isUnit_of_dvd hv)
  obtain ⟨w,hw⟩ := presieve z hs
  obtain ⟨r,hr⟩ := red_surj H w
  obtain ⟨h₁,h₂,h₃⟩ := hw r hr
  refine ⟨H,r,hn,ht,?_,free_line hn hb ht hc' ?_ true⟩
  · by_cases ha : ram ∣ prin r
    · refine ⟨ram,D,he,⟨ram_nz,ne_zero_of_dvd_ne_zero hn hd,ha,?_,hc.not_two hb⟩,
        hc,Or.inr ⟨rfl,rfl⟩⟩
      intro p h hv hj
      by_cases h' : p = ram
      · rw [h',← sq] at hj
        exact h₁ hj
      exact (h₃ p (hq p h (ht p h (hv.trans hd)) h')).1 ((dvd_mul_left ..).trans hj)
    refine free_line hn hb ht hc' ?_ false
    intro p h hh
    by_cases h' : p = ram
    · rwa [h']
    exact (h₃ p (hq p h hh h')).1
  intro p h hh
  by_cases h' : p = ram
  · rwa [h']
  exact (h₃ p (hq p h hh h')).2

theorem Aligned.bound (h : Aligned H r B u) (hb : Sieve.Base B)
    (hl : Below B H) (hz : prin z ≠ 0) (hz' : ell (prin z) ≤ B) :
    ∀ᶠ L in atTop, ((deficient H r z B L).card:ℝ) ≤
      (104/100*allowance u+2/1000) * jointTerm H B L := by
  obtain ⟨F,D,rfl,hf,hc,hm⟩ := h
  have h₁ : ell F ≤ 1 := by
    rcases hm with rfl|⟨_,rfl⟩
    · rw [ell_one];norm_num
    exact ell_ram.le
  filter_upwards [stage hf hb h₁ hl,Stage.budgeted F D] with L ha he
  exact ha.deficiency hc hm he (Avoid.of_small hz (fun p hp =>
    hz'.trans_lt (mem_band.mp hp).2.1)).good

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Conclusion.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


theorem pigeonhole (hz : ShortShift L z)
    (hl : ((deficient H r z B L).card:ℝ) + (deficient H (z-r) z B L).card <
      (duo H r z B L).card) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  by_contra h
  let S := duo H r z B L
  have h₁ : (S.filter (fun a => ¬Irreducible a)).card ≤
      (deficient H r z B L).card := by
    apply card_le_card
    intro a ha
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    obtain ⟨ha,hr,hh,ht⟩ := mem_duo.mp ha
    exact mem_deficient.mpr ⟨outer_subset L ha,hr,hh,ht,hn⟩
  have h₂ : (S.filter Irreducible).card ≤ (deficient H (z-r) z B L).card := by
    apply card_le_card_of_injOn (z-·) _ (fun _ _ _ _ he => sub_right_inj.mp he)
    intro a ha
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨ha,hr,hh,ht⟩ := mem_duo.mp ha
    refine mem_deficient.mpr ⟨swap_shift ha hz,by rw [map_sub,map_sub,hr],ht,?_,?_⟩
    · rw [sub_sub_cancel];exact hh
    · exact fun hv => h ⟨a,z-a,hu,hv,add_sub_cancel ..⟩
  have ht := add_le_add h₂ h₁
  rw [card_filter_add_card_filter_not] at ht
  have he := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add,add_comm] at he
  exact hl.not_ge he

theorem nonzero_sum (z : R) (hz : z ≠ 0) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  have hn := prin_nz hz
  obtain ⟨B,hb,he⟩ := (Sieve.base.and (eventually_ge_atTop (ell (prin z)))).exists
  obtain ⟨H,r,hH,hl,h₁,h₂⟩ := pick z hb.low
  obtain ⟨L,hL,hz',ha,hc⟩ := ((local_ok hb hH hl).and ((tiny_fixed z).and
    ((h₁.bound hb hl hn he).and (h₂.bound hb hl hn he)))).exists
  have hg : Good (band B L) z :=
    (Avoid.of_small hn (fun _ hp => he.trans_lt (mem_band.mp hp).2.1)).good
  have hd := hL.duo hg r
  have hv := joint_pos hH hb.low L
  apply pigeonhole (H:=H) (r:=r) (B:=B) hz'
  norm_num [allowance] at ha hc
  linarith

theorem representation (z : R) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  by_cases hz : z = 0
  · obtain ⟨a,_,ha,_,_⟩ := nonzero_sum 1 one_ne_zero
    have h : Associated a (-a) := ⟨(-1 : Rˣ),by simp⟩
    exact ⟨a,-a,ha,h.irreducible ha,by rw [add_neg_cancel,hz]⟩
  exact nonzero_sum z hz

end Irred33
end
end
