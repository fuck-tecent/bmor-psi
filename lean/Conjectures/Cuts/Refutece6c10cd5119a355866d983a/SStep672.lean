import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.MediumPrime
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.MediumCert
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SStatement
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma rank_medium {q : ℕ} (hw : P.IsPower q) (hq : needed P.n ≤ q) (hn : P.n ≤ 33) :
    (needed P.n:ℝ)*log (floorPrime P.n) ≤ P.ht ∧ 27 ≤ P.ht-log P.n-log 2 := by
  obtain ⟨hm,hz,hz',hc,_⟩ := cert P.n P.hn hn
  have np := P.hn
  have qp : 0 < q := by omega
  have hb := P.big_medium hw (by omega) hn
  have l : (needed P.n:ℝ)*log P.n < P.ht :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg P.n))
      (P.ht_gt hw hb qp)
  have count : (Nat.primesLE (floorPrime P.n-1)).card < P.base.card := by
    rw [primes_eq _ (by omega)]
    by_contra! b
    have u := (Nat.mul_le_mul_left (needed P.n) b).trans hc
    have v : (needed P.n:ℝ)*P.base.card ≤ (↑(needed P.n-1):ℝ)*P.n := by exact_mod_cast u
    rw [Nat.cast_sub (by omega),Nat.cast_one] at v
    have u₁ := mul_le_mul_of_nonneg_right v P.ht_pos.le
    have u₂ := mul_lt_mul_of_pos_left l (show (0:ℝ)<P.n by exact_mod_cast P.n_pos)
    have u₃ := mul_le_mul_of_nonneg_left P.card_lower (Nat.cast_nonneg (α:=ℝ) (needed P.n))
    linarith only [u₁,u₂,u₃]
  have main : (needed P.n:ℝ)*log (floorPrime P.n) ≤ P.ht :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg _))
      (P.rank_ht hw hb qp (by omega) count)
  refine ⟨main,?_⟩
  have l1 := log_le_log (by positivity : (0:ℝ)<P.n)
    (show (P.n:ℝ) ≤ floorPrime P.n by exact_mod_cast hz.le)
  have l2 := log_le_log (by norm_num : (0:ℝ)<2^2)
    (show (2:ℝ)^2 ≤ floorPrime P.n by exact_mod_cast (show 2^2 ≤ floorPrime P.n by omega))
  rw [log_pow] at l2
  norm_num at l2
  have h23 := mul_le_mul_of_nonneg_right (show (23:ℝ) ≤ needed P.n by exact_mod_cast hm)
    (log_natCast_nonneg (floorPrime P.n))
  linarith only [main,h23,l1,l2,log_two_gt_d9]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def toll (i : ℕ) := P.smallPart i * (if P.idx 2 = i then 2^(bump P.n) else 1)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma toll_pos (i : ℕ) : 0 < P.toll i := by
  unfold toll
  have := P.small_pos i
  split <;> positivity

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma cover_toll {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q)
    (hn : P.n ≤ 33) {i : ℕ} (hi : i ≤ P.n) : Cover 7 (P.term i) (P.toll i) := by
  intro p
  have up : (P.smallPart i).factorization p.val ≤ (P.toll i).factorization p.val :=
    (Nat.factorization_le_iff_dvd (P.small_pos _).ne' (P.toll_pos _).ne').mpr
      (dvd_mul_right _ _) p.val
  by_cases hd : p.val ∣ P.term i
  · have hp := P.term_in_total p.property hi hd
    by_cases hj : P.idx p.val = i
    · by_cases he : 7 ≤ (P.term i).factorization p.val
      · exact .inl he
      have lt : P.e p.val < 7 := by unfold e; rw [hj]; omega
      have p2 : p.val = 2 := by
        have e := p.property.two_le
        by_contra h
        have := P.leader_odd hw hq hn hp (by omega)
        omega
      rw [p2] at hj hp lt
      have big : ¬P.n ≤ 17 := by
        intro h
        have h₁ := P.delete_bound hp
        have h₂ := P.vf_lower hw hp
        have h₃ := P.vf_low_n h
        omega
      right
      rw [toll,ite_eq_left hj, bump, ite_eq_right big, Nat.factorization_mul (P.small_pos _).ne'
        (by decide),Finsupp.add_apply,p2,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
      rw [p2] at he
      omega
    · right; exact le_trans (by rw [P.small_fac hp,extra, ite_eq_right hj]) up
  · right; rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def bill (i : ℕ) : ℝ := log (P.toll i)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma bill_nn (i : ℕ) : 0 ≤ P.bill i := log_natCast_nonneg _

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma bill_total : ∑ i ∈ range (P.n+1), P.bill i ≤
      (bump P.n:ℝ)*log 2 + log (P.n.factorial:ℝ) := by
  have sub : ∏ i ∈ range (P.n+1), P.toll i ≤ P.n.factorial * 2^(bump P.n) := by
    unfold toll
    have hh : P.idx 2 ∈ range (P.n+1) := by simpa using P.idx_le 2
    rw [prod_mul_distrib]
    simp only [prod_ite_eq,ite_eq_left hh]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.factorial_pos _) P.part_prod_dvd)
  have r : (∏ i ∈ range (P.n+1), (P.toll i:ℝ)) ≤ (P.n.factorial:ℝ)*2^(bump P.n) := by
    exact_mod_cast sub
  have hp (i : ℕ) (_ : i ∈ range (P.n+1)) : 0 < (P.toll i:ℝ) := by exact_mod_cast P.toll_pos i
  have f := Nat.factorial_pos P.n
  have lg := log_le_log (prod_pos hp) r
  rw [log_prod (fun i hi => (hp i hi).ne'),log_mul (by positivity) (by positivity),log_pow,add_comm (log (P.n.factorial:ℝ))] at lg
  exact lg

end AP
end Next672
end

end

section

noncomputable section
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 100000 in
lemma shift_bill (j : ℕ) (hj : j ≤ 2) :
    ∑ i ∈ range (P.n-1), P.bill (i+j) ≤ (bump P.n:ℝ)*log 2 + log (P.n.factorial:ℝ) := by
  have ss : range (j+(P.n-1)) ⊆ range (P.n+1) :=
    range_mono (by have := P.hn; omega)
  have h := (sum_le_sum_of_subset_of_nonneg (f := P.bill) ss (fun i _ _ => P.bill_nn i)).trans P.bill_total
  rw [sum_range_add] at h
  have h₀ : 0 ≤ ∑ i ∈ range j, P.bill i := sum_nonneg (fun i _ => P.bill_nn i)
  have l := (le_add_of_nonneg_left h₀).trans h
  simpa only [Nat.add_comm j] using l

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 100000 in
def cost (i : ℕ) : ℝ := 0.45 * P.bill (i+2) + (5/6)*(P.bill i + P.bill (i+1))

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 100000 in
lemma sum_cost : ∑ i ∈ range (P.n-1), P.cost i ≤
    (0.45+5/3)*((bump P.n:ℝ)*log 2 + log (P.n.factorial:ℝ)) := by
  have h0 := P.shift_bill 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := P.shift_bill 1 (by decide)
  have h2 := P.shift_bill 2 (by decide)
  unfold cost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  linarith only [h0,h1,h2]

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 100000 in
lemma medium_step {q : ℕ} (hw : P.IsPower q) (hq : needed P.n ≤ q)
    (hn : P.n ≤ 33) (i : ℕ) (hi : i+2 ≤ P.n) :
    7 * P.ht ≤ 397 * log 2 + 7 * log P.n + 60*P.cost i := by
  have h23 := (cert P.n P.hn hn).1.trans hq
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  have lt := (P.triple_bounds hi hg ht hu hv tp).1
  have lb := (P.rank_medium hw hq hn).2
  have gt : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have vt : V ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ gt
    rw [hv,ht]
    unfold term; nlinarith [P.hd]
  have a := arch_C (s:=2 / six.d) (by rw [d_six];norm_num) (by rw [d_six];norm_num)
    tp vp up vt (by omega)
  rw [add_comm ((V:ℝ)^_),d_six] at a
  have ct := cover_cut (P.cover_toll hw h23 hn hi) hg ht (P.term_pos _)
  have cu := cover_scale (P.cover_toll hw h23 hn (i:=i+1) (by omega)) hg hu
    (P.term_pos _) (P.toll_pos _)
  have cv := cover_cut (P.cover_toll hw h23 hn (i:=i) (by omega)) hg hv (P.term_pos _)
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have eq : (U:ℤ) - V = T := by omega
  have h := rational_bound (f:=6) (r:=5/6) glob valid_six_672 (by rw [d_six]; norm_num)
    (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) tp up vp cop ct cu cv
    (X:=(U:ℤ)) (Y:=(V:ℤ)) (by simp) (by simp) eq
    (by linarith only [lb,lt,log_two_gt_d9] : 9 ≤ (2/6)*log T + (4/3)*log 2)
    (by rw [d_six];exact a)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (by have := P.toll_pos (i+1); positivity)] at h
  unfold cost bill
  linarith only [h,expense_six,lt,log_two_gt_d9]

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 100000 in
theorem medium_false {q : ℕ} (hq : needed P.n ≤ q) (hn : P.n ≤ 33) :
    ¬P.IsPower q := by
  intro hw
  have l := (P.rank_medium hw hq hn).1
  have t := ample P.hn hn
  have r : 0 ≤ (P.n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast P.n_pos)
  have s : ∑ _i ∈ range (P.n-1), 7 * P.ht ≤
      ∑ i ∈ range (P.n-1), (397 * log 2 + 7 * log P.n + 60*P.cost i) := by
    apply sum_le_sum
    intro i hi
    exact P.medium_step hw hq hn _ (by rw [mem_range] at hi;omega)
  rw [sum_const,sum_add_distrib,sum_const,←mul_sum,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub P.n_pos,Nat.cast_one] at s
  linarith only [t,s,P.sum_cost,mul_le_mul_of_nonneg_left l r]

end AP
set_option maxHeartbeats 2700000 in
set_option maxRecDepth 100000 in
theorem medium_power {a d k q : ℕ} (ha : 0 < a) (hd : 0 < d) (cop : a.Coprime d)
    (hk : 4 ≤ k) (hk' : k ≤ 34) (hq : AP.needed (k-1) ≤ q) (y : ℕ) :
    (∏ i ∈ range k, (a+i*d)) ≠ y^q := by
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,cop⟩
  intro e
  apply P.medium_false hq (by dsimp [P]; omega)
  exact ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩

end Next672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def FinsetForm (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (a d : ℕ), 0 < a → 0 < d → a.gcd d = 1 →
    (s : Set ℕ) = {a + i • d | (i : ℕ) (_ : (i : ℕ∞) < (k : ℕ∞))} →
    ∀ y : ℕ, (∏ i ∈ s, i) ≠ y^l

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem NoPower.toFinset {k l : ℕ} (h : NoPower k l) : FinsetForm k l := by
  intro s a d ha hd hc hs y
  have he : s = (range k).image (fun i => a+i*d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [hs]
    simp
  have hi : Set.InjOn (fun i => a + i*d) ↑(range k) :=
    fun i _ j _ h' => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h')
  rw [he,prod_image hi]
  exact h a d ha hd hc y

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem finset_long {k l : ℕ} (hk : 110 ≤ k) (hl : 2 ≤ l) : FinsetForm k l :=
  NoPower.toFinset (fun _ _ ha hd hc y => long_progressions ha hd hc hk hl y)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem finset_all_of_published (s : Published) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (complete_of_short s.toShort hk hl).toFinset,fun _ => trivial⟩

end Step672
end

end

section



end
