import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Short
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.MediumCert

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
open Finset

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def gap (i j : ℕ) := (i-j)+(j-i)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def indexFac (n t : ℕ) := t.factorial * (n-t).factorial
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def column (n q p t i : ℕ) : ZMod q :=
  if n < t then 0 else if i=t then - ((indexFac n t).factorization p : ZMod q)
  else ((gap i t).factorization p : ZMod q)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma hit_zero {a d m : ℕ} (h : d.Coprime m) (hm : 0 < m) :
    ∃ i < m, m ∣ a+i*d := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime d h
  let x : ZMod m := -(a:ZMod m) * (↑(u⁻¹) : ZMod m)
  refine ⟨x.val,ZMod.val_lt _,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,← ZMod.coe_unitOfCoprime d h]
  change (a:ZMod m) + (-(a:ZMod m) * (↑(u⁻¹) : ZMod m)) * u = 0
  rw [mul_assoc,Units.inv_mul,mul_one,add_neg_cancel]

namespace AP
variable (P : AP)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma power_total {q : ℕ} (hw : P.IsPower q) (p : ℕ) :
    (P.total.factorization p : ZMod q) = 0 := by
  obtain ⟨y,hy⟩ := hw
  rw [hy,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.cast_mul,ZMod.natCast_self,zero_mul]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma peak_dvd {p h : ℕ} (hp : p ∈ P.base) (hl : p^h ≤ P.n) :
    p^h ∣ P.term (P.idx p) := by
  have pr := P.prime p hp
  have cop := (pr.coprime_iff_not_dvd.mpr (P.not_dvd_step hp)).symm.pow_right h
  obtain ⟨j,hj,dv⟩ := hit_zero (a:=P.a) cop (pow_pos pr.pos h)
  apply (pr.pow_dvd_iff_le_factorization (P.term_pos _).ne').mpr
  exact ((pr.pow_dvd_iff_le_factorization (P.term_pos j).ne').mp dv).trans
    (P.max_e _ _ (hj.le.trans hl))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma exact_left {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i < P.idx p) :
    (P.term i).factorization p = (P.idx p - i).factorization p := by
  apply le_antisymm (P.dist_left hp hi)
  let e := (P.idx p - i).factorization p
  have he : p^e ∣ P.idx p-i := Nat.ordProj_dvd _ _
  have hd := P.peak_dvd hp ((Nat.le_of_dvd (Nat.sub_pos_of_lt hi) he).trans
    ((Nat.sub_le _ _).trans (P.idx_le p)))
  rw [show P.term (P.idx p) = P.term i+(P.idx p-i)*P.d by
    rw [term,term,add_assoc,←Nat.add_mul,Nat.add_sub_of_le hi.le]] at hd
  exact ((P.prime p hp).pow_dvd_iff_le_factorization (P.term_pos i).ne').mp
    ((Nat.dvd_add_left (dvd_mul_of_dvd_left he P.d)).mp hd)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma exact_right {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i ≤ P.n) (hj : P.idx p < i) :
    (P.term i).factorization p = (i-P.idx p).factorization p := by
  apply le_antisymm (P.dist_right hp hi hj)
  let e := (i-P.idx p).factorization p
  have he : p^e ∣ i-P.idx p := Nat.ordProj_dvd _ _
  have hd := P.peak_dvd hp ((Nat.le_of_dvd (Nat.sub_pos_of_lt hj) he).trans
    ((Nat.sub_le _ _).trans hi))
  apply ((P.prime p hp).pow_dvd_iff_le_factorization (P.term_pos i).ne').mp
  rw [show P.term i = P.term (P.idx p)+(i-P.idx p)*P.d by
    rw [term,term,add_assoc,←Nat.add_mul,Nat.add_sub_of_le hj.le]]
  exact dvd_add hd (dvd_mul_of_dvd_left he _)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
theorem exact_delete {p : ℕ} (hp : p ∈ P.base) :
    P.total.factorization p = P.e p + (indexFac P.n (P.idx p)).factorization p := by
  let j := P.idx p
  have hj : j ≤ P.n := P.idx_le p
  let f i := (P.term i).factorization p
  have left : ∑ i ∈ range j, f i = j.factorial.factorization p := by
    rw [← sum_range_reflect f j, ← sum_factorial]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have h := P.exact_left hp (show j-1-i < j by omega)
    change f (j-1-i) = (j-(j-1-i)).factorization p at h
    rw [show j-(j-1-i) = i+1 by omega] at h
    exact h
  have right : ∑ i ∈ range (P.n-j), f (j+1+i) = (P.n-j).factorial.factorization p := by
    rw [← sum_factorial]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have h := P.exact_right hp (show j+1+i ≤ P.n by omega) (show j < j+1+i by omega)
    change f (j+1+i) = (j+1+i-j).factorization p at h
    rw [show j+1+i-j = i+1 by omega] at h
    exact h
  rw [P.vf_total,indexFac,Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _),Finsupp.add_apply]
  change ∑ i ∈ range (P.n+1), f i = f j + (j.factorial.factorization p + (P.n-j).factorial.factorization p)
  rw [show P.n+1 = (j+1)+(P.n-j) by omega,sum_range_add,sum_range_succ,left,right]
  omega

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def peak (p : ℕ) := if p ∈ P.base then P.idx p else P.n+1

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma peak_le (p : ℕ) : P.peak p ≤ P.n+1 := by
  unfold peak;split <;> have := P.idx_le p <;> omega

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma absent {p i : ℕ} (hp : p ∉ P.base) (hi : i ≤ P.n) : (P.term i).factorization p = 0 := by
  by_cases pr : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hp (P.mem_base.mpr ⟨pr,hd.trans (dvd_prod_of_mem P.term (mem_range.mpr (by omega)))⟩)
  · exact (Nat.factorization_eq_zero_iff _ _).mpr (.inl pr)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma column_peak {q : ℕ} (hw : P.IsPower q) (p : ℕ) {i : ℕ} (hi : i ≤ P.n) :
    ((P.term i).factorization p : ZMod q) = column P.n q p (P.peak p) i := by
  unfold peak column
  by_cases hp : p ∈ P.base
  · rw [ite_eq_left hp,ite_eq_right (not_lt.mpr (P.idx_le p))]
    split
    · next h =>
        subst i
        have l := P.power_total hw p
        rw [P.exact_delete hp,Nat.cast_add] at l
        exact eq_neg_of_add_eq_zero_left l
    · next h =>
        unfold gap
        rcases lt_or_gt_of_ne h with e|e
        · rw [P.exact_left hp e,Nat.sub_eq_zero_of_le e.le,zero_add]
        · rw [P.exact_right hp hi e,Nat.sub_eq_zero_of_le e.le,add_zero]
  · simp [hp,P.absent hp hi]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma large_zero {q p i : ℕ} (hw : P.IsPower q) (hi : i ≤ P.n) (h : P.n < p) :
    ((P.term i).factorization p : ZMod q) = 0 := by
  by_cases hp : p ∈ P.base
  · rw [P.column_peak hw p hi,peak,ite_eq_left hp,column,ite_eq_right (not_lt.mpr (P.idx_le p))]
    split
    · have d := Nat.factorial_mul_factorial_dvd_factorial (P.idx_le p)
      have e := Nat.factorization_eq_zero_of_not_dvd
        (show ¬p ∣ indexFac P.n (P.idx p) from fun f =>
          h.not_ge ((P.prime _ hp).dvd_factorial.mp (f.trans d)))
      simp [e]
    · have v : gap i (P.idx p) < p := by unfold gap; have := P.idx_le p;omega
      simp [Nat.factorization_eq_zero_of_lt v]
  · simp [P.absent hp hi]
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

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 100000 in
lemma represented {p : ℕ} (hp : p.Prime) (hn : p ≤ P.n) (hd : ¬ p ∣ P.d) :
    p ∈ P.base := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime P.d (hp.coprime_iff_not_dvd.mpr hd).symm
  let i := (-(P.a : ZMod p) * (↑u⁻¹ : ZMod p))
  refine P.term_in_total hp (i.val_lt.le.trans hn) ?_
  rw [← ZMod.natCast_eq_zero_iff, term,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have he : (P.d : ZMod p) = ↑u := (ZMod.coe_unitOfCoprime _ _).symm
  rw [he]
  simp [i, mul_assoc]

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 100000 in
lemma odd_test {n : ℕ} (l : 10≤n) (u : n≤37) :
    ∃ p : ℕ, p.Prime ∧ p≤n ∧ n<2*p ∧
      n^n < p^(2*(n-((range (n+1)).filter Nat.Prime).card)) := by
  have pass : ∀ i : Fin 38, 10≤ i.val → ∃ p : Fin 38,
      p.val.Prime ∧ p.val≤ i.val ∧ i.val < 2*p.val ∧
      i.val^i.val < p.val^(2*(i.val-((range (i.val+1)).filter Nat.Prime).card)) :=
    by decide +kernel
  obtain ⟨p,h⟩ := pass ⟨n,by omega⟩ l
  exact ⟨p,h⟩

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 100000 in
theorem big_tier {q : ℕ} (hw : P.IsPower q) (hq : 3 ≤ q)
    (l : 10 ≤ P.n) (u : P.n ≤ 37) : P.BigFactor := by
  by_contra hb
  obtain ⟨p,hp,hp',h₁,h₂⟩ := odd_test l u
  have htop : p^2 ≤ P.top := by
    by_cases hd : p ∣ P.d
    · have h := Nat.le_of_dvd P.hd hd
      unfold top term
      nlinarith [Nat.mul_le_mul hp' h]
    have h := P.represented hp hp' hd
    have he : 2 ≤ P.e p := by
      have h0 := P.e_pos h
      by_contra! he
      have := P.single_small hw h hq (by omega)
      omega
    exact (Nat.pow_le_pow_right hp.pos he).trans (P.prime_power_le _)
  have sub : P.base ⊆ (range (P.n+1)).filter Nat.Prime := by
    intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (le_of_not_gt (fun g => hb ⟨r,hr,g⟩))),P.prime r hr⟩
  have e : P.n^P.n < P.top^(P.n-P.base.card) := by
    apply h₂.trans_le
    rw [pow_mul]
    exact (Nat.pow_le_pow_left htop _).trans
      (Nat.pow_le_pow_right P.top_pos (Nat.sub_le_sub_left (card_le_card sub) P.n))
  have le : P.base.card ≤ P.n := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad.le,pow_zero] at e
    exact (Nat.not_lt_of_ge (Nat.pow_pos P.n_pos)) e
  have a := log_lt_log (by positivity : (0:ℝ)<(P.n:ℝ)^P.n)
    (show (P.n:ℝ)^P.n < (P.top:ℝ)^(P.n-P.base.card) by exact_mod_cast e)
  rw [log_pow,log_pow,Nat.cast_sub le] at a
  have t := P.card_lower
  unfold ht at t
  linarith only [t,a]
end AP
end Next672
end

end
