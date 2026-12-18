import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Cover
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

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

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma prime_card_upto (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 33) :
    3 * ((range (n+1)).filter Nat.Prime).card ≤ 2*n := by
  have h : ∀ j : Fin 34, 3 ≤ j.val →
      3 * ((range (j.val+1)).filter Nat.Prime).card ≤ 2*j.val := by decide +kernel
  exact h ⟨n,by omega⟩ lo

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma height_hi {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) : 3*log P.n < P.ht := by
  have h1 : 1 < P.term 1 := by simp [term]; have := P.hd; have := P.ha; omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1.ne'
  have hf := P.term_in_total hp (show 1 ≤ P.n by have := P.hn; omega) hd
  have pow : P.n^3 < P.top := by
    calc
      _ ≤ 33^3 := Nat.pow_le_pow_left hn _
      _ < 2^22 := by decide
      _ ≤ p^22 := Nat.pow_le_pow_left hp.two_le _
      _ ≤ p ^ P.e p := Nat.pow_le_pow_right hp.pos (P.max_high hw hq hn hf)
      _ ≤ _ := P.prime_power_le _
  have hh : (P.n:ℝ)^3 < P.top := by exact_mod_cast pow
  have := P.n_pos
  have lg := log_lt_log (by positivity) hh
  rw [log_pow] at lg
  norm_num at lg
  exact lg

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma big_high {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) : P.BigFactor := by
  by_contra h
  have sub : P.base ⊆ (range (P.n+1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter,mem_range]
    exact ⟨Nat.lt_succ_of_le (le_of_not_gt (fun hn => h ⟨p,hp,hn⟩)),P.prime _ hp⟩
  have bound : 3 * P.base.card ≤ 2*P.n :=
    (Nat.mul_le_mul_left _ (card_le_card sub)).trans (prime_card_upto P.n P.hn hn)
  have realb : 3 * (P.base.card:ℝ) ≤ 2*(P.n:ℝ) := by exact_mod_cast bound
  have npos : 0 < (P.n:ℝ) := by exact_mod_cast P.n_pos
  linarith only [P.card_lower, mul_le_mul_of_nonneg_right realb P.ht_pos.le,
    mul_lt_mul_of_pos_left (P.height_hi hw hq hn) npos]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma strong_height {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) : 53*log P.n < P.ht ∧ 73 < P.ht := by
  have hb := P.big_high hw hq hn
  constructor
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (show (53:ℝ) ≤ q by exact_mod_cast hq) (log_natCast_nonneg P.n))
      (P.ht_gt hw hb (by omega))
  · obtain ⟨p,hp,hpn⟩ := hb
    have he : 4 ^ 53 ≤ P.top :=
      (Nat.pow_le_pow_left (show 4 ≤ p from by have := P.hn; omega) 53).trans
        ((Nat.pow_le_pow_right (P.prime _ hp).pos hq).trans (P.large_factor_pow hw hp hpn))
    have hm : (2:ℝ)^106 ≤ P.top := by
      exact_mod_cast (show 2^106 ≤ P.top from (show 2^106 = 4^53 by decide) ▸ he)
    have h := log_le_log (by positivity) hm
    rw [log_pow] at h
    norm_num at h
    unfold ht
    linarith only [h, log_two_gt_d9]

end AP
end Next672
end

end

section

noncomputable section
namespace Next672
open Real Finset

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma cover_cut {A B g T : ℕ} (h : Cover 7 A B) (hg : g ∣ 2) (eq : g*T = A)
    (ha : 0 < A) : Cover 6 T B := by
  have gp : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have tp : 0 < T := Nat.pos_of_mul_pos_left (eq.symm ▸ ha : 0 < g*T)
  intro p
  have e : g.factorization p.val ≤ 1 := by
    have t := (Nat.factorization_le_iff_dvd gp.ne' (by decide : 2 ≠ 0)).mpr hg p.val
    rw [Nat.prime_two.factorization,Finsupp.single_apply] at t
    split at t <;> omega
  have hv := h p
  rw [← eq, Nat.factorization_mul gp.ne' tp.ne',Finsupp.add_apply] at hv
  omega

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma cover_scale {A B g U : ℕ} (h : Cover 7 A B) (hg : g ∣ 2) (eq : g*U = 2*A)
    (ha : 0 < A) (hb : 0 < B) : Cover 6 U (2*B) := by
  have ce : Cover 7 (2*A) (2*B) := by
    intro p
    have hv := h p
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) ha.ne',
      Nat.factorization_mul (by decide : 2 ≠ 0) hb.ne',Finsupp.add_apply,Finsupp.add_apply]
    omega
  exact cover_cut ce hg eq (by positivity)

namespace AP
variable (P : AP)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma adjacent_cop (i : ℕ) : (P.term (i+1)).Coprime (P.term i) := by
  rw [show P.term (i+1) = P.term i + P.d by unfold term; ring]
  exact (Nat.coprime_self_add_right.mpr (P.term_cop i)).symm

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma triple (i : ℕ) :
    ∃ g T U V : ℕ, g ∣ 2 ∧ g * T = P.term (i+2) ∧
    g * U = 2 * P.term (i+1) ∧ g * V = P.term i ∧
    U.Coprime V ∧ V+T=U ∧ 0 < T ∧ 0 < U ∧ 0 < V := by
  let g := (2 * P.term (i+1)).gcd (P.term i)
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (P.term_pos i)
  have hg : g ∣ 2 := by
    unfold g
    rw [(P.adjacent_cop i).gcd_mul_right_cancel]
    exact Nat.gcd_dvd_left _ _
  have id : P.term i + P.term (i+2) = 2*P.term (i+1) := by unfold term; ring
  have hv : g ∣ P.term i := Nat.gcd_dvd_right _ _
  have hu : g ∣ 2*P.term (i+1) := Nat.gcd_dvd_left _ _
  have ht : g ∣ P.term (i+2) := (Nat.dvd_add_right hv).mp (id.symm ▸ hu)
  let T := P.term (i+2) / g
  let U := 2*P.term (i+1) / g
  let V := P.term i / g
  have eT : g * T = P.term (i+2) := Nat.mul_div_cancel' ht
  have eU : g * U = 2*P.term (i+1) := Nat.mul_div_cancel' hu
  have eV : g * V = P.term i := Nat.mul_div_cancel' hv
  refine ⟨g,T,U,V,hg,eT,eU,eV,Nat.coprime_div_gcd_div_gcd gp,?_,?_,?_,?_⟩
  · apply Nat.mul_left_cancel gp
    rw [mul_add,eV,eT,eU,id]
  · exact Nat.div_pos (Nat.le_of_dvd (P.term_pos _) ht) gp
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (by decide) (P.term_pos _)) hu) gp
  · exact Nat.div_pos (Nat.le_of_dvd (P.term_pos _) hv) gp

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma top_le_T (i : ℕ) {g T : ℕ} (hg : g ∣ 2) (ht : g*T = P.term (i+2)) :
    P.top ≤ P.n * (2*T) := by
  have hn := P.hn
  have e : P.term (i+2) ≤ 2*T := ht ▸ Nat.mul_le_mul_right T (Nat.le_of_dvd (by decide) hg)
  apply le_trans _ (Nat.mul_le_mul_left P.n e)
  unfold top term
  nlinarith [P.ha,P.hd,Nat.zero_le (P.n*(i*P.d)),Nat.zero_le (P.n*P.d)]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma triple_bounds {i g T U V : ℕ} (hi : i+2 ≤ P.n) (hg : g ∣ 2)
    (ht : g*T = P.term (i+2)) (hu : g*U = 2 * P.term (i+1))
    (hv : g*V = P.term i) (tp : 0 < T) :
    P.ht - log P.n - log 2 ≤ log T ∧ U ≤ 2 * P.top ∧ V ≤ 2 * P.top := by
  have gp : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  constructor
  · have np := P.n_pos
    have tp' := P.top_pos
    have m : (P.top:ℝ) ≤ P.n * (2*(T:ℝ)) := by exact_mod_cast P.top_le_T i hg ht
    have l := log_le_log (by positivity) m
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at l
    unfold AP.ht
    linarith only [l]
  · constructor
    · exact (Nat.le_mul_of_pos_left _ gp).trans (hu.le.trans (Nat.mul_le_mul_left 2 (P.term_le (by omega))))
    · exact (Nat.le_mul_of_pos_left _ gp).trans (hv.le.trans
        ((P.term_le (by omega)).trans (Nat.le_mul_of_pos_left _ (by decide))))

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

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma shift_sum (j : ℕ) (hj : j ≤ 2) :
    ∑ i ∈ range (P.n-1), P.tax (i+j) ≤ ((P.n:ℝ)-1)*log P.n := by
  have ss : range (j+(P.n-1)) ⊆ range (P.n+1) :=
    range_mono (by have := P.hn; omega)
  have h := (sum_le_sum_of_subset_of_nonneg (f := P.tax) ss (fun i _ _ => P.tax_nn i)).trans P.tax_total
  rw [sum_range_add] at h
  have h₀ : 0 ≤ ∑ i ∈ range j, P.tax i := sum_nonneg (fun i _ => P.tax_nn i)
  have l := (le_add_of_nonneg_left h₀).trans h
  simpa only [Nat.add_comm j] using l

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
def error3 (i : ℕ) : ℝ := 0.45 * P.tax (i+2) + (5/6)*(P.tax i + P.tax (i+1))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma choose_three : ∃ i : ℕ, i+2 ≤ P.n ∧ P.error3 i ≤ (0.45 + 5/3)*log P.n := by
  have h0 := P.shift_sum 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := P.shift_sum 1 (by decide)
  have h2 := P.shift_sum 2 (by decide)
  have ss : ∑ i ∈ range (P.n-1), P.error3 i ≤
      ((P.n:ℝ)-1)*((0.45+5/3)*log P.n) := by
    unfold error3
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    linarith only [h0,h1,h2]
  have n := P.hn
  by_contra! e
  have h := sum_lt_sum_of_nonempty
    (s := range (P.n-1)) (f := fun _ => (0.45+5/3)*log P.n) (g := P.error3)
    (nonempty_range_iff.mpr (by omega)) (fun i hi => e i (by rw [mem_range] at hi; omega))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub P.n_pos,Nat.cast_one] at h
  exact h.not_ge ss

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma arch_height {U V : ℕ} (hu : 0 < U) (hv : 0 < V)
    (u : U ≤ 2*P.top) (v : V ≤ 2*P.top) :
    log ((U:ℝ)^(2/six.d) + (V:ℝ)^(2/six.d)) ≤ P.ht/3 + 1 := by
  have tp : 0 < (P.top:ℝ) := by exact_mod_cast P.top_pos
  have u' : (U:ℝ) ≤ 2*P.top := by exact_mod_cast u
  have v' : (V:ℝ) ≤ 2*P.top := by exact_mod_cast v
  have x := rpow_le_rpow (by positivity) u' (show 0 ≤ 2/six.d by rw [d_six]; norm_num)
  have y := rpow_le_rpow (by positivity) v' (show 0 ≤ 2/six.d by rw [d_six]; norm_num)
  apply (log_le_log (by positivity) (add_le_add x y)).trans
  rw [← two_mul,log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_mul (by positivity) (by positivity),d_six]
  unfold ht
  linarith only [log_two_lt_d9]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma cyc_step {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) (i : ℕ) (hi : i+2 ≤ P.n) :
    0.45 * (P.ht - log P.n - log 2) - P.error3 i - (5/6)*log 2 ≤ P.ht/3 + 1 + 3.002 := by
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  obtain ⟨lt,lu,lv⟩ := P.triple_bounds hi hg ht hu hv tp
  have lb := P.strong_height hw hq hn
  have ct := cover_cut (P.cover_seven hw hq hn hi) hg ht (P.term_pos _)
  have cu := cover_scale (P.cover_seven hw hq hn (i:=i+1) (by omega)) hg hu
    (P.term_pos _) (P.small_pos _)
  have cv := cover_cut (P.cover_seven hw hq hn (i:=i) (by omega)) hg hv (P.term_pos _)
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have eq : (U:ℤ) - V = T := by omega
  have h := rational_bound (f:=6) (r:=5/6) glob valid_six_672 (by rw [d_six]; norm_num)
    (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) tp up vp cop ct cu cv
    (X:=(U:ℤ)) (Y:=(V:ℤ)) (by simp) (by simp) eq (by linarith only [lb.2])
    (P.arch_height up vp lu lv)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (by have := P.small_pos (i+1); positivity)] at h
  unfold error3 tax
  linarith only [h,expense_six, lt]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
theorem high_impossible {q : ℕ} (hq : 53 ≤ q) (hn : P.n ≤ 33) :
    ¬P.IsPower q := by
  intro hw
  obtain ⟨i,hi,he⟩ := P.choose_three
  have h := P.cyc_step hw hq hn i hi
  obtain ⟨lo,hi⟩ := P.strong_height hw hq hn
  linarith only [log_two_lt_d9,he,h,lo,hi]

end AP

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
theorem high_power {a d k q : ℕ} (ha : 0 < a) (hd : 0 < d) (cop : a.Coprime d)
    (hk : 4 ≤ k) (hk' : k ≤ 34) (hq : 53 ≤ q) (y : ℕ) :
    (∏ i ∈ range k, (a+i*d)) ≠ y^q := by
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,cop⟩
  intro e
  apply P.high_impossible hq (by dsimp [P]; omega)
  exact ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩

end Next672
end

end
