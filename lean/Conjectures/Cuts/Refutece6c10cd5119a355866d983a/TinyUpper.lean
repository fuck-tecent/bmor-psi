import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Tiny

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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma window : ∃ i, i+2 ≤ P.n ∧ i ≤ P.idx 3 ∧ P.idx 3 ≤ i+2 := by
  have := P.idx_le 3
  have := P.hn
  exact ⟨P.idx 3-2,by omega,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def cap2 (n : ℕ) := if n=3 then 1 else 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma tiny_valuations {q i j : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 4)
    (hi : i+2 ≤ P.n) (il : i ≤ P.idx 3) (iu : P.idx 3 ≤ i+2) (jl : i ≤ j) (ju : j ≤ i+2)
    (p : Nat.Primes) :
    16 ≤ (P.term j).factorization p.val ∨ (P.term j).factorization p.val = 0 ∨
       p.val = 2 ∧ (P.term j).factorization p.val ≤ cap2 P.n := by
  by_cases z : (P.term j).factorization p.val = 0
  · exact .inr (.inl z)
  have hp := P.term_in_total p.property (show j ≤ P.n by omega)
    (by by_contra h; exact z (Nat.factorization_eq_zero_of_not_dvd h))
  by_cases e : P.idx p.val = j
  · left; rw [← e]; exact P.leader_16 hw hq (by omega) hp
  right;right
  obtain ⟨u,pos,bnd,dist,fac⟩ : ∃ u : ℕ, 0 < u ∧ u ≤ P.n ∧ (p.val = 3 → u ≤ 2) ∧
      (P.term j).factorization p.val ≤ u.factorization p.val := by
    have hu := P.idx_le p.val
    rcases lt_or_gt_of_ne e with lt|gt
    · refine ⟨j-P.idx p.val,by omega,by omega,?_,P.dist_right hp (by omega) lt⟩
      intro m;rw [m];omega
    · refine ⟨P.idx p.val-j,by omega,by omega,?_,P.dist_left hp gt⟩
      intro m;rw [m];omega
  have ub : p.val ^ (P.term j).factorization p.val ≤ u := Nat.le_of_dvd pos
    ((p.property.pow_dvd_iff_le_factorization pos.ne').mpr fac)
  have pp : p.val ≤ u := by
    have v := Nat.pow_le_pow_right p.property.pos (Nat.one_le_iff_ne_zero.mpr z)
    rw [pow_one] at v;exact v.trans ub
  have prim := p.property
  have p2 : p.val=2 := by
    have ll := prim.two_le
    have p4 : p.val ≠ 4 := by intro h;rw [h] at prim;revert prim;decide
    omega
  refine ⟨p2,?_⟩
  rw [p2] at ub ⊢
  unfold cap2
  split
  · by_contra! h
    have v := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ (P.term j).factorization 2 by omega)).trans ub
    omega
  · by_contra! h
    have v := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ (P.term j).factorization 2 by omega)).trans ub
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma side_fold {A g W : ℕ} (ha : 0 < A) (hg : g ∣ 2) (eq : g*W=A)
    (h2 : 2 ∣ W → 2 ∣ g)
    (hh : ∀ p : Nat.Primes, 16 ≤ A.factorization p.val ∨ A.factorization p.val = 0 ∨
       p.val=2 ∧ A.factorization p.val ≤ cap2 P.n) :
    Cover 15 W (if P.n=3 then 1 else 2) := by
  have gp := Nat.pos_of_dvd_of_pos hg (by decide)
  have wp : 0 < W := Nat.pos_of_mul_pos_left (eq.symm ▸ ha : 0 < g*W)
  intro p
  have e : g.factorization p.val ≤ 1 := by
    have t := (Nat.factorization_le_iff_dvd gp.ne' (by decide : 2 ≠ 0)).mpr hg p.val
    rw [Nat.prime_two.factorization,Finsupp.single_apply] at t
    split at t <;> omega
  have hv := hh p
  rw [← eq, Nat.factorization_mul gp.ne' wp.ne',Finsupp.add_apply] at hv
  by_cases z : W.factorization p.val = 0
  · right;omega
  rcases hv with h|h|⟨h,hb⟩
  · left;omega
  · omega
  · right
    rw [h] at hb z ⊢
    have two : 2 ∣ W := by by_contra e;exact z (Nat.factorization_eq_zero_of_not_dvd e)
    have fg := Nat.prime_two.factorization_pos_of_dvd gp.ne' (h2 two)
    unfold cap2 at hb
    split_ifs at hb ⊢
    · omega
    · rw [Nat.prime_two.factorization,Finsupp.single_eq_same];omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma middle_fold {A g U : ℕ} (ha : 0 < A) (hg : g ∣ 2) (eq : g*U=2*A)
    (hh : ∀ p : Nat.Primes, 16 ≤ A.factorization p.val ∨ A.factorization p.val = 0 ∨
       p.val = 2 ∧ A.factorization p.val ≤ cap2 P.n) :
    WeakCover 6 U 2 := by
  have gp := Nat.pos_of_dvd_of_pos hg (by decide)
  have up : 0 < U := Nat.pos_of_mul_pos_left (eq.symm ▸ (Nat.mul_pos (by decide : 0 < 2) ha) : 0 < g*U)
  intro p
  by_cases two : p.val = 2
  · right;right; rw [two,Nat.prime_two.factorization,Finsupp.single_eq_same]
  have nz : Nat.factorization 2 p.val = 0 := by
    rw [Nat.prime_two.factorization,Finsupp.single_eq_of_ne two]
  have ge := (Nat.factorization_le_iff_dvd gp.ne' (by decide : 2 ≠ 0)).mpr hg p.val
  have v := congrArg (fun x : ℕ => x.factorization p.val) eq
  change (g*U).factorization p.val = (2*A).factorization p.val at v
  rw [Nat.factorization_mul gp.ne' up.ne',Nat.factorization_mul (by decide : 2 ≠ 0) ha.ne',
    Finsupp.add_apply,Finsupp.add_apply] at v
  have := hh p
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
lemma tiny_lower {q : ℕ} (hq : 23 ≤ q) (hn : P.n ≤ 4) : ¬P.IsPower q := by
  intro hw
  obtain ⟨i,hi,il,iu⟩ := P.window
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  have even : 2 ∣ U → 2 ∣ V → False :=
    fun a b => Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,a,b⟩ cop
  have ve : 2 ∣ V → 2 ∣ g := fun h =>
    (Nat.prime_two.dvd_mul.mp (show 2 ∣ g*U by rw [hu];exact dvd_mul_right _ _)).resolve_right (fun u => even u h)
  have te : 2 ∣ T → 2 ∣ g := fun h =>
    (Nat.prime_two.dvd_mul.mp (show 2 ∣ g*U by rw [hu];exact dvd_mul_right _ _)).resolve_right
      (fun u => even u (by omega))
  have ct := P.side_fold (P.term_pos _) hg ht te (P.tiny_valuations hw hq hn hi il iu (by omega) le_rfl)
  have cv := P.side_fold (P.term_pos _) hg hv ve (P.tiny_valuations hw hq hn hi il iu le_rfl (by omega))
  have cu := P.middle_fold (P.term_pos _) hg hu (P.tiny_valuations hw hq hn hi il iu (by omega) (by omega))
  have h := P.budget_tiny hw hq (by omega) hi hg ht hu hv cop add tp up vp ct cu (cv.weak (by decide))
  have chk : ∀ n : Fin 5, 3 ≤ n.val →
      n.val ^ 98 * 2^(if n.val=3 then 4774 else 5747) < (floorPrime n.val)^(98*23) := by decide +kernel
  have hh := chk ⟨P.n,by omega⟩ P.hn
  dsimp only at hh
  have k : (P.n:ℝ)^98 * 2^(if P.n=3 then 4774 else 5747 : ℕ) <
      (floorPrime P.n:ℝ)^(98*23:ℕ) := by exact_mod_cast hh
  have n := P.hn
  have a := Real.log_lt_log (by positivity) k
  rw [log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow] at a
  split_ifs at a h <;> norm_num at a h <;> linarith only [a,h]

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

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
def tinyFee (i : ℕ) : ℝ := 348 * P.tax (i+2) + 625*(P.tax i+P.tax (i+1))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma tight_shift (j : ℕ) (hj : j ≤ 2) :
    ∑ i ∈ range (P.n-1), P.tax (i+j) ≤ log (P.n.factorial:ℝ) := by
  have ss : range (j+(P.n-1)) ⊆ range (P.n+1) :=
    range_mono (by have := P.hn; omega)
  have b : ∑ i ∈ range (P.n+1), P.tax i ≤ log (P.n.factorial:ℝ) := by
    have v := Nat.le_of_dvd (Nat.factorial_pos _) P.part_prod_dvd
    have r : (∏ i ∈ range (P.n+1), (P.smallPart i:ℝ)) ≤ (P.n.factorial:ℝ) := by exact_mod_cast v
    have u (i : ℕ) (_ : i ∈ range (P.n+1)) : 0 < (P.smallPart i:ℝ) := by exact_mod_cast P.small_pos i
    have l := log_le_log (prod_pos u) r
    rw [log_prod (fun i hi => (u i hi).ne')] at l
    exact l
  have h := (sum_le_sum_of_subset_of_nonneg (f := P.tax) ss (fun i _ _ => P.tax_nn i)).trans b
  rw [sum_range_add] at h
  have h₀ : 0 ≤ ∑ i ∈ range j, P.tax i := sum_nonneg (fun i _ => P.tax_nn i)
  have l := (le_add_of_nonneg_left h₀).trans h
  simpa only [Nat.add_comm j] using l

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma tinyFee_sum : ∑ i ∈ range (P.n-1), P.tinyFee i ≤ 1598*log (P.n.factorial:ℝ) := by
  have h0 := P.tight_shift 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := P.tight_shift 1 (by decide)
  have h2 := P.tight_shift 2 (by decide)
  unfold tinyFee
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  linarith only [h0,h1,h2]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma cover_16 {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q)
    (hn : P.n ≤ 8) {i : ℕ} (hi : i ≤ P.n) : Cover 16 (P.term i) (P.smallPart i) := by
  intro p
  by_cases hd : p.val ∣ P.term i
  · have hp := P.term_in_total p.property hi hd
    by_cases hj : P.idx p.val = i
    · left; rw [← hj]; exact P.leader_16 hw hq hn hp
    · right; rw [P.small_fac hp,extra, ite_eq_right hj]
  · right; rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma tiny_step {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 8)
    (i : ℕ) (hi : i+2 ≤ P.n) :
    98*(23*log (floorPrime P.n)) ≤ 98*log P.n + 4774*log 2 + P.tinyFee i := by
  have extra7 {m : ℕ} (hm : m ≤ P.n) : Cover 7 (P.term m) (P.smallPart m) :=
    fun p => (P.cover_16 hw hq hn hm p).imp_left (le_trans (by decide))
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  have ct := cut_fifteen (P.cover_16 hw hq hn hi) hg ht (P.term_pos _)
  have cu := cover_scale (extra7 (m:=i+1) (by omega)) hg hu (P.term_pos _) (P.small_pos _)
  have cv := cover_cut (extra7 (m:=i) (by omega)) hg hv (P.term_pos _)
  have h := P.budget_tiny hw hq hn hi hg ht hu hv cop add tp up vp ct (cu.weak le_rfl) (cv.weak le_rfl)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (by have := P.small_pos (i+1); positivity)] at h
  unfold tinyFee tax;linarith only [h]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
lemma tiny_check {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 8) :
    ((n:ℝ)-1)*(98*log n + 4774*log 2) + 1598*log (n.factorial:ℝ) <
       ((n:ℝ)-1)*(98*(23*log (floorPrime n))) := by
  have c : ∀ i : Fin 9, 5 ≤ i.val →
    2^(4774*(i.val-1)) * i.val^(98*(i.val-1)) * i.val.factorial^1598 <
      (floorPrime i.val)^(98*23*(i.val-1)) := by decide +kernel
  have h : 2^(4774*(n-1)) * n^(98*(n-1)) * n.factorial^1598 <
      (floorPrime n)^(98*23*(n-1)) := c ⟨n,by omega⟩ lo
  have fp := Nat.factorial_pos n
  have a : (2:ℝ)^(4774*(n-1)) * (n:ℝ)^(98*(n-1)) * (n.factorial:ℝ)^1598 <
      (floorPrime n:ℝ)^(98*23*(n-1)) := by exact_mod_cast h
  have hn : 0 < n := by omega
  have t := Real.log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at t
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at t
  linarith only [t]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 100000 in
theorem tiny_upper {q : ℕ} (hq : 23 ≤ q) (lo : 5 ≤ P.n) (hn : P.n ≤ 8) :
    ¬P.IsPower q := by
  intro hw
  have t := tiny_check lo hn
  have s : ∑ _i ∈ range (P.n-1), 98*(23*log (floorPrime P.n)) ≤
      ∑ i ∈ range (P.n-1), (98*log P.n + 4774*log 2 + P.tinyFee i) := by
    apply sum_le_sum
    intro i hi
    exact P.tiny_step hw hq hn _ (by rw [mem_range] at hi;omega)
  rw [sum_const,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub P.n_pos,Nat.cast_one] at s
  linarith only [t,s,P.tinyFee_sum]

end AP
end Next672
end

end
