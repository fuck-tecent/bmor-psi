import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Sparse
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Short

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

section
noncomputable section
namespace Next672
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Cover (m : ℕ) (A B : ℕ) : Prop :=
  ∀ p : Nat.Primes, m ≤ A.factorization p.val ∨ A.factorization p.val ≤ B.factorization p.val

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def val (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma vnn (p : Nat.Primes) (U : ℕ) : 0 ≤ val p U := Nat.cast_nonneg _

variable {F : Fiber} {T U V B C D m f : ℕ} {r j : ℝ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cop_min (p : Nat.Primes) (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V) :
    min (val p U) (val p V) = 0 := by
  unfold val
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd hu.ne' hv.ne', hc.gcd_eq_one]
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cover_pay (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Cover f U C) (fd : F.d = f) (nn : 0 ≤ r) (rate : 1 ≤ r + 1 / F.d) :
    F.Pays (X : PadicAlgCl p.val) (val p U) (r * val p C) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (val p U) (val p U - 1) := by
    rw [val, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨vnn p U, one, ?_⟩
  have hfd := F.d_pos
  have tax := mul_nonneg nn (vnn p C)
  by_cases hz : U.factorization p.val = 0
  · have he : val p U = 0 := by simp [val,hz]
    apply ((JBound.intCast X).exact one.val).mono
    rw [he,zero_div]
    linarith only [tax]
  apply one.mono
  apply sub_le_sub_left
  rcases full p with h | h
  · have le : F.d ≤ val p U := by rw [fd]; exact Nat.cast_le.mpr h
    linarith only [tax,(one_le_div hfd).mpr le]
  · have hp : 1 ≤ val p U := by unfold val; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hc : val p U ≤ val p C := Nat.cast_le.mpr h
    calc
      _ ≤ val p U := hp
      _ = 1 * val p U := (one_mul _).symm
      _ ≤ (r + 1 / F.d) * val p U := mul_le_mul_of_nonneg_right rate (vnn ..)
      _ = r * val p U + val p U / F.d := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rational_bound (global : Global Shape.Local) (good : F.Valid m j)
    (fd : F.d = f) (nf : F ≠ .three)
    (nn : 0 ≤ r) (rate : 1 ≤ r + 1 / F.d) (jn : 0 ≤ j)
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (cop : U.Coprime V)
    (ff : Cover m T B) (fu : Cover f U C) (fv : Cover f V D)
    {X Y : ℤ} (absX : X.natAbs = U) (absY : Y.natAbs = V)
    (diff : X - Y = T)
    {A : ℝ} (big : 9 ≤ A)
    (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j * (log T - log B) - r * (log C + log D) ≤ A + F.expense 1 := by
  have fam : F.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun eq => (nf eq).elim, by simp⟩
  rw [← Fintype.card_unit]
  refine sparse_bound global good fam
    ((((HasPrimeSum.factorization T).sub (HasPrimeSum.factorization B)).const_mul j).sub
      (((HasPrimeSum.factorization C).add (HasPrimeSum.factorization D)).const_mul r)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    let τ := r * (val p C + val p D)
    have tax : 0 ≤ τ := mul_nonneg nn (add_nonneg (vnn ..) (vnn ..))
    have px : F.Pays (X : PadicAlgCl p.val) (val p U) τ :=
      (cover_pay p hu absX fu fd nn rate).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vnn ..)) nn)
    have py : F.Pays (Y : PadicAlgCl p.val) (val p V) τ :=
      (cover_pay p hv absY fv fd nn rate).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (vnn ..)) nn)
    have inp : F.SparseInput m j (X : PadicAlgCl p.val) Y
        (j * (val p T - val p B) - τ) := by
      rcases ff p with e|e
      · refine .active (.mk px py (cop_min p hu hv cop) ?_ (.inr (Nat.cast_le.mpr e)) tax ?_)
        · rw [← Int.cast_sub, diff, Int.cast_natCast, Nat.factorization_def _ p.property]
          exact .natCast ht.ne'
        · gcongr; exact sub_le_self _ (vnn ..)
      · have le : val p T ≤ val p B := Nat.cast_le.mpr e
        refine .idle px py (cop_min p hu hv cop) tax ?_
        linarith only [mul_nonpos_of_nonneg_of_nonpos jn (sub_nonpos.mpr le)]
    exact ⟨fun _ => _, fun _ => inp, by simp [val, τ]⟩

end Next672
end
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
lemma term_in_total {p i : ℕ} (hp : p.Prime) (hi : i ≤ P.n)
    (h : p ∣ P.term i) : p ∈ P.base :=
  P.mem_base.mpr ⟨hp, h.trans (dvd_prod_of_mem P.term (mem_range.mpr (by omega)))⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma vf_bound (hn : P.n ≤ 33) (p : ℕ) (hp : p.Prime) :
    P.n.factorial.factorization p ≤ 31 := by
  have h : P.n < p^6 :=
    (show P.n < 2^6 by omega).trans_le (Nat.pow_le_pow_left hp.two_le _)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
  calc
    _ ≤ ∑ j ∈ Ico 1 6, 33 / 2^j := by
      apply sum_le_sum
      intro j _
      exact (Nat.div_le_div_right hn).trans (Nat.div_le_div_left
        (Nat.pow_le_pow_left hp.two_le _) (by positivity))
    _ ≤ 31 := by decide

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma max_high {q p : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q) (hn : P.n ≤ 33)
    (hp : p ∈ P.base) : 22 ≤ P.e p := by
  have h₁ := P.delete_bound hp
  have h₂ := P.vf_lower hw hp
  have h₃ := P.vf_bound hn p (P.prime _ hp)
  omega

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
def extra (i p : ℕ) : ℕ := if P.idx p = i then 0 else (P.term i).factorization p

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
def smallPart (i : ℕ) : ℕ := ∏ p ∈ P.base, p ^ P.extra i p

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma small_pos (i : ℕ) : 0 < P.smallPart i :=
  prod_pos fun _ hp => pow_pos (P.prime _ hp).pos _

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma small_fac {p : ℕ} (hp : p ∈ P.base) (i : ℕ) :
    (P.smallPart i).factorization p = P.extra i p := by
  rw [smallPart, Nat.factorization_prod_apply
     (fun a ha => (pow_pos (P.prime _ ha).pos (P.extra i a)).ne')]
  rw [sum_eq_single_of_mem p hp, (P.prime _ hp).factorization_pow, Finsupp.single_eq_same]
  intro b hb hn
  rw [(P.prime _ hb).factorization_pow, Finsupp.single_eq_of_ne hn.symm]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma cover_seven {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) {i : ℕ} (hi : i ≤ P.n) : Cover 7 (P.term i) (P.smallPart i) := by
  intro p
  by_cases hd : p.val ∣ P.term i
  · have hp := P.term_in_total p.property hi hd
    by_cases hj : P.idx p.val = i
    · left; rw [← hj]; exact le_trans (by decide : 7 ≤ 22) (P.max_high hw hq hn hp)
    · right; rw [P.small_fac hp,extra, ite_eq_right hj]
  · right; rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma extra_sum {p : ℕ} (hp : p ∈ P.base) :
    ∑ i ∈ range (P.n+1), P.extra i p ≤ P.n.factorial.factorization p := by
  have join : P.total.factorization p = P.e p + ∑ i ∈ range (P.n+1), P.extra i p := by
    have hi : P.idx p ∈ range (P.n+1) := mem_range.mpr (Nat.lt_succ_of_le (P.idx_le p))
    rw [P.vf_total]
    conv_rhs =>
      lhs
      rw [show P.e p = ∑ i ∈ range (P.n+1),
        (if P.idx p = i then (P.term i).factorization p else 0) by simp [hi,e]]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold extra
    split <;> simp
  have h := P.delete_bound hp
  omega

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma part_prod_dvd : (∏ i ∈ range (P.n+1), P.smallPart i) ∣ P.n.factorial := by
  have hz : ∀ i ∈ range (P.n+1), P.smallPart i ≠ 0 := fun i _ => (P.small_pos i).ne'
  rw [← Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hz) (Nat.factorial_ne_zero P.n)]
  intro p
  rw [Nat.factorization_prod_apply hz]
  by_cases hp : p ∈ P.base
  · simpa only [P.small_fac hp] using P.extra_sum hp
  · have hzero (i : ℕ) : (P.smallPart i).factorization p = 0 := by
      rw [smallPart, Nat.factorization_prod_apply
        (fun a ha => (pow_pos (P.prime _ ha).pos (P.extra i a)).ne')]
      apply sum_eq_zero
      intro b hb
      rw [(P.prime _ hb).factorization_pow, Finsupp.single_eq_of_ne (show p ≠ b from fun h => hp (h.symm ▸ hb))]
    simp only [hzero,sum_const_zero,Nat.zero_le]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma fact_tight (n : ℕ) (hn : 1 ≤ n) : n.factorial ≤ n^(n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ m ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,show 1+m+1-1 = (1+m-1)+1 by omega,pow_succ',Nat.mul_le_mul_left_iff (by omega)]
    exact (ih (by omega)).trans (Nat.pow_le_pow_left (by omega) _)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
def tax (i : ℕ) : ℝ := log (P.smallPart i)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma tax_nn (i : ℕ) : 0 ≤ P.tax i := log_natCast_nonneg _

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
lemma tax_total : ∑ i ∈ range (P.n+1), P.tax i ≤ ((P.n:ℝ)-1) * log P.n := by
  have h₁ := (Nat.le_of_dvd (Nat.factorial_pos P.n) P.part_prod_dvd).trans (fact_tight P.n P.n_pos)
  have h₂ : ∏ i ∈ range (P.n+1), (P.smallPart i : ℝ) ≤ (P.n:ℝ)^(P.n-1) := by exact_mod_cast h₁
  have pos (i : ℕ) (_ : i ∈ range (P.n+1)) : 0 < (P.smallPart i : ℝ) := by exact_mod_cast P.small_pos i
  have hh := log_le_log (prod_pos pos) h₂
  rw [log_prod (fun i hi => (pos i hi).ne'), log_pow,Nat.cast_sub P.n_pos, Nat.cast_one] at hh
  exact hh

end AP
end Next672
end

end
