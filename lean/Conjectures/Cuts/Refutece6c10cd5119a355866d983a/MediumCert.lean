import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Cover
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.High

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
def WeakCover (m : ℕ) (A B : ℕ) : Prop :=
  ∀ p : Nat.Primes, m ≤ A.factorization p.val ∨ A.factorization p.val = 0 ∨ 1 ≤ B.factorization p.val

variable {F : Fiber} {T U V B C D m f : ℕ} {r j : ℝ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma weak_pay (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : WeakCover f U C) (fd : F.d = f) (nn : 0 ≤ r) (rate : 1 ≤ r + 1 / F.d) :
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
    have hc : 1 ≤ val p C := by unfold val; exact_mod_cast h.resolve_left hz
    have hs : 1 / F.d ≤ val p U / F.d := div_le_div_of_nonneg_right hp hfd.le
    have hm := mul_le_mul_of_nonneg_left hc nn
    linarith only [hs,hm,rate]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem weak_bound (global : Global Shape.Local) (good : F.Valid m j)
    (fd : F.d = f) (nf : F ≠ .three)
    (nn : 0 ≤ r) (rate : 1 ≤ r + 1 / F.d) (jn : 0 ≤ j)
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (cop : U.Coprime V)
    (ff : Cover m T B) (fu : WeakCover f U C) (fv : WeakCover f V D)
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
      (weak_pay p hu absX fu fd nn rate).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vnn ..)) nn)
    have py : F.Pays (Y : PadicAlgCl p.val) (val p V) τ :=
      (weak_pay p hv absY fv fd nn rate).mono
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
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber
variable {x y T U V q m f : ℕ}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
lemma powCover (_h : 0 < x) (hq : m ≤ q) : Cover m (x^q) 1 := by
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases z : x.factorization p.val = 0
  · right; simp [z]
  · left; exact hq.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
lemma powWeak (h : 0 < x) (hq : f ≤ q) : WeakCover f (x^q) 1 := by
  intro p
  have t := powCover h hq p
  simp only [Nat.factorization_one,Finsupp.zero_apply,nonpos_iff_eq_zero] at t
  exact t.imp_right Or.inl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
lemma arch_C {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (u : U ≤ T) (v : V ≤ 2*T) :
    log ((U:ℝ)^s+(V:ℝ)^s) ≤ s*log T+(4/3)*log 2 := by
  have two : (2:ℝ)^s ≤ 3/2 := by
    have t := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hs'
    rw [← sqrt_eq_rpow] at t
    exact t.trans (by rw [Real.sqrt_le_iff]; norm_num)
  have hlg : log (5/2) ≤ (4/3)*log 2 := by
    have h := log_le_log (by norm_num : (0:ℝ) < (5/2)^3)
      (by norm_num : (5/2:ℝ)^3 ≤ 2^4)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  have h : (U:ℝ)^s + (V:ℝ)^s ≤ (5/2)*(T:ℝ)^s := by
    have u' := rpow_le_rpow (by positivity : (0:ℝ) ≤ U) (show (U:ℝ) ≤ T by exact_mod_cast u) hs
    have v' := rpow_le_rpow (by positivity : (0:ℝ) ≤ V) (show (V:ℝ) ≤ 2*T by exact_mod_cast v) hs
    rw [Real.mul_rpow (by norm_num) (by positivity)] at v'
    linarith only [u',v', mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (T:ℝ)^s)]
  have l := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity)] at l
  linarith only [l,hlg]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
def exponentBound (q : ℕ) : ℕ := if q = 5 then 75 else 56

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
theorem two_powers {X Y : ℤ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < V)
    (hq : q = 5 ∨ 7 ≤ q) (hi : y^q ≤ x^q) (v : V ≤ 2*x^q)
    (cop : (y^q).Coprime V) (absX : X.natAbs = y^q) (absY : Y.natAbs = V)
    (eq : X-Y = (↑(x^q) : ℤ))
    (cost : WeakCover (q-1) V 2) :
    x^q < 2^(exponentBound q) := by
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have ht : 0 < x^q := by positivity
  have hu : 0 < y^q := by positivity
  by_contra! bad
  have b : (2:ℝ)^(exponentBound q) ≤ ↑(x^q) := by exact_mod_cast bad
  have l := log_le_log (by positivity) b
  rw [log_pow] at l
  have small {i : ℕ} (h : i ≤ q-1) : WeakCover i V 2 := by
    intro p; exact (cost p).imp_left fun m => h.trans m
  rw [exponentBound] at l
  rcases hq with e | e
  · rw [ite_eq_left e] at l
    norm_num only [Nat.cast_ofNat] at l
    have a := arch_C (s:=2 / four.d) (by rw [d_four];norm_num) (by rw [d_four];norm_num)
      ht hu hv hi v
    rw [d_four] at a
    have g := weak_bound (m:=5) (f:=4) (r:=3/4) glob valid_four_672 (by rw [d_four]; norm_num)
      (by decide) (by norm_num) (by rw [d_four]; norm_num) (by norm_num) ht hu hv cop
      (powCover hx (by omega)) (powWeak hy (by omega)) (small (by omega)) absX absY eq
      (by linarith only [l,log_two_gt_d9] : 9 ≤ (2/4)*log ↑(x^q) + (4/3)*log 2)
      (by rw [d_four];exact a)
    rw [Nat.cast_one,Nat.cast_ofNat,log_one] at g
    linarith only [g,l,expense_four,log_two_gt_d9,log_two_lt_d9]
  · rw [ite_eq_right (by omega)] at l
    norm_num only [Nat.cast_ofNat] at l
    have a := arch_C (s:=2 / six.d) (by rw [d_six];norm_num) (by rw [d_six];norm_num)
      ht hu hv hi v
    rw [d_six] at a
    have g := weak_bound (m:=6) (f:=6) (r:=5/6) glob valid_six_672 (by rw [d_six]; norm_num)
      (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) ht hu hv cop
      (powCover hx (by omega)) (powWeak hy (by omega)) (small (by omega)) absX absY eq
      (by linarith only [l,log_two_gt_d9] : 9 ≤ (2/6)*log ↑(x^q) + (4/3)*log 2)
      (by rw [d_six];exact a)
    rw [Nat.cast_one,Nat.cast_ofNat,log_one] at g
    linarith only [g,l,expense_six,log_two_gt_d9,log_two_lt_d9]

end Next672
end

end

section

noncomputable section
namespace Next672
open Real Finset
namespace AP

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
def needed (n : ℕ) := if n = 3 then 37 else if n = 4 then 31 else if n ≤ 8 then 29 else 23
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
def bump (n : ℕ) := if n ≤ 17 then 0 else 6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
def floorPrime (n : ℕ) := ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,83,89,97,101,103,107,109,113,127,131] : List ℕ)[n]?.getD 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
def Cert (n : ℕ) : Prop :=
  let z := floorPrime n
  let m := needed n
  23 ≤ m ∧ n < z ∧ 5 ≤ z ∧
  m * ((range z).filter Nat.Prime).card ≤ (m-1)*n ∧
  2^(397*(n-1)+127*bump n) * n^(7*(n-1)) * n.factorial^127 <
    z^(7*m*(n-1))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
instance (n : ℕ) : Decidable (Cert n) := by unfold Cert; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem cert (n : ℕ) (h : 3 ≤ n) (h' : n ≤ 33) : Cert n := by
  have a : ∀ i : Fin 34, 3 ≤ i.val → Cert i.val := by decide +kernel
  exact a ⟨n,by omega⟩ h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem primes_eq (n : ℕ) (h : 1 ≤ n) :
    Nat.primesLE (n-1) = (range n).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primesLE,mem_filter,mem_range,show p ≤ n-1 ↔ p < n by omega]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma ample {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 33) :
    (((n:ℝ)-1) * (397 * log 2 + 7*log n)) +
        127 * ((bump n:ℝ) * log 2 + log (n.factorial:ℝ)) <
      ((n:ℝ)-1)* (7*(needed n:ℝ)*log (floorPrime n)) := by
  obtain ⟨hm,hz,_,_,h⟩ := cert n lo hi
  have fp := Nat.factorial_pos n
  have a : (2:ℝ)^(397*(n-1)+127*bump n) * (n:ℝ)^(7*(n-1)) * (n.factorial:ℝ)^127 <
      (floorPrime n:ℝ)^(7*needed n*(n-1)) := by exact_mod_cast h
  have hn : 0 < n := by omega
  have t := Real.log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at t
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at t
  linarith only [t]

end AP
end Next672
end

end
