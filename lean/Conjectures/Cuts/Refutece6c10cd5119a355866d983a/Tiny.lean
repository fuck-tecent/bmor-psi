import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SStep672
import Conjectures.Erdos.Oai14Beal.NumericsPart01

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
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber
open OAI.NumberTheory.Beal.Cyclic.Shape

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem valid_six_15 : six.Valid 15 0.464 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (OAI.NumberTheory.Beal.Numerics.P.natCast 15) (Eq.refl true)
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.sci 464 true 3) (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 15) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 15) (Eq.refl true))) (Eq.refl true)
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sci 464 true 3)) (OAI.NumberTheory.Beal.Numerics.P.add (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.neg (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (Eq.refl true)) 72 95780971304118053647396689196894323976171195136475135 { l := { n := Int.ofNat 339635044167191787579, d := 1180591620717411303424 }, u := { n := Int.ofNat 339635044167191787580, d := 1180591620717411303424 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true)) 72 5986310706507378352962293074805895248510699696029695 (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 31) { l := { n := Int.ofNat 7057979836470822515791270037655, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 7057979836470822515791270037656, d := 1267650600228229401496703205376 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 8) { l := { n := Int.ofNat 3585457342386312954798844046557, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 3585457342386312954798844046558, d := 1267650600228229401496703205376 } } (Eq.refl true)) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 15) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 15) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 15) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 15) (Eq.refl true)))) { l := { n := Int.ofNat 1264830461917966690077121496810, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 1264830461917966690077121496811, d := 1267650600228229401496703205376 } } (Eq.refl true))) OAI.NumberTheory.Beal.Numerics.P.one)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 31) (OAI.NumberTheory.Beal.Numerics.P.natCast 8) (Eq.refl true)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.neg (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 { l := { n := Int.ofNat 2933659969004688061325, d := 1180591620717411303424 }, u := { n := Int.ofNat 2933659969004688061327, d := 1180591620717411303424 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true)) 72 5986310706507378352962293074805895248510699696029695 (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 31) { l := { n := Int.ofNat 7057979836470822515791270037655, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 7057979836470822515791270037656, d := 1267650600228229401496703205376 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 8) { l := { n := Int.ofNat 3585457342386312954798844046557, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 3585457342386312954798844046558, d := 1267650600228229401496703205376 } } (Eq.refl true)) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 15) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 15) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 15) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 15) (Eq.refl true)))) { l := { n := Int.ofNat 1264830461917966690077121496810, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 1264830461917966690077121496811, d := 1267650600228229401496703205376 } } (Eq.refl true))) OAI.NumberTheory.Beal.Numerics.P.one)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 31) (OAI.NumberTheory.Beal.Numerics.P.natCast 8) (Eq.refl true)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true))) (Eq.refl true)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma arch_tight {T U V : ℕ}
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (u : U ≤ T) (v : V ≤ 2*T) :
    log ((U:ℝ)^(2/six.d)+(V:ℝ)^(2/six.d)) ≤ (2/6)*log T + (6/5)*log 2 := by
  rw [d_six]
  have two : (2:ℝ)^(2/6:ℝ) ≤ 9/7 := by
    by_contra! w
    have h := pow_lt_pow_left₀ w (by norm_num) (by decide : (3:ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
    norm_num at h
  have hlg : log (16/7) ≤ (6/5)*log 2 := by
    have h := log_le_log (by norm_num : (0:ℝ) < (16/7)^5)
      (by norm_num : (16/7:ℝ)^5 ≤ 2^6)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  have h : (U:ℝ)^(2/6:ℝ) + (V:ℝ)^(2/6:ℝ) ≤ (16/7)*(T:ℝ)^(2/6:ℝ) := by
    have hs := show (0:ℝ) ≤ 2/6 by norm_num
    have u' := rpow_le_rpow (by positivity : (0:ℝ) ≤ U) (show (U:ℝ) ≤ T by exact_mod_cast u) hs
    have v' := rpow_le_rpow (by positivity : (0:ℝ) ≤ V) (show (V:ℝ) ≤ 2*T by exact_mod_cast v) hs
    rw [Real.mul_rpow (by norm_num) (by positivity)] at v'
    linarith only [u',v', mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (T:ℝ)^(2/6:ℝ))]
  have l := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity)] at l
  linarith only [l,hlg]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma Cover.weak {m f A B : ℕ} (h : Cover m A B) (lo : f ≤ m) :
    WeakCover f A B := by
  intro p; have := h p; omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma cut_fifteen {A B g T : ℕ} (h : Cover 16 A B) (hg : g ∣ 2)
    (eq : g*T = A) (ha : 0 < A) : Cover 15 T B := by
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

namespace AP
variable (P : AP)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma rank_tiny {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 8) :
    ((23:ℕ):ℝ)*log (floorPrime P.n) ≤ P.ht ∧ 27 ≤ P.ht-log P.n-log 2 := by
  obtain ⟨_,hz,hz',_,_⟩ := cert P.n P.hn (by omega)
  have c : ∀ i : Fin 9, 3 ≤ i.val →
      23*((range (floorPrime i.val)).filter Nat.Prime).card ≤ (23-1)*i.val := by decide +kernel
  have hc : 23*((range (floorPrime P.n)).filter Nat.Prime).card ≤ (23-1)*P.n :=
    c ⟨P.n,by omega⟩ P.hn
  have hm : 23 ≤ (23:ℕ) := by decide
  have np := P.hn
  have qp : 0 < q := by omega
  have hb := P.big_medium hw hq (by omega)
  have l : ((23:ℕ):ℝ)*log P.n < P.ht :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg P.n))
      (P.ht_gt hw hb qp)
  have count : (Nat.primesLE (floorPrime P.n-1)).card < P.base.card := by
    rw [primes_eq _ (by omega)]
    by_contra! b
    have u := (Nat.mul_le_mul_left ((23:ℕ)) b).trans hc
    have v : ((23:ℕ):ℝ)*P.base.card ≤ (↑((23:ℕ)-1):ℝ)*P.n := by exact_mod_cast u
    rw [Nat.cast_sub (by omega),Nat.cast_one] at v
    have u₁ := mul_le_mul_of_nonneg_right v P.ht_pos.le
    have u₂ := mul_lt_mul_of_pos_left l (show (0:ℝ)<P.n by exact_mod_cast P.n_pos)
    have u₃ := mul_le_mul_of_nonneg_left P.card_lower (Nat.cast_nonneg (α:=ℝ) ((23:ℕ)))
    linarith only [u₁,u₂,u₃]
  have main : ((23:ℕ):ℝ)*log (floorPrime P.n) ≤ P.ht :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg _))
      (P.rank_ht hw hb qp (by omega) count)
  refine ⟨main,?_⟩
  have l1 := log_le_log (by positivity : (0:ℝ)<P.n)
    (show (P.n:ℝ) ≤ floorPrime P.n by exact_mod_cast hz.le)
  have l2 := log_le_log (by norm_num : (0:ℝ)<2^2)
    (show (2:ℝ)^2 ≤ floorPrime P.n by exact_mod_cast (show 2^2 ≤ floorPrime P.n by omega))
  rw [log_pow] at l2
  norm_num at l2
  have h23 := mul_le_mul_of_nonneg_right (show (23:ℝ) ≤ (23:ℕ) by exact_mod_cast hm)
    (log_natCast_nonneg (floorPrime P.n))
  linarith only [main,h23,l1,l2,log_two_gt_d9]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma leader_16 {p q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 8)
    (hp : p ∈ P.base) : 16 ≤ P.e p := by
  have f := P.prime _ hp
  have h : P.n < p^4 :=
    (show P.n < 2^4 by omega).trans_le (Nat.pow_le_pow_left f.two_le _)
  have hv : P.n.factorial.factorization p ≤ 7 := by
    rw [Nat.factorization_factorial f (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
    calc
      _ ≤ ∑ j ∈ Ico 1 4, 8 / 2^j := by
        apply sum_le_sum
        intro j _
        exact (Nat.div_le_div_right hn).trans (Nat.div_le_div_left
          (Nat.pow_le_pow_left f.two_le _) (by positivity))
      _ ≤ 7 := by decide
  have h₁ := P.delete_bound hp
  have h₂ := P.vf_lower hw hp
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
lemma budget_tiny {q T U V g i B C D : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 8)
    (hi : i+2 ≤ P.n) (hg : g ∣ 2) (ht : g*T = P.term (i+2)) (_hu : g*U = 2*P.term (i+1))
    (hv : g*V = P.term i) (cop : U.Coprime V) (add : V+T=U) (tp : 0<T) (up : 0<U) (vp : 0<V)
    (ct : Cover 15 T B) (cu : WeakCover 6 U C) (cv : WeakCover 6 V D) :
    98 * (23 * log (floorPrime P.n)) ≤
      98 * log P.n + 4149 * log 2 + 348 * log B + 625 * (log C + log D) := by
  have lt : P.ht - log P.n ≤ log T := by
    have m : P.top ≤ P.n*T := by
      have ae : P.term (i+2) ≤ 2*T := ht ▸ Nat.mul_le_mul_right T (Nat.le_of_dvd (by decide) hg)
      have e : 2*P.top ≤ P.n*P.term (i+2) := by
        unfold top term
        nlinarith [P.hn,P.ha,Nat.zero_le (P.n*(i*P.d))]
      nlinarith [Nat.mul_le_mul_left P.n ae]
    have nn := P.n_pos
    have l := log_le_log (show (0:ℝ) < P.top by exact_mod_cast P.top_pos)
      (show (P.top:ℝ) ≤ P.n*T by exact_mod_cast m)
    rw [log_mul (by positivity) (by positivity)] at l
    unfold AP.ht;linarith only [l]
  obtain ⟨lz,lb⟩ := P.rank_tiny hw hq hn
  norm_num at lz
  have gt : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have vt : V ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ gt
    rw [hv,ht]
    unfold term; nlinarith [P.hd]
  have a := arch_tight tp vp up vt (by omega)
  rw [add_comm ((V:ℝ)^_)] at a
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have eq : (U:ℤ) - V = T := by omega
  have h := weak_bound (m:=15) (f:=6) (r:=5/6) glob valid_six_15 (by rw [d_six]; norm_num)
    (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) tp up vp cop ct cu cv
    (X:=(U:ℤ)) (Y:=(V:ℤ)) (by simp) (by simp) eq
    (by linarith only [lb,lt,log_two_gt_d9] : 9 ≤ (2/6)*log T + (6/5)*log 2) a
  linarith only [h,expense_six,lt,lz,log_two_gt_d9]
end AP
end Next672
end

end
