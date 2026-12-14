import Mathlib
import Conjectures.Erdos.SkolemKroneckerHeightStoppingThreshold

namespace Sz13

/- Factorial majorant for the period, following the observations in
   Conjectures.Erdos.SkolemInputCertificate and SkolemCommonIndex. -/

private lemma sc_fact : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ (f := fun i a : ℕ => (i+1)*a) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((n+1) * ·) ih

private lemma sc_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private def sc_sum (A : ℕ × ℕ → ℕ) (k m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (A (0,k.factorial))
    (fun j s => s + A (j+1,k.factorial)) m

private lemma sc_sum_comp {A : ℕ × ℕ → ℕ} (ha : Computable A) :
    Computable (fun k => sc_sum A k k) := by
  have h : Computable₂ (fun k : ℕ => fun p : ℕ × ℕ =>
      p.2 + A (p.1+1,k.factorial)) := by
    exact (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (ha.comp ((Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)).pair
        (sc_fact.to_comp.comp Computable.fst)))).to₂
  exact Computable.nat_rec Computable.id
    (ha.comp ((Computable.const 0).pair sc_fact.to_comp)) h

private lemma sc_sum_le (A : ℕ × ℕ → ℕ) (k m t : ℕ) (hm : m ≤ t) :
    A (m,k.factorial) ≤ sc_sum A k t := by
  induction t with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact le_rfl
  | succ t ih =>
    change _ ≤ sc_sum A k t + A (t+1,k.factorial)
    by_cases he : m = t+1
    · rw [he]
      exact Nat.le_add_left _ _
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

private def sc_N (k : ℕ) := k.factorial * (2*6^k.factorial+1)^(k.factorial+1)
private def sc_L (k : ℕ) := (2*k.factorial^2).factorial
private def sc_P (A B : ℕ × ℕ → ℕ) (C : ℕ → ℕ) (k : ℕ) :=
  sc_N k * (sc_sum A k k * (C k + 2*k*(C k+(C k+k))) + sc_sum B k k + 2*(C k+k))
private def sc_F (A B : ℕ × ℕ → ℕ) (C : ℕ → ℕ) (k : ℕ) :=
  k + sc_L k + sc_L k * (2*sc_P A B C k + sc_P A B C k ^ 2 + 2)

private lemma sc_comp {A B : ℕ × ℕ → ℕ} {C : ℕ → ℕ}
    (hA : Computable A) (hB : Computable B) (hC : Computable C) :
    Computable (sc_F A B C) := by
  have hn : Computable sc_N := by
    apply Primrec.to_comp
    unfold sc_N
    repeat' first | exact sc_fact | exact Primrec.const _ | apply Primrec.nat_add.comp
                  | apply Primrec.nat_mul.comp | apply sc_pow.comp
  have hl : Computable sc_L := by
    apply Primrec.to_comp
    unfold sc_L
    exact sc_fact.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (sc_pow.comp sc_fact (Primrec.const 2)))
  have hp : Computable (sc_P A B C) := by
    unfold sc_P
    repeat' first | exact hn | exact sc_sum_comp hA | exact sc_sum_comp hB
                  | exact hC | exact Computable.id | exact Computable.const _
                  | apply Primrec.nat_mul.to_comp.comp | apply Primrec.nat_add.to_comp.comp
  unfold sc_F
  repeat' first | exact hl | exact hp | exact Computable.id | exact Computable.const _
                | apply Primrec.nat_mul.to_comp.comp | apply Primrec.nat_add.to_comp.comp

private lemma sc_scale (k m N a b A B C S T : ℝ)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hm' : m ≤ k) (ha' : a ≤ A) (hb' : b ≤ B) (hs : 1 ≤ S) (ht : 0 ≤ T) :
    let U := C*S
    let V := U + k + k*T
    N*(a*(U + 2*m*(U+V)) + b + 2*V) ≤
      N*(A*(C + 2*k*(C+(C+k))) + B + 2*(C+k)) * (S+T) := by
  intro U V
  have h1 : 1 ≤ S+T := by linarith
  have hS : 0 ≤ S := by linarith
  have hA := ha.trans ha'
  have hu : U ≤ C*(S+T) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hv : V ≤ (C+k)*(S+T) := by
    unfold V U
    nlinarith [mul_nonneg hC ht, mul_le_mul_of_nonneg_left hs hk]
  have hu0 : 0 ≤ U := mul_nonneg hC hS
  have hv0 : 0 ≤ V := by unfold V; positivity
  have hb1 := hb'.trans (le_mul_of_one_le_right (hb.trans hb') h1)
  calc
    _ ≤ N*(A*(C*(S+T)+2*k*(C*(S+T)+(C+k)*(S+T)))+B*(S+T)+2*((C+k)*(S+T))) := by
      gcongr
    _ = _ := by ring

theorem computable_bound (A B : ℕ × ℕ → ℕ) (C : ℕ → ℕ)
    (hA : Computable A) (hB : Computable B) (hC : Computable C) :
    ∃ F : ℕ → ℕ, Computable F ∧ ∀ k M m r n : ℕ, 1 ≤ k → 2 ≤ M → m ≤ k →
      let D := k.factorial
      let N := D*(2*6^D+1)^(D+1)
      let L := (Finset.Icc 1 (2*k.factorial^2)).lcm id
      r < L →
      let U := (C k:ℝ)*(1+Real.log M)
      let V := U + (k:ℝ) + k * Real.log ((n:ℝ)+2)
      (n:ℝ) ≤ (N:ℝ)*((A (m,D):ℝ)*(U+2*(m:ℝ)*(U+V))+(B (m,D):ℝ)+2*V) →
      ((k+r+L*n:ℕ):ℝ) ≤ (F k:ℝ)*(1+Real.log M) := by
  refine ⟨sc_F A B C, sc_comp hA hB hC, ?_⟩
  intro k M m r n _ hM hm D N L hr U V h
  have hL : L ≤ sc_L k := by
    apply Nat.le_of_dvd (Nat.factorial_pos _)
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hs : 1 ≤ 1 + Real.log (M:ℝ) :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
  have ht : 0 ≤ Real.log ((n:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  let P := sc_P A B C k
  have hn : (n:ℝ) ≤ (P:ℝ) * ((1+Real.log (M:ℝ))+Real.log ((n:ℝ)+2)) := by
    have hi := sc_scale k m N (A (m,D)) (B (m,D)) (sc_sum A k k) (sc_sum B k k)
      (C k) _ _ (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by exact_mod_cast hm)
      (by exact_mod_cast sc_sum_le A k m k hm) (by exact_mod_cast sc_sum_le B k m k hm) hs ht
    apply h.trans
    dsimp only [P, sc_P]
    push_cast
    exact hi
  rw [mul_add] at hn
  have he := Conjectures.Erdos.SkolemKroneckerHeightStoppingThreshold.2.2.2
    1 P P M n (by norm_num) (by positivity) (by positivity) (by exact_mod_cast hM)
      (by simpa only [one_mul] using hn)
  rw [div_one,one_pow,div_one] at he
  have hn' : (n:ℝ) ≤ ((2*P+P^2+2:ℕ):ℝ) * (1+Real.log M) := by
    push_cast
    have h₁ := le_mul_of_one_le_right (show 0 ≤ (P:ℝ)^2+2 by positivity) hs
    linarith only [he,h₁]
  change _ ≤ ((k+sc_L k+sc_L k*(2*P+P^2+2):ℕ):ℝ) * _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add (k+sc_L k) _, Nat.cast_mul, add_mul, mul_assoc]
  apply add_le_add
  · exact (show ((k+r:ℕ):ℝ) ≤ ((k+sc_L k:ℕ):ℝ) by
      exact_mod_cast Nat.add_le_add_left (hr.le.trans hL) k).trans
        (le_mul_of_one_le_right (by positivity) hs)
  · exact mul_le_mul (by exact_mod_cast hL) hn' (by positivity) (by positivity)

end Sz13
