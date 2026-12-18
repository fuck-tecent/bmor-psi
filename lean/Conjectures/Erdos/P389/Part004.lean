import Conjectures.Erdos.P389.Part003


            
section
section
open Nat Finset Real
                                

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_add (x y : ℝ) :
    lowDigitChar (x + y) = lowDigitChar x * lowDigitChar y := by
  unfold lowDigitChar
  rw [← Complex.exp_add]
  push_cast
  ring_nf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_nat_mul (m : ℕ) (x : ℝ) :
    lowDigitChar ((m : ℝ)*x) = lowDigitChar x ^ m := by
  unfold lowDigitChar
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_int (z : ℤ) : lowDigitChar (z : ℝ) = 1 := by
  unfold lowDigitChar
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_integer {x : ℝ} (h : lowDigitChar x = 1) :
    ∃ z : ℤ, x = (z : ℝ) := by
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z, Complex.ofReal_injective ?_⟩
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp) hI)
  push_cast at hz ⊢
  rw [← hz]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPhase_mul {L : ℕ} (m n p : ℕ) (a : Fin L → ℤ) :
    lowDigitPhase (m*n) p a = (m : ℝ) * lowDigitPhase n p a := by
  rw [lowDigitPhase, lowDigitPhase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_mul]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPhase_succ {p L : ℕ} (hp : 0 < p) (a : Fin (L+1) → ℤ) :
    (p : ℝ) * lowDigitPhase p p a =
      (a 0 : ℝ) + lowDigitPhase p p (fun j : Fin L => a j.succ) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [lowDigitPhase, Fin.sum_univ_succ, mul_add, Finset.mul_sum, lowDigitPhase]
  congr 1
  · simp only [Fin.val_zero, zero_add]
    field_simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fin.val_succ, show j.val+1+2=j.val+2+1 by omega, pow_succ]
    field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_shift {p L : ℕ} (hp : 0 < p) (c : ℤ) (a : Fin (L+1) → ℤ) :
    lowDigitChar (c * lowDigitPhase p p a) ^ p =
      lowDigitChar (c * lowDigitPhase p p (fun j : Fin L => a j.succ)) := by
  rw [← lowDigitChar_nat_mul, mul_left_comm, lowDigitPhase_succ hp, mul_add,
    lowDigitChar_add, ← Int.cast_mul, lowDigitChar_int, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_period {p L : ℕ} (hp : 0 < p) (c : ℤ) (a : Fin L → ℤ) :
    lowDigitChar (c * lowDigitPhase p p a) ^ (p^L) = 1 := by
  induction L with
  | zero => simp [lowDigitPhase, lowDigitChar]
  | succ L ih =>
    rw [pow_succ', pow_mul, lowDigitChar_shift hp]
    exact ih _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_ne_one {p L : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c)
    {a : Fin L → ℤ} (ha : a ≠ 0) (hs : ∀ i, |a i| < (p:ℤ)) :
    lowDigitChar (c * lowDigitPhase p p a) ≠ 1 := by
  induction L with
  | zero => exact (ha (funext fun j => Fin.elim0 j)).elim
  | succ L ih =>
    intro he
    have htail : (fun j : Fin L => a j.succ) = 0 := by
      by_contra ht
      apply ih ht (fun j => hs j.succ)
      rw [← lowDigitChar_shift hp.pos, he, one_pow]
    have hph := lowDigitPhase_succ hp.pos a
    rw [htail] at hph
    have h0 : lowDigitPhase p p (0 : Fin L → ℤ) = 0 := by simp [lowDigitPhase]
    rw [h0, add_zero] at hph
    obtain ⟨z,hz⟩ := lowDigitChar_integer he
    have hdiv : (p:ℤ) ∣ c * a 0 := by
      refine ⟨z, ?_⟩
      have hh : (c:ℝ) * (a 0 : ℝ) = (p:ℝ) * (z:ℝ) := by
        rw [← hz, ← hph, mul_left_comm]
      exact_mod_cast hh
    have hd := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdiv).resolve_left hc
    apply ha
    funext j
    cases j using Fin.cases with
    | zero => exact Int.eq_zero_of_abs_lt_dvd hd (hs 0)
    | succ i => exact congrFun htail i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCompleteSum {p L : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c)
    {a : Fin L → ℤ} (ha : a ≠ 0) (hs : ∀ i, |a i| < (p:ℤ)) :
    ∑ k ∈ range (p^L), lowDigitChar (c * lowDigitPhase (k*p) p a) = 0 := by
  have h : ∀ k : ℕ, lowDigitChar (c * lowDigitPhase (k*p) p a) =
      lowDigitChar (c * lowDigitPhase p p a) ^ k := by
    intro k
    rw [lowDigitPhase_mul, mul_left_comm, lowDigitChar_nat_mul]
  simp_rw [h]
  rw [geom_sum_eq (lowDigitChar_ne_one hp hc ha hs), lowDigitChar_period hp.pos, sub_self,
    zero_div]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSumMultiples {p : ℕ} (hp : 0 < p) (m : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ range (m*p), if p ∣ k then f k else 0) = ∑ k ∈ range m, f (k*p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
    · simp
    · intro k hk hk0
      have hnd := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk)
      rw [ite_eq_right (mt (Nat.dvd_add_iff_right (dvd_mul_left p m)).mpr hnd)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitLocal {L : ℕ} (p : ℕ) (c : ℤ) (a : Fin L → ℤ) (n : ℕ) : ℂ :=
  if p ∣ n then lowDigitChar (c * lowDigitPhase n p a) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitLocalSum {p L : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c)
    {a : Fin L → ℤ} (ha : a ≠ 0) (hs : ∀ i, |a i| < (p:ℤ)) :
    ∑ k ∈ range (p^(L+1)), lowDigitLocal p c a k = 0 := by
  unfold lowDigitLocal
  rw [pow_succ, lowDigitSumMultiples hp.pos, lowDigitCompleteSum hp hc ha hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitLocalPeriodic {p L : ℕ} (hp : 0 < p) (c : ℤ) (a : Fin L → ℤ) (n : ℕ) :
    lowDigitLocal p c a (n+p^(L+1)) = lowDigitLocal p c a n := by
  have hadd : lowDigitPhase (n+p^(L+1)) p a =
      lowDigitPhase n p a + lowDigitPhase (p^(L+1)) p a := by
    simp only [lowDigitPhase, Nat.cast_add, add_div, mul_add, Finset.sum_add_distrib]
  have hdiv : p ∣ p^(L+1) := dvd_pow_self p (by omega)
  unfold lowDigitLocal
  simp only [← Nat.dvd_add_iff_left hdiv]
  rw [hadd, mul_add, lowDigitChar_add]
  have hper : lowDigitChar (c * lowDigitPhase (p^(L+1)) p a) = 1 := by
    rw [pow_succ, lowDigitPhase_mul, mul_left_comm, lowDigitChar_nat_mul,
      lowDigitChar_period hp]
  rw [hper, mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitLocalShiftSum {p L : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c)
    {a : Fin L → ℤ} (ha : a ≠ 0) (hs : ∀ i, |a i| < (p:ℤ)) (h : ℕ) :
    ∑ k ∈ range (p^(L+1)), lowDigitLocal p c a (h+k) = 0 := by
  induction h with
  | zero => simpa only [zero_add] using lowDigitLocalSum hp hc ha hs
  | succ h ih =>
    have hsum := Finset.sum_range_succ' (fun k => lowDigitLocal p c a (h+k)) (p^(L+1))
    rw [Finset.sum_range_succ, ih, lowDigitLocalPeriodic hp.pos, Nat.add_zero, zero_add] at hsum
    rw [show (fun k => lowDigitLocal p c a (h+1+k)) =
        (fun k => lowDigitLocal p c a (h+(k+1))) by
      funext k; rw [show h+1+k=h+(k+1) by omega]]
    exact add_right_cancel (hsum.symm.trans (zero_add _).symm)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPeriodicMul {P Q : ℕ} {f : ℕ → ℂ}
    (h : Function.Periodic f P) (hPQ : P ∣ Q) : Function.Periodic f Q := by
  obtain ⟨d,rfl⟩ := hPQ
  simpa only [Nat.cast_id, mul_comm] using h.nat_mul d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPeriodicModEq {P n m : ℕ} {f : ℕ → ℂ}
    (hf : Function.Periodic f P) (he : n ≡ m [MOD P]) : f n = f m := by
  have hr : ∀ a : ℕ, f a = f (a % P) := by
    intro a
    have hh := lowDigitPeriodicMul hf (dvd_mul_right P (a/P)) (a % P)
    rwa [Nat.mod_add_div] at hh
  exact (hr n).trans ((congrArg f he).trans (hr m).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPeriodicShift {P : ℕ} {f : ℕ → ℂ} (hf : Function.Periodic f P) (h : ℕ) :
    ∑ k ∈ range P, f (h+k) = ∑ k ∈ range P, f k := by
  have ht := Finset.sum_range_add f h P
  rw [Nat.add_comm h P, Finset.sum_range_add, add_comm] at ht
  have hh : ∀ k, f (P+k) = f k := fun k => (congrArg f (Nat.add_comm P k)).trans (hf k)
  simp_rw [hh] at ht
  exact add_left_cancel ht.symm

                                                                      
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCRT {A B : ℕ} {f g : ℕ → ℂ}
    (hA : 0 < A) (hcop : A.Coprime B) (hf : Function.Periodic f A)
    (hg : Function.Periodic g B) (hz : ∑ k ∈ range A, f k = 0) :
    ∑ k ∈ range (A*B), f k * g k = 0 := by
  have hfg : Function.Periodic (fun k => f k * g k) (A*B) :=
    (lowDigitPeriodicMul hf (dvd_mul_right A B)).mul
      (lowDigitPeriodicMul hg (dvd_mul_left B A))
  have hs : ∀ t : ℕ, (∑ k ∈ range (A*B), f (k+t) * g k) =
        ∑ k ∈ range (A*B), f k * g k := by
    intro t
    obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder hcop t 0
    rw [← lowDigitPeriodicShift hfg r]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm r k, lowDigitPeriodicModEq hf (hr.add_left k),
      lowDigitPeriodicModEq hg (hr'.add_left k), Nat.add_zero]
  have hz' : (∑ t ∈ range A, ∑ k ∈ range (A*B), f (k+t) * g k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, lowDigitPeriodicShift hf, hz, zero_mul]
  simp_rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (by exact_mod_cast hA.ne')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitProductPeriodic {L : ℕ} (S : Finset ℕ) (c : ℕ → ℤ)
    (a : Fin L → ℤ) (d : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime) :
    Function.Periodic (fun n => ∏ p ∈ S, lowDigitLocal p (c p) a (d p+n))
      (∏ p ∈ S, p^(L+1)) := by
  intro n
  apply Finset.prod_congr rfl
  intro p hps
  rw [← Nat.add_assoc]
  have hf : Function.Periodic (lowDigitLocal p (c p) a) (p^(L+1)) :=
    lowDigitLocalPeriodic (hp p hps).pos (c p) a
  exact lowDigitPeriodicMul hf (Finset.dvd_prod_of_mem (fun p => p^(L+1)) hps) _

                                                                              
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitProductSum {L : ℕ} (S : Finset ℕ) (c : ℕ → ℤ)
    (a : Fin L → ℤ) (d : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime)
    {q : ℕ} (hq : q ∈ S) (hc : ¬ (q:ℤ) ∣ c q) (ha : a ≠ 0)
    (hs : ∀ i, |a i| < (q:ℤ)) :
    ∑ n ∈ range (∏ p ∈ S, p^(L+1)), ∏ p ∈ S, lowDigitLocal p (c p) a (d p+n) = 0 := by
  let f := fun n => lowDigitLocal q (c q) a (d q+n)
  let g := fun n => ∏ p ∈ S.erase q, lowDigitLocal p (c p) a (d p+n)
  have he : ∀ n : ℕ, (∏ p ∈ S, lowDigitLocal p (c p) a (d p+n)) = f n * g n :=
    fun n => (Finset.mul_prod_erase S (fun p => lowDigitLocal p (c p) a (d p+n)) hq).symm
  have hcop : (q^(L+1)).Coprime (∏ p ∈ S.erase q, p^(L+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hps
    obtain ⟨hne, hps⟩ := Finset.mem_erase.mp hps
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp q hq) (hp p hps)).mpr hne.symm)
  simp_rw [he]
  rw [← Finset.mul_prod_erase S (fun p => p^(L+1)) hq]
  apply lowDigitCRT (pow_pos (hp q hq).pos _) hcop
  · intro n
    dsimp [f]
    rw [← Nat.add_assoc, lowDigitLocalPeriodic (hp q hq).pos]
  · exact lowDigitProductPeriodic (S.erase q) c a d
      (fun p h => hp p (Finset.mem_erase.mp h).2)
  · exact lowDigitLocalShiftSum (hp q hq) hc ha hs (d q)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPeriodicPartial {P : ℕ} {f : ℕ → ℂ}
    (hP : 0 < P) (hf : Function.Periodic f P)
    (hz : ∑ k ∈ range P, f k = 0) (hnorm : ∀ k, ‖f k‖ ≤ 1) (N h : ℕ) :
    ‖∑ k ∈ range N, f (h+k)‖ ≤ (P : ℝ) := by
  induction N using Nat.strong_induction_on generalizing h with
  | ind N ih =>
    by_cases hN : N < P
    · apply (norm_sum_le _ _).trans
      refine (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => hnorm _)).trans ?_
      rw [Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast hN.le
    · have hlt : N-P < N := by omega
      have hh := ih (N-P) hlt (h+P)
      conv_lhs => rw [← Nat.add_sub_of_le (le_of_not_gt hN), Finset.sum_range_add,
        lowDigitPeriodicShift hf, hz, zero_add]
      simpa only [Nat.add_assoc] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitProductPartial {L : ℕ} (S : Finset ℕ) (c : ℕ → ℤ)
    (a : Fin L → ℤ) (d : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime)
    {q : ℕ} (hq : q ∈ S) (hc : ¬ (q:ℤ) ∣ c q) (ha : a ≠ 0)
    (hs : ∀ i, |a i| < (q:ℤ)) (N h : ℕ) :
    ‖∑ n ∈ range N, ∏ p ∈ S, lowDigitLocal p (c p) a (d p+(h+n))‖ ≤
      ((∏ p ∈ S, p^(L+1) : ℕ) : ℝ) := by
  refine lowDigitPeriodicPartial ?_ (lowDigitProductPeriodic S c a d hp)
    (lowDigitProductSum S c a d hp hq hc ha hs) ?_ N h
  · exact Finset.prod_pos (fun p hps => pow_pos (hp p hps).pos _)
  · intro k
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
    intro p _
    unfold lowDigitLocal
    split_ifs
    · exact (Complex.norm_exp_ofReal_mul_I _).le
    · simp

                                                                           
                                                                         
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitTuplePartial {ι : Type*} {L T b : ℕ} (U : Finset ι) (S : ι → Finset ℕ)
    (c : ι → ℕ → ℤ) (d : ι → ℕ → ℕ) (a : Fin L → ℤ) (N h : ι → ℕ)
    (hT : 1 ≤ T) (hU : U.card ≤ T^b) (hS : ∀ t ∈ U, (S t).card ≤ b)
    (hp : ∀ t ∈ U, ∀ p ∈ S t, p.Prime ∧ p ≤ T) (ha : a ≠ 0)
    (hq : ∀ t ∈ U, ∃ q ∈ S t, (¬ (q:ℤ) ∣ c t q) ∧ ∀ i, |a i| < (q:ℤ)) :
    ‖∑ t ∈ U, ∑ n ∈ range (N t),
      ∏ p ∈ S t, lowDigitLocal p (c t p) a (d t p+(h t+n))‖ ≤
      (T:ℝ) ^ (b*(L+2)) := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ ((T:ℝ)^((L+1)*b)) ?_).trans ?_
  · intro t htu
    obtain ⟨q,hqt,hct,hst⟩ := hq t htu
    refine (lowDigitProductPartial (S t) (c t) a (d t)
      (fun p hps => (hp t htu p hps).1) hqt hct ha hst (N t) (h t)).trans ?_
    have hbound : (∏ p ∈ S t, p^(L+1)) ≤ T^((L+1)*b) := by
      calc
        _ ≤ ∏ _p ∈ S t, T^(L+1) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun p hps => Nat.pow_le_pow_left (hp t htu p hps).2 _)
        _ ≤ _ := by
          rw [Finset.prod_const, ← pow_mul]
          exact Nat.pow_le_pow_right hT (Nat.mul_le_mul_left _ (hS t htu))
    exact_mod_cast hbound
  · rw [nsmul_eq_mul, show b*(L+2)=b+(L+1)*b by ring, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)


                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAbel (f : ℕ → ℂ) (w : ℕ → ℝ) {C : ℝ}
    (hf : ∀ k, ‖∑ n ∈ range k, f n‖ ≤ C)
    (hw : ∀ k, 0 ≤ w k) (hw' : Antitone w) (N : ℕ) :
    ‖∑ n ∈ range N, (w n : ℂ) * f n‖ ≤ w 0 * C := by
  have ht : ∀ k, ‖(∑ n ∈ range k, (w n : ℂ) * f n) -
      (w k : ℂ) * (∑ n ∈ range k, f n)‖ ≤ (w 0 - w k) * C := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have he :
          (∑ n ∈ range (k+1), (w n : ℂ) * f n) - (w (k+1) : ℂ) * (∑ n ∈ range (k+1), f n) =
          ((∑ n ∈ range k, (w n : ℂ) * f n) - (w k : ℂ) * (∑ n ∈ range k, f n)) +
            ((w k - w (k+1) : ℝ) : ℂ) * (∑ n ∈ range (k+1), f n) := by
        simp only [Finset.sum_range_succ, Complex.ofReal_sub]
        ring
      rw [he]
      apply (norm_add_le _ _).trans
      have hh := sub_nonneg.mpr (hw' (Nat.le_succ k))
      rw [norm_mul, Complex.norm_of_nonneg hh]
      refine (add_le_add ih (mul_le_mul_of_nonneg_left (hf (k+1)) hh)).trans ?_
      exact le_of_eq (by ring)
  let u := (w N : ℂ) * (∑ n ∈ range N, f n)
  have he : ‖u‖ ≤ w N * C := by
    rw [show u=(w N : ℂ) * (∑ n ∈ range N, f n) from rfl, norm_mul,
      Complex.norm_of_nonneg (hw N)]
    exact mul_le_mul_of_nonneg_left (hf _) (hw N)
  conv_lhs => rw [← sub_add_cancel (∑ n ∈ range N, (w n : ℂ) * f n) u]
  refine (norm_add_le _ _).trans ((add_le_add (ht N) he).trans ?_)
  exact le_of_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitTupleWeighted {ι : Type*} {L T b : ℕ} (U : Finset ι) (S : ι → Finset ℕ)
    (c : ι → ℕ → ℤ) (d : ι → ℕ → ℕ) (a : Fin L → ℤ) (N h : ι → ℕ)
    (hT : 1 ≤ T) (hU : U.card ≤ T^b) (hS : ∀ t ∈ U, (S t).card ≤ b)
    (hp : ∀ t ∈ U, ∀ p ∈ S t, p.Prime ∧ p ≤ T) (ha : a ≠ 0)
    (hq : ∀ t ∈ U, ∃ q ∈ S t, (¬ (q:ℤ) ∣ c t q) ∧ ∀ i, |a i| < (q:ℤ))
    (w : ι → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ t ∈ U, ∀ k, 0 ≤ w t k) (hw' : ∀ t ∈ U, Antitone (w t))
    (hb : ∀ t ∈ U, w t 0 ≤ B) :
    ‖∑ t ∈ U, ∑ n ∈ range (N t), (w t n : ℂ) *
      ∏ p ∈ S t, lowDigitLocal p (c t p) a (d t p+(h t+n))‖ ≤
      B * (T:ℝ) ^ (b*(L+2)) := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (B * (T:ℝ)^((L+1)*b)) ?_).trans ?_
  · intro t htu
    obtain ⟨q,hqt,hct,hst⟩ := hq t htu
    apply (lowDigitAbel _ (w t)
      (fun N' => lowDigitProductPartial (S t) (c t) a (d t)
        (fun p hps => (hp t htu p hps).1) hqt hct ha hst N' (h t))
      (hw t htu) (hw' t htu) (N t)).trans
    apply mul_le_mul (hb t htu) _ (by positivity) hB
    have hbound : (∏ p ∈ S t, p^(L+1)) ≤ T^((L+1)*b) := by
      calc
        _ ≤ ∏ _p ∈ S t, T^(L+1) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun p hps => Nat.pow_le_pow_left (hp t htu p hps).2 _)
        _ ≤ _ := by
          rw [Finset.prod_const, ← pow_mul]
          exact Nat.pow_le_pow_right hT (Nat.mul_le_mul_left _ (hS t htu))
    exact_mod_cast hbound
  · rw [nsmul_eq_mul, show b*(L+2)=b+(L+1)*b by ring, pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)) hB

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitTupleHarmonic {ι : Type*} {L T b X : ℕ} (U : Finset ι) (S : ι → Finset ℕ)
    (c : ι → ℕ → ℤ) (d : ι → ℕ → ℕ) (a : Fin L → ℤ) (N h : ι → ℕ)
    (hT : 1 ≤ T) (hU : U.card ≤ T^b) (hS : ∀ t ∈ U, (S t).card ≤ b)
    (hp : ∀ t ∈ U, ∀ p ∈ S t, p.Prime ∧ p ≤ T) (ha : a ≠ 0)
    (hq : ∀ t ∈ U, ∃ q ∈ S t, (¬ (q:ℤ) ∣ c t q) ∧ ∀ i, |a i| < (q:ℤ))
    (hX : 0 < X) (hh : ∀ t ∈ U, X ≤ h t) :
    ‖∑ t ∈ U, ∑ n ∈ range (N t), (((h t+n:ℕ) : ℂ)⁻¹) *
      ∏ p ∈ S t, lowDigitLocal p (c t p) a (d t p+(h t+n))‖ ≤
      (T:ℝ) ^ (b*(L+2)) / X := by
  let w (t : ι) (n : ℕ) : ℝ := ((h t+n:ℕ):ℝ)⁻¹
  have hm : ∀ t ∈ U, Antitone (w t) := by
    intro t ht n m hnm
    dsimp [w]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0<h t+n by have := hh t ht; omega)
    · exact_mod_cast Nat.add_le_add_left hnm _
  have hb : ∀ t ∈ U, w t 0 ≤ (X:ℝ)⁻¹ := by
    intro t ht
    dsimp [w]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le
    · exact_mod_cast hX
    · exact_mod_cast hh t ht
  have hg := lowDigitTupleWeighted U S c d a N h hT hU hS hp ha hq w (X:ℝ)⁻¹
    (by positivity) (fun _ _ _ => by dsimp [w]; positivity) hm hb
  simpa only [w, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm ((X:ℝ)⁻¹)] using hg


                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitLocalGroup {ι : Type*} {L : ℕ} (I : Finset ι) (hne : I.Nonempty)
    (q n : ℕ) (c : ι → ℤ) (a : Fin L → ℤ) :
    (∏ i ∈ I, lowDigitLocal q (c i) a n) = lowDigitLocal q (∑ i ∈ I, c i) a n := by
  by_cases hd : q ∣ n
  · simp only [lowDigitLocal, hd, ite_true, lowDigitChar, ← Complex.exp_sum]
    rw [Int.cast_sum, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  · obtain ⟨i,hi⟩ := hne
    rw [Finset.prod_eq_zero hi (by simp [lowDigitLocal, hd])]
    simp [lowDigitLocal,hd]

                                                                          
                                                                            
                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCompatible {ι : Type*} [Fintype ι] {L : ℕ} (q : ι → ℕ)
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (hd : ∀ i, d i < q i) (n : ℕ)
    (hn : ∏ i, lowDigitLocal (q i) (c i) a (d i+n) ≠ 0) :
    ∃ D : ℕ → ℕ, ∀ i, d i = D (q i) := by
  have hdiv : ∀ i, q i ∣ d i+n := by
    intro i
    by_contra h
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lowDigitLocal, h]))
  refine ⟨fun p => (p - n % p) % p, fun i => ?_⟩
  have hdn := Nat.modEq_zero_iff_dvd.mpr (hdiv i)
  have he : q i - n % q i + n ≡ 0 [MOD q i] := by
    have hlt : n % q i < q i := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) (hd i))
    have h₁ : q i - n % q i + n ≡ q i - n % q i + n % q i [MOD q i] :=
      Nat.ModEq.add_left _ (Nat.mod_mod _ _).symm
    rw [Nat.sub_add_cancel hlt.le] at h₁
    exact h₁.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have hr := Nat.ModEq.add_right_cancel (Nat.ModEq.refl n) (hdn.trans he.symm)
  exact (Nat.mod_eq_of_lt (hd i)).symm.trans hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitGroupedProduct {ι : Type*} [Fintype ι] {L : ℕ} (q : ι → ℕ)
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (D : ℕ → ℕ)
    (hD : ∀ i, d i = D (q i)) (n : ℕ) :
    (∏ i, lowDigitLocal (q i) (c i) a (d i+n)) =
    ∏ p ∈ univ.image q, lowDigitLocal p (∑ i with q i = p, c i) a (D p+n) := by
  have hm : ∀ i ∈ (univ : Finset ι), q i ∈ univ.image q :=
    fun i hi => Finset.mem_image_of_mem q hi
  rw [← Finset.prod_fiberwise_of_maps_to hm]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨j,hj,hjp⟩ := Finset.mem_image.mp hp
  rw [← lowDigitLocalGroup _ ⟨j,mem_filter.mpr ⟨hj,hjp⟩⟩]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hD i, (Finset.mem_filter.mp hi).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitGroupedNonzero {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (c : ι → ℤ) (d : ι → ℕ) (D : ℕ → ℕ) (hD : ∀ i, d i = D (q i))
    (hc : ∀ i, ∑ j, |c j| < (q i : ℤ))
    (hs : ∃ t, ∑ i with d i = t, c i ≠ 0) :
    ∃ p ∈ univ.image q, ¬ (p:ℤ) ∣ ∑ i with q i = p, c i := by
  by_contra! h
  obtain ⟨t,ht⟩ := hs
  have hm : ∀ i ∈ (univ : Finset ι), q i ∈ univ.image q :=
    fun i hi => Finset.mem_image_of_mem q hi
  apply ht
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_eq_zero
  intro p hp
  have hz : (∑ i with q i = p, c i) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (h p hp)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => abs_nonneg (c j))).trans_lt (hc i))
  trans ∑ i with q i = p, if D p = t then c i else 0
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hD i, (Finset.mem_filter.mp hi).2]
  · rw [Finset.sum_ite_irrel, hz]
    simp


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAssignment {ι : Type*} [Fintype ι] {L T : ℕ} (q : ι → ℕ)
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (hT : 1 ≤ T)
    (hp : ∀ i, (q i).Prime ∧ q i ≤ T)
    (hd : ∀ i, d i < q i) (hc : ∀ i, ∑ j, |c j| < (q i : ℤ))
    (hs : ∃ t, ∑ i with d i = t, c i ≠ 0) (ha : a ≠ 0)
    (hh : ∀ i j, |a j| < (q i : ℤ)) (N h : ℕ) :
    ‖∑ n ∈ range N, ∏ i, lowDigitLocal (q i) (c i) a (d i+(h+n))‖ ≤
      (T:ℝ)^((L+1)*Fintype.card ι) := by
  by_cases he : ∃ m : ℕ, (∏ i, lowDigitLocal (q i) (c i) a (d i+m)) ≠ 0
  · obtain ⟨m,hm⟩ := he
    obtain ⟨D,hD⟩ := lowDigitCompatible q c d a hd m hm
    obtain ⟨r,hr,hcr⟩ := lowDigitGroupedNonzero q c d D hD hc hs
    have hbd : ∀ p ∈ univ.image q, p.Prime ∧ p ≤ T ∧ ∀ j, |a j| < (p:ℤ) := by
      intro p hps
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hps
      exact ⟨(hp i).1, (hp i).2, hh i⟩
    simp_rw [lowDigitGroupedProduct q c d a D hD]
    refine (lowDigitProductPartial (univ.image q) _ a D (fun p hps => (hbd p hps).1)
      hr hcr ha (hbd r hr).2.2 N h).trans ?_
    have hbound : (∏ p ∈ univ.image q, p^(L+1)) ≤ T^((L+1)*Fintype.card ι) := by
      calc
        _ ≤ ∏ _p ∈ univ.image q, T^(L+1) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun p hps => Nat.pow_le_pow_left (hbd p hps).2.1 _)
        _ ≤ _ := by
          rw [Finset.prod_const, ← pow_mul]
          apply Nat.pow_le_pow_right hT
          exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (Finset.card_univ.le))
    exact_mod_cast hbound
  · push Not at he
    simp_rw [he, Finset.sum_const_zero, norm_zero]
    positivity

                                                                             
                                                                           
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitFrozenMoment {ι : Type*} [Fintype ι] {L T : ℕ}
    (P : ι → Finset ℕ) (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ)
    (hT : 1 ≤ T) (hp : ∀ i, ∀ p ∈ P i, p.Prime ∧ p ≤ T)
    (hd : ∀ i, ∀ p ∈ P i, d i < p) (hc : ∀ i, ∀ p ∈ P i, ∑ j, |c j| < (p:ℤ))
    (hs : ∃ t, ∑ i with d i = t, c i ≠ 0) (ha : a ≠ 0)
    (hh : ∀ i, ∀ p ∈ P i, ∀ j, |a j| < (p:ℤ)) (N h : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hm : Antitone w) :
    ‖∑ n ∈ range N, (w n : ℂ) * ∏ i, ∑ p ∈ P i,
      lowDigitLocal p (c i) a (d i+(h+n))‖ ≤
      w 0 * (T:ℝ)^(Fintype.card ι*(L+2)) := by
  classical
  have hcard : (Fintype.piFinset P).card ≤ T^Fintype.card ι := by
    rw [Fintype.card_piFinset, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    have hsub : P i ⊆ Icc 1 T := by
      intro p hps
      exact mem_Icc.mpr ⟨(hp i p hps).1.pos, (hp i p hps).2⟩
    simpa using Finset.card_le_card hsub
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (w 0 * (T:ℝ)^((L+1)*Fintype.card ι)) ?_).trans ?_
  · intro q hq
    have hq' := Fintype.mem_piFinset.mp hq
    exact lowDigitAbel _ w (fun N' => lowDigitAssignment q c d a hT
      (fun i => hp i (q i) (hq' i)) (fun i => hd i (q i) (hq' i))
      (fun i => hc i (q i) (hq' i)) hs ha (fun i => hh i (q i) (hq' i)) N' h) hw hm N
  · rw [nsmul_eq_mul, show Fintype.card ι*(L+2) =
      Fintype.card ι+(L+1)*Fintype.card ι by ring, pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) (hw 0)



                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitSignedMarkerAt {L : ℕ} (v X n : ℕ) (c : ℤ)
    (a : Fin L → ℤ) : ℂ :=
  if c < 0 then (starRingEnd ℂ) (lowDigitMarkerAt v X (c.natAbs*n) a)
  else lowDigitMarkerAt v X (c.natAbs*n) a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_conj (x : ℝ) :
    (starRingEnd ℂ) (lowDigitChar x) = lowDigitChar (-x) := by
  unfold lowDigitChar
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, Complex.ofReal_neg, neg_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSignedSum {L : ℕ} (v X n : ℕ) (c : ℤ) (a : Fin L → ℤ) :
    lowDigitSignedMarkerAt v X n c a =
      ∑ p ∈ lowDigitBinAt v X (c.natAbs*n), lowDigitChar ((c:ℝ) * lowDigitPhase n p a) := by
  have he : (c.natAbs:ℝ) = ((|c|:ℤ):ℝ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
  unfold lowDigitSignedMarkerAt lowDigitMarkerAt
  by_cases hc : c < 0
  · rw [ite_eq_left hc, map_sum]
    simp_rw [lowDigitChar_conj, lowDigitPhase_mul, he, abs_of_neg hc, Int.cast_neg,
      neg_mul, neg_neg]
  · rw [ite_eq_right hc]
    simp_rw [lowDigitPhase_mul, he, abs_of_nonneg (le_of_not_gt hc)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitEligible (A T : ℕ) : Finset ℕ := (Ioc A T).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSignedEligible {L v X n A T : ℕ} {c : ℤ} (a : Fin L → ℤ)
    (hn : 0 < n) (hc : c ≠ 0) (hcA : |c| ≤ (A:ℤ))
    (hX : A^(v+1) ≤ X) (hT : X < (T+1)^v) :
    lowDigitSignedMarkerAt v X n c a =
      ∑ p ∈ lowDigitEligible A T,
        if p^v ≤ X ∧ X < p^(v+1) then lowDigitLocal p c a n else 0 := by
  have hcp : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hc' : c.natAbs ≤ A := by
    rw [← Int.natCast_natAbs] at hcA
    exact_mod_cast hcA
  have eq : lowDigitBinAt v X (c.natAbs*n) =
      ((lowDigitEligible A T).filter fun p => p^v ≤ X ∧ X < p^(v+1)).filter
        fun p => p ∣ n := by
    ext p
    simp only [lowDigitBinAt, lowDigitEligible, mem_filter, Nat.mem_primeFactors, mem_Ioc]
    constructor
    · rintro ⟨⟨hp,hd,_⟩,hL,hU⟩
      have hAp : A < p := by
        by_contra! h
        exact hU.not_ge ((Nat.pow_le_pow_left h _).trans hX)
      have hpT : p ≤ T := by
        by_contra! h
        exact hT.not_ge ((Nat.pow_le_pow_left h _).trans hL)
      exact ⟨⟨⟨⟨hAp,hpT⟩,hp⟩,hL,hU⟩, (hp.dvd_mul.mp hd).resolve_left
        (Nat.not_dvd_of_pos_of_lt hcp (hc'.trans_lt hAp))⟩
    · rintro ⟨⟨⟨_,hp⟩,hL,hU⟩,hd⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hd _, (Nat.mul_pos hcp hn).ne'⟩,hL,hU⟩
  rw [lowDigitSignedSum, eq, Finset.sum_filter, Finset.sum_filter]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRangeInterval {ι : Type*} [Fintype ι] {v : ℕ} (q : ι → ℕ)
    (X : ι → ℕ → ℕ) (hX : ∀ i, Monotone (X i)) (N : ℕ) :
    ∃ l u : ℕ, (range N).filter
      (fun n => ∀ i ∈ (univ : Finset ι), q i ^ v ≤ X i n ∧ X i n < q i ^ (v+1)) = Ico l u := by
  let S := (range N).filter
    (fun n => ∀ i ∈ (univ : Finset ι), q i ^ v ≤ X i n ∧ X i n < q i ^ (v+1))
  by_cases hs : S.Nonempty
  · refine ⟨S.min' hs, S.max' hs + 1, ?_⟩
    ext n
    constructor
    · intro hn
      exact mem_Ico.mpr ⟨S.min'_le _ hn, Nat.lt_succ_iff.mpr (S.le_max' _ hn)⟩
    · intro hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      have hu' := Nat.lt_succ_iff.mp hu
      obtain ⟨_,hlX⟩ := mem_filter.mp (S.min'_mem hs)
      obtain ⟨huN,huX⟩ := mem_filter.mp (S.max'_mem hs)
      refine mem_filter.mpr ⟨mem_range.mpr (hu'.trans_lt (mem_range.mp huN)), ?_⟩
      intro i hi
      exact ⟨(hlX i hi).1.trans (hX i hl), (hX i hu').trans_lt (huX i hi).2⟩
  · exact ⟨0,0,(Finset.not_nonempty_iff_eq_empty.mp hs).trans (by simp)⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDynamicAssignment {ι : Type*} [Fintype ι] {L T : ℕ} (q : ι → ℕ)
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (hT : 1 ≤ T)
    (hp : ∀ i, (q i).Prime ∧ q i ≤ T)
    (hd : ∀ i, d i < q i) (hc : ∀ i, ∑ j, |c j| < (q i : ℤ))
    (hs : ∃ t, ∑ i with d i = t, c i ≠ 0) (ha : a ≠ 0)
    (hh : ∀ i j, |a j| < (q i : ℤ)) (N h v : ℕ)
    (X : ι → ℕ → ℕ) (hX : ∀ i, Monotone (X i))
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hm : Antitone w) :
    ‖∑ n ∈ range N, (w n : ℂ) * ∏ i,
      if q i ^ v ≤ X i n ∧ X i n < q i ^ (v+1)
      then lowDigitLocal (q i) (c i) a (d i+(h+n)) else 0‖ ≤
      w 0 * (T:ℝ)^((L+1)*Fintype.card ι) := by
  obtain ⟨l,u,hu⟩ := lowDigitRangeInterval (v:=v) q X hX N
  simp_rw [Finset.prod_ite_zero, mul_ite, mul_zero]
  rw [← Finset.sum_filter, hu, Finset.sum_Ico_eq_sum_range]
  simp_rw [← Nat.add_assoc h l]
  refine (lowDigitAbel _ (fun n => w (l+n)) (fun k =>
    lowDigitAssignment q c d a hT hp hd hc hs ha hh k (h+l))
    (fun n => hw _) (fun _ _ hnm => hm (Nat.add_le_add_left hnm _)) (u-l)).trans ?_
  exact mul_le_mul_of_nonneg_right (hm (Nat.zero_le _)) (by positivity)

                                                                               
                                                                         
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerMoment {ι : Type*} [Fintype ι] {L T A : ℕ}
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (N h v : ℕ)
    (X : ι → ℕ → ℕ) (hX : ∀ i, Monotone (X i))
    (hlo : ∀ i n, n < N → A^(v+1) ≤ X i n)
    (hhi : ∀ i n, n < N → X i n < (T+1)^v)
    (hT : 1 ≤ T) (hpos : 0 < h) (hd : ∀ i, d i ≤ A) (hc : ∑ j, |c j| ≤ (A:ℤ))
    (hcn : ∀ i, c i ≠ 0) (hs : ∃ t, ∑ i with d i = t, c i ≠ 0)
    (ha : a ≠ 0) (hh : ∀ j, |a j| ≤ (A:ℤ))
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hm : Antitone w) :
    ‖∑ n ∈ range N, (w n : ℂ) * ∏ i,
      lowDigitSignedMarkerAt v (X i n) (d i+(h+n)) (c i) a‖ ≤
      w 0 * (T:ℝ)^(Fintype.card ι*(L+2)) := by
  classical
  let P := fun _i : ι => lowDigitEligible A T
  have hex : ∀ n ∈ range N, ∀ i, lowDigitSignedMarkerAt v (X i n) (d i+(h+n)) (c i) a =
        ∑ p ∈ P i, if p^v ≤ X i n ∧ X i n < p^(v+1)
        then lowDigitLocal p (c i) a (d i+(h+n)) else 0 := by
    intro n hn i
    apply lowDigitSignedEligible a (by omega) (hcn i) _ (hlo i n (mem_range.mp hn))
      (hhi i n (mem_range.mp hn))
    exact (Finset.single_le_sum (f:=fun i => |c i|) (fun i _ => abs_nonneg _)
      (mem_univ i)).trans hc
  have hcard : (Fintype.piFinset P).card ≤ T^Fintype.card ι := by
    rw [Fintype.card_piFinset, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    exact (Finset.card_filter_le _ _).trans (by simp)
  trans ‖∑ n ∈ range N, (w n : ℂ) * ∏ i, ∑ p ∈ P i,
    if p^v ≤ X i n ∧ X i n < p^(v+1)
    then lowDigitLocal p (c i) a (d i+(h+n)) else 0‖
  · apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simp_rw [hex n hn]
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (w 0 * (T:ℝ)^((L+1)*Fintype.card ι)) ?_).trans ?_
  · intro q hq
    have hu : ∀ i, (q i).Prime ∧ A < q i ∧ q i ≤ T := by
      intro i
      obtain ⟨hmq,hp⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hq i)
      exact ⟨hp,mem_Ioc.mp hmq⟩
    have hu' : ∀ i, (A:ℤ) < q i := fun i => by exact_mod_cast (hu i).2.1
    exact lowDigitDynamicAssignment q c d a hT (fun i => ⟨(hu i).1, (hu i).2.2⟩)
      (fun i => (hd i).trans_lt (hu i).2.1) (fun i => hc.trans_lt (hu' i))
      hs ha (fun i j => (hh j).trans_lt (hu' i)) N h v X hX w hw hm
  · rw [nsmul_eq_mul, show Fintype.card ι*(L+2) =
      Fintype.card ι+(L+1)*Fintype.card ι by ring, pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) (hw 0)


open Filter Topology

                                                                         
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBlockConverges (f : ℕ → ℂ) (h : ℕ → ℕ) (hh : StrictMono h)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k N, N ≤ h (k+1) → ‖∑ n ∈ Ico (h k) N, f n‖ ≤ M * (1/2:ℝ)^k) :
    ∃ z, Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 z) := by
  have ht : ∀ R k N : ℕ, N - h k = R →
      ‖∑ n ∈ Ico (h k) N, f n‖ ≤ 2*M * (1/2:ℝ)^k := by
    intro R
    induction R using Nat.strong_induction_on with
    | ind R ih =>
      intro k N hR
      by_cases hN : N ≤ h (k+1)
      · exact (hb k N hN).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hk : h k < h (k+1) := hh (Nat.lt_succ_self k)
      rw [← Finset.sum_Ico_consecutive f hk.le (le_of_not_ge hN)]
      refine (norm_add_le _ _).trans ((Erdos389Aux.rootAddLeAdd (hb k _ le_rfl)
        (ih (N - h (k+1)) (by omega) (k+1) N rfl)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  have htend : Tendsto (fun k : ℕ => 2*M*(1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul (2*M)
  obtain ⟨k,hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨h k, fun N hN => ?_⟩
  rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hN]
  exact (ht _ _ _ rfl).trans_lt hk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitHarmonicRange {ι : Type*} [Fintype ι] {L T A : ℕ}
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (N h v : ℕ)
    (X : ι → ℕ → ℕ) (hX : ∀ i, Monotone (X i))
    (hlo : ∀ i n, n ∈ Ico h N → A^(v+1) ≤ X i n)
    (hhi : ∀ i n, n ∈ Ico h N → X i n < (T+1)^v)
    (hT : 1 ≤ T) (hpos : 0 < h) (hd : ∀ i, d i ≤ A) (hc : ∑ j, |c j| ≤ (A:ℤ))
    (hcn : ∀ i, c i ≠ 0) (hs : ∃ t, ∑ i with d i = t, c i ≠ 0)
    (ha : a ≠ 0) (hh : ∀ j, |a j| ≤ (A:ℤ)) :
    ‖∑ n ∈ Ico h N, (n:ℂ)⁻¹ * ∏ i,
      lowDigitSignedMarkerAt v (X i n) (d i+n) (c i) a‖ ≤
      (T:ℝ)^(Fintype.card ι*(L+2)) / h := by
  let w (n : ℕ) : ℝ := ((h+n:ℕ):ℝ)⁻¹
  have hm : Antitone w := by
    intro n m hnm
    dsimp [w]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_left hnm h)
  have he : ∀ n : ℕ, n < N-h → h+n ∈ Ico h N := by
    intro n hn
    rw [mem_Ico]
    omega
  have hu := lowDigitMarkerMoment c d a (N-h) h v (fun i n => X i (h+n))
    (fun i _ _ hab => hX i (Nat.add_le_add_left hab h))
    (fun i n hn => hlo i _ (he n hn)) (fun i n hn => hhi i _ (he n hn))
    hT hpos hd hc hcn hs ha hh w (fun n => by dsimp [w]; positivity) hm
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [w, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.add_zero, div_eq_mul_inv,
    mul_comm ((h:ℝ)⁻¹)] using hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRootBlock (C H v B k : ℕ) (hH : 0 < H) (hv : B < v) :
    ((C*H*2*2^k:ℕ):ℝ)^B / ((H*(2^k)^v:ℕ):ℝ) ≤
      ((C*H*2:ℕ):ℝ)^B * (1/2:ℝ)^k := by
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hu : (C*H*2*2^k)^B * 2^k ≤ (C*H*2)^B * (H*(2^k)^v) := by
    rw [mul_pow (C*H*2), Nat.mul_assoc, ← pow_succ]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_right (by positivity) hv).trans (Nat.le_mul_of_pos_left _ hH)
  exact_mod_cast hu


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCutoff {ι : Type*} [Fintype ι] {L : ℕ}
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) :
    ∃ A : ℕ, (∀ i, d i ≤ A) ∧ (∑ j, |c j| ≤ (A:ℤ)) ∧ ∀ j, |a j| ≤ (A:ℤ) := by
  let A := (∑ i, d i) + (∑ i, (c i).natAbs) + (∑ j, (a j).natAbs)
  have hd : ∀ i, d i ≤ A := by
    intro i
    exact (Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (by dsimp [A]; omega)
  have hc : ∑ j, |c j| ≤ (A:ℤ) := by
    have hu : ∑ j, (c j).natAbs ≤ A := by dsimp [A]; omega
    simpa only [Nat.cast_sum, Int.natCast_natAbs] using
      (show ((∑ j, (c j).natAbs : ℕ):ℤ) ≤ A by exact_mod_cast hu)
  have hh : ∀ j, |a j| ≤ (A:ℤ) := by
    intro j
    rw [← Int.natCast_natAbs]
    have hu : (a j).natAbs ≤ A :=
      (Finset.single_le_sum (f:=fun i => (a i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (by dsimp [A]; omega)
    exact_mod_cast hu
  exact ⟨A,hd,hc,hh⟩

                                                                       
                                                                          
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitHarmonicConverges {ι : Type*} [Fintype ι] {L C v : ℕ}
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (X : ι → ℕ → ℕ)
    (hX : ∀ i, Monotone (X i)) (hlo : ∀ i n, 0 < n → n ≤ X i n)
    (hhi : ∀ i n, 0 < n → X i n ≤ C*n) (hC : 0 < C)
    (hcn : ∀ i, c i ≠ 0) (hs : ∃ t, ∑ i with d i = t, c i ≠ 0)
    (ha : a ≠ 0) (hv : Fintype.card ι * (L+2) < v) :
    ∃ z, Tendsto (fun N => ∑ n ∈ range N, (n:ℂ)⁻¹ * ∏ i,
      lowDigitSignedMarkerAt v (X i n) (d i+n) (c i) a) atTop (𝓝 z) := by
  obtain ⟨A,hd,hc,hh⟩ := lowDigitCutoff c d a
  let H := A^(v+1)+1
  let h (k : ℕ) := H*(2^k)^v
  have hH : 0 < H := Nat.succ_pos _
  have hv' : v ≠ 0 := by omega
  have hmono : StrictMono h := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left ((Nat.pow_lt_pow_iff_left hv').mpr
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hij)) hH
  refine lowDigitBlockConverges _ h hmono (((C*H*2:ℕ):ℝ)^(Fintype.card ι*(L+2)))
    (by positivity) ?_
  intro k N hN
  have hk : H ≤ h k := Nat.le_mul_of_pos_right _ (by positivity)
  have hpos : 0 < h k := hH.trans_le hk
  let T := C*H*2*2^k
  have hT : 1 ≤ T := by change 0 < T; dsimp [T]; positivity
  have hT' : C*h (k+1) < (T+1)^v := by
    have he : T = C*H*2^(k+1) := by dsimp [T]; ring
    refine lt_of_le_of_lt ?_ ((Nat.pow_lt_pow_iff_left hv').mpr (Nat.lt_succ_self T))
    rw [he, mul_pow]
    dsimp [h]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hv' (C*H))
  refine (lowDigitHarmonicRange c d a N (h k) v X hX ?_ ?_ hT hpos hd hc hcn
    hs ha hh).trans (lowDigitRootBlock C H v _ k hH hv)
  · intro i n hn
    have he := (mem_Ico.mp hn).1
    exact ((Nat.le_succ _).trans hk).trans (he.trans (hlo i n (hpos.trans_le he)))
  · intro i n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact (hhi i n (hpos.trans_le hl)).trans_lt
      ((Nat.mul_le_mul_left C (hu.le.trans hN)).trans_lt hT')


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitDilate {L : ℕ} (v n : ℕ) (c : ℤ) (a : Fin L → ℤ) : ℂ :=
  lowDigitSignedMarkerAt v (c.natAbs*n) n c a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDilate_pos {L : ℕ} (v n c : ℕ) (a : Fin L → ℤ) :
    lowDigitDilate v n (c:ℤ) a = lowDigitMarker v (c*n) a := by
  simp only [lowDigitDilate, lowDigitSignedMarkerAt, Int.natAbs_natCast,
    Int.natCast_nonneg, not_lt.mpr, ite_false]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDilate_neg {L : ℕ} (v n : ℕ) {c : ℕ} (hc : 0 < c) (a : Fin L → ℤ) :
    lowDigitDilate v n (-(c:ℤ)) a = (starRingEnd ℂ) (lowDigitMarker v (c*n) a) := by
  have hc' : -(c:ℤ) < 0 := by omega
  rw [lowDigitDilate, lowDigitSignedMarkerAt, ite_eq_left hc', Int.natAbs_neg,
    Int.natAbs_natCast]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitDilateHarmonic {ι : Type*} [Fintype ι] {L v : ℕ}
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ)
    (hcn : ∀ i, c i ≠ 0) (hs : ∃ t, ∑ i with d i = t, c i ≠ 0)
    (ha : a ≠ 0) (hv : Fintype.card ι * (L+2) < v) :
    ∃ z, Tendsto (fun N => ∑ n ∈ range N, (n:ℂ)⁻¹ * ∏ i,
      lowDigitDilate v (d i+n) (c i) a) atTop (𝓝 z) := by
  let C := (∑ i, (c i).natAbs * (d i+1)) + 1
  let X (i : ι) (n : ℕ) := (c i).natAbs * (d i+n)
  refine lowDigitHarmonicConverges (C:=C) c d a X ?_ ?_ ?_ (Nat.succ_pos _) hcn hs ha hv
  · intro i n m hnm
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hnm _)
  · intro i n _
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (hcn i)))
  · intro i n hn
    have hc : (c i).natAbs * (d i+1) ≤ C :=
      (Finset.single_le_sum (f:=fun i => (c i).natAbs * (d i+1))
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_succ _)
    refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
    rw [Nat.mul_assoc, Nat.add_mul, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPair {L : ℕ} (v n c c' : ℕ) (a : Fin L → ℤ) (b : Bool) : ℂ :=
  let z := lowDigitMarker v (c*n) a * (starRingEnd ℂ) (lowDigitMarker v (c'*n) a)
  if b then (starRingEnd ℂ) z else z

                                                                          
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPairHarmonic {ι : Type*} [Fintype ι] [Nonempty ι] {L v c c' : ℕ}
    (d : ι → ℕ) (a : Fin L → ℤ) (b : ι → Bool) (hc : 0 < c) (hc' : 0 < c')
    (hne : c ≠ c') (hd : Function.Injective d)
    (ha : a ≠ 0) (hv : 2*Fintype.card ι * (L+2) < v) :
    ∃ z, Tendsto (fun N => ∑ n ∈ range N, (n:ℂ)⁻¹ * ∏ i,
      lowDigitPair v (d i+n) c c' a (b i)) atTop (𝓝 z) := by
  classical
  let e : ι ⊕ ι → ℤ := Sum.elim (fun i => if b i then -(c:ℤ) else c)
    (fun i => if b i then (c':ℤ) else -(c':ℤ))
  let D : ι ⊕ ι → ℕ := Sum.elim d d
  have he : ∀ i, e i ≠ 0 := by
    rintro (i|i) <;> cases hi : b i <;> simp [e,hi] <;> omega
  have hs : ∃ t, ∑ i with D i = t, e i ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨d i, ?_⟩
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [D, Sum.elim_inl, Sum.elim_inr, hd.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    cases hi : b i <;> simp [e,hi] <;> omega
  have hv' : Fintype.card (ι ⊕ ι) * (L+2) < v := by
    rwa [Fintype.card_sum, ← two_mul]
  have hp : ∀ n : ℕ, (∏ i, lowDigitPair v (d i+n) c c' a (b i)) =
      ∏ i, lowDigitDilate v (D i+n) (e i) a := by
    intro n
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hi : b i <;> simp [e,D,hi,lowDigitPair,lowDigitDilate_pos,
      lowDigitDilate_neg _ _ hc,lowDigitDilate_neg _ _ hc',map_mul]
  simp_rw [hp]
  exact lowDigitDilateHarmonic e D a he hs ha hv'


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRootExists {X v : ℕ} (hX : 0 < X) (hv : v ≠ 0) :
    ∃ T : ℕ, 1 ≤ T ∧ T^v ≤ X ∧ X < (T+1)^v := by
  let P (t : ℕ) := t^v ≤ X
  let T := Nat.findGreatest P X
  have hP : P 1 := by simpa [P] using (show 1 ≤ X from hX)
  have h1 : 1 ≤ X := hX
  refine ⟨T, Nat.le_findGreatest h1 hP, Nat.findGreatest_spec h1 hP, ?_⟩
  by_contra! h
  exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self T)
    ((Nat.le_self_pow hv _).trans h) h

                                                                         
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitFrozenHarmonic {ι : Type*} [Fintype ι] {L v : ℕ}
    (c : ι → ℤ) (d : ι → ℕ) (a : Fin L → ℤ) (h N : ℕ → ℕ)
    (hhX : ∀ X, X ≤ h X)
    (hcn : ∀ i, c i ≠ 0) (hs : ∃ t, ∑ i with d i = t, c i ≠ 0)
    (ha : a ≠ 0) (hv : Fintype.card ι * (L+2) < v) :
    Tendsto (fun X => ∑ n ∈ Ico (h X) (N X), (n:ℂ)⁻¹ * ∏ i,
      lowDigitSignedMarkerAt v X (d i+n) (c i) a) atTop (𝓝 0) := by
  obtain ⟨A,hd,hc,hh⟩ := lowDigitCutoff c d a
  have hv' : v ≠ 0 := by omega
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (A^(v+1)),
    eventually_ge_atTop (B^v)] with X hX hAX hBX
  rw [dist_eq_norm, sub_zero]
  obtain ⟨T,hT,hTX,hXT⟩ := lowDigitRootExists hX hv'
  have hT' : 0 < T := hT
  have hpos : 0 < h X := hX.trans_le (hhX X)
  refine (lowDigitHarmonicRange c d a (N X) (h X) v (fun _ _ => X)
    (fun _ => monotone_const) (fun _ _ _ => hAX) (fun _ _ _ => hXT) hT hpos
    hd hc hcn hs ha hh).trans_lt ?_
  have hBT := Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_left hv').mp (hBX.trans_lt hXT))
  have hue : (1:ℝ) / T < ε := by
    have hu := hB.trans_le (show (B:ℝ) ≤ T by exact_mod_cast hBT)
    rw [div_lt_iff₀ hε] at hu
    rwa [div_lt_iff₀ (by positivity : 0 < (T:ℝ)), mul_comm]
  apply lt_of_le_of_lt _ hue
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
  exact_mod_cast (Nat.pow_le_pow_right hT' hv).trans (hTX.trans (hhX X))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPairAt {L : ℕ} (v X n c c' : ℕ) (a : Fin L → ℤ)
    (b : Bool) : ℂ :=
  let z := lowDigitMarkerAt v X (c*n) a * (starRingEnd ℂ) (lowDigitMarkerAt v X (c'*n) a)
  if b then (starRingEnd ℂ) z else z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSignedMarkerAt_pos {L : ℕ} (v X n c : ℕ) (a : Fin L → ℤ) :
    lowDigitSignedMarkerAt v X n (c:ℤ) a = lowDigitMarkerAt v X (c*n) a := by
  simp only [lowDigitSignedMarkerAt, Int.natAbs_natCast, Int.natCast_nonneg, not_lt.mpr, ite_false]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSignedMarkerAt_neg {L : ℕ} (v X n : ℕ) {c : ℕ} (hc : 0 < c)
    (a : Fin L → ℤ) :
    lowDigitSignedMarkerAt v X n (-(c:ℤ)) a =
      (starRingEnd ℂ) (lowDigitMarkerAt v X (c*n) a) := by
  have hc' : -(c:ℤ) < 0 := by omega
  rw [lowDigitSignedMarkerAt, ite_eq_left hc', Int.natAbs_neg, Int.natAbs_natCast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPairFrozenHarmonic {ι : Type*} [Fintype ι] [Nonempty ι] {L v c c' : ℕ}
    (d : ι → ℕ) (a : Fin L → ℤ) (b : ι → Bool) (hc : 0 < c) (hc' : 0 < c')
    (hne : c ≠ c') (hd : Function.Injective d)
    (ha : a ≠ 0) (hv : 2*Fintype.card ι * (L+2) < v)
    (h N : ℕ → ℕ) (hhX : ∀ X, X ≤ h X) :
    Tendsto (fun X => ∑ n ∈ Ico (h X) (N X), (n:ℂ)⁻¹ * ∏ i,
      lowDigitPairAt v X (d i+n) c c' a (b i)) atTop (𝓝 0) := by
  classical
  let e : ι ⊕ ι → ℤ := Sum.elim (fun i => if b i then -(c:ℤ) else c)
    (fun i => if b i then (c':ℤ) else -(c':ℤ))
  let D : ι ⊕ ι → ℕ := Sum.elim d d
  have he : ∀ i, e i ≠ 0 := by
    rintro (i|i) <;> cases hi : b i <;> simp [e,hi] <;> omega
  have hs : ∃ t, ∑ i with D i = t, e i ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨d i, ?_⟩
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [D, Sum.elim_inl, Sum.elim_inr, hd.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    cases hi : b i <;> simp [e,hi] <;> omega
  have hv' : Fintype.card (ι ⊕ ι) * (L+2) < v := by
    rwa [Fintype.card_sum, ← two_mul]
  have hp : ∀ X n : ℕ, (∏ i, lowDigitPairAt v X (d i+n) c c' a (b i)) =
      ∏ i, lowDigitSignedMarkerAt v X (D i+n) (e i) a := by
    intro X n
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hi : b i <;> simp [e,D,hi,lowDigitPairAt,lowDigitSignedMarkerAt_pos,
      lowDigitSignedMarkerAt_neg _ _ _ hc,lowDigitSignedMarkerAt_neg _ _ _ hc',map_mul]
  simp_rw [hp]
  exact lowDigitFrozenHarmonic e D a h N hhX he hs ha hv'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPairHarmonicMean {ι : Type*} [Fintype ι] [Nonempty ι] {L v c c' : ℕ}
    (d : ι → ℕ) (a : Fin L → ℤ) (b : ι → Bool) (hc : 0 < c) (hc' : 0 < c')
    (hne : c ≠ c') (hd : Function.Injective d)
    (ha : a ≠ 0) (hv : 2*Fintype.card ι * (L+2) < v)
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) :
    Tendsto (fun N => (D N : ℂ)⁻¹ * ∑ n ∈ range N, (n:ℂ)⁻¹ * ∏ i,
      lowDigitPair v (d i+n) c c' a (b i)) atTop (𝓝 0) := by
  obtain ⟨z,hz⟩ := lowDigitPairHarmonic d a b hc hc' hne hd ha hv
  have hw : Tendsto (fun N => (D N : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp hD.inv_tendsto_atTop
  simpa only [zero_mul] using hw.mul hz

end
section
open Finset Filter Topology
                                 

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitHarm (A B : ℕ) : ℝ :=
  ∑ n ∈ Ico A B, (n:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitWeightAB (A B n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ / lowDigitHarm A B

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitAvg (A B : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico A B, (lowDigitWeightAB A B n : ℂ) * f n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitRAvg (A B : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ico A B, lowDigitWeightAB A B n * f n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitRaw (A B : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico A B, (n:ℂ)⁻¹ * f n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitLong (A B : ℕ → ℕ) : Prop :=
  Tendsto (fun X => lowDigitHarm (A X) (B X)) atTop atTop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitBound (A B : ℕ → ℕ) (f : ℕ → ℕ → ℂ) (C : ℝ) : Prop :=
  ∀ c : ℕ, 0 < c → ∀ᶠ X in atTop, ∀ n ∈ Ico (A X) (c * B X), ‖f X n‖ ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitStable (A B : ℕ → ℕ) (y : ℕ → ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → Tendsto (fun X =>
    lowDigitRAvg (A X) (B X) (fun n => ‖y X (p*n) - y X n‖)) atTop (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitPairNullAlong (l : Filter ℕ) (A B : ℕ → ℕ) (z : ℕ → ℕ → ℂ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Tendsto (fun X =>
    lowDigitAvg (A X) (B X) (fun n => z X (p*n) * (starRingEnd ℂ) (z X (q*n))))
      l (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitPairNull (A B : ℕ → ℕ) (z : ℕ → ℕ → ℂ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Tendsto (fun X =>
    lowDigitAvg (A X) (B X) (fun n => z X (p*n) * (starRingEnd ℂ) (z X (q*n))))
      atTop (𝓝 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitHarm_nonneg (A B : ℕ) : 0 ≤ lowDigitHarm A B :=
  Finset.sum_nonneg fun _ _ => by positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeightAB_nonneg (A B n : ℕ) : 0 ≤ lowDigitWeightAB A B n :=
  div_nonneg (by positivity) (lowDigitHarm_nonneg A B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitLong.pos {A B : ℕ → ℕ} (h : lowDigitLong A B) :
    ∀ᶠ X in atTop, 0 < lowDigitHarm (A X) (B X) := h.eventually (eventually_gt_atTop 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitLong.le {A B : ℕ → ℕ} (h : lowDigitLong A B) :
    ∀ᶠ X in atTop, A X ≤ B X := by
  filter_upwards [h.pos] with X hX
  by_contra! hlt
  simp [lowDigitHarm, Ico_eq_empty_of_le hlt.le] at hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeightAB_sum {A B : ℕ} (h : 0 < lowDigitHarm A B) :
    ∑ n ∈ Ico A B, lowDigitWeightAB A B n = 1 := by
  unfold lowDigitWeightAB
  rw [← Finset.sum_div]
  exact div_self h.ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_eq (A B : ℕ) (f : ℕ → ℂ) :
    lowDigitAvg A B f = lowDigitRaw A B f / (lowDigitHarm A B : ℂ) := by
  simp only [lowDigitAvg, lowDigitRaw, lowDigitWeightAB, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_natCast, Finset.sum_div, div_mul_eq_mul_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_const {A B : ℕ} (h : 0 < lowDigitHarm A B) (c : ℂ) :
    lowDigitAvg A B (fun _ => c) = c := by
  rw [lowDigitAvg, ← Finset.sum_mul, ← Complex.ofReal_sum, lowDigitWeightAB_sum h]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_sum {ι : Type*} (A B : ℕ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    lowDigitAvg A B (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, lowDigitAvg A B (f i) := by
  simp only [lowDigitAvg, Finset.mul_sum]
  exact Finset.sum_comm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_mul (A B : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    lowDigitAvg A B (fun n => c * f n) = c * lowDigitAvg A B f := by
  simp only [lowDigitAvg, Finset.mul_sum, mul_left_comm c]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_sub (A B : ℕ) (f g : ℕ → ℂ) :
    lowDigitAvg A B (fun n => f n - g n) = lowDigitAvg A B f - lowDigitAvg A B g := by
  simp only [lowDigitAvg, mul_sub, Finset.sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_add (A B : ℕ) (f g : ℕ → ℂ) :
    lowDigitAvg A B (fun n => f n + g n) = lowDigitAvg A B f + lowDigitAvg A B g := by
  simp only [lowDigitAvg, mul_add, Finset.sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_norm (A B : ℕ) (f : ℕ → ℂ) :
    ‖lowDigitAvg A B f‖ ≤ lowDigitRAvg A B (fun n => ‖f n‖) := by
  apply (norm_sum_le _ _).trans
  exact le_of_eq (Finset.sum_congr rfl fun n _ => by
    rw [norm_mul, Complex.norm_of_nonneg (lowDigitWeightAB_nonneg A B n)])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_norm_bound (A B : ℕ) (f : ℕ → ℂ) (C : ℝ) (g : ℕ → ℝ)
    (hf : ∀ n ∈ Ico A B, ‖f n‖ ≤ C * g n) :
    ‖lowDigitAvg A B f‖ ≤ C * lowDigitRAvg A B g := by
  refine (lowDigitAvg_norm _ _ _).trans ?_
  unfold lowDigitRAvg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf n hn) (lowDigitWeightAB_nonneg A B n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_cs {A B : ℕ} (h : 0 < lowDigitHarm A B) (f g : ℕ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n ∈ Ico A B, ‖f n‖ ≤ C * ‖g n‖) :
    ‖lowDigitAvg A B f‖ ≤ C * Real.sqrt (lowDigitRAvg A B (fun n => ‖g n‖ ^ 2)) := by
  refine (lowDigitAvg_norm_bound _ _ _ C (fun n => ‖g n‖) hf).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hC)
  have he := Finset.sum_mul_sq_le_sq_mul_sq (Ico A B)
    (fun n => Real.sqrt (lowDigitWeightAB A B n))
    (fun n => Real.sqrt (lowDigitWeightAB A B n) * ‖g n‖)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (lowDigitWeightAB_nonneg _ _ _),
    lowDigitWeightAB_sum h, one_mul] at he
  exact he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitCov (A B : ℕ) (f g : ℕ → ℂ) : ℂ :=
  lowDigitAvg A B (fun n => f n * (starRingEnd ℂ) (g n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCov_self (A B : ℕ) (f : ℕ → ℂ) :
    (lowDigitCov A B f f).re = lowDigitRAvg A B (fun n => ‖f n‖ ^ 2) := by
  simp only [lowDigitCov, lowDigitAvg, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq, lowDigitRAvg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCov_sum {ι : Type*} (A B : ℕ) (s : Finset ι) (V : ι → ℕ → ℂ) :
    lowDigitRAvg A B (fun n => ‖∑ i ∈ s, V i n‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (lowDigitCov A B (V i) (V j)).re := by
  rw [← lowDigitCov_self A B (fun n => ∑ i ∈ s, V i n)]
  unfold lowDigitCov
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, lowDigitAvg_sum, Complex.re_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitL2BoundAlong {l : Filter ℕ} {ι : Type*} (s : Finset ι) (A B : ℕ → ℕ) (V : ι → ℕ → ℕ → ℂ)
    (D : ι → ℝ)
    (hd : ∀ i ∈ s, ∀ᶠ X in l, (lowDigitCov (A X) (B X) (V i X) (V i X)).re ≤ D i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Tendsto (fun X => lowDigitCov (A X) (B X) (V i X) (V j X)) l (𝓝 0)) :
    ∀ᶠ X in l,
      lowDigitRAvg (A X) (B X) (fun n => ‖∑ i ∈ s, V i X n‖ ^ 2) ≤ (∑ i ∈ s, D i) + 1 := by
  classical
  let R (X : ℕ) (i j : ι) := (lowDigitCov (A X) (B X) (V i X) (V j X)).re
  let T (X : ℕ) (i j : ι) := if i = j then 0 else R X i j
  have ht : Tendsto (fun X => ∑ i ∈ s, ∑ j ∈ s, T X i j) l (𝓝 0) := by
    have hu : ∀ i ∈ s, Tendsto (fun X => ∑ j ∈ s, T X i j) l (𝓝 0) := by
      intro i hi
      have hh : ∀ j ∈ s, Tendsto (fun X => T X i j) l (𝓝 0) := by
        intro j hj
        by_cases hij : i = j
        · simp only [T,hij,ite_true]
          exact tendsto_const_nhds
        · simpa only [T,ite_eq_right hij,R,Function.comp_def,Complex.zero_re] using
            (Complex.continuous_re.tendsto 0).comp (ho i hi j hj hij)
      simpa using (tendsto_finsetSum (a:=fun _ => (0:ℝ)) s hh)
    simpa using (tendsto_finsetSum (a:=fun _ => (0:ℝ)) s hu)
  filter_upwards [(Finset.eventually_all s).mpr hd, ht.eventually (gt_mem_nhds zero_lt_one)]
    with X hXd hXt
  rw [lowDigitCov_sum (A X) (B X) s (fun i => V i X)]
  refine le_trans ?_ (add_le_add (le_refl _) (le_of_lt hXt))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  change (∑ j ∈ s, R X i j) ≤ D i + ∑ j ∈ s, T X i j
  trans ∑ j ∈ s, ((if i = j then D i else 0) + T X i j)
  · apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simpa [T,R] using hXd i hi
    · simp [T,hij]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitL2Bound {ι : Type*} (s : Finset ι) (A B : ℕ → ℕ) (V : ι → ℕ → ℕ → ℂ)
    (D : ι → ℝ)
    (hd : ∀ i ∈ s, ∀ᶠ X in atTop, (lowDigitCov (A X) (B X) (V i X) (V i X)).re ≤ D i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Tendsto (fun X => lowDigitCov (A X) (B X) (V i X) (V j X)) atTop (𝓝 0)) :
    ∀ᶠ X in atTop,
      lowDigitRAvg (A X) (B X) (fun n => ‖∑ i ∈ s, V i X n‖ ^ 2) ≤ (∑ i ∈ s, D i) + 1 := by
  exact lowDigitL2BoundAlong (l:=atTop) s A B V D hd ho


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitDiv (p n : ℕ) : ℂ := if p ∣ n then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRaw_dilate (A B p : ℕ) (hp : 0 < p) (f : ℕ → ℂ) :
    lowDigitRaw (A*p) (B*p) (fun n => lowDigitDiv p n * f n) =
      (p:ℂ)⁻¹ * lowDigitRaw A B (fun n => f (p*n)) := by
  by_cases hab : A ≤ B
  · have hs : ∀ M : ℕ, (∑ n ∈ range (M*p), (n:ℂ)⁻¹ * (lowDigitDiv p n * f n)) =
        (p:ℂ)⁻¹ * ∑ n ∈ range M, (n:ℂ)⁻¹ * f (p*n) := by
      intro M
      simp only [lowDigitDiv, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      rw [lowDigitSumMultiples hp M (fun n => (n:ℂ)⁻¹ * f n), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Nat.cast_mul, mul_inv_rev, mul_assoc, Nat.mul_comm]
    unfold lowDigitRaw
    rw [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right p hab), hs, hs,
      Finset.sum_Ico_eq_sub _ hab, mul_sub]
  · have hba := le_of_not_ge hab
    simp [lowDigitRaw, Ico_eq_empty_of_le hba, Ico_eq_empty_of_le (Nat.mul_le_mul_right p hba)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRaw_endpoint (A p : ℕ) (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n ∈ Ico A (A*p), ‖f n‖ ≤ C) :
    ‖lowDigitRaw A (A*p) f‖ ≤ (p:ℝ) * C := by
  by_cases ha : A = 0
  · subst A
    simpa [lowDigitRaw] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hC
  have ha' := Nat.pos_of_ne_zero ha
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ ((A:ℝ)⁻¹ * C) ?_).trans ?_
  · intro n hn
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul ?_ (hf n hn) (norm_nonneg _) (by positivity)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp hn).1)
  · rw [nsmul_eq_mul, Nat.card_Ico]
    have he : (((A*p - A:ℕ):ℝ)) ≤ A*p := by exact_mod_cast Nat.sub_le (A*p) A
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (A:ℝ)⁻¹ * C)).trans ?_
    exact le_of_eq (by field_simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRaw_error {A B p : ℕ} (hab : A ≤ B) (hp : 0 < p)
    (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n ∈ Ico A (p*B), ‖f n‖ ≤ C) :
    ‖lowDigitRaw A B (fun n => lowDigitDiv p n * f n) -
      (p:ℂ)⁻¹ * lowDigitRaw A B (fun n => f (p*n))‖ ≤ 2*p*C := by
  let g (n : ℕ) := lowDigitDiv p n * f n
  have hfg : ∀ n ∈ Ico A (p*B), ‖g n‖ ≤ C := by
    intro n hn
    by_cases h : p ∣ n
    · simpa [g,lowDigitDiv,h] using hf n hn
    · simpa [g,lowDigitDiv,h] using hC
  have ha : A ≤ A*p := Nat.le_mul_of_pos_right _ hp
  have hb : B ≤ B*p := Nat.le_mul_of_pos_right _ hp
  have hap := Nat.mul_le_mul_right p hab
  rw [← lowDigitRaw_dilate _ _ _ hp]
  change ‖lowDigitRaw A B g - lowDigitRaw (A*p) (B*p) g‖ ≤ _
  have he : lowDigitRaw A B g - lowDigitRaw (A*p) (B*p) g =
      lowDigitRaw A (A*p) g - lowDigitRaw B (B*p) g := by
    unfold lowDigitRaw
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_Ico_eq_sub _ hap,
      Finset.sum_Ico_eq_sub _ ha, Finset.sum_Ico_eq_sub _ hb]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hA := lowDigitRaw_endpoint A p g hC (fun n hn => hfg n
    (mem_Ico.mpr ⟨(mem_Ico.mp hn).1, ((mem_Ico.mp hn).2.trans_le hap).trans_eq
      (Nat.mul_comm B p)⟩))
  have hB := lowDigitRaw_endpoint B p g hC (fun n hn => hfg n
    (mem_Ico.mpr ⟨hab.trans (mem_Ico.mp hn).1, (mem_Ico.mp hn).2.trans_eq
      (Nat.mul_comm B p)⟩))
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_dilate {A B : ℕ → ℕ} (h : lowDigitLong A B) {p : ℕ} (hp : 0 < p)
    (f : ℕ → ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : lowDigitBound A B f C) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => lowDigitDiv p n * f X n) -
      (p:ℂ)⁻¹ * lowDigitAvg (A X) (B X) (fun n => f X (p*n))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun X => (2*p*C) / lowDigitHarm (A X) (B X)) atTop (𝓝 0) :=
    h.const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [h.le, hf p hp] with X hab hX
  rw [lowDigitAvg_eq, lowDigitAvg_eq, ← mul_div_assoc, ← sub_div, norm_div,
    Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]
  exact div_le_div_of_nonneg_right (lowDigitRaw_error hab hp _ hC hX)
    (lowDigitHarm_nonneg _ _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_divisor {A B : ℕ → ℕ} (h : lowDigitLong A B) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (lowDigitDiv p)) atTop (𝓝 (p:ℂ)⁻¹) := by
  have ht := lowDigitAvg_dilate h hp (fun _ _ => (1:ℂ)) zero_le_one
    (fun _ _ => Eventually.of_forall fun _ _ _ => norm_one.le)
  have ht' := ht.add (tendsto_const_nhds (x:=(p:ℂ)⁻¹))
  rw [zero_add] at ht'
  apply ht'.congr'
  filter_upwards [h.pos] with X hX
  simp only [lowDigitAvg_const hX, mul_one, sub_add_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitCentered (p n : ℕ) : ℂ := lowDigitDiv p n - (p:ℂ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCentered_cov {A B : ℕ → ℕ} (h : lowDigitLong A B)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    Tendsto (fun X => lowDigitCov (A X) (B X) (lowDigitCentered p) (lowDigitCentered q))
      atTop (𝓝 0) := by
  have he : ∀ n : ℕ, lowDigitCentered p n * (starRingEnd ℂ) (lowDigitCentered q n) =
      lowDigitDiv (p*q) n - (q:ℂ)⁻¹ * lowDigitDiv p n - (p:ℂ)⁻¹ * lowDigitDiv q n +
        (p:ℂ)⁻¹ * (q:ℂ)⁻¹ := by
    intro n
    have hdiv : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [lowDigitCentered, lowDigitDiv, hdiv, map_sub, map_inv₀, map_natCast, apply_ite,
      map_one, map_zero]
    by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [h₁,h₂] <;> ring
  have hu := (((lowDigitAvg_divisor h (Nat.mul_pos hp hq)).sub
    ((lowDigitAvg_divisor h hp).const_mul (q:ℂ)⁻¹)).sub
    ((lowDigitAvg_divisor h hq).const_mul (p:ℂ)⁻¹)).add
    (tendsto_const_nhds (x:=(p:ℂ)⁻¹ * (q:ℂ)⁻¹))
  rw [Nat.cast_mul, mul_inv_rev, sub_self, zero_sub, neg_add_cancel] at hu
  apply hu.congr'
  filter_upwards [h.pos] with X hX
  simp only [lowDigitCov, he, lowDigitAvg_add, lowDigitAvg_sub, lowDigitAvg_mul,
    lowDigitAvg_const hX]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCentered_diag {A B : ℕ → ℕ} (h : lowDigitLong A B)
    {p : ℕ} (hp : 0 < p) :
    ∀ᶠ X in atTop,
      (lowDigitCov (A X) (B X) (lowDigitCentered p) (lowDigitCentered p)).re ≤ 2*(p:ℝ)⁻¹ := by
  have he : ∀ n : ℕ, lowDigitCentered p n * (starRingEnd ℂ) (lowDigitCentered p n) =
      (1-2*(p:ℂ)⁻¹) * lowDigitDiv p n + ((p:ℂ)⁻¹)^2 := by
    intro n
    simp only [lowDigitCentered, lowDigitDiv, map_sub, map_inv₀, map_natCast, apply_ite,
      map_one, map_zero]
    split_ifs <;> ring
  have hu := ((lowDigitAvg_divisor h hp).const_mul (1-2*(p:ℂ)⁻¹)).add
    (tendsto_const_nhds (x:=((p:ℂ)⁻¹)^2))
  have hr := (Complex.continuous_re.tendsto _).comp hu
  have heq : ((1-2*(p:ℂ)⁻¹) * (p:ℂ)⁻¹ + ((p:ℂ)⁻¹)^2).re =
      (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 := by
    rw [show (1-2*(p:ℂ)⁻¹) * (p:ℂ)⁻¹ + ((p:ℂ)⁻¹)^2 =
      (((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2:ℝ):ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [heq] at hr
  have hlt : (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 < 2*(p:ℝ)⁻¹ := by
    nlinarith [show 0 < (p:ℝ)⁻¹ by positivity]
  filter_upwards [h.pos, hr.eventually (gt_mem_nhds hlt)] with X hX huX
  simp only [lowDigitCov, he, lowDigitAvg_add, lowDigitAvg_mul, lowDigitAvg_const hX]
  exact le_of_lt huX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCentered_sum {A B : ℕ → ℕ} (h : lowDigitLong A B) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∀ᶠ X in atTop,
      lowDigitRAvg (A X) (B X) (fun n => ‖∑ p ∈ s, lowDigitCentered p n‖ ^ 2) ≤
        2*(∑ p ∈ s, (p:ℝ)⁻¹) + 1 := by
  rw [Finset.mul_sum]
  exact lowDigitL2Bound s A B (fun p _ => lowDigitCentered p) _
    (fun p hp => lowDigitCentered_diag h (hs p hp).pos)
    (fun p hp q hq hne => lowDigitCentered_cov h (hs p hp).pos (hs q hq).pos
      ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBound.base {A B : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {C : ℝ} (h : lowDigitBound A B f C) :
    ∀ᶠ X in atTop, ∀ n ∈ Ico (A X) (B X), ‖f X n‖ ≤ C := by
  simpa only [one_mul] using h 1 Nat.one_pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBound.dilate {A B : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {C : ℝ}
    (h : lowDigitBound A B f C) {p : ℕ} (hp : 0 < p) :
    ∀ᶠ X in atTop, ∀ n ∈ Ico (A X) (B X), ‖f X (p*n)‖ ≤ C := by
  filter_upwards [h p hp] with X hX
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  exact hX _ (mem_Ico.mpr ⟨hl.trans (Nat.le_mul_of_pos_left _ hp),
    Nat.mul_lt_mul_of_pos_left hu hp⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBound.mul {A B : ℕ → ℕ} {f g : ℕ → ℕ → ℂ} {C D : ℝ}
    (hf : lowDigitBound A B f C) (hg : lowDigitBound A B g D) (hc : 0 ≤ C) :
    lowDigitBound A B (fun X n => f X n * g X n) (C*D) := by
  intro p hp
  filter_upwards [hf p hp,hg p hp] with X hfX hgX
  intro n hn
  rw [norm_mul]
  exact mul_le_mul (hfX n hn) (hgX n hn) (norm_nonneg _) hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPair_sumAlong {l : Filter ℕ} (hl : l ≤ atTop) {A B : ℕ → ℕ} (h : lowDigitLong A B) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (z : ℕ → ℕ → ℂ) {Z : ℝ} (hz : lowDigitBound A B z Z)
    (hpair : lowDigitPairNullAlong l A B z) :
    ∀ᶠ X in l,
      lowDigitRAvg (A X) (B X) (fun n => ‖∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)‖ ^ 2) ≤
        Z^2 * (∑ p ∈ s, (p:ℝ)⁻¹) + 1 := by
  let V (p X n : ℕ) := (p:ℂ)⁻¹ * z X (p*n)
  rw [Finset.mul_sum]
  refine lowDigitL2BoundAlong (l:=l) s A B V _ ?_ ?_
  · intro p hp
    have hp' := (hs p hp).pos
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp')
    filter_upwards [h.pos.filter_mono hl, (hz.dilate hp').filter_mono hl] with X hX hzX
    rw [lowDigitCov_self, lowDigitRAvg]
    trans ∑ n ∈ Ico (A X) (B X), lowDigitWeightAB (A X) (B X) n * (Z^2 * (p:ℝ)⁻¹)
    · apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (lowDigitWeightAB_nonneg _ _ _)
      dsimp [V]
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, mul_comm]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hzX n hn) _) ?_
        (by positivity) (sq_nonneg _)
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h1)
    · rw [← Finset.sum_mul, lowDigitWeightAB_sum hX, one_mul]
  · intro p hp q hq hne
    have ht := (hpair p q (hs p hp) (hs q hq) hne).const_mul ((p:ℂ)⁻¹ * (q:ℂ)⁻¹)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with X
    rw [← lowDigitAvg_mul]
    unfold lowDigitCov
    congr 1
    funext n
    simp only [V, map_mul, map_inv₀, map_natCast]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPair_sum {A B : ℕ → ℕ} (h : lowDigitLong A B) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (z : ℕ → ℕ → ℂ) {Z : ℝ} (hz : lowDigitBound A B z Z)
    (hpair : lowDigitPairNull A B z) :
    ∀ᶠ X in atTop,
      lowDigitRAvg (A X) (B X) (fun n => ‖∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)‖ ^ 2) ≤
        Z^2 * (∑ p ∈ s, (p:ℝ)⁻¹) + 1 := by
  exact lowDigitPair_sumAlong (l:=atTop) le_rfl h s hs z hz hpair


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_single {A B : ℕ → ℕ} (h : lowDigitLong A B) {p : ℕ} (hp : p.Prime)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z) (hs : lowDigitStable A B y) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => lowDigitDiv p n * (y X n * z X n)) -
      lowDigitAvg (A X) (B X) (fun n => y X n * ((p:ℂ)⁻¹ * z X (p*n)))) atTop (𝓝 0) := by
  have ht := lowDigitAvg_dilate h hp.pos _ (mul_nonneg hY hZ) (hy.mul hz hY)
  have hc : Tendsto (fun X => lowDigitAvg (A X) (B X)
      (fun n => (y X (p*n) - y X n) * z X (p*n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl := (hs p hp).const_mul Z
    rw [mul_zero] at hl
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
    filter_upwards [hz.dilate hp.pos] with X hzX
    apply lowDigitAvg_norm_bound
    intro n hn
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hzX n hn) (norm_nonneg _)
  have he := ht.add (hc.const_mul (p:ℂ)⁻¹)
  rw [mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards with X
  simp_rw [sub_mul, lowDigitAvg_sub, mul_sub]
  rw [show (fun n => y X n * ((p:ℂ)⁻¹ * z X (p*n))) =
      fun n => (p:ℂ)⁻¹ * (y X n * z X (p*n)) by funext n; ring, lowDigitAvg_mul]
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_primes {A B : ℕ → ℕ} (h : lowDigitLong A B) (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z) (hs : lowDigitStable A B y) :
    Tendsto (fun X =>
      ((∑ p ∈ s, (p:ℝ)⁻¹ : ℝ):ℂ) * lowDigitAvg (A X) (B X) (fun n => y X n * z X n) +
      lowDigitAvg (A X) (B X) (fun n => (∑ p ∈ s, lowDigitCentered p n) * (y X n * z X n)) -
      lowDigitAvg (A X) (B X) (fun n => y X n * ∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)))
      atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (a:=fun _ => (0:ℂ)) s
    (fun p hps => lowDigitAvg_single h (hp p hps) y z hY hZ hy hz hs)
  rw [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards with X
  simp only [lowDigitCentered, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.sum_sub_distrib, sub_mul, lowDigitAvg_sub, Finset.mul_sum, lowDigitAvg_sum]
  rw [lowDigitAvg_mul _ _ (∑ p ∈ s, (p:ℂ)⁻¹)]
  rw [show (fun n => (∑ p ∈ s, lowDigitDiv p n) * (y X n * z X n)) =
      (fun n => ∑ p ∈ s, lowDigitDiv p n * (y X n * z X n)) by
      funext n; rw [Finset.sum_mul], lowDigitAvg_sum]
  abel


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPrimeMass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPrimeMass_large (p₀ : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p₀ < p) ∧ C < lowDigitPrimeMass s := by
  let f : ℕ → ℝ := {p | Nat.Prime p}.indicator (fun n => 1 / (n:ℝ))
  have hf : 0 ≤ f := by
    intro n
    by_cases hn : Nat.Prime n <;> simp [f, hn]
  have he : ∃ t : Finset ℕ, C + lowDigitPrimeMass (range (p₀+1)) < ∑ p ∈ t, f p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le hf h)
  obtain ⟨t,ht⟩ := he
  let u := t.filter Nat.Prime
  let s := u.filter (fun p => p₀ < p)
  refine ⟨s, fun p hp => ?_, ?_⟩
  · obtain ⟨hpu,hpg⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hpu).2,hpg⟩
  have hu : ∑ p ∈ t, f p = ∑ p ∈ u, (p:ℝ)⁻¹ := by
    dsimp [u]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p <;> simp [f,hp]
  rw [hu, ← Finset.sum_filter_add_sum_filter_not u (fun p => p₀ < p)] at ht
  have hsub : u.filter (fun p => ¬ p₀ < p) ⊆ range (p₀+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hp).2))
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) hsub
    (fun p _ _ => by positivity)
  unfold lowDigitPrimeMass at ht ⊢
  exact lt_of_not_ge (fun hh => ht.not_ge (add_le_add hh hle))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAbsorb (R Y Z K ε : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hε : 0 < ε) (hR : 1 + ((1+2*Y*Z+Y*K)/ε)^2 < R) :
    1 + Y*Z*Real.sqrt (2*R+1) + Y*(K * Real.sqrt R) < R*ε := by
  have hR1 : 1 ≤ R := by linarith [sq_nonneg ((1+2*Y*Z+Y*K)/ε)]
  have hR0 : 0 < R := by linarith
  have hu : Real.sqrt (2*R+1) ≤ 2*Real.sqrt R := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hR0.le]
    linarith
  have hs : 1 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by simpa using hR1)
  have he : (1+2*Y*Z+Y*K)/ε < Real.sqrt R := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hv := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp he)
    (Real.sqrt_pos.mpr hR0)
  rw [mul_right_comm (Real.sqrt R) ε, ← sq, Real.sq_sqrt hR0.le] at hv
  linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg hY hZ)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChart (R : ℝ) (hR : 0 ≤ R) (a b c : ℂ) :
    R * ‖a‖ ≤ ‖(R:ℂ)*a+b-c‖ + ‖b‖ + ‖c‖ := by
  have he : (R:ℂ)*a = ((R:ℂ)*a+b-c)-b+c := by abel
  conv_lhs => rw [← Complex.norm_of_nonneg hR, ← norm_mul]
  calc
    ‖(R:ℂ)*a‖ = ‖((R:ℂ)*a+b-c)-b+c‖ := congrArg (‖·‖) he
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))


                                                                           
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitInsertionAuxAlong {l : Filter ℕ} (hl : l ≤ atTop) {A B : ℕ → ℕ} (h : lowDigitLong A B) (p₀ : ℕ)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z) (hs : lowDigitStable A B y)
    (K : ℝ)
    (hk : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p₀ < p) → 1 ≤ lowDigitPrimeMass s →
      ∀ᶠ X in l, ‖lowDigitAvg (A X) (B X)
        (fun n => y X n * ∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n))‖ ≤
        Y * (K * Real.sqrt (lowDigitPrimeMass s))) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * z X n)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨s,hp,hR⟩ := lowDigitPrimeMass_large p₀ (1 + ((1+2*Y*Z+Y*K)/ε)^2)
  let R := lowDigitPrimeMass s
  have hR1 : 1 ≤ R := (le_add_of_nonneg_right (sq_nonneg _)).trans hR.le
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hsp : ∀ p ∈ s, p.Prime := fun p hps => (hp p hps).1
  have he := (lowDigitAvg_primes h s hsp y z hY hZ hy hz hs).norm
  rw [norm_zero] at he
  filter_upwards [h.pos.filter_mono hl, hy.base.filter_mono hl, hz.base.filter_mono hl,
    (lowDigitCentered_sum h s hsp).filter_mono hl, hk s hp hR1,
    (he.eventually (gt_mem_nhds zero_lt_one)).filter_mono hl] with X hX hyX hzX hcX hkX heX
  rw [dist_eq_norm, sub_zero]
  let a := lowDigitAvg (A X) (B X) (fun n => y X n * z X n)
  let g (n : ℕ) := ∑ p ∈ s, lowDigitCentered p n
  let b := lowDigitAvg (A X) (B X) (fun n => g n * (y X n * z X n))
  let c := lowDigitAvg (A X) (B X) (fun n => y X n * ∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n))
  have hb : ‖b‖ ≤ Y*Z*Real.sqrt (2*R+1) := by
    refine (lowDigitAvg_cs hX (fun n => g n * (y X n * z X n)) g (mul_nonneg hY hZ) ?_).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcX) (mul_nonneg hY hZ))
    intro n hn
    rw [norm_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hyX n hn) (hzX n hn)
      (norm_nonneg _) hY) (norm_nonneg _)
  have he' : ‖(R:ℂ)*a+b-c‖ < 1 := heX
  exact lt_of_mul_lt_mul_left ((lowDigitChart R hR0.le a b c).trans_lt
    ((add_le_add (add_le_add he'.le hb) hkX).trans_lt
      (lowDigitAbsorb R Y Z K ε hY hZ hε hR))) hR0.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitInsertionAux {A B : ℕ → ℕ} (h : lowDigitLong A B) (p₀ : ℕ)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z) (hs : lowDigitStable A B y)
    (K : ℝ)
    (hk : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p₀ < p) → 1 ≤ lowDigitPrimeMass s →
      ∀ᶠ X in atTop, ‖lowDigitAvg (A X) (B X)
        (fun n => y X n * ∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n))‖ ≤
        Y * (K * Real.sqrt (lowDigitPrimeMass s))) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * z X n)) atTop (𝓝 0) := by
  exact lowDigitInsertionAuxAlong (l:=atTop) le_rfl h p₀ y z hY hZ hy hz hs K hk


                                                                     
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitInsertionAlong {l : Filter ℕ} (hl : l ≤ atTop) {A B : ℕ → ℕ} (h : lowDigitLong A B) (p₀ : ℕ)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z) (hs : lowDigitStable A B y)
    (hk : ∃ K : ℝ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p₀ < p) →
      ∀ᶠ X in l, lowDigitRAvg (A X) (B X)
        (fun n => ‖∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)‖) ≤ K) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * z X n)) l (𝓝 0) := by
  obtain ⟨K,hK⟩ := hk
  apply lowDigitInsertionAuxAlong hl h p₀ y z hY hZ hy hz hs |K|
  intro s hp hR
  filter_upwards [hK s hp, hy.base.filter_mono hl] with X hKX hyX
  have hr : 1 ≤ Real.sqrt (lowDigitPrimeMass s) := Real.le_sqrt_of_sq_le (by simpa using hR)
  refine (lowDigitAvg_norm_bound _ _ _ Y (fun n => ‖∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)‖)
    ?_).trans (mul_le_mul_of_nonneg_left (hKX.trans
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hr))) hY)
  intro n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hyX n hn) (norm_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitInsertion {A B : ℕ → ℕ} (h : lowDigitLong A B) (p₀ : ℕ)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z) (hs : lowDigitStable A B y)
    (hk : ∃ K : ℝ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p₀ < p) →
      ∀ᶠ X in atTop, lowDigitRAvg (A X) (B X)
        (fun n => ‖∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)‖) ≤ K) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * z X n)) atTop (𝓝 0) := by
  exact lowDigitInsertionAlong (l:=atTop) le_rfl h p₀ y z hY hZ hy hz hs hk

                                                                     
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitKataiAlong {l : Filter ℕ} (hl : l ≤ atTop) {A B : ℕ → ℕ} (h : lowDigitLong A B)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z)
    (hs : lowDigitStable A B y) (hpair : lowDigitPairNullAlong l A B z) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * z X n)) l (𝓝 0) := by
  apply lowDigitInsertionAuxAlong hl h 0 y z hY hZ hy hz hs (Real.sqrt (Z^2+1))
  intro s hp hR
  have hsp : ∀ p ∈ s, p.Prime := fun p hps => (hp p hps).1
  filter_upwards [h.pos.filter_mono hl, hy.base.filter_mono hl, lowDigitPair_sumAlong hl h s hsp z hz hpair] with X hX hyX hpairX
  rw [← Real.sqrt_mul (by positivity)]
  have he : Z^2 * lowDigitPrimeMass s + 1 ≤ (Z^2+1) * lowDigitPrimeMass s := by linarith
  refine (lowDigitAvg_cs hX _ (fun n => ∑ p ∈ s, (p:ℂ)⁻¹ * z X (p*n)) hY ?_).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hpairX.trans he)) hY)
  intro n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hyX n hn) (norm_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitKatai {A B : ℕ → ℕ} (h : lowDigitLong A B)
    (y z : ℕ → ℕ → ℂ) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : lowDigitBound A B y Y) (hz : lowDigitBound A B z Z)
    (hs : lowDigitStable A B y) (hpair : lowDigitPairNull A B z) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * z X n)) atTop (𝓝 0) := by
  exact lowDigitKataiAlong (l:=atTop) le_rfl h y z hY hZ hy hz hs hpair

end
                                                                     
                                                                             
open Finset Filter Topology

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBinAt_mul {v X n c : ℕ} (hc : 0 < c) (hX : c^(v+1) ≤ X) :
    lowDigitBinAt v X (c*n) = lowDigitBinAt v X n := by
  by_cases hn : n = 0
  · simp [hn]
  ext p
  simp only [lowDigitBinAt, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,hL,hU⟩
    have hcp : c < p := by
      by_contra! h
      exact hU.not_ge ((Nat.pow_le_pow_left h _).trans hX)
    exact ⟨⟨hp, (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt hc hcp),hn⟩,hL,hU⟩
  · rintro ⟨⟨hp,hd,_⟩,hL,hU⟩
    exact ⟨⟨hp,dvd_mul_of_dvd_right hd _,mul_ne_zero hc.ne' hn⟩,hL,hU⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_shared {v X n c L : ℕ} (a : Fin L → ℤ)
    (hc : 0 < c) (hX : c^(v+1) ≤ X) :
    lowDigitMarkerAt v X (c*n) a =
      ∑ p ∈ lowDigitBinAt v X n, lowDigitChar (lowDigitPhase n p a)^c := by
  simp_rw [lowDigitMarkerAt, lowDigitBinAt_mul hc hX, lowDigitPhase_mul, lowDigitChar_nat_mul]

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitShort (B : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∀ᶠ X in atTop, c * B X ≤ X^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_bound {v L : ℕ} {B : ℕ → ℕ} (hB : lowDigitShort B)
    (a : Fin L → ℤ) :
    lowDigitBound id B (fun X n => lowDigitMarkerAt v X n a) (2*((v:ℝ)+1)) := by
  intro c _
  filter_upwards [hB c] with X hc
  intro n hn
  exact lowDigitMarkerAt_norm v X n a ((mem_Ico.mp hn).2.le.trans hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_shared_family {v L : ℕ} {B : ℕ → ℕ} (hB : lowDigitShort B)
    (a : Fin L → ℤ) (V : ℕ → ℕ → ℝ) (s : Finset ℕ) (hs : ∀ c ∈ s, 0 < c) :
    ∀ᶠ X in atTop, ∀ n ∈ Ico X (B X),
      ∃ t : Finset ℕ, ∃ w : ℕ → ℂ, t.card ≤ 2*(v+1) ∧ (∀ j ∈ t, ‖w j‖ ≤ 1) ∧
        ∀ c ∈ s, lowDigitMarkerAt v X (c*n) a * (V X (c*n) : ℂ) =
          (∑ j ∈ t, w j ^ c) * (V X (c*n) : ℂ) := by
  have hall : ∀ᶠ X in atTop, ∀ c ∈ s, c^(v+1) ≤ X :=
    (Finset.eventually_all s).mpr (fun c _ => eventually_ge_atTop _)
  filter_upwards [hall, hB 1] with X hX hu
  rw [one_mul] at hu
  intro n hn
  refine ⟨lowDigitBinAt v X n, fun p => lowDigitChar (lowDigitPhase n p a),
    lowDigitBinAt_card _ _ _ ((mem_Ico.mp hn).2.le.trans hu),
    fun _ _ => (lowDigitChar_norm _).le, fun c hc => ?_⟩
  rw [lowDigitMarkerAt_shared a (hs c hc) (hX c hc)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_zero_of_raw {A B : ℕ → ℕ} (h : lowDigitLong A B)
    (f : ℕ → ℕ → ℂ) {z : ℂ}
    (hf : Tendsto (fun X => lowDigitRaw (A X) (B X) (f X)) atTop (𝓝 z)) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (f X)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := hf.norm.div_atTop h
  apply ht.congr'
  filter_upwards with X
  rw [lowDigitAvg_eq, norm_div, Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_pair {v L : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*(L+2) < v) :
    lowDigitPairNull id B (fun X n => lowDigitMarkerAt v X n a) := by
  intro p q hp hq hne
  have ht := lowDigitPairFrozenHarmonic (v:=v) (fun _ : Unit => 0) a (fun _ => false)
    hp.pos hq.pos hne (fun i j _ => Subsingleton.elim _ _) ha
    (by simpa using hv) id B (fun _ => le_rfl)
  apply lowDigitAvg_zero_of_raw h _ (z:=0)
  simpa only [lowDigitRaw, id_eq, lowDigitPairAt, Bool.false_eq_true, ite_false,
    zero_add, Fintype.prod_unique] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_cancel {v L : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hB : lowDigitShort B) (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*(L+2) < v)
    (y : ℕ → ℕ → ℂ) {Y : ℝ} (hY : 0 ≤ Y) (hy : lowDigitBound id B y Y)
    (hs : lowDigitStable id B y) :
    Tendsto (fun X => lowDigitAvg X (B X) (fun n => y X n * lowDigitMarkerAt v X n a))
      atTop (𝓝 0) := by
  exact lowDigitKatai h y _ hY (by positivity : 0 ≤ 2*((v:ℝ)+1)) hy
    (lowDigitMarkerAt_bound hB a) hs (lowDigitMarkerAt_pair h a ha hv)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_zero_of_converges {A B : ℕ → ℕ} (h : lowDigitLong A B)
    (f : ℕ → ℂ) {z : ℂ}
    (hf : Tendsto (fun N => ∑ n ∈ range N, (n:ℂ)⁻¹ * f n) atTop (𝓝 z)) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) f) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hf.norm.bddAbove_range
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := h.const_div_atTop (C+C)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [h.le] with X hX
  rw [lowDigitAvg_eq, norm_div, Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _),
    lowDigitRaw, Finset.sum_Ico_eq_sub _ hX]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (hC ⟨B X,rfl⟩) (hC ⟨A X,rfl⟩))) (lowDigitHarm_nonneg _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_pair {v L : ℕ} {A B : ℕ → ℕ} (h : lowDigitLong A B)
    (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*(L+2) < v) :
    lowDigitPairNull A B (fun _ n => lowDigitMarker v n a) := by
  intro p q hp hq hne
  obtain ⟨z,hz⟩ := lowDigitPairHarmonic (v:=v) (fun _ : Unit => 0) a (fun _ => false)
    hp.pos hq.pos hne (fun i j _ => Subsingleton.elim _ _) ha (by simpa using hv)
  apply lowDigitAvg_zero_of_converges h _ (z:=z)
  simpa only [lowDigitPair, Bool.false_eq_true, ite_false, zero_add, Fintype.prod_unique] using hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_cancel {v L : ℕ} {A B : ℕ → ℕ} (h : lowDigitLong A B)
    (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*(L+2) < v)
    (y : ℕ → ℕ → ℂ) {Y : ℝ} (hY : 0 ≤ Y) (hy : lowDigitBound A B y Y)
    (hs : lowDigitStable A B y) :
    Tendsto (fun X => lowDigitAvg (A X) (B X) (fun n => y X n * lowDigitMarker v n a))
      atTop (𝓝 0) := by
  exact lowDigitKatai h y _ hY (Nat.cast_nonneg v) hy
    (fun _ _ => Eventually.of_forall fun _ n _ => lowDigitMarker_norm v n a) hs
    (lowDigitMarker_pair h a ha hv)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitSmoothAt (u X n : ℕ) : ℂ :=
  if ∀ p ∈ n.primeFactors, p^u ≤ X then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSmoothAt_bound (u : ℕ) (A B : ℕ → ℕ) :
    lowDigitBound A B (lowDigitSmoothAt u) 1 := by
  intro c _
  exact Eventually.of_forall fun X n _ => by unfold lowDigitSmoothAt; split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSmoothAt_mul {u X p : ℕ} (hp : p.Prime) (hX : p^u ≤ X) (n : ℕ) :
    lowDigitSmoothAt u X (p*n) = lowDigitSmoothAt u X n := by
  by_cases hn : n = 0
  · simp [hn]
  have he : (∀ q ∈ (p*n).primeFactors, q^u ≤ X) ↔ ∀ q ∈ n.primeFactors, q^u ≤ X := by
    rw [Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors]
    constructor
    · exact fun h q hq => h q (mem_union_right _ hq)
    · intro h q hq
      rcases mem_union.mp hq with hq|hq
      · rwa [mem_singleton.mp hq]
      · exact h q hq
  simp only [lowDigitSmoothAt,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSmoothAt_stable (u : ℕ) (A B : ℕ → ℕ) :
    lowDigitStable A B (lowDigitSmoothAt u) := by
  intro p hp
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [eventually_ge_atTop (p^u)] with X hX
  simp [lowDigitRAvg, lowDigitSmoothAt_mul hp hX]

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSmoothAt_cancel {v L : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hB : lowDigitShort B) (a : Fin L → ℤ) (ha : a ≠ 0) (hv : 2*(L+2) < v) (u : ℕ) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => lowDigitSmoothAt u X n * lowDigitMarkerAt v X n a)) atTop (𝓝 0) :=
  lowDigitMarkerAt_cancel h hB a ha hv _ zero_le_one
    (lowDigitSmoothAt_bound u id B) (lowDigitSmoothAt_stable u id B)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitSignedUniform {ι : Type*} [Fintype ι] {L v : ℕ}
    (c : ι → ℤ) (a : Fin L → ℤ) (hcn : ∀ i, c i ≠ 0)
    (ha : a ≠ 0) (hv : Fintype.card ι * (L+2) < v)
    {B H : ℕ → ℕ} (h : lowDigitLong id B) (hH : ∀ᶠ X in atTop, H X ^ (v+1) ≤ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ d : ι → ℕ, (∀ i, d i ≤ H X) →
      (∃ t, ∑ i with d i = t, c i ≠ 0) →
      ‖lowDigitAvg X (B X) (fun n => ∏ i, lowDigitSignedMarkerAt v X (d i+n) (c i) a)‖ ≤ ε := by
  obtain ⟨A,_,hc,hh⟩ := lowDigitCutoff c (fun _ => 0) a
  have hv' : v ≠ 0 := by omega
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/ε)
  have hmass : ∀ᶠ X in atTop, 1 ≤ lowDigitHarm X (B X) := h.eventually (eventually_ge_atTop 1)
  filter_upwards [hH, hmass, eventually_gt_atTop 0, eventually_ge_atTop (A^(v+1)),
    eventually_ge_atTop (Q^v)] with X hHX hm hX hAX hQX
  intro d hd hs
  obtain ⟨T,hT,hTX,hXT⟩ := lowDigitRootExists hX hv'
  have hT' : 0 < T := hT
  let R := max A (H X)
  have hrX : R^(v+1) ≤ X := by
    rcases max_choice A (H X) with he|he
    · simpa only [R,he] using hAX
    · simpa only [R,he] using hHX
  have hAR : (A:ℤ) ≤ R := by exact_mod_cast (le_max_left A (H X))
  rw [lowDigitAvg_eq, norm_div, Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]
  refine (div_le_self (norm_nonneg _) hm).trans ?_
  refine (lowDigitHarmonicRange c d a (B X) X v (fun _ _ => X)
    (fun _ => monotone_const) (fun _ _ _ => hrX) (fun _ _ _ => hXT) hT hX
    (fun i => (hd i).trans (le_max_right _ _)) (hc.trans hAR) hcn hs ha
    (fun j => (hh j).trans hAR)).trans ?_
  have hQT := Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_left hv').mp (hQX.trans_lt hXT))
  have hue : (1:ℝ) / T < ε := by
    have hu := hQ.trans_le (show (Q:ℝ) ≤ T by exact_mod_cast hQT)
    rw [div_lt_iff₀ hε] at hu
    rwa [div_lt_iff₀ (by positivity : 0 < (T:ℝ)), mul_comm]
  apply le_trans _ hue.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
  exact_mod_cast (Nat.pow_le_pow_right hT' hv).trans hTX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPairUniform (ι : Type*) [Fintype ι] [Nonempty ι] {L v c c' : ℕ}
    (a : Fin L → ℤ) (hc : 0 < c) (hc' : 0 < c') (hne : c ≠ c')
    (ha : a ≠ 0) (hv : 2*Fintype.card ι * (L+2) < v)
    {B H : ℕ → ℕ} (h : lowDigitLong id B) (hH : ∀ᶠ X in atTop, H X ^ (v+1) ≤ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ b : ι → Bool, ∀ d : ι → ℕ, (∀ i, d i ≤ H X) →
      Function.Injective d →
      ‖lowDigitAvg X (B X) (fun n => ∏ i, lowDigitPairAt v X (d i+n) c c' a (b i))‖ ≤ ε := by
  classical
  rw [Filter.eventually_all]
  intro b
  let e : ι ⊕ ι → ℤ := Sum.elim (fun i => if b i then -(c:ℤ) else c)
    (fun i => if b i then (c':ℤ) else -(c':ℤ))
  have he : ∀ i, e i ≠ 0 := by
    rintro (i|i) <;> cases hi : b i <;> simp [e,hi] <;> omega
  have hv' : Fintype.card (ι ⊕ ι) * (L+2) < v := by
    rwa [Fintype.card_sum, ← two_mul]
  filter_upwards [lowDigitSignedUniform e a he ha hv' h hH hε] with X hX
  intro d hdX hd
  let D : ι ⊕ ι → ℕ := Sum.elim d d
  have hD : ∀ i, D i ≤ H X := by rintro (i|i) <;> exact hdX i
  have hs : ∃ t, ∑ i with D i = t, e i ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨d i, ?_⟩
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [D, Sum.elim_inl, Sum.elim_inr, hd.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    cases hi : b i <;> simp [e,hi] <;> omega
  have hp : ∀ n : ℕ, (∏ i, lowDigitPairAt v X (d i+n) c c' a (b i)) =
      ∏ i, lowDigitSignedMarkerAt v X (D i+n) (e i) a := by
    intro n
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hi : b i <;> simp [e,D,hi,lowDigitPairAt,lowDigitSignedMarkerAt_pos,
      lowDigitSignedMarkerAt_neg _ _ _ hc,lowDigitSignedMarkerAt_neg _ _ _ hc',map_mul]
  simp_rw [hp]
  exact hX D hD hs


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPartCoeff (b e : Bool) : ℂ :=
  if b then (if e then -1 else 1) / (2 * Complex.I) else 1 / 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPartCoeff_norm (b e : Bool) :
    ‖lowDigitPartCoeff b e‖ = 1/2 := by
  cases b <;> cases e <;> simp [lowDigitPartCoeff,Complex.norm_I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPart_fourier (b : Bool) (z : ℂ) :
    (lowDigitPart b z : ℂ) = ∑ e : Bool,
      lowDigitPartCoeff b e * (if e then (starRingEnd ℂ) z else z) := by
  cases b <;> simp only [lowDigitPart, lowDigitPartCoeff, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, Complex.im_eq_sub_conj, Complex.re_eq_add_conj] <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitAvg_real (A B : ℕ) (f : ℕ → ℝ) :
    (lowDigitRAvg A B f : ℂ) = lowDigitAvg A B (fun n => (f n:ℂ)) := by
  simp only [lowDigitRAvg, lowDigitAvg, Complex.ofReal_sum, Complex.ofReal_mul]

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPart_moment {ι : Type*} [Fintype ι] (A B : ℕ)
    (b : ι → Bool) (z : ι → ℕ → ℂ) {ε : ℝ}
    (hu : ∀ e : ι → Bool, ‖lowDigitAvg A B (fun n => ∏ i,
      if e i then (starRingEnd ℂ) (z i n) else z i n)‖ ≤ ε) :
    |lowDigitRAvg A B (fun n => ∏ i, lowDigitPart (b i) (z i n))| ≤ ε := by
  classical
  let F (e : ι → Bool) (n : ℕ) := ∏ i,
    if e i then (starRingEnd ℂ) (z i n) else z i n
  let C (e : ι → Bool) := ∏ i, lowDigitPartCoeff (b i) (e i)
  have he : ∀ n : ℕ, ((∏ i, lowDigitPart (b i) (z i n) : ℝ):ℂ) =
      ∑ e : ι → Bool, C e * F e n := by
    intro n
    simp_rw [Complex.ofReal_prod, lowDigitPart_fourier]
    rw [Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool))
      (fun i e => lowDigitPartCoeff (b i) e *
        (if e then (starRingEnd ℂ) (z i n) else z i n))]
    have hpi : Fintype.piFinset (fun _ : ι => (univ : Finset Bool)) = univ := by
      ext e
      simp [Fintype.mem_piFinset]
    simp_rw [hpi, Finset.prod_mul_distrib]
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, lowDigitAvg_real]
  simp_rw [he, lowDigitAvg_sum, lowDigitAvg_mul]
  apply (norm_sum_le _ _).trans
  trans ∑ _e : ι → Bool, (1/2:ℝ)^(Fintype.card ι) * ε
  · apply Finset.sum_le_sum
    intro e _
    rw [norm_mul]
    have hc : ‖C e‖ = (1/2:ℝ)^(Fintype.card ι) := by
      simp only [C, norm_prod, lowDigitPartCoeff_norm, Finset.prod_const, Finset.card_univ]
    rw [hc]
    exact mul_le_mul_of_nonneg_left (hu e) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPairUniformReal (ι : Type*) [Fintype ι] [Nonempty ι] {L v c c' : ℕ}
    (a : Fin L → ℤ) (hc : 0 < c) (hc' : 0 < c') (hne : c ≠ c')
    (ha : a ≠ 0) (hv : 2*Fintype.card ι * (L+2) < v)
    {B H : ℕ → ℕ} (h : lowDigitLong id B) (hH : ∀ᶠ X in atTop, H X ^ (v+1) ≤ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ b : ι → Bool, ∀ d : ι → ℕ, (∀ i, d i ≤ H X) →
      Function.Injective d →
      |lowDigitRAvg X (B X) (fun n => ∏ i, lowDigitPart (b i)
        (lowDigitPairAt v X (d i+n) c c' a false))| ≤ ε := by
  filter_upwards [lowDigitPairUniform ι a hc hc' hne ha hv h hH hε] with X hX
  intro b d hh hd
  refine lowDigitPart_moment _ _ b (fun i n => lowDigitPairAt v X (d i+n) c c' a false) ?_
  intro e
  simpa only [lowDigitPairAt, Bool.false_eq_true, ite_false] using hX e d hh hd


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitE (A B : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun := lowDigitRAvg A B
  map_add' f g := by
    simp only [lowDigitRAvg, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [lowDigitRAvg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm c]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitE_pos (A B : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    0 ≤ lowDigitE A B f := by
  change 0 ≤ lowDigitRAvg A B f
  exact Finset.sum_nonneg fun n _ => mul_nonneg (lowDigitWeightAB_nonneg A B n) (hf n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitE_one {A B : ℕ} (h : 0 < lowDigitHarm A B) :
    lowDigitE A B (fun _ => 1) = 1 := by
  change lowDigitRAvg A B (fun _ => 1) = 1
  simp only [lowDigitRAvg, mul_one, lowDigitWeightAB_sum h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_bound {A B : ℕ} (h : 0 < lowDigitHarm A B) (f : ℕ → ℝ)
    {C : ℝ} (hf : ∀ n ∈ Ico A B, f n ≤ C) :
    lowDigitRAvg A B f ≤ C := by
  trans ∑ n ∈ Ico A B, lowDigitWeightAB A B n * C
  · exact Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (hf n hn) (lowDigitWeightAB_nonneg _ _ _)
  · rw [← Finset.sum_mul, lowDigitWeightAB_sum h, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_step {A B : ℕ} (ha : 0 < A) (hab : A ≤ B) (f : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n ∈ Icc A B, |f n| ≤ C) :
    |lowDigitRAvg A B f - lowDigitRAvg A B (fun n => f (n+1))| ≤ 2*C / lowDigitHarm A B := by
  let w := lowDigitWeightAB A B
  have hw : ∀ n, 0 ≤ w n := lowDigitWeightAB_nonneg A B
  have hstep : ∀ n ∈ Ico A B, w (n+1) ≤ w n := by
    intro n hn
    have hn0 := ha.trans_le (mem_Ico.mp hn).1
    exact div_le_div_of_nonneg_right
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ n)) (lowDigitHarm_nonneg A B)
  have he : lowDigitRAvg A B (fun n => f (n+1)) - lowDigitRAvg A B f =
      (w B * f B - w A * f A) + ∑ n ∈ Ico A B, (w n - w (n+1)) * f (n+1) := by
    rw [← Finset.sum_Ico_sub (fun n => w n * f n) hab, ← Finset.sum_add_distrib,
      lowDigitRAvg, lowDigitRAvg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [w]
    ring
  have hew : ∑ n ∈ Ico A B, (w n - w (n+1)) = w A - w B := by
    rw [← neg_sub, ← Finset.sum_Ico_sub w hab, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  rw [abs_sub_comm, he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  have hu : ∑ n ∈ Ico A B, |(w n - w (n+1)) * f (n+1)| ≤ (w A - w B) * C := by
    rw [← hew, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    have hpos := sub_nonneg.mpr (hstep n hn)
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hf _ (mem_Icc.mpr
      ⟨(mem_Ico.mp hn).1.trans (Nat.le_succ _), (mem_Ico.mp hn).2⟩)) hpos
  rw [abs_mul, abs_mul, abs_of_nonneg (hw A), abs_of_nonneg (hw B)]
  have heA := mul_le_mul_of_nonneg_left (hf A (mem_Icc.mpr ⟨le_rfl,hab⟩)) (hw A)
  have heB := mul_le_mul_of_nonneg_left (hf B (mem_Icc.mpr ⟨hab,le_rfl⟩)) (hw B)
  have hwA : w A ≤ 1 / lowDigitHarm A B := div_le_div_of_nonneg_right
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ A from ha))) (lowDigitHarm_nonneg _ _)
  have he' := mul_le_mul_of_nonneg_right hwA hC
  rw [one_div] at he'
  rw [div_eq_mul_inv]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRAvg_stationary {B : ℕ → ℕ} (h : lowDigitLong id B)
    (f : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k : ℕ, ∀ᶠ X in atTop, ∀ n ∈ Icc X (B X+k), |f X n| ≤ C) (k : ℕ) :
    Tendsto (fun X => lowDigitRAvg X (B X) (f X) -
      lowDigitRAvg X (B X) (fun n => f X (n+k))) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : Tendsto (fun X => lowDigitRAvg X (B X) (fun n => f X (n+k)) -
        lowDigitRAvg X (B X) (fun n => f X (n+(k+1)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (h.const_div_atTop (2*C))
      filter_upwards [h.le,hf k,eventually_gt_atTop 0] with X hX hfX hpos
      rw [Real.norm_eq_abs]
      have he := lowDigitRAvg_step hpos hX (fun n => f X (n+k)) hC (fun n hn =>
        hfX (n+k) (mem_Icc.mpr ⟨le_trans (mem_Icc.mp hn).1 (Nat.le_add_right _ _),
          Nat.add_le_add_right (mem_Icc.mp hn).2 k⟩))
      simpa only [id_eq, add_assoc, add_comm 1 k] using he
    have hu := ih.add ht
    simpa only [zero_add, sub_add_sub_cancel] using hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitShort.add {B : ℕ → ℕ} (hB : lowDigitShort B) (h : lowDigitLong id B)
    (k c : ℕ) : ∀ᶠ X in atTop, c * (B X + k) ≤ X^2 := by
  filter_upwards [h.le, hB (c*2), eventually_ge_atTop k] with X hX hB' hk
  apply le_trans _ hB'
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change X ≤ B X at hX
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPair_part_bound {v L : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hB : lowDigitShort B) (a : Fin L → ℤ) (p q : ℕ) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ n ∈ Icc X (B X+k), ∀ b : Bool,
      |lowDigitPart b (lowDigitPairAt v X n p q a false)| ≤ (2*((v:ℝ)+1))^2 := by
  filter_upwards [hB.add h k p, hB.add h k q] with X hp hq
  intro n hn b
  let z := lowDigitPairAt v X n p q a false
  have he : |lowDigitPart b z| ≤ ‖z‖ := by
    cases b
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  apply he.trans
  simp only [z, lowDigitPairAt, Bool.false_eq_true, ite_false, norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul (lowDigitMarkerAt_norm v X _ a
    ((Nat.mul_le_mul_left p (mem_Icc.mp hn).2).trans hp)) (lowDigitMarkerAt_norm v X _ a
    ((Nat.mul_le_mul_left q (mem_Icc.mp hn).2).trans hq)) (norm_nonneg _) (by positivity)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitE_mono (A B : ℕ) : Monotone (lowDigitE A B) := by
  intro f g h
  change lowDigitRAvg A B f ≤ lowDigitRAvg A B g
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (h n) (lowDigitWeightAB_nonneg A B n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitRealPair {L : ℕ} (v p q : ℕ) (a : Fin L → ℤ) (b : Bool)
    (X n : ℕ) : ℝ := lowDigitPart b (lowDigitPairAt v X n p q a false)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRealPair_bounded (ι : Type*) [Fintype ι] {L : ℕ}
    (v p q : ℕ) (a : Fin L → ℤ) (b : Bool)
    {B : ℕ → ℕ} (h : lowDigitLong id B) (hB : lowDigitShort B) :
    ∀ k : ℕ, 0 < k → ∀ᶠ X in atTop, ∀ d : Finset ι → ℤ,
      (∀ T, d T ∈ Ico (0:ℤ) k) → lowDigitE X (B X)
        (fun n => ∏ T, lowDigitRealPair v p q a b X (n+(d T).toNat)) ≤
          ((2*((v:ℝ)+1))^2)^(Fintype.card (Finset ι)) := by
  intro k _
  filter_upwards [h.pos, lowDigitPair_part_bound (v:=v) h hB a p q k] with X hX hu
  intro d hd
  refine lowDigitRAvg_bound hX _ ?_
  intro n hn
  apply le_trans (le_abs_self _)
  rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro T _
  have htk := (Int.toNat_lt (mem_Ico.mp (hd T)).1).mpr (mem_Ico.mp (hd T)).2
  obtain ⟨hl,hr⟩ := mem_Ico.mp hn
  exact hu _ (mem_Icc.mpr ⟨hl.trans (Nat.le_add_right _ _),
    Nat.add_le_add hr.le htk.le⟩) b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRealPair_distinct (ι : Type*) [Fintype ι] {L v p q : ℕ}
    (a : Fin L → ℤ) (b : Bool) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q)
    (ha : a ≠ 0) (hv : 2*2^Fintype.card ι * (L+2) < v)
    {B : ℕ → ℕ} (h : lowDigitLong id B) :
    ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η → ∀ᶠ X in atTop, ∀ d : Finset ι → ℤ,
      (∀ T, d T ∈ Ico (0:ℤ) k) → Function.Injective d →
      lowDigitE X (B X) (fun n => ∏ T, lowDigitRealPair v p q a b X (n+(d T).toNat)) ≤ η := by
  intro k _ η hη
  have hv' : 2*Fintype.card (Finset ι) * (L+2) < v := by rwa [Fintype.card_finset]
  have hk : ∀ᶠ X : ℕ in atTop, (fun _ => k) X ^ (v+1) ≤ X := eventually_ge_atTop _
  filter_upwards [lowDigitPairUniformReal (Finset ι) a hp hq hne ha hv' h hk hη] with X hX
  intro d hd hi
  have hh : ∀ T, (d T).toNat ≤ k := fun T =>
    ((Int.toNat_lt (mem_Ico.mp (hd T)).1).mpr (mem_Ico.mp (hd T)).2).le
  have hinj : Function.Injective (fun T => (d T).toNat) := by
    intro T U he
    apply hi
    have hu := congrArg (fun n : ℕ => (n:ℤ)) he
    simpa only [Int.toNat_of_nonneg (mem_Ico.mp (hd _)).1] using hu
  apply le_trans (le_abs_self _)
  change |lowDigitRAvg X (B X) (fun n => ∏ T, lowDigitRealPair v p q a b X (n+(d T).toNat))| ≤ η
  simpa only [lowDigitRealPair, Nat.add_comm] using hX (fun _ => b) _ hh hinj


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitRealPair_stationary {L : ℕ}
    (v p q : ℕ) (a : Fin L → ℤ) (b : Bool)
    {B : ℕ → ℕ} (h : lowDigitLong id B) (hB : lowDigitShort B)
    (W : ℕ → ℕ → ℝ) (hw : ∀ᶠ X in atTop, ∀ n, |W X n| ≤ 1) (k : ℕ) :
    Tendsto (fun X => lowDigitRAvg X (B X)
      (fun n => lowDigitRealPair v p q a b X n * W X n) -
      lowDigitRAvg X (B X) (fun n => lowDigitRealPair v p q a b X (n+k) * W X (n+k)))
        atTop (𝓝 0) := by
  refine lowDigitRAvg_stationary h (fun X n => lowDigitRealPair v p q a b X n * W X n)
    (sq_nonneg (2*((v:ℝ)+1))) ?_ k
  intro t
  filter_upwards [hw, lowDigitPair_part_bound (v:=v) h hB a p q t] with X hwX hb
  intro n hn
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hwX n)).trans (hb n hn b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitPair_real_to_complex {v L p q : ℕ} {B : ℕ → ℕ} (a : Fin L → ℤ)
    (W : ℕ → ℕ → ℝ)
    (h : ∀ b : Bool, Tendsto (fun X => lowDigitRAvg X (B X)
      (fun n => lowDigitRealPair v p q a b X n * W X n)) atTop (𝓝 0)) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => lowDigitPairAt v X n p q a false * (W X n:ℂ))) atTop (𝓝 0) := by
  have hr := (Complex.continuous_ofReal.tendsto 0).comp (h false)
  have hi := (Complex.continuous_ofReal.tendsto 0).comp (h true)
  have ht := hr.add (hi.const_mul Complex.I)
  simp only [Complex.ofReal_zero, mul_zero, add_zero, Function.comp_def] at ht
  apply ht.congr'
  filter_upwards with X
  rw [lowDigitAvg_real, lowDigitAvg_real, ← lowDigitAvg_mul, ← lowDigitAvg_add]
  congr 1
  funext n
  let z := lowDigitPairAt v X n p q a false
  change ((z.re * W X n:ℝ):ℂ) + Complex.I * ((z.im * W X n:ℝ):ℂ) = z * (W X n:ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc, ← add_mul, mul_comm Complex.I,
    Complex.re_add_im]

                                                                    
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_structured {v L : ℕ} {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hB : lowDigitShort B) (a : Fin L → ℤ) (y : ℕ → ℕ → ℂ) (V : ℕ → ℕ → ℝ)
    {Y : ℝ} (hY : 0 ≤ Y) (hy : lowDigitBound id B y Y) (hs : lowDigitStable id B y)
    (hV : lowDigitBound id B (fun X n => (V X n : ℂ)) 1)
    (hp : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Tendsto (fun X =>
      lowDigitAvg X (B X) (fun n => lowDigitPairAt v X n p q a false *
        ((V X (p*n) * V X (q*n) : ℝ):ℂ))) atTop (𝓝 0)) :
    Tendsto (fun X => lowDigitAvg X (B X)
      (fun n => y X n * (lowDigitMarkerAt v X n a * (V X n:ℂ)))) atTop (𝓝 0) := by
  refine lowDigitKatai h y _ hY (by positivity : 0 ≤ 2*((v:ℝ)+1) * 1) hy
    ((lowDigitMarkerAt_bound hB a).mul hV (by positivity)) hs ?_
  intro p q hpp hqq hne
  apply (hp p q hpp hqq hne).congr'
  filter_upwards with X
  congr 1
  funext n
  simp only [lowDigitPairAt, Bool.false_eq_true, ite_false, Complex.ofReal_mul,
    map_mul, Complex.conj_ofReal]
  ring
end
