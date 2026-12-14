import Mathlib
import Conjectures.Goldbach.BinaryShiftOrderTail
-- Adapted from quietsmile, BwShiftSingularMoments, revision 596792e25. Namespace changed to avoid a collision.
namespace BWFSM
open Finset Real ErdosStraus.PrimeEstimates.Mertens
noncomputable section
def count (S : Finset ℕ) (F : ℕ → Finset ℕ) (p : ℕ) := (S.filter fun j => p ∈ F j).card
def hot (S : Finset ℕ) (F : ℕ → Finset ℕ) (N k : ℕ) :=
 (S.biUnion F).filter fun p => N < count S F p * k

lemma size (m : ℕ) (hm : 0 < m) : (m.primeFactors.card:ℝ) * log 2 ≤ log m := by
  have h : (2:ℕ)^m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    simpa using prod_le_prod (s:=m.primeFactors) (f:=fun _ => (2:ℕ)) (g:=id)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)))

def fac (z : ℤ) := z.natAbs.primeFactors.filter fun p => 2 < p
set_option maxHeartbeats 1000000 in
lemma hotBound {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (S : Finset ℕ) (hs : S ⊆ Icc 1 n)
    (d : ℤ) (u : ℕ → ℤ) (hu : ∀ j ∈ S, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1)
    (F : ℕ → Finset ℕ) (hf : ∀ j, F j = fac (d + u j * (b:ℤ)^j))
    (A : ℕ) (hA : ∀ j ∈ S, (F j).card ≤ A*n)
    (k : ℕ) (hk : 1 ≤ k) :
    (hot S F (6*b*n) k).card ≤ (A+2*b+2)*k^2 := by
  have hS : S.card ≤ n := by simpa using card_le_card hs
  by_cases h : n ≤ k
  · refine (card_filter_le ..).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ S, A*n := sum_le_sum hA
      _ = S.card * (A*n) := by simp
      _ ≤ k * ((A+2*b+2)*k) := by gcongr <;> omega
      _ = _ := by ring
  let T := (Icc 1 k).biUnion fun i => (b^i-1).primeFactors
  have ht : T.card ≤ k * (b*k) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ Icc 1 k, b*k := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_Icc.mp hi
        have hp : 1 < b^i := one_lt_pow₀ (by omega) (by omega)
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        have hh : (2:ℕ)^(b^i-1).primeFactors.card ≤ ∏ p ∈ (b^i-1).primeFactors, p := by
          simpa using prod_le_prod (s:=(b^i-1).primeFactors) (f:=fun _ => (2:ℕ)) (g:=id)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        refine hh.trans ((Nat.le_of_dvd (by omega : 0 < b^i-1) (Nat.prod_primeFactors_dvd _)).trans ?_)
        rw [pow_mul]
        exact (Nat.sub_le ..).trans ((Nat.pow_le_pow_of_le (by omega : 1 < b) hi'.2).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le k))
      _ = _ := by simp
  have sub : hot S F (6*b*n) k ⊆ range (b+1) ∪ T := by
    intro p hp
    obtain ⟨hp', hc⟩ := mem_filter.mp hp
    by_cases pp : p ≤ b
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    by_contra ht'
    let U := S.filter fun j => p ∈ F j
    let g := fun j => (j / k, u j)
    have inj : Set.InjOn g U := by
      have aux (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (he : g i = g j) (hlt : i < j) : False := by
        obtain ⟨hq,heq⟩ := Prod.mk.inj he
        obtain ⟨his,hif⟩ := mem_filter.mp hi
        obtain ⟨_,hjf⟩ := mem_filter.mp hj
        rw [hf] at hif hjf
        have pi := (mem_filter.mp hif).1
        have pr := Nat.prime_of_mem_primeFactors pi
        have dv := dvd_sub (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (mem_filter.mp hjf).1))
          (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors pi))
        rw [← heq, show d + u i * (b:ℤ)^j - (d + u i * (b:ℤ)^i) =
            u i * (b:ℤ)^i * ((b:ℤ)^(j-i)-1) by
              conv => lhs; lhs; rhs; rhs; rw [← Nat.add_sub_of_le hlt.le, pow_add]
              ring] at dv
        have pd := Nat.prime_iff_prime_int.mp pr
        rcases pd.dvd_or_dvd dv with hx | hx
        · rcases pd.dvd_or_dvd hx with hy | hy
          · have := Nat.le_of_dvd (hu i his).1 (Int.natCast_dvd.mp hy)
            have := (hu i his).2
            omega
          · have := Nat.le_of_dvd (by omega : 0 < b) (Int.natCast_dvd_natCast.mp (pd.dvd_of_dvd_pow hy))
            omega
        have hk' : j-i ≤ k := by
          have h1 := Nat.mod_add_div i k
          have h2 := Nat.mod_add_div j k
          rw [hq] at h1
          have := Nat.mod_lt j (by omega : 0 < k)
          omega
        apply ht'
        refine mem_biUnion.mpr ⟨j-i, mem_Icc.mpr ⟨by omega,hk'⟩, Nat.mem_primeFactors.mpr ⟨pr,?_,?_⟩⟩
        · apply Int.natCast_dvd_natCast.mp
          rw [Int.ofNat_sub (by exact Nat.one_le_pow _ _ (by omega) : 1 ≤ b^(j-i)), Int.natCast_pow, Int.natCast_one]
          exact hx
        · have : 1 < b^(j-i) := one_lt_pow₀ (by omega) (by omega)
          omega
      intro i hi j hj he
      exact le_antisymm (le_of_not_gt (aux j i hj hi he.symm)) (le_of_not_gt (aux i j hi hj he))
    have hcard : U.card ≤ (range (n/k+1) ×ˢ Icc (-(b:ℤ)) b).card := by
      apply card_le_card_of_injOn g _ inj
      intro j hj
      have hj' := (mem_filter.mp hj).1
      have hz := (hu j hj').2
      have hy : |u j| ≤ (b:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast (show (u j).natAbs ≤ b by omega)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (hs hj')).2)), mem_Icc.mpr (abs_le.mp hy)⟩
    rw [card_product,card_range,Int.card_Icc] at hcard
    change 6*b*n < U.card*k at hc
    have hdiv := Nat.div_mul_le_self n k
    have hf' : (n/k+1)*k ≤ 2*n := by rw [add_mul,one_mul]; omega
    have hh : (↑b + 1 - -(↑b:ℤ)).toNat ≤ 3*b := by omega
    have ht2 := Nat.mul_le_mul (show (↑b + 1 - -(↑b:ℤ)).toNat ≤ 3*b from hh) hf'
    nlinarith [Nat.mul_le_mul_right k hcard]
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  rw [card_range]
  nlinarith [Nat.mul_le_mul_left b (show 1 ≤ k^2 by exact Nat.one_le_pow _ _ hk),Nat.zero_le (A*k^2)]
def mass (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)
lemma mpos (P : Finset ℕ) : 0 ≤ mass P := by unfold mass; positivity
lemma mono {P Q : Finset ℕ} (h : P ⊆ Q) : mass P ≤ mass Q :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

set_option maxHeartbeats 600000 in
lemma mbound (B : ℕ) (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
      P.card ≤ B*(2^m)^2 → exp (mass P) ≤ C*(m+1) := by
  obtain ⟨C,hC,hrec⟩ := mertensSecond
  let A := mertensSecondConstant + C/log 2 + 1
  refine ⟨exp A * (log B + 2*log 2), by
    have : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
    have := log_pos this
    positivity, ?_⟩
  intro m P hp hc
  let x := B*(2^m)^2
  have hx' : 2 ≤ x := hB.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hx : (2:ℝ) ≤ x := by exact_mod_cast hx'
  have hxlog : 0 < log x := log_pos (by linarith)
  have hrs := (abs_le.mp (hrec x hx)).2
  rw [Nat.floor_natCast] at hrs
  have hCdiv : C / log x ≤ C / log 2 :=
    div_le_div_of_nonneg_left hC.le (log_pos (by norm_num)) (log_le_log (by norm_num) hx)
  have small : mass (P.filter (fun p => p≤x)) ≤ primeReciprocalSum x := by
    apply mono
    intro p h
    exact mem_primesUpTo.mpr ⟨hp _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have big : mass (P.filter (fun p => ¬p≤x)) ≤ 1 := by
    unfold mass
    calc _ ≤ ∑ _p ∈ P.filter (fun p => ¬p≤x), (1:ℝ)/x := by
             apply sum_le_sum
             intro p h
             have hl : x ≤ p := by have := (mem_filter.mp h).2; omega
             exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hl)
         _ ≤ 1 := by
           simp only [sum_const,nsmul_eq_mul,mul_one_div]
           exact (div_le_one (by linarith)).mpr (by exact_mod_cast (card_filter_le ..).trans hc)
  have hsum : mass P ≤ log (log x) + A := by
    have hsplit := sum_filter_add_sum_filter_not P (fun p => p≤x) (fun p => 1/(p:ℝ))
    unfold mass at *
    dsimp only [A]
    linarith only [hsplit,small,big,hrs,hCdiv]
  apply (exp_le_exp.mpr hsum).trans
  rw [exp_add,exp_log hxlog]
  have hl : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he : log x = log B + 2*(m*log 2) := by
    dsimp [x]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
  rw [he, mul_comm _ (exp A), mul_assoc (exp A)]
  gcongr
  nlinarith [show 0 ≤ (m:ℝ)*log B by positivity]

def cost (S : Finset ℕ) (F : ℕ → Finset ℕ) (a : ℝ) (P : Finset ℕ) :=
  ∑ j ∈ S, exp (a * mass (P ∩ F j))
set_option maxHeartbeats 800000 in
lemma step (S : Finset ℕ) (F : ℕ → Finset ℕ) (a : ℝ) (ha : 0 < a)
    (N k : ℕ) (hk : 0 < k) (Q : Finset ℕ) (hq : Q ⊆ S.biUnion F)
    (hs : hot S F N k ⊆ Q) :
    cost S F a Q - cost S F a (hot S F N k) ≤
      exp ((a+1)*mass Q) * a * (N/k:ℝ) := by
  let P := hot S F N k
  let R := Q \ P
  have diff (j : ℕ) : mass (Q ∩ F j) - mass (P ∩ F j) = mass (R ∩ F j) := by
    rw [show R ∩ F j = (Q ∩ F j) \ (P ∩ F j) by ext; simp [R]; tauto]
    exact (sum_sdiff_eq_sub (inter_subset_inter_right hs)).symm
  have hsum : (∑ j ∈ S, mass (R ∩ F j)) ≤ (N/k:ℝ)*exp (mass Q) := by
    calc
      _ = ∑ p ∈ R, (count S F p:ℝ)*(1/p) := by
        unfold mass count
        simp_rw [show ∀ j, R ∩ F j = R.filter (fun p => p ∈ F j) from fun j => by ext; simp, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ R, (N/k:ℝ)*(1/p) := by
        apply sum_le_sum
        intro p hp
        have hh := mem_sdiff.mp hp
        have h : count S F p * k ≤ N := le_of_not_gt fun h => hh.2 (mem_filter.mpr ⟨hq hh.1,h⟩)
        gcongr
        exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((mono (show R ⊆ Q from sdiff_subset)).trans
          (by linarith [add_one_le_exp (mass Q)])) (by positivity)
  unfold cost
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ S, exp (a*mass Q)*a*mass (R ∩ F j) := by
      apply sum_le_sum
      intro j _
      let x := a*mass (Q ∩ F j)
      let y := a*mass (P ∩ F j)
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
      rw [← exp_add, show x + (y-x) = y by ring] at h
      change exp x - exp y ≤ _
      have hh : x-y = a*mass (R ∩ F j) := by rw [← diff]; unfold x y; ring
      calc
        _ ≤ exp x * (x-y) := by linarith
        _ ≤ _ := by
          rw [hh, mul_assoc]
          exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (mono inter_subset_left) ha.le)) (mul_nonneg ha.le (mpos _))
    _ ≤ _ := by
      rw [← mul_sum,add_mul,one_mul,exp_add]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ exp (a*mass Q)*a)).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
lemma avg (B : ℕ) (hB : 2 ≤ B) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ) (N : ℕ),
      S.card ≤ N → (∀ p ∈ S.biUnion F, Nat.Prime p) →
      (∀ k : ℕ, 1 ≤ k → (hot S F N k).card ≤ B*k^2) →
      (∑ j ∈ S, exp (a * mass (F j))) ≤ K*N := by
  obtain ⟨C,hC,hm⟩ := mbound B hB
  obtain ⟨r,hr⟩ := exists_nat_gt (a+1)
  let w := fun m : ℕ => (m:ℝ)^r * (1/2:ℝ)^m
  have hw : Summable w := summable_pow_mul_geometric_of_norm_lt_one r (by norm_num)
  have hw' (m) : 0 ≤ w m := by unfold w; positivity
  let L := (2*C)^r*a
  have hL : 0 < L := by unfold L; positivity
  have ht : 0 ≤ ∑' m, w m := tsum_nonneg hw'
  refine ⟨1+2*L*(∑' m, w m), by positivity, ?_⟩
  intro S F N hs hp hk
  let P := fun m : ℕ => hot S F N (2^m)
  let f := fun m => cost S F a (P m)
  have sub (m) : P m ⊆ S.biUnion F := filter_subset .. 
  have hstep (m : ℕ) : f (m+1) - f m ≤ 2*L*N*w (m+1) := by
    apply (step S F a ha N (2^m) (by positivity) (P (m+1)) (sub _) (by
      intro p h
      obtain ⟨hx,hy⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hx, hy.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩)).trans
    have hh := hm (m+1) (P (m+1)) (fun p h => hp p (sub _ h)) (hk _ (Nat.one_le_pow _ _ (by decide)))
    have he : exp ((a+1)*mass (P (m+1))) ≤ (2*C*((m:ℝ)+1))^r := by
      apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.le (mpos _))).trans
      rw [exp_nat_mul]
      push_cast at hh
      gcongr
      nlinarith
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ha.le)
      (by positivity : 0 ≤ (N:ℝ)/↑(2^m:ℕ))).trans_eq
    dsimp [L,w]
    push_cast
    rw [mul_pow, pow_succ (1/2:ℝ),div_pow,one_pow]
    field_simp
  have htot := sum_le_sum (s:=range N) (fun m _ => hstep m)
  rw [sum_range_sub,← mul_sum] at htot
  have ht' : (∑ m ∈ range N, w (m+1)) ≤ ∑' m, w m := by
    have h := hw.sum_le_tsum (range (N+1)) (fun i _ => hw' i)
    rw [sum_range_succ'] at h
    linarith [hw' 0]
  have he : P 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p h
    have := (mem_filter.mp h).2
    simp only [pow_zero,mul_one] at this
    exact this.not_ge ((card_filter_le ..).trans hs)
  have hf : f 0 = S.card := by simp [f,cost,he,mass]
  have hN : f N = ∑ j ∈ S, exp (a * mass (F j)) := by
    apply sum_congr rfl
    intro j hj
    have hsub : F j ⊆ P N := by
      intro p h
      have hc : 0 < count S F p := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,h⟩, Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hc)⟩
    rw [inter_eq_right.mpr hsub]
  rw [hf,hN] at htot
  linarith only [htot, mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*L*N),
    show (S.card:ℝ) ≤ N by exact_mod_cast hs]

lemma factor (z : ℤ) (a : ℝ) (ha : 0 < a) :
    (if z = 0 then (0:ℝ) else ∏ p ∈ fac z, (1 + 1/((p:ℝ)-2))) ^ a ≤
    exp (3*a*mass (fac z)) := by
  split
  · rw [zero_rpow ha.ne']; positivity
  have hp (p : ℕ) (h : p ∈ fac z) : (3:ℝ) ≤ p := by
    exact_mod_cast (show 3 ≤ p from (mem_filter.mp h).2)
  have h : (∏ p ∈ fac z, (1 + 1/((p:ℝ)-2))) ≤ exp (3*mass (fac z)) := by
    unfold mass
    rw [mul_sum,exp_sum]
    apply prod_le_prod₀
    · intro p h; have : 0 < (p:ℝ)-2 := by linarith [hp p h]
      positivity
    intro p h
    apply le_trans _ (add_one_le_exp _)
    have := hp p h
    have h1 : 0 < (p:ℝ)-2 := by linarith
    have h2 : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  apply (Real.rpow_le_rpow _ h ha.le).trans_eq
  · rw [← exp_mul]; congr 1; ring
  apply prod_nonneg
  intro p h
  have : 0 < (p:ℝ)-2 := by linarith [hp p h]
  positivity
end
end BWFSM
open BWFSM Finset Real
set_option maxHeartbeats 2000000 in
theorem BWFSM.moments : (by
  classical
  exact let D : ℤ → ℝ := fun d =>
    if d = 0 then 0
    else ∏ l ∈ d.natAbs.primeFactors.filter (fun l => 2 < l), (1 + 1 / ((l : ℝ) - 2))
  (∀ (b : ℕ), 2 ≤ b → ∀ δ a C₀ c₀ : ℝ, 0 < δ → δ ≤ 1 → 0 < a → 1 ≤ C₀ → 0 < c₀ →
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (X : ℝ) (S : Finset ℕ) (d₀ : ℤ) (u : ℕ → ℤ),
      1 ≤ n → 2 ≤ X → c₀ * Real.log X ≤ (n : ℝ) → (n : ℝ) ≤ C₀ * Real.log X →
      S ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ (S.card : ℝ) →
      (∀ j ∈ S, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
      (∀ j ∈ S, |(d₀ : ℝ) + (u j : ℝ) * (b : ℝ) ^ j| ≤ C₀ * X) →
      ((S.card : ℝ)⁻¹) * ∑ j ∈ S, D (d₀ + u j * (b : ℤ) ^ j) ^ a ≤ K) ∧
  (∀ b : ℕ, 2 ≤ b → ∃ K_b : ℝ, 0 < K_b ∧ ∀ (n : ℕ) (u : ℕ → ℤ), 1 ≤ n →
    (∀ j ∈ Finset.Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
    ((((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)).filter
      (fun q => u q.1.1 * (b : ℤ) ^ q.1.1 + u q.1.2 * (b : ℤ) ^ q.1.2 =
        u q.2.1 * (b : ℤ) ^ q.2.1 + u q.2.2 * (b : ℤ) ^ q.2.2)).card : ℝ) ≤ K_b * (n : ℝ) ^ 2)) := by
  classical
  constructor
  · intro b hb δ a C c hδ _ ha hC hc
    have hl : 0 < log 2 := log_pos (by norm_num)
    obtain ⟨A,hA⟩ := exists_nat_gt ((log C + 1/c)/log 2)
    obtain ⟨K,hK,hh⟩ := BWFSM.avg (A+2*b+2) (by omega) (3*a) (by positivity)
    refine ⟨K*(6*b)/δ, by positivity, ?_⟩
    intro n X S d u hn hX hnc _ hs hd hu hx
    let z := fun j => d + u j * (b:ℤ)^j
    let F := fun j => fac (z j)
    have hf (j) (hj : j ∈ S) : (F j).card ≤ A*n := by
      by_cases hz : z j = 0
      · simp [F,fac,hz]
      apply (card_filter_le ..).trans
      have hp : 0 < (z j).natAbs := Int.natAbs_pos.mpr hz
      have he : ((z j).natAbs:ℝ) ≤ C*X := by
        simpa [z] using hx j hj
      have h := (BWFSM.size _ hp).trans (log_le_log (by positivity) he)
      rw [log_mul (by linarith) (by linarith)] at h
      have hi := (div_lt_iff₀ hl).mp hA
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hm := mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg n)
      have h1 : log X ≤ n/c := (le_div_iff₀ hc).mpr (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hn' (log_nonneg hC)
      have h3 : ((z j).natAbs.primeFactors.card:ℝ) ≤ (A:ℝ)*n := by
        apply le_of_mul_le_mul_right _ hl
        rw [add_mul,one_div,inv_mul_eq_div] at hm
        linarith
      exact_mod_cast h3
    have hS : S.card ≤ n := by simpa using card_le_card hs
    have hsum := hh S F (6*b*n) (hS.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (by
        intro p hp
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
        exact Nat.prime_of_mem_primeFactors (mem_filter.mp hj).1)
      (hotBound hb hn S hs d u hu F (fun _ => rfl) A hf)
    have hsc : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hd
    apply (inv_mul_le_iff₀ hsc).mpr
    apply (sum_le_sum (s:=S) (fun j _ => BWFSM.factor (z j) a ha)).trans
    apply hsum.trans
    push_cast
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hδ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ K*(6*b))]
  · intro b hb
    refine ⟨4, by norm_num, ?_⟩
    intro n u hn hu
    let S := Icc 1 n
    let f := fun i => u i * (b:ℤ)^i
    have dvd (i j : ℕ) (h : i < j) : (b:ℤ)^(i+1) ∣ f j :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
    have nd (i : ℕ) (hi : i ∈ S) : ¬ (b:ℤ)^(i+1) ∣ f i := by
      unfold f
      rw [pow_succ, mul_comm (u i), mul_dvd_mul_iff_left (by positivity : (b:ℤ)^i ≠ 0)]
      intro h
      have := Nat.le_of_dvd (hu i hi).1 (Int.natCast_dvd.mp h)
      have := (hu i hi).2
      omega
    have inj {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (he : f i = f j) : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · exact (nd i hi (he.symm ▸ dvd i j h : (b:ℤ)^(i+1) ∣ f i)).elim
      · exact h
      · exact (nd j hj (he ▸ dvd j i h : (b:ℤ)^(j+1) ∣ f j)).elim
    have least (i j k l : ℕ) (hi : i ∈ S) (he : f i + f j = f k + f l)
        (h1 : i < j) (h2 : i < k) (h3 : i < l) : False := by
      apply nd i hi
      have := dvd_sub (dvd_add (dvd i k h2) (dvd i l h3)) (dvd i j h1)
      rwa [← he,add_sub_cancel_right] at this
    let T := S ×ˢ S
    let U := (T ×ˢ T).filter fun q => f q.1.1 + f q.1.2 = f q.2.1 + f q.2.2
    let A := U.filter fun q => q.1.1 = q.1.2
    let B := U.filter fun q => q.2.1 = q.2.2
    let C := T.image fun q => (q,q)
    let E := T.image fun q => (q,q.swap)
    have sub : U ⊆ A ∪ B ∪ C ∪ E := by
      rintro ⟨⟨i,j⟩,k,l⟩ h
      have hm := h
      simp only [U,T,mem_filter,mem_product] at hm
      obtain ⟨⟨⟨hi,hj⟩,hk,hl⟩,he⟩ := hm
      by_cases hij : i = j
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hij⟩)))
      by_cases hkl : k = l
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hkl⟩)))
      have hor : i = k ∨ i = l ∨ j = k ∨ j = l := by
        have h1 := least i j k l hi he
        have h2 := least j i k l hj (by linarith)
        have h3 := least k l i j hk he.symm
        have h4 := least l k i j hl (by linarith)
        have hh1 : ¬ (i < j ∧ i < k ∧ i < l) := fun h => h1 h.1 h.2.1 h.2.2
        have hh2 : ¬ (j < i ∧ j < k ∧ j < l) := fun h => h2 h.1 h.2.1 h.2.2
        have hh3 : ¬ (k < l ∧ k < i ∧ k < j) := fun h => h3 h.1 h.2.1 h.2.2
        have hh4 : ¬ (l < k ∧ l < i ∧ l < j) := fun h => h4 h.1 h.2.1 h.2.2
        omega
      have ht : (i,j) ∈ T := mem_product.mpr ⟨hi,hj⟩
      have hd : i = k ∧ j = l ∨ i = l ∧ j = k := by
        rcases hor with h|h|h|h
        · exact .inl ⟨h,inj hj hl (by rw [h] at he; linarith)⟩
        · exact .inr ⟨h,inj hj hk (by rw [h] at he; linarith)⟩
        · exact .inr ⟨inj hi hl (by rw [h] at he; linarith),h⟩
        · exact .inl ⟨inj hi hk (by rw [h] at he; linarith),h⟩
      rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,ht,rfl⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨_,ht,rfl⟩)
    have ha : A.card ≤ T.card := by
      apply card_le_card_of_injOn (fun q => (q.1.1,q.2.1))
      · intro q h
        simp [A,U,T] at h
        exact mem_product.mpr ⟨h.1.1.1.1,h.1.1.2.1⟩
      rintro ⟨⟨i,j⟩,k,l⟩ h ⟨⟨x,y⟩,z,w⟩ g he
      simp only [A,U,T,mem_coe,mem_filter,mem_product] at h g
      obtain ⟨⟨⟨_,_,hl⟩,h1⟩,rfl⟩ := h
      obtain ⟨⟨⟨_,_,hw⟩,h2⟩,rfl⟩ := g
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [inj hl hw (by linarith)]
    have hb' : B.card ≤ T.card := by
      apply card_le_card_of_injOn (fun q => (q.1.1,q.2.1))
      · intro q h
        simp [B,U,T] at h
        exact mem_product.mpr ⟨h.1.1.1.1,h.1.1.2.1⟩
      rintro ⟨⟨i,j⟩,k,l⟩ h ⟨⟨x,y⟩,z,w⟩ g he
      simp only [B,U,T,mem_coe,mem_filter,mem_product] at h g
      obtain ⟨⟨⟨⟨_,hj⟩,_⟩,h1⟩,rfl⟩ := h
      obtain ⟨⟨⟨⟨_,hy⟩,_⟩,h2⟩,rfl⟩ := g
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [inj hj hy (by linarith)]
    have hc : C.card ≤ T.card := card_image_le
    have hd : E.card ≤ T.card := card_image_le
    have ht : T.card = n^2 := by simp [T,S,pow_two]
    have h : U.card ≤ 4*n^2 := by
      have := card_le_card sub
      have := card_union_le A B
      have := card_union_le (A ∪ B) C
      have := card_union_le (A ∪ B ∪ C) E
      omega
    exact_mod_cast h
