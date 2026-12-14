import Mathlib
namespace JointWheel
def ok (m b k : ℕ) : Bool :=
  decide (Nat.Coprime k m) && (b % 3 == 0 || b*k % 3 == 1)
def count (m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count m b n + (ok m b (n+1)).toNat
def mass (b : ℕ) : ℕ := if b % 3 = 0 then 48 else 24

private theorem basePeriod (b k : ℕ) : ok 210 b (k+210) = ok 210 b k := by
  simp only [ok, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_left, Nat.mul_add]
  have h : (b*k+b*210) % 3 = (b*k) % 3 := by omega
  rw [h]

private theorem periodCount (b n : ℕ) : count 210 b (n+210) = count 210 b n + count 210 b 210 := by
  induction n with
  | zero => simp only [Nat.zero_add, count.eq_1]
  | succ n ih =>
    change count 210 b (n+210) + (ok 210 b ((n+1)+210)).toNat = _
    rw [ih, basePeriod]
    rw [count.eq_2 210 b n]; omega

private theorem blockCount (b n k : ℕ) :
    count 210 b (n + 210*k) = count 210 b n + k * count 210 b 210 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, periodCount, ih, Nat.succ_mul, Nat.add_assoc]

private theorem reduceMode (m b n : ℕ) : count m b n = count m (b % 3) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count, ih, ok, Nat.mod_mod, Nat.mod_mul_mod]

private theorem tableTotals (b : Fin 3) : count 210 b 210 = mass b := by
  revert b; decide +kernel

private theorem baseTable (b : Fin 3) (n : Fin 210) :
    210 * count 210 b n ≤ mass b * n + 420 ∧
    mass b * n ≤ 210 * count 210 b n + 420 := by
  revert b n
  decide +kernel

private theorem baseBounds (b n : ℕ) :
    |(count 210 b n : ℝ) - (mass b : ℝ)/210 * n| ≤ 2 := by
  let br : Fin 3 := ⟨b % 3, Nat.mod_lt _ (by decide)⟩
  let nr : Fin 210 := ⟨n % 210, Nat.mod_lt _ (by decide)⟩
  have hm : mass (b % 3) = mass b := by simp [mass]
  have ht := tableTotals br
  have hs := baseTable br nr
  change count 210 (b % 3) 210 = mass (b % 3) at ht
  change 210 * count 210 (b % 3) (n % 210) ≤ mass (b % 3) * (n % 210) + 420 ∧ _ at hs
  rw [hm] at ht
  have hc := blockCount (b % 3) (n % 210) (n/210)
  rw [Nat.mod_add_div, ht, ← reduceMode] at hc
  have hn := Nat.mod_add_div n 210
  have hr : (n : ℝ) = (n % 210 : ℕ) + 210 * (n/210 : ℕ) := by exact_mod_cast hn.symm
  rw [hc, Nat.cast_add, Nat.cast_mul, hr, abs_le]
  obtain ⟨h1,h2⟩ := hs
  change mass (b % 3) * (n % 210) ≤ 210 * count 210 (b % 3) (n % 210) + 420 at h2
  rw [hm] at h1 h2
  constructor <;> push_cast at * <;> nlinarith [show (mass b : ℝ) * (n % 210 : ℕ) ≤ 210 * (count 210 (b % 3) (n % 210) : ℝ) + 420 by exact_mod_cast h2, show 210 * (count 210 (b % 3) (n % 210) : ℝ) ≤ (mass b : ℝ) * (n % 210 : ℕ) + 420 by exact_mod_cast h1]
private theorem stepCount {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m)
    (h3 : ¬3 ∣ p) (b n : ℕ) :
    count (m*p) b n + count m (b*p) (n/p) = count m b n := by
  have hmod : (b*p) % 3 = 0 ↔ b % 3 = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ((Nat.prime_three.dvd_mul.mp h).resolve_right h3),fun h => dvd_mul_of_dvd_left h _⟩
  induction n with
  | zero => simp [count]
  | succ n ih =>
    by_cases hd : p ∣ n+1
    · have hdiv := Nat.succ_div_of_dvd hd
      have hid : p * (n/p+1) = n+1 := by rw [← hdiv, Nat.mul_div_cancel' hd]
      have hbad : ¬(n+1).Coprime (m*p) := by
        intro h
        exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp h).2.symm hd
      have heq : ok m (b*p) (n/p+1) = ok m b (n+1) := by
        conv_rhs => rw [← hid]
        by_cases hb : b % 3 = 0
        <;> simp [ok, Nat.coprime_mul_iff_left, Nat.mul_assoc, hc, hb, hmod, show decide (p.Coprime m) = true from decide_eq_true hc, Bool.beq_eq_decide_eq]
      rw [hdiv, count.eq_2 (m*p), count.eq_2 m (b*p), count.eq_2 m b, heq]
      have hh : ok (m*p) b (n+1) = false := by simp [ok, hbad, show decide ((n+1).Coprime (m*p)) = false from decide_eq_false hbad]
      rw [hh]; simp only [Bool.toNat_false]
      omega
    · have hgood : (n+1).Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
      have heq : ok (m*p) b (n+1) = ok m b (n+1) := by
        simp [ok,Nat.coprime_mul_iff_right,hgood, show decide ((n+1).Coprime p) = true from decide_eq_true hgood]
      rw [Nat.succ_div_of_not_dvd hd, count.eq_2 (m*p), count.eq_2 m b, heq]
      omega
private noncomputable def rate (d : ℝ) (b : ℕ) : ℝ := if b % 3 = 0 then d else d/2
private def bound (m : ℕ) (d E : ℝ) : Prop :=
  ∀ b n : ℕ, |(count m b n : ℝ) - rate d b * n| ≤ E

private theorem stepBound {m p : ℕ} {d E : ℝ}
    (hp : p.Prime) (hc : p.Coprime m) (h3 : ¬ 3 ∣ p)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hb : bound m d E) :
    bound (m*p) (d*(1-1/p)) (2*E+1) := by
  intro b n
  have hm : (b*p) % 3 = 0 ↔ b % 3 = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => (Nat.prime_three.dvd_mul.mp h).resolve_right h3,fun h => dvd_mul_of_dvd_left h _⟩
  have hr : rate d (b*p) = rate d b := by simp [rate,hm]
  have hn := hb b n
  have hq := hb (b*p) (n/p)
  rw [hr] at hq
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hfloor : (n/p : ℕ) ≤ (n:ℝ)/p := by
    apply (le_div_iff₀ hpR).2
    exact_mod_cast Nat.div_mul_le_self n p
  have hceil : (n:ℝ)/p ≤ (n/p : ℕ)+1 := by
    apply (div_le_iff₀ hpR).2
    exact_mod_cast (Nat.lt_mul_div_succ n hp.pos).le.trans_eq (Nat.mul_comm _ _)
  have hrate : 0 ≤ rate d b ∧ rate d b ≤ 1 := by unfold rate; split <;> constructor <;> linarith
  have hnew : rate (d*(1-1/p)) b = rate d b * (1-1/p) := by unfold rate; split <;> ring
  have hex : (count (m*p) b n : ℝ) + count m (b*p) (n/p) = count m b n := by exact_mod_cast stepCount hp hc h3 b n
  rw [hnew, abs_le]
  rw [abs_le] at hn hq
  have hid : rate d b * (1 - 1/(p:ℝ)) * n = rate d b * n - rate d b * ((n:ℝ)/p) := by ring
  rw [hid]
  have hs := mul_le_mul_of_nonneg_left hfloor hrate.1
  have ht := mul_le_mul_of_nonneg_left hceil hrate.1
  constructor <;> nlinarith
private theorem countCard (m b n : ℕ) :
    ((Finset.Ioc 0 n).filter (fun q => ok m b q = true)).card = count m b n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n)]
    by_cases h : ok m b (n+1) = true
    · simp [Finset.filter_insert, h, count, ih, Order.succ, Nat.succ_eq_add_one]
    · simp [Finset.filter_insert, h, Bool.eq_false_iff.mpr h, count, ih, Order.succ, Nat.succ_eq_add_one]

private theorem intervalBudget {m : ℕ} {d E : ℝ} (hb : bound m d E)
    (a h b : ℕ) (Q : Finset ℕ) (H : ∀ q ∈ Q, a ≤ q ∧ q < a+h ∧ 0 < q ∧ ok m b q = true)
    (h0 : 0 ≤ rate d b) (h1 : rate d b ≤ 1) :
    (Q.card : ℝ) ≤ rate d b * h + 2*E + 1 := by
  let S := fun n : ℕ => (Finset.Ioc 0 n).filter (fun q => ok m b q = true)
  have hsub : Q ∪ S (a-1) ⊆ S (a+h) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · obtain ⟨_,hu,hp,ho⟩ := H q h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp,hu.le⟩,ho⟩
    · obtain ⟨hq,ho⟩ := Finset.mem_filter.mp h
      obtain ⟨hp,hu⟩ := Finset.mem_Ioc.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp,by omega⟩,ho⟩
  have hdis : Disjoint Q (S (a-1)) := by
    apply Finset.disjoint_left.mpr
    intro q hq hs
    have hp := (H q hq).2.2.1
    have ha := (H q hq).1
    have hu := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hc
  dsimp [S] at hc
  rw [countCard,countCard] at hc
  have hh : (Q.card : ℝ) + count m b (a-1) ≤ count m b (a+h) := by exact_mod_cast hc
  have hu := (abs_le.mp (hb b (a+h))).2
  have hl := (abs_le.mp (hb b (a-1))).1
  have ha : (a:ℝ) ≤ (a-1 : ℕ)+1 := by exact_mod_cast (show a ≤ a-1+1 by omega)
  push_cast at hu
  nlinarith [mul_le_mul_of_nonneg_left ha h0]

private theorem finalBound : bound 6469693230 (442368/2800733) 191 := by
  have h0 : bound 210 (48/210) 2 := by
    intro b n
    have h := baseBounds b n
    unfold rate mass at *
    split at h <;> rename_i H <;> simp [H] at * <;> linarith
  have h1 : bound 2310 (16/77) 5 := by
    convert stepBound (p := 11) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) h0 using 1 <;> norm_num
  have h2 : bound 30030 (192/1001) 11 := by
    convert stepBound (p := 13) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) h1 using 1 <;> norm_num
  have h3 : bound 510510 (3072/17017) 23 := by
    convert stepBound (p := 17) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) h2 using 1 <;> norm_num
  have h4 : bound 9699690 (55296/323323) 47 := by
    convert stepBound (p := 19) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) h3 using 1 <;> norm_num
  have h5 : bound 223092870 (110592/676039) 95 := by
    convert stepBound (p := 23) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) h4 using 1 <;> norm_num
  have h6 : bound 6469693230 (442368/2800733) 191 := by
    convert stepBound (p := 29) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) h5 using 1 <;> norm_num
  exact h6

private theorem coprimeWheel {q : ℕ} (hq : q.Prime) (h : 120 < q) : q.Coprime 6469693230 := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  change q ∣ 2*3*5*7*11*13*17*19*23*29 at hd
  simp only [hq.dvd_mul] at hd
  have small (k : ℕ) (hk : 0 < k) (hk' : k ≤ 120) : ¬q ∣ k := fun H => (Nat.not_le_of_gt h) ((Nat.le_of_dvd hk H).trans hk')
  simp only [small 2 (by decide) (by decide), small 3 (by decide) (by decide), small 5 (by decide) (by decide), small 7 (by decide) (by decide), small 11 (by decide) (by decide), small 13 (by decide) (by decide), small 17 (by decide) (by decide), small 19 (by decide) (by decide), small 23 (by decide) (by decide), small 29 (by decide) (by decide), or_self] at hd

private theorem mode {N r q : ℕ} (H : ¬3 ∣ N) (hr : r.Prime) (hr' : 120 < r)
    (hq : q.Prime) (hq' : 120 < q) (hprod : r*q ≤ N) (hs : (N-r*q).Prime)
    (hs' : 120 < N-r*q) :
    let b := (3-N % 3)*(r % 3)
    b % 3 ≠ 0 ∧ b*q % 3 = 1 := by
  have hn : N % 3 ≠ 0 := fun h => H (Nat.dvd_iff_mod_eq_zero.mpr h)
  have nonzero (p : ℕ) (hp : p.Prime) (hp' : 120 < p) : p % 3 ≠ 0 := by
    intro h
    have hh := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h : 3 ∣ p)
    omega
  have h1 := nonzero r hr hr'
  have h2 := nonzero q hq hq'
  have h3 := nonzero _ hs hs'
  have h4 : (N-r*q + r*q) % 3 = N % 3 := by rw [Nat.sub_add_cancel hprod]
  rw [Nat.add_mod, Nat.mul_mod] at h4
  dsimp only
  rw [Nat.mul_mod ((3-N % 3)*(r % 3)) q]
  have hn3 := Nat.mod_lt N (by decide : 0<3)
  have hr3 := Nat.mod_lt r (by decide : 0<3)
  have hq3 := Nat.mod_lt q (by decide : 0<3)
  have hs3 := Nat.mod_lt (N-r*q) (by decide : 0<3)
  obtain A|A : N % 3 = 1 ∨ N % 3 = 2 := by omega
  all_goals obtain B|B : r % 3 = 1 ∨ r % 3 = 2 := by omega
  all_goals obtain C|C : q % 3 = 1 ∨ q % 3 = 2 := by omega
  all_goals simp [A,B,C] at * <;> omega

end JointWheel
open JointWheel

theorem Conjectures.Goldbach.AlpogeLiuChenModThreeTruncatedJointSieveCertificate : (by
  classical
  exact
    ∀ (N r a h : ℕ), Even N → r.Prime → 120 < r →
      let Q := (Finset.Ico a (a+h)).filter fun q =>
        r*q ≤ N ∧ q.Prime ∧ (N-r*q).Prime ∧ 120 < q ∧ 120 < N-r*q
      (Q.card : ℝ) ≤
        if 3 ∣ N then (1631/10000 : ℝ)*(h : ℝ)+437
        else (87/1000 : ℝ)*(h : ℝ)+408) := by
  intro N r a h _ hr hr'
  dsimp only
  by_cases H : 3 ∣ N
  · rw [if_pos H]
    apply le_trans (intervalBudget finalBound a h 0 _ ?_ (by norm_num [rate]) (by norm_num [rate]))
    · norm_num [rate]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    · intro q hq
      obtain ⟨hi,_,hp,_,hp',_⟩ := Finset.mem_filter.mp hq
      exact ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2,hp.pos,by simp [ok]; exact coprimeWheel hp hp'⟩
  · rw [if_neg H]
    let b := (3-N % 3)*(r % 3)
    have hnb : b % 3 ≠ 0 := by
      have hnr : r % 3 ≠ 0 := by
        intro h0
        have hh := (Nat.dvd_prime hr).mp (Nat.dvd_iff_mod_eq_zero.mpr h0 : 3 ∣ r)
        omega
      have hn := Nat.mod_lt N (by decide : 0<3)
      have hr3 := Nat.mod_lt r (by decide : 0<3)
      have hn' := mt Nat.dvd_iff_mod_eq_zero.mpr H
      obtain A|A : N % 3 = 1 ∨ N % 3 = 2 := by omega
      all_goals obtain B|B : r % 3 = 1 ∨ r % 3 = 2 := by omega
      all_goals norm_num [b,A,B]
    apply le_trans (intervalBudget finalBound a h b _ ?_ (by norm_num [rate,hnb]) (by norm_num [rate,hnb]))
    · norm_num [rate,hnb]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    · intro q hq
      obtain ⟨hi,hprod,hp,hs,hp',hs'⟩ := Finset.mem_filter.mp hq
      have hmode := (mode H hr hr' hp hp' hprod hs hs').2
      exact ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2,hp.pos,by simp [ok,b,hmode]; exact coprimeWheel hp hp'⟩
