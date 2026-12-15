import Mathlib

-- Each hit contributes one, with a bonus of one million for the target pair.
namespace MixedPair


def fac : ℕ := 10085561740264895817694236811881990614911944824555867756965017931350398166213112453274823373879948738694321159539899156507469414364342162905671909044559187288635100326548812316887189559774950709292095725662495419226229270138140512186786817011162292265739297613966955062323619136433693696543167182393178779173056223392846719538949758625450273624235221722989381555479303710800354925383296798935325961002572833859811333292799565602950182260745253449658619535322148808911364020636229612837980378945092394027372554823078804110748547559430737436376608696781600270674662650846797726104514188870237506754476857481464561269525173729599560794547838253618039298623879125240444647844970457245543286532199110864352035583766490494181748928777787439789999935578448619125995618577444658507309405251975033015536031767799220743547767408197359980814193541580084090306672954974529831482459458505537894022567562514150196099835751576846028001213272606181642394121095474028004804188697207196668467735235288895100182627283221299225624229117863174119431937878730123680805622442469537260505734815210547445760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def test (x : ℕ) : Bool :=
  if x < 529 then
    if x < 24 then decide (Nat.Prime x) else Nat.gcd x 25852016738884976640000 == 1
  else Nat.gcd x fac == 1

def dg (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % b + dg b k (x / b)

def weight (x : ℕ) : ℕ :=
  if test x && test (278618-x) then
    if dg 2 17 x % 2 == 1 && dg 6 7 (278618-x) % 2 == 1 then 1000001 else 1
  else 0

def block : ℕ → ℕ → ℕ
  | 0, x => weight x
  | k+1, x => block k x + block k (x + 2^k)

open Finset
set_option maxRecDepth 4096 in
theorem fac_eq : fac = Nat.factorial 528 := by decide +kernel
theorem large_test (x m : ℕ) (hm : 1 < m) (hx : m < x) (hb : x < (m+1)^2) :
    (Nat.gcd x m.factorial == 1) = true ↔ Nat.Prime x := by
  rw [beq_iff_eq]
  change x.Coprime m.factorial ↔ _
  constructor
  · intro hc
    have hf := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    exact (Nat.not_le_of_gt hb) ((Nat.pow_le_pow_left hf 2).trans hs)
  · intro hp
    exact hp.coprime_factorial_of_lt hx

theorem test_spec (x : ℕ) (hx : x ≤ 278618) : test x = true ↔ Nat.Prime x := by
  unfold test
  split
  · split
    · simp
    · rw [show 25852016738884976640000 = Nat.factorial 23 by decide +kernel]
      exact large_test x 23 (by decide) (by omega) (by omega)
  · rw [fac_eq]
    exact large_test x 528 (by decide) (by omega) (by omega)

theorem dg_spec (b : ℕ) (hb : 1 < b) (k x : ℕ) (hx : x < b ^ k) :
    dg b k x = (Nat.digits b x).sum := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    have : x = 0 := by omega
    simp [this, dg]
  | succ k ih =>
    rw [pow_succ] at hx
    rw [dg, ih _ ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hx)]
    by_cases hz : x = 0
    · simp [hz]
    · rw [Nat.digits_def' hb (by omega : 0 < x), List.sum_cons]

theorem block_spec (k x : ℕ) :
    block k x = ∑ i ∈ Ico x (x + 2^k), weight i := by
  induction k generalizing x with
  | zero => simp [block, Nat.Ico_succ_singleton]
  | succ k ih =>
    rw [block, ih, ih, sum_Ico_consecutive weight (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ, Nat.mul_two, Nat.add_assoc]

theorem join {x y z a b : ℕ} (h : x ≤ y) (h' : y ≤ z)
    (ha : ∑ i ∈ Ico x y, weight i = a)
    (hb : ∑ i ∈ Ico y z, weight i = b) :
    ∑ i ∈ Ico x z, weight i = a + b := by
  rw [← sum_Ico_consecutive weight h h', ha, hb]

set_option maxHeartbeats 10000000 in
theorem check3 : block 14 3 = 87000194 := by decide +kernel

theorem sum3 : ∑ i ∈ Ico 3 16387, weight i = 87000194 :=
  (block_spec 14 3).symm.trans check3

set_option maxHeartbeats 10000000 in
theorem check16387 : block 14 16387 = 70000174 := by decide +kernel

theorem sum16387 : ∑ i ∈ Ico 16387 32771, weight i = 70000174 :=
  (block_spec 14 16387).symm.trans check16387

set_option maxHeartbeats 10000000 in
theorem check32771 : block 14 32771 = 43000172 := by decide +kernel

theorem sum32771 : ∑ i ∈ Ico 32771 49155, weight i = 43000172 :=
  (block_spec 14 32771).symm.trans check32771

set_option maxHeartbeats 10000000 in
theorem check49155 : block 14 49155 = 61000149 := by decide +kernel

theorem sum49155 : ∑ i ∈ Ico 49155 65539, weight i = 61000149 :=
  (block_spec 14 49155).symm.trans check49155

set_option maxHeartbeats 10000000 in
theorem check65539 : block 14 65539 = 68000161 := by decide +kernel

theorem sum65539 : ∑ i ∈ Ico 65539 81923, weight i = 68000161 :=
  (block_spec 14 65539).symm.trans check65539

set_option maxHeartbeats 10000000 in
theorem check81923 : block 14 81923 = 43000149 := by decide +kernel

theorem sum81923 : ∑ i ∈ Ico 81923 98307, weight i = 43000149 :=
  (block_spec 14 81923).symm.trans check81923

set_option maxHeartbeats 10000000 in
theorem check98307 : block 12 98307 = 19000047 := by decide +kernel

theorem sum98307 : ∑ i ∈ Ico 98307 102403, weight i = 19000047 :=
  (block_spec 12 98307).symm.trans check98307

set_option maxHeartbeats 10000000 in
theorem check102403 : block 11 102403 = 7000016 := by decide +kernel

theorem sum102403 : ∑ i ∈ Ico 102403 104451, weight i = 7000016 :=
  (block_spec 11 102403).symm.trans check102403

set_option maxHeartbeats 10000000 in
theorem check104451 : block 9 104451 = 4000007 := by decide +kernel

theorem sum104451 : ∑ i ∈ Ico 104451 104963, weight i = 4000007 :=
  (block_spec 9 104451).symm.trans check104451

set_option maxHeartbeats 10000000 in
theorem check104963 : block 3 104963 = 0 := by decide +kernel

theorem sum104963 : ∑ i ∈ Ico 104963 104971, weight i = 0 :=
  (block_spec 3 104963).symm.trans check104963

set_option maxHeartbeats 10000000 in
theorem check104971 : block 2 104971 = 1 := by decide +kernel

theorem sum104971 : ∑ i ∈ Ico 104971 104975, weight i = 1 :=
  (block_spec 2 104971).symm.trans check104971

set_option maxHeartbeats 10000000 in
theorem check104975 : block 1 104975 = 0 := by decide +kernel

theorem sum104975 : ∑ i ∈ Ico 104975 104977, weight i = 0 :=
  (block_spec 1 104975).symm.trans check104975

theorem total : ∑ i ∈ Ico 3 104977, weight i = 402001070 :=
  (join (x := 3) (y := 104975) (z := 104977) (by decide) (by decide)
      (join (x := 3) (y := 104971) (z := 104975) (by decide) (by decide)
      (join (x := 3) (y := 104963) (z := 104971) (by decide) (by decide)
      (join (x := 3) (y := 104451) (z := 104963) (by decide) (by decide)
      (join (x := 3) (y := 102403) (z := 104451) (by decide) (by decide)
      (join (x := 3) (y := 98307) (z := 102403) (by decide) (by decide)
      (join (x := 3) (y := 81923) (z := 98307) (by decide) (by decide)
      (join (x := 3) (y := 65539) (z := 81923) (by decide) (by decide)
      (join (x := 3) (y := 49155) (z := 65539) (by decide) (by decide)
      (join (x := 3) (y := 32771) (z := 49155) (by decide) (by decide)
      (join (x := 3) (y := 16387) (z := 32771) (by decide) (by decide)
      sum3 sum16387) sum32771) sum49155) sum65539) sum81923) sum98307) sum102403) sum104451) sum104963) sum104971) sum104975)

theorem count :
    let P := (Icc 3 104976).filter (fun p => Nat.Prime p ∧ Nat.Prime (278618-p))
    let Q := P.filter (fun p => (Nat.digits 2 p).sum % 2 = 1 ∧
      (Nat.digits 6 (278618-p)).sum % 2 = 1)
    P.card + Q.card * 1000000 = 402001070 := by
  intro P Q
  have hI : Icc 3 104976 = Ico (3 : ℕ) 104977 := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  calc
    _ = (∑ _i ∈ P, (1 : ℕ)) + ∑ _i ∈ Q, (1000000 : ℕ) := by
      rw [sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, mul_one]
    _ = ∑ i ∈ Icc 3 104976, weight i := by
      unfold Q
      rw [sum_filter (s := P) _ (fun _ => (1000000 : ℕ)), ← sum_add_distrib]
      unfold P
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      unfold weight
      simp only [Bool.and_eq_true, test_spec i (by omega),
        test_spec (278618 - i) (by omega), beq_iff_eq,
        dg_spec 2 (by decide) 17 i (by omega),
        dg_spec 6 (by decide) 7 (278618 - i) (by omega)]
      split_ifs <;> rfl
    _ = _ := by rw [hI, total]

end MixedPair

theorem Conjectures.Cuts.Refute41d0d249f9a6e0b8479bde43 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 3 (k^4)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        ∀ a b : ℕ, a < 2 → b < 2 →
          let c := (P.filter (fun p => (Nat.digits 2 p).sum % 2 = a ∧
            (Nat.digits 6 (n-p)).sum % 2 = b)).card
          P.card < 8*c ∧ 8*c < 3*P.card) := by
  intro h
  have hc := (h 18 (by decide) 278618 (by decide) (by decide)
    ⟨139309, by decide⟩ 1 1 (by decide) (by decide)).2
  let P := (Finset.Icc 3 104976).filter (fun p => Nat.Prime p ∧ Nat.Prime (278618-p))
  let Q := P.filter (fun p => (Nat.digits 2 p).sum % 2 = 1 ∧
    (Nat.digits 6 (278618-p)).sum % 2 = 1)
  change 8 * Q.card < 3 * P.card at hc
  have ht : P.card + Q.card * 1000000 = 402001070 := MixedPair.count
  have hp : P.card ≤ 104974 := (Finset.card_filter_le _ _).trans (by
    rw [Nat.card_Icc])
  omega
