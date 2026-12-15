import Mathlib

-- Finite divisor masks. The doubling idea is due to team109 in FibMask,
-- and reflected divisors to quietsmile in Transient19. Here the reflected
-- mask also clips the diagonal so that a prime does not strike itself.
namespace T628

def spread (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => let s := spread d j; s ||| (s <<< (d * 2^j))

def allRows (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => g i ||| allRows g i

def clear (u v : ℕ) := u ^^^ (u &&& v)
def low (k : ℕ) : ℕ := (1 <<< k) - 1
def grid (d : ℕ) := spread d (19 - Nat.log 2 d)
def primes := clear (low 309586) (31 ||| allRows (fun i => grid (i+2) <<< (2*(i+2))) 556)
def struck := allRows (fun i =>
  (grid (i+2) <<< Nat.mod 309586 (i+2)) &&& low (309586-(i+2))) 556

lemma bitLow (k x : ℕ) : (low k).testBit x ↔ x < k := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

lemma bitClear (u v x : ℕ) : (clear u v).testBit x ↔ u.testBit x ∧ ¬ v.testBit x := by
  rw [clear, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit x <;> cases v.testBit x <;> decide

lemma bitJoin (g : ℕ → ℕ) (k x : ℕ) :
    (allRows g k).testBit x ↔ ∃ i < k, (g i).testBit x := by
  induction k with
  | zero => simp [allRows]
  | succ j ih =>
    rw [allRows, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h|⟨i,l,h⟩)
      · exact ⟨j,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,l,h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with a|rfl
      · exact Or.inr ⟨i,a,h⟩
      · exact Or.inl h

lemma bitSpread (d j x : ℕ) (hd : 0 < d) :
    (spread d j).testBit x ↔ x < d * 2^j ∧ d ∣ x := by
  induction j generalizing x with
  | zero =>
    rw [spread, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    exact ⟨by rintro rfl; exact ⟨hd,dvd_zero d⟩,
      fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ j ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^j ≤ x
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

lemma bitGrid {d x : ℕ} (hd : 0 < d) (hx : x < 309586) :
    (grid d).testBit x ↔ d ∣ x := by
  rw [grid, bitSpread _ _ _ hd, and_iff_right]
  calc
    x < 2^19 := by omega
    _ ≤ 2^(Nat.log 2 d + (19 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hd.ne')

lemma bitPrime (x : ℕ) : primes.testBit x ↔ (5 ≤ x ∧ x < 309586) ∧ x.Prime := by
  rw [primes, bitClear, bitLow, Nat.testBit_or, Bool.or_eq_true,
    show (31:ℕ) = low 5 by rfl, bitLow, bitJoin]
  constructor
  · rintro ⟨hx,h⟩
    have h3 : 5 ≤ x := by exact le_of_not_gt (fun hlt => h (.inl hlt))
    refine ⟨⟨h3,hx⟩,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩
    intro d hd le dvd
    have e := Nat.le_sqrt.mp le
    have a := Nat.mul_le_mul_right d hd
    have b : d < 558 := by
      by_contra! hh
      have := Nat.mul_le_mul hh hh
      omega
    apply h
    right
    refine ⟨d-2,by omega,?_⟩
    rw [Nat.sub_add_cancel hd, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      bitGrid (by omega) (by omega)]
    exact ⟨by omega,(Nat.dvd_sub_iff_left (by omega) (dvd_mul_left d 2)).mpr dvd⟩
  · rintro ⟨⟨h3,hx⟩,hp⟩
    refine ⟨hx,?_⟩
    rintro (h|⟨i,_,h⟩)
    · omega
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bitGrid (by omega) (by omega)] at h
    have dv := (Nat.dvd_sub_iff_left h.1 (dvd_mul_left (i+2) 2)).mp h.2
    have := hp.eq_one_or_self_of_dvd _ dv
    omega

lemma notStruck (p : ℕ) (hp : p.Prime) (lt : p < 309586) :
    ¬ struck.testBit (309586-p) := by
  rw [struck,bitJoin]
  rintro ⟨i,_,h⟩
  have t := hp.two_le
  rw [Nat.testBit_and, Bool.and_eq_true, bitLow, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, bitGrid (by omega) (by omega)] at h
  have he := (Nat.modEq_iff_dvd' h.1.1).mpr h.1.2
  change Nat.mod (Nat.mod 309586 (i+2)) (i+2) = Nat.mod (309586-p) (i+2) at he
  have same : 309586 ≡ 309586-p [MOD i+2] := (Nat.mod_mod 309586 (i+2)).symm.trans he
  have dv : i+2 ∣ 309586-(309586-p) :=
    (Nat.modEq_iff_dvd' (Nat.sub_le 309586 p)).mp same.symm
  rw [Nat.sub_sub_self lt.le] at dv
  have := hp.eq_one_or_self_of_dvd _ dv
  omega


open Finset
def P : Finset ℕ := (range 309586).filter (fun p => 5 ≤ p ∧ p.Prime)
def reflected := clear (clear (low 309582) 1) struck

lemma bitRef (x : ℕ) :
    reflected.testBit x ↔ x < 309586 ∧ 309586-x ∈ P := by
  rw [reflected, bitClear, bitClear, bitLow,Nat.testBit_one_eq_true_iff_self_eq_zero,
    show 309586-x ∈ P ↔ (5 ≤ 309586-x ∧ 309586-x < 309586) ∧ Nat.Prime (309586-x) by
      rw [P,mem_filter,mem_range]
      tauto]
  constructor
  · rintro ⟨⟨h,e⟩,free⟩
    refine ⟨by omega,⟨by omega,by omega⟩, Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩
    intro d hd le dv
    have sq := Nat.le_sqrt.mp le
    have big := Nat.mul_le_mul_right d hd
    have bound : d < 558 := by
      by_contra! he
      have := Nat.mul_le_mul he he
      omega
    apply free
    rw [struck,bitJoin]
    refine ⟨d-2,by omega,?_⟩
    rw [Nat.sub_add_cancel hd,Nat.testBit_and,Bool.and_eq_true,bitLow,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bitGrid (by omega) (by omega)]
    have he := (Nat.modEq_iff_dvd' (by omega : x ≤ 309586)).mpr dv
    have eq : Nat.mod 309586 d = Nat.mod x d := he.symm
    rw [eq]
    exact ⟨⟨Nat.mod_le _ _,(Nat.modEq_iff_dvd' (Nat.mod_le x d)).mp (Nat.mod_mod _ _)⟩, by omega⟩
  · rintro ⟨h,⟨a,b⟩,p⟩
    refine ⟨⟨by omega,by omega⟩,?_⟩
    have := notStruck _ p b
    rwa [Nat.sub_sub_self h.le] at this


def A := P.filter (fun p => 309586-p ∈ P)
def V := primes &&& reflected
lemma bitV (x : ℕ) : V.testBit x ↔ x ∈ A := by
  rw [V,Nat.testBit_and,Bool.and_eq_true,bitPrime,bitRef,A,mem_filter]
  have e : x ∈ P ↔ (5 ≤ x ∧ x < 309586) ∧ x.Prime := by
    rw [P,mem_filter,mem_range]
    tauto
  rw [e]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.1.2,h.2⟩⟩


def delta (p : ℕ) := (2*p - 309586) + (309586 - 2*p)
def code (p : ℕ) := 1000000 * delta p + 1

def readMask : ℕ → ℕ → ℕ → ℕ
  | 0, v, a => if v.testBit 0 then code a else 0
  | k+1, v, a =>
    if v = 0 then 0 else
    readMask k (v &&& low (2^k)) a + readMask k (v >>> 2^k) (a+2^k)

lemma readEq (k v a : ℕ) : readMask k v a =
    ∑ i ∈ range (2^k), if v.testBit i then code (a+i) else 0 := by
  induction k generalizing v a with
  | zero => simp [readMask]
  | succ k ih =>
    by_cases hv : v = 0
    · simp [readMask,hv]
    rw [readMask,ite_eq_right hv,ih,ih,pow_succ,mul_two,sum_range_add]
    congr 1
    · refine sum_congr rfl ?_
      intro i hi
      simp [Nat.testBit_and,bitLow,mem_range.mp hi]
    · simp only [Nat.testBit_shiftRight,add_assoc]

lemma decode (v : ℕ) (S : Finset ℕ) (h : ∀ x, v.testBit x ↔ x ∈ S)
    (hs : S ⊆ range (2^19)) : readMask 19 v 0 =
      1000000 * (∑ p ∈ S, delta p) + S.card := by
  rw [readEq]
  simp_rw [zero_add,h]
  rw [← sum_filter,show (range (2^19)).filter (fun i => i ∈ S) = S by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun hx => ⟨hs hx,hx⟩⟩]
  simp [code,sum_add_distrib,← mul_sum]

lemma pRange : P ⊆ range (2^19) := by
  intro x hx
  have h := mem_range.mp (mem_filter.mp hx).1
  rw [mem_range]
  omega

lemma vRange : A ⊆ range (2^19) := Subset.trans (filter_subset _ _) pRange

set_option maxHeartbeats 4000000 in
lemma pCert : readMask 19 primes 0 = 4237028984026771 := by decide +kernel

set_option maxHeartbeats 2500000 in
lemma vCert : readMask 19 V 0 = 538678944003216 := by decide +kernel

lemma numbers :
    P.card = 26771 ∧ A.card = 3216 ∧
    (∑ p ∈ P, delta p) = 4237028984 ∧ (∑ p ∈ A, delta p) = 538678944 := by
  have e := decode primes P (fun x => by rw [bitPrime,P,mem_filter,mem_range]; tauto) pRange
  have f := decode V A bitV vRange
  rw [pCert] at e
  rw [vCert] at f
  have a := card_le_card pRange
  have b := card_le_card vRange
  rw [card_range] at a b
  omega

lemma distance (p : ℕ) : |2*(p:ℝ)-309586| = (delta p : ℝ) := by
  unfold delta
  by_cases h : 2*p ≤ 309586
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos]
    · push_cast
      ring
    · have e : 2*(p:ℝ) ≤ 309586 := by exact_mod_cast h
      linarith
  · have e := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le e,add_zero,Nat.cast_sub e,abs_of_nonneg]
    · push_cast
      ring
    · have g : 309586 ≤ 2*(p:ℝ) := by exact_mod_cast e
      linarith

lemma sum_eq (t : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (‖(t:ℝ)*(2*p-((309586:ℕ):ℝ))‖ + ‖(t:ℝ)*(((309586:ℕ):ℝ)-2*p)‖)) =
      2 * t * ((∑ p ∈ S, delta p : ℕ):ℝ) := by
  rw [Nat.cast_sum,mul_sum]
  refine sum_congr rfl ?_
  intro p _
  simp only [Real.norm_eq_abs,abs_mul, Nat.abs_cast, Nat.cast_ofNat,
    abs_sub_comm (309586:ℝ) (2*p),distance]
  ring

end T628

theorem Conjectures.Cuts.Refuteb6634302dffc32628db85f8e : ¬ (
by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let R := P.filter (fun p => n-p ∈ P)
      let A := fun (f : ℝ → ℝ) (t : ℕ) (S : Finset ℕ) =>
        (S.sum (fun p : ℕ => f ((t:ℝ)*(2*p-(n:ℝ))) + f ((t:ℝ)*((n:ℝ)-2*p)))) / (2*(S.card:ℝ))
      ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
        A f (k-1) P ≤ A f k R ∧ A f k R ≤ A f (k+1) P
) := by
  classical
  intro h
  have u := (h 309586 (by decide) ⟨154793,rfl⟩ _ (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℝ)))).2
  obtain ⟨p,a,e,g⟩ := T628.numbers
  change (∑ x ∈ T628.A, (‖(↑(Nat.log 2 309586):ℝ)*(2*x-((309586:ℕ):ℝ))‖ +
    ‖(↑(Nat.log 2 309586):ℝ)*(((309586:ℕ):ℝ)-2*x)‖)) / (2*(T628.A.card:ℝ)) ≤
    (∑ x ∈ T628.P, (‖(↑(Nat.log 2 309586 + 1):ℝ)*(2*x-((309586:ℕ):ℝ))‖ +
    ‖(↑(Nat.log 2 309586 + 1):ℝ)*(((309586:ℕ):ℝ)-2*x)‖)) / (2*(T628.P.card:ℝ)) at u
  rw [T628.sum_eq,T628.sum_eq,p,a,e,g,show Nat.log 2 309586 = 18 by decide +kernel] at u
  norm_num at u
