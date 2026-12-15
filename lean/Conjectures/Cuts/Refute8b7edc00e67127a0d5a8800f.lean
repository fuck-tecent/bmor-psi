import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Rank
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))
def row (d : ℕ) := (pat d (17 - Nat.log 2 d) <<< (2*d)) % 2^131072
def bad : ℕ → ℕ
  | 0 => 3
  | j+1 => if (j+2).Coprime 30030 then bad j ||| row (j+2) else bad j
def bits := (2^131072 - 1) ^^^ (bad 361 ||| row 2 ||| row 3 ||| row 5 ||| row 7 ||| row 11 ||| row 13)
def mask (k : ℕ) := (2^131072 - 1) / (2^(2^k)+1)
def stage : ℕ → ℕ → ℕ
 | 0,x => x
 | k+1,x => let y := stage k x; (y &&& mask k) + ((y >>> (2^k)) &&& mask k)
def cnt (x : ℕ) := stage 5 x % (2^32-1)
def rank (p : ℕ) := cnt (bits % 2^(p+1))

def W : ℕ := 131072
lemma masks (k : ℕ) (hk : k < 5) :
    mask k % 2^(2^(k+1)) = 2^(2^k)-1 ∧
    mask k >>> (2^(k+1)) = mask k % 2^(W-2^(k+1)) ∧
    mask k + mask k < 2^W := by
  interval_cases k <;> decide +kernel

lemma high (x k : ℕ) (hx : x < 2^W) (hk : k < 5) :
    (x &&& mask k) >>> (2^(k+1)) = (x >>> (2^(k+1))) &&& mask k := by
  have a : (x >>> (2^(k+1))) < 2^(W-2^(k+1)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      Nat.sub_add_cancel (show 2^(k+1) ≤ W by interval_cases k <;> decide)]
    exact hx
  have b : (x &&& mask k) >>> (2^(k+1)) =
      (x >>> (2^(k+1))) &&& (mask k >>> (2^(k+1))) := by
    apply Nat.eq_of_testBit_eq
    simp [Nat.testBit_shiftRight, Nat.testBit_and]
  rw [b, (masks k hk).2.1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < W-2^(k+1)
  · simp [hi]
  · rw [Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))]
    simp

lemma low (x k : ℕ) (hk : k < 5) :
    (x &&& mask k) % 2^(2^(k+1)) = x % 2^(2^k) := by
  rw [Nat.and_mod_two_pow, (masks k hk).1, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))]

lemma div_split (x y d : ℕ) (hd : 0 < d) (h : x % d + y % d < d) :
    (x+y)/d = x/d + y/d := by
  calc
    _ = (x % d + y % d + d * (x / d + y / d)) / d := by
      rw [mul_add, add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h, zero_add]

def pop (x m : ℕ) := ∑ i ∈ range m, if x.testBit i then (1:ℕ) else 0
lemma pop_add (x a b : ℕ) : pop x (a+b) = pop x a + pop (x >>> a) b := by
  simp only [pop, sum_range_add, Nat.testBit_shiftRight]
lemma stage_spec (k x : ℕ) (hk : k ≤ 5) (hx : x < 2^W) :
    stage k x < 2^W ∧ stage k x >>> (2^k) = stage k (x >>> (2^k)) ∧
    stage k x % 2^(2^k) = pop x (2^k) := by
  induction k generalizing x with
  | zero =>
    simp only [stage, hx, pop, Nat.testBit_zero, pow_zero, pow_one, range_one, sum_singleton, decide_eq_true_eq, true_and]
    split <;> omega
  | succ k ih =>
    have h : k < 5 := hk
    have a := ih x h.le hx
    have b := ih (x >>> (2^k)) h.le (lt_of_le_of_lt (Nat.shiftRight_le _ _) hx)
    have sm : (stage k x &&& mask k) % 2^(2^(k+1)) +
        ((stage k x >>> (2^k)) &&& mask k) % 2^(2^(k+1)) < 2^(2^(k+1)) := by
      rw [low _ _ h, low _ _ h]
      have a1 := Nat.mod_lt (stage k x) (show 0 < 2^(2^k) by positivity)
      have a2 := Nat.mod_lt (stage k x >>> (2^k)) (show 0 < 2^(2^k) by positivity)
      have he : 2^(2^k) + 2^(2^k) ≤ (2:ℕ)^(2^(k+1)) := by interval_cases k <;> decide
      omega
    rw [stage]
    refine ⟨lt_of_le_of_lt (add_le_add Nat.and_le_right Nat.and_le_right) (masks k h).2.2, ?_, ?_⟩
    · rw [Nat.shiftRight_eq_div_pow, div_split _ _ _ (by positivity) sm,
        ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        high _ _ a.1 h, high _ _ (lt_of_le_of_lt (Nat.shiftRight_le _ _) a.1) h]
      have he : stage k x >>> (2^(k+1)) = stage k (x >>> (2^(k+1))) := by
        rw [pow_succ, mul_two, Nat.shiftRight_add, a.2.1, b.2.1, ← Nat.shiftRight_add]
      rw [← Nat.shiftRight_add, add_comm (2^k), Nat.shiftRight_add, he, stage]
    · rw [Nat.add_mod, Nat.mod_eq_of_lt sm, low _ _ h, low _ _ h, a.2.1, a.2.2, b.2.2,
        pow_succ, mul_two, pop_add]

lemma stage_zero (k : ℕ) : stage k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stage, ih]

lemma cong (n x : ℕ) (hx : x < 2^W) (hn : x < 2^(32*n)) :
    stage 5 x ≡ pop x (32*n) [MOD 2^32-1] := by
  induction n generalizing x with
  | zero =>
    rw [mul_zero, pow_zero] at hn
    rw [show x = 0 by omega, stage_zero, mul_zero]
    simp [pop, Nat.ModEq]
  | succ n ih =>
    have ht := ih (x >>> 32) (lt_of_le_of_lt (Nat.shiftRight_le _ _) hx) (by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [Nat.mul_succ] at hn)
    have e := stage_spec 5 x le_rfl hx
    have ec : stage 5 x % 2^32 = pop x 32 := e.2.2
    have es : stage 5 x / 2^32 = stage 5 (x >>> 32) := by
      rw [← Nat.shiftRight_eq_div_pow]; exact e.2.1
    rw [Nat.mul_succ, add_comm _ 32, pop_add]
    conv => lhs; rw [← Nat.mod_add_div (stage 5 x) (2^32), ec, es]
    simpa only [one_mul] using (Nat.ModEq.refl (pop x 32)).add
      ((show (2:ℕ)^32 ≡ 1 [MOD 2^32-1] by decide).mul ht)

lemma full (x : ℕ) (hx : x < 2^W) : cnt x = ((range W).filter fun p => x.testBit p).card := by
  have he : stage 5 x % (2^32-1) = pop x W % (2^32-1) := cong 4096 x hx hx
  unfold cnt
  rw [he, pop, sum_boole, Nat.cast_id]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (card_filter_le _ _) (by rw [card_range]; decide)

lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

lemma span (d : ℕ) (hd : 2 ≤ d) : 131072 ≤ d * 2^(17 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^17 := by decide
    _ ≤ 2^(Nat.log 2 d + (17 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e


lemma row_spec (p d : ℕ) (hp : p < W) (hd : 2 ≤ d) :
    (row d).testBit p = true ↔ 2*d ≤ p ∧ d ∣ p := by
  have sp : W ≤ d * 2^(17 - Nat.log 2 d) := span d hd
  simp only [row, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  change p < W ∧ _ ↔ _
  by_cases h : 2*d ≤ p
  · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)];omega
  · omega

lemma bad_spec (p j : ℕ) (hp : p < W) :
    (bad j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ Nat.Coprime d 30030 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [bad, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact iff_of_eq (propext ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩)
  | succ j ih =>
    rw [bad]
    split
    next h =>
      rw [Nat.testBit_lor, Bool.or_eq_true, ih, row_spec p _ hp (by omega)]
      constructor
      · rintro ((ht|⟨d,hd,h',he⟩)|ht)
        · exact .inl ht
        · exact .inr ⟨d,hd,by omega,he⟩
        · exact .inr ⟨j+2,by omega,by omega,h,ht⟩
      · rintro (ht|⟨d,hd,h',hc,he⟩)
        · exact .inl (.inl ht)
        by_cases e : d = j+2
        · subst d; exact .inr he
        · exact .inl (.inr ⟨d,hd,by omega,hc,he⟩)
    next h =>
      rw [ih]
      apply or_congr_right
      exact ⟨by rintro ⟨d,hd,h',he⟩;exact ⟨d,hd,by omega,he⟩,
        by rintro ⟨d,hd,h',hc,he⟩;have : d ≠ j+2 := by rintro rfl;contradiction
           exact ⟨d,hd,by omega,hc,he⟩⟩

lemma prime_spec (p : ℕ) (hp : p < W) : bits.testBit p = true ↔ p.Prime := by
  have hp' : p < 131072 := hp
  simp only [bits, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hp',
    Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, Nat.testBit_lor, Bool.or_eq_true,
    bad_spec p _ hp, row_spec p 2 hp (by decide), row_spec p 3 hp (by decide),
    row_spec p 5 hp (by decide), row_spec p 7 hp (by decide), row_spec p 11 hp (by decide),
    row_spec p 13 hp (by decide)]
  constructor
  · intro hn
    push Not at hn
    have ht : 2 ≤ p := by tauto
    by_contra h
    have d := Nat.minFac_prime (show p ≠ 1 by omega)
    have hd := d.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) h
    have hu : p.minFac ≤ 362 := by nlinarith
    have he : 2*p.minFac ≤ p := by nlinarith
    have hv := Nat.minFac_dvd p
    by_cases hc : p.minFac.Coprime 30030
    · exact hn.1.1.1.1.1.1.2 _ hd hu hc he hv
    rw [d.coprime_iff_not_dvd, not_not] at hc
    rw [show 30030 = 2*3*5*7*11*13 by decide] at hc
    simp only [d.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3),
      Nat.dvd_prime (by decide : Nat.Prime 5), Nat.dvd_prime (by decide : Nat.Prime 7),
      Nat.dvd_prime (by decide : Nat.Prime 11), Nat.dvd_prime (by decide : Nat.Prime 13)] at hc
    rcases hc with (((((h|h)|h)|h)|h)|h) <;> rcases h with h|h <;> first | omega | (rw [h] at he hv; tauto)
  · intro h
    have hn (d : ℕ) (hd : 2 ≤ d) (he : 2*d ≤ p) (hv : d ∣ p) : False := by
      have := h.eq_one_or_self_of_dvd d hv;omega
    push Not
    exact ⟨⟨⟨⟨⟨⟨⟨h.two_le, fun d hd _ _ => hn d hd⟩, hn 2 le_rfl⟩, hn 3 (by decide)⟩,
      hn 5 (by decide)⟩,hn 7 (by decide)⟩,hn 11 (by decide)⟩,hn 13 (by decide)⟩


def rr (d : ℕ) := ((pat d (17 - Nat.log 2 d)) <<< (65626 % d)) % 2^(65627-2*d)
def rb : ℕ → ℕ
  | 0 => (3 <<< 65625)
  | j+1 => if (j+2).Coprime 30030 then rb j ||| rr (j+2) else rb j
def rev := (2^65627-1) ^^^ (rb 361 ||| rr 2 ||| rr 3 ||| rr 5 ||| rr 7 ||| rr 11 ||| rr 13)
lemma rs (p d : ℕ) (hp : p ≤ 65626) (hd : 2 ≤ d) :
    (rr d).testBit p = (row d).testBit (65626-p) := by
  apply Bool.eq_iff_iff.mpr
  have sp := span d hd
  rw [row_spec _ _ (by unfold W;omega) hd]
  simp only [rr, Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,pattern _ _ _ (by omega : 0 < d)]
  rw [← Nat.modEq_iff_dvd' hp]
  constructor
  · rintro ⟨h,h',-,he⟩
    exact ⟨by omega, ((Nat.modEq_iff_dvd' h').mpr he).symm.trans (Nat.mod_modEq _ _)⟩
  · rintro ⟨hl,h⟩
    have e : p % d = 65626 % d := h
    have he : 65626 % d ≤ p := e ▸ Nat.mod_le p d
    exact ⟨by omega,he,by omega,(Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
lemma bs (p j : ℕ) (hp : p ≤ 65626) :
    (rb j).testBit p = (bad j).testBit (65626-p) := by
  induction j with
  | zero =>
    simp only [rb,bad,Nat.testBit_shiftLeft,show (3:ℕ) = 2^2-1 by rfl,Nat.testBit_two_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  | succ j ih =>
    rw [rb,bad]
    split
    · rw [Nat.testBit_lor,Nat.testBit_lor,ih,rs p _ hp (by omega)]
    · exact ih
lemma rev_spec (p : ℕ) (hp : p ≤ 65626) : rev.testBit p = true ↔ (65626-p).Prime := by
  rw [← prime_spec _ (by unfold W;omega)]
  simp only [rev,bits,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_lor,bs p _ hp,
    rs p 2 hp (by decide),rs p 3 hp (by decide),rs p 5 hp (by decide),rs p 7 hp (by decide),
    rs p 11 hp (by decide),rs p 13 hp (by decide),decide_eq_true (by omega : p < 65627),
    decide_eq_true (by omega : 65626-p < 131072)]

def P := (Ico 3 65542).filter Nat.Prime
def maskP := ((bits >>> 3) <<< 3) % 2^65542
def revP := ((rev >>> 85) <<< 85) % 2^65624
def Q (i : Fin 15) := maskP &&& (revP >>> (84-6*i.val))
lemma Qs (p : ℕ) (i : Fin 15) :
    (Q i).testBit p = true ↔ p ∈ P ∧ 65542+6*i.val-p ∈ P := by
  simp only [P,mem_filter,mem_Ico,Q,maskP,revP,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hp : 3 ≤ p ∧ p < 65542 ∧ 85 ≤ 84-6*i.val+p ∧ 84-6*i.val+p < 65624
  · rw [Nat.add_sub_cancel' hp.1,prime_spec p (by unfold W;omega),
      Nat.add_sub_cancel' hp.2.2.1,rev_spec _ (by omega),
      show 65626-(84-6*i.val+p) = 65542+6*i.val-p by omega]
    have ha : 3 ≤ 65542+6*i.val-p := by omega
    have hb : 65542+6*i.val-p < 65542 := by omega
    simp [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,ha,hb]
  · omega

def val (i j l : Fin 15) := cnt (Q i &&& Q j &&& Q l)
def F (i j l : Fin 15) :=
  if i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ 0 < val i j l then val i j l % 15 + 1 else 0
lemma val_eq (i j l : Fin 15) :
    val i j l = (P.filter fun p => 65542+6*i.val-p ∈ P ∧ 65542+6*j.val-p ∈ P ∧
      65542+6*l.val-p ∈ P).card := by
  have hu : maskP < 2^W := lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (by decide : 65542 ≤ W))
  rw [val,full (Q i &&& Q j &&& Q l) (lt_of_le_of_lt (Nat.and_le_left.trans (Nat.and_le_left.trans Nat.and_le_left)) hu)]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,mem_range,Nat.testBit_and,Bool.and_eq_true,Qs]
  have hp : p ∈ P → p < W := fun h =>
    (mem_Ico.mp (mem_filter.mp h).1).2.trans (by decide)
  exact ⟨fun h => ⟨h.2.1.1.1,h.2.1.1.2,h.2.1.2.2,h.2.2.2⟩, fun h => ⟨hp h.1,⟨⟨h.1,h.2.1⟩,h.1,h.2.2.1⟩,h.1,h.2.2.2⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma witness : ∀ i j : Fin 15, i ≠ j →
    ∃ l : Fin 15, 0 < F i j l ∧ (F i j 13 < F i j l ∨ (l < 13 ∧ F i j 13 = F i j l)) := by
  decide +kernel

lemma fail (m : Fin 15 → Fin 15 → Fin 15)
    (hm : ∀ i j, ((∀ l, F i j l = 0) → m i j = i) ∧
          ((∃ l, 0 < F i j l) →
            (∀ l, F i j l ≤ F i j (m i j)) ∧ (∀ l, F i j l = F i j (m i j) → m i j ≤ l)))
    (hs : ∀ R : Fin 15 → Fin 15 → Prop, Equivalence R →
          (∀ a b c d, R a b → R c d → R (m a c) (m b d)) →
          ((∀ i j, R i j → i = j) ∨ (∀ i j, R i j))) : False := by
  have e (i j : Fin 15) : m i j = 13 ↔ i = 13 ∧ j = 13 := by
    by_cases hij : i = j
    · subst j
      rw [(hm i i).1 (fun l => by simp [F])]
      simp
    obtain ⟨l,hp,he⟩ := witness i j hij
    obtain ⟨h1,h2⟩ := (hm i j).2 ⟨l,hp⟩
    constructor
    · intro hx
      rw [hx] at h1 h2
      rcases he with ht|⟨ht,hf⟩
      · exact False.elim (ht.not_ge (h1 l))
      · exact False.elim (ht.not_ge (h2 l hf.symm))
    · exact fun h => False.elim (hij (h.1.trans h.2.symm))
  rcases hs (fun i j => (i = 13 ↔ j = 13))
    ⟨fun _ => Iff.rfl,fun h => h.symm,fun h h' => h.trans h'⟩
    (fun a b c d hab hcd => (e a c).trans ((and_congr hab hcd).trans (e b d).symm)) with h|h
  · exact (by decide : (0:Fin 15) ≠ 1) (h 0 1 (by decide))
  · exact (by decide : (13:Fin 15) ≠ 0) ((h 0 13).mpr rfl).symm
end Rank
open Rank


theorem Conjectures.Cuts.Refute8b7edc00e67127a0d5a8800f : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun p : ℕ => (Finset.univ : Finset (Fin 15)).filter
        (fun i => n+6*i.val-p ∈ P)
      let C := fun i j l : Fin 15 =>
        (P.filter (fun p => i ∈ S p ∧ j ∈ S p ∧ l ∈ S p)).card
      let F := fun i j l : Fin 15 =>
        if i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ 0 < C i j l then C i j l % 15 + 1 else 0
      ∃ m : Fin 15 → Fin 15 → Fin 15,
        (∀ i j, ((∀ l, F i j l = 0) → m i j = i) ∧
          ((∃ l, 0 < F i j l) →
            (∀ l, F i j l ≤ F i j (m i j)) ∧ (∀ l, F i j l = F i j (m i j) → m i j ≤ l))) ∧
        ∀ R : Fin 15 → Fin 15 → Prop, Equivalence R →
          (∀ a b c d, R a b → R c d → R (m a c) (m b d)) →
          ((∀ i j, R i j → i = j) ∨ (∀ i j, R i j))) := by
  intro h
  obtain ⟨m,hm,hs⟩ := h 65542 (by decide) (by decide)
  refine Rank.fail m ?_ hs
  simp only [F,val_eq,P,Finset.mem_filter]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hm
  exact hm

