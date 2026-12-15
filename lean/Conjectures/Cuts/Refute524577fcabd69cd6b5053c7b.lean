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
def row (d : ℕ) := (pat d (19 - Nat.log 2 d) <<< (2*d)) % 2^524288
def bad : ℕ → ℕ
  | 0 => 3
  | j+1 => if (j+2).Coprime 30030 then bad j ||| row (j+2) else bad j
def bits := (2^524288 - 1) ^^^ (bad 723 ||| row 2 ||| row 3 ||| row 5 ||| row 7 ||| row 11 ||| row 13)
def W : ℕ := 524288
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

lemma span (d : ℕ) (hd : 2 ≤ d) : 524288 ≤ d * 2^(19 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^19 := by decide
    _ ≤ 2^(Nat.log 2 d + (19 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e


lemma row_spec (p d : ℕ) (hp : p < W) (hd : 2 ≤ d) :
    (row d).testBit p = true ↔ 2*d ≤ p ∧ d ∣ p := by
  have sp : W ≤ d * 2^(19 - Nat.log 2 d) := span d hd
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
  have hp' : p < 524288 := hp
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
    have hu : p.minFac ≤ 724 := by nlinarith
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


def rr (d : ℕ) := ((pat d (19 - Nat.log 2 d)) <<< (274178 % d)) % 2^(274179-2*d)
def rb : ℕ → ℕ
  | 0 => (3 <<< 274177)
  | j+1 => if (j+2).Coprime 30030 then rb j ||| rr (j+2) else rb j
def rev := (2^274179-1) ^^^ (rb 723 ||| rr 2 ||| rr 3 ||| rr 5 ||| rr 7 ||| rr 11 ||| rr 13)
lemma rs (p d : ℕ) (hp : p ≤ 274178) (hd : 2 ≤ d) :
    (rr d).testBit p = (row d).testBit (274178-p) := by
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
    have e : p % d = 274178 % d := h
    have he : 274178 % d ≤ p := e ▸ Nat.mod_le p d
    exact ⟨by omega,he,by omega,(Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
lemma bs (p j : ℕ) (hp : p ≤ 274178) :
    (rb j).testBit p = (bad j).testBit (274178-p) := by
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
lemma rev_spec (p : ℕ) (hp : p ≤ 274178) : rev.testBit p = true ↔ (274178-p).Prime := by
  rw [← prime_spec _ (by unfold W;omega)]
  simp only [rev,bits,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_lor,bs p _ hp,
    rs p 2 hp (by decide),rs p 3 hp (by decide),rs p 5 hp (by decide),rs p 7 hp (by decide),
    rs p 11 hp (by decide),rs p 13 hp (by decide),decide_eq_true (by omega : p < 274179),
    decide_eq_true (by omega : 274178-p < 524288)]


def state (i d : ℕ) := (([262143, 262143, 16380, 16380, 4030, 2047, 133119, 2046, 1022, 511, 255, 255, 131102, 196622, 196623, 131079, 131079, 0] : List ℕ).getD d 0).testBit i
def initBits := ((bits >>> 5) <<< 5) % 2^274076
def yes (i : ℕ) := rev >>> (102-6*i)
def cond (i a b c : ℕ) := if i = a ∨ i = b ∨ i = c then yes i else (2^274076-1) ^^^ yes i
def inter (a b c : ℕ) : ℕ → ℕ
  | 0 => initBits
  | j+1 => inter a b c j &&& cond j a b c
def hit (a b c : ℕ) := inter a b c 18 ≠ 0
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma transition : ∀ i : Fin 18, ∀ t : Fin 16,
    let d := t.val+2
    let x := i.val
    let y := (x+d) % 18
    (state ((x+1) % 18) (d-1) = true → inter x ((x+1) % 18) y 18 ≠ 0 → state x d = true) ∧
    (state x (d-1) = true → inter x ((x+d-1) % 18) y 18 ≠ 0 → state x d = true) := by
  decide +kernel
lemma init : ∀ i : Fin 18, state i.val 1 = true ∧ state i.val 17 = false := by decide +kernel
def P := (range 274076).filter fun p => 5 ≤ p ∧ Nat.Prime p
def S (p : ℕ) := (range 18).filter fun i => Nat.Prime (274076+6*i-p)

lemma support {a b c p : ℕ} (hp : p ∈ P) (hs : S p = {a,b,c}) : inter a b c 18 ≠ 0 := by
  obtain ⟨hu,hl,hr⟩ := mem_filter.mp hp
  have hn := mem_range.mp hu
  have hi (j : ℕ) (hj : j ≤ 18) : (inter a b c j).testBit p = true := by
    induction j with
    | zero =>
      rw [inter,initBits,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
        Nat.add_sub_cancel' hl,(prime_spec _ (by unfold W;omega)).mpr hr]
      simp [hl,hn]
    | succ j ih =>
      have eq : (yes j).testBit p = true ↔ j = a ∨ j = b ∨ j = c := by
        have he : j ∈ S p ↔ j = a ∨ j = b ∨ j = c := by simp [hs]
        rw [yes,Nat.testBit_shiftRight,rev_spec _ (by omega),
          show 274178-(102-6*j+p) = 274076+6*j-p by omega,← he,S,mem_filter,mem_range]
        simp [show j < 18 by omega]
      rw [inter,Nat.testBit_and,ih (by omega),Bool.true_and,cond]
      split
      next he => exact eq.mpr he
      next he =>
        have e : (yes j).testBit p = false := by simpa using (mt eq.mp he)
        simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hn,e]
  intro hx
  have h := hi 18 le_rfl
  rw [hx,Nat.zero_testBit] at h
  exact Bool.noConfusion h
end Rank
open Rank


theorem Conjectures.Cuts.Refute524577fcabd69cd6b5053c7b : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let S := fun p : ℕ => (Finset.range k).filter (fun i => Nat.Prime (n+6*i-p))
      ∃ r : ℕ, r < k ∧ ∃ a b : ℕ → ℕ, a 0 = 0 ∧ b 0 = k-1 ∧
        ∀ t : ℕ, t < k-2 →
          let v := fun i : ℕ => (r+i) % k
          (a (t+1) = a t+1 ∧ b (t+1) = b t ∧
            ∃ p ∈ P, S p = {v (a t),v (a t+1),v (b t)}) ∨
          (a (t+1) = a t ∧ b (t+1)+1 = b t ∧
            ∃ p ∈ P, S p = {v (a t),v (b t-1),v (b t)})) := by
  intro h
  have hk : Nat.log 2 274076 = 18 := (Nat.log_eq_iff (.inl (by decide))).mpr (by decide)
  specialize h 274076 (by decide) (by decide)
  simp only [hk] at h
  obtain ⟨r,hr,a,b,ha,hb,hs⟩ := h
  have trace (t : ℕ) (ht : t ≤ 16) : b t + t = a t + 17 ∧ state ((r+a t) % 18) (17-t) = false := by
    induction t with
    | zero =>
      simp only [ha,hb,Nat.add_zero,Nat.mod_eq_of_lt hr]
      exact ⟨trivial,(Rank.init ⟨r,hr⟩).2⟩
    | succ t ih =>
      obtain ⟨he,hf⟩ := ih (by omega)
      have ht' := hs t (by omega)
      have tr := transition ⟨(r+a t) % 18, Nat.mod_lt _ (by decide)⟩ ⟨15-t, by omega⟩
      dsimp only at tr
      rw [show 15-t+2 = 17-t by omega, show 17-t-1 = 17-(t+1) by omega,
          show ((r+a t) % 18 + (17-t)) % 18 = (r+b t) % 18 by
            rw [Nat.mod_add_mod, show r+a t+(17-t)=r+b t by omega],
          show ((r+a t) % 18+1) % 18 = (r+(a t+1)) % 18 by rw [Nat.mod_add_mod,Nat.add_assoc],
          show ((r+a t) % 18+(17-t)-1) % 18 = (r+(b t-1)) % 18 by
            rw [show ((r+a t) % 18+(17-t)-1) = (r+a t) % 18+(16-t) by omega,
                Nat.mod_add_mod,show r+a t+(16-t)=r+(b t-1) by omega]] at tr
      rcases ht' with (⟨h1,h2,p,hp,hp'⟩|⟨h1,h2,p,hp,hp'⟩)
      · refine ⟨by omega, ?_⟩
        rw [h1]
        by_contra! hnext
        have hh := tr.1 (by simpa using hnext) (Rank.support hp hp')
        exact Bool.noConfusion (hf.symm.trans hh)
      · refine ⟨by omega, ?_⟩
        rw [h1]
        by_contra! hnext
        have hh := tr.2 (by simpa using hnext) (Rank.support hp hp')
        exact Bool.noConfusion (hf.symm.trans hh)
  have he := (trace 16 le_rfl).2
  have hc : state ((r+a 16) % 18) 1=true := (Rank.init ⟨_,Nat.mod_lt _ (by decide)⟩).1
  exact Bool.noConfusion (hc.symm.trans he)


