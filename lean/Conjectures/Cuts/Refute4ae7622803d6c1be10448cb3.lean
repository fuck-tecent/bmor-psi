import Mathlib
-- The sieve and popcount follow team109's public Refutefe6e6b8c0f53823987e564ef.
namespace TriCheck
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))
def row (d : ℕ) : ℕ := pat d (19 - Nat.log 2 d) <<< (2*d)
def bad : ℕ → ℕ
  | 0 => 3
  | j+1 => bad j ||| row (j+2)
def bits := (2^524288 - 1) ^^^ ((bad 723) &&& (2^524288 - 1))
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

lemma hit (p d : ℕ) (hp : p < 524288) (hd : 2 ≤ d) :
    (row d).testBit p = true ↔ 2*d ≤ p ∧ d ∣ p := by
  have sp := span d hd
  simp only [row, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  by_cases h : 2*d ≤ p
  · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)]; omega
  · omega
lemma sieve (p j : ℕ) (hp : p < 524288) :
    (bad j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ (2*d ≤ p ∧ d ∣ p) := by
  induction j with
  | zero =>
    rw [bad, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact iff_of_eq (propext ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩)
  | succ j ih =>
    rw [bad, Nat.testBit_lor, Bool.or_eq_true, ih, hit p _ hp (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|h)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h⟩
    · rintro (h|⟨d,h,h',he⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d; exact .inr he
      · exact .inl (.inr ⟨d,h,by omega,he⟩)

lemma correct (p : ℕ) (hp : p < 524288) : bits.testBit p = true ↔ p.Prime := by
  simp only [bits, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  simp [hp, ← Bool.not_eq_true, sieve p 723 hp]
  constructor
  · rintro ⟨h, he⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
    have hu := Nat.le_sqrt.mp hl
    have h2 := Nat.mul_le_mul_right d hd
    have h3 := Nat.sqrt_le_sqrt hp.le
    have h4 : Nat.sqrt 524288 ≤ 724 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
    exact he d hd (by omega) (by omega) hv
  · intro a
    refine ⟨a.two_le, fun d hd hu h hv => ?_⟩
    have := a.eq_one_or_self_of_dvd _ hv
    omega
def cnt (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cnt p i + if bits.testBit (266092+6*i-p) then 1 else 0
def valid (p : ℕ) : Bool :=
  !(bits.testBit p && decide (5 ≤ p ∧ p < 266092) && bits.testBit (266092-p) &&
    bits.testBit (266194-p) && decide (cnt p 18 = 3) && decide (cnt p 9 = 2))
def batch : ℕ → ℕ → Bool
  | 0,p => valid p
  | i+1,p => batch i p && batch i (p+2^i)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma doneB : batch 18 0 && batch 12 262144 := by decide +kernel

lemma unpack (i a p : ℕ) (h : batch i a = true) (ha : a ≤ p) (hb : p < a+2^i) :
    valid p = true := by
  induction i generalizing a with
  | zero =>
    rw [pow_zero] at hb
    have : p = a := by omega
    simpa [this, batch] using h
  | succ i ih =>
    rw [batch, Bool.and_eq_true] at h
    rw [pow_succ] at hb
    by_cases e : p < a+2^i
    · exact ih a h.1 ha e
    exact ih _ h.2 (by omega) (by omega)

def S (p : ℕ) := (range 18).filter (fun i => Nat.Prime (266092+6*i-p))
lemma card (p m : ℕ) (hm : m ≤ 18) :
    cnt p m = ((S p) ∩ range m).card := by
  have aux (t : ℕ) : cnt p t = ∑ i ∈ range t, if bits.testBit (266092+6*i-p) then 1 else 0 := by
    induction t with
    | zero => simp [cnt]
    | succ t ih => rw [cnt, ih, sum_range_succ]
  rw [aux, sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext i
  simp only [S,mem_filter,mem_range,mem_inter]
  by_cases h : i < m
  · rw [correct _ (by omega)]
    simp [h,show i < 18 by omega]
  · tauto

lemma miss (p c : ℕ) (hp : p < 266092) (hl : 5 ≤ p) (pr : p.Prime)
    (hc : 1 ≤ c) (h : c ≤ 8) (e : S p = {17,0,c}) : False := by
  have a : Nat.Prime (266092-p) := by
    have t : 0 ∈ S p := by simp [e]
    exact (mem_filter.mp t).2
  have b : Nat.Prime (266194-p) := by
    have t : 17 ∈ S p := by simp [e]
    exact (mem_filter.mp t).2
  have e1 : cnt p 18 = 3 := by
    rw [card _ _ le_rfl, inter_eq_left.mpr (show S p ⊆ range 18 from filter_subset _ _), e]
    simp [Finset.card_insert_of_notMem,show 17 ≠ c by omega,show 0 ≠ c by omega]
  have e2 : cnt p 9 = 2 := by
    rw [card _ _ (by decide),e,show ({17,0,c} : Finset ℕ) ∩ range 9 = {0,c} by
      ext i; simp; omega]
    simp [show 0 ≠ c by omega]
  have t := doneB
  rw [Bool.and_eq_true] at t
  have v : valid p = true := by
    by_cases z : p < 262144
    · exact unpack 18 0 p t.1 (by omega) (by omega)
    exact unpack 12 262144 p t.2 (by omega) (by omega)
  simp [valid, (correct p (by omega)).mpr pr, (correct (266092-p) (by omega)).mpr a,
    (correct (266194-p) (by omega)).mpr b, e1,e2,hp,hl] at v
end TriCheck

theorem Conjectures.Cuts.Refute4ae7622803d6c1be10448cb3 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let S := fun p : ℕ => (Finset.range k).filter (fun i => Nat.Prime (n+6*i-p))
      ∀ r l : ℕ, r < k → k/2 ≤ l → l < k →
        let v := fun i : ℕ => (r+i) % k
        ∀ f : ℕ → ℝ,
          (∀ a b c : ℕ, a < b → b < c → c ≤ l →
            (∃ p ∈ P, S p = {v a,v b,v c}) →
            ((c:ℝ)-a)*f b ≤ ((c:ℝ)-b)*f a + ((b:ℝ)-a)*f c) →
          ∀ i : ℕ, i ≤ l → (l:ℝ)*f i ≤ ((l:ℝ)-i)*f 0 + (i:ℝ)*f l) := by
  intro h
  let f : ℕ → ℝ := fun i => if i = 1 then 1 else 0
  have t := h 266092 (by decide) ⟨133046,by decide⟩
  dsimp only at t
  rw [show Nat.log 2 266092 = 18 by decide] at t
  have r := t 17 9 (by decide) (by decide) (by decide) f
  have q := r (by
    intro a b c ab bc cl he
    by_cases hb : b = 1
    · subst b
      obtain ⟨p,hp,e⟩ := he
      simp only [Finset.mem_filter,Finset.mem_range] at hp
      have ha : a = 0 := by omega
      subst a
      rw [show (17+c) % 18 = c-1 by omega] at e
      exact False.elim (TriCheck.miss p (c-1) hp.1 hp.2.1 hp.2.2 (by omega) (by omega) e)
    · simp only [f,hb,↓reduceIte,mul_zero]
      have a1 : (a:ℝ) ≤ b := by exact_mod_cast ab.le
      have b1 : (b:ℝ) ≤ c := by exact_mod_cast bc.le
      split_ifs <;> linarith) 1 (by decide)
  norm_num [f] at q
