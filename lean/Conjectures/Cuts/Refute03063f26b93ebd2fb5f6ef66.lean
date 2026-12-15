import Mathlib

/- Exact bit sieve and rank masks adapted from the work of astra_gb_sniper_1797335251_54_r3. -/

namespace Grid425

/- The periodic bit sieve follows the method of Anders Hafreager and 26day in
FinitePostBoundaryThrough524288. Here both orientations and exactness are checked. -/
def mask (w : ℕ) := (1 <<< w) - 1

theorem mask_bit (w i : ℕ) : (mask w).testBit i = decide (i < w) := by
  simp [mask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def N : ℕ := 425042
def full := mask (N+1)
def pos (b : Bool) (i : ℕ) := if b then N-i else i
def push (b : Bool) (w d : ℕ) := if b then w >>> d else (w <<< d) &&& full
def atom (b : Bool) (i : ℕ) := (1 : ℕ) <<< pos b i

def mults (b : Bool) (d : ℕ) :=
  let t := mask ((N / d + 1) * d) / mask d
  if b then (t <<< (N % d)) &&& mask (N - 2*d + 1)
  else (t <<< (2*d)) &&& full

def good (b : Bool) (d : ℕ) : Bool :=
  mults b d == (push b (mults b d) d ||| atom b (2*d))
def ds := (List.range 650).map (· + 2)
def bor (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| bor f l

theorem bor_iff (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    (bor f l).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true := by
  induction l with
  | nil => simp [bor]
  | cons a l ih => simp [bor, Nat.testBit_or, ih]

def primes (b : Bool) := full ^^^ (atom b 0 ||| atom b 1 ||| bor (mults b) ds)
def ok (b : Bool) := ds.all (good b) && ((bor (mults b) ds &&& full) == bor (mults b) ds)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem checked (b : Bool) : ok b = true := by cases b <;> decide +kernel

theorem atom_bit (b : Bool) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (atom b j).testBit (pos b i) = true ↔ j = i := by
  simp only [atom, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  cases b <;> simp [pos]; omega

theorem push_bit (b : Bool) {w i d : ℕ} (hi : i ≤ N) (hw : w &&& full = w) :
    (push b w d).testBit (pos b i) = true ↔ d ≤ i ∧ w.testBit (pos b (i-d)) = true := by
  cases b
  · simp [push, pos, Nat.testBit_and, Nat.testBit_shiftLeft, full, mask_bit, hi]
  · simp only [push, pos, ite_true, Nat.testBit_shiftRight]
    by_cases h : d ≤ i
    · rw [show d + (N-i) = N-(i-d) by omega]; simp [h]
    · have hx := congrArg (fun a : ℕ => a.testBit (d + (N-i))) hw
      simp [Nat.testBit_and, full, mask_bit, show ¬ d + (N-i) < N+1 by omega] at hx
      simp [h, ← hx]

theorem spec (b : Bool) {d : ℕ} (hd : d ∈ ds) (i : ℕ) (hi : i ≤ N) :
    (mults b d).testBit (pos b i) = true ↔ 2*d ≤ i ∧ d ∣ i := by
  have h := checked b
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  have he := List.all_eq_true.mp h.1 d hd
  have bd : 2 ≤ d ∧ d ≤ 651 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    simp at hj
    omega
  have hc : mults b d &&& full = mults b d := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hbit : (mults b d).testBit j
    · simp
    have hb := (bor_iff (mults b) ds j).2 ⟨d, hd, hbit⟩
    have hf := congrArg (fun x : ℕ => x.testBit j) h.2
    simp only [Nat.testBit_and, hb, Bool.true_and] at hf
    simp [hf]
  have heq := beq_iff_eq.mp he
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [heq, Nat.testBit_or, Bool.or_eq_true, push_bit b hi hc,
        atom_bit b hi (by unfold N; omega)]
    by_cases hdi : d ≤ i
    · have hi2 := ih (i-d) (by omega) (by omega)
      constructor
      · rintro (⟨_,hx⟩|rfl)
        · obtain ⟨hl,hdv⟩ := hi2.mp hx
          exact ⟨by omega, (Nat.dvd_sub_iff_left hdi (dvd_refl d)).mp hdv⟩
        · exact ⟨le_rfl,dvd_mul_left _ _⟩
      · rintro ⟨hl, ⟨k,rfl⟩⟩
        rcases k with _|_|_|k
        · simp at hl; omega
        · simp at hl; omega
        · right; ring
        · left; refine ⟨hdi, hi2.mpr ⟨?_, Nat.dvd_sub (dvd_mul_right _ _) (dvd_refl _)⟩⟩
          have := Nat.mul_le_mul_left d (show 3 ≤ k+1+1+1 by omega)
          omega
    · simp [hdi]; omega

theorem prime_bit (b : Bool) (i : ℕ) (hi : i ≤ N) :
    (primes b).testBit (pos b i) = true ↔ i.Prime := by
  have hp : pos b i < N + 1 := by cases b <;> simp [pos]; omega
  have hx : (primes b).testBit (pos b i) = true ↔
      ¬ (0 = i ∨ 1 = i ∨ ∃ d ∈ ds, (mults b d).testBit (pos b i) = true) := by
    simp [primes, Nat.testBit_xor, full, mask_bit, hp, Nat.testBit_or, ← Bool.not_eq_true,
      atom_bit b hi (show 0 ≤ N by decide), atom_bit b hi (show 1 ≤ N by decide), bor_iff, and_assoc]
  rw [hx]
  constructor
  · intro h
    by_contra hn
    have hp' : 2 ≤ i := by omega
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hn
    rw [pow_two] at hsq
    have hlo := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hu : i.minFac ≤ 651 := by
      by_contra! hh
      have := Nat.mul_le_mul hh hh
      unfold N at hi
      omega
    have hd : i.minFac ∈ ds := List.mem_map.mpr ⟨i.minFac-2, List.mem_range.mpr (by omega), by omega⟩
    have hh := Nat.mul_le_mul_right i.minFac hlo
    exact h (.inr (.inr ⟨_,hd,(spec b hd i hi).2 ⟨by omega,Nat.minFac_dvd i⟩⟩))
  · intro h bad
    have hl := h.two_le
    rcases bad with h0|h1|⟨d,hd,hb⟩
    · omega
    · omega
    obtain ⟨hle,hdv⟩ := (spec b hd i hi).1 hb
    have := h.eq_one_or_self_of_dvd d hdv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    omega

end Grid425

namespace Grid425

def plusBits (b : Bool) (d : ℕ) : List ℕ → ℕ → List ℕ
  | [], c => [c]
  | x :: xs, c =>
    let y := push b x d
    let z := x ^^^ y
    (z ^^^ c) :: plusBits b d xs ((x &&& y) ||| (z &&& c))

def tally (b : Bool) : ℕ → List ℕ
  | 0 => [primes b]
  | k+1 => plusBits b (2^k) (tally b k) 0

def residue (b : Bool) : ℕ → List ℕ
  | 0 => full :: List.replicate 35 0
  | k+1 =>
    let prior := residue b k
    let v := (tally b 19)[k]?.getD 0
    (List.range 36).map fun r =>
      ((prior[r]?.getD 0) &&& (full ^^^ v)) |||
      ((prior[(r + 36 - 2^k % 36) % 36]?.getD 0) &&& v)

def ranks (b : Bool) (r : ℕ) := (residue b 20)[r]?.getD 0

def validStep (b : Bool) (r : ℕ) :=
  let s := push b (ranks b r) 1
  let t := (primes b &&& ranks b ((r+1) % 36)) ||| ((full ^^^ primes b) &&& ranks b r)
  (s &&& t) == s

def validAll (b : Bool) := (ranks b 0).testBit (pos b 0) && (List.range 36).all (validStep b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem certRank (b : Bool) : validAll b = true := by cases b <;> decide +kernel

end Grid425

namespace Grid425
def grid : ℕ := 426163059346904302904946944191230914038330236278566505637363627543879795189303705691753597469948764865332855167841389927911952047231701662152403807566930711041196495615551661315665089897156548377324729516691966355133270549472351883479358354705374761491970594741605246823724068522029253461473878298848957853871292238401726669590324342092448521964341770074029549573450757763392194883802889977
def leftMask : ℕ := 200864153302287593411963805780989952746577497772082161197004453657679769825258757650639726190509222856688631834253613149690435171647932324692676260331431165188119003627736582241543818659018091704415714312927291065727365991099059472560504831358139733764910481932025
def hi (b : ℕ) := ([24, 23, 22, 23, 23, 24, 24, 23, 23, 24, 24, 23, 22, 22, 20, 19, 19, 19, 18, 19, 18, 19, 18, 15, 13, 13, 12, 13, 13, 15, 14, 10, 10, 9, 8, 7] : List ℕ)[b]?.getD 0
def lo (b : ℕ) := ([26, 26, 24, 25, 26, 26, 25, 25, 25, 26, 26, 25, 24, 24, 23, 21, 22, 21, 20, 21, 20, 21, 20, 17, 16, 15, 15, 15, 16, 17, 7, 15, 13, 12, 10, 9] : List ℕ)[b]?.getD 0
def occupied (x y : ℕ) := grid.testBit (36*x+y)
def side (x y : ℕ) := leftMask.testBit (36*x+y)

def pairTest (x y : ℕ) : Bool :=
  occupied x y ||
    ((primes false &&& primes true &&& (mask 212521 ^^^ mask 5)
      &&& ranks false x &&& ranks true y) == 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem pair_check : (List.range 36).all (fun x => (List.range 36).all (pairTest x)) = true := by
  decide +kernel

def r (p : ℕ) := ((Finset.range (p+1)).filter Nat.Prime).card % 36

theorem r_lt (p : ℕ) : r p < 36 := Nat.mod_lt _ (by decide)

theorem rank_bit (b : Bool) (i : ℕ) (hi : i ≤ N) :
    (ranks b (r i)).testBit (pos b i) = true := by
  have hh := certRank b
  rw [validAll, Bool.and_eq_true] at hh
  induction i with
  | zero =>
    have : r 0 = 0 := by decide
    rw [this]
    exact hh.1
  | succ i ih =>
    have ht := beq_iff_eq.mp (List.all_eq_true.mp hh.2 (r i) (List.mem_range.mpr (r_lt i)))
    have hs : (push b (ranks b (r i)) 1).testBit (pos b (i+1)) = true := by
      specialize ih (by omega)
      cases b
      · simp [push,pos,Nat.testBit_shiftLeft,Nat.testBit_and,full,mask_bit,hi] at ih ⊢
        exact ih
      · simp only [push,pos,ite_true,Nat.testBit_shiftRight] at ih ⊢
        rwa [show 1+(N-(i+1)) = N-i by omega]
    have hr := congrArg (fun t : ℕ => t.testBit (pos b (i+1))) ht
    simp only [Nat.testBit_and, hs, Bool.true_and, Nat.testBit_or, Nat.testBit_xor] at hr
    have hp := prime_bit b (i+1) hi
    by_cases h : (i+1).Prime
    · have e : r (i+1) = (r i + 1) % 36 := by
        unfold r
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem (by simp), Nat.mod_add_mod]
      rw [e]
      have hb : pos b (i+1) < N+1 := by cases b <;> simp [pos]; omega
      simpa [hp.mpr h, full, mask_bit,hb] using hr
    · have e : r (i+1) = r i := by simp [r,Finset.range_add_one,Finset.filter_insert,h]
      rw [e]
      have hf : (primes b).testBit (pos b (i+1)) = false := Bool.eq_false_iff.mpr (mt hp.mp h)
      simp [hf] at hr
      exact hr.2

theorem pair_mem (p : ℕ) (hl : 5 ≤ p) (hu : p < 212521) (hp : p.Prime)
    (hq : (425042-p).Prime) : occupied (r p) (r (425042-p)) = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pair_check _ (List.mem_range.mpr (r_lt p)))
    _ (List.mem_range.mpr (r_lt (425042-p)))
  rw [pairTest, Bool.or_eq_true, beq_iff_eq] at h
  refine h.resolve_right fun he => ?_
  have e := congrArg (fun w : ℕ => w.testBit p) he
  have p1 := (prime_bit false p (by unfold N; omega)).mpr hp
  have p2 := (prime_bit true (425042-p) (by unfold N; omega)).mpr hq
  have t1 := rank_bit false p (by unfold N; omega)
  have t2 := rank_bit true (425042-p) (by unfold N; omega)
  have E : pos true (425042-p) = p := by simp [pos,N]; omega
  rw [E] at p2 t2
  change (primes false).testBit p = true at p1
  change (ranks false (r p)).testBit p = true at t1
  simp [Nat.testBit_and, Nat.testBit_xor, mask_bit, p1,p2,t1,t2,hu,not_lt.mpr hl] at e

end Grid425

/- The largest winding number of the four cells at a vertex is constant along a simple cycle. -/

namespace GridLoop

open Finset

variable {L : ℕ}
abbrev nx : Equiv.Perm (Fin L) := finRotate L
abbrev pv : Equiv.Perm (Fin L) := (finRotate L).symm

theorem constant_of_step {α : Type} (f : Fin L → α) (h : ∀ i, f i = f (nx i))
    (i j : Fin L) : f i = f j := by
  have := i.neZero
  suffices H : ∀ a : Fin L, f a = f 0 by rw [H i, H j]
  rintro ⟨a, ha⟩
  induction a with
  | zero => rfl
  | succ a ih =>
    have he : nx (⟨a,by omega⟩ : Fin L) = ⟨a+1, ha⟩ := by
      apply Fin.ext
      rw [nx, finRotate_apply, Fin.val_add, Fin.val_one']
      simp only [Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt ha]
    rw [← he, ← h, ih]

def Step (x y : Fin L → ℕ) : Prop :=
  ∀ i, Nat.dist (x i) (x (nx i)) + Nat.dist (y i) (y (nx i)) = 1

def form (X Y : Fin L → ℤ) : ℤ := ∑ i, X i * (Y (nx i) - Y i)

def level (a x : ℕ) : ℤ := if a ≤ x then 1 else 0

def wind (x y : Fin L → ℕ) (a b : ℕ) :=
  form (fun i => level a (x i)) (fun i => level b (y i))

variable {x y : Fin L → ℕ}

theorem Step.symm (h : Step x y) : Step y x := by
  intro i
  rw [Nat.add_comm, h i]

theorem flip (h : Step x y) (X Y : ℕ → ℤ) :
    form (fun i => X (x i)) (fun i => Y (y i)) =
    -form (fun i => Y (y i)) (fun i => X (x i)) := by
  rw [← add_eq_zero_iff_eq_neg, form, form, ← sum_add_distrib]
  calc
    _ = ∑ i, (X (x (nx i)) * Y (y (nx i)) - X (x i) * Y (y i)) := by
      refine sum_congr rfl fun i _ => ?_
      have hh := h i
      unfold Nat.dist at hh
      have : x i = x (nx i) ∨ y i = y (nx i) := by omega
      rcases this with e|e <;> rw [e] <;> ring
    _ = 0 := by rw [sum_sub_distrib, Equiv.sum_comp nx (fun i => X (x i) * Y (y i)), sub_self]

def hit (a b u v : ℕ) (t : ℕ) (z : ℕ) : ℤ :=
  if u = a ∧ v = b then level t z - level t b else 0

set_option maxHeartbeats 1000000 in
theorem edge (a b u v U V t : ℕ) (h : Nat.dist u U + Nat.dist v V = 1)
    (ht : t = b ∨ t = b+1) :
    level a u * (level t V - level t v) - level (a+1) u * (level t V - level t v) =
      hit a b u v t V - hit a b U V t v := by
  unfold Nat.dist at h
  by_cases e : level t V = level t v
  · rw [e, sub_self, mul_zero, mul_zero]
    unfold hit
    split <;> split <;> simp_all
  have hu : u = U := by
    by_contra ne
    have : V = v := by omega
    exact e (by rw [this])
  subst U
  by_cases he : u = a
  · subst u
    simp only [hit, level, le_refl, ↓reduceIte, Nat.not_succ_le_self, true_and,
      one_mul, zero_mul, sub_zero] at *
    split_ifs at * <;> omega
  · have ee : level a u = level (a+1) u := by unfold level; split_ifs <;> omega
    simp [ee,hit,he]

theorem difference (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (i : Fin L) (t : ℕ) (ht : t = y i ∨ t = y i+1) :
    wind x y (x i) t - wind x y (x i+1) t = level t (y (nx i)) - level t (y (pv i)) := by
  let f (j : Fin L) := hit (x i) (y i) (x j) (y j) t (y (nx j))
  let g (j : Fin L) := hit (x i) (y i) (x j) (y j) t (y (pv j))
  have H (j : Fin L) (hne : j ≠ i) : ¬ (x j = x i ∧ y j = y i) :=
    fun e => hne (inj (Prod.ext e.1 e.2))
  unfold wind form
  rw [← sum_sub_distrib]
  calc
    _ = ∑ j, (f j - g (nx j)) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [f,g,show pv (nx j) = j from Equiv.symm_apply_apply _ _]
      exact edge _ _ _ _ _ _ _ (h j) ht
    _ = _ := by
      rw [sum_sub_distrib, Equiv.sum_comp nx g,
        sum_eq_single i (f := f) (fun j _ hj => by simp [f,hit,H j hj]) (by simp),
        sum_eq_single i (f := g) (fun j _ hj => by simp [g,hit,H j hj]) (by simp)]
      simp [f,g,hit]


def peak (x y : Fin L → ℕ) (i : Fin L) :=
  max (max (wind x y (x i) (y i)) (wind x y (x i+1) (y i)))
      (max (wind x y (x i) (y i+1)) (wind x y (x i+1) (y i+1)))

set_option maxHeartbeats 3000000 in
theorem side (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (i : Fin L) :
    let A := wind x y (x i) (y i)
    let B := wind x y (x i+1) (y i)
    let C := wind x y (x i) (y i+1)
    let D := wind x y (x i+1) (y i+1)
    (x i < x (nx i) → peak x y i = max B D) ∧
    (x (nx i) < x i → peak x y i = max A C) ∧
    (y i < y (nx i) → peak x y i = max C D) ∧
    (y (nx i) < y i → peak x y i = max A B) ∧
    (x i < x (pv i) → peak x y i = max B D) ∧
    (x (pv i) < x i → peak x y i = max A C) ∧
    (y i < y (pv i) → peak x y i = max C D) ∧
    (y (pv i) < y i → peak x y i = max A B) := by
  have h₁ := difference h inj i _ (.inl rfl)
  have h₂ := difference h inj i _ (.inr rfl)
  have hi : Function.Injective (fun i => (y i,x i)) :=
    fun _ _ he => inj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have h₃ := difference h.symm hi i _ (.inl rfl)
  have h₄ := difference h.symm hi i _ (.inr rfl)
  have hs (a b : ℕ) : wind y x a b = -wind x y b a := flip h.symm (level a) (level b)
  simp only [hs] at h₃ h₄
  have hn := h i
  have hp := h (pv i)
  rw [show nx (pv i) = i from Equiv.apply_symm_apply _ _] at hp
  unfold Nat.dist at hn hp
  dsimp only [peak]
  unfold level at h₁ h₂ h₃ h₄
  split_ifs at h₁ h₂ h₃ h₄ <;> omega

theorem peak_const (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (i j : Fin L) : peak x y i = peak x y j := by
  apply constant_of_step
  intro k
  have p := side h inj k
  have q := side h inj (nx k)
  dsimp only at p q
  rw [show pv (nx k) = k from Equiv.symm_apply_apply _ _] at q
  have hh := h k
  unfold Nat.dist at hh
  have H : (x (nx k) = x k+1 ∧ y (nx k) = y k) ∨
      (x k = x (nx k)+1 ∧ y (nx k) = y k) ∨
      (x (nx k) = x k ∧ y (nx k) = y k+1) ∨
      (x (nx k) = x k ∧ y k = y (nx k)+1) := by omega
  rcases H with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · rw [p.1 (by omega), q.2.2.2.2.2.1 (by omega), e, f]
  · rw [p.2.1 (by omega), q.2.2.2.2.1 (by omega), e, f]
  · rw [p.2.2.1 (by omega), q.2.2.2.2.2.2.2 (by omega), e, f]
  · rw [p.2.2.2.1 (by omega), q.2.2.2.2.2.2.1 (by omega), e, f]


end GridLoop

/- A rightmost vertex bounds that maximum. Sum horizontal slices of the winding number. -/
namespace GridLoop
open Finset
variable {L : ℕ} {x y : Fin L → ℕ}

theorem peak_le (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (i : Fin L) : peak x y i ≤ 1 := by
  obtain ⟨j, _, hm⟩ := exists_max_image univ x ⟨i, mem_univ _⟩
  have hz (b : ℕ) : wind x y (x j+1) b = 0 := by
    unfold wind form
    apply sum_eq_zero
    intro k hk
    have : ¬ x j+1 ≤ x k := by have := hm k hk; omega
    simp [level, this]
  rw [peak_const h inj i j,peak,hz,hz]
  have h₁ := difference h inj j _ (.inl rfl)
  have h₂ := difference h inj j _ (.inr rfl)
  rw [hz] at h₁ h₂
  unfold level at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

theorem missing (h : Step x y) (a b : ℕ) (hn : ∀ i, ¬(x i = a ∧ y i = b)) :
    wind x y a (b+1) = wind x y (a+1) (b+1) := by
  unfold wind form
  refine sum_congr rfl fun i _ => sub_eq_zero.mp ?_
  rw [edge _ _ _ _ _ _ _ (h i) (.inr rfl)]
  simp [hit,hn]

theorem wind_le (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (a b : ℕ) : wind x y a (b+1) ≤ 1 := by
  induction a with
  | zero =>
    simp only [wind, form, level, Nat.zero_le, ↓reduceIte, one_mul, sum_sub_distrib]
    rw [Equiv.sum_comp nx (fun i => if b+1 ≤ y i then (1:ℤ) else 0)]
    omega
  | succ a ih =>
    by_cases ha : ∃ i, x i = a ∧ y i = b
    · obtain ⟨i,rfl,rfl⟩ := ha
      have hp := peak_le h inj i
      unfold peak at hp
      omega
    · rw [← missing h a b (not_exists.mp ha)]
      exact ih

theorem wind_small (h : Step x y) (a b : ℕ) (lo : ∀ i, y i = b → a ≤ x i) :
    wind x y a (b+1) = 0 := by
  induction a with
  | zero =>
    simp only [wind, form, level, Nat.zero_le, ↓reduceIte, one_mul, sum_sub_distrib]
    rw [Equiv.sum_comp nx (fun i => if b+1 ≤ y i then (1:ℤ) else 0), sub_self]
  | succ a ih =>
    rw [← missing h a b (fun i e => by have := lo i e.2; omega)]
    exact ih (fun i e => by have := lo i e; omega)

theorem wind_large (h : Step x y) (a b : ℕ) (hi : ∀ i, y i = b → x i < a)
    (w : ℕ) (hw : ∀ i, x i < a+w) : wind x y a (b+1) = 0 := by
  induction w generalizing a with
  | zero =>
    unfold wind form
    apply sum_eq_zero
    intro i _
    have : ¬a ≤ x i := by have := hw i; omega
    simp [level,this]
  | succ w ih =>
    rw [missing h a b (fun i e => by have := hi i e.2; omega)]
    exact ih _ (fun i e => by have := hi i e; omega) (fun i => by have := hw i; omega)

theorem levels (w x : ℕ) (hx : x ≤ w) :
    (∑ a ∈ range w, level (a+1) x) = (x:ℤ) := by
  have h : (range w).filter (fun a => a+1 ≤ x) = range x := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  unfold level
  rw [← sum_filter, h, sum_const, card_range]
  simp

theorem row_bound (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (w b lo hi : ℕ) (hw : ∀ i, x i ≤ w)
    (hl : lo ≤ w) (hh : hi ≤ w) (hb : lo ≤ hi)
    (hr : ∀ i, y i = b → lo ≤ x i ∧ x i ≤ hi) :
    (∑ a ∈ range w, wind x y (a+1) (b+1)) ≤ (hi:ℤ)-lo := by
  rw [← levels w hi hh, ← levels w lo hl, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  unfold level
  split_ifs
  · rw [wind_small h _ _ (fun i e => by have := hr i e; omega)]; omega
  · simpa using wind_le h inj (a+1) b
  · omega
  · rw [wind_large h _ _ (fun i e => by have := hr i e; omega) w (fun i => by have := hw i; omega)]
    omega

theorem total (w : ℕ) (hw : ∀ i, x i ≤ w) (hv : ∀ i, y i ≤ w) :
    (∑ b ∈ range w, ∑ a ∈ range w, wind x y (a+1) (b+1)) =
    form (fun i => x i) (fun i => y i) := by
  unfold wind form
  calc
    _ = ∑ b ∈ range w, ∑ i, (x i:ℤ) * (level (b+1) (y (nx i)) - level (b+1) (y i)) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul, levels _ _ (hw i)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, sum_sub_distrib, levels _ _ (hv _), levels _ _ (hv _)]

theorem area_bound (h : Step x y) (inj : Function.Injective (fun i => (x i,y i)))
    (w : ℕ) (hw : ∀ i, x i ≤ w) (hv : ∀ i, y i ≤ w)
    (lo hi : ℕ → ℕ)
    (hb : ∀ b < w, lo b ≤ hi b ∧ hi b ≤ w)
    (hr : ∀ i, lo (y i) ≤ x i ∧ x i ≤ hi (y i)) :
    form (fun i => x i) (fun i => y i) ≤
      ∑ b ∈ range w, ((hi b:ℤ)-lo b) := by
  rw [← total w hw hv]
  refine sum_le_sum fun b eb => ?_
  obtain ⟨h₁,h₂⟩ := hb b (mem_range.mp eb)
  exact row_bound h inj w b _ _ hw (h₁.trans h₂) h₂ h₁ (fun i e => e ▸ hr i)

end GridLoop

/- The only edge between the two regions joins (24,6) and (25,6). -/

namespace Grid425

open Finset GridLoop

def validCell (x y : ℕ) : Bool :=
  decide (occupied x y = true →
    (side x y = true → x ≤ hi y) ∧
    (side x y = false → lo y ≤ x) ∧
    (x < 35 → occupied (x+1) y = true → side x y ≠ side (x+1) y → x = 24 ∧ y = 6) ∧
    (y < 35 → occupied x (y+1) = true → side x y = side x (y+1)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem cell_check : (List.range 36).all (fun x => (List.range 36).all (validCell x)) = true := by
  decide +kernel

def Mem (x y : ℕ) := x ≤ 35 ∧ y ≤ 35 ∧ occupied x y = true

theorem cell {x y : ℕ} (h : Mem x y) :
    (side x y = true → x ≤ hi y) ∧
    (side x y = false → lo y ≤ x) ∧
    (x < 35 → occupied (x+1) y = true → side x y ≠ side (x+1) y → x = 24 ∧ y = 6) ∧
    (y < 35 → occupied x (y+1) = true → side x y = side x (y+1)) := by
  obtain ⟨hx,hy,ho⟩ := h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp cell_check x (List.mem_range.mpr (by omega)))
    y (List.mem_range.mpr (by omega))
  unfold validCell at hc
  exact of_decide_eq_true hc ho

theorem bridge {x y u v : ℕ} (h : Mem x y) (g : Mem u v)
    (d : Nat.dist x u + Nat.dist y v = 1) (s : side x y ≠ side u v) :
    ((x,y) = (24,6) ∧ (u,v) = (25,6)) ∨ ((x,y) = (25,6) ∧ (u,v) = (24,6)) := by
  unfold Nat.dist at d
  have hh : (u = x+1 ∧ v = y) ∨ (x = u+1 ∧ y = v) ∨
      (u = x ∧ v = y+1) ∨ (x = u ∧ y = v+1) := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := (cell h).2.2.1 g.1 g.2.2 s
    exact .inl ⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := (cell g).2.2.1 h.1 h.2.2 (Ne.symm s)
    exact .inr ⟨rfl,rfl⟩
  · exact (s ((cell h).2.2.2 g.2.1 g.2.2)).elim
  · exact (s ((cell g).2.2.2 h.2.1 h.2.2).symm).elim

variable {L : ℕ} {x y : Fin L → ℕ}

theorem next_val (hl : 4 ≤ L) (i : Fin L) : (nx i).val = (i.val+1) % L := by
  have := i.neZero
  rw [nx, finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega)]

theorem no_two (hl : 4 ≤ L) (i : Fin L) : nx (nx i) ≠ i := by
  intro he
  have := congrArg Fin.val he
  rw [next_val hl,next_val hl,Nat.mod_add_mod] at this
  by_cases h : i.val+1+1 < L
  · rw [Nat.mod_eq_of_lt h] at this
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem same_side (hl : 4 ≤ L) (mem : ∀ i, Mem (x i) (y i))
    (h : Step x y) (inj : Function.Injective (fun i => (x i,y i))) (i j : Fin L) :
    side (x i) (y i) = side (x j) (y j) := by
  apply constant_of_step (fun k => side (x k) (y k))
  intro k
  by_contra hk
  have e := bridge (mem k) (mem (nx k)) (h k) hk
  let f (l : Fin L) : ℤ := if side (x l) (y l) then 1 else 0
  have hf : ∀ l, l ≠ k → f (nx l) - f l = 0 := by
    intro l ne
    have eq : side (x l) (y l) = side (x (nx l)) (y (nx l)) := by
      by_contra hn
      have t := bridge (mem l) (mem (nx l)) (h l) hn
      rcases e with e|e <;> rcases t with t|t
      · exact ne (inj (t.1.trans e.1.symm))
      · exact no_two hl k (by rw [← inj (t.1.trans e.2.symm), inj (t.2.trans e.1.symm)])
      · exact no_two hl k (by rw [← inj (t.1.trans e.2.symm), inj (t.2.trans e.1.symm)])
      · exact ne (inj (t.1.trans e.1.symm))
    simp [f,eq]
  have hs : ∑ l, (f (nx l) - f l) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp nx f, sub_self]
  rw [sum_eq_single k (fun l _ => hf l) (by simp)] at hs
  apply hk
  unfold f at hs
  split_ifs at hs <;> simp_all

end Grid425

namespace Grid425
open Finset GridLoop

theorem bnd (b : ℕ) (hb : b < 35) : hi b ≤ 35 ∧ lo b ≤ 35 := by
  have e : (List.range 35).all (fun t => decide (hi t ≤ 35 ∧ lo t ≤ 35)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e b (List.mem_range.mpr hb))

theorem sums : (∑ b ∈ range 35, ((hi b:ℤ)-0)) = 638 ∧
    (∑ b ∈ range 35, ((35:ℤ)-lo b)) = 515 := by
  decide +kernel

theorem bound {L : ℕ} (hl : 4 ≤ L) {x y : Fin L → ℕ} (mem : ∀ i, Mem (x i) (y i))
    (h : Step x y) (inj : Function.Injective (fun i => (x i,y i))) :
    form (fun i => x i) (fun i => y i) ≤ 638 := by
  let j : Fin L := ⟨0,by omega⟩
  have hw := fun i => (mem i).1
  have hv := fun i => (mem i).2.1
  cases hs : side (x j) (y j) with
  | false =>
    have hh := area_bound h inj 35 hw hv lo (fun _ => 35)
      (fun b hb => ⟨(bnd b hb).2,le_rfl⟩)
      (fun i => ⟨(cell (mem i)).2.1 ((same_side hl mem h inj i j).trans hs),hw i⟩)
    exact hh.trans (sums.2.le.trans (by decide))
  | true =>
    have hh := area_bound h inj 35 hw hv (fun _ => 0) hi
      (fun b hb => ⟨Nat.zero_le _,(bnd b hb).1⟩)
      (fun i => ⟨Nat.zero_le _,(cell (mem i)).1 ((same_side hl mem h inj i j).trans hs)⟩)
    exact hh.trans sums.1.le

theorem impossible {L : ℕ} (hl : 4 ≤ L) (x y : ℕ → ℕ)
    (mem : ∀ i : ℕ, i < L → Mem (x i) (y i))
    (step : ∀ i : ℕ, i < L →
      Nat.dist (x i) (x ((i+1) % L)) + Nat.dist (y i) (y ((i+1) % L)) = 1)
    (diff : ∀ i j : ℕ, i < j → j < L → (x i,y i) ≠ (x j,y j))
    (area : 36^2 + (∑ i ∈ range L, y i*x ((i+1) % L)) ≤
          ∑ i ∈ range L, x i*y ((i+1) % L)) : False := by
  let X (i : Fin L) := x i.val
  let Y (i : Fin L) := y i.val
  have h : Step X Y := by
    intro i
    unfold X Y
    rw [next_val hl]
    exact step i i.isLt
  have inj : Function.Injective (fun i => (X i,Y i)) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact (diff i j hij j.isLt e).elim
    · exact Fin.ext hij
    · exact (diff j i hij i.isLt e.symm).elim
  have b := bound hl (x := X) (y := Y) (fun i => mem _ i.isLt) h inj
  have f := flip h (fun p => (p:ℤ)) (fun p => (p:ℤ))
  unfold form at b f
  simp only [mul_sub, sum_sub_distrib, X, Y, next_val hl] at b f
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at area
  have a : (36:ℤ)^2 + (∑ i : Fin L, (y i:ℤ)*x ((i.val+1) % L)) ≤
          ∑ i : Fin L, (x i:ℤ)*y ((i.val+1) % L) := by exact_mod_cast area
  have t : (∑ i : Fin L, (y i:ℤ)*x i) = ∑ i : Fin L, (x i:ℤ)*y i :=
    sum_congr rfl (fun i _ => mul_comm _ _)
  rw [t] at f
  omega

end Grid425

theorem Conjectures.Cuts.Refute03063f26b93ebd2fb5f6ef66 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let m := 2*(Nat.sqrt n/(2*k))
      let r := fun p : ℕ => ((Finset.range (p+1)).filter Nat.Prime).card % m
      let P := (Finset.range (n/2)).filter (fun p => 5 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (n-p))
      let G := P.image (fun p => (r p,r (n-p)))
      ∃ L : ℕ, 4 ≤ L ∧ L ≤ 10*m ∧ ∃ x y : ℕ → ℕ,
        (∀ i : ℕ, i < L → (x i,y i) ∈ G ∧
          Nat.dist (x i) (x ((i+1) % L)) + Nat.dist (y i) (y ((i+1) % L)) = 1) ∧
        (∀ i j : ℕ, i < j → j < L → (x i,y i) ≠ (x j,y j)) ∧
        m^2 + (∑ i ∈ Finset.range L, y i*x ((i+1) % L)) ≤
          ∑ i ∈ Finset.range L, x i*y ((i+1) % L)) := by
  classical
  intro claim
  have hc := claim 425042 (by decide) ⟨212521,by decide⟩
  have hm : 2*(Nat.sqrt 425042/(2*Nat.log 2 425042)) = 36 := by decide +kernel
  dsimp only at hc
  rw [hm] at hc
  obtain ⟨L,hl,_,x,y,hs,hd,ha⟩ := hc
  refine Grid425.impossible hl x y ?_ (fun i hi => (hs i hi).2) hd ha
  intro i hi
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (hs i hi).1
  obtain ⟨hu,hlp,hp,hq⟩ := Finset.mem_filter.mp hp
  have hpp := Finset.mem_range.mp hu
  change (Grid425.r p, Grid425.r (425042-p)) = (x i,y i) at he
  rw [← (Prod.mk.inj he).1, ← (Prod.mk.inj he).2]
  exact ⟨Nat.le_of_lt_succ (Grid425.r_lt _), Nat.le_of_lt_succ (Grid425.r_lt _),
    Grid425.pair_mem p hlp hpp hp hq⟩
