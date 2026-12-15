import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Nat.Basic
import Mathlib.Init
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- LevelsArithmetic
section
namespace Erdos556.Levels

def pairs (m : ℕ) : ℕ := m * (m - 1) / 2

private def entry (data i : ℕ) : ℕ := (data / 1000^i) % 1000

def p6 : ℕ → ℕ := entry
  257248240232224216208201193185178171163156149142135129122116109103097091085079073068062057052047042038033029025021017014010006003001000000

def p8 : ℕ → ℕ := entry
  292281270260250240231221211202193184176167159151142135128120113106098092086080074069062057052049043038033029025022021015010006003001000000

def p10 : ℕ → ℕ := entry
  299289279270260249240230220211203196187177169160151144137131123115109102095088083081073064058053048044039037036028021015010006003001000000

def p12 : ℕ → ℕ := entry
  316305296287277267257248238227217208201194184174167160154145136128123121111100092086080074069063058056055045036028021015010006003001000000

def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem extract {f : ℕ → Bool} {m i : ℕ} (h : allTo f m = true) (le : i ≤ m) :
    f i = true := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)

private def baseCheck (m : ℕ) : Bool :=
  let x := p6 m + 1
  decide (pairs m < x) ||
    (decide (22 * m ≤ 20 * x) &&
      decide (22 * m * x + 12 * (m - 1) * m * m < 20 * x * x))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem baseTable : allTo baseCheck 45 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem baseBound (m e : ℕ) (hm : m ≤ 45) (he : e ≤ pairs m)
    (quad : 20 * e * e ≤ 22 * m * e + 12 * (m - 1) * m * m) : e ≤ p6 m := by
  have tab := extract baseTable hm
  simp only [baseCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  by_contra bad
  let x := p6 m + 1
  have inc : x ≤ e := by omega
  rcases tab with trivial | ⟨slope, gap⟩
  · omega
  · have right := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 20 inc)
    have left := Nat.mul_le_mul_right (e - x) slope
    rw [Nat.mul_sub, Nat.mul_sub] at left
    have a := Nat.mul_le_mul_left (22 * m) inc
    have b := Nat.mul_le_mul_left (20 * x) inc
    unfold x at *
    omega

def nearCheck (l : ℕ) (p q : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then decide (pairs M ≤ p M) else
  let m := M - l
  decide (q M ≤ p M) &&
    decide (pairs l + p (m - 1) + l + m - 1 ≤ p M) &&
    allTo (fun u => decide (pairs l + p u + 2 * m ≤ p M + u)) m

def cut (budget target a d sub one zh : ℕ) : Bool :=
  decide (budget + sub + 2 * one + zh + (d + 1) * a < (d + 2) * (target + 1)) ||
  decide (budget + sub + one + d * a < (d + 1) * (target + 1)) ||
  (decide (1 ≤ d) && decide (budget + sub + (d - 1) * a < d * (target + 1)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutSound {budget target a d sub one zh E A : ℕ}
    (ha : A ≤ a) (h0 : d * E + A ≤ budget + sub)
    (h1 : (d + 1) * E + A ≤ budget + sub + one)
    (h2 : (d + 2) * E + A ≤ budget + sub + 2 * one + zh)
    (hc : cut budget target a d sub one zh = true) : E + A ≤ target := by
  by_contra bad
  have inc : target + 1 ≤ E + A := by omega
  simp only [cut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((c | c) | ⟨hd, c⟩)
  · have u := Nat.mul_le_mul_left (d + 2) inc
    have v := Nat.mul_le_mul_left (d + 1) ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    rw [Nat.add_mul _ _ A] at v
    omega
  · have u := Nat.mul_le_mul_left (d + 1) inc
    have v := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    omega
  · have u := Nat.mul_le_mul_left d inc
    have v := Nat.mul_le_mul_left (d - 1) ha
    rw [Nat.mul_add _ E A] at u
    rw [Nat.sub_mul _ _ A] at v
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near8 : allTo (nearCheck 6 p8 p6) 45 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near10 : allTo (nearCheck 8 p10 p8) 45 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem near12 : allTo (nearCheck 10 p12 p10) 45 = true := by decide +kernel

def tailCheck (budget target a one zh step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, sub => cut budget target a d sub one zh
  | r + 1, d, sub =>
    cut budget target a d sub one zh ||
      tailCheck budget target a one zh step r (d + 1) (sub + step)

def tree (p : ℕ → ℕ) (l m target low tail z h : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, alpha, d, sub =>
    let a := alpha + tail
    decide (p m + a ≤ target) ||
      tailCheck (l * m) target a (p z + z * (m - z - h)) (z * h) (p (m - 1)) tail d sub
  | r + 1, top, alpha, d, sub =>
    let a := alpha + (r + 1) * top + tail
    decide (p m + a ≤ target) ||
      cut (l * m) target a d sub (p z + z * (m - z - h)) (z * h) ||
      allTo (fun t => decide (t < low) ||
        tree p l m target low tail z h r t (alpha + t) (d + 1) (sub + p (m - t))) top

def profileCheck (l : ℕ) (p : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then true else
  let m := M - l
  let target := p M - (pairs l - (l - 4))
  allTo (fun b =>
    if b = 1 ∨ l / 2 < b then
      let low := if b = 1 then 0 else 1
      let cap := min (l / 2) (l + 1 - b)
      let tail := b - cap
      allTo (fun y =>
        decide (y < low) || decide (cap * y + tail + p m ≤ target) ||
        if cap = 1 then
          tree p l m target low tail (m - y) 1 0 y y 0 0
        else
          allTo (fun x => decide (x < low) ||
            tree p l m target low tail (m - y) x (cap - 2) x (y + x) 1 (p (m - x))) y) m
    else true) l

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checkedSucc {f : ℕ → Bool} {m : ℕ} (x : f (m + 1) = true)
    (xs : allTo f m = true) : allTo f (m + 1) = true := by
  rw [allTo, x, xs]; rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem profiles8_45 : allTo (profileCheck 6 p8) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem profiles10_45 : allTo (profileCheck 8 p10) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem profiles12_45 : allTo (profileCheck 10 p12) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel

end Erdos556.Levels
end

-- EightStart
section
namespace Erdos556.EvenLarge

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem marked_contradiction (d b E : Rat) (hd : 33 ≤ d) (hb : b < 5 * d)
    (he : d * (d - 6) ≤ E) (hu : E * (E - 3 * b) ≤ 2 * d * (d - 1) * b) : False := by
  have dp : 0 < d := by grind
  have u : d * (d - 21) ≤ E - 3 * b := by grind
  have v : 0 ≤ d * (d - 21) := Rat.mul_nonneg (by grind) (by grind)
  have hL := Rat.mul_le_mul_of_nonneg_right he v
  have hM := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ E by grind)
  have hR := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hb)
    (show 0 ≤ 2 * d * (d - 1) from Rat.mul_nonneg (by grind) (by grind))
  have gap : 10 * (d - 1) < (d - 6) * (d - 21) := by
    have sq : 0 ≤ (d - 33) * (d - 33) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have final := Rat.mul_lt_mul_of_pos_left gap (Rat.mul_pos dp dp)
  grind

end Erdos556.EvenLarge
end

-- EvenLarge
section
namespace Erdos556.EvenLarge

def P (n l : Rat) : Rat :=
  (15 - 6 * n) * l^2 + (8 * n^2 - 70 * n + 53) * l - 48 * n^2 + 12 * n + 18

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eight (n : Rat) (hn : 50 ≤ n) :
    0 < P n 8 + 6 * (2 * n + 1) * ((4 * n - 3 - 1) / 6 - 2 * 8 + 1) := by
  unfold P
  have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
  grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem lower (n l : Rat) (hn : 50 ≤ n) (hl : 10 ≤ l) (hu : l ≤ n - 2) :
    0 < P n l := by
  have atTen : 0 < P n 10 := by
    unfold P
    have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have slope : 0 ≤ (15 - 6 * n) * (l + 10) + (8 * n^2 - 70 * n + 53) := by
    have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
    have j :=
      Rat.mul_nonneg (show 0 ≤ 6 * n - 15 by grind) (show 0 ≤ n - 2 - l by grind)
    grind
  have rise := Rat.mul_nonneg (show 0 ≤ l - 10 by grind) slope
  unfold P at *
  grind

end Erdos556.EvenLarge
end

-- CycleGap
section
namespace Erdos556

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem two_step_gap (P : ℕ → Prop) {n a : ℕ} (lt : a < n)
    (par : a % 2 = n % 2) (ha : P a) (hn : ¬P n) :
    ∃ l, a ≤ l ∧ l + 2 ≤ n ∧ l % 2 = a % 2 ∧ P l ∧ ¬P (l + 2) := by
  by_contra no
  have walk (k : ℕ) (limit : a + 2 * k ≤ n) : P (a + 2 * k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      by_contra stop
      exact no ⟨a + 2 * k, by omega, by omega, by omega, ih (by omega), stop⟩
  have last : a + 2 * ((n - a) / 2) = n := by omega
  have h := walk ((n - a) / 2) (by omega)
  rw [last] at h
  exact hn h

end Erdos556
end

-- Foundation
section
namespace Erdos556

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- LevelsBridge
section
namespace Erdos556.Levels

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => prefixSum f d + f (d+1)

def cost (p H : Nat → Nat) (m : Nat) := prefixSum (fun i => p (m-H i))

structure Profile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ l/2 < b
  ceiling : b ≤ l
  cap : c = min (l/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m

variable {p H L : Nat → Nat} {l m E A b c t low : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sumMono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem levelSum (a : Profile p H L l m E A b c t low) {d : Nat} (hd : d < c+t) :
    d*E ≤ prefixSum L d + cost p H m d := by
  induction d with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' := a.levels (i+1) (by omega) hd
    rw [Nat.succ_mul, prefixSum, show cost p H m (i+1) = cost p H m i + p (m-H (i+1)) from rfl]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem profilePrune (a : Profile p H L l m E A b c t low)
    {d bound T : Nat} (hd : d < c+t) (ha : A ≤ bound)
    (hc : cut (l*m) T bound d (cost p H m d)
      (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1)) ((m-H 0)*H 1) = true) :
    E+A ≤ T := by
  have r := levelSum a hd
  have u := sumMono L (show d ≤ c+t-1 by omega)
  have v := a.budget
  have w := a.first
  have x := a.twice
  apply cutSound ha _ _ _ hc
  · omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul, Nat.succ_mul]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem tailSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+1+n = c+t) (hstart : c ≤ d+1)
    (hc : tailCheck (l*m) T A (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1))
       ((m-H 0)*H 1) (p (m-1)) n d (cost p H m d) = true) : E+A ≤ T := by
  induction n generalizing d with
  | zero => exact profilePrune a (d := d) (by omega) (Nat.le_refl A) (by simpa [tailCheck] using hc)
  | succ n ih =>
    rw [tailCheck, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact profilePrune a (d := d) (by omega) (Nat.le_refl A) hc
    · have he : cost p H m (d+1) = cost p H m d + p (m-1) := by
        change cost p H m d + p (m-H (d+1)) = _
        rw [a.ones _ hstart (by omega)]
      apply ih (d := d+1) (by omega) (by omega)
      rw [he]; exact hc

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem areaBound (a : Profile p H L l m E A b c t low)
    {d n : Nat} (hd : d+n+1 = c) :
    A ≤ H 0 + prefixSum H d + n * H d + t := by
  induction n generalizing d with
  | zero =>
    have hu : c-1 = d := by omega
    simp only [a.area, hu, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ n ih =>
    have h := ih (d := d+1) (by omega)
    rw [prefixSum] at h
    have r := a.mono d
    have u := Nat.mul_le_mul_left n r
    rw [Nat.succ_mul]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem treeSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+n+1 = c)
    (hc : tree p l m T low t (m-H 0) (H 1) n (H d) (H 0 + prefixSum H d)
      d (cost p H m d) = true) : E+A ≤ T := by
  have hA := areaBound a hd
  have hE := a.outside
  induction n generalizing d with
  | zero =>
    have he : c-1 = d := by omega
    have he' := a.area
    rw [he] at he'
    rw [tree, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [decide_eq_true_eq] at hc; omega
    · rw [← he'] at hc
      exact tailSound a (d := d) (n := t) (by omega) (by omega) hc
  | succ n ih =>
    simp only [tree, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | hc
    · omega
    · exact profilePrune a (d := d) (by omega) hA hc
    · have u := extract hc (a.mono d)
      rw [Bool.or_eq_true, decide_eq_true_eq] at u
      rcases u with u | u
      · have := a.floorH (d+1) (by omega); omega
      · have hd' : (d+1)+n+1 = c := by omega
        apply ih hd' _ (areaBound a hd')
        rw [prefixSum, ← Nat.add_assoc]
        exact u

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem profileBound (a : Profile p H L l m E A b c t low) (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hc : profileCheck l p (l+m) = true) :
    E+A ≤ p (l+m) - (pairs l - (l-4)) := by
  simp only [profileCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left] at hc
  have u := extract hc a.ceiling
  simp only [if_pos a.sentinel, ← a.lower, ← a.cap, ← a.tail] at u
  have v := extract u a.size
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at v
  have hb := a.ceiling
  have hcap := a.cap
  have htail := a.tail
  have hsent := a.sentinel
  have hcpos : 1 ≤ c := by omega
  rcases v with (v | v) | v
  · have := a.floorH 0 hcpos; omega
  · have r := areaBound a (d := 0) (n := c-1) (by omega)
    have e : c * H 0 = (c-1)*H 0 + H 0 := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos] using Nat.succ_mul (c-1) (H 0)
    rw [prefixSum] at r
    have := a.outside
    omega
  · split at v
    next he =>
      have h1 := a.ones 1 (by omega) (by omega)
      rw [← h1] at v
      exact treeSound a (d := 0) (n := 0) (by omega) v
    next he =>
      have w := extract v (a.mono 0)
      rw [Bool.or_eq_true, decide_eq_true_eq] at w
      rcases w with w | w
      · have := a.floorH (0+1) (by omega); omega
      · apply treeSound a (d := 1) (n := c-2) (by omega)
        simpa [prefixSum, cost] using w

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem stepBound {q : Nat → Nat} {G : Nat} (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hn : nearCheck l p q (l+m) = true) (hc : profileCheck l p (l+m) = true)
    (branches : G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))) : G ≤ p (l+m) := by
  simp only [nearCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hq, hu⟩, hall⟩ := hn
  rcases branches with h | h | ⟨u, hum, h⟩ | ⟨H', L', E', A', b', c', t', low', r, h⟩
  · omega
  · omega
  · have e := extract hall hum
    rw [decide_eq_true_eq] at e; omega
  · have e := profileBound r hl hm hc
    omega

def Cases (l m : Nat) (p q : Nat → Nat) (G : Nat) : Prop :=
  G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))

def Reduction (l : Nat) (p q : Nat → Nat) (F : Nat → Nat → Prop) : Prop :=
  (∀ M G, F M G → G ≤ pairs M) ∧
  (∀ m G, 2 ≤ m → l+m ≤ 45 → F (l+m) G →
     (∀ u e, u ≤ m → F u e → e ≤ p u) → Cases l m p q G)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem familyBound {F : Nat → Nat → Prop} {q : Nat → Nat}
    (hl : 6 ≤ l) (hn : allTo (nearCheck l p q) 45 = true)
    (hc : allTo (profileCheck l p) 45 = true) (hr : Reduction l p q F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p M := by
  induction M using Nat.strongRecOn generalizing G with
  | ind M ih =>
    by_cases hs : M < l+2
    · have h := extract hn hm
      simp only [nearCheck, if_pos hs, decide_eq_true_eq] at h
      exact Nat.le_trans (hr.1 M G hg) h
    · let x := M-l
      have he : M = l+x := by omega
      have hmx : l+x ≤ 45 := by omega
      have hx : 2 ≤ x := by omega
      rw [he] at hg ⊢
      apply stepBound hl hx (extract hn hmx) (extract hc hmx)
      exact hr.2 x G hx hmx hg fun u e hu hu' => ih u (by omega) e (by omega) hu'

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem family8 {F : Nat → Nat → Prop} (hr : Reduction 6 p8 p6 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p8 M :=
  familyBound (by decide) near8 profiles8_45 hr M G hm hg

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem family10 {F : Nat → Nat → Prop} (hr : Reduction 8 p10 p8 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p10 M :=
  familyBound (by decide) near10 profiles10_45 hr M G hm hg

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem family12 {F : Nat → Nat → Prop} (hr : Reduction 10 p12 p10 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p12 M :=
  familyBound (by decide) near12 profiles12_45 hr M G hm hg

end Erdos556.Levels
end

-- EvenMidFirst
section
namespace Erdos556.Mid
open Levels

def lookup (code i : Nat) := (code >>> (14*i)) % 16384

def toll (l m t b j : Nat) :=
  l*m + t*(b-1-t) + t*max t (m-(if b=1 then 0 else 1)-j-t)

def raw (l m b j : Nat) :=
  m + (min (l/2) (l+1-b) - 1)*j + (b-1)

def profile (l m t k : Nat) :=
  allTo (fun b => if b = 1 ∨ l/2 < b then
    allTo (fun j => decide (m < (if b=1 then 0 else 1)+j ∨
      raw l m b j ≤ k ∨ toll l m t b j < (t+1)*(k+1))) m else true) l

def coarse (l m t : Nat) :=
  l*m + t*(l-1-t) + t*max t (m-t)

def opt (code aux M l : Nat) :=
  let m := M-l
  let entry := lookup aux (M*8+l/2-3)
  let t := max (l/2-1) (lookup code m / m) + entry % 2
  let k := if aux=0 then coarse l m t / (t+1) else entry/2
  decide (l/2 ≤ t+1) &&
  (decide (coarse l m t < (t+1)*(k+1)) || profile l m t k) &&
  decide (pairs l + lookup code (m-1) + l + m - 1 ≤ lookup code M) &&
  allTo (fun u => decide (pairs l + lookup code u + 2*m - u ≤ lookup code M ∧
    pairs l - (l-4) + lookup code u + t*(m-u) + k ≤ lookup code M)) m

def row (n code aux M : Nat) :=
  let e := lookup code M + 1
  decide (pairs M ≤ lookup code M) ||
    (decide (4*M*e + 2*(M-1)*M*M < 4*e*e) &&
      allTo (fun h => if 3 ≤ h ∧ 2*h ≤ M ∧ 2*h+2 ≤ n then opt code aux M (2*h)
        else true) (n/2))

def certificate (n code aux : Nat) := allTo (row n code aux) (4*n-3)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem base_sound {M E p : Nat}
    (cap : 4*M*(p+1)+2*(M-1)*M*M < 4*(p+1)*(p+1))
    (bound : 4*E*E ≤ 4*M*E + 2*(M-1)*M*M) : E ≤ p := by
  apply Nat.le_of_not_gt; intro h
  have hp : p+1 ≤ E := by omega
  have lhs : 4*M < 4*(p+1) := Nat.lt_of_mul_lt_mul_right
    (show 4*M*(p+1) < 4*(p+1)*(p+1) by omega)
  have step := Nat.mul_le_mul_right (E-(p+1)) (Nat.le_of_lt lhs)
  rw [Nat.mul_sub,Nat.mul_sub] at step
  have m1 := Nat.mul_le_mul_left (4*M) hp
  have m2 := Nat.mul_le_mul_left (4*(p+1)) hp
  have m3 := Nat.mul_le_mul_right E (Nat.mul_le_mul_left 4 hp)
  omega

structure Contact (l m A K b j t : Nat) : Prop where
  select : b = 1 ∨ l/2 < b
  top : b ≤ l
  other : (if b=1 then 0 else 1)+j ≤ m
  rawBound : A ≤ raw l m b j
  weighted : (t+1)*A ≤ toll l m t b j + (t+1)*K

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem contact_sound {l m A K b j t k : Nat} (c : Contact l m A K b j t)
    (chk : coarse l m t < (t+1)*(k+1) ∨ profile l m t k = true) :
    A ≤ k+K := by
  have ht : A ≤ raw l m b j := c.rawBound
  suffices A ≤ k ∨ toll l m t b j < (t+1)*(k+1) by
    rcases this with h|h
    · omega
    · have h1 := c.weighted
      have h2 : (t+1)*A < (t+1)*(k+1+K) := by rw [Nat.mul_add];omega
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
  rcases chk with h|h
  · right
    apply Nat.lt_of_le_of_lt _ h
    unfold toll coarse
    have := c.top
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      (Nat.mul_le_mul_left _ (by omega))
  · have e := extract h c.top
    rw [if_pos c.select] at e
    have u := c.other
    have h' := extract e (show j ≤ m by omega)
    rw [decide_eq_true_eq] at h'
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem opt_sound {code aux M l E : Nat}
    (ok : opt code aux M l = true)
    (branches : let p := lookup code
                let m := M-l
                E ≤ pairs l + p (m-1) + l + m - 1 ∨
                (∃ i ≤ m, E ≤ pairs l + p i + 2*m - i) ∨
                (∀ t, l/2 ≤ t+1 → ∃ u ≤ m, ∃ A K b j,
                    Contact l m A K b j t ∧ E + K ≤ pairs l - (l-4) + p u + t*(m-u) + A)) :
    E ≤ lookup code M := by
  simp only [opt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ht,ok⟩,hnear⟩,us⟩ := ok
  rcases branches with e|⟨i,hi,e⟩|e
  · omega
  · have h := extract us hi
    rw [decide_eq_true_eq] at h
    omega
  · obtain ⟨u,hu,A,K,b,j,ct,h⟩ := e _ ht
    have h1 := extract us hu
    rw [decide_eq_true_eq] at h1
    have h2 := contact_sound ct ok
    omega
def code14 : Nat := 10619285163140807871876080858513767985014177206240225957831836916450197397331698993136877825319673560163750264646131100981339972234143047776284281530039168895495949394904665708086669679848736253221850020744094841069304199249920
def aux14 : Nat := 59902926018337364498334051401861989098127371708129527527104625676450890778984052381617157537282673740661324054098665863081987667820039321039199937279110059605625812142776134615134975529802213071788870690315813840846400387843475955672987043863522781952043765384478244239809245912074203152376198640631136425023406285345556323439904959986580499845777322853206266257905599332389064972686623591931715760453619417282329783300316921614621083004010171117000292163256477645071616854481485248971438798055783217918875122610710611054037991069054919695856948702103341356913699839287970386099594427995561589907839329550040654389844654555434572699927493861039669026396258433361139454948507486242083442016048221432132050618947956674505804756977738914642894418424417063413316863726173835288260431537024708037424485850114700072767325362079448578885143092832172062179893529231973387264274175925878182869933923423005452722723061966322158660774634271883737293388075242578730325382636560101897054805452000897798138704427890150264739442912333273077230090202513245758748918857732239577751632706114621697291177871546163275125711182254619949644371927952913000216854985586658716394054685408456440092697632814246050577638967936219232313315098821794947420951249988792356515468918543135209210347896174219047625750914577894032423846407404218812609740719992614826772452057085211598282899827949737112278800087666240914714424860156278316426540856503479072464992215024058329599181461916837727339407774517398575830154472471001043275210360397383667401871550130279442074519470633296822086109264233164720313674575781723782921993133765898523569607327738661998011281177176374175197397701819391905509570285959810643148520531810395249886266952494881983457071886667721427882840563457576286760414106137266029862589294369775493242958083138143649792
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_0 : allTo (row 14 code14 aux14) 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_1 : allTo (row 14 code14 aux14) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_0⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_2 : allTo (row 14 code14 aux14) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_1⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_3 : allTo (row 14 code14 aux14) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_2⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_4 : allTo (row 14 code14 aux14) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_3⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_5 : allTo (row 14 code14 aux14) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_4⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_6 : allTo (row 14 code14 aux14) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_5⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_7 : allTo (row 14 code14 aux14) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_6⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_8 : allTo (row 14 code14 aux14) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_7⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_9 : allTo (row 14 code14 aux14) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_8⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_10 : allTo (row 14 code14 aux14) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_9⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_11 : allTo (row 14 code14 aux14) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_10⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_12 : allTo (row 14 code14 aux14) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_11⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_13 : allTo (row 14 code14 aux14) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_12⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_14 : allTo (row 14 code14 aux14) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_13⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_15 : allTo (row 14 code14 aux14) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_14⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_16 : allTo (row 14 code14 aux14) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_15⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_17 : allTo (row 14 code14 aux14) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_16⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_18 : allTo (row 14 code14 aux14) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_17⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_19 : allTo (row 14 code14 aux14) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_18⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_20 : allTo (row 14 code14 aux14) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_19⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_21 : allTo (row 14 code14 aux14) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_20⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_22 : allTo (row 14 code14 aux14) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_21⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_23 : allTo (row 14 code14 aux14) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_22⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_24 : allTo (row 14 code14 aux14) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_23⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_25 : allTo (row 14 code14 aux14) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_24⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_26 : allTo (row 14 code14 aux14) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_25⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_27 : allTo (row 14 code14 aux14) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_26⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_28 : allTo (row 14 code14 aux14) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_27⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_29 : allTo (row 14 code14 aux14) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_28⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_30 : allTo (row 14 code14 aux14) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_29⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_31 : allTo (row 14 code14 aux14) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_30⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_32 : allTo (row 14 code14 aux14) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_31⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_33 : allTo (row 14 code14 aux14) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_32⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_34 : allTo (row 14 code14 aux14) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_33⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_35 : allTo (row 14 code14 aux14) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_34⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_36 : allTo (row 14 code14 aux14) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_35⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_37 : allTo (row 14 code14 aux14) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_36⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_38 : allTo (row 14 code14 aux14) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_37⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_39 : allTo (row 14 code14 aux14) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_38⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_40 : allTo (row 14 code14 aux14) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_39⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_41 : allTo (row 14 code14 aux14) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_40⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_42 : allTo (row 14 code14 aux14) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_41⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_43 : allTo (row 14 code14 aux14) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_42⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_44 : allTo (row 14 code14 aux14) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_43⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_45 : allTo (row 14 code14 aux14) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_44⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_46 : allTo (row 14 code14 aux14) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_45⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_47 : allTo (row 14 code14 aux14) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_46⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_48 : allTo (row 14 code14 aux14) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_47⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_49 : allTo (row 14 code14 aux14) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_48⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_50 : allTo (row 14 code14 aux14) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_49⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_51 : allTo (row 14 code14 aux14) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_50⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_52 : allTo (row 14 code14 aux14) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_51⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14_53 : allTo (row 14 code14 aux14) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_52⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert14 : certificate 14 code14 aux14 = true := cert14_53
def code16 : Nat := 71115444628175460802600138503931874279331729777653501855382360939624527322694181675420531802910188768938237577516145077182661036187556769936388295031210753947836981929252547879523504540372058494093330451148138249549387484521628250275145299521797899531401035776
def aux16 : Nat := 618446447875949897543763906342147375689494545066506025328078722216279919374009267817324231198128170721054530237470025810096931933046750174157947544266426722670227592895461336591084184952543081163780235095651780934292947349860124391605747887698996127083503165782695598790845791445962030973185270041664213929358133137167583601722526636222435786269083570336770843049112479574824533157814533763185832390873798044745542363548616453037578861065361036657700918047624364561995802530535681412739813857164608354982535435936959752915927787207583483073179070775440148643516342058278667867749894493711781564083492770654385140444045373446784309737670823652359206092729455752743972454947368008234197484183210348697692072184846649922919005902054019514559769934869077188882657377219307238736902361641879105158095193932776129179261357589686281562341956893111125107492776497820919819333391415727586175057448834402211194799661750445882258891586584953331657272773405163072268598272391300939032374242334061787282270116202910911486482243186717498462053007027357932244634895282235461816060898657666756884321229526175188522050252880106414875853933659717093473877583487733003900214720768840471153408697785531651315448050654825642902212218834401264678356755086761883949832455140002930863440831776703942805506412858439969663889057240072389330403191254938843842346862512315434590268850099685443192341527661888684844149437611259333509797380859554633705656022968445626952077070529488124948942372620113035667850335913601839609303615251736019882528702680177937164919978652018549034907952723912780577778299635170608523033457823286153818654483589845211698079865010018813937859422284554717987037840303263068386138306975753111688767112773586250357533665517047816829374484617199622658437926293384175094706783602562317071337224294787669158198655784151692162479574130580491368887622244476399042017103335470882142884509689904793304202028673444230477557502832737824290598897820180126636770034145738462542813726162762019297304911680972897844204221369570978703562001702374969212896167361113637643927294375422557471899648
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_0 : allTo (row 16 code16 aux16) 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_1 : allTo (row 16 code16 aux16) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_0⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_2 : allTo (row 16 code16 aux16) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_1⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_3 : allTo (row 16 code16 aux16) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_2⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_4 : allTo (row 16 code16 aux16) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_3⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_5 : allTo (row 16 code16 aux16) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_4⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_6 : allTo (row 16 code16 aux16) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_5⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_7 : allTo (row 16 code16 aux16) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_6⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_8 : allTo (row 16 code16 aux16) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_7⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_9 : allTo (row 16 code16 aux16) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_8⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_10 : allTo (row 16 code16 aux16) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_9⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_11 : allTo (row 16 code16 aux16) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_10⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_12 : allTo (row 16 code16 aux16) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_11⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_13 : allTo (row 16 code16 aux16) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_12⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_14 : allTo (row 16 code16 aux16) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_13⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_15 : allTo (row 16 code16 aux16) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_14⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_16 : allTo (row 16 code16 aux16) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_15⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_17 : allTo (row 16 code16 aux16) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_16⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_18 : allTo (row 16 code16 aux16) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_17⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_19 : allTo (row 16 code16 aux16) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_18⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_20 : allTo (row 16 code16 aux16) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_19⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_21 : allTo (row 16 code16 aux16) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_20⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_22 : allTo (row 16 code16 aux16) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_21⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_23 : allTo (row 16 code16 aux16) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_22⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_24 : allTo (row 16 code16 aux16) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_23⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_25 : allTo (row 16 code16 aux16) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_24⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_26 : allTo (row 16 code16 aux16) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_25⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_27 : allTo (row 16 code16 aux16) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_26⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_28 : allTo (row 16 code16 aux16) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_27⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_29 : allTo (row 16 code16 aux16) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_28⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_30 : allTo (row 16 code16 aux16) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_29⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_31 : allTo (row 16 code16 aux16) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_30⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_32 : allTo (row 16 code16 aux16) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_31⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_33 : allTo (row 16 code16 aux16) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_32⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_34 : allTo (row 16 code16 aux16) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_33⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_35 : allTo (row 16 code16 aux16) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_34⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_36 : allTo (row 16 code16 aux16) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_35⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_37 : allTo (row 16 code16 aux16) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_36⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_38 : allTo (row 16 code16 aux16) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_37⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_39 : allTo (row 16 code16 aux16) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_38⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_40 : allTo (row 16 code16 aux16) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_39⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_41 : allTo (row 16 code16 aux16) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_40⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_42 : allTo (row 16 code16 aux16) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_41⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_43 : allTo (row 16 code16 aux16) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_42⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_44 : allTo (row 16 code16 aux16) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_43⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_45 : allTo (row 16 code16 aux16) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_44⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_46 : allTo (row 16 code16 aux16) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_45⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_47 : allTo (row 16 code16 aux16) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_46⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_48 : allTo (row 16 code16 aux16) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_47⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_49 : allTo (row 16 code16 aux16) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_48⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_50 : allTo (row 16 code16 aux16) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_49⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_51 : allTo (row 16 code16 aux16) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_50⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_52 : allTo (row 16 code16 aux16) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_51⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_53 : allTo (row 16 code16 aux16) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_52⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_54 : allTo (row 16 code16 aux16) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_53⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_55 : allTo (row 16 code16 aux16) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_54⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_56 : allTo (row 16 code16 aux16) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_55⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_57 : allTo (row 16 code16 aux16) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_56⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_58 : allTo (row 16 code16 aux16) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_57⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_59 : allTo (row 16 code16 aux16) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_58⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_60 : allTo (row 16 code16 aux16) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_59⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16_61 : allTo (row 16 code16 aux16) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_60⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert16 : certificate 16 code16 aux16 = true := cert16_61
def code18 : Nat := 481525217450553375128919078663662598491824981261550668732937928610171484766485569342145075356193041903878329833884127213489392970498064152185966288318243390246940591350408393443453488818522927939117307277408950012841842637545978335025405244923795067376794850058210227161603572171967476281638912
def aux18 : Nat := 0
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_0 : allTo (row 18 code18 aux18) 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_1 : allTo (row 18 code18 aux18) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_0⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_2 : allTo (row 18 code18 aux18) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_1⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_3 : allTo (row 18 code18 aux18) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_2⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_4 : allTo (row 18 code18 aux18) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_3⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_5 : allTo (row 18 code18 aux18) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_4⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_6 : allTo (row 18 code18 aux18) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_5⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_7 : allTo (row 18 code18 aux18) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_6⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_8 : allTo (row 18 code18 aux18) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_7⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_9 : allTo (row 18 code18 aux18) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_8⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_10 : allTo (row 18 code18 aux18) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_9⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_11 : allTo (row 18 code18 aux18) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_10⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_12 : allTo (row 18 code18 aux18) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_11⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_13 : allTo (row 18 code18 aux18) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_12⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_14 : allTo (row 18 code18 aux18) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_13⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_15 : allTo (row 18 code18 aux18) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_14⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_16 : allTo (row 18 code18 aux18) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_15⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_17 : allTo (row 18 code18 aux18) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_16⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_18 : allTo (row 18 code18 aux18) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_17⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_19 : allTo (row 18 code18 aux18) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_18⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_20 : allTo (row 18 code18 aux18) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_19⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_21 : allTo (row 18 code18 aux18) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_20⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_22 : allTo (row 18 code18 aux18) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_21⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_23 : allTo (row 18 code18 aux18) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_22⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_24 : allTo (row 18 code18 aux18) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_23⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_25 : allTo (row 18 code18 aux18) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_24⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_26 : allTo (row 18 code18 aux18) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_25⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_27 : allTo (row 18 code18 aux18) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_26⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_28 : allTo (row 18 code18 aux18) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_27⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_29 : allTo (row 18 code18 aux18) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_28⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_30 : allTo (row 18 code18 aux18) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_29⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_31 : allTo (row 18 code18 aux18) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_30⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_32 : allTo (row 18 code18 aux18) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_31⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_33 : allTo (row 18 code18 aux18) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_32⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_34 : allTo (row 18 code18 aux18) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_33⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_35 : allTo (row 18 code18 aux18) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_34⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_36 : allTo (row 18 code18 aux18) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_35⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_37 : allTo (row 18 code18 aux18) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_36⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_38 : allTo (row 18 code18 aux18) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_37⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_39 : allTo (row 18 code18 aux18) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_38⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_40 : allTo (row 18 code18 aux18) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_39⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_41 : allTo (row 18 code18 aux18) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_40⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_42 : allTo (row 18 code18 aux18) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_41⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_43 : allTo (row 18 code18 aux18) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_42⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_44 : allTo (row 18 code18 aux18) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_43⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_45 : allTo (row 18 code18 aux18) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_44⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_46 : allTo (row 18 code18 aux18) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_45⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_47 : allTo (row 18 code18 aux18) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_46⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_48 : allTo (row 18 code18 aux18) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_47⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_49 : allTo (row 18 code18 aux18) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_48⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_50 : allTo (row 18 code18 aux18) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_49⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_51 : allTo (row 18 code18 aux18) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_50⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_52 : allTo (row 18 code18 aux18) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_51⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_53 : allTo (row 18 code18 aux18) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_52⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_54 : allTo (row 18 code18 aux18) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_53⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_55 : allTo (row 18 code18 aux18) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_54⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_56 : allTo (row 18 code18 aux18) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_55⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_57 : allTo (row 18 code18 aux18) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_56⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_58 : allTo (row 18 code18 aux18) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_57⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_59 : allTo (row 18 code18 aux18) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_58⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_60 : allTo (row 18 code18 aux18) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_59⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_61 : allTo (row 18 code18 aux18) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_60⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_62 : allTo (row 18 code18 aux18) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_61⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_63 : allTo (row 18 code18 aux18) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_62⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_64 : allTo (row 18 code18 aux18) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_63⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_65 : allTo (row 18 code18 aux18) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_64⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_66 : allTo (row 18 code18 aux18) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_65⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_67 : allTo (row 18 code18 aux18) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_66⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_68 : allTo (row 18 code18 aux18) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_67⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18_69 : allTo (row 18 code18 aux18) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_68⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert18 : certificate 18 code18 aux18 = true := cert18_69
def code20 : Nat := 3041074101015969208375830389827875580767527633432163272075028167614352616794054026932492229014455027231351585520951999251751302471623683221162205179473789562325628568783031672844323546124439653625617422847924224073719149581947142464226102517877534879576451196741952741684395235638889011678858827529760107229565923425253712723968
def aux20 : Nat := 0
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_0 : allTo (row 20 code20 aux20) 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_1 : allTo (row 20 code20 aux20) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_0⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_2 : allTo (row 20 code20 aux20) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_1⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_3 : allTo (row 20 code20 aux20) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_2⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_4 : allTo (row 20 code20 aux20) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_3⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_5 : allTo (row 20 code20 aux20) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_4⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_6 : allTo (row 20 code20 aux20) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_5⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_7 : allTo (row 20 code20 aux20) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_6⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_8 : allTo (row 20 code20 aux20) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_7⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_9 : allTo (row 20 code20 aux20) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_8⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_10 : allTo (row 20 code20 aux20) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_9⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_11 : allTo (row 20 code20 aux20) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_10⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_12 : allTo (row 20 code20 aux20) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_11⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_13 : allTo (row 20 code20 aux20) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_12⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_14 : allTo (row 20 code20 aux20) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_13⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_15 : allTo (row 20 code20 aux20) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_14⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_16 : allTo (row 20 code20 aux20) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_15⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_17 : allTo (row 20 code20 aux20) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_16⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_18 : allTo (row 20 code20 aux20) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_17⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_19 : allTo (row 20 code20 aux20) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_18⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_20 : allTo (row 20 code20 aux20) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_19⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_21 : allTo (row 20 code20 aux20) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_20⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_22 : allTo (row 20 code20 aux20) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_21⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_23 : allTo (row 20 code20 aux20) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_22⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_24 : allTo (row 20 code20 aux20) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_23⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_25 : allTo (row 20 code20 aux20) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_24⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_26 : allTo (row 20 code20 aux20) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_25⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_27 : allTo (row 20 code20 aux20) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_26⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_28 : allTo (row 20 code20 aux20) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_27⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_29 : allTo (row 20 code20 aux20) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_28⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_30 : allTo (row 20 code20 aux20) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_29⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_31 : allTo (row 20 code20 aux20) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_30⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_32 : allTo (row 20 code20 aux20) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_31⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_33 : allTo (row 20 code20 aux20) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_32⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_34 : allTo (row 20 code20 aux20) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_33⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_35 : allTo (row 20 code20 aux20) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_34⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_36 : allTo (row 20 code20 aux20) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_35⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_37 : allTo (row 20 code20 aux20) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_36⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_38 : allTo (row 20 code20 aux20) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_37⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_39 : allTo (row 20 code20 aux20) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_38⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_40 : allTo (row 20 code20 aux20) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_39⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_41 : allTo (row 20 code20 aux20) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_40⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_42 : allTo (row 20 code20 aux20) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_41⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_43 : allTo (row 20 code20 aux20) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_42⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_44 : allTo (row 20 code20 aux20) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_43⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_45 : allTo (row 20 code20 aux20) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_44⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_46 : allTo (row 20 code20 aux20) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_45⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_47 : allTo (row 20 code20 aux20) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_46⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_48 : allTo (row 20 code20 aux20) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_47⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_49 : allTo (row 20 code20 aux20) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_48⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_50 : allTo (row 20 code20 aux20) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_49⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_51 : allTo (row 20 code20 aux20) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_50⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_52 : allTo (row 20 code20 aux20) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_51⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_53 : allTo (row 20 code20 aux20) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_52⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_54 : allTo (row 20 code20 aux20) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_53⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_55 : allTo (row 20 code20 aux20) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_54⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_56 : allTo (row 20 code20 aux20) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_55⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_57 : allTo (row 20 code20 aux20) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_56⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_58 : allTo (row 20 code20 aux20) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_57⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_59 : allTo (row 20 code20 aux20) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_58⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_60 : allTo (row 20 code20 aux20) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_59⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_61 : allTo (row 20 code20 aux20) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_60⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_62 : allTo (row 20 code20 aux20) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_61⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_63 : allTo (row 20 code20 aux20) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_62⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_64 : allTo (row 20 code20 aux20) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_63⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_65 : allTo (row 20 code20 aux20) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_64⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_66 : allTo (row 20 code20 aux20) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_65⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_67 : allTo (row 20 code20 aux20) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_66⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_68 : allTo (row 20 code20 aux20) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_67⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_69 : allTo (row 20 code20 aux20) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_68⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_70 : allTo (row 20 code20 aux20) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_69⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_71 : allTo (row 20 code20 aux20) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_70⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_72 : allTo (row 20 code20 aux20) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_71⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_73 : allTo (row 20 code20 aux20) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_72⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_74 : allTo (row 20 code20 aux20) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_73⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_75 : allTo (row 20 code20 aux20) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_74⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_76 : allTo (row 20 code20 aux20) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_75⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20_77 : allTo (row 20 code20 aux20) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_76⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert20 : certificate 20 code20 aux20 = true := cert20_77
def code24 : Nat := 115690133087978183546193410634630408432401449877057435294746988901452845100629884652674054931768872985502186360873929769929058048699795586234487338706123749545176542303643346667811194591130413396723370936556851873579149560562447704016009220449668134127445276252480645885783649271617149869220677818442245098159037433425890857577462052167094268169672290050976374182752659761146451957644813783793664
def aux24 : Nat := 0
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_0 : allTo (row 24 code24 aux24) 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_1 : allTo (row 24 code24 aux24) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_0⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_2 : allTo (row 24 code24 aux24) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_1⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_3 : allTo (row 24 code24 aux24) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_2⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_4 : allTo (row 24 code24 aux24) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_3⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_5 : allTo (row 24 code24 aux24) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_4⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_6 : allTo (row 24 code24 aux24) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_5⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_7 : allTo (row 24 code24 aux24) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_6⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_8 : allTo (row 24 code24 aux24) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_7⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_9 : allTo (row 24 code24 aux24) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_8⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_10 : allTo (row 24 code24 aux24) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_9⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_11 : allTo (row 24 code24 aux24) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_10⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_12 : allTo (row 24 code24 aux24) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_11⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_13 : allTo (row 24 code24 aux24) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_12⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_14 : allTo (row 24 code24 aux24) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_13⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_15 : allTo (row 24 code24 aux24) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_14⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_16 : allTo (row 24 code24 aux24) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_15⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_17 : allTo (row 24 code24 aux24) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_16⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_18 : allTo (row 24 code24 aux24) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_17⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_19 : allTo (row 24 code24 aux24) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_18⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_20 : allTo (row 24 code24 aux24) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_19⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_21 : allTo (row 24 code24 aux24) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_20⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_22 : allTo (row 24 code24 aux24) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_21⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_23 : allTo (row 24 code24 aux24) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_22⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_24 : allTo (row 24 code24 aux24) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_23⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_25 : allTo (row 24 code24 aux24) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_24⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_26 : allTo (row 24 code24 aux24) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_25⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_27 : allTo (row 24 code24 aux24) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_26⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_28 : allTo (row 24 code24 aux24) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_27⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_29 : allTo (row 24 code24 aux24) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_28⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_30 : allTo (row 24 code24 aux24) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_29⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_31 : allTo (row 24 code24 aux24) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_30⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_32 : allTo (row 24 code24 aux24) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_31⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_33 : allTo (row 24 code24 aux24) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_32⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_34 : allTo (row 24 code24 aux24) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_33⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_35 : allTo (row 24 code24 aux24) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_34⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_36 : allTo (row 24 code24 aux24) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_35⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_37 : allTo (row 24 code24 aux24) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_36⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_38 : allTo (row 24 code24 aux24) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_37⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_39 : allTo (row 24 code24 aux24) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_38⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_40 : allTo (row 24 code24 aux24) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_39⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_41 : allTo (row 24 code24 aux24) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_40⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_42 : allTo (row 24 code24 aux24) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_41⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_43 : allTo (row 24 code24 aux24) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_42⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_44 : allTo (row 24 code24 aux24) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_43⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_45 : allTo (row 24 code24 aux24) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_44⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_46 : allTo (row 24 code24 aux24) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_45⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_47 : allTo (row 24 code24 aux24) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_46⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_48 : allTo (row 24 code24 aux24) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_47⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_49 : allTo (row 24 code24 aux24) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_48⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_50 : allTo (row 24 code24 aux24) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_49⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_51 : allTo (row 24 code24 aux24) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_50⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_52 : allTo (row 24 code24 aux24) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_51⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_53 : allTo (row 24 code24 aux24) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_52⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_54 : allTo (row 24 code24 aux24) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_53⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_55 : allTo (row 24 code24 aux24) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_54⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_56 : allTo (row 24 code24 aux24) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_55⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_57 : allTo (row 24 code24 aux24) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_56⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_58 : allTo (row 24 code24 aux24) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_57⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cert24_59 : allTo (row 24 code24 aux24) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_58⟩

end Erdos556.Mid
end

-- OddEarlyFinite
section
namespace Erdos556.OddEarly

open Levels

def absolute (k n : Nat) :=
  if n < 4*k then min (pairs n) (k*(n-1)) else n*n/4

def base (k n : Nat) :=
  let s := 2*k+3
  if n < 4*k then absolute k n else k*n +
    max (if 8*k-1 ≤ n then 2*k+1 else 0) (3*(n-s)+2-(k-1)*s)

def baseLine (k n : Nat) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ absolute k n ∧ pairs n ≤ base k n) else
  decide (absolute k (n-1)+k ≤ absolute k n ∧ base k (n-1)+k ≤ base k n ∧
    n*n/4 ≤ absolute k n ∧ min (n*n/4) (k*n) ≤ base k n) &&
  allTo (fun a => let b := n+1-a
    decide (a < 2) || decide (b < 2) ||
      decide (absolute k a+absolute k b ≤ absolute k n ∧
        (absolute k a+base k b ≤ base k n ∨ base k a+absolute k b ≤ base k n))) n &&
  allTo (fun r => let cost := r+2+3*(n-r)
    decide (r < 2*k+3) || decide
      (absolute k (n-r)+cost ≤ absolute k n ∧ base k (n-r)+cost ≤ base k n)) n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem baseChecks : ∀ i : Fin 5, allTo (baseLine (i.val+5)) (8*(i.val+5)+1) = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem atBase {k n : Nat} (lo : 5 ≤ k) (hi : k ≤ 9) (small : n ≤ 8*k+1) :
    baseLine k n = true := by
  have b := baseChecks ⟨k-5,by omega⟩
  change allTo (baseLine (k-5+5)) (8*(k-5+5)+1) = true at b
  rw [Nat.sub_add_cancel lo] at b
  exact extract b small

end Erdos556.OddEarly
end

-- GraphBridge
section
namespace Erdos556

variable {n : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]

variable {m : Nat}

def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))

end Erdos556
end
