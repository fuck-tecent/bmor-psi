import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Base
namespace Phase
def lanePack (t j : ℕ) := (((j+t) <<< (64*t)) - (j + low t * 2^64))/(2^64-1)

private def words : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, j => j + 2^64 * words t (j+1)

private lemma runs (t : ℕ) : low (t+1) = 1 + 2^64 * low t := by
  have rep (j : ℕ) : (2^64-1)*low j + 1 = 2^(64*j) := by
    have dv : 2^64-1 ∣ 2^(64*j)-1 := by
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    rw [low,
      Nat.mul_div_cancel' dv,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))]
  have l := rep (t+1)
  rw [Nat.mul_succ,pow_add] at l
  rw [← rep t] at l
  omega

private lemma pack_eq (t j : ℕ) : lanePack t j = words t j := by
  have e : (2^64-1)*words t j + (j + low t*2^64) = (j+t)*2^(64*t) := by
    induction t generalizing j with
    | zero => simp [words,low]
    | succ t ih =>
      rw [words,runs,Nat.mul_succ,pow_add,show j+(t+1) = j+1+t by omega]
      have w := ih (j+1)
      rw [← mul_assoc (j+1+t),← w]
      omega
  rw [lanePack,Nat.shiftLeft_eq,← e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

lemma lanePack_get {t j i : ℕ} (ht : j+t ≤ 2^64) (hi : i<t) :
    lane (lanePack t j) i = j+i := by
  rw [pack_eq]
  induction t generalizing i j with
  | zero => omega
  | succ t ih =>
    rw [words]
    cases i with
    | zero =>
      rw [lane_def,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
        Nat.add_zero]
    | succ i =>
      rw [lane_def,pow_succ' (2^64 : ℕ) i,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega : j < 2^64),zero_add,← lane_def,ih (by omega) (by omega)]
      omega

def laneBits (t a k : ℕ) := (a >>> k) &&& low t

lemma laneBits_get {t a k i : ℕ} (hi : i<t) (hk : k<64) :
    lane (laneBits t a k) i = ((lane a i).testBit k).toNat := by
  rw [laneBits,lane_and,lane_one,ite_eq_left hi,Nat.and_one_is_mod,lane_bit,
    decide_eq_true hk,Bool.true_and]
  have e : a.testBit (64*i+k) = (lane (a >>> k) i).testBit 0 := by
    rw [lane_bit,Nat.testBit_shiftRight,Nat.add_zero,Nat.add_comm k]; rfl
  rw [e,Nat.testBit_zero]
  have := Nat.mod_lt (lane (a >>> k) i) (by decide : 0 < 2)
  rcases (show lane (a >>> k) i % 2 = 0 ∨ lane (a >>> k) i % 2 = 1 by omega) with h|h <;> rw [h] <;> decide

def w (t i : ℕ) : ℤ := (((t / 2^i) % 2 : ℕ) : ℤ)
def key (t d f : ℕ) : ℤ := ∑ j ∈ Finset.range (10 / d + 1), (2 : ℤ)^j * w t (f * j)
def bitmask (i : ℕ) : ℕ := laneBits 2048 (lanePack 2048 0) i

lemma bitmask_ok {t i : ℕ} (ht : t<2048) (hi : i≤10) :
    (lane (bitmask i) t:ℤ) = w t i := by
  rw [bitmask,laneBits_get ht (by omega),lanePack_get (by decide) ht,zero_add,
    Nat.testBit_eq_decide_div_mod_eq,w]
  have := Nat.mod_lt (t/2^i) (by decide : 0<2)
  rcases (show (t/2^i) % 2 = 0 ∨ (t/2^i) % 2 = 1 by omega) with h|h <;> rw [h] <;> decide

lemma w_cases (t i : ℕ) : w t i=0 ∨ w t i=1 := by
  unfold w
  have := Nat.mod_lt (t/2^i) (by decide : 0<2)
  omega

private def ks (t f n : ℕ) := ∑ j ∈ Finset.range n, (2 : ℤ)^j * w t (f * j)

private lemma ks_lt (t f n : ℕ) : 0 ≤ ks t f n ∧ ks t f n < (2:ℤ)^n := by
  unfold ks
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    rcases w_cases t (f*n) with h|h <;> rw [h] <;> simp only [mul_zero,mul_one] <;> omega

lemma key_in (t : ℕ) {d : ℕ} (hd : d=2 ∨ d=3) (f : ℕ) : 0 ≤ key t d f ∧ key t d f < 64 := by
  have hh := ks_lt t f (10/d+1)
  change 0 ≤ ks t f (10/d+1) ∧ ks t f (10/d+1) < 64
  rcases hd with rfl|rfl <;> norm_num at hh ⊢ <;> omega

private def mk (f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => low 2048
  | n+1, k =>
    if k < 2^n then mk f n k &&& (low 2048 ^^^ bitmask (f*n))
    else mk f n (k-2^n) &&& bitmask (f*n)

def keymask (d f k : ℕ) : ℕ :=
  if k < 2^(10/d+1) then mk f (10/d+1) k else 0

private lemma mk_ok {t f n k : ℕ} (ht : t<2048) (hf : f*(n-1)≤10)
    (hk : k<2^n) : lane (mk f n k) t = if ks t f n = (k:ℤ) then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simpa using hk
    rw [mk,lane_low ht,this]
    simp [ks]
  | succ n ih =>
    have z : f*n ≤ 10 := by simpa using hf
    have z' : f*(n-1) ≤ 10 := le_trans (Nat.mul_le_mul_left f (Nat.sub_le _ _)) z
    have hh := ks_lt t f n
    have bs := bitmask_ok ht z
    have c : ks t f (n+1) = ks t f n + 2^n * w t (f*n) := Finset.sum_range_succ _ _
    rw [mk,c]
    rw [pow_succ] at hk
    have cast : (2:ℤ)^n = ((2^n:ℕ):ℤ) := by simp
    rw [cast] at hh ⊢
    split
    · rename_i he
      rw [lane_and,ih z' he,lane_xor,lane_low ht]
      rcases w_cases t (f*n) with e|e
      · have be : lane (bitmask (f*n)) t = 0 := by omega
        rw [be,e,mul_zero,add_zero]
        split <;> decide
      · have be : lane (bitmask (f*n)) t = 1 := by omega
        rw [be,e,mul_one,ite_eq_right (by omega : ks t f n + ((2^n:ℕ):ℤ) ≠ (k:ℤ))]
        split <;> decide
    · rename_i he
      rw [lane_and,ih z' (by omega : k-2^n < 2^n)]
      rcases w_cases t (f*n) with e|e
      · have be : lane (bitmask (f*n)) t = 0 := by omega
        rw [be,e,mul_zero,add_zero,ite_eq_right (by omega : ks t f n ≠ (k:ℤ))]
        split <;> decide
      · have be : lane (bitmask (f*n)) t = 1 := by omega
        rw [be,e,mul_one]
        have eq : ks t f n + ((2^n:ℕ):ℤ) = (k:ℤ) ↔ ks t f n = ((k-2^n:ℕ):ℤ) := by omega
        simp only [eq]
        split <;> decide

lemma keymask_ok {t d f k : ℕ} (ht : t<2048) (hd : d=2 ∨ d=3) (hf : f=1 ∨ f=d)
    (_hk : k<64) : (lane (keymask d f k) t:ℤ) = if key t d f = (k:ℤ) then 1 else 0 := by
  have g : f*(10/d+1-1) ≤ 10 := by rcases hf with rfl|rfl <;> rcases hd with rfl|rfl <;> decide
  rw [keymask]
  change _ = if ks t f (10/d+1) = (k:ℤ) then 1 else 0
  split
  · rename_i e
    rw [mk_ok ht g e]
    split <;> rfl
  · rename_i e
    have hl := (ks_lt t f (10/d+1)).2
    have lb : (2:ℤ)^(10/d+1) ≤ (k:ℤ) := by exact_mod_cast le_of_not_gt e
    rw [ite_eq_right (ne_of_lt (lt_of_lt_of_le hl lb))]
    simp [lane]

end Phase
