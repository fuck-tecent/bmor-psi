import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part003


namespace Port322
section ArithmeticEstimates
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.ExplicitEstimates
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Degree where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.val (a : Degree) (s : Scale) : ℕ :=
  a.c * s.T ^ a.t * s.B a.b * s.N ^ a.n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.prod (a b : Degree) : Degree :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.raise (a : Degree) (k : ℕ) : Degree :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.twice (a : Degree) : Degree := ⟨a.n,a.b,a.t,a.c+a.c⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.bump (a : Degree) : Degree := ⟨a.n,a.b,a.t,a.c+1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.before (a b : Degree) : Bool :=
  decide (0 < b.c ∧
    (a.c = 0 ∨
    (a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon) ∨
    (a.n = b.n ∧
      ((a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon) ∨
      (a.b = b.b ∧
        ((a.t < b.t ∧ a.c ≤ horizon) ∨ (a.t = b.t ∧ a.c < b.c)))))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Degree.covers (a b : Degree) : Bool :=
  a.before b || decide (a.n = b.n ∧ a.b = b.b ∧ a.t = b.t ∧ a.c ≤ b.c)
variable {s : Scale} {a b : Degree} {x y : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Degree.product (s : Scale) (a b : Degree) :
    (a.prod b).val s = a.val s * b.val s := by
  simp only [Degree.val, Degree.prod, s.B_add, pow_add]
  ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Degree.power (s : Scale) (a : Degree) (k : ℕ) :
    (a.raise k).val s = a.val s ^ k := by
  simp only [Degree.val, Degree.raise, s.B_mul, pow_mul, mul_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Degree.double (s : Scale) (a : Degree) :
    a.twice.val s = a.val s + a.val s := by
  simp only [Degree.val, Degree.twice, add_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Degree.increment (s : Scale) (a : Degree) :
    a.val s + 1 ≤ a.bump.val s := by
  simp only [Degree.val, Degree.bump, add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos s.T_pos) (s.B_pos _)) (Nat.pow_pos s.N_pos)) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shiftPower {m n i j z : ℕ} (hz : m < z) (hn : 0 < n) (h : i < j) :
    m * z ^ i < n * z ^ j := by
  have hp : 0 < z := (Nat.zero_le _).trans_lt hz
  have h₁ : m * z ^ i < z ^ (i + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hz (Nat.pow_pos hp)
  exact h₁.trans_le ((Nat.pow_le_pow_right hp h).trans (Nat.le_mul_of_pos_left _ hn))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shiftB (s : Scale) {m n i j : ℕ} (hz : m < s.B 1) (hn : 0 < n) (h : i < j) :
    m * s.B i < n * s.B j := by
  simpa only [← s.B_mul, one_mul] using shiftPower hz hn h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallT (s : Scale) {m i : ℕ} (hm : m ≤ horizon) (hi : i < horizon) :
    m * s.T ^ i < s.B 1 := by
  have h := shiftPower (hm.trans_lt s.horizon_lt_T) Nat.zero_lt_one (hi.trans_le s.far_large)
  rw [one_mul] at h
  exact h.trans s.T_small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallB (s : Scale) {m i j : ℕ} (hm : m ≤ horizon)
    (hi : i < horizon) (hj : j < horizon) : m * s.T ^ i * s.B j < s.N := by
  have h := shiftB s (smallT s hm hi) Nat.zero_lt_one (hj.trans_le s.far_large)
  rw [one_mul] at h
  exact h.trans s.B_far_lt_N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Degree.strict (s : Scale) (h : a.before b = true) : a.val s < b.val s := by
  unfold Degree.before at h
  obtain ⟨hb,h⟩ := of_decide_eq_true h
  have hp := Nat.pow_pos (n := b.n) s.N_pos
  have hq := s.B_pos b.b
  have hr := Nat.pow_pos (n := b.t) s.T_pos
  unfold Degree.val
  rcases h with hz | ⟨hn,hb',ht,hc⟩ | ⟨hn,h⟩
  · simp only [hz, zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hr) hq) hp
  · exact shiftPower (smallB s hc ht hb') (Nat.mul_pos (Nat.mul_pos hb hr) hq) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hp
  rcases h with ⟨hb',ht,hc⟩ | ⟨hb',h⟩
  · exact shiftB s (smallT s hc ht) (Nat.mul_pos hb hr) hb'
  rw [hb']
  refine Nat.mul_lt_mul_of_pos_right ?_ hq
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact shiftPower (hc.trans_lt s.horizon_lt_T) hb ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Degree.weak (s : Scale) (h : a.covers b = true) : a.val s ≤ b.val s := by
  unfold Degree.covers at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (Degree.strict s h).le
  obtain ⟨hn,hb,ht,hc⟩ := of_decide_eq_true h
  unfold Degree.val
  rw [hn,hb,ht]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Upper (s : Scale) (x : ℕ) (a : Degree) := x ≤ a.val s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LogUpper (s : Scale) (x : ℕ) (a : Degree) := x ≤ 2 ^ a.val s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Form (s : Scale) (x : ℕ) (a : Degree) := x = a.val s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lit (s : Scale) (k : ℕ) : Form s k ⟨0,0,0,k⟩ := by
  simp [Form, Degree.val, s.B_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem band (s : Scale) (k : ℕ) : Form s (s.B k) ⟨0,k,0,1⟩ := by
  simp [Form, Degree.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rounds (s : Scale) : Form s s.T ⟨0,0,1,1⟩ := by
  simp [Form, Degree.val, s.B_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count (s : Scale) : Form s s.N ⟨1,0,0,1⟩ := by
  simp [Form, Degree.val, s.B_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Form.mul (h : Form s x a) (g : Form s y b) : Form s (x*y) (a.prod b) := by
  unfold Form at *
  rw [Degree.product, h, g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Form.toUpper (h : Form s x a) : Upper s x a := Nat.le_of_eq h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Upper.ofLE (h : x ≤ y) (g : Upper s y a) : Upper s x a := Nat.le_trans h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LogUpper.ofLE (h : x ≤ y) (g : LogUpper s y a) : LogUpper s x a := Nat.le_trans h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Upper.mul (h : Upper s x a) (g : Upper s y b) : Upper s (x*y) (a.prod b) := by
  unfold Upper
  rw [Degree.product]
  exact Nat.mul_le_mul h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Upper.pow (h : Upper s x a) (k : ℕ) : Upper s (x^k) (a.raise k) := by
  unfold Upper
  rw [Degree.power]
  exact Nat.pow_le_pow_left h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Upper.addR (h : Upper s x a) (g : Upper s y b)
    (hc : a.covers b = true) : Upper s (x+y) b.twice := by
  unfold Upper
  rw [Degree.double]
  exact Nat.add_le_add (Nat.le_trans h (Degree.weak s hc)) g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Upper.addL (h : Upper s x a) (g : Upper s y b)
    (hc : b.covers a = true) : Upper s (x+y) a.twice := by
  rw [add_comm]
  exact Upper.addR g h hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Upper.maxR (h : Upper s x a) (g : Upper s y b)
    (hc : a.covers b = true) : Upper s (max x y) b :=
  max_le (Nat.le_trans h (Degree.weak s hc)) g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logLit (s : Scale) (k : ℕ) : LogUpper s k ⟨0,0,0,k⟩ := by
  unfold LogUpper
  rw [← show k = _ from lit s k]
  exact Nat.lt_two_pow_self.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logTwo (s : Scale) : LogUpper s 2 ⟨0,0,0,1⟩ := by
  unfold LogUpper
  rw [← show 1 = _ from lit s 1, pow_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logBandEq (s : Scale) (k : ℕ) : s.B k = 2 ^ Degree.val ⟨0,0,1,k⟩ s := by
  simp [Degree.val, s.B_zero, s.B_eq k]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logBand (s : Scale) (k : ℕ) : LogUpper s (s.B k) ⟨0,0,1,k⟩ :=
  Nat.le_of_eq (logBandEq s k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logCount (s : Scale) : LogUpper s s.N ⟨0,1000000,0,1⟩ := by
  unfold LogUpper
  rw [← show s.B 1000000 = _ from band s 1000000]
  exact Nat.le_refl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logRounds (s : Scale) : LogUpper s s.T ⟨0,0,1,1⟩ := by
  unfold LogUpper
  rw [← show s.T = _ from rounds s]
  exact Nat.lt_two_pow_self.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LogUpper.pow (h : LogUpper s x a) (g : Upper s y b) :
    LogUpper s (x^y) (a.prod b) := by
  unfold LogUpper
  rw [Degree.product, pow_mul]
  exact (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LogUpper.mulR (h : LogUpper s x a) (g : LogUpper s y b)
    (hc : a.covers b = true) : LogUpper s (x*y) b.twice := by
  unfold LogUpper
  rw [Degree.double, pow_add]
  exact Nat.mul_le_mul (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Degree.weak s hc))) g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LogUpper.mulL (h : LogUpper s x a) (g : LogUpper s y b)
    (hc : b.covers a = true) : LogUpper s (x*y) a.twice := by
  rw [mul_comm]
  exact LogUpper.mulR g h hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LogUpper.addR (h : LogUpper s x a) (g : LogUpper s y b)
    (hc : a.covers b = true) : LogUpper s (x+y) b.bump := by
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) (Degree.increment s b))
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Degree.weak s hc))) g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LogUpper.addL (h : LogUpper s x a) (g : LogUpper s y b)
    (hc : b.covers a = true) : LogUpper s (x+y) a.bump := by
  rw [add_comm]
  exact LogUpper.addR g h hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compareDirect (h : Upper s x a) (g : Form s y b)
    (hc : a.covers b = true) : x ≤ y :=
  (Nat.le_trans h (Degree.weak s hc)).trans_eq (Eq.symm g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compareStrict (h : Upper s x a) (g : Form s y b)
    (hc : a.before b = true) : x < y :=
  (Nat.lt_of_le_of_lt h (Degree.strict s hc)).trans_eq (Eq.symm g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compareLog (h : LogUpper s x a) (g : Form s y b)
    (hc : a.covers b = true) : x ≤ 2^y :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide)
    ((Degree.weak s hc).trans_eq (Eq.symm g)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compareBand (h : LogUpper s x a) (k : ℕ)
    (hc : a.covers ⟨0,0,1,k⟩ = true) : x ≤ s.B k :=
  (Nat.le_trans h (Nat.pow_le_pow_right (by decide)
    (Degree.weak s hc))).trans_eq (logBandEq s k).symm
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.ExplicitEstimates
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.ExplicitEstimates
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso55 (s : Scale) :
    4096 ≤ (s.B (10^24)) :=
  compareDirect (Form.toUpper (lit s 4096)) (band s (10^24)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso67 (s : Scale) :
    (2 * (s.B (2*gap))) ≤ (s.B (10^902)) :=
  compareDirect (Upper.mul (Form.toUpper (lit s 2)) (Form.toUpper (band s (2*gap)))) (band s (10^902))
    (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso68 (s : Scale) :
    (4 * (s.B (10^902))) ≤ (2 ^ ((10^905) * s.T)) :=
  compareLog (LogUpper.mulR (logLit s 4) (logBand s (10^902)) (by decide +kernel)) (Form.mul (lit s
    (10^905)) (rounds s)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso69 (s : Scale) :
    ((1025 ^ (4096 * ((10^905) * s.T))) * (((s.B (10^902)) * 4) + 1)) ≤ (s.B (10^950)) :=
  compareBand (LogUpper.mulL (LogUpper.pow (logLit s 1025) (Upper.mul (Form.toUpper (lit s 4096))
    (Upper.mul (Form.toUpper (lit s (10^905))) (Form.toUpper (rounds s))))) (LogUpper.addL
    (LogUpper.mulL (logBand s (10^902)) (logLit s 4) (by decide +kernel)) (logLit s 1) (by decide +kernel))
    (by decide +kernel)) (10^950) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso72 (s : Scale) :
    (s.B (10^24 * 32^34)) ≤ (s.B (10^100)) :=
  compareDirect (Form.toUpper (band s (10^24 * 32^34))) (band s (10^100)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso73 (s : Scale) :
    ((4 * (2 ^ (s.B (10^20)))) + 1) ≤ (2 ^ (s.B (10^24))) :=
  compareLog (LogUpper.addL (LogUpper.mulR (logLit s 4) (LogUpper.pow (logTwo s) (Form.toUpper (band s
    (10^20)))) (by decide +kernel)) (logLit s 1) (by decide +kernel)) (band s (10^24)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso74 (s : Scale) :
    (1024 * (s.B (10^902))) ≤ (2 ^ (s.B (10^24))) :=
  compareLog (LogUpper.mulR (logLit s 1024) (logBand s (10^902)) (by decide +kernel)) (band s (10^24))
    (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estSeparatorMeso75 (s : Scale) :
    ((4096 * ((10^905) * s.T)) + 1) ≤ (s.B (10^24)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 4096)) (Upper.mul (Form.toUpper (lit s
    (10^905))) (Form.toUpper (rounds s)))) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s
    (10^24)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA42 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ ((3 * (s.B 1000000)) + 2)) :
    (x0 + ((s.B 1000000) * (s.B (peak)))) ≤ (s.B (peak+10^10)) :=
  compareDirect (Upper.addR (Upper.ofLE h0 (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Form.toUpper
    (band s 1000000))) (Form.toUpper (lit s 2)) (by decide +kernel))) (Upper.mul (Form.toUpper (band s 1000000))
    (Form.toUpper (band s (peak)))) (by decide +kernel)) (band s (peak+10^10)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA56 (s : Scale) :
    (((s.N ^ 2) + 1) * (((2 ^ (s.B (peak))) ^ (s.B 1000000)) ^ s.N)) ≤ (2 ^ (s.N * (s.B (peak+10^10)))) :=
  compareLog (LogUpper.mulR (LogUpper.addL (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (logLit s 1)
    (by decide +kernel)) (LogUpper.pow (LogUpper.pow (LogUpper.pow (logTwo s) (Form.toUpper (band s
    (peak)))) (Form.toUpper (band s 1000000))) (Form.toUpper (count s))) (by decide +kernel)) (Form.mul
    (count s) (band s (peak+10^10))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA79 (s : Scale) :
    ((s.N * (s.B (peak+10^10))) * (s.B 1)) ≤ (s.N * (s.B (peak+10^20))) :=
  compareDirect (Upper.mul (Upper.mul (Form.toUpper (count s)) (Form.toUpper (band s (peak+10^10))))
    (Form.toUpper (band s 1))) (Form.mul (count s) (band s (peak+10^20))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA100 (s : Scale) :
    ((s.N * (s.B (peak+10^10))) + 2) ≤ ((s.N * (s.B (peak+10^10))) * (s.B 1)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (count s)) (Form.toUpper (band s (peak+10^10))))
    (Form.toUpper (lit s 2)) (by decide +kernel)) (Form.mul (Form.mul (count s) (band s (peak+10^10)))
    (band s 1)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA119 (s : Scale) :
    (s.B (peak+10^9)) ≤ (s.B (10^1200)) :=
  compareDirect (Form.toUpper (band s (peak+10^9))) (band s (10^1200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA121 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (peak+10^10))) :
    (((x0 + (s.B (10^1200))) + 6) ^ 4) ≤ (s.B (10^1300)) :=
  compareDirect (Upper.pow (Upper.addL (Upper.addR (Upper.ofLE h0 (Form.toUpper (band s (peak+10^10))))
    (Form.toUpper (band s (10^1200))) (by decide +kernel)) (Form.toUpper (lit s 6)) (by decide +kernel)) 4)
    (band s (10^1300)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseA121b (s : Scale) :
    ((s.B 50) + 10) ≤ (s.B 100) :=
  compareDirect (Upper.addL (Form.toUpper (band s 50)) (Form.toUpper (lit s 10)) (by decide +kernel))
    (band s 100) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoom417 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.N * (s.B (peak+10^20)))) :
    (x0 + ((s.B (10^950)) * (s.N * (s.B 1000000)))) ≤ ((s.B (2*gap)) * (s.N * (s.B (peak - 3*gap/2)))) :=
  compareDirect (Upper.addL (Upper.ofLE h0 (Upper.mul (Form.toUpper (count s)) (Form.toUpper (band s
    (peak+10^20))))) (Upper.mul (Form.toUpper (band s (10^950))) (Upper.mul (Form.toUpper (count s))
    (Form.toUpper (band s 1000000)))) (by decide +kernel)) (Form.mul (band s (2*gap)) (Form.mul (count s)
    (band s (peak - 3*gap/2)))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoom419 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (s.N * (s.B (peak - 3*gap/2))))
    (h1 : x1 ≤ (s.B 1)) :
    (((x0 + 1) * (1 + x1)) + ((s.N * 2) + (x0 * 2))) ≤ (s.N * (s.B (peak-gap))) :=
  compareDirect (Upper.addL (Upper.mul (Upper.addL (Upper.ofLE h0 (Upper.mul (Form.toUpper (count s))
    (Form.toUpper (band s (peak - 3*gap/2))))) (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.addR
    (Form.toUpper (lit s 1)) (Upper.ofLE h1 (Form.toUpper (band s 1))) (by decide +kernel))) (Upper.addR
    (Upper.mul (Form.toUpper (count s)) (Form.toUpper (lit s 2))) (Upper.mul (Upper.ofLE h0 (Upper.mul
    (Form.toUpper (count s)) (Form.toUpper (band s (peak - 3*gap/2))))) (Form.toUpper (lit s 2))) (by decide +kernel))
    (by decide +kernel)) (Form.mul (count s) (band s (peak-gap))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile234 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (x1 * (s.B (10^200))))
    (h1 : x1 ≤ (s.B (10^950))) :
    (x0 + 3) ≤ (s.B (10^960)) :=
  compareDirect (Upper.addL (Upper.ofLE h0 (Upper.mul (Upper.ofLE h1 (Form.toUpper (band s (10^950))))
    (Form.toUpper (band s (10^200))))) (Form.toUpper (lit s 3)) (by decide +kernel)) (band s (10^960))
    (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile237 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (x1 * (2 ^ (s.B (10^200)))))
    (h1 : x1 ≤ (s.B (10^950))) :
    x0 ≤ (2 ^ (s.B (10^220))) :=
  compareLog (LogUpper.ofLE h0 (LogUpper.mulR (LogUpper.ofLE h1 (logBand s (10^950))) (LogUpper.pow
    (logTwo s) (Form.toUpper (band s (10^200)))) (by decide +kernel))) (band s (10^220)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile239 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (x1 * ((s.B (10^200)) * (2 ^ (s.B (10^200))))))
    (h1 : x1 ≤ (s.B (10^950))) :
    x0 ≤ (2 ^ (s.B (10^220))) :=
  compareLog (LogUpper.ofLE h0 (LogUpper.mulR (LogUpper.ofLE h1 (logBand s (10^950))) (LogUpper.mulR
    (logBand s (10^200)) (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^200)))) (by decide +kernel))
    (by decide +kernel))) (band s (10^220)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile240 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^950))) :
    x0 ≤ (2 ^ (s.B (10^220))) :=
  compareLog (LogUpper.ofLE h0 (logBand s (10^950))) (band s (10^220)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile460 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (3 * (s.N * (s.B (peak-gap))))) :
    (x0 * (s.B (10^230))) ≤ (s.N * (s.B (peak-gap/2))) :=
  compareDirect (Upper.mul (Upper.ofLE h0 (Upper.mul (Form.toUpper (lit s 3)) (Upper.mul (Form.toUpper
    (count s)) (Form.toUpper (band s (peak-gap)))))) (Form.toUpper (band s (10^230)))) (Form.mul (count s)
    (band s (peak-gap/2))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile463 (s : Scale) :
    ((3 * ((s.B (10^200)) + 4)) + 5) ≤ (s.B (10^210)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addL (Form.toUpper (band s
    (10^200))) (Form.toUpper (lit s 4)) (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel))
    (band s (10^210)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile466 (s : Scale) :
    (((s.B (10^210)) + ((7 * (s.B (10^220))) + 37)) + 1) ≤ (s.B (10^225)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^210))) (Upper.addL (Upper.mul
    (Form.toUpper (lit s 7)) (Form.toUpper (band s (10^220)))) (Form.toUpper (lit s 37)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^225)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile469 (s : Scale) :
    (((s.B (10^200)) + (s.B (10^225))) + 1) ≤ (s.B (10^230)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^200))) (Form.toUpper (band s
    (10^225))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^230)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBProfile507 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (2 ^ (s.B (10^200))))
    (h1 : x1 ≤ (2 ^ (s.B (10^225)))) :
    (((x0 * ((s.B (10^960)) * x1)) + 1) ^ (3 * (s.N * (s.B (peak-gap))))) ≤ (2 ^ (s.N * (s.B (peak-gap/2)))) :=
  compareLog (LogUpper.pow (LogUpper.addL (LogUpper.mulR (LogUpper.ofLE h0 (LogUpper.pow (logTwo s)
    (Form.toUpper (band s (10^200))))) (LogUpper.mulR (logBand s (10^960)) (LogUpper.ofLE h1
    (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^225))))) (by decide +kernel)) (by decide +kernel))
    (logLit s 1) (by decide +kernel)) (Upper.mul (Form.toUpper (lit s 3)) (Upper.mul (Form.toUpper
    (count s)) (Form.toUpper (band s (peak-gap)))))) (Form.mul (count s) (band s (peak-gap/2))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCodec45 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ ((2 * (s.B 1000000)) + 1)) :
    ((x0 + 3) * 3) ≤ (s.B (10^8)) :=
  compareDirect (Upper.mul (Upper.addL (Upper.ofLE h0 (Upper.addL (Upper.mul (Form.toUpper (lit s 2))
    (Form.toUpper (band s 1000000))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 3))
    (by decide +kernel)) (Form.toUpper (lit s 3))) (band s (10^8)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCodec48 (s : Scale) :
    (((s.B 1000000) + ((1 + (s.B (10^8))) + 1)) + 1) ≤ (s.B (10^9)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s 1000000)) (Upper.addL (Upper.addR
    (Form.toUpper (lit s 1)) (Form.toUpper (band s (10^8))) (by decide +kernel)) (Form.toUpper (lit s 1))
    (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s
    (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCodec51 (s : Scale) :
    ((s.B 1000000) * ((s.B (peak)) + 1)) ≤ (s.B (peak+10^8)) :=
  compareDirect (Upper.mul (Form.toUpper (band s 1000000)) (Upper.addL (Form.toUpper (band s (peak)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (band s (peak+10^8)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCodec54 (s : Scale) :
    (((s.B (10^9)) + (s.B (peak+10^8))) + 1) ≤ (s.B (peak+10^9)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^9))) (Form.toUpper (band s
    (peak+10^8))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s
    (peak+10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo368 (s : Scale) :
    ((1 + (s.B (10^610))) + 1) ≤ (s.B (10^611)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Form.toUpper (band s (10^610))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^611)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo373 (s : Scale) :
    ((3 * ((s.B (10^611)) + ((3 * (15 + (s.B 1000000))) + 5))) + 5) ≤ (s.B (10^612)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addL (Form.toUpper (band s
    (10^611))) (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addR (Form.toUpper (lit s 15))
    (Form.toUpper (band s 1000000)) (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel))
    (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel)) (band s (10^612)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo376 (s : Scale) :
    ((7 * (s.B (10^610))) + 37) ≤ (s.B (10^612)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 7)) (Form.toUpper (band s (10^610))))
    (Form.toUpper (lit s 37)) (by decide +kernel)) (band s (10^612)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo379 (s : Scale) :
    (((s.B (10^612)) + (s.B (10^612))) + 1) ≤ (s.B (10^613)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^612))) (Form.toUpper (band s
    (10^612))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^613)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo384 (s : Scale) :
    ((7 * (((s.B 1000000) + ((peak-gap/20) * s.T)) + (s.B (10^610)))) + 37) ≤ (s.B (10^613)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 7)) (Upper.addR (Upper.addL (Form.toUpper
    (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper (rounds s))) (by decide +kernel))
    (Form.toUpper (band s (10^610))) (by decide +kernel))) (Form.toUpper (lit s 37)) (by decide +kernel))
    (band s (10^613)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo387 (s : Scale) :
    (((s.B (10^613)) + (s.B (10^613))) + 1) ≤ (s.B (10^614)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^613))) (Form.toUpper (band s
    (10^613))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^614)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo396 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (((s.B 1000000) + ((peak-gap/20) * s.T)) ^ 2))
    (h1 : x1 ≤ ((s.B 1000000) + ((peak-gap/20) * s.T))) :
    ((((x0 + 1) * (((s.B (peak-gap/20)) * ((s.B (10^613)) + 1)) + 1)) + ((((s.B (peak-gap/20)) * ((s.B (10^613)) + 1)) + ((x1 + 1) * (((s.B (peak-gap/20)) * ((s.B (10^614)) + 1)) + 1))) + 1)) + 1) ≤ (s.B (peak-gap/30)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.mul (Upper.addL (Upper.ofLE h0 (Upper.pow (Upper.addL
    (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper
    (rounds s))) (by decide +kernel)) 2)) (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.addL
    (Upper.mul (Form.toUpper (band s (peak-gap/20))) (Upper.addL (Form.toUpper (band s (10^613)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (Upper.addL (Upper.addR (Upper.mul (Form.toUpper (band s (peak-gap/20))) (Upper.addL (Form.toUpper
    (band s (10^613))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Upper.mul (Upper.addL (Upper.ofLE h1
    (Upper.addL (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20)))
    (Form.toUpper (rounds s))) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.addL (Upper.mul (Form.toUpper (band s (peak-gap/20))) (Upper.addL (Form.toUpper (band s
    (10^614))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (peak-gap/30)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo426 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (s.B (10^612)))
    (h1 : x1 ≤ (s.B (10^612))) :
    ((((x0 + 3) * 5) + (((x0 * 4) + (((x1 + 3) * 5) + 1)) + 1)) + 1) ≤ (s.B (10^615)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.mul (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s
    (10^612)))) (Form.toUpper (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 5))) (Upper.addL
    (Upper.addR (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^612)))) (Form.toUpper (lit s 4)))
    (Upper.addL (Upper.mul (Upper.addL (Upper.ofLE h1 (Form.toUpper (band s (10^612)))) (Form.toUpper
    (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 5))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^615)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo446 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^612))) :
    (((((s.B 1000000) + ((peak-gap/20) * s.T)) * 3) + ((x0 * 4) + 1)) + 1) ≤ (s.B (10^615)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.mul (Upper.addL (Form.toUpper (band s 1000000))
    (Upper.mul (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper (rounds s))) (by decide +kernel))
    (Form.toUpper (lit s 3))) (Upper.addL (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^612))))
    (Form.toUpper (lit s 4))) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^615)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo462 (s : Scale) :
    ((((((((s.B 1000000) + ((peak-gap/20) * s.T)) + (s.B (10^610))) + 1) + 2) * ((1 + ((((((s.B 1000000) + ((peak-gap/20) * s.T)) + (s.B (10^610))) + 1) + 2) * ((1 + ((((s.B (10^615)) + 0) + 1) + 1)) + 2))) + 2)) + (((s.B (10^615)) + ((((((s.B 1000000) + ((peak-gap/20) * s.T)) + (s.B (10^610))) + 3) * 6) + 1)) + 1)) + 1) ≤ (s.B (10^620)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.mul (Upper.addL (Upper.addL (Upper.addR (Upper.addL
    (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper
    (rounds s))) (by decide +kernel)) (Form.toUpper (band s (10^610))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.mul (Upper.addL (Upper.addL (Upper.addR
    (Upper.addL (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20)))
    (Form.toUpper (rounds s))) (by decide +kernel)) (Form.toUpper (band s (10^610))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.addL (Upper.addL (Upper.addL (Form.toUpper
    (band s (10^615))) (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel)))
    (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))) (Upper.addL (Upper.addL
    (Form.toUpper (band s (10^615))) (Upper.addL (Upper.mul (Upper.addL (Upper.addR (Upper.addL
    (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper
    (rounds s))) (by decide +kernel)) (Form.toUpper (band s (10^610))) (by decide +kernel))
    (Form.toUpper (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 6))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^620)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostCargo481 (s : Scale) {x0 x1 x2 x3 : ℕ}
    (h0 : x0 ≤ (((s.B 1000000) + ((peak-gap/20) * s.T)) ^ 2))
    (h1 : x1 ≤ ((s.B 1000000) + ((peak-gap/20) * s.T)))
    (h2 : x2 ≤ (s.B (10^613)))
    (h3 : x3 ≤ (s.B (10^614))) :
    ((((((s.B (peak-gap/20)) * ((x2 * 4) + 1)) + (x0 * (((s.B (peak-gap/20)) * ((x2 * ((1 + ((4 + (s.B (10^615))) + 3)) + 2)) + 1)) + 1))) + 1) + ((((((s.B (peak-gap/20)) * ((x3 * 4) + 1)) + (x1 * (((s.B (peak-gap/20)) * ((x3 * ((1 + ((((((s.B 1000000) + ((peak-gap/20) * s.T)) * 3) + 1) + 1) + 1)) + 2)) + 1)) + 1))) + 1) + ((s.B (peak-gap/20)) * ((s.B (10^620)) + 1))) + 1)) + 1) ≤ (s.B (10^1020)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Upper.addR (Upper.mul (Form.toUpper (band s
    (peak-gap/20))) (Upper.addL (Upper.mul (Upper.ofLE h2 (Form.toUpper (band s (10^613))))
    (Form.toUpper (lit s 4))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Upper.mul (Upper.ofLE h0
    (Upper.pow (Upper.addL (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s
    (peak-gap/20))) (Form.toUpper (rounds s))) (by decide +kernel)) 2)) (Upper.addL (Upper.mul
    (Form.toUpper (band s (peak-gap/20))) (Upper.addL (Upper.mul (Upper.ofLE h2 (Form.toUpper (band s
    (10^613)))) (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.addL (Upper.addR (Form.toUpper
    (lit s 4)) (Form.toUpper (band s (10^615))) (by decide +kernel)) (Form.toUpper (lit s 3)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.addL (Upper.addR (Upper.addL (Upper.addR (Upper.mul (Form.toUpper (band s (peak-gap/20)))
    (Upper.addL (Upper.mul (Upper.ofLE h3 (Form.toUpper (band s (10^614)))) (Form.toUpper (lit s 4)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Upper.mul (Upper.ofLE h1 (Upper.addL (Form.toUpper
    (band s 1000000)) (Upper.mul (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper (rounds s))) (by decide +kernel)))
    (Upper.addL (Upper.mul (Form.toUpper (band s (peak-gap/20))) (Upper.addL (Upper.mul (Upper.ofLE h3
    (Form.toUpper (band s (10^614)))) (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.addL
    (Upper.addL (Upper.addL (Upper.mul (Upper.addL (Form.toUpper (band s 1000000)) (Upper.mul
    (Form.toUpper (lit s (peak-gap/20))) (Form.toUpper (rounds s))) (by decide +kernel)) (Form.toUpper
    (lit s 3))) (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.mul (Form.toUpper (band s (peak-gap/20)))
    (Upper.addL (Form.toUpper (band s (10^620))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s (10^1020)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket109 (s : Scale) :
    (((s.B (10^610)) + ((37 + (((3 * ((s.B (10^612)) + 1)) + ((s.B (10^600)) * ((((s.B (10^611)) + (s.B (10^612))) + 1) + 1))) + 1)) + 1)) + 1) ≤ (s.B (10^615)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^610))) (Upper.addL (Upper.addR
    (Form.toUpper (lit s 37)) (Upper.addL (Upper.addR (Upper.mul (Form.toUpper (lit s 3)) (Upper.addL
    (Form.toUpper (band s (10^612))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Upper.mul
    (Form.toUpper (band s (10^600))) (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (band s
    (10^611))) (Form.toUpper (band s (10^612))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^615)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket113 (s : Scale) :
    (((s.B (10^615)) + ((s.B (10^700)) * ((s.B 30000) + 1))) + 1) ≤ (s.B (10^710)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^615))) (Upper.mul (Form.toUpper (band s
    (10^700))) (Upper.addL (Form.toUpper (band s 30000)) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^710)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket116 (s : Scale) :
    ((((3 * (s.B (10^9))) + 1) + (s.B (10^615))) + 1) ≤ (s.B (10^620)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Form.toUpper
    (band s (10^9)))) (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (band s (10^615))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^620)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket122 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^620))) :
    ((x0 + (s.B (10^700))) ^ 2) ≤ (s.B (10^710)) :=
  compareDirect (Upper.pow (Upper.addR (Upper.ofLE h0 (Form.toUpper (band s (10^620)))) (Form.toUpper
    (band s (10^700))) (by decide +kernel)) 2) (band s (10^710)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket128 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^710))) :
    x0 ≤ (2 ^ (s.B 1)) :=
  compareLog (LogUpper.ofLE h0 (logBand s (10^710))) (band s 1) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket129 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 1)) :
    (x0 + ((s.B 30000) + (s.B 30000))) ≤ (s.B 1000000) :=
  compareDirect (Upper.addR (Upper.ofLE h0 (Form.toUpper (band s 1))) (Upper.addR (Form.toUpper (band s 30000))
    (Form.toUpper (band s 30000)) (by decide +kernel)) (by decide +kernel)) (band s 1000000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket152 (s : Scale) :
    (((s.B (peak-gap/10)) + 1) * ((s.B (10^710)) + 1)) ≤ (s.B (peak-gap/15)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (peak-gap/10))) (Form.toUpper (lit s 1))
    (by decide +kernel)) (Upper.addL (Form.toUpper (band s (10^710))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (band s (peak-gap/15)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket236 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^710))) :
    ((((s.B (peak-gap/10)) + 1) * ((s.B (10^600)) + (3 + x0))) + 1) ≤ (s.B (peak-gap/20)) :=
  compareDirect (Upper.addL (Upper.mul (Upper.addL (Form.toUpper (band s (peak-gap/10))) (Form.toUpper
    (lit s 1)) (by decide +kernel)) (Upper.addR (Form.toUpper (band s (10^600))) (Upper.addR
    (Form.toUpper (lit s 3)) (Upper.ofLE h0 (Form.toUpper (band s (10^710)))) (by decide +kernel)) (by decide +kernel)))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (peak-gap/20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket303 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^710))) :
    (s.N * (((s.B (peak-gap/10)) + 1) * x0)) ≤ (2 ^ (s.B (10^610))) :=
  compareLog (LogUpper.mulL (logCount s) (LogUpper.mulL (LogUpper.addL (logBand s (peak-gap/10)) (logLit s 1)
    (by decide +kernel)) (LogUpper.ofLE h0 (logBand s (10^710))) (by decide +kernel)) (by decide +kernel))
    (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostPacket415 (s : Scale) :
    (((s.B (peak-gap/10)) + 1) * 12) ≤ (s.B (10^1020)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (peak-gap/10))) (Form.toUpper (lit s 1))
    (by decide +kernel)) (Form.toUpper (lit s 12))) (band s (10^1020)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate52 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^610)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate64 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^610)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate111 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^610)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate115 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^610)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate82 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^600))) :
    ((x0 * (s.B (10^600))) + (s.B (10^600))) ≤ (s.B (10^610)) :=
  compareDirect (Upper.addL (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^600)))) (Form.toUpper
    (band s (10^600)))) (Form.toUpper (band s (10^600))) (by decide +kernel)) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate83 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^610)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate84 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^610)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate140 (s : Scale) :
    (s.N * (s.B (peak-gap/10))) ≤ (2 ^ (s.B (10^610))) :=
  compareLog (LogUpper.mulL (logCount s) (logBand s (peak-gap/10)) (by decide +kernel)) (band s
    (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate144 (s : Scale) :
    ((s.N ^ 2) + 1) ≤ (2 ^ (s.B (10^610))) :=
  compareLog (LogUpper.addL (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (logLit s 1) (by decide +kernel))
    (band s (10^610)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate165 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^620)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^620)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate166 (s : Scale) :
    (((s.B (10^610)) + 2) * ((s.B (10^600)) + 3)) ≤ (s.B (10^620)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^610))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Form.toUpper (band s (10^600))) (Form.toUpper (lit s 3)) (by decide +kernel))) (band s
    (10^620)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate170 (s : Scale) :
    (s.B (10^600)) ≤ (s.B (10^620)) :=
  compareDirect (Form.toUpper (band s (10^600))) (band s (10^620)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate172 (s : Scale) :
    (s.B (10^610)) ≤ (s.B (10^620)) :=
  compareDirect (Form.toUpper (band s (10^610))) (band s (10^620)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate181 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 1000000)) :
    ((((x0 * 2) + (s.B (10^620))) + 0) + 1) ≤ (s.B (10^630)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addR (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s 1000000)))
    (Form.toUpper (lit s 2))) (Form.toUpper (band s (10^620))) (by decide +kernel)) (Form.toUpper (lit s 0))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^630)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate183 (s : Scale) :
    (0 + (s.B (10^610))) ≤ (s.B (10^630)) :=
  compareDirect (Upper.addR (Form.toUpper (lit s 0)) (Form.toUpper (band s (10^610))) (by decide +kernel))
    (band s (10^630)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate212 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^620))) :
    (((x0 * 2) + (((0 + (((s.B (10^600)) + (x0 * ((s.B (10^620)) + 2))) + 2)) + (0 + (((s.B (10^9)) + (x0 * ((s.B (10^630)) + 2))) + 2))) + 1)) + 1) ≤ (s.B (10^700)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^620))))
    (Form.toUpper (lit s 2))) (Upper.addL (Upper.addR (Upper.addR (Form.toUpper (lit s 0)) (Upper.addL
    (Upper.addR (Form.toUpper (band s (10^600))) (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s
    (10^620)))) (Upper.addL (Form.toUpper (band s (10^620))) (Form.toUpper (lit s 2)) (by decide +kernel)))
    (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel)) (by decide +kernel)) (Upper.addR
    (Form.toUpper (lit s 0)) (Upper.addL (Upper.addR (Form.toUpper (band s (10^9))) (Upper.mul
    (Upper.ofLE h0 (Form.toUpper (band s (10^620)))) (Upper.addL (Form.toUpper (band s (10^630)))
    (Form.toUpper (lit s 2)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^700)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostSimulate223 (s : Scale) :
    4 ≤ (s.B 30000) :=
  compareDirect (Form.toUpper (lit s 4)) (band s 30000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostVerify126 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (((s.B 1000000) + ((peak-gap/10) * s.T)) ^ 2)) :
    (((s.B (peak-gap/15)) + ((((x0 + 1) * (((s.B (peak-gap/10)) * ((s.B (10^710)) + 1)) + 1)) + (s.B (peak-gap/30))) + 1)) + 1) ≤ (s.B (peak-gap/40)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (peak-gap/15))) (Upper.addL (Upper.addR
    (Upper.mul (Upper.addL (Upper.ofLE h0 (Upper.pow (Upper.addL (Form.toUpper (band s 1000000))
    (Upper.mul (Form.toUpper (lit s (peak-gap/10))) (Form.toUpper (rounds s))) (by decide +kernel)) 2))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.addL (Upper.mul (Form.toUpper (band s
    (peak-gap/10))) (Upper.addL (Form.toUpper (band s (10^710))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (band s (peak-gap/30))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s (peak-gap/40)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostVerify131 (s : Scale) :
    (((s.B (10^9)) + (((s.B 1000000) + 1) * ((s.B (peak-gap/40)) + 1))) + 1) ≤ (s.B (peak-gap/50)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^9))) (Upper.mul (Upper.addL
    (Form.toUpper (band s 1000000)) (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.addL
    (Form.toUpper (band s (peak-gap/40))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (peak-gap/50)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostVerify134 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (peak-gap/40))) :
    (2 * x0) < (s.B (peak)) :=
  compareStrict (Upper.mul (Form.toUpper (lit s 2)) (Upper.ofLE h0 (Form.toUpper (band s
    (peak-gap/40))))) (band s (peak)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostVerify150 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (((s.B 1000000) + ((peak-gap/10) * s.T)) ^ 2))
    (h1 : x1 ≤ (s.B (10^710))) :
    ((((((((s.B (peak-gap/10)) * ((x1 * 2) + 1)) + (x0 * (((s.B (peak-gap/10)) * ((x1 * ((0 + ((0 + (((x1 + 3) * 3) + 1)) + 3)) + 2)) + 1)) + 1))) + 1) + ((s.B (peak-gap/10)) * ((x1 * 2) + 1))) + 1) + (s.B (10^1020))) + 1) ≤ (s.B (10^1030)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Upper.addL (Upper.addL (Upper.addR (Upper.mul
    (Form.toUpper (band s (peak-gap/10))) (Upper.addL (Upper.mul (Upper.ofLE h1 (Form.toUpper (band s
    (10^710)))) (Form.toUpper (lit s 2))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Upper.mul
    (Upper.ofLE h0 (Upper.pow (Upper.addL (Form.toUpper (band s 1000000)) (Upper.mul (Form.toUpper (lit s
    (peak-gap/10))) (Form.toUpper (rounds s))) (by decide +kernel)) 2)) (Upper.addL (Upper.mul
    (Form.toUpper (band s (peak-gap/10))) (Upper.addL (Upper.mul (Upper.ofLE h1 (Form.toUpper (band s
    (10^710)))) (Upper.addL (Upper.addR (Form.toUpper (lit s 0)) (Upper.addL (Upper.addR (Form.toUpper
    (lit s 0)) (Upper.addL (Upper.mul (Upper.addL (Upper.ofLE h1 (Form.toUpper (band s (10^710))))
    (Form.toUpper (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 3))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 3)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 2)) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.mul (Form.toUpper (band s (peak-gap/10))) (Upper.addL (Upper.mul (Upper.ofLE h1 (Form.toUpper
    (band s (10^710)))) (Form.toUpper (lit s 2))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (band s (10^1020))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^1030)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostVerify157 (s : Scale) :
    ((((s.B (10^1030)) + (s.B (10^1020))) + 0) + 1) ≤ (s.B (10^1100)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addL (Form.toUpper (band s (10^1030))) (Form.toUpper
    (band s (10^1020))) (by decide +kernel)) (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper
    (lit s 1)) (by decide +kernel)) (band s (10^1100)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estHostVerify285 (s : Scale) {x0 x1 x2 : ℕ}
    (h0 : x0 ≤ ((2 * (s.B 1000000)) + 1))
    (h1 : x1 ≤ ((s.B 1000000) * (s.B (peak))))
    (h2 : x2 ≤ (s.B (peak+10^9))) :
    ((((x1 * 2) + ((((x0 * 2) + 0) + 0) + 1)) + (0 + ((((s.B (peak-gap/50)) + (s.B (10^1100))) + (x2 * 2)) + 2))) + 1) ≤ (s.B (10^1200)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Upper.mul (Upper.ofLE h1 (Upper.mul (Form.toUpper
    (band s 1000000)) (Form.toUpper (band s (peak))))) (Form.toUpper (lit s 2))) (Upper.addL (Upper.addL
    (Upper.addL (Upper.mul (Upper.ofLE h0 (Upper.addL (Upper.mul (Form.toUpper (lit s 2)) (Form.toUpper
    (band s 1000000))) (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 2)))
    (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper (lit s 0)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Upper.addR (Form.toUpper (lit s 0))
    (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (band s (peak-gap/50))) (Form.toUpper (band s
    (10^1100))) (by decide +kernel)) (Upper.mul (Upper.ofLE h2 (Form.toUpper (band s (peak+10^9))))
    (Form.toUpper (lit s 2))) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^1200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost63 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 200)) :
    x0 ≤ (s.B 1000) :=
  compareDirect (Upper.ofLE h0 (Form.toUpper (band s 200))) (band s 1000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost75 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ ((3 * (s.B 1000000)) + 2)) :
    (x0 * 5) ≤ (s.B (10^9)) :=
  compareDirect (Upper.mul (Upper.ofLE h0 (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Form.toUpper
    (band s 1000000))) (Form.toUpper (lit s 2)) (by decide +kernel))) (Form.toUpper (lit s 5))) (band s
    (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost90 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 200)) :
    ((x0 + 2) + (x0 + 2)) ≤ (s.B 1000) :=
  compareDirect (Upper.addR (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s 200))) (Form.toUpper (lit s 2))
    (by decide +kernel)) (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s 200))) (Form.toUpper (lit s 2))
    (by decide +kernel)) (by decide +kernel)) (band s 1000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost97 (s : Scale) {x0 x1 x2 : ℕ}
    (h0 : x0 ≤ ((3 * (s.B 1000000)) + 2))
    (h1 : x1 ≤ ((2 * (s.B 1000000)) + 1))
    (h2 : x2 ≤ (s.B 1000000)) :
    ((((1 + (x0 * 2)) + 1) + ((s.B 1000000) * (((1 + (((x2 * 3) + (x1 * 2)) + 1)) + 1) + 1))) + 1) ≤ (s.B (10^10)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.mul
    (Upper.ofLE h0 (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Form.toUpper (band s 1000000)))
    (Form.toUpper (lit s 2)) (by decide +kernel))) (Form.toUpper (lit s 2))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.mul (Form.toUpper (band s 1000000)) (Upper.addL
    (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.addL (Upper.addR (Upper.mul (Upper.ofLE h2
    (Form.toUpper (band s 1000000))) (Form.toUpper (lit s 3))) (Upper.mul (Upper.ofLE h1 (Upper.addL
    (Upper.mul (Form.toUpper (lit s 2)) (Form.toUpper (band s 1000000))) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (Form.toUpper (lit s 2))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^10)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost104 (s : Scale) :
    (((s.B (10^9)) + (4 * ((s.B (10^10)) + 1))) + 1) ≤ (s.B (10^20)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^9))) (Upper.mul (Form.toUpper (lit s 4))
    (Upper.addL (Form.toUpper (band s (10^10))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost137 (s : Scale) :
    ((s.N ^ 2) + (2 ^ (s.B 1))) ≤ (2 ^ (s.B (10^9))) :=
  compareLog (LogUpper.addL (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (LogUpper.pow (logTwo s)
    (Form.toUpper (band s 1))) (by decide +kernel)) (band s (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost147 (s : Scale) :
    ((2 ^ (s.B 1)) + ((s.N ^ 2) + (s.N ^ 2))) ≤ (2 ^ (s.B (10^9))) :=
  compareLog (LogUpper.addR (LogUpper.pow (logTwo s) (Form.toUpper (band s 1))) (LogUpper.addR
    (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (LogUpper.pow (logCount s) (Form.toUpper (lit s 2)))
    (by decide +kernel)) (by decide +kernel)) (band s (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost157 (s : Scale) :
    ((1 + ((s.B 1000000) * 2)) + 1) ≤ (s.B (10^9)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.mul (Form.toUpper (band s 1000000))
    (Form.toUpper (lit s 2))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s
    (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost160 (s : Scale) :
    (s.N ^ 2) ≤ (2 ^ (s.B (10^9))) :=
  compareLog (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (band s (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost160b (s : Scale) :
    (((s.B (10^9)) + 2) * 3) ≤ (s.B (10^10)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^9))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Form.toUpper (lit s 3))) (band s (10^10)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost164 (s : Scale) :
    (s.N ^ 2) ≤ (2 ^ (s.B (10^9))) :=
  compareLog (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (band s (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost165 (s : Scale) :
    ((s.N ^ 2) + (s.N ^ 2)) ≤ (2 ^ (s.B (10^9))) :=
  compareLog (LogUpper.addR (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (LogUpper.pow (logCount s)
    (Form.toUpper (lit s 2))) (by decide +kernel)) (band s (10^9)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost166 (s : Scale) :
    (((s.B (10^9)) + 2) * (((((s.B (10^9)) + 2) * ((0 + (s.B (10^10))) + (3 * ((s.B (10^9)) + 2)))) + 0) + 3)) ≤ (s.B (10^12)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^9))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addL (Upper.mul (Upper.addL (Form.toUpper (band s (10^9))) (Form.toUpper (lit s 2))
    (by decide +kernel)) (Upper.addL (Upper.addR (Form.toUpper (lit s 0)) (Form.toUpper (band s
    (10^10))) (by decide +kernel)) (Upper.mul (Form.toUpper (lit s 3)) (Upper.addL (Form.toUpper (band s
    (10^9))) (Form.toUpper (lit s 2)) (by decide +kernel))) (by decide +kernel))) (Form.toUpper (lit s 0))
    (by decide +kernel)) (Form.toUpper (lit s 3)) (by decide +kernel))) (band s (10^12)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost170 (s : Scale) :
    (2 ^ (s.B (10^9))) ≤ (2 ^ (s.B (10^20))) :=
  compareLog (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^9)))) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost174 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 200)) :
    (((s.B (10^9)) + (x0 + 1)) + 1) ≤ (s.B (10^20)) :=
  compareDirect (Upper.addL (Upper.addL (Form.toUpper (band s (10^9))) (Upper.addL (Upper.ofLE h0
    (Form.toUpper (band s 200))) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost178 (s : Scale) :
    1 ≤ (s.B (10^20)) :=
  compareDirect (Form.toUpper (lit s 1)) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost179 (s : Scale) :
    (((s.B (10^9)) + 2) * ((((((s.B (10^9)) + (s.B (10^10))) + 0) + 1) + 1) + 2)) ≤ (s.B (10^20)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^9))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addL (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (band s (10^9)))
    (Form.toUpper (band s (10^10))) (by decide +kernel)) (Form.toUpper (lit s 0)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 2)) (by decide +kernel))) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseALoomHost186 (s : Scale) :
    (((s.B (10^9)) + 2) * ((1 + ((((s.B (10^9)) + (s.B (10^12))) + 0) + 1)) + 2)) ≤ (s.B (10^20)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^9))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.addL (Upper.addL (Upper.addR (Form.toUpper
    (band s (10^9))) (Form.toUpper (band s (10^12))) (by decide +kernel)) (Form.toUpper (lit s 0)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel)))
    (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed68 (s : Scale) :
    ((((5 * (((s.B (10^20)) + (s.B (10^100))) + 1)) + 24) + (((s.B (10^20)) + (s.B (10^100))) + 1)) + 1) ≤ (s.B (10^200)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addL (Upper.mul (Form.toUpper (lit s 5)) (Upper.addL
    (Upper.addR (Form.toUpper (band s (10^20))) (Form.toUpper (band s (10^100))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 24)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (band s (10^20))) (Form.toUpper (band s (10^100))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed87 (s : Scale) :
    (s.B 1) ≤ (s.B 1000) :=
  compareDirect (Form.toUpper (band s 1)) (band s 1000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed88 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 1)) :
    (x0 + 1) ≤ (s.B (10^20)) :=
  compareDirect (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s 1))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed99 (s : Scale) :
    (s.B (10^20)) ≤ (s.B (10^200)) :=
  compareDirect (Form.toUpper (band s (10^20))) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed111 (s : Scale) :
    (s.B (10^100)) ≤ (s.B (10^200)) :=
  compareDirect (Form.toUpper (band s (10^100))) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed121 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^20))) :
    ((x0 + 3) * 3) ≤ (s.B (10^200)) :=
  compareDirect (Upper.mul (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s (10^20)))) (Form.toUpper
    (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 3))) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed123 (s : Scale) :
    ((1 + (((s.B 1000000) + 1) + 1)) + 1) ≤ (s.B (10^20)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.addL (Upper.addL (Form.toUpper
    (band s 1000000)) (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed125 (s : Scale) :
    ((3 * ((s.B (10^20)) + ((3 * ((s.B (10^20)) + (((((((s.B (10^20)) + (s.B (10^100))) + 1) + 3) + 1) + (((((s.B (10^20)) + (s.B (10^100))) + 1) + 3) + 1)) + 1))) + 5))) + 5) ≤ (s.B (10^200)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addR (Form.toUpper (band s
    (10^20))) (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addR (Form.toUpper (band s
    (10^20))) (Upper.addL (Upper.addR (Upper.addL (Upper.addL (Upper.addL (Upper.addR (Form.toUpper
    (band s (10^20))) (Form.toUpper (band s (10^100))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.addL (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (band s (10^20))) (Form.toUpper (band s
    (10^100))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 3))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel))
    (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel)) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed131 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 1)) :
    x0 ≤ (s.B (10^20)) :=
  compareDirect (Upper.ofLE h0 (Form.toUpper (band s 1))) (band s (10^20)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed134 (s : Scale) :
    ((((s.B (10^20)) + 1) + ((s.B (10^20)) + 1)) + ((s.B (10^20)) + 8)) ≤ (s.B (10^200)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Form.toUpper (band s (10^20))) (Form.toUpper (lit s 1))
    (by decide +kernel)) (Upper.addL (Form.toUpper (band s (10^20))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Upper.addL (Form.toUpper (band s (10^20))) (Form.toUpper (lit s 8)) (by decide +kernel))
    (by decide +kernel)) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseASpeed136 (s : Scale) :
    (((s.B (10^20)) + 1) + ((s.B (10^20)) + 1)) ≤ (s.B (10^200)) :=
  compareDirect (Upper.addR (Upper.addL (Form.toUpper (band s (10^20))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.addL (Form.toUpper (band s (10^20))) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))
    (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs50 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^960))) :
    (((((s.B (10^200)) + (x0 * ((s.B (10^225)) + 1))) + 1) + ((s.B (10^950)) * (((3 * (s.B (10^200))) + 1) + 1))) + 1) ≤ (s.B (10^1100)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (band s (10^200)))
    (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^960)))) (Upper.addL (Form.toUpper (band s
    (10^225))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 1))
    (by decide +kernel)) (Upper.mul (Form.toUpper (band s (10^950))) (Upper.addL (Upper.addL (Upper.mul
    (Form.toUpper (lit s 3)) (Form.toUpper (band s (10^200)))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s (10^1100)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs81 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (s.B (10^960)))
    (h1 : x1 ≤ (s.B (10^210))) :
    (((x0 * (((((s.B (10^220)) + 2) * 2) + 1) + 1)) + (x0 * ((x0 * (((0 + ((x1 + 3) * 3)) + 1) + 1)) + 1))) + 1) ≤ (s.B (10^980)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^960))))
    (Upper.addL (Upper.addL (Upper.mul (Upper.addL (Form.toUpper (band s (10^220))) (Form.toUpper (lit s 2))
    (by decide +kernel)) (Form.toUpper (lit s 2))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s
    (10^960)))) (Upper.addL (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^960)))) (Upper.addL
    (Upper.addL (Upper.addR (Form.toUpper (lit s 0)) (Upper.mul (Upper.addL (Upper.ofLE h1 (Form.toUpper
    (band s (10^210)))) (Form.toUpper (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 3))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s (10^980)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs90 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^200))) :
    ((s.B (10^950)) * (((s.B (10^950)) * (((0 + ((((1 + x0) + 3) * 3) + 1)) + 1) + 1)) + 1)) ≤ (s.B (10^980)) :=
  compareDirect (Upper.mul (Form.toUpper (band s (10^950))) (Upper.addL (Upper.mul (Form.toUpper (band s
    (10^950))) (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (lit s 0)) (Upper.addL (Upper.mul
    (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.ofLE h0 (Form.toUpper (band s (10^200))))
    (by decide +kernel)) (Form.toUpper (lit s 3)) (by decide +kernel)) (Form.toUpper (lit s 3)))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel))) (band s
    (10^980)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs99 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (s.B (10^200)))
    (h1 : x1 ≤ (s.B (10^200))) :
    ((s.B (10^950)) * (((0 + ((1 + x1) * (((((1 + x0) * 0) + ((s.B (10^200)) + 1)) + 0) + 2))) + 1) + 1)) ≤ (s.B (10^980)) :=
  compareDirect (Upper.mul (Form.toUpper (band s (10^950))) (Upper.addL (Upper.addL (Upper.addR
    (Form.toUpper (lit s 0)) (Upper.mul (Upper.addR (Form.toUpper (lit s 1)) (Upper.ofLE h1
    (Form.toUpper (band s (10^200)))) (by decide +kernel)) (Upper.addL (Upper.addL (Upper.addR
    (Upper.mul (Upper.addR (Form.toUpper (lit s 1)) (Upper.ofLE h0 (Form.toUpper (band s (10^200)))) (by decide +kernel))
    (Form.toUpper (lit s 0))) (Upper.addL (Form.toUpper (band s (10^200))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel)))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)))
    (band s (10^980)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs122 (s : Scale) :
    (((s.B (10^200)) + 2) * ((s.B (10^200)) + 3)) ≤ (s.B (10^250)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^200))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Form.toUpper (band s (10^200))) (Form.toUpper (lit s 3)) (by decide +kernel))) (band s
    (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs123 (s : Scale) :
    (s.B (10^200)) ≤ (s.B (10^250)) :=
  compareDirect (Form.toUpper (band s (10^200))) (band s (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs126 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (2 ^ (s.B (10^200)))) :
    x0 ≤ (2 ^ (s.B (10^250))) :=
  compareLog (LogUpper.ofLE h0 (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^200))))) (band s
    (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs127 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (2 ^ (s.B (10^200)))) :
    x0 ≤ (2 ^ (s.B (10^250))) :=
  compareLog (LogUpper.ofLE h0 (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^200))))) (band s
    (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs129 (s : Scale) :
    3 ≤ (s.B (10^250)) :=
  compareDirect (Form.toUpper (lit s 3)) (band s (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs130 (s : Scale) :
    ((s.B (10^200)) + (s.B (10^250))) ≤ (s.B (10^260)) :=
  compareDirect (Upper.addR (Form.toUpper (band s (10^200))) (Form.toUpper (band s (10^250))) (by decide +kernel))
    (band s (10^260)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs138 (s : Scale) :
    ((s.B (10^950)) * (0 + ((s.B (10^260)) + 1))) ≤ (s.B (10^980)) :=
  compareDirect (Upper.mul (Form.toUpper (band s (10^950))) (Upper.addR (Form.toUpper (lit s 0))
    (Upper.addL (Form.toUpper (band s (10^260))) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)))
    (band s (10^980)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs152 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^960))) :
    (x0 * (s.B (10^220))) ≤ (s.B (10^980)) :=
  compareDirect (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^960)))) (Form.toUpper (band s
    (10^220)))) (band s (10^980)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs158 (s : Scale) :
    ((s.B (10^980)) + (((s.B (10^980)) + 2) * ((s.B (10^980)) + 3))) ≤ (s.B (10^990)) :=
  compareDirect (Upper.addR (Form.toUpper (band s (10^980))) (Upper.mul (Upper.addL (Form.toUpper (band s
    (10^980))) (Form.toUpper (lit s 2)) (by decide +kernel)) (Upper.addL (Form.toUpper (band s
    (10^980))) (Form.toUpper (lit s 3)) (by decide +kernel))) (by decide +kernel)) (band s (10^990)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs161 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^210))) :
    (((s.B (10^980)) + (((s.B (10^980)) + (((s.B (10^980)) + ((s.B (10^990)) * (((((s.B (10^990)) + (s.B (10^990))) + 2) * (((s.B (10^990)) * ((((s.B (10^990)) + (s.B (10^990))) + 2) * (((x0 * (((s.B (10^990)) + (s.B (10^990))) + 2)) + (s.B (10^990))) + 3))) + 2)) + 1))) + 1)) + 1)) + 1) ≤ (s.B (10^1000)) :=
  compareDirect (Upper.addL (Upper.addR (Form.toUpper (band s (10^980))) (Upper.addL (Upper.addR
    (Form.toUpper (band s (10^980))) (Upper.addL (Upper.addR (Form.toUpper (band s (10^980))) (Upper.mul
    (Form.toUpper (band s (10^990))) (Upper.addL (Upper.mul (Upper.addL (Upper.addR (Form.toUpper (band s
    (10^990))) (Form.toUpper (band s (10^990))) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.mul (Form.toUpper (band s (10^990))) (Upper.mul (Upper.addL (Upper.addR
    (Form.toUpper (band s (10^990))) (Form.toUpper (band s (10^990))) (by decide +kernel)) (Form.toUpper
    (lit s 2)) (by decide +kernel)) (Upper.addL (Upper.addL (Upper.mul (Upper.ofLE h0 (Form.toUpper
    (band s (10^210)))) (Upper.addL (Upper.addR (Form.toUpper (band s (10^990))) (Form.toUpper (band s
    (10^990))) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))) (Form.toUpper (band s
    (10^990))) (by decide +kernel)) (Form.toUpper (lit s 3)) (by decide +kernel)))) (Form.toUpper (lit s 2))
    (by decide +kernel))) (Form.toUpper (lit s 1)) (by decide +kernel))) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^1000)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs179 (s : Scale) :
    ((((s.B (10^1000)) + ((s.B (10^950)) * (2 * ((0 + ((s.B (10^200)) + 1)) + 6)))) + 0) + 1) ≤ (s.B (10^1100)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addL (Form.toUpper (band s (10^1000))) (Upper.mul
    (Form.toUpper (band s (10^950))) (Upper.mul (Form.toUpper (lit s 2)) (Upper.addL (Upper.addR
    (Form.toUpper (lit s 0)) (Upper.addL (Form.toUpper (band s (10^200))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 6)) (by decide +kernel)))) (by decide +kernel))
    (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s
    (10^1100)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs223 (s : Scale) :
    ((s.B 1000) + 10) ≤ (s.B 10000) :=
  compareDirect (Upper.addL (Form.toUpper (band s 1000)) (Form.toUpper (lit s 10)) (by decide +kernel))
    (band s 10000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs225 (s : Scale) {x0 : ℕ}
    (h0 : x0 < (s.B (10^960))) :
    (((((x0 + 1) * (s.B (10^230))) + (s.B (10^1100))) + 6) ^ 4) ≤ (s.B (10^1400)) :=
  compareDirect (Upper.pow (Upper.addL (Upper.addR (Upper.mul (Upper.addL (Upper.ofLE h0.le
    (Form.toUpper (band s (10^960)))) (Form.toUpper (lit s 1)) (by decide +kernel)) (Form.toUpper (band s
    (10^230)))) (Form.toUpper (band s (10^1100))) (by decide +kernel)) (Form.toUpper (lit s 6)) (by decide +kernel)) 4)
    (band s (10^1400)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBSlabs274 (s : Scale) :
    ((s.N * (s.B (peak-gap/2))) + 2) ≤ ((s.N * (s.B (peak-gap/2))) * (s.B 1)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (count s)) (Form.toUpper (band s (peak-gap/2))))
    (Form.toUpper (lit s 2)) (by decide +kernel)) (Form.mul (Form.mul (count s) (band s (peak-gap/2)))
    (band s 1)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput144 (s : Scale) :
    ((s.N * (s.B (peak-gap/2))) * (s.B 1)) ≤ (s.N * (s.B (peak-gap/10))) :=
  compareDirect (Upper.mul (Upper.mul (Form.toUpper (count s)) (Form.toUpper (band s (peak-gap/2))))
    (Form.toUpper (band s 1))) (Form.mul (count s) (band s (peak-gap/10))) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput307 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 20000)) :
    ((x0 + 3) * 3) ≤ (s.B 21000) :=
  compareDirect (Upper.mul (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s 20000))) (Form.toUpper (lit s 3))
    (by decide +kernel)) (Form.toUpper (lit s 3))) (band s 21000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput315 (s : Scale) :
    ((s.B (10^960)) * (2 ^ (s.B 10100))) ≤ (2 ^ (s.B 20000)) :=
  compareLog (LogUpper.mulR (logBand s (10^960)) (LogUpper.pow (logTwo s) (Form.toUpper (band s 10100)))
    (by decide +kernel)) (band s 20000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput321 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 21000)) :
    x0 ≤ (max 4 (s.B 30000)) :=
  Nat.le_trans (compareDirect (Upper.ofLE h0 (Form.toUpper (band s 21000))) (band s 30000) (by decide +kernel))
    (le_max_right _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput326 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 1)) :
    (x0 + 1) ≤ (s.B 2) :=
  compareDirect (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s 1))) (Form.toUpper (lit s 1)) (by decide +kernel))
    (band s 2) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput330 (s : Scale) :
    ((s.B (10^230)) * 2) ≤ (s.B (10^240)) :=
  compareDirect (Upper.mul (Form.toUpper (band s (10^230))) (Form.toUpper (lit s 2))) (band s (10^240))
    (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput332 (s : Scale) :
    (s.B 1000) ≤ (s.B 30000) :=
  compareDirect (Form.toUpper (band s 1000)) (band s 30000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput339 (s : Scale) :
    (s.B (10^960)) ≤ (2 ^ (s.B 20000)) :=
  compareLog (logBand s (10^960)) (band s 20000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput341 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 2)) :
    x0 ≤ (2 ^ (s.B 20000)) :=
  compareLog (LogUpper.ofLE h0 (logBand s 2)) (band s 20000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput343 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^240))) :
    x0 ≤ (2 ^ (s.B 20000)) :=
  compareLog (LogUpper.ofLE h0 (logBand s (10^240))) (band s 20000) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput347 (s : Scale) :
    ((3 * ((s.B (10^210)) + ((3 * ((s.B 21000) + ((3 * ((s.B (10^200)) + (((((s.B (10^200)) + (s.B 21000)) + 1) + ((3 * ((((s.B 21000) + (s.B 21000)) + 1) + (((s.B 21000) + (s.B 21000)) + 1))) + 5)) + 1))) + 5))) + 5))) + 5) ≤ (s.B (10^600)) :=
  compareDirect (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addL (Form.toUpper (band s
    (10^210))) (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addR (Form.toUpper (band s 21000))
    (Upper.addL (Upper.mul (Form.toUpper (lit s 3)) (Upper.addR (Form.toUpper (band s (10^200)))
    (Upper.addL (Upper.addL (Upper.addL (Upper.addL (Form.toUpper (band s (10^200))) (Form.toUpper (band s 21000))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (Upper.addL (Upper.mul
    (Form.toUpper (lit s 3)) (Upper.addR (Upper.addL (Upper.addR (Form.toUpper (band s 21000))
    (Form.toUpper (band s 21000)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (band s 21000)) (Form.toUpper (band s 21000)) (by decide +kernel))
    (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (by decide +kernel)))
    (Form.toUpper (lit s 5)) (by decide +kernel)) (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel))
    (by decide +kernel))) (Form.toUpper (lit s 5)) (by decide +kernel)) (band s (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput353 (s : Scale) :
    (((((s.B (10^200)) + 0) + 1) + 2) + 1) ≤ (s.B (10^600)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addL (Upper.addL (Form.toUpper (band s (10^200)))
    (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (lit s 2)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s
    (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput360 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^225))) :
    (((((((s.B (10^200)) + (s.B 21000)) + 1) + (s.B (10^225))) + 1) + ((2 + (x0 * 2)) + 1)) + 1) ≤ (s.B (10^600)) :=
  compareDirect (Upper.addL (Upper.addR (Upper.addL (Upper.addR (Upper.addL (Upper.addL (Form.toUpper
    (band s (10^200))) (Form.toUpper (band s 21000)) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Form.toUpper (band s (10^225))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (lit s 2)) (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s
    (10^225)))) (Form.toUpper (lit s 2))) (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput388 (s : Scale) :
    (((1 + (s.B (10^220))) + 0) + 1) ≤ (s.B (10^250)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Form.toUpper (band s
    (10^220))) (by decide +kernel)) (Form.toUpper (lit s 0)) (by decide +kernel)) (Form.toUpper (lit s 1))
    (by decide +kernel)) (band s (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput396 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ 1)
    (h1 : x1 ≤ (2 ^ ((s.B (10^250)) + (s.B (10^250))))) :
    (x0 * x1) ≤ (2 ^ (s.B (10^260))) :=
  compareLog (LogUpper.mulR (LogUpper.ofLE h0 (logLit s 1)) (LogUpper.ofLE h1 (LogUpper.pow (logTwo s)
    (Upper.addR (Form.toUpper (band s (10^250))) (Form.toUpper (band s (10^250))) (by decide +kernel))))
    (by decide +kernel)) (band s (10^260)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput402 (s : Scale) {x0 x1 : ℕ}
    (h0 : x0 ≤ (2 ^ (s.B 1)))
    (h1 : x1 ≤ (2 ^ (s.B (10^260)))) :
    (x0 + x1) ≤ (2 ^ (s.B (10^270))) :=
  compareLog (LogUpper.addR (LogUpper.ofLE h0 (LogUpper.pow (logTwo s) (Form.toUpper (band s 1))))
    (LogUpper.ofLE h1 (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^260))))) (by decide +kernel))
    (band s (10^270)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput406 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^210))) :
    (((s.B (10^270)) + 2) * ((1 + (((s.B (10^260)) + 2) * ((0 + ((s.B (10^250)) * ((((s.B (10^250)) + (s.B (10^250))) + 2) * (((x0 * ((0 + (s.B (10^250))) + 2)) + (s.B (10^250))) + 3)))) + (3 * ((s.B (10^260)) + 2))))) + 2)) ≤ (s.B (10^300)) :=
  compareDirect (Upper.mul (Upper.addL (Form.toUpper (band s (10^270))) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addR (Form.toUpper (lit s 1)) (Upper.mul (Upper.addL (Form.toUpper (band s
    (10^260))) (Form.toUpper (lit s 2)) (by decide +kernel)) (Upper.addR (Upper.addR (Form.toUpper (lit s 0))
    (Upper.mul (Form.toUpper (band s (10^250))) (Upper.mul (Upper.addL (Upper.addR (Form.toUpper (band s
    (10^250))) (Form.toUpper (band s (10^250))) (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))
    (Upper.addL (Upper.addL (Upper.mul (Upper.ofLE h0 (Form.toUpper (band s (10^210)))) (Upper.addL
    (Upper.addR (Form.toUpper (lit s 0)) (Form.toUpper (band s (10^250))) (by decide +kernel))
    (Form.toUpper (lit s 2)) (by decide +kernel))) (Form.toUpper (band s (10^250))) (by decide +kernel))
    (Form.toUpper (lit s 3)) (by decide +kernel)))) (by decide +kernel)) (Upper.mul (Form.toUpper (lit s 3))
    (Upper.addL (Form.toUpper (band s (10^260))) (Form.toUpper (lit s 2)) (by decide +kernel))) (by decide +kernel)))
    (by decide +kernel)) (Form.toUpper (lit s 2)) (by decide +kernel))) (band s (10^300)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput421 (s : Scale) :
    (2 ^ (s.B (10^270))) ≤ (2 ^ (s.B (10^300))) :=
  compareLog (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^270)))) (band s (10^300)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput422 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 2)) :
    x0 ≤ (s.B (10^300)) :=
  compareDirect (Upper.ofLE h0 (Form.toUpper (band s 2))) (band s (10^300)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput435 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B (10^240))) :
    x0 ≤ (s.B (10^250)) :=
  compareDirect (Upper.ofLE h0 (Form.toUpper (band s (10^240)))) (band s (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput442 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 21000)) :
    (x0 + 1) ≤ (max 4 (s.B 30000)) :=
  Nat.le_trans (compareDirect (Upper.addL (Upper.ofLE h0 (Form.toUpper (band s 21000))) (Form.toUpper
    (lit s 1)) (by decide +kernel)) (band s 30000) (by decide +kernel)) (le_max_right _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput443 (s : Scale) :
    1 ≤ (s.B (10^250)) :=
  compareDirect (Form.toUpper (lit s 1)) (band s (10^250)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput461 (s : Scale) :
    (8 + (s.B (10^250))) ≤ (s.B (10^260)) :=
  compareDirect (Upper.addR (Form.toUpper (lit s 8)) (Form.toUpper (band s (10^250))) (by decide +kernel))
    (band s (10^260)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput474 (s : Scale) :
    ((s.B (10^250)) + ((s.B (10^300)) + (1 + (s.B (10^260))))) ≤ (s.B (10^600)) :=
  compareDirect (Upper.addR (Form.toUpper (band s (10^250))) (Upper.addL (Form.toUpper (band s
    (10^300))) (Upper.addR (Form.toUpper (lit s 1)) (Form.toUpper (band s (10^260))) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (band s (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput484 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.B 2)) :
    x0 ≤ (s.B (10^200)) :=
  compareDirect (Upper.ofLE h0 (Form.toUpper (band s 2))) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput486 (s : Scale) :
    (((((s.B 1000000) * 2) + (s.B (10^200))) + 0) + 1) ≤ (s.B (10^220)) :=
  compareDirect (Upper.addL (Upper.addL (Upper.addR (Upper.mul (Form.toUpper (band s 1000000))
    (Form.toUpper (lit s 2))) (Form.toUpper (band s (10^200))) (by decide +kernel)) (Form.toUpper (lit s 0))
    (by decide +kernel)) (Form.toUpper (lit s 1)) (by decide +kernel)) (band s (10^220)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput494 (s : Scale) {x0 : ℕ}
    (h0 : x0 ≤ (s.N * (s.B (peak+10^20)))) :
    x0 ≤ (2 ^ (s.B (10^200))) :=
  compareLog (LogUpper.ofLE h0 (LogUpper.mulL (logCount s) (logBand s (peak+10^20)) (by decide +kernel)))
    (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput496 (s : Scale) :
    (s.N ^ 2) ≤ (2 ^ (s.B (10^200))) :=
  compareLog (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput502 (s : Scale) :
    (3 * (s.N * (s.B (peak-gap)))) ≤ (2 ^ (s.B (10^200))) :=
  compareLog (LogUpper.mulR (logLit s 3) (LogUpper.mulL (logCount s) (logBand s (peak-gap)) (by decide +kernel))
    (by decide +kernel)) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput506 (s : Scale) :
    (s.N ^ 2) ≤ (2 ^ (s.B (10^200))) :=
  compareLog (LogUpper.pow (logCount s) (Form.toUpper (lit s 2))) (band s (10^200)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput509 (s : Scale) :
    3 ≤ (s.B 2) :=
  compareDirect (Form.toUpper (lit s 3)) (band s 2) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput512 (s : Scale) :
    (((s.B (10^200)) + (s.B (10^220))) + ((s.B (10^220)) + 0)) ≤ (s.B (10^600)) :=
  compareDirect (Upper.addR (Upper.addR (Form.toUpper (band s (10^200))) (Form.toUpper (band s
    (10^220))) (by decide +kernel)) (Upper.addL (Form.toUpper (band s (10^220))) (Form.toUpper (lit s 0))
    (by decide +kernel)) (by decide +kernel)) (band s (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput521 (s : Scale) :
    (s.B (10^200)) ≤ (s.B (10^600)) :=
  compareDirect (Form.toUpper (band s (10^200))) (band s (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput526 (s : Scale) :
    (2 ^ (s.B (10^270))) ≤ (2 ^ (s.B (10^600))) :=
  compareLog (LogUpper.pow (logTwo s) (Form.toUpper (band s (10^270)))) (band s (10^600)) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estPhaseBOutput527 (s : Scale) :
    (s.B (10^300)) ≤ (s.B (10^600)) :=
  compareDirect (Form.toUpper (band s (10^300))) (band s (10^600)) (by decide +kernel)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.ExplicitEstimates
end ArithmeticEstimates
end Port322
namespace Port322
section Source321
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def port : Codec Port := Codec.fin 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv
variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast_port : port.Fast w 3 := by
  simpa only [len_port] using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_equiv, len_prod, len_pi, len_port]
end Codec
namespace Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mesoShrink (s : Scale) := s.B (2*gap)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mesoSize (s : Scale) := s.B (10^950)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mesoBudget (s : Scale) := s.B (10^100)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mesoWidth (s : Scale) := s.B 1000
end Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test
class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source321
section Source322
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {K X : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pulse_swap (k : Socket K) : pulse k.swap = - pulse k := by
  ext a; simp only [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  split_ifs <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩
variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emits_pulse {f : X → Socket K}
    (hf : (c.prod c).Easy w S k f) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (k+k) (fun x => pulse (f x)) :=
  Codec.Emits.add
    (.single hf (.const 1) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
    (.single (hf.snd.prod hf.fst) (.const (-1)) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emits_socketCharge {sock : X → Port → Socket K}
    (hs : ∀ p, (c.prod c).Easy w S k (fun x => sock x p)) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (4*(k+k)) (socketCharge sock) := by
  simpa only [Fintype.card_fin] using! Codec.Emits.sum (fun p => emits_pulse (hs p) hk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sum_zero_of_flip {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g : D → D} (hg : Function.Involutive g)
    (h : ∀ d, f (g d) = - f d) :
    ∑ d, f d = 0 := by
  have he : -(∑ d, f d) = ∑ d, f d := by
    simp_rw [← Finset.sum_neg_distrib, ← h]
    exact Equiv.sum_comp (Function.Involutive.toPerm g hg) f
  ext a
  have := congrFun he a
  rw [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  omega
variable {V Y : Type} [Finite K] [Finite V] {G : Map V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_pulse (a : Socket K) : load (pulse a) ≤ 2 :=
  (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem socketCharge_sparse [Fintype Y] {sock : X → Port → Socket K}
    {f : V → X} (key : X → Y) (h : G.Match (onPorts sock f)) :
    (∑ y, load ((((Multiset.tab f).filter (fun x => key x = y)).map
      (socketCharge sock)).sum)) ≤
      Nat.card {d : Dart V // key (f d.1) ≠ key (f (G.flip d).1)} * 2 := by
  let := Fintype.ofFinite V
  let q (d : Dart V) := key (f d.1)
  let m (d : Dart V) := pulse (onPorts sock f d)
  have hm (d : Dart V) : m (G.flip d) = -m d := by
    unfold m; rw [h d, pulse_swap]
  let tail (d : Dart V) := if q d ≠ q (G.flip d) then m d else 0
  have cyc (y : Y) :
      ((((Multiset.tab f).filter (fun x => key x = y)).map
        (socketCharge sock)).sum) = ∑ d, if q d = y then tail d else 0 := by
    calc
      _ = ∑ d, if q d = y then m d else 0 := by
        rw [sum_filter_post, Multiset.map_tab, Multiset.sum_tab, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : key (f v) = y <;> simp [q, hv]
        rfl
      _ = _ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        apply sum_zero_of_flip _ G.involutive
        intro d
        by_cases e : q d = q (G.flip d)
        · by_cases a : q (G.flip d) = y <;> simp [tail, Map.flip_flip, e, a, hm]
        · simp [tail, Map.flip_flip, e, Ne.symm e]
  simp_rw [cyc]
  refine (Finset.sum_le_sum (fun _ _ => load_finset_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d, if q d ≠ q (G.flip d) then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.sum_eq_single_of_mem (q d) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
        unfold tail
        split
        · exact load_pulse _
        · exact load_zero.le
      · intro y _ hy
        rw [ite_eq_right (Ne.symm hy), load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source322
end Port322

