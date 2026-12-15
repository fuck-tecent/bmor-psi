import Mathlib
namespace WordCheck

def W (a t : ℕ) := Nat.sqrt (a*(t+1)^2) - Nat.sqrt (a*t^2)
def test (p : ℕ) : Bool :=
  if (14142135623*p) % 10000000000 < 9289000000 then true
  else if (17320508075*p) % 10000000000 < 2679000000 then true
  else if (17320508075*p) % 10000000000 > 3398000000 then true
  else decide (p.minFac ≠ p ∨ (262708-p).minFac ≠ 262708-p)

def run (d a : ℕ) : Bool := match d with
  | 0 => test a
  | k+1 => run k a && run k (a+2^k)
theorem test0 : run 13 0 = true := by decide +kernel
theorem test1 : run 13 8192 = true := by decide +kernel
theorem test2 : run 13 16384 = true := by decide +kernel
theorem test3 : run 13 24576 = true := by decide +kernel
theorem test4 : run 13 32768 = true := by decide +kernel
theorem test5 : run 13 40960 = true := by decide +kernel
theorem test6 : run 13 49152 = true := by decide +kernel
theorem test7 : run 13 57344 = true := by decide +kernel
theorem test8 : run 13 65536 = true := by decide +kernel
theorem test9 : run 13 73728 = true := by decide +kernel
theorem test10 : run 13 81920 = true := by decide +kernel
theorem test11 : run 13 90112 = true := by decide +kernel
theorem test12 : run 13 98304 = true := by decide +kernel
theorem test13 : run 13 106496 = true := by decide +kernel
theorem test14 : run 13 114688 = true := by decide +kernel
theorem test15 : run 13 122880 = true := by decide +kernel
theorem test16 : run 13 131072 = true := by decide +kernel

lemma get {d a : ℕ} (v : run d a = true) (x : ℕ)
    (l : a ≤ x) (r : x < a+2^d) : test x = true := by
  induction d generalizing a with
  | zero =>
    rw [show x=a by norm_num at r; omega]
    exact v
  | succ d ih =>
    change (run d a && run d (a+2^d)) = true at v
    rw [Bool.and_eq_true] at v
    rw [pow_succ] at r
    by_cases h : x < a+2^d
    · exact ih v.1 l h
    · exact ih v.2 (by omega) (by omega)

lemma approx (a b x : ℕ) (hl : b^2 ≤ a*10000000000^2)
    (hu : a*10000000000^2 ≤ (b+1)^2) :
    let y := Nat.sqrt (a*x^2)
    b*x < (y+1)*10000000000 ∧ y*10000000000 ≤ (b+1)*x := by
  intro y
  have s : y^2 ≤ a*x^2 := by rw [sq]; exact Nat.sqrt_le _
  have t : a*x^2 < (y+1)^2 := by rw [sq (y+1)]; exact Nat.lt_succ_sqrt (a*x^2)
  constructor
  · have g : (b*x)^2 < ((y+1)*10000000000)^2 := by
      rw [mul_pow,mul_pow]
      exact lt_of_le_of_lt ((Nat.mul_le_mul_right (x^2) hl).trans_eq (by ring :
        a*10000000000^2*x^2 = a*x^2*10000000000^2)) (Nat.mul_lt_mul_of_pos_right t (by decide))
    exact lt_of_not_ge (fun h => g.not_ge (Nat.pow_le_pow_left h _))
  · have g : (y*10000000000)^2 ≤ ((b+1)*x)^2 := by
      rw [mul_pow,mul_pow]
      exact (Nat.mul_le_mul_right _ s).trans ((le_of_eq (by ring :
        a*x^2*10000000000^2 = a*10000000000^2*x^2)).trans (Nat.mul_le_mul_right (x^2) hu))
    exact le_of_not_gt (fun h => g.not_gt (Nat.pow_lt_pow_left h (by decide)))

lemma rise (a p q : ℕ) (e : ∀ j : ℕ, j < 5 → W a (p+j) = W a (q+j)) :
    Nat.sqrt (a*(p+5)^2) + Nat.sqrt (a*q^2) =
      Nat.sqrt (a*(q+5)^2) + Nat.sqrt (a*p^2) := by
  have inc (t : ℕ) : W a t + Nat.sqrt (a*t^2) = Nat.sqrt (a*(t+1)^2) :=
    Nat.sub_add_cancel (Nat.sqrt_le_sqrt (by gcongr; omega))
  have go (j : ℕ) (hj : j ≤ 5) : Nat.sqrt (a*(p+j)^2)+Nat.sqrt (a*q^2) =
      Nat.sqrt (a*(q+j)^2)+Nat.sqrt (a*p^2) := by
    induction j with
    | zero => simp [add_comm]
    | succ j ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc q,← inc,← inc (q+j)]
      have := e j (by omega)
      specialize ih (by omega)
      omega
  exact go 5 le_rfl

lemma rem {x y : ℕ} (l : y*10000000000 ≤ x) (h : x < (y+1)*10000000000) :
    x % 10000000000 + y*10000000000 = x := by omega

lemma contradictionAt (p : ℕ) (hp : 2*p < 262708) (pr : p.Prime) (qr : Nat.Prime (262708-p))
    (word : ∀ j : ℕ, j < 6 → W 2 (p+j) = W 2 (12+j) ∧ W 3 (p+j) = W 3 (10+j))
    (ht : test p = true) : False := by
  have h2 := rise 2 p 12 (fun j h => (word j (by omega)).1)
  have h3 := rise 3 p 10 (fun j h => (word j (by omega)).2)
  have e : W 3 p = 2 := (word 0 (by decide)).2.trans (by unfold W; norm_num)
  unfold W at e
  rw [show Nat.sqrt (2*12^2)=16 by norm_num,show Nat.sqrt (2*(12+5)^2)=24 by norm_num] at h2
  rw [show Nat.sqrt (3*10^2)=17 by norm_num,show Nat.sqrt (3*(10+5)^2)=25 by norm_num] at h3
  have a := approx 2 14142135623 p (by decide) (by decide)
  have b := approx 2 14142135623 (p+5) (by decide) (by decide)
  have c := approx 3 17320508075 p (by decide) (by decide)
  have d := approx 3 17320508075 (p+5) (by decide) (by decide)
  have f := approx 3 17320508075 (p+1) (by decide) (by decide)
  have m := rem (by omega) a.1
  have k := rem (by omega) c.1
  unfold test at ht
  split_ifs at ht <;> first | omega | simp [pr.minFac_eq,qr.minFac_eq] at ht

theorem complete (p : ℕ) (hp : 2*p < 262708) : test p = true := by
  by_cases q0 : p < 8192
  · exact get test0 p (by omega) (by norm_num; omega)
  by_cases q1 : p < 16384
  · exact get test1 p (by omega) (by norm_num; omega)
  by_cases q2 : p < 24576
  · exact get test2 p (by omega) (by norm_num; omega)
  by_cases q3 : p < 32768
  · exact get test3 p (by omega) (by norm_num; omega)
  by_cases q4 : p < 40960
  · exact get test4 p (by omega) (by norm_num; omega)
  by_cases q5 : p < 49152
  · exact get test5 p (by omega) (by norm_num; omega)
  by_cases q6 : p < 57344
  · exact get test6 p (by omega) (by norm_num; omega)
  by_cases q7 : p < 65536
  · exact get test7 p (by omega) (by norm_num; omega)
  by_cases q8 : p < 73728
  · exact get test8 p (by omega) (by norm_num; omega)
  by_cases q9 : p < 81920
  · exact get test9 p (by omega) (by norm_num; omega)
  by_cases q10 : p < 90112
  · exact get test10 p (by omega) (by norm_num; omega)
  by_cases q11 : p < 98304
  · exact get test11 p (by omega) (by norm_num; omega)
  by_cases q12 : p < 106496
  · exact get test12 p (by omega) (by norm_num; omega)
  by_cases q13 : p < 114688
  · exact get test13 p (by omega) (by norm_num; omega)
  by_cases q14 : p < 122880
  · exact get test14 p (by omega) (by norm_num; omega)
  by_cases q15 : p < 131072
  · exact get test15 p (by omega) (by norm_num; omega)
  by_cases q16 : p < 139264
  · exact get test16 p (by omega) (by norm_num; omega)
  omega
end WordCheck


theorem Conjectures.Cuts.Refute537b3c7ee9c7d626273e539b : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let d := Nat.log 2 n / 3
      let W := fun a t : ℕ => Nat.sqrt (a*(t+1)^2) - Nat.sqrt (a*t^2)
      ∀ u v : ℕ, ∃ p : ℕ, 2*p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p) ∧
        ∀ j : ℕ, j < d → W 2 (p+j) = W 2 (u+j) ∧ W 3 (p+j) = W 3 (v+j)) := by
  intro claim
  obtain ⟨p,hp,pr,qr,word⟩ := claim 262708 (by decide) (by decide) 12 10
  exact WordCheck.contradictionAt p hp pr qr word (WordCheck.complete p hp)
