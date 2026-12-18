import Conjectures.TriangleLogSaving.X10.BaseX

open Filter
open scoped Topology

namespace X10

lemma x10_pow_dominates (r : ℕ) (hr : 40 ≤ r) :
    28*r^2+48*r+24 ≤ 2^(r-12) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => norm_num
  | succ k ih =>
    let s := 40+k
    have hs : 40 ≤ s := by dsimp [s]; omega
    have hn : 28*(s+1)^2+48*(s+1)+24 ≤ 2*(28*s^2+48*s+24) := by
      nlinarith [Nat.mul_le_mul_left s (show 4 ≤ s by omega)]
    have ht : 40+(k+1)-12 = (40+k-12)+1 := by omega
    rw [ht, ← Nat.add_assoc]
    refine hn.trans ?_
    rw [show (2:ℕ)^(40+k-12+1) = 2*2^(40+k-12) by rw [pow_succ,mul_comm]]
    exact Nat.mul_le_mul_left 2 (ih hs)

lemma x10_small_pow (n : ℕ) (hn : 4 ≤ n) : n+5 ≤ 2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [← Nat.add_assoc (4:ℕ) k 1, pow_succ]
    have h := ih (by omega)
    omega

theorem param : ∀ᶠ r : ℕ in Filter.atTop, let d := 2*r; let q := 2^d / 2^30;
    ∃ L m t h G : ℕ, 2^(10*r) = 2*L ∧ (∃ k : ℕ, L = 2^k) ∧ (∃ k : ℕ, m = 2^k) ∧
    L = 4*2^(r+1)*m ∧ m = 4*t*h ∧ 32 ∣ L ∧ d+1 ≤ t ∧ t ≤ q ∧ 1 ≤ h ∧ h ≤ G ∧
    q*G ≤ L/32 ∧ (q+(d+1)+4)*4^(d+1) ≤ L/32 ∧ 128*(L:ℝ) ≤ (2:ℝ)^d * h ∧
    (L:ℝ)^2 * (2*(2*(q:ℝ)+1) * (48*((h:ℝ)/G))^t * ((L:ℝ)*4^(d+1))^(d+1) *
      (96*(2*(q:ℝ)+1))^2 * 2^(d+1)) ≤ 1/(2:ℝ)^d := by
  filter_upwards [eventually_ge_atTop (40:ℕ)] with r hr
  let L : ℕ := 2^(10*r-1)
  let m : ℕ := 2^(9*r-4)
  let t : ℕ := 2^(r-12)
  let h : ℕ := 2^(8*r+6)
  let G : ℕ := 2^(8*r+24)
  let q : ℕ := 2^(2*r)/2^30
  have hq : q = 2^(2*r-30) := Nat.pow_div (by omega) (by decide)
  have hdiv : L/32 = 2^(10*r-6) := by
    change (2:ℕ)^(10*r-1)/2^5 = _
    rw [Nat.pow_div (by omega) (by decide)]
    exact congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
  have hlt : 2*r+1 ≤ t := by
    have ht := x10_pow_dominates r hr
    have h' : 2*r+1 ≤ 28*r^2+48*r+24 := by omega
    exact h'.trans ht
  dsimp only
  refine ⟨L,m,t,h,G, ?_,⟨10*r-1,rfl⟩,⟨9*r-4,rfl⟩,?_,?_,?_,hlt,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2^(10*r) = 2^1 * 2^(10*r-1)
    rw [← pow_add]
    congr 1
    omega
  · change 2^(10*r-1) = 2^2*2^(r+1)*2^(9*r-4)
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  · change 2^(9*r-4) = 2^2*2^(r-12)*2^(8*r+6)
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  · refine ⟨2^(10*r-6),?_⟩
    change 2^(10*r-1) = 2^5 * 2^(10*r-6)
    rw [← pow_add]
    congr 1
    omega
  · change t ≤ q
    rw [hq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.two_pow_pos _
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · change q*G ≤ L/32
    rw [hq,hdiv]
    change 2^(2*r-30)*2^(8*r+24) ≤ 2^(10*r-6)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · change (q+(2*r+1)+4)*4^(2*r+1) ≤ L/32
    rw [hdiv]
    have hq₁ : q ≤ 2^(2*r) := Nat.div_le_self _ _
    have hh := x10_small_pow (2*r) (by omega)
    calc
      _ ≤ (2 * 2^(2*r)) * 4^(2*r+1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(6*r+3) := by
        change 2^1 * 2^(2*r) * (2^2)^(2*r+1) = 2^(6*r+3)
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · dsimp [L,h]
    push_cast
    rw [show (128:ℝ) = 2^7 by norm_num]
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · change (L:ℝ)^2 * (2*(2*(q:ℝ)+1) * (48*((h:ℝ)/G))^t *
        ((L:ℝ)*4^(2*r+1))^(2*r+1) * (96*(2*(q:ℝ)+1))^2 * 2^(2*r+1)) ≤ 1/(2:ℝ)^(2*r)
    let Z : ℝ := 2
    have hZ : 1 ≤ Z := by norm_num [Z]
    have hL : (L:ℝ) ≤ Z^(10*r) := by
      dsimp [L,Z]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hQR : (q:ℝ) ≤ Z^(2*r) := by
      rw [hq]
      push_cast
      exact pow_le_pow_right₀ hZ (by omega)
    have hQ : 2*(q:ℝ)+1 ≤ Z^(2*r+2) := by
      rw [pow_add]
      have hOne : 1 ≤ Z^(2*r) := one_le_pow₀ hZ
      norm_num [Z] at hQR hOne ⊢
      linarith
    have hQ' : 2*(2*(q:ℝ)+1) ≤ Z^(2*r+3) := by
      calc
        _ ≤ 2*Z^(2*r+2) := mul_le_mul_of_nonneg_left hQ (by norm_num)
        _ = _ := by rw [show 2*r+3 = (2*r+2)+1 by omega,pow_succ]; ring
    have hQL : (L:ℝ)*4^(2*r+1) ≤ Z^(14*r+2) := by
      rw [show (4:ℝ) = Z^2 by norm_num [Z]]
      rw [← pow_mul]
      calc
        _ ≤ Z^(10*r)*Z^(2*(2*r+1)) := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega
    have h96 : 96*(2*(q:ℝ)+1) ≤ Z^(2*r+9) := by
      calc
        _ ≤ Z^7*Z^(2*r+2) := mul_le_mul (by norm_num [Z]) hQ (by positivity) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega
    have hR : 48*((h:ℝ)/G) ≤ 1/Z^12 := by
      have he : (G:ℝ) = Z^18*(h:ℝ) := by
        dsimp [G,h,Z]
        push_cast
        rw [← pow_add]
        congr 1
        omega
      have hp : 0 < (h:ℝ) := by
        exact_mod_cast (Nat.two_pow_pos (8*r+6))
      rw [he, mul_comm (Z^18) (h:ℝ), div_mul_eq_div_div]
      change 48 * ((h:ℝ)/(h:ℝ) / Z^18) ≤ _
      rw [div_self hp.ne']
      norm_num [Z]
    let D := 20*r+(2*r+3)+(14*r+2)*(2*r+1)+2*(2*r+9)+(2*r+1)
    have hbound : D + 2*r ≤ t := by
      have H := x10_pow_dominates r hr
      dsimp [D,t]
      convert H using 1
      ring
    calc
      _ ≤ (Z^(10*r))^2 *
          (Z^(2*r+3)*(1/Z^12)^t*(Z^(14*r+2))^(2*r+1)*(Z^(2*r+9))^2*Z^(2*r+1)) := by
        gcongr
      _ = Z^D / Z^(12*t) := by
        rw [one_div_pow]
        dsimp [D]
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      _ ≤ 1/Z^(2*r) := by
        have hD : Z^(D+2*r) ≤ Z^(12*t) := pow_le_pow_right₀ hZ (by omega)
        rw [pow_add] at hD
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        simpa using hD

end X10

