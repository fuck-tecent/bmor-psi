import Mathlib
open Finset
namespace Dy
def B (m a b : ℤ) : ℚ := if Int.ModEq m a b then 1 else 0
def F (m a b c : ℤ) (x : ℕ) : ℚ := if Odd x then B m a (b+c*x^2) else 0

lemma pair (m a b : ℤ) (hm : 0 < m) :
    B (2*m) a b + B (2*m) a (b+m) = B m a b := by
  have h : (2*m ∣ b-a ∨ 2*m ∣ b+m-a) ↔ m ∣ b-a := by
    constructor
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact ⟨2*k, by linear_combination h⟩
      · exact ⟨2*k-1, by linear_combination h⟩
    · rintro ⟨k,h⟩
      rcases Int.even_or_odd k with ⟨l,rfl⟩|⟨l,rfl⟩
      · left; exact ⟨l, by linear_combination h⟩
      · right; exact ⟨l+1, by linear_combination h⟩
  have hn : 2*m ∣ b-a → 2*m ∣ b+m-a → False := by
    intro p q
    have t := dvd_sub q p
    rw [show b+m-a-(b-a) = m by ring] at t
    have := Int.le_of_dvd hm t
    omega
  simp only [B, Int.modEq_iff_dvd, ← h]
  split_ifs <;> norm_num
  all_goals tauto

lemma shift (n : ℕ) (hn : 0 < n) (a b c : ℤ) (hc : Odd c) (x : ℕ) :
    F (16*n) a b c x + F (16*n) a b c (4*n+x) = F (8*n) a b c x := by
  have he : Odd (4*n+x) ↔ Odd x := by simp only [Nat.odd_iff]; omega
  unfold F
  rw [if_congr he rfl rfl]
  by_cases hx : Odd x
  · simp only [ite_eq_left hx]
    obtain ⟨k,hk⟩ : Odd (c*(x:ℤ)) := hc.mul (by exact_mod_cast hx)
    have ht : Int.ModEq (16*n) (b+c*(↑(4*n+x : ℕ) : ℤ)^2) (b+c*x^2+8*n) := by
      rw [Int.modEq_iff_dvd]
      push_cast
      exact ⟨-c*n-k, by linear_combination -8*(n:ℤ)*hk⟩
    have eq : ∀ u v, Int.ModEq (16*n) u v → B (16*n) a u = B (16*n) a v := by
      intro u v huv
      simp only [B, Int.ModEq, show u % (16*n:ℤ) = v % (16*n:ℤ) from huv]; rfl
    rw [eq _ _ ht, show (16*n:ℤ) = 2*(8*n) by ring]
    exact pair _ _ _ (by positivity)
  · simp [hx]

lemma period (n : ℕ) (a b c : ℤ) (x : ℕ) :
    B (8*n) a (b+c*(↑(4*n+x : ℕ) : ℤ)^2) = B (8*n) a (b+c*x^2) := by
  have ht : Int.ModEq (8*n) (b+c*(↑(4*n+x : ℕ) : ℤ)^2) (b+c*x^2) := by
    rw [Int.modEq_iff_dvd]
    push_cast
    exact ⟨-2*c*n-c*x, by ring⟩
  unfold B
  exact if_congr ⟨fun h => h.trans ht, fun h => h.trans ht.symm⟩ rfl rfl

lemma blocks (k n : ℕ) (f : ℕ → ℚ) (h : ∀ x, f (k+x) = f x) :
    ∑ x ∈ range (k*n), f x = n * ∑ x ∈ range k, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
    simp_rw [h, ih]
    push_cast
    ring

lemma twice (n : ℕ) (a b c : ℤ) :
    ∑ x ∈ range (8*n), F (8*n) a b c x =
    2 * ∑ x ∈ range (4*n), F (8*n) a b c x := by
  have h := blocks (4*n) 2 (F (8*n) a b c) (by
    intro x
    have he : Odd (4*n+x) ↔ Odd x := by simp only [Nat.odd_iff]; omega
    simp only [F, he, period])
  norm_num [show 4*n*2 = 8*n by omega] at h
  exact h

lemma roots (k : ℕ) (a b c : ℤ) (hc : Odd c) :
    ∑ x ∈ range (8*2^k), F (8*2^k) a b c x = 4 * B 8 a (b+c) := by
  induction k with
  | zero =>
    norm_num [sum_range_succ,F,Nat.odd_iff]
    have h (x : ℤ) (hx : Int.ModEq 8 (x^2) 1) :
        B 8 a (b+c*x^2) = B 8 a (b+c) := by
      have ht := (Int.ModEq.refl b).add ((Int.ModEq.refl c).mul hx)
      rw [mul_one] at ht
      exact if_congr ⟨fun p => p.trans ht, fun p => p.trans ht.symm⟩ rfl rfl
    have h3 := h 3 (by decide)
    have h5 := h 5 (by decide)
    have h7 := h 7 (by decide)
    norm_num at h3 h5 h7
    rw [h3,h5,h7]
    ring
  | succ k ih =>
    have tw (j : ℕ) := twice (2^j) a b c
    push_cast at tw
    rw [tw] at ih
    rw [tw, show 4*2^(k+1) = 4*2^k+4*2^k by ring, sum_range_add,
      ← sum_add_distrib, show (8*2^(k+1):ℤ) = 16*(↑(2^k:ℕ):ℤ) by push_cast; ring]
    simp_rw [shift (2^k) (by positivity) a b c hc]
    push_cast
    exact ih

lemma bc {m a b t : ℤ} (h : Int.ModEq m b t) : B m a b = B m a t :=
  if_congr ⟨fun p => p.trans h, fun p => p.trans h.symm⟩ rfl rfl

lemma keep {m a b : ℤ} (hm : 2 ∣ m) :
    (if Odd a then B m a b else 0) = if Odd b then B m a b else 0 := by
  unfold B
  by_cases h : Int.ModEq m a b
  · have ht : a % 2 = b % 2 := h.of_dvd hm
    simp only [Int.odd_iff, ht]
  · simp [h]

def W (k : ℕ) (c d a : ℤ) : ℚ :=
  if Odd a then ∑ x ∈ range (8*2^k), ∑ y ∈ range (8*2^k),
    (if Odd x then B (8*2^k) a (c*x^2+d*y^2) else 0) else 0

lemma oddcase (k : ℕ) (c d a : ℤ) (hc : Odd c) :
    W k c d a = (if Odd d then 16 else 32)*(2:ℚ)^k * ((B 8 a c + B 8 a (c+if Odd d then 4 else d))/2) := by
  unfold W
  rw [sum_comm]
  have hh (y : ℕ) : (∑ x ∈ range (8*2^k),
      (if Odd x then B (8*2^k) a (c*x^2+d*y^2) else 0)) = 4*B 8 a (c+d*y^2) := by
    simpa only [F,add_comm] using roots k a (d*y^2) c hc
  simp_rw [hh]
  rw [← mul_sum]
  have hp := blocks 4 (2*2^k) (fun y => B 8 a (c+d*y^2)) (by
    intro x
    simpa using period 1 a c d x)
  rw [show 4*(2*2^k) = 8*2^k by ring] at hp
  rw [hp]
  norm_num [sum_range_succ]
  have h9 : B 8 a (c+d*9) = B 8 a (c+d) := bc (by
    rw [Int.modEq_iff_dvd]; exact ⟨-d,by ring⟩)
  rw [h9]
  have h0 := keep (a:=a) (b:=c) (show (2:ℤ) ∣ 8 by decide)
  have h1 := keep (a:=a) (b:=c+d) (show (2:ℤ) ∣ 8 by decide)
  have h4 := keep (a:=a) (b:=c+d*4) (show (2:ℤ) ∣ 8 by decide)
  have ho : Odd (c+d*4) := by simp only [Int.odd_iff] at hc ⊢; omega
  rw [ite_eq_left hc] at h0
  rw [ite_eq_left ho] at h4
  rcases Int.even_or_odd d with ⟨l,hl⟩|⟨l,hl⟩
  · have he : ¬Odd d := by rw [Int.odd_iff]; omega
    have ht : Odd (c+d) := by simp only [Int.odd_iff] at *; omega
    rw [ite_eq_left ht] at h1
    have eq : B 8 a (c+d*4) = B 8 a c := bc (by
      rw [Int.modEq_iff_dvd]; exact ⟨-l,by rw [hl]; ring⟩)
    rw [ite_eq_right he,eq]
    by_cases ha : Odd a
    · rw [ite_eq_left ha,ite_eq_right he]; ring
    · rw [ite_eq_right ha] at h0 h1 ⊢; rw [ite_eq_right he,← h0,← h1]; ring
  · have he : Odd d := ⟨l,hl⟩
    have ht : ¬Odd (c+d) := by simp only [Int.odd_iff] at *; omega
    rw [ite_eq_right ht] at h1
    have eq : B 8 a (c+d*4) = B 8 a (c+4) := bc (by
      rw [Int.modEq_iff_dvd]; exact ⟨-l,by rw [hl]; ring⟩)
    rw [ite_eq_left he,eq]
    rw [eq] at h4
    by_cases ha : Odd a
    · rw [ite_eq_left ha] at h1 ⊢; rw [h1,ite_eq_left he]; ring
    · rw [ite_eq_right ha] at h0 h4 ⊢; rw [ite_eq_left he,← h0,← h4]; ring

lemma pullSum (p : Prop) [Decidable p] (n : ℕ) (f : ℕ → ℚ) :
    (if p then ∑ i ∈ range n, f i else 0) = ∑ i ∈ range n, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

lemma evencase (k : ℕ) (c d a : ℤ) (hc : Even c) (hd : Odd d) :
    W k c d a = 16*(2:ℚ)^k * B 8 a (c+d) := by
  have hy (x y : ℕ) : Odd (c*x^2+d*y^2) ↔ Odd y := by
    rw [Int.odd_iff, Int.add_emod, Int.mul_emod, Int.even_iff.mp hc, zero_mul, Int.mul_emod d, Int.odd_iff.mp hd, one_mul, sq (y:ℤ), Int.mul_emod (y:ℤ)]
    have h : (y:ℤ) % 2 = 0 ∨ (y:ℤ) % 2 = 1 := by omega
    rw [Nat.odd_iff]; rcases h with h|h <;> rw [h] <;> norm_num <;> omega
  have hx (x : ℕ) (ho : Odd x) : B 8 a (c*x^2+d) = B 8 a (c+d) := by
    obtain ⟨l,hl⟩ : Odd (x:ℤ) := by exact_mod_cast ho
    obtain ⟨t,ht⟩ := hc
    apply bc
    rw [Int.modEq_iff_dvd,hl,ht]
    exact ⟨-t*(l^2+l),by ring⟩
  let f := fun x : ℕ => if Odd x then 4*B 8 a (c+d) else (0:ℚ)
  have hf : W k c d a = ∑ x ∈ range (8*2^k), f x := by
    unfold W
    rw [pullSum]
    refine sum_congr rfl ?_
    intro x _
    by_cases ho : Odd x
    · simp only [ho,↓reduceIte,f,pullSum]
      refine Eq.trans ?_ ((roots k a (c*x^2) d hd).trans (by rw [hx x ho]))
      refine sum_congr rfl ?_
      intro y _
      exact (keep (m:=8*2^k) (a:=a) (b:=c*x^2+d*y^2) (dvd_mul_of_dvd_left (by decide) _)).trans (if_congr (hy x y) rfl rfl)
    · simp [ho,f]
  have hp := blocks 2 (4*2^k) f (by
    intro x
    have he : Odd (2+x) ↔ Odd x := by simp only [Nat.odd_iff]; omega
    simp [f,he])
  rw [show 2*(4*2^k) = 8*2^k by ring] at hp
  rw [hf,hp]
  norm_num [sum_range_succ,f,Nat.odd_iff]
  ring

lemma mass (k : ℕ) (b : ℤ) :
    ∑ x ∈ range (8*2^k), B 8 x b = (2:ℚ)^k := by
  have hp := blocks 8 (2^k) (fun x => B 8 x b) (by
    intro x
    unfold B
    apply if_congr _ rfl rfl
    unfold Int.ModEq
    push_cast
    omega)
  rw [hp]
  have h : ∑ x ∈ range 8, B 8 x b = 1 := by
    rw [sum_eq_single (b % 8).toNat]
    · unfold B Int.ModEq
      rw [ite_eq_left (by omega)]
    · intro x hx hn
      simp only [mem_range] at hx
      unfold B Int.ModEq
      rw [ite_eq_right (by omega)]
    · simp only [mem_range]; omega
  rw [h]
  simp

end Dy
open Dy


theorem Conjectures.Goldbach.Tp18DyadicLaw : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let I := fun (a b : ℤ) => if Int.ModEq 8 a b then (1 : ℚ) else 0
    let r := fun a : ℤ => if Even c then I a (c+d)
      else (I a c + I a (c + if Odd d then 4 else d))/2
    ∀ (e : ℕ), 3 ≤ e → ∀ a : ℤ, R (2^e) a = r a / (2 : ℚ)^(e-3)) := by
  intro c d _ _ gcd S w R I r e he a
  obtain ⟨k,rfl⟩ : ∃ k, e = k+3 := ⟨e-3,by omega⟩
  have hp : 0 < k+3 := by omega
  have hpow : 2^(k+3) = 8*2^k := by ring
  have hw (t : ℤ) : w (2^(k+3)) t = W k c d t := by
    have hg : Int.gcd t (↑(2^(k+3):ℕ)) = 1 ↔ Odd t := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one,
        Nat.coprime_pow_right_iff hp, Nat.coprime_two_right, Int.natAbs_odd]
    dsimp only [w,S,W]
    rw [if_congr hg rfl rfl, ← sum_boole, sum_product]
    simp only [Nat.coprime_pow_right_iff hp, Nat.coprime_two_right]
    rw [hpow]
    push_cast
    simp only [B,Int.modEq_comm (a:=t),ite_and]
  let K : ℚ := (if Odd d then 16 else 32)*2^k
  have hk : K ≠ 0 := by unfold K; split <;> positivity
  have ht (t : ℤ) : w (2^(k+3)) t = K*r t := by
    rw [hw]
    dsimp only [r,K,I]
    by_cases hc : Even c
    · rw [ite_eq_left hc]
      have hd : Odd d := by
        rcases Int.even_or_odd d with h|h
        · have hh := Int.dvd_coe_gcd (even_iff_two_dvd.mp hc) (even_iff_two_dvd.mp h)
          rw [gcd] at hh
          norm_num at hh
        · exact h
      rw [ite_eq_left hd]
      exact evencase k c d t hc hd
    · rw [ite_eq_right hc]
      exact oddcase k c d t (Int.not_even_iff_odd.mp hc)
  have hr : ∑ x ∈ range (2^(k+3)), r x = (2:ℚ)^k := by
    rw [hpow]
    by_cases hc : Even c
    · simp only [r,hc,↓reduceIte]
      exact mass k (c+d)
    · simp only [r,hc,↓reduceIte, ← sum_div, sum_add_distrib]
      change ((∑ x ∈ range (8*2^k), B 8 x c) +
        (∑ x ∈ range (8*2^k), B 8 x (c+if Odd d then 4 else d))) / 2 = _
      rw [mass,mass]
      ring
  dsimp only [R]
  simp_rw [ht]
  rw [← mul_sum,hr,Nat.add_sub_cancel,mul_div_mul_left _ _ hk]
