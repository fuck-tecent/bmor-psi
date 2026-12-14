import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset

private lemma encodeWindow (y : ℕ → ℤ) (hy : ∀ i, y i = 0 ∨ y i = 1) (n k : ℕ) :
    ∃ t : ℕ, t < 2^k ∧ ∀ i < k, (((t / 2^i) % 2 : ℕ) : ℤ) = y (n-i) := by
  induction k generalizing n with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih (n-1)
    have h0 := hy n
    refine ⟨2*t+(y n).toNat, by rw [pow_succ]; omega, ?_⟩
    rintro (_|i) hi
    · simp only [pow_zero,Nat.div_one,Nat.sub_zero]
      omega
    · rw [pow_succ', ← Nat.div_div_eq_div_mul,
          show (2*t+(y n).toNat) / 2 = t by omega, h i (by omega),
          show n-1-i = n-i.succ by omega]

private lemma windowShift (s t : ℕ) (ht : t < 2048)
    (he : ∀ i : ℕ, i < 10 → t / 2^(i+1) % 2 = s / 2^i % 2) :
    t / 2 = s % 1024 := by
  have aux (k a b : ℕ) (h : ∀ i < k, a / 2^i % 2 = b / 2^i % 2) :
      a % 2^k = b % 2^k := by
    induction k generalizing a b with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have h0 := h 0 (by omega)
      simp only [pow_zero, Nat.div_one] at h0
      have half := ih (a/2) (b/2) (by
        intro i hi
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact h (i+1) (by omega))
      rw [pow_succ', Nat.mod_mul, Nat.mod_mul, half, h0]
  have H := aux 10 (t/2) s (by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact he i hi)
  rw [show (2:ℕ)^10 = 1024 by decide, Nat.mod_eq_of_lt (by omega : t/2 < 1024)] at H
  exact H

private lemma chargeBlock (B : ℤ) (F V : ℕ → ℤ) (l u : ℕ) (hle : l ≤ u)
    (hb : ∀ n, |V n| ≤ B)
    (h : ∀ n, l < n → n ≤ u → 0 ≤ F n + V n - V (n-1)) :
    (∑ j ∈ range l, F (j+1)) ≤ (∑ j ∈ range u, F (j+1)) + 2*B := by
  have stronger : (∑ j ∈ range l, F (j+1)) + V l ≤ (∑ j ∈ range u, F (j+1)) + V u := by
    induction u, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih =>
      have hh := h (u+1) (by omega) le_rfl
      have lo := ih (fun n hn he => h n hn (by omega))
      rw [sum_range_succ]
      simp only [Nat.add_sub_cancel] at hh
      omega
  have h1 := abs_le.mp (hb l)
  have h2 := abs_le.mp (hb u)
  omega

theorem Conjectures.Erdos.SmoothTriplesFiveBlockPatternSoundness : (by
  classical
  exact
    let J : Finset ℕ := {1, 2, 3, 4, 6}
    let D : Finset ℕ := {2, 3}
    ∀ (W B : ℤ) (C : ℕ → ℕ → ℤ) (A : ℕ → ℕ → ℕ → ℤ)
      (T : ℕ → ℕ → ℕ → ℤ → ℤ) (U : ℕ → ℕ → ℤ) (V : ℕ → ℕ → ℕ → ℤ),
    0 < W → 0 ≤ B →
    let valid : Prop :=
      (∀ a ∈ J, ∀ d ∈ D, 0 ≤ U a d) ∧
      (∀ b ∈ J, ∀ r : ℕ, r < 12 → ∀ t : ℕ, t < 1024 → |V b r t| ≤ B) ∧
      (∀ b ∈ J, ∀ r : ℕ, r < 12 → ∀ t : ℕ, t < 2048 →
        let w : ℕ → ℤ := fun i => (((t / 2^i) % 2 : ℕ) : ℤ)
        let tri : ℕ → ℤ := fun d => w 0 * w d * w (2 * d)
        let key : ℕ → ℕ → ℤ := fun d f =>
          ∑ j ∈ Finset.range (10 / d + 1), (2 : ℤ)^j * w (f * j)
        let ca : ℤ := ∑ a ∈ J, if a ≤ b then
          C a r + (∑ i ∈ Finset.range 11, A a r i * w 0 * w i) else 0
        let flow : ℤ := ∑ a ∈ J, ∑ d ∈ D,
          let z : ℤ := if a * d ∈ J then
            (if a ≤ b ∧ r % d = 0 then T a d (r / d) (key d d) else 0) -
            (if a * d ≤ b then T a d (r % (12 / d)) (key d 1) else 0)
            else 0
          z + U a d * ((if a ≤ b ∧ r % d = 0 then
            ((a * d : ℕ) : ℤ) * tri d else 0) - tri 1)
        0 ≤ ca + flow - W * tri 1 +
          V b ((r + 1) % 12) (t % 1024) - V b r (t / 2))
    valid →
    ∀ X : ℝ, 0 ≤ X → ∀ y : ℕ → ℤ, (∀ j, y j = 0 ∨ y j = 1) →
    (∀ d ∈ D, ∀ m : ℕ, y (d * m) = y m) →
    let I : ℕ → Finset ℕ := fun a => Finset.Icc 1 ⌊X / (a : ℝ)⌋₊
    let trip : ℕ → ℤ := fun a =>
      ∑ n ∈ I a, y n * y (n - 1) * y (n - 2)
    let main : ℤ := ∑ a ∈ J, ∑ n ∈ I a,
      (C a (n % 12) + (∑ i ∈ Finset.range 11, A a (n % 12) i * y n * y (n - i)))
    (W + (∑ a ∈ J, ∑ d ∈ D, U a d)) * trip 1 ≤
      10 * B + main + (∑ a ∈ J, ∑ d ∈ D, U a d * ((a * d : ℕ) : ℤ) * trip (a * d))) := by
  classical
  intro J D W B C A T U V _ hB valid hv X hX y hy hdil I trip main
  obtain ⟨_,hvB,hlocal⟩ := hv
  let N (a : ℕ) := ⌊X / (a : ℝ)⌋₊
  have anti {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : N b ≤ N a := by
    exact Nat.floor_mono (div_le_div_of_nonneg_left hX (by positivity) (by exact_mod_cast hab))
  have pos {a : ℕ} (ha : a ∈ J) : 0 < a := by
    simp only [J,mem_insert,mem_singleton] at ha
    omega
  let tri (d n : ℕ) := y n * y (n-d) * y (n-2*d)
  let bits (d f n : ℕ) := ∑ j ∈ range (10/d+1), (2 : ℤ)^j * y (n-f*j)
  let P (a : ℕ) (F : ℕ → ℤ) (n : ℕ) := if n ∈ I a then F n else 0
  let cost (a n : ℕ) := C a (n % 12) + ∑ i ∈ range 11, A a (n % 12) i * y n * y (n-i)
  let tx (a d n : ℕ) := if n % d = 0 then T a d ((n % 12)/d) (bits d d n) else 0
  let ty (a d n : ℕ) := T a d ((n % 12) % (12/d)) (bits d 1 n)
  let td (d n : ℕ) := if n % d = 0 then tri d n else 0
  let flow (a d n : ℕ) :=
    (if a*d ∈ J then P a (tx a d) n - P (a*d) (ty a d) n else 0) +
    U a d * ((((a*d : ℕ) : ℤ) * P a (td d) n) - tri 1 n)
  let F (n : ℕ) := (∑ a ∈ J, P a (cost a) n) + (∑ a ∈ J, ∑ d ∈ D, flow a d n) - W * tri 1 n
  choose t ht hbits using fun n => encodeWindow y hy n 11
  have hlim (n : ℕ) : t n < 2048 := ht n
  let pot (b n : ℕ) := V b ((n+1) % 12) (t n % 1024)
  have changePot (b n : ℕ) (hn : 0 < n) :
      pot b (n-1) = V b (n % 12) (t n / 2) := by
    have e := windowShift (t (n-1)) (t n) (hlim _) (by
      intro i hi
      have h1 := hbits n (i+1) (by omega)
      have h2 := hbits (n-1) i (by omega)
      rw [show n-1-i = n-(i+1) by omega] at h2
      exact_mod_cast h1.trans h2.symm)
    unfold pot
    rw [Nat.sub_add_cancel hn, e]
  have localStep (b n : ℕ) (hb : b ∈ J) (hn : 0 < n)
      (active : ∀ a ∈ J, n ∈ I a ↔ a ≤ b) :
      0 ≤ F n + pot b n - pot b (n-1) := by
    let w : ℕ → ℤ := fun i => (((t n / 2^i) % 2 : ℕ) : ℤ)
    let tr : ℕ → ℤ := fun d => w 0 * w d * w (2*d)
    let key (d f : ℕ) := ∑ j ∈ range (10/d+1), (2 : ℤ)^j * w (f*j)
    have w0 : w 0 = y n := by simpa [w] using hbits n 0 (by decide)
    have trEq (d : ℕ) (h : d ≤ 3) : tr d = tri d n := by
      unfold tr tri
      rw [w0, show w d = _ from hbits n d (by omega),
          show w (2*d) = _ from hbits n (2*d) (by omega)]
    have keyEq (d f : ℕ) (hd : d ∈ D) (hf : f = d ∨ f = 1) : key d f = bits d f n := by
      have hd' : d = 2 ∨ d = 3 := by simpa [D] using hd
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hj'' : f*j < 11 := by
        rcases hf with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
      rw [show w (f*j) = _ from hbits n (f*j) hj'']
    have each (a : ℕ) (ha : a ∈ J) (d : ℕ) (hd : d ∈ D) :
        (if a*d ∈ J then
          (if a ≤ b ∧ n % 12 % d = 0 then T a d ((n % 12)/d) (key d d) else 0) -
          (if a*d ≤ b then T a d ((n % 12) % (12/d)) (key d 1) else 0) else 0) +
          U a d * ((if a ≤ b ∧ n % 12 % d = 0 then ((a*d : ℕ) : ℤ) * tr d else 0) - tr 1)
          = flow a d n := by
      have hd' : d = 2 ∨ d = 3 := by simpa [D] using hd
      have rem : n % 12 % d = n % d := by rcases hd' with rfl|rfl <;> omega
      rw [rem,keyEq d d hd (.inl rfl),keyEq d 1 hd (.inr rfl),trEq d (by omega),trEq 1 (by decide)]
      unfold flow P tx ty td
      simp only [active a ha]
      by_cases had : a*d ∈ J
      · simp only [ite_eq_left had, active (a*d) had]
        by_cases h : a ≤ b <;> by_cases h' : n % d = 0 <;> simp [h,h']
      · rw [ite_eq_right had, ite_eq_right had]
        by_cases h : a ≤ b <;> by_cases h' : n % d = 0 <;> simp [h,h']
    have cEq (a : ℕ) (ha : a ∈ J) :
        (if a ≤ b then C a (n % 12) + (∑ i ∈ range 11, A a (n % 12) i * w 0 * w i)
          else 0) = P a (cost a) n := by
      unfold P cost
      simp only [active a ha, w0]
      have hh : (∑ i ∈ range 11, A a (n % 12) i * y n * w i) =
          ∑ i ∈ range 11, A a (n % 12) i * y n * y (n-i) :=
        sum_congr rfl fun i hi => by rw [show w i = _ from hbits n i (mem_range.mp hi)]
      rw [hh]
    have hc := sum_congr (s₁ := J) rfl cEq
    have hf := sum_congr (s₁ := J) rfl (fun a ha => sum_congr (s₁ := D) rfl (each a ha))
    rw [changePot b n hn]
    unfold F pot
    rw [← hc, ← hf, ← trEq 1 (by decide),
      show (n+1) % 12 = (n % 12 + 1) % 12 by omega]
    exact hlocal b hb (n % 12) (by omega) (t n) (hlim n)
  -- Each of the five consecutive intervals loses at most two endpoint bounds.
  have block (b l : ℕ) (hb : b ∈ J) (hl : l ≤ N b)
      (hlt : ∀ a ∈ J, b < a → N a ≤ l) :
      (∑ j ∈ range l, F (j+1)) ≤ (∑ j ∈ range (N b), F (j+1)) + 2*B := by
    refine chargeBlock B F (pot b) l (N b) hl (fun n => hvB b hb _ (by omega) _ (by omega)) ?_
    intro n hn hn'
    apply localStep b n hb (by omega)
    intro a ha
    change n ∈ Icc 1 (N a) ↔ a ≤ b
    rw [mem_Icc]
    constructor
    · intro h
      by_contra! hba
      exact (not_le.mpr hn) (h.2.trans (hlt a ha hba))
    · intro hab
      exact ⟨by omega,hn'.trans (anti (pos ha) hab)⟩
  have total : 0 ≤ (∑ n ∈ I 1, F n) + 10 * B := by
    have b6 := block 6 0 (by simp [J]) (Nat.zero_le _) (by
      intro a ha h
      simp [J] at ha
      omega)
    have b4 := block 4 (N 6) (by simp [J]) (anti (by decide) (by decide)) (by
      intro a ha h
      simp [J] at ha
      exact anti (by decide) (by omega))
    have b3 := block 3 (N 4) (by simp [J]) (anti (by decide) (by decide))
      (fun _ _ h => anti (by decide) h)
    have b2 := block 2 (N 3) (by simp [J]) (anti (by decide) (by decide))
      (fun _ _ h => anti (by decide) h)
    have b1 := block 1 (N 2) (by simp [J]) (anti (by decide) (by decide))
      (fun _ _ h => anti (by decide) h)
    have he : I 1 = Ico 1 (N 1+1) := by
      ext i
      change i ∈ Icc 1 (N 1) ↔ _
      rw [mem_Icc, mem_Ico]
      omega
    rw [he, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [range_zero,sum_empty] at b6
    simp_rw [Nat.add_comm 1]
    omega
  have sumP (a : ℕ) (ha : 0 < a) (f : ℕ → ℤ) :
      ∑ n ∈ I 1, P a f n = ∑ n ∈ I a, f n := by
    have sub : I a ⊆ I 1 := fun i hi => mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (anti (by decide : 0 < 1) ha)⟩
    have hf : (I 1).filter (fun n => n ∈ I a) = I a := by
      ext n
      rw [mem_filter, and_iff_right_of_imp (fun h => sub h)]
    unfold P
    rw [← sum_filter, hf]
  -- Reindex the multiples of each dilation before summing the flux.
  have cancel (a : ℕ) (ha₀ : a ∈ J) (d : ℕ) (hd₀ : d ∈ D) :
      (∑ n ∈ I a, tx a d n) = (∑ n ∈ I (a*d), ty a d n) ∧
      (∑ n ∈ I a, td d n) = trip (a*d) := by
    have ha := pos ha₀
    have hy' := hdil d hd₀
    have hd' : d = 2 ∨ d = 3 := by simpa [D] using hd₀
    have dpos : 0 < d := by omega
    have ha' : (0 : ℝ) < a := by positivity
    have had : (0 : ℝ) < ((a * d : ℕ) : ℝ) := by positivity
    have member (m : ℕ) : d * m ∈ I a ↔ m ∈ I (a * d) := by
      unfold I
      rw [mem_Icc, mem_Icc, Nat.le_floor_iff (by positivity), Nat.le_floor_iff (by positivity),
        le_div_iff₀ ha', le_div_iff₀ had, Nat.cast_mul, Nat.cast_mul]
      rw [show (d : ℝ) * m * a = (m : ℝ) * (a * d) by ac_rfl]
      exact and_congr (Nat.mul_pos_iff_of_pos_left dpos) Iff.rfl
    have mulset : (I a).filter (fun n => n % d = 0) = (I (a * d)).image (d * ·) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hn, hm⟩ := mem_filter.mp hn
        obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
        exact mem_image.mpr ⟨m,(member m).mp hn,rfl⟩
      · intro hn
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
        exact mem_filter.mpr ⟨(member m).mpr hm, Nat.mul_mod_right _ _⟩
    have reindex (f : ℕ → ℤ) :
        (∑ n ∈ I a, if n % d = 0 then f n else 0) = ∑ m ∈ I (a*d), f (d*m) := by
      rw [← sum_filter, mulset, sum_image]
      exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left dpos he
    have shift (m j : ℕ) : y (d*m - d*j) = y (m-j) := by
      rw [← Nat.mul_sub_left_distrib, hy']
    constructor
    · unfold tx ty
      rw [reindex (fun n => T a d ((n % 12) / d) (bits d d n))]
      refine sum_congr rfl fun m _ => ?_
      have phase : (d*m % 12) / d = (m % 12) % (12/d) := by
        rcases hd' with rfl | rfl <;> omega
      have bits_eq : bits d d (d*m) = bits d 1 m := by
        unfold bits
        exact sum_congr rfl fun j _ => by rw [shift, one_mul]
      rw [phase,bits_eq]
    · unfold td tri trip
      rw [reindex (fun n => y n * y (n-d) * y (n-2*d))]
      refine sum_congr rfl fun m _ => ?_
      have first := shift m 1
      rw [Nat.mul_one] at first
      rw [hy', first, Nat.mul_comm 2 d, shift]
  have ones : (∑ n ∈ I 1, tri 1 n) = trip 1 := by simp only [tri,trip,mul_one]
  have sumFlow (a : ℕ) (ha : a ∈ J) (d : ℕ) (hd : d ∈ D) :
      (∑ n ∈ I 1, flow a d n) =
        U a d * ((a*d : ℕ) : ℤ) * trip (a*d) - U a d * trip 1 := by
    obtain ⟨c1,c2⟩ := cancel a ha d hd
    have z : (∑ n ∈ I 1, if a*d ∈ J then P a (tx a d) n - P (a*d) (ty a d) n else 0) = 0 := by
      by_cases had : a*d ∈ J
      · simp only [ite_eq_left had, sum_sub_distrib, sumP a (pos ha), sumP (a*d) (pos had), c1, sub_self]
      · simp [had]
    unfold flow
    rw [sum_add_distrib,z,zero_add,← mul_sum, sum_sub_distrib,← mul_sum,
        sumP a (pos ha), c2, ones,mul_sub,mul_assoc]
  have costs : (∑ n ∈ I 1, ∑ a ∈ J, P a (cost a) n) = main := by
    rw [sum_comm]
    exact sum_congr rfl fun a ha => sumP a (pos ha) (cost a)
  have flows : (∑ n ∈ I 1, ∑ a ∈ J, ∑ d ∈ D, flow a d n) =
      (∑ a ∈ J, ∑ d ∈ D, U a d * ((a*d : ℕ) : ℤ) * trip (a*d)) -
        (∑ a ∈ J, ∑ d ∈ D, U a d) * trip 1 := by
    rw [sum_comm, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl (sumFlow a ha)
  unfold F at total
  rw [sum_sub_distrib,sum_add_distrib,costs,flows,← mul_sum,ones] at total
  rw [add_mul]
  omega
