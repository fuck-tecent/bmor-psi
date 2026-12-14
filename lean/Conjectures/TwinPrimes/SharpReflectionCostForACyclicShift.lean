import Mathlib

namespace ShiftProof

open Finset

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

def good (f g : G → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ 0 ≤ g i) ∧ (∑ i, f i)=(∑ i, g i) ∧ (∑ i, f i^2)=(∑ i, g i^2)

def bit (f g : G → ℝ) : Prop :=
  ∀ i, (f i=0 ∨ f i=1) ∧ (g i=0 ∨ g i=1)

def D (f g : G → ℝ) (t : G) := ∑ i, (f i*f (i+t)-g i*g (i+t))
def S (f g : G → ℝ) (t : G) := ∑ i, (f i*f (t-i)-g i*g (t-i))
def V (f g : G → ℝ) := Real.sqrt (∑ t, S f g t^2)
def C (n : ℕ) := Real.sqrt (((n:ℝ)-2)/(2*n))

def sharp (n : ℕ) (f g : ZMod (n+1) → ℝ) : Prop :=
  (∀ t, (∑ i, f i*g (i+t))=(∑ i, f i*g (i-t))) ∧
    ∀ t, t ≠ 0 → t ≠ 2 → t ≠ -2 → D f g t= -2*D f g 2/((n:ℝ)-2)

def ineq_corr (f g : G → ℝ) (t : G) := ∑ i, f i * g (i+t)
def ineq_conv (f g : G → ℝ) (t : G) := ∑ i, f i * g (t-i)

theorem ineq_transpose (F : G → G → G → ℝ) :
    (∑ t, ∑ i, ∑ j, F t i j) = ∑ u, ∑ i, ∑ t, F t i (i+u) := by
  calc
    _ = ∑ i, ∑ j, ∑ t, F t i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ t, F t i (i+u) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Equiv.sum_comp (Equiv.addLeft i) (fun j => ∑ t, F t i j)).symm
    _ = _ := Finset.sum_comm

theorem ineq_corr_dot (f g : G → ℝ) :
    (∑ t, ineq_corr f f t * ineq_corr g g t) =
    ∑ u, ineq_corr f g u * ineq_corr f g u := by
  simp only [ineq_corr, Finset.sum_mul_sum]
  refine (ineq_transpose (fun t i j => (f i*f (i+t))*(g j*g (j+t)))).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft i)
    (fun x => (f i*g (i+u))*(f x*g (x+u))))
  refine Finset.sum_congr rfl fun t _ => ?_
  change (f i*f (i+t))*(g (i+u)*g (i+u+t)) = (f i*g (i+u))*(f (i+t)*g (i+t+u))
  rw [add_right_comm i u t]
  ring

theorem ineq_conv_dot (f g : G → ℝ) :
    (∑ t, ineq_conv f f t * ineq_conv g g t) =
    ∑ u, ineq_corr f g u * ineq_corr f g (-u) := by
  simp only [ineq_conv, ineq_corr, Finset.sum_mul_sum]
  refine (ineq_transpose (fun t i j => (f i*f (t-i))*(g j*g (t-j)))).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subRight i)
    (fun x => (f i*g (i+u))*(f x*g (x+ -u))))
  refine Finset.sum_congr rfl fun t _ => ?_
  change (f i*f (t-i))*(g (i+u)*g (t-(i+u))) = (f i*g (i+u))*(f (t-i)*g (t-i+ -u))
  rw [show t-(i+u) = t-i+ -u by abel]
  ring

theorem ineq_self (f : G → ℝ) (t : G) : ineq_corr f f (-t) = ineq_corr f f t := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subRight t) (fun i => f i * f (i+t)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [sub_eq_add_neg, mul_comm]

omit [AddCommGroup G] in
theorem ineq_squares (f g : G → ℝ) :
    (∑ t, (f t-g t)^2) =
      (∑ t, f t*f t) + (∑ t, g t*g t) - 2*(∑ t, f t*g t) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ineq_energy (f g : G → ℝ) :
    (∑ t, S f g t^2) = (∑ t, D f g t^2) +
      (∑ t, (ineq_corr f g t - ineq_corr f g (-t))^2) := by
  have hc : ∀ t, D f g t = ineq_corr f f t - ineq_corr g g t := by
    intro t; simp only [D, ineq_corr, Finset.sum_sub_distrib]
  have hv : ∀ t, S f g t = ineq_conv f f t - ineq_conv g g t := by
    intro t; simp only [S, ineq_conv, Finset.sum_sub_distrib]
  simp only [hc, hv]
  rw [ineq_squares (ineq_conv f f) (ineq_conv g g),
    ineq_squares (ineq_corr f f) (ineq_corr g g),
    ineq_squares (ineq_corr f g) (fun t => ineq_corr f g (-t))]
  have hneg : (∑ t, ineq_corr f g (-t) * ineq_corr f g (-t)) =
      ∑ t, ineq_corr f g t * ineq_corr f g t :=
    Equiv.sum_comp (Equiv.neg G) (fun t => ineq_corr f g t * ineq_corr f g t)
  rw [ineq_conv_dot, ineq_conv_dot, ineq_conv_dot, ineq_corr_dot f g, hneg]
  simp only [ineq_self]
  ring

theorem ineq_total (f g : G → ℝ) (hg : good f g) :
    D f g 0 = 0 ∧ (∑ t, D f g t) = 0 ∧ ∀ t, D f g (-t) = D f g t := by
  have hsum (x : G → ℝ) : (∑ t, ineq_corr x x t) = (∑ i, x i) ^ 2 := by
    unfold ineq_corr
    rw [Finset.sum_comm, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (fun r => x i * r) (Equiv.sum_comp (Equiv.addLeft i) x)
  have hc : ∀ t, D f g t = ineq_corr f f t - ineq_corr g g t := by
    intro t; simp only [D, ineq_corr, Finset.sum_sub_distrib]
  refine ⟨?_, ?_, ?_⟩
  · simp only [D, add_zero, ← sq, Finset.sum_sub_distrib, hg.2.2, sub_self]
  · simp only [hc, Finset.sum_sub_distrib, hsum, hg.2.1, sub_self]
  · intro t; simp only [hc, ineq_self]

theorem ineq_vanish {ι : Type} (T : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ T, (x i-y i)^2) = 0 ↔ ∀ i ∈ T, x i = y i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]

theorem ineq_variance {ι : Type} (T : Finset ι) (x : ι → ℝ) (c : ℝ) :
    (∑ i ∈ T, (x i-c)^2) =
      (∑ i ∈ T, x i^2) - (∑ i ∈ T, x i)*(2*c) + (T.card:ℝ)*c^2 := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h : (T.card:ℝ)*c^2 = ∑ _i ∈ T, c^2 := by simp [nsmul_eq_mul]
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ineq_end (N d v X Y : ℝ) (hn : 2 < N) (hv : 0 ≤ v)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (he : v^2 = 2*N*d^2/(N-2) + X + Y) :
    |d| ≤ Real.sqrt ((N-2)/(2*N))*v ∧
    (|d| = Real.sqrt ((N-2)/(2*N))*v ↔ X = 0 ∧ Y = 0) := by
  have hn' : 0 < N-2 := by linarith
  have hn₀ : 0 < N := by linarith
  have hpos : 0 < (N-2)/(2*N) := by positivity
  have hsq : (Real.sqrt ((N-2)/(2*N))*v)^2 =
      |d|^2 + (N-2)/(2*N)*(X+Y) := by
    rw [mul_pow, Real.sq_sqrt hpos.le, he, sq_abs]
    field_simp
    ring
  have hs : 0 ≤ Real.sqrt ((N-2)/(2*N))*v := by positivity
  constructor
  · apply le_of_sq_le_sq _ hs
    rw [hsq]
    exact le_add_of_nonneg_right (mul_nonneg hpos.le (add_nonneg hx hy))
  · rw [← sq_eq_sq₀ (abs_nonneg d) hs, hsq]
    constructor
    · intro heq
      have hz : X+Y=0 := (mul_eq_zero.mp (show (N-2)/(2*N)*(X+Y)=0 by
        linarith only [heq])).resolve_left hpos.ne'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl,rfl⟩
      ring

theorem universal {n : ℕ} (hn : 5 ≤ n+1) (ho : Odd (n+1)) (f g : ZMod (n+1) → ℝ)
    (hg : good f g) :
    |D f g 2| ≤ C n*V f g ∧ (|D f g 2| = C n*V f g ↔ sharp n f g) := by
  obtain ⟨_k, _hk⟩ := ho
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h4 : (4:ZMod (n+1)) ≠ 0 := by
    have h : ¬(n+1) ∣ 4 := fun h => (Nat.le_of_dvd (by decide : 0 < 4) h).not_gt hn
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 4 (n+1)).mp h
  have h2 : (2:ZMod (n+1)) ≠ 0 := by
    intro h
    exact h4 (by rw [show (4:ZMod (n+1)) = 2+2 by norm_num, h, add_zero])
  have hneg : (-2:ZMod (n+1)) ≠ 2 := by
    intro h
    apply h4
    calc
      (4:ZMod (n+1)) = 2+2 := by norm_num
      _ = 0 := by nth_rw 1 [← h]; exact neg_add_cancel _
  let U : Finset (ZMod (n+1)) := univ.erase 0
  let W := U.erase 2
  let T := W.erase (-2)
  have hU : (2:ZMod (n+1)) ∈ U := by simp [U, h2]
  have hW : (-2:ZMod (n+1)) ∈ W := by simp [W, U, hneg, h2]
  have hcard : (T.card:ℝ) = (n:ℝ)-2 := by
    have ht : T.card = n-2 := by
      unfold T
      rw [card_erase_of_mem hW, show W.card = U.card-1 from card_erase_of_mem hU]
      unfold U
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      omega
    rw [ht, Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
  have splitSum (w : ZMod (n+1) → ℝ) :
      (∑ i ∈ T, w i) + w (-2) + w 2 + w 0 = ∑ i, w i := by
    rw [show (∑ i ∈ T, w i) + w (-2) = ∑ i ∈ W, w i from sum_erase_add _ _ hW]
    rw [show (∑ i ∈ W, w i) + w 2 = ∑ i ∈ U, w i from sum_erase_add _ _ hU]
    exact sum_erase_add _ _ (mem_univ _)
  obtain ⟨hzero, hsum, hsym⟩ := ineq_total f g hg
  have hsumT : (∑ i ∈ T, D f g i) = -2*D f g 2 := by
    have h := splitSum (D f g)
    rw [hsym, hzero, hsum] at h
    linarith
  have hsqT : (∑ i ∈ T, D f g i^2) = (∑ i, D f g i^2) - 2*D f g 2^2 := by
    have h := splitSum (fun i => D f g i ^ 2)
    rw [hsym, hzero] at h
    linarith
  let m := -2*D f g 2/((n:ℝ)-2)
  let X := ∑ t, (ineq_corr f g t - ineq_corr f g (-t))^2
  let Y := ∑ t ∈ T, (D f g t-m)^2
  have hv : V f g ^ 2 = 2*(n:ℝ)*D f g 2^2/((n:ℝ)-2) + X + Y := by
    unfold V X Y
    rw [Real.sq_sqrt (by positivity), ineq_energy, ineq_variance, hsumT, hsqT, hcard]
    unfold m
    have hn₂ : 0 < (n:ℝ)-2 := by linarith only [hn']
    field_simp
    ring
  have hz : X = 0 ∧ Y = 0 ↔ sharp n f g := by
    unfold X Y sharp m
    rw [ineq_vanish univ (ineq_corr f g) (fun t => ineq_corr f g (-t)),
      ineq_vanish T (D f g) (fun _ => -2*D f g 2/((n:ℝ)-2))]
    simp only [ineq_corr, ← sub_eq_add_neg, mem_univ, forall_const, T, W, U, mem_erase]
    constructor
    · rintro ⟨hc,hd⟩
      exact ⟨hc, fun t ht h₂ h₃ => hd t ⟨h₃,h₂,ht, trivial⟩⟩
    · rintro ⟨hc,hd⟩
      exact ⟨hc, fun t ht => hd t ht.2.2.1 ht.2.1 ht.1⟩
  rw [← hz]
  exact ineq_end (n:ℝ) (D f g 2) (V f g) X Y hn' (Real.sqrt_nonneg _)
    (by unfold X; positivity) (by unfold Y; positivity) hv

lemma ex_symmetric (f g : G → ℝ) (hf : ∀ i, f (-i) = f i) (hg : ∀ i, g (-i) = g i)
    (t : G) : (∑ i, f i*g (i+t)) = (∑ i, f i*g (i-t)) := by
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun i => ?_
  rw [Equiv.neg_apply,hf,show -i-t = -(i+t) by abel,hg]

lemma ex_diff [DecidableEq G] (A B : G → ℝ) (c : ℝ)
    (ha : ∀ i, A i = c + if i = 0 then 1 else 0)
    (hb : ∀ i, B (-i) = B i) (hs : ∑ i, B i = 0) (t : G) :
    D (fun i => A i+B i) (fun i => A i-B i) t = 4*B t := by
  have ht : ∑ i, B (i+t) = 0 := (Fintype.sum_equiv (Equiv.addRight t) _ B (fun _ => rfl)).trans hs
  have h1 : ∑ i, A i * B (i+t) = B t := by
    simp only [ha,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum,ht]
    simp
  have h2 : ∑ i, B i * A (i+t) = B t := by
    simp only [ha,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,← sum_mul,hs,add_eq_zero_iff_eq_neg]
    simp [hb]
  calc
    _ = ∑ i, (2*(A i * B (i+t)) + 2*(B i * A (i+t))) := by
      unfold D
      exact sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,h1,h2]; ring

theorem realEx {n : ℕ} (hn : 5 ≤ n+1) (ho : Odd (n+1)) :
    ∃ f g : ZMod (n+1) → ℝ, good f g ∧ 0 < |D f g 2| ∧ sharp n f g := by
  rcases ho with ⟨_,_⟩
  have h4 : (4 : ZMod (n+1)) ≠ 0 := by
    have h : ¬ n+1 ∣ 4 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 4) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 4 (n+1)).mp h
  have h2 : (2 : ZMod (n+1)) ≠ 0 := by
    intro he
    apply h4
    rw [show (4 : ZMod (n+1)) = 2+2 by ring,he,add_zero]
  have hm : (2 : ZMod (n+1)) ≠ -2 := by
    intro he
    apply h4
    rw [show (4 : ZMod (n+1)) = 2+2 by ring]
    exact add_eq_zero_iff_eq_neg.mpr he
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  let A := fun i : ZMod (n+1) => 2*(n:ℝ)+2 + if i=0 then (1:ℝ) else 0
  let B := fun i : ZMod (n+1) =>
    (if i=2 then (n:ℝ) else 0) + (if i= -2 then (n:ℝ) else 0) +
      (if i=0 then (2:ℝ) else 0) - 2
  have ha (i) : A (-i) = A i := by simp [A]
  have hb (i) : B (-i) = B i := by
    simp only [B, neg_eq_iff_eq_neg, neg_neg, neg_zero]
    rw [add_comm (if i= -2 then (n:ℝ) else 0) (if i=2 then (n:ℝ) else 0)]
  have hs : ∑ i, B i = 0 := by
    simp [B,sum_sub_distrib,sum_add_distrib,ZMod.card]
    ring
  have hb0 : B 0 = 0 := by simp [B,Ne.symm h2,Ne.symm (neg_ne_zero.mpr h2)]
  have hb2 : B 2 = (n:ℝ)-2 := by simp [B,h2,hm]
  let f := fun i => A i+B i
  let g := fun i => A i-B i
  have hd (t) : D f g t = 4*B t := ex_diff A B (2*(n:ℝ)+2) (fun _ => rfl) hb hs t
  refine ⟨f,g,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i
    unfold f g A B
    split_ifs <;> constructor <;> linarith only [hn']
  · simp only [f,g,sum_add_distrib,sum_sub_distrib,hs,add_zero,sub_zero]
  · have he := hd 0
    simp only [D,add_zero,hb0,mul_zero,sum_sub_distrib,← sq] at he
    exact sub_eq_zero.mp he
  · rw [hd,hb2]
    exact abs_pos.mpr (by linarith only [hn'])
  · exact ex_symmetric f g (by intro i; simp [f,ha,hb]) (by intro i; simp [g,ha,hb])
  · intro t ht ht2 htm
    rw [hd,hd,hb2]
    have he : B t = -2 := by simp [B,ht,ht2,htm]
    rw [he]
    apply (eq_div_iff (by linarith only [hn'] : (n:ℝ)-2 ≠ 0)).mpr
    ring

lemma ex_bit_aux {n : ℕ} (f g : ZMod (n+1) → ℤ) (a b : ℤ)
    (hb : ∀ i, (f i = 0 ∨ f i = 1) ∧ (g i = 0 ∨ g i = 1))
    (he : ∀ i, f (-i) = f i ∧ g (-i) = g i)
    (hs : (∑ i, f i) = (∑ i, g i))
    (hd : (∑ i, (f i * f (i+2) - g i * g (i+2))) = a)
    (ht : ∀ t, t ≠ 0 → t ≠ 2 → t ≠ -2 →
      (∑ i, (f i * f (i+t) - g i * g (i+t))) = b)
    (ha : 0 < (a:ℝ)) (hba : (b:ℝ) = -2*(a:ℝ)/((n:ℝ)-2)) :
    ∃ f g : ZMod (n+1) → ℝ, good f g ∧ bit f g ∧ 0 < |D f g 2| ∧ sharp n f g := by
  let F := fun i => (f i : ℝ)
  let G := fun i => (g i : ℝ)
  have hbit : bit F G := by
    intro i
    unfold F G
    exact_mod_cast hb i
  have hsum : (∑ i, F i) = ∑ i, G i := by
    unfold F G
    exact_mod_cast hs
  have htwo : D F G 2 = (a:ℝ) := by
    unfold D F G
    exact_mod_cast hd
  refine ⟨F,G,⟨?_,hsum,?_⟩,hbit,?_,?_,?_⟩
  · intro i
    rcases hbit i with ⟨h|h,h'|h'⟩ <;> simp [h,h']
  · have hf (i) : F i ^ 2 = F i := by rcases (hbit i).1 with h|h <;> simp [h]
    have hg (i) : G i ^ 2 = G i := by rcases (hbit i).2 with h|h <;> simp [h]
    simpa only [hf,hg] using hsum
  · rw [htwo,abs_of_pos ha]; exact ha
  · exact ex_symmetric F G (fun i => congrArg Int.cast (he i).1)
      (fun i => congrArg Int.cast (he i).2)
  · intro t h h' h''
    rw [htwo,← hba]
    unfold D F G
    exact_mod_cast ht t h h' h''

theorem bitEx {n : ℕ} (hn : n+1=5 ∨ n+1=7) :
    ∃ f g : ZMod (n+1) → ℝ, good f g ∧ bit f g ∧ 0 < |D f g 2| ∧ sharp n f g := by
  rcases hn with hn|hn
  · obtain rfl : n = 4 := by omega
    apply ex_bit_aux (fun i => if i=1 ∨ i= -1 then 1 else 0)
      (fun i => if i=2 ∨ i= -2 then 1 else 0) 1 (-1)
    all_goals first | (solve | norm_num) | decide +kernel
  · obtain rfl : n = 6 := by omega
    apply ex_bit_aux (fun i => if i=0 ∨ i=2 ∨ i= -2 then 1 else 0)
      (fun i => if i=0 ∨ i=4 ∨ i= -4 then 1 else 0) 2 (-1)
    all_goals first | (solve | norm_num) | decide +kernel

def nec_M (f : G → ℝ) (t : G) : ℝ := ∑ i, f i*(1-f (i+t))

theorem nec_shift (f : G → ℝ) (t : G) : (∑ i, f (i+t)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem nec_nat (f : G → ℝ) (hf : ∀ i, f i=0 ∨ f i=1) (t : G) :
    ∃ m : ℕ, nec_M f t = (m:ℝ) := by
  classical
  refine ⟨(univ.filter (fun i => f i=1 ∧ f (i+t)=0)).card, ?_⟩
  rw [natCast_card_filter]
  apply sum_congr rfl
  intro i _
  rcases hf i with hi | hi <;> rcases hf (i+t) with hj | hj <;> simp [hi,hj]

theorem nec_cap (f : G → ℝ) (hf : ∀ i, f i=0 ∨ f i=1) (t : G) :
    2*nec_M f t ≤ Fintype.card G := by
  unfold nec_M
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (1+f i-f (i+t)) := by
      apply sum_le_sum
      intro i _
      rcases hf i with hi | hi <;> rcases hf (i+t) with hj | hj <;> norm_num [hi,hj]
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, nec_shift, add_sub_cancel_right]
      simp

theorem nec_tri (f : G → ℝ) (hf : ∀ i, f i=0 ∨ f i=1) (t u : G) :
    nec_M f (t+u) ≤ nec_M f t + nec_M f u := by
  have h : nec_M f u = ∑ i, f (i+t)*(1-f (i+t+u)) :=
    (nec_shift (fun i => f i*(1-f (i+u))) t).symm
  rw [h]
  unfold nec_M
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_assoc]
  rcases hf i with hi | hi <;> rcases hf (i+t) with hj | hj <;>
    rcases hf (i+t+u) with hk | hk <;> norm_num [hi,hj,hk]

theorem nec_symm (f : G → ℝ) (t : G) : nec_M f (-t) = nec_M f t := by
  calc
    _ = ∑ i, f (i+t)*(1-f (i+t + -t)) :=
      (nec_shift (fun i => f i*(1-f (i + -t))) t).symm
    _ = _ := by
      simp only [add_neg_cancel_right, nec_M, mul_sub, mul_one, sum_sub_distrib,
        nec_shift f t, mul_comm]

theorem nec_diff (f g : G → ℝ) (h : (∑ i, f i)=(∑ i, g i)) (t : G) :
    D f g t = nec_M g t - nec_M f t := by
  simp only [nec_M, D, mul_sub, mul_one, sum_sub_distrib, h]
  ring

theorem nec_pos {n : ℕ} (hn : 9 ≤ n+1) (f g : ZMod (n+1) → ℝ)
    (h : (∑ i, f i)=(∑ i, g i)) (hb : bit f g) (hd : 0 < D f g 2)
    (h4 : D f g 4 = -2*D f g 2/((n:ℝ)-2)) (h6 : D f g 6 = D f g 4) : False := by
  have hf := fun i => (hb i).1
  have hg := fun i => (hb i).2
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have hn2 : 0 < (n:ℝ)-2 := by linarith
  have hneg : D f g 4 < 0 := h4.trans_lt (div_neg_of_neg_of_pos (by linarith) hn2)
  have hle : D f g 4 ≤ -1 := by
    obtain ⟨a, ha⟩ := nec_nat f hf 4
    obtain ⟨b, hb'⟩ := nec_nat g hg 4
    rw [nec_diff f g h, ha, hb'] at hneg ⊢
    have hab : b < a := by exact_mod_cast sub_neg.mp hneg
    have h' : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith
  have hbig : (n:ℝ)-2 ≤ 2*D f g 2 := by
    rw [h4, div_le_iff₀ hn2] at hle
    linarith
  have hsmall : nec_M f 2 ≤ 1 := by
    have hcap := nec_cap g hg 2
    rw [ZMod.card, Nat.cast_add, Nat.cast_one] at hcap
    obtain ⟨a, ha⟩ := nec_nat f hf 2
    rw [nec_diff f g h, ha] at hbig
    have ha2 : (a:ℝ) < 2 := by linarith
    have ha1 : a ≤ 1 := Nat.le_of_lt_succ (show a < 2 from by exact_mod_cast ha2)
    rw [ha]
    exact_mod_cast ha1
  have hf4 : nec_M f 4 ≤ nec_M f 2 + nec_M f 2 := by
    simpa only [show (2 : ZMod (n+1))+2 = 4 by norm_num] using nec_tri f hf 2 2
  have hf6 : nec_M f 6 ≤ nec_M f 2 + nec_M f 4 := by
    simpa only [show (2 : ZMod (n+1))+4 = 6 by norm_num] using nec_tri f hf 2 4
  have hg6 : nec_M g 2 ≤ nec_M g 6 + nec_M g 4 := by
    simpa only [show (6 : ZMod (n+1)) + -4 = 2 by ring, nec_symm] using nec_tri g hg 6 (-4)
  rw [nec_diff f g h] at hbig hle
  rw [nec_diff f g h, nec_diff f g h] at h6
  linarith only [hsmall, hbig, hle, h6, hf4, hf6, hg6, hn']

theorem nec {n : ℕ} (hn : 5 ≤ n+1) (ho : Odd (n+1)) (f g : ZMod (n+1) → ℝ)
    (hg : good f g) (hb : bit f g) (hd : 0 < |D f g 2|) (he : sharp n f g) :
    n+1=5 ∨ n+1=7 := by
  by_contra h
  have hn9 : 9 ≤ n+1 := by obtain ⟨m, hm⟩ := ho; omega
  have hne (a : ℕ) (ha : 0 < a) (hl : a < n+1) : (a : ZMod (n+1)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdiv => hl.not_ge (Nat.le_of_dvd ha hdiv)
  have h2 : (2 : ZMod (n+1)) ≠ 0 := by simpa using hne 2 (by decide) (by omega)
  have h4 : (4 : ZMod (n+1)) ≠ 0 := by simpa using hne 4 (by decide) (by omega)
  have h6 : (6 : ZMod (n+1)) ≠ 0 := by simpa using hne 6 (by decide) (by omega)
  have h8 : (8 : ZMod (n+1)) ≠ 0 := by simpa using hne 8 (by decide) (by omega)
  have hD4 := he.2 4 h4
    (fun e => h2 (by linear_combination e))
    (fun e => h6 (by linear_combination e))
  have hD6 := he.2 6 h6
    (fun e => h4 (by linear_combination e))
    (fun e => h8 (by linear_combination e))
  have h64 := hD6.trans hD4.symm
  rcases (abs_pos.mp hd).lt_or_gt with hlt | hgt
  · have hswap (t : ZMod (n+1)) : D g f t = - D f g t := by
      simp only [D, sum_sub_distrib, neg_sub]
    apply nec_pos hn9 g f hg.2.1.symm (fun i => ⟨(hb i).2, (hb i).1⟩)
    · rw [hswap]
      exact neg_pos.mpr hlt
    · rw [hswap, hswap, hD4]
      ring
    · rw [hswap, hswap, h64]
  · exact nec_pos hn9 f g hg.2.1 hb hgt hD4 h64

theorem large_limit {n : ℕ} {p V' ε : ℝ} (hn : 5 ≤ n+1) (hp : 5 ≤ p) (he : 0 < ε)
    (hh : 6/ε ≤ p) (hv : 0 ≤ V') (hu : p-1 ≤ C n * V') (hs : V'^2 ≤ 2*p^2+18*p) :
    0 < V' ∧ |(p-1)/V'-1/Real.sqrt 2| ≤ ε := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hnp : 0 < (n:ℝ) := by linarith
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p-1 := by linarith
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by nlinarith only [hr, hr2]
  have hc : C n ≤ 1/Real.sqrt 2 := by
    unfold C
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, hr2, one_pow]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr
    linarith
  have hup := hu.trans (mul_le_mul_of_nonneg_right hc hv)
  have hvp : 0 < V' := by
    by_contra! h
    rw [le_antisymm h hv, mul_zero] at hup
    exact hpp.not_ge hup
  have hbound : V' ≤ Real.sqrt 2*(p+5) := by
    have hsq : V'^2 ≤ (Real.sqrt 2*(p+5))^2 := by
      rw [mul_pow, hr2]
      linarith only [hs, hp]
    by_contra! h
    exact hsq.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0))
  have hlarge : 6 ≤ Real.sqrt 2*(p+5)*ε := by
    have hle : p ≤ Real.sqrt 2*(p+5) :=
      (show p ≤ p+5 by linarith).trans (le_mul_of_one_le_left (by positivity) hr1)
    exact ((div_le_iff₀ he).mp hh).trans (mul_le_mul_of_nonneg_right hle he.le)
  refine ⟨hvp, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlo : 1/Real.sqrt 2 - ε ≤ (p-1)/(Real.sqrt 2*(p+5)) := by
      rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 2*(p+5)), sub_mul,
        ← mul_assoc, div_mul_cancel₀ _ hr.ne', one_mul]
      linarith only [hlarge]
    have hlow := hlo.trans (div_le_div_of_nonneg_left hpp.le hvp hbound)
    linarith only [hlow]
  · have hhigh := (div_le_iff₀ hvp).mpr hup
    linarith only [hhigh, he]

section Prime

variable {p : ℕ} [Fact p.Prime]

def chi (x : ZMod p) : ℝ := quadraticChar (ZMod p) x

theorem chi0 : chi (0 : ZMod p) = 0 := by simp [chi]

theorem chi_sign {x : ZMod p} (hx : x ≠ 0) : chi x = 1 ∨ chi x = -1 := by
  unfold chi
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

theorem chi_abs (x : ZMod p) : |chi x| ≤ 1 := by
  by_cases h : x = 0
  · simp [h,chi0]
  rcases chi_sign h with h1 | h1 <;> simp [h1]

theorem chi_mul (x y : ZMod p) : chi (x*y) = chi x * chi y := by
  simp [chi,map_mul]

theorem chi_sum (hp : 5 ≤ p) : ∑ x : ZMod p, chi x = 0 := by
  have h : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  unfold chi
  exact_mod_cast quadraticChar_sum_zero h

theorem chi_sq : ∑ x : ZMod p, (chi x)^2 = (p : ℝ)-1 := by
  calc
    _ = ∑ x : ZMod p, ((1:ℝ) - if x = 0 then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases h : x = 0
      · simp [h,chi0]
      rcases chi_sign h with h1 | h1 <;> simp [h,h1]
    _ = _ := by simp [sum_sub_distrib,ZMod.card]

theorem chi_corr (hp : 5 ≤ p) {t : ZMod p} (ht : t ≠ 0) :
    ∑ x, chi x * chi (x+t) = -1 := by
  let T := fun t : ZMod p => ∑ x, chi x * chi (x+t)
  have scale : ∀ s : ZMod p, s ≠ 0 → T s = T 1 := by
    intro s hs
    have sq : chi s * chi s = 1 := by
      rcases chi_sign hs with h | h <;> rw [h] <;> norm_num
    unfold T
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ s hs) (fun x => chi x * chi (x+s))]
    apply sum_congr rfl
    intro x _
    change chi (s*x)*chi (s*x+s) = _
    rw [show s*x+s = s*(x+1) by ring,chi_mul,chi_mul]
    linear_combination chi x * chi (x+1) * sq
  have h0 : T 0 = (p:ℝ)-1 := by simp [T,← pow_two,chi_sq]
  have hz : ∑ u, T u = 0 := by
    unfold T
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    have hzero : ∑ i, chi (x+i) = 0 := (Equiv.sum_comp (Equiv.addLeft x) chi).trans (chi_sum hp)
    rw [← mul_sum,hzero,mul_zero]
  have hh : ∑ u, T u = (p:ℝ)*T 1 + (((p:ℝ)-1)-T 1) := by
    calc
      _ = ∑ u : ZMod p, (T 1 + if u = 0 then ((p:ℝ)-1)-T 1 else 0) := by
        apply sum_congr rfl
        intro u _
        by_cases hu : u = 0
        · simp [hu,h0]
        · simp [hu,scale u hu]
      _ = _ := by simp [sum_add_distrib,ZMod.card]
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
  change T t = _
  rw [scale t ht]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hp1)
  linarith

def signAt (e : ℝ) (x : ZMod p) := chi x + if x = 0 then e else 0

theorem spiked (e : ℝ) (he : e = 1 ∨ e = -1) (x : ZMod p) :
    signAt e x = 1 ∨ signAt e x = -1 := by
  by_cases h : x = 0
  · simpa only [signAt,h,chi0,zero_add,ite_true] using he
  simpa [signAt,h] using chi_sign h

theorem sign_sum (hp : 5 ≤ p) (e : ℝ) :
    ∑ x : ZMod p, signAt e x = e := by simp [signAt,sum_add_distrib,chi_sum hp]

theorem sign_bound (hp : 5 ≤ p) {e : ℝ} (he : e = 1 ∨ e = -1) (t : ZMod p) :
    (∑ x : ZMod p, signAt 1 x * signAt e (t-x))^2 ≤ (if t = 0 then (p:ℝ)^2 else 9) := by
  let T := ∑ x : ZMod p, signAt 1 x * signAt e (t-x)
  change T^2 ≤ _
  have h1 : ∀ x : ZMod p, |signAt e x| = 1 := by
    intro x
    rcases spiked e he x with h|h <;> simp [h]
  split
  · next h =>
      have ht : |T| ≤ p := calc
        _ ≤ ∑ x : ZMod p, |signAt 1 x * signAt e (t-x)| := abs_sum_le_sum_abs _ _
        _ = ∑ _x : ZMod p, (1:ℝ) := by
          apply sum_congr rfl
          intro x _
          rw [abs_mul,h1]
          rcases spiked 1 (.inl rfl) x with h|h <;> simp [h]
        _ = _ := by simp [ZMod.card]
      nlinarith [sq_abs T,abs_nonneg T]
  · next h =>
      have hcorr : ∑ x, chi x * chi (t-x) = -chi (-1:ZMod p) := by
        calc
          _ = chi (-1:ZMod p) * ∑ x, chi x * chi (x + -t) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro x _
            rw [show t-x = -1*(x + -t) by ring,chi_mul]
            ring
          _ = _ := by rw [chi_corr hp (neg_ne_zero.mpr h)]; ring
      have ex : T = ∑ x, chi x * chi (t-x) + signAt e t + chi t * e := by
        calc
          _ = ∑ x : ZMod p, (chi x * chi (t-x) + (if x = 0 then signAt e t else 0) +
            (if x = t then chi t * e else 0)) := by
              apply sum_congr rfl
              intro x _
              by_cases hx : x = 0
              · simp [hx,signAt,chi0,h,Ne.symm h]
              by_cases hy : x = t
              · simp [hy,signAt,chi0,h]
              simp [signAt,hx,hy,sub_eq_zero,Ne.symm hy]
          _ = _ := by simp [sum_add_distrib]
      have ec : |chi t * e| ≤ 1 := by
        rw [abs_mul,show |e|=1 by rcases he with rfl | rfl <;> norm_num,mul_one]
        exact chi_abs _
      have hb : |T| ≤ 3 := by
        rw [ex,hcorr]
        exact (abs_add_le _ _).trans (by
          have aa := abs_add_le (-chi (-1:ZMod p)) (signAt e t)
          rw [abs_neg,h1] at aa
          linarith [chi_abs (-1:ZMod p)])
      nlinarith [sq_abs T,abs_nonneg T]

def high (A B : G → ℝ) (i : G) := (1 + A i + B i)/2
def low (A B : G → ℝ) (i : G) := (1 + A i - B i)/2

omit [AddCommGroup G] in
theorem layer_good {A B : G → ℝ} (zero : ∑ i, B i = 0)
    (bits : bit (high A B) (low A B)) : good (high A B) (low A B) := by
  have s : ∑ i, high A B i = ∑ i, low A B i := by
    unfold high low
    rw [← sum_div,← sum_div,sum_sub_distrib,sum_add_distrib,zero,sub_zero,add_zero]
  refine ⟨fun i => ?_,s,?_⟩
  · obtain ⟨h|h,k|k⟩ := bits i <;> simp [h,k]
  · calc
      _ = ∑ i, high A B i := sum_congr rfl fun i _ => by
        rcases (bits i).1 with h|h <;> simp [h]
      _ = _ := s
      _ = _ := sum_congr rfl fun i _ => by
        rcases (bits i).2 with h|h <;> simp [h]

omit [AddCommGroup G] [Fintype G] in
theorem layer_prod (A B : G → ℝ) (i j : G) :
    high A B i * high A B j - low A B i * low A B j =
      (A i*B j + A j*B i + B i + B j)/2 := by unfold high low; ring

theorem layer_S {A B : G → ℝ} (zero : ∑ i, B i = 0) (t : G) :
    S (high A B) (low A B) t = ∑ i, A i * B (t-i) := by
  have w : (∑ i, A (t-i)*B i) = ∑ i, A i*B (t-i) := by
    simpa using (Equiv.subLeft t).sum_comp (fun i => A i*B (t-i))
  have r : ∑ i, B (t-i) = 0 := ((Equiv.subLeft t).sum_comp B).trans zero
  simp only [S,layer_prod,← sum_div,sum_add_distrib,w,r,zero]
  ring

theorem layer_D {A B : G → ℝ} (zero : ∑ i, B i = 0) (t : G) :
    D (high A B) (low A B) t = ∑ i, A i*((B (i+t)+B (i-t))/2) := by
  have w : (∑ i, A (i+t)*B i) = ∑ i, A i*B (i-t) := by
    simpa using Equiv.sum_comp (Equiv.addRight t) (fun i => A i*B (i-t))
  have r : ∑ i, B (i+t) = 0 := (Equiv.sum_comp (Equiv.addRight t) B).trans zero
  simp only [D,layer_prod,mul_div_assoc',mul_add,← sum_div,sum_add_distrib,w,r,zero]
  ring

def layerA (i : ZMod 3 × ZMod p) := if i.1=0 then signAt 1 i.2 else 0
def layerB (i : ZMod 3 × ZMod p) :=
  if i.1=0 then 0 else if i.1=2 then signAt 1 (i.2-2) else signAt (-1) (i.2+2)

theorem layer_bit : bit (high (layerA (p := p)) layerB) (low layerA layerB) := by
  rintro ⟨i,x⟩
  by_cases h : i = 0
  · rcases spiked 1 (.inl rfl) x with e|e <;> norm_num [high,low,layerA,layerB,h,e]
  by_cases w : i = 2
  · rcases spiked 1 (.inl rfl) (x-2) with e|e <;>
      norm_num [high,low,layerA,layerB,h,w,e,show (2:ZMod 3) ≠ 0 by decide]
  rcases spiked (-1) (.inr rfl) (x+2) with e|e <;>
    norm_num [high,low,layerA,layerB,h,w,e]

theorem layer_zero (hp : 5 ≤ p) : ∑ i : ZMod 3 × ZMod p, layerB i = 0 := by
  have all3 : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  have m : ∑ x : ZMod p, signAt 1 (x-2) = 1 :=
    ((Equiv.subRight 2).sum_comp (signAt 1)).trans (sign_sum hp _)
  have n : ∑ x : ZMod p, signAt (-1) (x+2) = -1 :=
    (Equiv.sum_comp (Equiv.addRight (2:ZMod p)) (signAt (-1))).trans (sign_sum hp _)
  rw [Fintype.sum_prod_type,all3]
  norm_num [layerB,show (1:ZMod 3) ≠ 2 by decide,show (2:ZMod 3) ≠ 0 by decide,
    show (1:ZMod 3) ≠ 0 by decide,m,n]

theorem layer_drop (B : ZMod 3 × ZMod p → ℝ) :
    ∑ i, layerA i * B i = ∑ x, signAt 1 x * B (0,x) := by
  rw [Fintype.sum_prod_type]
  simp [layerA,ite_mul]

theorem layer_two (hp : 5 ≤ p) :
    D (high (layerA (p := p)) layerB) (low layerA layerB) 2 = (p:ℝ)-1 := by
  rw [layer_D (layer_zero hp),layer_drop (fun i => (layerB (i+2)+layerB (i-2))/2),← chi_sq]
  apply sum_congr rfl
  intro x _
  have v : ((2 : ZMod 3 × ZMod p)).1 = 2 := rfl
  have w : ((2 : ZMod 3 × ZMod p)).2 = 2 := rfl
  simp only [layerB,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,v,w,
    zero_add,zero_sub,add_sub_cancel_right,sub_add_cancel,
    show (2:ZMod 3) ≠ 0 by decide,show (-2:ZMod 3) ≠ 0 by decide,
    show (-2:ZMod 3) ≠ 2 by decide,ite_false,ite_true]
  by_cases h : x = 0
  · norm_num [h,signAt,chi0]
  · simp [signAt,h]; ring

theorem layer_energy_sum (hp : 5 ≤ p) (e : ℝ) (he : e=1 ∨ e = -1) (d : ZMod p) :
    (∑ t : ZMod p, (∑ x : ZMod p, signAt 1 x * signAt e (t-x+d))^2) ≤
      (p:ℝ)^2+9*p := by
  calc
    _ ≤ ∑ t : ZMod p, ((if t = -d then (p:ℝ)^2 else 0) + 9) := by
      apply sum_le_sum
      intro t _
      have hu := sign_bound hp he (t+d)
      simp_rw [show ∀ x, t+d-x = t-x+d by intro x; abel] at hu
      by_cases h : t = -d
      · rw [ite_eq_left h]
        rw [ite_eq_left (show t+d=0 by rw [h,neg_add_cancel])] at hu
        linarith
      · rw [ite_eq_right h,zero_add]
        rwa [ite_eq_right (show t+d ≠ 0 by exact mt eq_neg_of_add_eq_zero_left h)] at hu
    _ = _ := by simp [sum_add_distrib,ZMod.card]; ring

theorem layer_energy (hp : 5 ≤ p) :
    ∑ t, S (high (layerA (p := p)) layerB) (low layerA layerB) t ^ 2 ≤
      2*(p:ℝ)^2+18*p := by
  let W := fun u : ZMod 3 =>
    ∑ t : ZMod p, (∑ x, signAt 1 x * layerB ((u,t)-(0,x)))^2
  have h0 : W 0 = 0 := by simp [W,layerB]
  have h1 : W 1 ≤ (p:ℝ)^2+9*p := by
    simpa [W,layerB,show (1:ZMod 3) ≠ 2 by decide] using
      (layer_energy_sum hp (-1) (.inr rfl) 2)
  have h2 : W 2 ≤ (p:ℝ)^2+9*p := by
    simpa [W,layerB,show (2:ZMod 3) ≠ 0 by decide,sub_eq_add_neg] using
      (layer_energy_sum hp 1 (.inl rfl) (-2))
  simp_rw [layer_S (layer_zero hp)]
  have ht (t : ZMod 3 × ZMod p) :
      ∑ i, layerA i * layerB (t-i) = ∑ x, signAt 1 x * layerB (t-(0,x)) :=
    layer_drop (fun i => layerB (t-i))
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  change ∑ i, W i ≤ _
  have all3 : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [all3,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  linarith

theorem cyclic_example {n : ℕ} (hp : 5 ≤ p) (hn : n+1 = 3*p) :
    ∃ f g : ZMod (n+1) → ℝ, good f g ∧ bit f g ∧ D f g 2 = (p:ℝ)-1 ∧
      ∑ t, S f g t ^ 2 ≤ 2*(p:ℝ)^2+18*p := by
  have cp : Nat.Coprime 3 p :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) Fact.out).2 (by omega)
  let e : ZMod (n+1) ≃+* ZMod 3 × ZMod p :=
    (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder cp)
  let f := high (layerA (p := p)) layerB
  let g := low (layerA (p := p)) layerB
  have hg : good f g := layer_good (layer_zero hp) layer_bit
  refine ⟨f ∘ e,g ∘ e,⟨fun i => hg.1 (e i),?_,?_⟩,fun i => layer_bit (e i),?_,?_⟩
  · exact (Equiv.sum_comp e.toEquiv f).trans (hg.2.1.trans (Equiv.sum_comp e.toEquiv g).symm)
  · exact (Equiv.sum_comp e.toEquiv (fun i => f i^2)).trans
      (hg.2.2.trans (Equiv.sum_comp e.toEquiv (fun i => g i^2)).symm)
  · rw [← layer_two hp]
    change D (f ∘ e) (g ∘ e) 2 = D f g 2
    unfold D
    apply Fintype.sum_equiv e.toEquiv
    intro i
    simp [show e 2 = 2 by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]]
  · have eq (t : ZMod (n+1)) : S (f ∘ e) (g ∘ e) t = S f g (e t) := by
      unfold S
      apply Fintype.sum_equiv e.toEquiv
      intro i
      simp
    simp_rw [eq]
    exact le_of_eq_of_le (Equiv.sum_comp e.toEquiv (fun t => S f g t ^ 2)) (layer_energy hp)


end Prime
theorem near (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (f g : ZMod (n+1) → ℝ), M ≤ n ∧ 5 ≤ n+1 ∧ Odd (n+1) ∧
    good f g ∧ bit f g ∧ 0 < V f g ∧ |abs (D f g 2)/V f g-1/Real.sqrt 2| ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/ε)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (M+k+5)
  letI : Fact p.Prime := ⟨hprime⟩
  have hp5 : 5 ≤ p := by omega
  let n := 3*p-1
  have hn : n+1 = 3*p := by unfold n; omega
  have hn5 : 5 ≤ n+1 := by omega
  have ho : Odd (n+1) := by
    rw [hn]
    exact (by decide : Odd 3).mul (hprime.odd_of_ne_two (by omega))
  have pp : (5:ℝ) ≤ p := by exact_mod_cast hp5
  have hh : 6/ε ≤ p := hk.le.trans (by exact_mod_cast (show k ≤ p by omega))
  obtain ⟨f,g,hg,hb,hd,hs⟩ := cyclic_example hp5 hn
  refine ⟨n,f,g,by omega,hn5,ho,hg,hb,?_⟩
  have hu := (universal hn5 ho f g hg).1
  rw [hd,abs_of_pos (by linarith : 0 < (p:ℝ)-1)] at hu ⊢
  have vs : (V f g)^2 ≤ 2*(p:ℝ)^2 + 18*p := by
    unfold V
    rw [Real.sq_sqrt (by positivity)]
    exact hs
  exact large_limit hn5 pp he hh (Real.sqrt_nonneg _) hu vs

end
end ShiftProof

theorem Conjectures.TwinPrimes.SharpReflectionCostForACyclicShift : (by
  classical
  exact
    let test := fun (n : ℕ) (f g : ZMod (n+1) → ℝ) =>
     let good := (∀ i, 0 ≤ f i ∧ 0 ≤ g i) ∧ (∑ i, f i)=(∑ i, g i) ∧ (∑ i, f i^2)=(∑ i, g i^2)
     let bit := ∀ i, (f i=0 ∨ f i=1) ∧ (g i=0 ∨ g i=1)
     let D := fun t => ∑ i, (f i*f (i+t)-g i*g (i+t))
     let R := fun t => ∑ i, (f i*f (t-i)-g i*g (t-i))
     let V := Real.sqrt (∑ t, R t^2)
     let eq := (∀ t, (∑ i, f i*g (i+t))=(∑ i, f i*g (i-t))) ∧ ∀ t, t ≠ 0 → t ≠ 2 → t ≠ -2 →
      D t= -2*D 2/((n:ℝ)-2)
     (good,bit,|D 2|,V,eq)
    (∀ n : ℕ, 5 ≤ n+1 → Odd (n+1) →
     let C := Real.sqrt (((n:ℝ)-2)/(2*n))
     (∀ f g, let a := test n f g
             a.1 → a.2.2.1 ≤ C*a.2.2.2.1 ∧ (a.2.2.1=C*a.2.2.2.1 ↔ a.2.2.2.2)) ∧
     (∃ f g, let a := test n f g
             a.1 ∧ 0 < a.2.2.1 ∧ a.2.2.1=C*a.2.2.2.1) ∧
     ((∃ f g, let a := test n f g
              a.1 ∧ a.2.1 ∧ 0 < a.2.2.1 ∧ a.2.2.1=C*a.2.2.2.1) ↔ n+1=5 ∨ n+1=7)) ∧
    ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (f g : ZMod (n+1) → ℝ), M ≤ n ∧ 5 ≤ n+1 ∧ Odd (n+1) ∧
    let a := test n f g
    a.1 ∧ a.2.1 ∧ 0 < a.2.2.2.1 ∧ |a.2.2.1/a.2.2.2.1-1/Real.sqrt 2| ≤ ε) := by
  classical
  constructor
  · intro n hn ho
    refine ⟨ShiftProof.universal hn ho,?_,?_⟩
    · obtain ⟨f,g,hg,hd,he⟩ := ShiftProof.realEx hn ho
      exact ⟨f,g,hg,hd,(ShiftProof.universal hn ho f g hg).2.mpr he⟩
    · constructor
      · rintro ⟨f,g,hg,hb,hd,he⟩
        exact ShiftProof.nec hn ho f g hg hb hd ((ShiftProof.universal hn ho f g hg).2.mp he)
      · intro h
        obtain ⟨f,g,hg,hb,hd,he⟩ := ShiftProof.bitEx h
        exact ⟨f,g,hg,hb,hd,(ShiftProof.universal hn ho f g hg).2.mpr he⟩
  · exact ShiftProof.near
