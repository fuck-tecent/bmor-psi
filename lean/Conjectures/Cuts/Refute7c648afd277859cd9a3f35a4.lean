import Mathlib

-- The counterexamples are a set and a translate of it. A small bias
-- between the two outer segments chooses the sign of the largest peak.
noncomputable section
namespace TH
open Finset
open scoped Classical

abbrev Seq := ℕ → ℝ
def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def P (a : Seq) (N : ℕ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
def C (a : Seq) (N k : ℕ) : ℝ := ∑ i ∈ Icc 1 (N-k), a i*a (i+k)
def z (q : ℝ) (U : Finset ℕ) (i : ℕ) : ℝ := if i ∈ U then q-1 else -1
def size (q : ℕ) : ℕ := q * ⌈Real.exp q / q⌉₊

def F (a : Seq) (t : ℕ) : ℝ := ∑ i ∈ Icc 1 t, a i
def shape (m : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ m then 1/4+δ else if i ≤ 2*m then -1/2 else if i ≤ 3*m then 1/4-δ else 0
def shift (k : ℕ) (U : Finset ℕ) : Finset ℕ := U.image fun i => i + k

end TH
end

-- Bilinear identities and uniform approximation by cumulative sums.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem qsum_split (f : Seq) (n k : ℕ) :
    (∑ i ∈ Icc 1 (k+n), f i) = (∑ i ∈ Icc 1 k, f i) +
      ∑ i ∈ Icc 1 n, f (i+k) := by
  have hu : Icc 1 (k+n) = Icc 1 k ∪ Ioc k (k+n) := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 k) (Ioc k (k+n)) := by
    rw [disjoint_left]
    intro i hi hj
    exact (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
  rw [hu,sum_union hd]
  congr 1
  symm
  apply sum_bij (fun x _ => x+k)
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro i hi
    have := mem_Ioc.mp hi
    exact ⟨i-k,mem_Icc.mpr (by omega),by omega⟩
  · intro i _
    rfl

theorem qF_split (f : Seq) (n k : ℕ) :
    F f (k+n) = F f k + ∑ i ∈ Icc 1 n, f (i+k) := qsum_split f n k

theorem qF_zero (a : Seq) : F a 0 = 0 := by simp [F]

def qcross (f : Seq) (n : ℕ) (g : Seq) (p t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 n, f i * F g (min p (t-i))

theorem qcross_eq (f : Seq) (n : ℕ) (g : Seq) (p t : ℕ) :
    qcross f n g p t =
      ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 p, if i+j ≤ t then f i * g j else 0 := by
  unfold qcross
  apply sum_congr rfl
  intro i _
  have he : (Icc 1 p).filter (fun j => i+j ≤ t) = Icc 1 (min p (t-i)) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,he,F,mul_sum]

theorem qcross_comm (f : Seq) (n : ℕ) (g : Seq) (p t : ℕ) :
    qcross f n g p t = qcross g p f n t := by
  rw [qcross_eq,qcross_eq,sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl fun i _ => ?_)
  rw [Nat.add_comm i j,mul_comm (f i)]

theorem S_cross (f : Seq) (n t : ℕ) : S f n t = qcross f n f n t := by
  unfold qcross F S
  apply sum_subset
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  · intro i hi hn
    rw [mem_Icc] at hi hn
    rw [show t-i = 0 by omega]
    simp

theorem S_early (f : Seq) {n p t : ℕ} (hn : t ≤ n) (hp : t ≤ p) : S f n t = S f p t := by
  rw [S,S,min_eq_right hn,min_eq_right hp]
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (by omega : t-i ≤ n),min_eq_right (by omega : t-i ≤ p)]

theorem qcross_approx {f a b : Seq} {X E : ℝ} {n m N : ℕ} (t : ℕ)
    (hf : ∀ i ∈ Icc 1 n, |f i| ≤ X) (hd : ∀ x, |F a (min m x)-F b (min N x)| ≤ E) :
    |qcross f n a m t - qcross f n b N t| ≤ n*X*E := by
  rw [qcross,qcross,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Icc 1 n, X * E := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hf i hi) (hd _) (abs_nonneg _) ((abs_nonneg _).trans (hf i hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_assoc]

theorem S_approx {a b : Seq} {X E : ℝ} {m N : ℕ} (t : ℕ) (hn : N ≤ m) (he : 0 ≤ E)
    (hx : 0 ≤ X) (ha : ∀ i ∈ Icc 1 m, |a i| ≤ X) (hb : ∀ i ∈ Icc 1 N, |b i| ≤ X)
    (hd : ∀ x, |F a (min m x)-F b (min N x)| ≤ E) :
    |S a m t - S b N t| ≤ 2*m*X*E := by
  rw [S_cross,S_cross]
  apply (abs_sub_le _ (qcross a m b N t) _).trans
  have h₁ := qcross_approx t ha hd
  have h₂ := qcross_approx t hb hd
  rw [qcross_comm b N a] at h₂
  have hl : (N:ℝ)*X*E ≤ m*X*E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hx) he
  linarith only [h₁,h₂,hl]

end TH
end

-- Translation preserves the counts of pairs at fixed distance.
-- For centered sequences the remaining terms come from the two ends.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {k i n N t : ℕ} {U : Finset ℕ} {q : ℝ}

theorem z_first (hu : U ⊆ Icc 1 n) (q : ℝ) (hi : i ≤ k) : z q (shift k U) i = -1 := by
  have he : i ∉ shift k U := by
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp (hu hj)
    omega
  simp [z,he]

theorem z_later (q : ℝ) (U : Finset ℕ) (k i : ℕ) :
    z q (shift k U) (i+k) = z q U i := by simp [shift,z]

theorem shifted_F (hu : U ⊆ Icc 1 n) (q : ℝ) (k t : ℕ) :
    F (z q (shift k U)) t = F (z q U) (t-k) - (min t k:ℕ) := by
  have ha (x : ℕ) (hx : x ≤ k) : F (z q (shift k U)) x = -(x:ℝ) := by
    rw [F,sum_congr rfl (fun i hi => z_first hu q ((mem_Icc.mp hi).2.trans hx))]
    simp [sum_const,nsmul_eq_mul]
  rcases le_total t k with h|h
  · rw [ha t h,min_eq_left h,Nat.sub_eq_zero_of_le h,qF_zero,zero_sub]
  · rw [min_eq_right h]
    nth_rw 1 [← Nat.add_sub_of_le h]
    rw [qF_split,ha k le_rfl]
    simp only [z_later,F]
    ring

theorem shifted_cross (hu : U ⊆ Icc 1 n) (q : ℝ) (k : ℕ) (g : Seq) (p t : ℕ) :
    qcross (z q (shift k U)) (k+n) g p t =
      -(∑ i ∈ Icc 1 k, F g (min p (t-i))) + qcross (z q U) n g p (t-k) := by
  rw [qcross,qsum_split,qcross,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [z_first hu q (mem_Icc.mp hi).2,neg_one_mul]
  · apply sum_congr rfl
    intro i _
    rw [z_later,show t-(i+k)=t-k-i by omega]

theorem shifted_S (hu : U ⊆ Icc 1 n) (q : ℝ) (hn : N = n+k) (hk : 2*k ≤ t) (ht : t ≤ n) :
    S (z q (shift k U)) N t = (k:ℝ)^2 -
      2*(∑ i ∈ Icc 1 k, F (z q U) (t-k-i)) + S (z q U) N (t-2*k) := by
  have he : (∑ i ∈ Icc 1 k, F (z q (shift k U)) (min (k+n) (t-i))) =
      (∑ i ∈ Icc 1 k, F (z q U) (t-k-i)) - (k:ℝ)^2 := by
    calc
      _ = ∑ i ∈ Icc 1 k, (F (z q U) (t-k-i) - (k:ℝ)) := by
        apply sum_congr rfl
        intro i hi
        have := mem_Icc.mp hi
        rw [min_eq_right (by omega : t-i ≤ k+n),shifted_F hu,
          min_eq_right (by omega : k ≤ t-i), show t-i-k=t-k-i by omega]
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sq]
  have hf : (∑ i ∈ Icc 1 k, F (z q U) (min n (t-k-i))) =
      ∑ i ∈ Icc 1 k, F (z q U) (t-k-i) := by
    apply sum_congr rfl
    intro i _
    rw [min_eq_right (by omega : t-k-i ≤ n)]
  rw [S_early (z q U) (by omega : t-2*k ≤ N) (by omega : t-2*k ≤ n),
    show N=k+n by omega,S_cross,shifted_cross hu,he,qcross_comm (z q U),shifted_cross hu,hf,
    show t-k-k=t-2*k by omega,← S_cross]
  ring

theorem shift_facts (hu : U ⊆ Icc 1 n) (k : ℕ) :
    shift k U ⊆ Icc 1 (n+k) ∧ (shift k U).card = U.card := by
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp (hu hj)
    exact mem_Icc.mpr (by omega)
  · apply card_image_of_injective
    intro i j he
    exact Nat.add_right_cancel he

end TH
end

-- Exact cumulative and triangular sums of a three-step profile.
noncomputable section
namespace TH.Locate
open Finset
open scoped Classical

def step (k i : ℕ) : ℝ := if k < i then 1 else 0

theorem shape_eq (m : ℕ) (δ : ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3*m) :
    shape m δ i = (1/4+δ) * step 0 i + (-3/4-δ) * step m i +
      (3/4-δ) * step (2*m) i := by
  unfold shape step
  split_ifs <;> first | omega | ring

theorem step_sum (k t : ℕ) : (∑ i ∈ Icc 1 t, step k i) = ((t-k : ℕ):ℝ) := by
  have he : (Icc 1 t).filter (fun i => k < i) = Ioc k t := by
    ext i
    simp only [mem_filter,mem_Icc,mem_Ioc]
    omega
  simp only [step,← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_one]

theorem shape_sum {m t : ℕ} (δ : ℝ) (ht : t ≤ 3*m) :
    (∑ i ∈ Icc 1 t, shape m δ i) =
      (1/4+δ) * (t:ℝ) + (-3/4-δ) * ((t-m : ℕ):ℝ) +
      (3/4-δ) * ((t-2*m : ℕ):ℝ) := by
  rw [sum_congr rfl (fun i hi =>
    shape_eq m δ (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans ht))]
  simp only [sum_add_distrib,← mul_sum,step_sum,Nat.sub_zero]

theorem shape_bal (m : ℕ) (δ : ℝ) :
    (∑ i ∈ Icc 1 (3*m), shape m δ i) = 0 := by
  rw [shape_sum δ le_rfl, show 3*m-m=2*m by omega, show 3*m-2*m=m by omega]
  push_cast
  ring

def tri (t : ℕ) : ℝ := (t:ℝ) * (t-1:ℝ) / 2

private theorem tri_sum (n : ℕ) :
    (∑ i ∈ Icc 1 n, ((n-i : ℕ):ℝ)) = tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have hs : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,sum_insert (by simp),Nat.sub_self,Nat.cast_zero,zero_add]
    calc
      _ = ∑ i ∈ Icc 1 n, (((n-i:ℕ):ℝ)+1) := by
        apply sum_congr rfl
        intro i hi
        have := mem_Icc.mp hi
        rw [show n+1-i=n-i+1 by omega,Nat.cast_add,Nat.cast_one]
      _ = _ := by
        rw [sum_add_distrib,ih,sum_const,nsmul_eq_mul,Nat.card_Icc]
        simp only [Nat.add_sub_cancel,tri,Nat.cast_add,Nat.cast_one]
        ring

theorem step_tri (t k l : ℕ) :
    (∑ i ∈ Icc 1 t, step k i * ((t-i-l : ℕ):ℝ)) = tri (t-(k+l)) := by
  have hi : Ioc k (t-l) ⊆ Icc 1 t := by
    intro i h
    have := mem_Ioc.mp h
    exact mem_Icc.mpr (by omega)
  rw [← tri_sum]
  calc
    _ = ∑ i ∈ Ioc k (t-l), step k i * ((t-i-l : ℕ):ℝ) := by
      symm
      apply sum_subset hi
      intro i h h'
      rw [mem_Ioc] at h'
      unfold step
      split
      · simp [show t-i-l=0 by omega]
      · simp
    _ = _ := by
      apply sum_bij (fun i _ => i-k)
      · intro i h
        have := mem_Ioc.mp h
        exact mem_Icc.mpr (by omega)
      · intro i h j h' he
        have h1 := mem_Ioc.mp h
        have h2 := mem_Ioc.mp h'
        omega
      · intro j h
        have := mem_Icc.mp h
        exact ⟨k+j,mem_Ioc.mpr (by omega),by omega⟩
      · intro i h
        have := mem_Ioc.mp h
        simp [step,this.1, show t-i-l=t-(k+l)-(i-k) by omega]

private theorem shape_step {m t : ℕ} (k : ℕ) (δ : ℝ) (ht : t ≤ 3*m) :
    (∑ i ∈ Icc 1 t, step k i * ∑ j ∈ Icc 1 (t-i), shape m δ j) =
      (1/4+δ) * tri (t-k) + (-3/4-δ) * tri (t-(k+m)) +
      (3/4-δ) * tri (t-(k+2*m)) := by
  have h (i : ℕ) : t-i ≤ 3*m := by omega
  have h0 : (∑ i ∈ Icc 1 t, step k i * ((t-i:ℕ):ℝ)) = tri (t-k) := by
    simpa using step_tri t k 0
  simp_rw [fun i => shape_sum δ (h i),mul_add,mul_left_comm (step k _)]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,h0,step_tri,step_tri]

def main (m t : ℕ) : ℝ := tri t - 6*tri (t-m) + 15*tri (t-2*m)
def cross (m t : ℕ) : ℝ := tri t - 4*tri (t-m) + 5*tri (t-2*m)
def rest (m t : ℕ) : ℝ := tri t - 2*tri (t-m) - tri (t-2*m)

theorem profile {m t : ℕ} (δ : ℝ) (ht : t ≤ 3*m) :
    S (shape m δ) (3*m) t =
      main m t / 16 + δ * cross m t / 2 + δ^2 * rest m t := by
  rw [S,min_eq_right ht]
  have hs : ∀ i, min (3*m) (t-i) = t-i := fun i => min_eq_right (by omega)
  simp_rw [hs]
  have h₁ (i : ℕ) (hi : i ∈ Icc 1 t) := shape_eq m δ
    (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans ht)
  rw [sum_congr rfl (fun i hi => congrArg
    (fun z => z * ∑ j ∈ Icc 1 (t-i), shape m δ j) (h₁ i hi))]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [shape_step 0 δ ht,shape_step m δ ht,shape_step (2*m) δ ht]
  rw [show m+m=2*m by omega,show t-(m+2*m)=0 by omega,show t-(2*m+m)=0 by omega,
    show t-(2*m+2*m)=0 by omega]
  simp only [main,cross,rest,Nat.sub_zero,zero_add, show tri 0 = 0 by norm_num [tri]]
  ring

private theorem S_fixed (a : Seq) (N t : ℕ) :
    S a N t = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if i+j ≤ t then a i * a j else 0 := by
  have hu : Icc 1 (min N t) = (Icc 1 N).filter (fun i => i ≤ t) := by
    ext x; simp [le_min_iff,and_assoc]
  have hv (i : ℕ) :
      Icc 1 (min N (t-i)) = (Icc 1 N).filter (fun j => i+j ≤ t) := by
    ext j
    simp only [mem_Icc,mem_filter]
    omega
  rw [S,hu,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rw [hv,mul_sum,sum_filter]
  · symm
    exact sum_eq_zero fun j _ => ite_eq_right (show ¬i+j ≤ t by omega)

private theorem reflected_sum (n : ℕ) (f : Seq) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ Icc 1 n, f (n+1-i) := by
  symm
  apply sum_bij (fun i _ => n+1-i)
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  · intro i hi j hj he
    have h1 := mem_Icc.mp hi
    have h2 := mem_Icc.mp hj
    omega
  · intro j hj
    have := mem_Icc.mp hj
    exact ⟨n+1-j,mem_Icc.mpr (by omega),by omega⟩
  · intros; rfl

private theorem shape_rev {m i : ℕ} (δ : ℝ) (hi : i ∈ Icc 1 (3*m)) :
    shape m (-δ) (3*m+1-i) = shape m δ i := by
  have := mem_Icc.mp hi
  unfold shape
  split_ifs <;> first | omega | ring

theorem reflect (m t : ℕ) (δ : ℝ) :
    S (shape m δ) (3*m) t = -S (shape m (-δ)) (3*m) (6*m+1-t) := by
  rw [eq_neg_iff_add_eq_zero,S_fixed,S_fixed]
  conv_lhs =>
    rhs
    rw [reflected_sum]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  conv_lhs =>
    rhs
    rw [reflected_sum]
  rw [← sum_add_distrib]
  calc
    _ = ∑ j ∈ Icc 1 (3*m), shape m δ i * shape m δ j := by
      apply sum_congr rfl
      intro j hj
      rw [shape_rev δ hi,shape_rev δ hj]
      have h1 := mem_Icc.mp hi
      have h2 := mem_Icc.mp hj
      split_ifs <;> first | omega | ring
    _ = 0 := by rw [← mul_sum,shape_bal,mul_zero]

end TH.Locate
end

-- Compare the two valleys and exclude the exterior cutoff ranges.
noncomputable section
namespace TH.Locate
open Finset
open scoped Classical

private theorem tri_bound {t : ℕ} {z : ℝ} (ht : (t:ℝ) ≤ z) :
    0 ≤ tri t ∧ tri t ≤ z^2/2 := by
  unfold tri
  have hp : (0:ℝ) ≤ t := Nat.cast_nonneg _
  constructor
  · rcases Nat.eq_zero_or_pos t with h|h
    · simp [h]
    · have h1 : (1:ℝ) ≤ t := by exact_mod_cast h
      exact div_nonneg (mul_nonneg hp (by linarith)) (by norm_num)
  · nlinarith [pow_le_pow_left₀ hp ht 2]

theorem small_terms {m t : ℕ} (ht : t ≤ 3*m) :
    |cross m t| ≤ 8*(m:ℝ)^2 ∧ |rest m t| ≤ 9*(m:ℝ)^2 := by
  have h1 := tri_bound (show (t:ℝ) ≤ 3*m by exact_mod_cast ht)
  have h2 := tri_bound (t:=t-m) (show ((t-m:ℕ):ℝ) ≤ 2*m by
    exact_mod_cast (show t-m ≤ 2*m by omega))
  have h3 := tri_bound (t:=t-2*m) (show ((t-2*m:ℕ):ℝ) ≤ m by
    exact_mod_cast (show t-2*m ≤ m by omega))
  unfold cross rest
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [h1,h2,h3]

theorem perturb {δ : ℝ} {m t : ℕ} (hd : |δ| ≤ 1/1000) (ht : t ≤ 3*m) :
    |S (shape m δ) (3*m) t - main m t / 16| ≤ 41/10000 * (m:ℝ)^2 := by
  obtain ⟨hc,hr⟩ := small_terms ht
  have h₁ := mul_le_mul hd hc (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2) hr (abs_nonneg _) (by norm_num)
  rw [profile δ ht,add_assoc,add_sub_cancel_left]
  apply le_trans (abs_add_le _ _)
  rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h₁,h₂,sq_nonneg (m:ℝ)]

theorem third {m t : ℕ} (ht : 2*m ≤ t) :
    main m t = -(9/5) * (m:ℝ)^2 + (5*(t:ℝ)-12*m)^2/5 - (5*(t:ℝ)-12*m) ∧
    cross m t = (3*(m:ℝ)-t)^2 + (3*(m:ℝ)-t) - (m:ℝ)^2 := by
  unfold main cross tri
  rw [Nat.cast_sub (show m ≤ t by omega),Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> ring

theorem in_peak {m t : ℕ} (hm : 1000 ≤ m) (h₁ : 11*m ≤ 5*t) (h₂ : 5*t ≤ 13*m) :
    main m t ≤ -(3/2) * (m:ℝ)^2 ∧ cross m t ≤ -(3/10) * (m:ℝ)^2 := by
  obtain ⟨hg,hc⟩ := third (m:=m) (t:=t) (by omega)
  rw [hg,hc]
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hl : (11:ℝ)*m ≤ 5*t := by exact_mod_cast h₁
  have hu : (5:ℝ)*t ≤ 13*m := by exact_mod_cast h₂
  have hm2 := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hc' := mul_nonneg (show (0:ℝ) ≤ 3*m-t by linarith)
    (show (0:ℝ) ≤ 4/5*m - (3*m-t) by linarith)
  have hc'' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  constructor <;> linarith

theorem out_peak {m t : ℕ} (hm : 1000 ≤ m) (ht : t ≤ 3*m)
    (ho : ¬ (11*m ≤ 5*t ∧ 5*t ≤ 13*m)) : |main m t| ≤ 17/10*(m:ℝ)^2 := by
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm2 := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have h0 : tri 0 = 0 := by simp [tri]
  by_cases h₁ : t ≤ m
  · rw [main,show t-m=0 by omega,show t-2*m=0 by omega,h0,abs_le]
    have hb := tri_bound (show (t:ℝ) ≤ m by exact_mod_cast h₁)
    constructor <;> linarith
  by_cases h₂ : t ≤ 2*m
  · rw [main,show t-2*m=0 by omega,h0,tri,tri,Nat.cast_sub (by omega : m ≤ t),abs_le]
    have hl : (m:ℝ) ≤ t := by exact_mod_cast (show m ≤ t by omega)
    have hu : (t:ℝ) ≤ 2*m := by exact_mod_cast h₂
    have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    have hh := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    constructor <;> linarith [sq_nonneg ((t:ℝ)-m)]
  rw [(third (show 2*m ≤ t by omega)).1,abs_le]
  have hl : (2:ℝ)*m ≤ t := by exact_mod_cast (show 2*m ≤ t by omega)
  have hu : (t:ℝ) ≤ 3*m := by exact_mod_cast ht
  have hu' := mul_nonneg (show (0:ℝ) ≤ 3*m - (5*t-12*m) by linarith)
    (show (0:ℝ) ≤ 3*m + (5*t-12*m) by linarith)
  have hl' : (m:ℝ)^2 ≤ (5*(t:ℝ)-12*m)^2 := by
    rcases (show 5*t < 11*m ∨ 13*m < 5*t by omega) with he|he
    · have he' : (5:ℝ)*t < 11*m := by exact_mod_cast he
      rw [← neg_sq (5*(t:ℝ)-12*m)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    · have he' : (13:ℝ)*m < 5*t := by exact_mod_cast he
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  constructor <;> linarith

end TH.Locate
end

-- A small uniform error preserves the location and sign of every global peak.
noncomputable section
namespace TH
open Finset
open scoped Classical

namespace Locate

private theorem lower_witness {m N : ℕ} {δ E : ℝ} {b : Seq}
    (hm : 1000 ≤ m) (hf : 5 ∣ m) (hn : 3*m ≤ N)
    (hp : 0 < δ) (hd : δ ≤ 1/1000) (he : E ≤ δ*(m:ℝ)^2/100)
    (ha : ∀ x ≤ 2*N, |S b N x - S (shape m δ) (3*m) x| ≤ E) :
    112/1000 * (m:ℝ)^2 ≤ P b N := by
  obtain ⟨j,hj⟩ := hf
  let u := 12*j
  have hu₁ : 2*m ≤ u := by unfold u; omega
  have hu₂ : u ≤ 3*m := by unfold u; omega
  have hu : 5*(u:ℝ) = 12*m := by exact_mod_cast (show 5*u = 12*m by unfold u; omega)
  have hg : main m u = -(9/5)*(m:ℝ)^2 := by
    rw [(third hu₁).1,hu]
    ring
  have hc := (in_peak (t:=u) hm (by unfold u; omega) (by unfold u; omega)).2
  have hr := (abs_le.mp (small_terms hu₂).2).2
  have ht := mul_le_mul_of_nonneg_left hc hp.le
  have ht' := mul_le_mul_of_nonneg_left hr (sq_nonneg δ)
  have hδ := mul_le_mul_of_nonneg_right hd (show 0 ≤ δ*(m:ℝ)^2 by positivity)
  have hδ' := mul_le_mul_of_nonneg_right hd (sq_nonneg (m:ℝ))
  have hae := (abs_le.mp (ha u (by omega))).2
  rw [profile δ hu₂,hg] at hae
  have huP : |S b N u| ≤ P b N :=
    le_sup' (fun x => |S b N x|) (mem_range.mpr (show u < 2*N+1 by omega))
  linarith only [ht,ht',hδ,hδ',hae,he,huP,neg_le_abs (S b N u),
    show 0 ≤ δ*(m:ℝ)^2 by positivity,sq_nonneg (m:ℝ)]

private theorem localize {m x : ℕ} {η E : ℝ} (hm : 1000 ≤ m)
    (hd : |η| ≤ 1/1000) (hx : x ≤ 3*m)
    (he : E ≤ (m:ℝ)^2/100000)
    (hv : 112/1000 * (m:ℝ)^2 ≤ |S (shape m η) (3*m) x| + E) :
    (11*m ≤ 5*x ∧ 5*x ≤ 13*m) ∧ S (shape m η) (3*m) x + E ≤ 0 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 := sq_pos_of_pos hm0
  have herr := abs_le.mp (perturb hd hx)
  have hwin : 11*m ≤ 5*x ∧ 5*x ≤ 13*m := by
    by_contra ho
    have hc := abs_le.mp (out_peak hm hx ho)
    have hh : |S (shape m η) (3*m) x| ≤ 111/1000*(m:ℝ)^2 := by
      rw [abs_le]
      constructor <;> linarith only [hc,herr,hm2]
    linarith only [hh,hv,he,hm2]
  refine ⟨hwin,?_⟩
  have hm' := (in_peak hm hwin.1 hwin.2).1
  linarith only [hm',herr,hm2,he]

theorem transfer {m N t : ℕ} {δ E : ℝ} {b : Seq}
    (hm : 1000 ≤ m) (hf : 5 ∣ m) (hn : 3*m ≤ N)
    (hp : 0 < δ) (hd : δ ≤ 1/1000) (he : E ≤ δ*(m:ℝ)^2/100)
    (ha : ∀ x ≤ 2*N, |S b N x - S (shape m δ) (3*m) x| ≤ E)
    (ht : t ≤ 2*N) (ht' : |S b N t| = P b N) :
    11*m ≤ 5*t ∧ 5*t ≤ 13*m ∧ S b N t ≤ 0 := by
  have hbig := lower_witness hm hf hn hp hd he ha
  have hδ : |δ| ≤ 1/1000 := by rwa [abs_of_pos hp]
  have he' : E ≤ (m:ℝ)^2/100000 := by
    linarith only [he,mul_le_mul_of_nonneg_right hd (sq_nonneg (m:ℝ))]
  have hv : P b N ≤ |S (shape m δ) (3*m) t| + E := by
    rw [← ht']
    have h := abs_sub_abs_le_abs_sub (S b N t) (S (shape m δ) (3*m) t)
    linarith only [h,ha t ht]
  by_cases ht₁ : t ≤ 3*m
  · obtain ⟨⟨h₁,h₂⟩,hs⟩ := localize hm hδ ht₁ he' (hbig.trans hv)
    exact ⟨h₁,h₂,by linarith only [hs,(abs_le.mp (ha t ht)).2]⟩
  let x := 6*m+1-t
  have hx : x ≤ 3*m := by unfold x; omega
  rw [reflect m t δ,abs_neg] at hv
  have hη : |-δ| ≤ 1/1000 := by rwa [abs_neg]
  obtain ⟨⟨h₁,h₂⟩,hs⟩ := localize hm hη hx he' (hbig.trans hv)
  have hnon : S (shape m (-δ)) (3*m) x ≤ 0 := by
    linarith only [hs,(abs_nonneg _).trans (ha t ht)]
  change P b N ≤ |S (shape m (-δ)) (3*m) x| + E at hv
  rw [abs_of_nonpos hnon,profile (-δ) hx] at hv
  have hc := (in_peak hm h₁ h₂).2
  have hsub : |S b N x| ≤ P b N :=
    le_sup' (fun y => |S b N y|) (mem_range.mpr (show x < 2*N+1 by omega))
  have ha' := (abs_le.mp (ha x (by omega))).2
  rw [profile δ hx] at ha'
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exfalso
  linarith only [hv,hsub,neg_le_abs (S b N x),ha',he,mul_le_mul_of_nonneg_left hc hp.le,
    show 0 < δ*(m:ℝ)^2 by positivity]

end Locate

theorem locate {m N t : ℕ} {δ E : ℝ} {b : Seq}
    (hm : 1000 ≤ m) (hf : 5 ∣ m) (hn : 3*m ≤ N)
    (hp : 0 < δ) (hd : δ ≤ 1/1000) (he : E ≤ δ*(m:ℝ)^2/100)
    (ha : ∀ x ≤ 2*N, |S b N x - S (shape m δ) (3*m) x| ≤ E)
    (ht : t ≤ 2*N) (ht' : |S b N t| = P b N) :
    11*m ≤ 5*t ∧ 5*t ≤ 13*m ∧ S b N t ≤ 0 :=
  Locate.transfer hm hf hn hp hd he ha ht ht'

end TH
end

-- Round cumulative counts to obtain a set of the required cardinality.
-- The reflected windows control the error of the centered correlations.
noncomputable section
namespace TH
open Finset
open scoped Classical
namespace QRound

def hit (q : ℝ) (U : Finset ℕ) (i : ℕ) : ℝ := if i ∈ U then q else 0

theorem z_hit (q : ℝ) (U : Finset ℕ) (i : ℕ) : z q U i = hit q U i - 1 := by
  by_cases hi : i ∈ U <;> simp [hit,z,hi]

theorem prefix_z (q : ℝ) (U : Finset ℕ) (x : ℕ) :
    F (z q U) x = F (hit q U) x - x := by
  simp [F,z_hit,sum_sub_distrib,Nat.card_Icc]

theorem fp_succ (f : Seq) (x : ℕ) : F f (x+1) = F f x + f (x+1) := by
  simpa [Nat.add_comm 1 x] using qF_split f 1 x

theorem hit_mass (q : ℝ) {U : Finset ℕ} {M : ℕ} (hu : U ⊆ Icc 1 M) :
    F (hit q U) M = (U.card : ℝ)*q := by
  have e : (Icc 1 M).filter (fun i => i ∈ U) = U := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
  unfold F hit
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]

theorem construct {M q N : ℕ} {f : Seq} (hq : 0 < (q : ℝ))
    (hf : ∀ i ∈ Icc 1 M, 0 ≤ f i ∧ f i ≤ q) (ht : F f M = N) (hd : q ∣ N) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 M ∧ q*U.card=N ∧
      ∀ x ≤ M, |F (hit q U) x - F f x| ≤ (q : ℝ) := by
  let r (x : ℕ) := ⌊F f x / (q : ℝ)⌋₊
  have hfl (x : ℕ) (hx : x ≤ M) :
      (r x : ℝ)*q ≤ F f x ∧ F f x < ((r x : ℝ)+1)*q := by
    have hfx : 0 ≤ F f x := by
      apply sum_nonneg
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact (hf i (mem_Icc.mpr ⟨h1,h2.trans hx⟩)).1
    exact ⟨(le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hfx hq.le)),
      (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)⟩
  let U := (Icc 1 M).filter fun i => r (i-1) < r i
  have hu : U ⊆ Icc 1 M := filter_subset _ _
  have eq (x : ℕ) (hx : x ≤ M) : F (hit q U) x = (r x : ℝ)*q := by
    induction x with
    | zero => simp [r,qF_zero]
    | succ x ih =>
      have hx' : x ≤ M := by omega
      have hmem : x+1 ∈ Icc 1 M := mem_Icc.mpr ⟨Nat.succ_pos _,hx⟩
      obtain ⟨ha,hb⟩ := hfl x hx'
      obtain ⟨hc,he⟩ := hfl (x+1) hx
      obtain ⟨hy,hz⟩ := hf _ hmem
      have hlow : r x ≤ r (x+1) := by
        by_contra! h
        have hl : (r (x+1) : ℝ) + 1 ≤ r x := by exact_mod_cast Nat.succ_le_of_lt h
        linarith only [mul_le_mul_of_nonneg_right hl hq.le,ha,he,hy,fp_succ f x]
      have hhigh : r (x+1) ≤ r x + 1 := by
        by_contra! h
        have hl : (r x : ℝ) + 1 + 1 ≤ r (x+1) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith only [mul_le_mul_of_nonneg_right hl hq.le,hb,hc,hz,fp_succ f x]
      have hm : x+1 ∈ U ↔ r x < r (x+1) := by
        simp only [U,mem_filter,hmem,Nat.add_sub_cancel,true_and]
      rw [fp_succ,ih hx',hit]
      by_cases h : r x < r (x+1)
      · rw [ite_eq_left (hm.mpr h),show r (x+1) = r x + 1 by omega,Nat.cast_add,Nat.cast_one]
        ring
      · rw [ite_eq_right (mt hm.mp h),show r (x+1) = r x by omega,add_zero]
  refine ⟨U,hu,?_,?_⟩
  · obtain ⟨w,hw⟩ := hd
    have hdiv : F f M / (q : ℝ) = (w : ℝ) := by
      rw [ht,hw,Nat.cast_mul,mul_div_cancel_left₀ _ hq.ne']
    have hwm : r M = w := by simp [r,hdiv]
    have hem := eq M le_rfl
    rw [hit_mass _ hu,hwm,mul_comm,mul_comm (w : ℝ)] at hem
    rw [hw]
    exact_mod_cast hem
  · intro x hx
    obtain ⟨ha,hb⟩ := hfl x hx
    rw [eq x hx,abs_le]
    constructor <;> linarith

theorem shifted_prefix {k : ℕ} {f g : Seq}
    (h0 : ∀ i ≤ k, g i = 0) (h1 : ∀ i, g (i+k) = f i) (t : ℕ) :
    F g t = F f (t-k) := by
  have hz (x : ℕ) (hx : x ≤ k) : F g x = 0 :=
    sum_eq_zero fun i hi => h0 i ((mem_Icc.mp hi).2.trans hx)
  by_cases h : k ≤ t
  · conv_lhs => rw [← Nat.add_sub_of_le h]
    rw [qF_split,hz k le_rfl,zero_add]
    exact sum_congr rfl fun i _ => h1 i
  · rw [hz t (by omega),Nat.sub_eq_zero_of_le (by omega : t ≤ k),qF_zero]

theorem trim {a b : ℕ} {f : Seq} (hle : a ≤ b) (hf : ∀ i, a < i → f i = 0) :
    F f b = F f a := by
  symm
  apply sum_subset
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨h1,h2.trans hle⟩
  · intro i hi hj
    simp only [mem_Icc] at hi hj
    exact hf i (by omega)

theorem hit_shift (q : ℝ) (U : Finset ℕ) (i k : ℕ) :
    hit q (shift k U) (i+k) = hit q U i := by simp [hit,shift]

theorem hit_zero {M : ℕ} {U : Finset ℕ} (hu : U ⊆ Icc 1 M)
    (q : ℝ) (k i : ℕ) (hi : i ≤ k) : hit q (shift k U) i = 0 := by
  unfold hit
  apply ite_eq_right
  intro h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  have := mem_Icc.mp (hu hx)
  omega

theorem cap {M : ℕ} {U : Finset ℕ} (hu : U ⊆ Icc 1 M)
    (q : ℝ) (x : ℕ) : F (hit q U) x = F (hit q U) (min M x) := by
  by_cases h : x ≤ M
  · rw [min_eq_right h]
  rw [min_eq_left (by omega : M ≤ x)]
  refine trim (by omega) fun i hi => ?_
  unfold hit
  exact ite_eq_right fun hmem => (not_lt_of_ge (mem_Icc.mp (hu hmem)).2) hi

theorem raw {M N k : ℕ} {U : Finset ℕ} (hu : U ⊆ Icc 1 M)
    (hn : N = M + k) (q : ℝ) (j : ℕ) :
    C (hit q U) N j = C (hit q (shift k U)) N j := by
  let f : Seq := fun i => hit q U i * hit q U (i+j)
  let g : Seq := fun i => hit q (shift k U) i * hit q (shift k U) (i+j)
  change F f (N-j) = F g (N-j)
  have h0 (i : ℕ) (hi : i ≤ k) : g i = 0 := by
    simp only [g,hit_zero hu q k i hi,zero_mul]
  have h1 (i : ℕ) : g (i+k) = f i := by
    simp only [g,f,show i+k+j=i+j+k by omega,hit_shift]
  rw [shifted_prefix h0 h1]
  refine trim (Nat.sub_le _ _) fun i hi => ?_
  have hmem : i+j ∉ U := by
    intro h
    have := mem_Icc.mp (hu h)
    omega
  simp [f,hit,hmem]

theorem expandC {N j : ℕ} (hj : j ≤ N) (q : ℝ) (U : Finset ℕ) :
    C (z q U) N j = C (hit q U) N j - F (hit q U) (N-j) -
      (F (hit q U) N - F (hit q U) j) + ((N-j : ℕ) : ℝ) := by
  have he := qF_split (hit q U) (N-j) j
  rw [Nat.add_sub_of_le hj] at he
  rw [he,add_sub_cancel_left]
  calc
    _ = ∑ i ∈ Icc 1 (N-j), (hit q U i * hit q U (i+j) - hit q U i -
          hit q U (i+j) + 1) := by
      apply sum_congr rfl
      intro i _
      rw [z_hit,z_hit]
      ring
    _ = _ := by simp [sum_add_distrib,sum_sub_distrib,C,F,Nat.card_Icc]

theorem diff {M N k : ℕ} {U : Finset ℕ} (hu : U ⊆ Icc 1 M)
    (hn : N = M + k) (q : ℝ) (j : ℕ) (hj : j < N) :
    C (z q U) N j - C (z q (shift k U)) N j =
    (F (hit q U) (min M j) - F (hit q U) (min M (j-k))) -
    (F (hit q U) (min M (N-j)) - F (hit q U) (min M (N-j-k))) := by
  have sh (x : ℕ) : F (hit q (shift k U)) x = F (hit q U) (x-k) :=
    shifted_prefix (hit_zero hu q k) (fun i => hit_shift q U i k) x
  rw [expandC hj.le,expandC hj.le,raw hu hn,sh,sh,sh,cap hu q N,
    show min M N = N-k by omega,cap hu q (N-j),cap hu q (N-j-k),cap hu q j,cap hu q (j-k)]
  ring

theorem window (f : Seq) {a b : ℕ} (hab : a ≤ b) :
    F f b - F f a = ∑ i ∈ Ioc a b, f i := by
  have he : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [disjoint_left]
    intro i hi hj
    exact (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
  rw [F,F,he,sum_union hd,add_sub_cancel_left]

theorem reflect_window (f : Seq) {M a b : ℕ} (hb : b ≤ M) :
    (∑ i ∈ Ioc a b, f (M+1-i)) = ∑ i ∈ Ioc (M-b) (M-a), f i := by
  apply sum_bij (fun i _ => M+1-i)
  · intro i hi
    have := mem_Ioc.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro i hi j hj h
    have hi' := mem_Ioc.mp hi
    have hj' := mem_Ioc.mp hj
    omega
  · intro i hi
    have := mem_Ioc.mp hi
    exact ⟨M+1-i,mem_Ioc.mpr (by omega),by omega⟩
  · intro i _
    rfl

theorem compare_windows {f : Seq} {b a k M : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ i ∈ Icc 1 M, |f i - f (M+1-i)| ≤ d)
    (ha : a ≤ b) (hb : b ≤ M) (hk : b-a ≤ k) :
    |(F f b - F f a) - (F f (M-a) - F f (M-b))| ≤ (k : ℝ)*d := by
  rw [window f ha,window f (by omega : M-b ≤ M-a),← reflect_window f hb,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Ioc a b, |f i - f (M+1-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ioc a b, d := by
      refine sum_le_sum fun i hi => hs i (mem_Icc.mpr ?_)
      have := mem_Ioc.mp hi
      omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd

theorem close {M N k : ℕ} {U : Finset ℕ} {q d : ℝ} {f : Seq}
    (hu : U ⊆ Icc 1 M) (hn : N = M + k)
    (hfl : ∀ x ≤ M, |F (hit q U) x - F f x| ≤ q)
    (hd : 0 ≤ d) (hs : ∀ i ∈ Icc 1 M, |f i - f (M+1-i)| ≤ d)
    (j : ℕ) (hj : j < N) :
    |C (z q U) N j - C (z q (shift k U)) N j| ≤ (k:ℝ)*d + 4*q := by
  rw [diff hu hn q j hj,
    show min M (N-j) = M-min M (j-k) by omega,
    show min M (N-j-k) = M-min M j by omega]
  have hcomp := compare_windows (k := k) (a := min M (j-k)) (b := min M j)
    hd hs (by omega) (by omega) (by omega)
  have ha := abs_le.mp (hfl (min M (j-k)) (min_le_left _ _))
  have hb := abs_le.mp (hfl (min M j) (min_le_left _ _))
  have hc := abs_le.mp (hfl (M-min M j) (Nat.sub_le _ _))
  have he := abs_le.mp (hfl (M-min M (j-k)) (Nat.sub_le _ _))
  rw [abs_le] at hcomp ⊢
  constructor <;> linarith only [ha,hb,hc,he,hcomp]

theorem shape_close {m : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (β : ℝ) (i : ℕ)
    (hi : i ∈ Icc 1 (3*m)) :
    |(1+β+shape m δ i) - (1+β+shape m δ (3*m+1-i))| ≤ 2*δ := by
  have := mem_Icc.mp hi
  unfold shape
  split_ifs <;> first | omega | rw [abs_le]; constructor <;> linarith only [hd]

theorem numeric {q k : ℕ} {δ : ℝ} (hq : (1000:ℝ) ≤ q)
    (hk : k = q^3) (hd : δ = 1/(16*(q:ℝ))) :
    (k:ℝ)*(2*δ)+4*q ≤ (q:ℝ)^2 := by
  have hq' : 0 < (q:ℝ) := by linarith
  have e : (k:ℝ)*(2*δ) = (q:ℝ)^2/8 := by
    rw [hd,hk,Nat.cast_pow]
    field_simp
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hq hq'.le]

end QRound

open QRound in
theorem rounded {m q k N : ℕ} {δ : ℝ} (hq : 1000 ≤ q) (hk : k = q^3)
    (hm : k ≤ m) (hn : N = 3*m+k) (hqN : q ∣ N) (hd : δ = 1/(16*(q:ℝ))) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 (3*m) ∧ q*U.card=N ∧
    (∀ x ≤ 3*m, |F (z q U) x - F (shape m δ) x| ≤ (k:ℝ)+q) ∧
    ∀ j < N, |C (z q U) N j - C (z q (shift k U)) N j| ≤ (q:ℝ)^2 := by
  have hqr : (1000:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by linarith
  have hkp : 0 < k := by
    have h : 0 < q := by omega
    rw [hk]
    positivity
  have hmp : 0 < ((3*m : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 3*m)
  have hdp : 0 ≤ δ := by rw [hd]; positivity
  have hdu : δ ≤ 1/4 := by
    rw [hd,div_le_iff₀ (by positivity : 0 < 16*(q:ℝ))]
    linarith
  let β := (k:ℝ) / ((3*m : ℕ):ℝ)
  have hp : 0 ≤ β := by unfold β; positivity
  have hu : β ≤ 1 := by
    unfold β
    rw [div_le_iff₀ hmp,one_mul]
    exact_mod_cast (by omega : k ≤ 3*m)
  have hb : ((3*m : ℕ):ℝ)*β = k := by
    unfold β
    rw [mul_div_cancel₀ _ hmp.ne']
  let f : Seq := fun i => 1 + β + shape m δ i
  have hf (i : ℕ) (_hi : i ∈ Icc 1 (3*m)) : 0 ≤ f i ∧ f i ≤ q := by
    unfold f shape
    split_ifs <;> constructor <;> linarith only [hp,hu,hdp,hdu,hqr]
  have pe (x : ℕ) : F f x = (x:ℝ)*(1+β) + F (shape m δ) x := by
    simp [F,f,sum_add_distrib,Nat.card_Icc,mul_add]
  have ht : F f (3*m) = N := by
    rw [pe,F,Locate.shape_bal,hn,Nat.cast_add,mul_add,mul_one,hb,add_zero]
  obtain ⟨U,hU,hc,hfl⟩ := construct hqp hf ht hqN
  refine ⟨U,hU,hc,?_,?_⟩
  · intro x hx
    have hemp := abs_le.mp (hfl x hx)
    rw [pe] at hemp
    have hxb : (x:ℝ)*β ≤ k := (mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hp).trans hb.le
    have hxb' : 0 ≤ (x:ℝ)*β := by positivity
    rw [prefix_z,abs_le]
    constructor <;> linarith only [hemp,hxb,hxb']
  · intro j hj
    exact (QRound.close hU hn hfl (by positivity : 0 ≤ 2*δ) (shape_close hdp β) j hj).trans
      (numeric hqr hk hd)

end TH
end

-- At a maximizing cutoff the change of triangular sum has a fixed sign.
-- We use the exact translation formula here, avoiding a loss from rounding.
noncomputable section
namespace TH
open Finset
open scoped Classical
variable {m k q N t : ℕ} {δ : ℝ} {U : Finset ℕ}

theorem qshape_amp (m i : ℕ) (hp : 0 < δ) (hd : δ ≤ 1/1000) :
    |shape m δ i| ≤ 1 := by
  unfold shape
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem qshape_span {x y : ℕ} (hp : 0 < δ) (hd : δ ≤ 1/1000) (h₁ : x ≤ y) (h₂ : y ≤ x+k) :
    |F (shape m δ) x - F (shape m δ) y| ≤ (k:ℝ) := by
  have he := qF_split (shape m δ) (y-x) x
  rw [Nat.add_sub_of_le h₁] at he
  rw [he,sub_add_cancel_left,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 (y-x), (1:ℝ) := sum_le_sum fun i _ => qshape_amp _ _ hp hd
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]
      exact_mod_cast (show y-x ≤ k by omega)

theorem qshift_error (hu : U ⊆ Icc 1 (3*m)) (hn : N = 3*m+k) (hqk : q ≤ k)
    (hp : 0 < δ) (hd : δ ≤ 1/1000)
    (ha : ∀ x ≤ 3*m, |F (z q U) x - F (shape m δ) x| ≤ (k:ℝ)+q) (x : ℕ) :
    |F (z q (shift k U)) (min N x) - F (shape m δ) (min (3*m) x)| ≤ 4*(k:ℝ) := by
  rw [shifted_F hu]
  let t := min N x - k
  have h₁ := ha t (by unfold t; omega)
  have h₂ := qshape_span (m:=m) (k:=k) (x:=t) (y:=min (3*m) x) hp hd
    (by unfold t; omega) (by unfold t; omega)
  have h₃ : ((min (min N x) k:ℕ):ℝ) ≤ k := by exact_mod_cast min_le_right (min N x) k
  have h₄ : (q:ℝ) ≤ k := by exact_mod_cast hqk
  have h₅ := Nat.cast_nonneg (α:=ℝ) (min (min N x) k)
  rw [abs_le] at h₁ h₂ ⊢
  unfold t at h₁ h₂
  constructor <;> linarith

theorem qmodel_error (hu : U ⊆ Icc 1 (3*m)) (hn : N = 3*m+k)
    (hq : 1 ≤ q) (hqk : q ≤ k) (hp : 0 < δ) (hd : δ ≤ 1/1000)
    (ha : ∀ x ≤ 3*m, |F (z q U) x - F (shape m δ) x| ≤ (k:ℝ)+q) (t : ℕ) :
    |S (z q (shift k U)) N t - S (shape m δ) (3*m) t| ≤ 8*(N:ℝ)*q*k := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx (i : ℕ) (_hi : i ∈ Icc 1 N) : |z q (shift k U) i| ≤ q := by
    unfold z
    split <;> rw [abs_le] <;> constructor <;> linarith
  exact (S_approx t (by omega) (by positivity) (Nat.cast_nonneg q) hx
    (fun _ _ => (qshape_amp _ _ hp hd).trans hq') (qshift_error hu hn hqk hp hd ha)).trans_eq
      (by ring)

theorem qmodel_near {x : ℕ} (hp : 0 < δ) (hd : δ ≤ 1/1000)
    (hx : 2*m ≤ x) (hx' : 5*x ≤ 13*m) :
    F (shape m δ) x ≤ -(2:ℝ)*m/25 := by
  rw [F,Locate.shape_sum δ (by omega : x ≤ 3*m)]
  have h₁ : (m:ℝ) ≤ x := by exact_mod_cast (show m ≤ x by omega)
  have h₂ : 5*(x:ℝ) ≤ 13*m := by exact_mod_cast hx'
  rw [Nat.cast_sub (by omega : m ≤ x),Nat.cast_sub hx,Nat.cast_mul,Nat.cast_ofNat]
  have h₃ : 0 ≤ (1/4 - δ - 1/5) := by linarith
  linarith [mul_nonneg h₃ (show 0 ≤ 3*(m:ℝ)-x by linarith)]

theorem qnear_drop (hu : U ⊆ Icc 1 (3*m)) (hn : N = 3*m+k)
    (hqk : q ≤ k) (hm : 100*k ≤ m) (hp : 0 < δ) (hd : δ ≤ 1/1000)
    (ha : ∀ x ≤ 3*m, |F (z q U) x - F (shape m δ) x| ≤ (k:ℝ)+q)
    (h₁ : 11*m ≤ 5*t) (h₂ : 5*t ≤ 13*m) :
    S (z q U) N (t-2*k) + (k:ℝ)*m/10 ≤ S (z q (shift k U)) N t := by
  have h₃ : 100*(k:ℝ) ≤ m := by exact_mod_cast hm
  have h₄ : (q:ℝ) ≤ k := by exact_mod_cast hqk
  have hc : (∑ i ∈ Icc 1 k, F (z q U) (t-k-i)) ≤ -(k:ℝ)*m/20 := by
    calc
      _ ≤ ∑ _i ∈ Icc 1 k, -(m:ℝ)/20 := by
        apply sum_le_sum
        intro i hi
        have hv := (mem_Icc.mp hi).2
        have h₅ := (abs_le.mp (ha (t-k-i) (by omega))).2
        have h₆ := qmodel_near hp hd (by omega : 2*m ≤ t-k-i) (by omega)
        linarith
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]; ring
  rw [shifted_S hu _ hn (by omega) (by omega)]
  linarith [sq_nonneg (k:ℝ)]

end TH
end

-- The allowed lengths easily absorb all polynomial errors.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem qsize_lower {q : ℕ} (hq : 10000000 ≤ q) : 400000000 * q^5 ≤ size q := by
  have hq' : (10000000:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have he : Real.exp (q:ℝ) ≤ (size q:ℝ) := by
    rw [size,Nat.cast_mul,← div_le_iff₀' hp]
    exact Nat.le_ceil _
  have h₁ := Real.pow_div_factorial_le_exp (q:ℝ) hp.le 7
  rw [show (Nat.factorial 7:ℝ)=5040 by norm_num [Nat.factorial]] at h₁
  have h₂ : 2016000000000 ≤ (q:ℝ)^2 := by nlinarith
  have hu : 400000000 * (q:ℝ)^5 ≤ (q:ℝ)^7/5040 := by
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (q:ℝ)^5 by positivity)]
  exact_mod_cast hu.trans (h₁.trans he)

theorem qsize_parts {q : ℕ} (hq : 10000000 ≤ q) (hf : 15 ∣ q) :
    ∃ m : ℕ, 1000 ≤ m ∧ 5 ∣ m ∧ size q = 3*m+q^3 ∧
    100*q^3 ≤ m ∧ 100000000*q^2*q^3 ≤ m := by
  have hn := qsize_lower hq
  have hq3 : q ≤ q^3 := Nat.le_self_pow (by decide) _
  have hq5 := Nat.pow_le_pow_right (show 0 < q by omega) (by decide : 3 ≤ 5)
  have hd : 15 ∣ size q - q^3 :=
    Nat.dvd_sub (dvd_mul_of_dvd_left hf _) (hf.trans (dvd_pow_self _ (by decide : 3 ≠ 0)))
  obtain ⟨d,hd⟩ := hd
  refine ⟨5*d,by omega,dvd_mul_right _ _,by omega,by omega,?_⟩
  rw [mul_assoc,← pow_add]
  norm_num
  omega

theorem qerror_small {q m k N : ℕ} {δ : ℝ} (hq : 1 ≤ q) (hn : N = 3*m+k)
    (hk : k ≤ m) (hm : 100000000*q^2*k ≤ m) (hd : δ = 1/(16*(q:ℝ))) :
    8*(N:ℝ)*q*k ≤ δ*(m:ℝ)^2/100 := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hq
  have hl : (N:ℝ) ≤ 4*m := by exact_mod_cast (show N ≤ 4*m by omega)
  have hu : 100000000*(q:ℝ)^2*k ≤ m := by exact_mod_cast hm
  calc
    _ ≤ 8*(4*(m:ℝ))*q*k := by gcongr
    _ ≤ _ := by
      rw [hd]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) m),
        (show (0:ℝ) ≤ (m:ℝ)*(q:ℝ)^2*k by positivity), hu, (show 0 ≤ (q:ℝ)^2*k by positivity)]

theorem qgap_large {K : ℝ} (hp : 0 < K) {m N q : ℕ} (hq : 0 < q)
    (hK : 40*K < (q:ℝ)) (hn : N = 3*m+q^3) (hk : q^3 ≤ m) :
    K*N*(q:ℝ)^2 < ((q^3:ℕ):ℝ)*m/10 := by
  have hl : (N:ℝ) ≤ 4*m := by exact_mod_cast (show N ≤ 4*m by omega)
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hk
  rw [Nat.cast_pow]
  calc
    _ ≤ K*(4*(m:ℝ))*(q:ℝ)^2 := by gcongr
    _ < _ := by
      linarith only [mul_lt_mul_of_pos_right hK (show 0 < (m:ℝ)*(q:ℝ)^2 by positivity)]

end TH
end

-- The peak difference grows at least as N times the cube of q.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem refute : ¬ (∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 3 ≤ q →
    let N := size q
    ∀ U V : Finset ℕ, U ⊆ Icc 1 N → V ⊆ Icc 1 N →
    q*U.card = N → q*V.card = N →
    (∀ k < N, |C (z q U) N k - C (z q V) N k| ≤ (q:ℝ)^2) →
    |P (z q U) N - P (z q V) N| ≤ K*N*(q:ℝ)^2) := by
  rintro ⟨K,hK,hh⟩
  obtain ⟨p,hp⟩ := exists_nat_gt (max 10000000 (40*K))
  obtain ⟨p1,p2⟩ := max_lt_iff.mp hp
  obtain ⟨q,hq0⟩ : ∃ q : ℕ, q = 15*p := ⟨_,rfl⟩
  have hp1 : 10000000 ≤ p := by exact_mod_cast p1.le
  have hq : 10000000 ≤ q := by omega
  have hK' : 40*K < (q:ℝ) := p2.trans_le (by exact_mod_cast (show p ≤ q by omega))
  obtain ⟨m,hm,hfive,hn,hlarge,hhuge⟩ := qsize_parts hq
    (show 15 ∣ q by rw [hq0]; exact dvd_mul_right _ _)
  have hk : q ≤ q^3 := Nat.le_self_pow (by decide) _
  let δ := 1/(16*(q:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/1000 := by
    unfold δ
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [show (10000000:ℝ) ≤ q by exact_mod_cast hq]
  obtain ⟨U,hu,huN,hf,hc⟩ := rounded (m:=m) (N:=size q) (k:=q^3) (q:=q) (δ:=δ)
    (by omega) rfl (by omega) hn (dvd_mul_right _ _) rfl
  let V := shift (q^3) U
  obtain ⟨hv,hcV⟩ := shift_facts hu (q^3)
  rw [← hn] at hv
  have hU : U ⊆ Icc 1 (size q) := fun i hi => by
    have := mem_Icc.mp (hu hi)
    exact mem_Icc.mpr (by omega)
  have hpred := hh q (by omega) U V hU hv huN ((congrArg (q*·) hcV).trans huN) hc
  obtain ⟨t,ht,ht'⟩ := exists_mem_eq_sup' (show (range (2*size q+1)).Nonempty by simp)
    (fun t => |S (z q V) (size q) t|)
  have th := mem_range.mp ht
  have hpeak : |S (z q V) (size q) t| = P (z q V) (size q) := ht'.symm
  have he := qerror_small (by omega : 1 ≤ q) hn (by omega) hhuge (δ:=δ) rfl
  obtain ⟨hl,hu',hs⟩ := locate hm hfive (by omega : 3*m ≤ size q) hδ hd he
    (fun x _ => qmodel_error hu hn (by omega : 1 ≤ q) hk hδ hd hf x) (by omega) hpeak
  have hdrop := qnear_drop hu hn hk hlarge hδ hd hf hl hu'
  have hb : |S (z q U) (size q) (t-2*q^3)| ≤ P (z q U) (size q) :=
    le_sup' (fun y => |S (z q U) (size q) y|) (mem_range.mpr (by omega))
  have hgap := qgap_large hK (by omega : 0 < q) hK' hn (by omega)
  rw [abs_of_nonpos hs] at hpeak
  unfold V at hpeak hpred
  linarith only [hdrop,hpeak,(neg_le_abs _).trans hb,(le_abs_self _).trans hpred,hgap]

end TH
end

theorem Conjectures.Cuts.Refute7c648afd277859cd9a3f35a4 : ¬ (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let z := fun (q : ℝ) (U : Finset ℕ) (i : ℕ) => if i ∈ U then q-1 else -1
let size := fun q : ℕ => q * ⌈Real.exp q / q⌉₊
∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 3 ≤ q →
let N := size q
∀ U V : Finset ℕ, U ⊆ Finset.Icc 1 N → V ⊆ Finset.Icc 1 N →
q*U.card = N → q*V.card = N →
(∀ k < N, |C (z q U) N k - C (z q V) N k| ≤ (q:ℝ)^2) →
|P (z q U) N - P (z q V) N| ≤ K*N*(q:ℝ)^2) := by
  exact TH.refute
