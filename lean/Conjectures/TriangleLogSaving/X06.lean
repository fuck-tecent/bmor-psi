import Mathlib
import Conjectures.TriangleLogSaving.W01

/- X06. Two disjoint families of swaps. The short-window estimate comes
   from W01. The prime supply uses only the ordinary prime number theorem
   and an elementary second-moment argument on possible offsets. -/

-- Move
section
open Finset
namespace BuyiMove
noncomputable section

def tri (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), u i * v j

def kernel (N i j : ℕ) : ℝ := if i+j ≤ N then 1 else 0

theorem squareForm (N : ℕ) (u v : ℕ → ℝ) :
    tri N u v = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, u i * v j * kernel N i j := by
  unfold tri
  refine sum_congr rfl fun i hi => ?_
  have he : (Icc 1 N).filter (fun j => i+j ≤ N) = Icc 1 (N-i) := by
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  simp only [kernel, mul_ite, mul_one, mul_zero, ← sum_filter, he]

theorem symm (N : ℕ) (u v : ℕ → ℝ) : tri N u v = tri N v u := by
  rw [squareForm,squareForm N v u,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (u j) (v i)]
  simp only [kernel,add_comm j i]

theorem mixed (N : ℕ) (a u v : ℕ → ℝ) :
    tri N (a+u+v) (a+u+v) - tri N (a+u) (a+u) -
      tri N (a+v) (a+v) + tri N a a = 2*tri N u v := by
  have h : 2*tri N u v = tri N u v + tri N v u := by rw [symm N v u, two_mul]
  rw [h]
  unfold tri
  simp only [← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def move (P : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ p ∈ P, ((if i=p+d then w p else 0) - (if i=p then w p else 0))

theorem moveSum (P : Finset ℕ) (d N : ℕ) (w f : ℕ → ℝ)
    (hp : ∀ p ∈ P, 1 ≤ p ∧ p+d ≤ N) :
    (∑ i ∈ Icc 1 N, move P d w i * f i) =
    ∑ p ∈ P, w p * (f (p+d)-f p) := by
  unfold move
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p h => ?_
  obtain ⟨ha,hb⟩ := hp p h
  have h1 : p ∈ Icc 1 N := mem_Icc.mpr ⟨ha,by omega⟩
  have h2 : p+d ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,hb⟩
  simp [sub_mul,ite_mul,sum_sub_distrib,h1,h2,mul_sub]

def diff (N d p q : ℕ) : ℝ :=
  kernel N (p+d) (q+d) - kernel N (p+d) q -
  (kernel N p (q+d) - kernel N p q)

theorem cross (P Q : Finset ℕ) (d N : ℕ) (w : ℕ → ℝ)
    (hp : ∀ p ∈ P, 1 ≤ p ∧ p+d ≤ N)
    (hq : ∀ q ∈ Q, 1 ≤ q ∧ q+d ≤ N) :
    tri N (move P d w) (move Q d w) =
      ∑ p ∈ P, ∑ q ∈ Q, w p * (w q * diff N d p q) := by
  rw [squareForm]
  let f := fun i => ∑ j ∈ Icc 1 N, move Q d w j * kernel N i j
  have e : ∀ i, f i = ∑ q ∈ Q, w q * (kernel N i (q+d) - kernel N i q) :=
    fun i => moveSum Q d N w (kernel N i) hq
  have he : (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, move P d w i * move Q d w j * kernel N i j) =
      ∑ i ∈ Icc 1 N, move P d w i * f i := by
    simp only [f, mul_sum,mul_assoc]
  rw [he,moveSum P d N w f hp]
  refine sum_congr rfl fun p _ => ?_
  rw [e,e,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun q _ => by unfold diff; ring

theorem stripe (N d p q : ℕ)
    (gap : p+q+d > N ∨ p+q+2*d ≤ N) :
    diff N d p q = (if p+q ≤ N ∧ N < p+q+d then 1 else 0) := by
  unfold diff kernel
  split_ifs <;> first | omega | ring

theorem gain (N : ℕ) (a u v : ℕ → ℝ) (M : ℝ) (h : M ≤ tri N u v) :
    2*M ≤ 3*|tri N (a+u) (a+u) - tri N a a| ∨
    2*M ≤ 3*|tri N (a+v) (a+v) - tri N a a| ∨
    2*M ≤ 3*|tri N (a+u+v) (a+u+v) - tri N a a| := by
  by_contra! bad
  obtain ⟨hu,hv,hw⟩ := bad
  linarith [mixed N a u v, neg_le_abs (tri N (a+u) (a+u) - tri N a a),
    neg_le_abs (tri N (a+v) (a+v) - tri N a a),
    le_abs_self (tri N (a+u+v) (a+u+v) - tri N a a)]
end
end BuyiMove
end

-- Swaps
section
open Finset
namespace BuyiMove
noncomputable section

def slots (P : Finset ℕ) (d N : ℕ) : Prop :=
  ∀ p ∈ P, 1 ≤ p ∧ p+d ≤ N ∧ p+d ∉ P

def flipAt (P : Finset ℕ) (d i : ℕ) : ℕ :=
  if i ∈ P then i+d else if i-d ∈ P then i-d else i

variable {P : Finset ℕ} {d N : ℕ}

theorem before (h : slots P d N) {i : ℕ} (hi : i-d ∈ P) :
    d ≤ i ∧ i ∉ P := by
  have e := h _ hi
  have z : i-d+d = i := by omega
  exact ⟨by omega, fun a => e.2.2 (z.symm ▸ a)⟩

theorem twice (h : slots P d N) (i : ℕ) : flipAt P d (flipAt P d i) = i := by
  by_cases hi : i ∈ P
  · simp [flipAt,hi,(h i hi).2.2]
  by_cases hj : i-d ∈ P
  · have he := before h hj
    rw [show flipAt P d i = i-d by simp [flipAt,hi,hj]]
    simp [flipAt,hj, Nat.sub_add_cancel he.1]
  simp [flipAt,hi,hj]

theorem stay (h : slots P d N) {i : ℕ} (hi : i ∈ Icc 1 N) :
    flipAt P d i ∈ Icc 1 N := by
  simp only [mem_Icc] at hi ⊢
  unfold flipAt
  split
  next h1 => have := h i h1; omega
  split
  next h2 => have := h _ h2; omega
  exact hi

theorem congruent (h : slots P d N) (i m : ℕ) (hm : m ∣ d) :
    flipAt P d i % m = i % m := by
  have same (x : ℕ) : (x+d) % m = x % m := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hm,add_zero,Nat.mod_mod]
  unfold flipAt
  split
  · apply same
  split
  next hj =>
    have z := same (i-d)
    rw [Nat.sub_add_cancel (before h hj).1] at z
    exact z.symm
  rfl

def cnt (f : ℕ → ℝ) (N m r : ℕ) (w : ℝ) :=
  ((Icc 1 N).filter fun i => i % m = r ∧ f i = w).card

theorem counts (h : slots P d N) (a : ℕ → ℝ) (m r : ℕ) (w : ℝ)
    (hm : m ∣ d) : cnt a N m r w = cnt (a ∘ flipAt P d) N m r w := by
  unfold cnt
  refine card_bij (fun i _ => flipAt P d i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨stay h h1, by rwa [congruent h i m hm], by simpa only [Function.comp_apply,twice h] using h3⟩
  · intro i _ j _ e
    have := congrArg (flipAt P d) e
    rwa [twice h, twice h] at this
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
    exact ⟨flipAt P d i,mem_filter.mpr ⟨stay h h1, by rwa [congruent h i m hm],h3⟩, twice h i⟩

def perm (h : slots P d N) : Equiv.Perm (Fin N) :=
  let f : Fin N → Fin N := fun i =>
    ⟨flipAt P d (i.val+1)-1, by
      have z := mem_Icc.mp (stay h (show i.val+1 ∈ Icc 1 N from mem_Icc.mpr ⟨by omega, by omega⟩))
      omega⟩
  have he (i : Fin N) : (f i).val+1 = flipAt P d (i.val+1) := by
    have z := mem_Icc.mp (stay h (show i.val+1 ∈ Icc 1 N from mem_Icc.mpr ⟨by omega, by omega⟩))
    exact Nat.sub_add_cancel z.1
  have h2 : Function.Involutive f := by
    intro i
    apply Fin.ext
    have hh := he (f i)
    rw [he i, twice h] at hh
    omega
  ⟨f, f, h2, h2⟩

theorem near (h : slots P d N) (a : ℕ → ℝ) (i : Fin N) :
    Nat.dist i.val ((perm h) i).val ≤ d ∧
    (a ∘ flipAt P d) (i.val+1) = a (((perm h) i).val+1) := by
  have z := mem_Icc.mp (stay h (show i.val+1 ∈ Icc 1 N from mem_Icc.mpr ⟨by omega, by omega⟩))
  change Nat.dist i.val (flipAt P d (i.val+1)-1) ≤ d ∧
    a (flipAt P d (i.val+1)) = a (flipAt P d (i.val+1)-1+1)
  rw [Nat.sub_add_cancel z.1]
  unfold Nat.dist flipAt
  split_ifs <;> constructor <;> first | rfl | omega

theorem moves (h : slots P d N) (a : ℕ → ℝ) :
    a ∘ flipAt P d = a + move P d (fun p => a p - a (p+d)) := by
  funext i
  have eq (p : ℕ) (hp : p ∈ P) : i=p+d ↔ p=i-d := by
    have := h _ hp
    omega
  have e : (∑ p ∈ P, if i=p+d then a p-a (p+d) else 0) =
      ∑ p ∈ P, if p=i-d then a p-a (p+d) else 0 := by
    exact sum_congr rfl fun p hp => by simp only [eq p hp]
  simp only [Function.comp_apply,Pi.add_apply,move,sum_sub_distrib,e,
    sum_ite_eq,sum_ite_eq']
  by_cases hi : i ∈ P
  · have hj : i-d ∉ P := fun hh => (before h hh).2 hi
    simp [flipAt,hi,hj]
  by_cases hj : i-d ∈ P
  · simp [flipAt,hi,hj,Nat.sub_add_cancel (before h hj).1]
  simp [flipAt,hi,hj]

end
end BuyiMove
end

-- FiniteReduction
section
open Finset
namespace BuyiMove
noncomputable section

theorem subslots {P Q : Finset ℕ} {d N : ℕ} (h : slots Q d N) (hp : P ⊆ Q) :
    slots P d N := by
  intro i hi
  have t := h i (hp hi)
  exact ⟨t.1,t.2.1,fun e => t.2.2 (hp e)⟩

theorem addMove {P Q : Finset ℕ} (h : Disjoint P Q) (d : ℕ) (w : ℕ → ℝ) :
    move (P ∪ Q) d w = move P d w + move Q d w := by
  funext i
  unfold move
  rw [Pi.add_apply,sum_union h]

def crossed (N d : ℕ) (P Q : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ p ∈ P, ∑ q ∈ Q, (a p-a (p+d)) *
    ((a q-a (q+d)) * (if p+q ≤ N ∧ N < p+q+d then 1 else 0))

theorem finiteReduction (N d M R : ℕ) (a : ℕ → ℝ) (P Q : Finset ℕ)
    (Test : (ℕ → ℝ) → Prop) (C : ℝ)
    (hvalid : slots (P ∪ Q) d N) (hd : d ≤ R)
    (hdiv : ∀ k ∈ Icc 1 M, k ∣ d)
    (hdis : Disjoint P Q)
    (hgap : ∀ p ∈ P, ∀ q ∈ Q, p+q+d > N ∨ p+q+2*d ≤ N)
    (mass : 3*C ≤ 2*crossed N d P Q a)
    (hkeep : ∀ T ⊆ P ∪ Q, Test (a ∘ flipAt T d)) :
    ∃ σ : Equiv.Perm (Fin N), ∃ b : ℕ → ℝ,
    (∀ i : Fin N, Nat.dist i.val (σ i).val ≤ R ∧ b (i.val+1) = a ((σ i).val+1)) ∧
    (∀ k ∈ Icc 1 M, ∀ r < k, ∀ w, cnt a N k r w = cnt b N k r w) ∧
    Test b ∧ C ≤ |tri N b b - tri N a a| := by
  let w := fun p => a p - a (p+d)
  have pp : P ⊆ P ∪ Q := subset_union_left
  have pq : Q ⊆ P ∪ Q := subset_union_right
  have hp := subslots hvalid pp
  have hq := subslots hvalid pq
  have he : tri N (move P d w) (move Q d w) = crossed N d P Q a := by
    rw [cross P Q d N w (fun p t => ⟨(hp p t).1,(hp p t).2.1⟩)
      (fun q t => ⟨(hq q t).1,(hq q t).2.1⟩)]
    unfold crossed
    exact sum_congr rfl fun p t => sum_congr rfl fun q u => by
      rw [stripe N d p q (hgap p t q u)]
  have choice :
      ∃ T ⊆ P ∪ Q, C ≤ |tri N (a ∘ flipAt T d) (a ∘ flipAt T d) - tri N a a| := by
    rcases gain N a (move P d w) (move Q d w) (crossed N d P Q a) (le_of_eq he.symm)
      with h | h | h
    · refine ⟨P,pp,?_⟩
      rw [moves hp a]
      unfold w at h
      linarith
    · refine ⟨Q,pq,?_⟩
      rw [moves hq a]
      unfold w at h
      linarith
    · refine ⟨P ∪ Q,by exact Subset.rfl,?_⟩
      rw [moves hvalid a, addMove hdis, ← add_assoc]
      unfold w at h
      linarith
  obtain ⟨T,ht,hlarge⟩ := choice
  have h := subslots hvalid ht
  refine ⟨perm h, a ∘ flipAt T d, fun i => ?_, ?_, hkeep T ht,hlarge⟩
  · exact ⟨le_trans (near h a i).1 hd,(near h a i).2⟩
  · exact fun k hk r _ v => counts h a k r v (hdiv k hk)

end
end BuyiMove
end

-- Task
section
open Finset
namespace BuyiMove
noncomputable section

def energy (B : ℝ) (N : ℕ) (a : ℕ → ℝ) :=
  ∀ h ∈ Finset.Icc 1 N,
    (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
      if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
    B*h*N*(Real.log (2*(N:ℝ)/h))^2

def X06 : Prop :=
  open scoped Classical in
  RiemannHypothesis →
  let E := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
    ∀ h ∈ Finset.Icc 1 N,
    (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
      if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
    B*h*N*(Real.log (2*(N:ℝ)/h))^2
  let S := fun (N : ℕ) (a : ℕ → ℝ) =>
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j
  let a : ℕ → ℝ := fun i => ArithmeticFunction.vonMangoldt i - 1
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ T : ℕ, ∃ N : ℕ, T+16 ≤ N ∧
    let L := Real.log N
    let cnt := fun (f : ℕ → ℝ) (d r : ℕ) (w : ℝ) =>
      ((Finset.Icc 1 N).filter fun i => i % d = r ∧ f i = w).card
    ∃ σ : Equiv.Perm (Fin N), ∃ b : ℕ → ℝ,
      (∀ i : Fin N, Nat.dist i.val (σ i).val ≤ ⌊L^2⌋₊ ∧ b (i.val+1) = a ((σ i).val+1)) ∧
      (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ r < d, ∀ w, cnt a d r w = cnt b d r w) ∧
      E B N b ∧ c*N*L^2 ≤ |S N b-S N a|

def arithmeticInput : Prop :=
  RiemannHypothesis →
  let a : ℕ → ℝ := fun i => ArithmeticFunction.vonMangoldt i - 1
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ T : ℕ, ∃ N : ℕ, T+16 ≤ N ∧
    let L := Real.log N
    ∃ (d : ℕ) (P Q : Finset ℕ), slots (P ∪ Q) d N ∧ d ≤ ⌊L^2⌋₊ ∧
      (∀ k ∈ Icc 1 ⌊Real.log L⌋₊, k ∣ d) ∧ Disjoint P Q ∧
      (∀ p ∈ P, ∀ q ∈ Q, p+q+d > N ∨ p+q+2*d ≤ N) ∧
      3*(c*N*L^2) ≤ 2*crossed N d P Q a ∧
      (∀ T ⊆ P ∪ Q, energy B N (a ∘ flipAt T d))

theorem x06_of_arithmetic (input : arithmeticInput) : X06 := by
  intro rh E S a
  obtain ⟨B,c,hB,hc,h⟩ := input rh
  refine ⟨B,c,hB,hc,fun T => ?_⟩
  obtain ⟨N,hN,k⟩ := h T
  refine ⟨N,hN,?_⟩
  intro L cnt
  dsimp only at k
  obtain ⟨d,P,Q,hv,hd,hdv,hdis,hgap,hm,he⟩ := k
  exact finiteReduction N d ⌊Real.log L⌋₊ ⌊L^2⌋₊ a P Q (energy B N) (c*N*L^2)
    hv hd hdv hdis hgap hm he
end
end BuyiMove
end

-- Energy
section
open Finset
namespace BuyiMove
noncomputable section

def inWin (x h i : ℕ) : ℝ := if i ≤ x ∧ x < i+h then 1 else 0

def win (N : ℕ) (a : ℕ → ℝ) (x h : ℕ) :=
  ∑ i ∈ Icc 1 N, a i * inWin x h i

theorem sign_bound (x d h i : ℕ) (hi : 1 ≤ i) :
    |inWin x h (i+d)-inWin x h i| ≤
      inWin x (min d h) i + inWin (x-max d h) (min d h) i := by
  unfold inWin
  split_ifs <;> first | omega | norm_num

theorem win_change {P : Finset ℕ} {d N : ℕ}
    (hp : slots P d N) (a l : ℕ → ℝ)
    (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ i ∈ P, |a i-a (i+d)| ≤ l i)
    (x h : ℕ) :
    |win N (a ∘ flipAt P d) x h - win N a x h| ≤
      win N l x (min d h) + win N l (x-max d h) (min d h) := by
  rw [moves hp a]
  unfold win
  simp only [Pi.add_apply,add_mul,sum_add_distrib,add_sub_cancel_left]
  rw [moveSum P d N _ (inWin x h) (fun p t => ⟨(hp p t).1,(hp p t).2.1⟩),
    ← sum_add_distrib]
  refine le_trans (abs_sum_le_sum_abs _ P) ?_
  have sub : P ⊆ Icc 1 N := fun i t => mem_Icc.mpr ⟨(hp i t).1,by have := hp i t;omega⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by
    have hn := hl i
    unfold inWin
    split_ifs <;> positivity))
  refine sum_le_sum fun i t => ?_
  rw [abs_mul, ← mul_add]
  exact mul_le_mul (hw i t) (sign_bound x d h i (hp i t).1) (abs_nonneg _) (hl i)

theorem cost {ι : Type} (F : Finset ι) (a b p q : ι → ℝ)
    (h : ∀ i ∈ F, |b i-a i| ≤ p i+q i) :
    (∑ i ∈ F, b i ^ 2) ≤ 3*((∑ i ∈ F, a i ^ 2) +
      (∑ i ∈ F, p i ^ 2) + (∑ i ∈ F, q i ^ 2)) := by
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i t => ?_
  have u := h i t
  have w : (b i-a i)^2 ≤ (p i+q i)^2 := by
    rw [← sq_abs (b i - a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) u 2
  nlinarith [sq_nonneg (p i-q i), sq_nonneg (b i-3*a i)]

theorem whole_window {P : Finset ℕ} {d N : ℕ}
    (hp : slots P d N) (a l : ℕ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ i ∈ P, |a i-a (i+d)| ≤ l i) (F : Finset ℕ) (h : ℕ) :
    (∑ x ∈ F, (win N (a ∘ flipAt P d) x h)^2) ≤
    3*((∑ x ∈ F, win N a x h ^ 2) + (∑ x ∈ F, win N l x (min d h) ^ 2) +
      (∑ x ∈ F, win N l (x-max d h) (min d h) ^ 2)) :=
  cost F _ _ _ _ (fun x _ => win_change hp a l hl hw x h)
end
end BuyiMove
end

-- Windows
section
open Finset
namespace BuyiMove
noncomputable section

theorem window_eq (a : ℕ → ℝ) (N x h : ℕ) :
    (∑ j ∈ range h, if x-j ∈ Icc 1 N then a (x-j) else 0) = win N a x h := by
  unfold win inWin
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_bij (fun j _ => x-j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range, mem_Icc] at *
    omega
  · intro j hj k hk
    simp only [mem_filter, mem_range, mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_filter, mem_Icc] at hi
    refine ⟨x-i, ?_, by omega⟩
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  · intro j hj
    rfl

def allowance (B : ℝ) (N h : ℕ) :=
  B*h*N*(Real.log (2*(N:ℝ)/h))^2

def baseBounds (B : ℝ) (N d : ℕ) (a l : ℕ → ℝ) :=
  ∀ h ∈ Icc 1 N, let F := Icc 1 (N+h)
    (∑ x ∈ F, win N a x h ^ 2) ≤ allowance B N h ∧
    (∑ x ∈ F, win N l x (min d h) ^ 2) ≤ allowance B N h ∧
    (∑ x ∈ F, win N l (x-max d h) (min d h) ^ 2) ≤ allowance B N h

theorem all_energies {P : Finset ℕ} {d N : ℕ} {B : ℝ}
    (hp : slots P d N) (a l : ℕ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ i ∈ P, |a i-a (i+d)| ≤ l i)
    (hb : baseBounds B N d a l) :
    ∀ T ⊆ P, energy (9*B) N (a ∘ flipAt T d) := by
  intro T ht h he
  simp_rw [window_eq]
  apply le_trans (whole_window (subslots hp ht) a l hl
    (fun i hi => hw i (ht hi)) (Icc 1 (N+h)) h)
  obtain ⟨t,u,v⟩ := hb h he
  unfold allowance at t u v
  linarith

def primeInput : Prop :=
  RiemannHypothesis →
  let l : ℕ → ℝ := fun i => ArithmeticFunction.vonMangoldt i
  let a : ℕ → ℝ := fun i => l i - 1
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ T : ℕ, ∃ N : ℕ, T+16 ≤ N ∧
    let L := Real.log N
    ∃ (d : ℕ) (P Q : Finset ℕ), slots (P ∪ Q) d N ∧ d ≤ ⌊L^2⌋₊ ∧
      (∀ k ∈ Icc 1 ⌊Real.log L⌋₊, k ∣ d) ∧ Disjoint P Q ∧
      (∀ p ∈ P, ∀ q ∈ Q, p+q+d > N ∨ p+q+2*d ≤ N) ∧
      3*(c*N*L^2) ≤ 2*crossed N d P Q a ∧
      (∀ i ∈ P ∪ Q, |a i-a (i+d)| ≤ l i) ∧ baseBounds B N d a l

theorem x06_of_primeInput (input : primeInput) : X06 := by
  apply x06_of_arithmetic
  intro rh a
  obtain ⟨B,c,hB,hc,h⟩ := input rh
  refine ⟨9*B,c,by positivity,hc,fun T => ?_⟩
  obtain ⟨N,hN,k⟩ := h T
  refine ⟨N,hN,?_⟩
  intro L
  dsimp only at k
  obtain ⟨d,P,Q,hv,hd,hdv,hdis,hgap,hm,hw,hb⟩ := k
  refine ⟨d,P,Q,hv,hd,hdv,hdis,hgap,hm,?_⟩
  exact all_energies hv a _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg) hw hb
end
end BuyiMove
end

-- MaxEnd
section
open Finset
noncomputable section
namespace BuyiMove

def pref (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Ioc 0 n, a i
def delta (a : ℕ → ℝ) (h x : ℕ) := ∑ i ∈ Ioc (x-h) x, a i

def regularEnd (f : ℕ → ℝ) (T : ℝ) (n : ℕ) : Prop :=
  ∀ j ≤ n, (∑ i ∈ Ico j (n+1), f i) ≤ (↑(n+1-j) : ℝ) * T
open scoped Classical in
def badEnds (f : ℕ → ℝ) (T : ℝ) (n : ℕ) :=
  (range n).filter fun x => ¬ regularEnd f T x

theorem bad_cost (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (T : ℝ) (ht : 0 ≤ T) (n : ℕ) :
    ((badEnds f T n).card : ℝ)*T ≤ ∑ i ∈ range n, f i := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [badEnds]
    | succ n =>
      by_cases h : regularEnd f T n
      · simpa [badEnds,range_add_one,filter_insert,h,add_comm] using
          (le_add_of_le_of_nonneg (ih n (by omega)) (hf n))
      unfold regularEnd at h
      push Not at h
      obtain ⟨j,hj,hbad⟩ := h
      have hs : badEnds f T (n+1) ⊆ badEnds f T j ∪ Ico j (n+1) := by
        intro i hi
        simp only [badEnds,mem_filter,mem_union,mem_range,mem_Ico] at *
        by_cases b : i < j
        · exact Or.inl ⟨b,hi.2⟩
        exact Or.inr ⟨by omega,hi.1⟩
      have hc := (card_le_card hs).trans (card_union_le _ _)
      rw [Nat.card_Ico] at hc
      have ht' : ((badEnds f T (n+1)).card:ℝ) ≤ (badEnds f T j).card + (↑(n+1-j) : ℝ) := by
        exact_mod_cast hc
      apply le_trans (mul_le_mul_of_nonneg_right ht' ht)
      rw [add_mul]
      rw [sum_Ico_eq_sub _ (by omega : j ≤ n+1)] at hbad
      linarith only [ih j (by omega),hbad]

theorem interior_win (a : ℕ → ℝ) {N x : ℕ} (hx : x ≤ N) (h : ℕ) :
    win N a x h = delta a h x := by
  unfold win inWin delta
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_Icc,mem_Ioc]
  omega

theorem edge_win (a : ℕ → ℝ) {N x h : ℕ} (hx : N ≤ x) (hx' : x ≤ N+h) :
    win N a x h = pref a N - pref a (x-h) := by
  unfold win inWin pref
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  have eq : ((Icc 1 N).filter fun i => i ≤ x ∧ x < i+h) = Ioc (x-h) N := by
    ext i
    simp only [mem_filter,mem_Icc,mem_Ioc]
    omega
  rw [eq,eq_sub_iff_add_eq,add_comm]
  exact sum_Ioc_consecutive a (Nat.zero_le (x-h)) (by omega : x-h ≤ N)

theorem prefix_last {f : ℕ → ℝ} {T : ℝ} {n : ℕ} (hg : regularEnd f T n) : f n ≤ T := by
  simpa using hg n le_rfl
end BuyiMove
end
end

-- Edge
section
open Finset
noncomputable section
namespace BuyiMove

def interiorBound (a : ℕ → ℝ) (C : ℝ) :=
  ∀ N : ℕ, 16 ≤ N → ∀ h : ℕ, 1 ≤ h → h ≤ N →
    (∑ x ∈ Ico 1 N, delta a h x ^ 2) ≤ allowance C N h

theorem edge_sq (a : ℕ → ℝ) {N h : ℕ} (hh : 1 ≤ h) (hn : h ≤ N)
    {T : ℝ} (ht : 0 ≤ T) (hg : regularEnd (fun x => pref a x ^ 2) T N) :
    (∑ x ∈ Icc N (N+h), win N a x h ^ 2) ≤ 8 * h * T := by
  have h1 : pref a N ^ 2 ≤ T := prefix_last (f := fun x => pref a x ^ 2) hg
  have h2 := hg (N-h) (by omega)
  rw [show N+1-(N-h) = h+1 by omega] at h2
  have he : (∑ x ∈ Icc N (N+h), pref a (x-h) ^ 2) =
      ∑ x ∈ Ico (N-h) (N+1), pref a x ^ 2 := by
    refine sum_bij' (fun x _ => x-h) (fun i _ => i+h) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intros; simp only [mem_Icc,mem_Ico] at *;omega
  calc
    _ ≤ ∑ x ∈ Icc N (N+h), (2*T+2*pref a (x-h)^2) := by
      apply sum_le_sum
      intro x hx
      rw [edge_win a (mem_Icc.mp hx).1 (mem_Icc.mp hx).2]
      linarith only [h1,sq_nonneg (pref a N + pref a (x-h))]
    _ ≤ 8 * h * T := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,he,Nat.card_Icc,
        show N+h+1-N=h+1 by omega]
      have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
      push_cast at h2 ⊢
      linarith only [h2, mul_le_mul_of_nonneg_right hh' ht]

theorem log_half {r N : ℕ} (hr : 1 ≤ r) (hn : r ≤ N) :
    (1:ℝ)/2 ≤ Real.log (2*(N:ℝ)/r) := by
  have hr' : (0:ℝ) < r := by positivity
  have hn' : (r:ℝ) ≤ N := by exact_mod_cast hn
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ hr').mpr (by linarith)))
  linarith [Real.log_two_gt_d9]

theorem full_sq {a : ℕ → ℝ} {C U : ℝ} (hc : interiorBound a C)
    {N : ℕ} (hn : 16 ≤ N) (hu : 0 ≤ U)
    (hg : regularEnd (fun x => pref a x ^ 2) (U*N) N)
    {h : ℕ} (hh : 1 ≤ h) (ht : h ≤ N) :
    (∑ x ∈ Icc 1 (N+h), win N a x h ^ 2) ≤ allowance (C+32*U) N h := by
  have he : Icc 1 (N+h) = Ico 1 N ∪ Icc N (N+h) := by
    ext i; simp only [mem_union,mem_Icc,mem_Ico]; omega
  have hdis : Disjoint (Ico 1 N) (Icc N (N+h)) := by
    rw [disjoint_left];simp only [mem_Ico,mem_Icc];omega
  rw [he,sum_union hdis]
  have hi := hc N hn h hh ht
  have heq : (∑ x ∈ Ico 1 N, win N a x h ^ 2) = ∑ x ∈ Ico 1 N, delta a h x ^ 2 := by
    exact sum_congr rfl fun i hxi => by rw [interior_win a (mem_Ico.mp hxi).2.le]
  rw [heq]
  apply le_trans (add_le_add hi (edge_sq a hh ht (by positivity) hg))
  have hx := log_half hh ht
  have hlog : (1:ℝ) ≤ 4*(Real.log (2*(N:ℝ)/h))^2 := by nlinarith
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*(h:ℝ)*U*N by positivity)]

theorem end_sparse {a : ℕ → ℝ} {C T : ℝ} (hc : interiorBound a C)
    (ht : 0 ≤ T) {Y : ℕ} (hy : 16 ≤ Y) :
    ((badEnds (fun x => pref a x ^ 2) T Y).card:ℝ)*T ≤ allowance C Y Y := by
  apply le_trans (bad_cost _ (fun _ => sq_nonneg _) T ht Y)
  have he : range Y = insert 0 (Ico 1 Y) := by
    ext i; simp only [mem_range,mem_insert,mem_Ico];omega
  rw [he,sum_insert (by simp)]
  have hz : pref a 0 = 0 := by simp [pref]
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply le_trans _ (hc Y hy Y (by omega) le_rfl)
  exact le_of_eq (sum_congr rfl fun i hi => by
    rw [delta,Nat.sub_eq_zero_of_le (mem_Ico.mp hi).2.le,pref])

theorem reg_mono {N : ℕ} {f : ℕ → ℝ} {A B : ℝ} (h : regularEnd f A N) (le : A ≤ B) :
    regularEnd f B N := by
  intro j hj
  exact le_trans (h j hj) (mul_le_mul_of_nonneg_left le (by positivity))
end BuyiMove
end
end

-- Scale
section
open Finset
noncomputable section
namespace BuyiMove

theorem scale_le {N r h : ℕ} (hr : 1 ≤ r) (ht : r ≤ h) (hn : h ≤ N) :
    (r:ℝ)*(Real.log (2*(N:ℝ)/r))^2 ≤ 34*h*(Real.log (2*(N:ℝ)/h))^2 := by
  have hp : (0:ℝ) < r := by positivity
  have ht' : (r:ℝ) ≤ h := by exact_mod_cast ht
  have hq : (0:ℝ) < h := hp.trans_le ht'
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let x := (h:ℝ)/r
  have hx : 1 ≤ x := (one_le_div hp).mpr ht'
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≤ 2*Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0),Real.log_sqrt hx0.le]
  have hsq : Real.log x ^ 2 ≤ 4*x := by
    simpa [mul_pow,Real.sq_sqrt hx0.le,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (Real.log_nonneg hx) hl 2
  have hh : (r:ℝ)*x=h := by unfold x;field_simp
  have hy := log_half (by omega : 1 ≤ h) hn
  let y := Real.log (2*(N:ℝ)/h)
  have hy' : (1:ℝ) ≤ 4*y^2 := by unfold y;nlinarith
  have he : Real.log (2*(N:ℝ)/r) = y+Real.log x := by
    unfold y
    rw [← Real.log_mul (by positivity) hx0.ne']
    unfold x
    congr 1
    field_simp
  rw [he]
  change (r:ℝ)*(y+Real.log x)^2 ≤ 34*h*y^2
  have h2 : (y+Real.log x)^2 ≤ 34*x*y^2 := by
    nlinarith only [sq_nonneg (y-Real.log x),hsq,mul_le_mul_of_nonneg_left hy' hx0.le,
      mul_le_mul_of_nonneg_right hx (sq_nonneg y)]
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  calc
    _ ≤ (r:ℝ)*(34*x*y^2) := h3
    _ = 34*((r:ℝ)*x)*y^2 := by ring
    _ = _ := by rw [hh]

theorem length_le {N r : ℕ} (hr : 1 ≤ r) (hs : r*r ≤ N)
    (hd : (r:ℝ) ≤ Real.log N ^ 2) :
    (r:ℝ) ≤ 4*(Real.log (2*(N:ℝ)/r))^2 := by
  have hp : (0:ℝ) < r := by positivity
  have hs' : (r:ℝ)*r ≤ N := by exact_mod_cast hs
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (by nlinarith : 1 ≤ N)
  have hn' : (0:ℝ) < N := by linarith
  have hq : (N:ℝ) ≤ (2*(N:ℝ)/r)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs' hn'.le]
  have hl := Real.log_le_log hn' hq
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith [Real.log_nonneg hn]

theorem bound_cost {N r h : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hr : 1 ≤ r) (ht : r ≤ h) (hn : h ≤ N)
    (hs : r*r ≤ N) (hd : (r:ℝ) ≤ Real.log N ^ 2) :
    2*allowance C N r + 2*(2*(N:ℝ))*r^2 ≤ allowance (34*(2*C+16)) N h := by
  have h1 := mul_le_mul_of_nonneg_left (length_le hr hs hd) (show 0 ≤ 4*(N:ℝ)*r by positivity)
  have h2 := mul_le_mul_of_nonneg_left (scale_le hr ht hn) (show 0 ≤ (2*C+16)*(N:ℝ) by positivity)
  unfold allowance
  linarith only [h1,h2]
end BuyiMove
end
end

-- RawWin
section
open Finset
noncomputable section
namespace BuyiMove

theorem slide (f : ℕ → ℝ) (N r m s : ℕ) :
    (∑ x ∈ Icc 1 m, win N f (x-s) r ^ 2) ≤
    ∑ y ∈ Icc 1 (N+r), win N f y r ^ 2 := by
  let S := (Icc 1 m).filter fun x => x-s ∈ Icc 1 (N+r)
  have he : (∑ x ∈ Icc 1 m, win N f (x-s) r ^ 2) = ∑ x ∈ S, win N f (x-s) r ^ 2 := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i hi h
    have hx : i-s ∉ Icc 1 (N+r) := fun a => h (mem_filter.mpr ⟨hi,a⟩)
    rw [mem_Icc] at hx
    have hz : win N f (i-s) r = 0 := by
      refine sum_eq_zero fun j hj => ?_
      unfold inWin
      split
      · have := mem_Icc.mp hj
        omega
      · simp
    rw [hz];norm_num
  rw [he]
  have inj : Set.InjOn (fun x => x-s) S := by
    intro i hi j hj h
    have a := mem_Icc.mp (mem_filter.mp hi).2
    have b := mem_Icc.mp (mem_filter.mp hj).2
    change i-s=j-s at h
    omega
  have sub : S.image (fun x => x-s) ⊆ Icc 1 (N+r) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun x => win N f x r ^ 2)
    sub (fun _ _ _ => sq_nonneg _)
  rw [sum_image inj] at hh
  exact hh

theorem raw_point {l a : ℕ → ℝ} (ha : ∀ i, a i = l i - 1) (N x r : ℕ) :
    win N l x r ^ 2 ≤ 2 * win N a x r ^ 2 + 2*(r:ℝ)^2 := by
  have h : win N l x r = win N a x r + win N (fun _ => 1) x r := by
    unfold win
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [ha];ring
  let w := win N (fun _ => 1) x r
  have hw : 0 ≤ w ∧ w ≤ r := by
    unfold w
    rw [← window_eq]
    constructor
    · apply sum_nonneg;intros;split <;> norm_num
    · apply le_trans (b := ∑ _j ∈ range r, (1:ℝ))
      · apply sum_le_sum;intros;split <;> norm_num
      simp
  rw [h]
  change (win N a x r + w)^2 ≤ _
  linarith only [sq_nonneg (win N a x r-w),pow_le_pow_left₀ hw.1 hw.2 2]

theorem raw_full {l a : ℕ → ℝ} (ha : ∀ i, a i = l i - 1) {C : ℝ} (hc : 0 ≤ C)
    {N r h : ℕ} (hr : 1 ≤ r) (ht : r ≤ h) (hn : h ≤ N)
    (hs : r*r ≤ N) (hd : (r:ℝ) ≤ Real.log N ^ 2)
    (he : (∑ x ∈ Icc 1 (N+r), win N a x r ^ 2) ≤ allowance C N r) :
    (∑ x ∈ Icc 1 (N+r), win N l x r ^ 2) ≤ allowance (34*(2*C+16)) N h := by
  apply le_trans (sum_le_sum fun x _ => raw_point ha N x r)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,Nat.card_Icc,
    show N+r+1-1=N+r by omega]
  apply le_trans _ (bound_cost hc hr ht hn hs hd)
  push_cast
  have hle : (r:ℝ) ≤ N := by exact_mod_cast (ht.trans hn)
  linarith only [he,mul_le_mul_of_nonneg_right hle (sq_nonneg (r:ℝ))]

def finalB (C U : ℝ) := 34*(2*(C+32*U)+16)

theorem build_bounds {a l : ℕ → ℝ} (ha : ∀ i, a i = l i - 1)
    {C U : ℝ} (hc : interiorBound a C) (hp : 0 ≤ C) (hu : 0 ≤ U)
    {N d : ℕ} (hn : 16 ≤ N) (hd : 1 ≤ d) (hs : d*d ≤ N) (hL : d ≤ ⌊Real.log N ^ 2⌋₊)
    (hg : regularEnd (fun x => pref a x ^ 2) (U*N) N) :
    baseBounds (finalB C U) N d a l := by
  intro h hh
  obtain ⟨hh,ht⟩ := mem_Icc.mp hh
  have he := full_sq hc hn hu hg hh ht
  have hr : 1 ≤ min d h := by omega
  have hr' : min d h ≤ h := min_le_right d h
  have hr2 : min d h * min d h ≤ N := (Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)).trans hs
  have hr3 : (↑(min d h):ℝ) ≤ Real.log N ^ 2 :=
    (Nat.le_floor_iff (sq_nonneg _)).mp ((min_le_left _ _).trans hL)
  have hb := raw_full ha (show 0 ≤ C+32*U by positivity) hr hr' ht hr2 hr3
    (full_sq hc hn hu hg hr (hr'.trans ht))
  refine ⟨he.trans ?_, ?_, (slide l N (min d h) (N+h) (max d h)).trans hb⟩
  · unfold allowance finalB
    gcongr
    linarith
  · exact (slide l N (min d h) (N+h) 0).trans hb
end BuyiMove
end
end

-- SelectEnd
section
open Finset
noncomputable section
namespace BuyiMove

theorem choose_regular {a : ℕ → ℝ} {C b U : ℝ} (hc : interiorBound a C)
    (hp : 0 < C) (hu : 0 < U) (hb : C < b*U)
    {S : Finset ℕ} {Y : ℕ} (hy : 16 ≤ Y) (hs : S ⊆ range Y)
    (hm : b*Y ≤ (S.card:ℝ)) :
    ∃ n ∈ S, regularEnd (fun x => pref a x ^ 2) (U*Y) n := by
  classical
  by_contra! h
  have bad : S ⊆ badEnds (fun x => pref a x ^ 2) (U*Y) Y :=
    fun x hx => mem_filter.mpr ⟨hs hx,h x hx⟩
  have hle : b*Y ≤ ((badEnds (fun x => pref a x ^ 2) (U*Y) Y).card:ℝ) :=
    hm.trans (by exact_mod_cast card_le_card bad)
  have hh := (mul_le_mul_of_nonneg_right hle (show 0 ≤ U*Y by positivity)).trans
    (end_sparse hc (by positivity) hy)
  have hy' : (0:ℝ) < Y := by positivity
  unfold allowance at hh
  rw [mul_div_cancel_right₀ _ hy'.ne'] at hh
  have h2 : Real.log 2 ^ 2 ≤ 1 := by
    nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*Y*Y by positivity),
    mul_lt_mul_of_pos_right hb (show 0 < (Y:ℝ)*Y by positivity)]

def vm (i : ℕ) : ℝ := ArithmeticFunction.vonMangoldt i
def centered (i : ℕ) := vm i - 1

def certificate (c : ℝ) (N : ℕ) :=
  let L := Real.log N
  ∃ (d : ℕ) (P Q : Finset ℕ), slots (P ∪ Q) d N ∧ 1 ≤ d ∧ d*d ≤ N ∧
    d ≤ ⌊L^2⌋₊ ∧ (∀ k ∈ Icc 1 ⌊Real.log L⌋₊, k ∣ d) ∧ Disjoint P Q ∧
    (∀ p ∈ P, ∀ q ∈ Q, p+q+d > N ∨ p+q+2*d ≤ N) ∧
    3*(c*N*L^2) ≤ 2*crossed N d P Q centered ∧
    (∀ i ∈ P ∪ Q, |centered i-centered (i+d)| ≤ vm i)

def thick : Prop :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ T : ℕ, ∃ (Y : ℕ) (S : Finset ℕ), 16 ≤ Y ∧
    S ⊆ range Y ∧ b*Y ≤ (S.card:ℝ) ∧
    ∀ n ∈ S, T+16 ≤ n ∧ Y ≤ 4*n ∧ certificate c n

theorem many_certificates {b c U C : ℝ} (hp : 0 < C) (hc : interiorBound centered C)
    (hu : 0 < U) (hb : C < b*U)
    {Y T : ℕ} {S : Finset ℕ} (hy : 16 ≤ Y) (hs : S ⊆ range Y)
    (hm : b*Y ≤ (S.card:ℝ))
    (hf : ∀ n ∈ S, T+16 ≤ n ∧ Y ≤ 4*n ∧ certificate c n) :
    ∃ n : ℕ, T+16 ≤ n ∧ certificate c n ∧
      regularEnd (fun x => pref centered x ^ 2) (4*U*n) n := by
  obtain ⟨n,hn,hgood⟩ := choose_regular hc hp hu hb hy hs hm
  obtain ⟨h1,h2,h3⟩ := hf n hn
  refine ⟨n,h1,h3,reg_mono hgood ?_⟩
  have hy' : (Y:ℝ) ≤ 4*n := by exact_mod_cast h2
  linarith only [mul_le_mul_of_nonneg_left hy' hu.le]
end BuyiMove
end
end

-- Bridge
section
open Finset
noncomputable section
namespace BuyiMove

theorem to_primeInput
    (source : RiemannHypothesis → thick)
    (winInput : RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ interiorBound centered C) :
    primeInput := by
  intro rh l a
  obtain ⟨C,hC,hc⟩ := winInput rh
  obtain ⟨b,c,hb,hc',h⟩ := source rh
  let U := (C+1)/b
  have hu : 0 < U := by unfold U;positivity
  have hu' : C < b*U := by unfold U;rw [mul_div_cancel₀ _ hb.ne'];linarith
  refine ⟨finalB C (4*U), c, by unfold finalB;positivity,hc',fun T => ?_⟩
  obtain ⟨Y,S,hy,hs,hm,hf⟩ := h T
  obtain ⟨n,hn,cert,hg⟩ := many_certificates hC hc hu hu' hy hs hm hf
  refine ⟨n,hn,?_⟩
  unfold certificate at cert
  dsimp only at cert
  obtain ⟨d,P,Q,hv,hd,h2,hL,hk,hdis,hgap,hmass,hw⟩ := cert
  exact ⟨d,P,Q,hv,hL,hk,hdis,hgap,hmass,hw,
    build_bounds (l:=vm) (fun _ => rfl) hc hC.le (by positivity)
      (by omega) hd h2 hL hg⟩
end BuyiMove
end
end

-- PairCount
section
open Finset
noncomputable section
namespace BuyiMove

def weight (d i : ℕ) := centered i - centered (i+d)
def row (Q : Finset ℕ) (d r p n : ℕ) :=
  ∑ q ∈ Q, weight d q * (if p+q ≤ n ∧ n < p+q+r then (1:ℝ) else 0)
def band (P Q : Finset ℕ) (d r n : ℕ) :=
  ∑ p ∈ P, weight d p * row Q d r p n

theorem strip_total {Y r d : ℕ} {P Q : Finset ℕ}
    (ht : ∀ p ∈ P, ∀ q ∈ Q, p+q+r ≤ Y) :
    (∑ n ∈ range Y, band P Q d r n) =
      (∑ p ∈ P, weight d p) * ((∑ q ∈ Q, weight d q) * r) := by
  unfold band row
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum,sum_comm,sum_mul]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [← mul_sum, ← sum_filter]
  have he : ((range Y).filter fun n => p+q ≤ n ∧ n < p+q+r) = Ico (p+q) (p+q+r) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    have := ht p hp q hq
    omega
  rw [he,sum_const,Nat.card_Ico]
  simp

theorem positive_pair {P Q : Finset ℕ} {d r n : ℕ}
    (hp : 0 < band P Q d r n) : ∃ p ∈ P, ∃ q ∈ Q, p+q ≤ n ∧ n < p+q+r := by
  by_contra! h
  have he : band P Q d r n = 0 := by
    refine sum_eq_zero fun p hP => ?_
    have hq : row Q d r p n = 0 := by
      refine sum_eq_zero fun q hQ => ?_
      split
      · have := h p hP q hQ
        omega
      · simp
    rw [hq,mul_zero]
  linarith

theorem strip_le_crossed {P Q : Finset ℕ} {d r n : ℕ} (h : r ≤ d)
    (hw : ∀ i ∈ P ∪ Q, 0 ≤ weight d i) :
    band P Q d r n ≤ crossed n d P Q centered := by
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw p (mem_union_left _ hp))
  refine sum_le_sum fun q hq => ?_
  apply mul_le_mul_of_nonneg_left _ (hw q (mem_union_right _ hq))
  split_ifs <;> first | omega | norm_num

theorem row_dom {Q : Finset ℕ} {d r p n : ℕ}
    (hq : ∀ i ∈ Q, 1 ≤ i ∧ weight d i ≤ vm i) :
    row Q d r p n ≤ delta vm r (n-p) := by
  let S := Q.filter fun q => p+q ≤ n ∧ n < p+q+r
  have he : row Q d r p n = ∑ q ∈ S, weight d q := by
    unfold row S
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  rw [he]
  have hs : S ⊆ Ioc (n-p-r) (n-p) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have h := (hq i h1).1
    rw [mem_Ioc]
    omega
  unfold delta
  exact (sum_le_sum fun q h => (hq q (mem_filter.mp h).1).2).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))

theorem shift_delta {Y : ℕ} {S : Finset ℕ} (hs : S ⊆ range Y) (r p : ℕ) :
    (∑ n ∈ S, delta vm r (n-p)^2) ≤ ∑ i ∈ Ico 1 Y, delta vm r i ^ 2 := by
  let D := S.filter fun n => p < n
  have he : (∑ n ∈ S, delta vm r (n-p)^2) = ∑ n ∈ D, delta vm r (n-p)^2 := by
    symm
    refine sum_subset (filter_subset _ _) fun i hi hn => ?_
    have ht : i ≤ p := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [delta,Nat.sub_eq_zero_of_le ht]
  rw [he]
  have inj : Set.InjOn (fun n => n-p) D := by
    intro i hi j hj h
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    change i-p=j-p at h
    omega
  have sub : D.image (fun n => n-p) ⊆ Ico 1 Y := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,hv⟩ := mem_filter.mp hi
    have := mem_range.mp (hs hu)
    rw [mem_Ico]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => delta vm r x ^ 2)
    sub (fun _ _ _ => sq_nonneg _)
  rw [sum_image inj] at h
  exact h
end BuyiMove
end
end

-- Cap
section
open Finset
noncomputable section
namespace BuyiMove

def rowBudget (C : ℝ) := 2048*C+2

theorem raw_cap {C : ℝ} (hp : 0 < C) (hc : interiorBound centered C)
    {Y r : ℕ} (hy : 16 ≤ Y) (hr : 1 ≤ r) (ht : r ≤ Y) (hx : Real.log Y ^ 2 ≤ 256*r) :
    (∑ i ∈ Ico 1 Y, delta vm r i ^ 2) ≤ rowBudget C * Y * (r:ℝ)^2 := by
  have hy' : (2:ℝ) ≤ Y := by exact_mod_cast (by omega : 2 ≤ Y)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Real.log (2*(Y:ℝ)/r) ≤ 2*Real.log Y := by
    have h1 : 2*(Y:ℝ)/r ≤ (Y:ℝ)^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg (Y:ℝ))]
    have h2 := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using h2
  have hlog2 : Real.log (2*(Y:ℝ)/r)^2 ≤ 1024*r := by
    nlinarith [log_half hr ht]
  have hsq := hc Y hy r hr ht
  have ha : (∑ i ∈ Ico 1 Y, delta vm r i ^ 2) ≤
      ∑ i ∈ Ico 1 Y, (2*delta centered r i ^ 2 + 2*(r:ℝ)^2) := by
    refine sum_le_sum fun i hi => ?_
    rw [← interior_win vm (mem_Ico.mp hi).2.le, ← interior_win centered (mem_Ico.mp hi).2.le]
    exact raw_point (fun _ => rfl) _ _ _
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,Nat.card_Ico] at ha
  have hY : ((Y-1:ℕ):ℝ) ≤ Y := by exact_mod_cast (Nat.sub_le Y 1)
  unfold allowance at hsq
  unfold rowBudget
  linarith only [ha,hsq,mul_le_mul_of_nonneg_right hY (sq_nonneg (r:ℝ)),
    mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ C*r*Y by positivity)]

theorem small_rows {a Y r K s : ℝ} (ha : 0 < a) (hy : 0 < Y) (hr : 0 < r) (hk : 0 < K)
    (ht : s < a^2/(16*K)*Y) {v : ℝ} (hv : v^2 ≤ s*(K*Y*r^2)) :
    v ≤ a*Y*r/4 := by
  have hb := mul_lt_mul_of_pos_right ht (show 0 < K*Y*r^2 by positivity)
  have he : a^2/(16*K)*Y*(K*Y*r^2) = (a*Y*r/4)^2 := by field_simp;ring
  rw [he] at hb
  nlinarith only [hv,hb,show 0 < a*Y*r/4 by positivity]
end BuyiMove
end
end

-- Density
section
open Finset
noncomputable section
namespace BuyiMove

theorem small_mass {P Q S : Finset ℕ} {Y r d : ℕ} {a K : ℝ}
    (ha : 0 < a) (hy : 0 < Y) (hr : 0 < r) (hk : 0 < K)
    (ht : (S.card:ℝ) < a^2/(16*K)*Y)
    (hs : S ⊆ range Y) (hq : ∀ i ∈ Q, 1 ≤ i ∧ weight d i ≤ vm i)
    (hw : ∀ p ∈ P, 0 ≤ weight d p)
    (hc : (∑ i ∈ Ico 1 Y, delta vm r i ^ 2) ≤ K * Y * (r:ℝ)^2) :
    (∑ n ∈ S, band P Q d r n) ≤ (∑ p ∈ P, weight d p) * (a*Y*r/4) := by
  unfold band
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw p hp)
  refine (sum_le_sum fun n _ => row_dom (p:=p) (n:=n) (r:=r) hq).trans ?_
  apply small_rows ha (by positivity) (by positivity) hk ht
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => delta vm r (n-p))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((shift_delta hs r p).trans hc) (by positivity))

theorem mass_contra {a y r u v : ℝ} (ha : 0 < a) (hy : 0 < y) (hr : 0 < r)
    (hu : a*y ≤ u) (hv : a*y ≤ v)
    (hb : u*(v*r) ≤ u*(a*y*r/4)+y*(a^2*y*r/2)) : False := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu
  linarith only [hb,mul_le_mul_of_nonneg_right hv (show 0 ≤ u*r by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ a*y*r by positivity),
    show 0 < a^2*y^2*r by positivity]

theorem large_set {Y r d : ℕ} {P Q : Finset ℕ} {a K : ℝ}
    (ha : 0 < a) (hy : 0 < Y) (hr : 0 < r) (hk : 0 < K)
    (ht : ∀ p ∈ P, ∀ q ∈ Q, p+q+r ≤ Y)
    (hq : ∀ i ∈ Q, 1 ≤ i ∧ weight d i ≤ vm i)
    (hw : ∀ p ∈ P, 0 ≤ weight d p)
    (hc : (∑ i ∈ Ico 1 Y, delta vm r i ^ 2) ≤ K * Y * (r:ℝ)^2)
    (hu : a*Y ≤ ∑ p ∈ P, weight d p) (hv : a*Y ≤ ∑ q ∈ Q, weight d q) :
    ∃ S ⊆ range Y, a^2/(16*K)*Y ≤ (S.card:ℝ) ∧
      ∀ n ∈ S, a^2*Y*r/2 ≤ band P Q d r n := by
  classical
  let S := (range Y).filter fun n => a^2*Y*r/2 ≤ band P Q d r n
  have hs : S ⊆ range Y := filter_subset _ _
  refine ⟨S,hs,?_,fun n hn => (mem_filter.mp hn).2⟩
  by_contra! h
  have he := small_mass ha hy hr hk h hs hq hw hc
  have hu' : (∑ n ∈ range Y \ S, band P Q d r n) ≤ (Y:ℝ)*(a^2*Y*r/2) := by
    apply le_trans (b := ∑ _n ∈ range Y \ S, a^2*Y*r/2)
    · apply sum_le_sum
      intro n hn
      obtain ⟨hY,hS⟩ := mem_sdiff.mp hn
      exact le_of_not_ge (fun t => hS (mem_filter.mpr ⟨hY,t⟩))
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast ((card_le_card (sdiff_subset (s:=range Y) (t:=S))).trans (card_range Y).le)
  have htot := add_le_add he hu'
  rw [add_comm, sum_sdiff hs,strip_total ht] at htot
  exact mass_contra ha (by positivity) (by positivity) hu hv htot
end BuyiMove
end
end

-- Cells
section
open Finset
noncomputable section
namespace BuyiMove

def cell (r i : ℕ) := (i % (32*r))/r

theorem cell_lt {r : ℕ} (hr : 0 < r) (i : ℕ) : cell r i < 32 :=
  (Nat.div_lt_iff_lt_mul hr).mpr (Nat.mod_lt _ (by positivity))

theorem pick_cell {r : ℕ} (hr : 0 < r) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∃ S ⊆ P, (∑ i ∈ P, w i)/32 ≤ ∑ i ∈ S, w i ∧
      ∀ i ∈ S, ∀ j ∈ S, cell r i = cell r j := by
  have hmap : ∀ i ∈ P, cell r i ∈ range 32 := fun i _ => mem_range.mpr (cell_lt hr i)
  have he := sum_fiberwise_of_maps_to hmap w
  by_contra! h
  have ht : (∑ k ∈ range 32, ∑ i ∈ P.filter (fun i => cell r i = k), w i) <
      ∑ _k ∈ range 32, (∑ i ∈ P, w i)/32 := by
    refine sum_lt_sum_of_nonempty (by simp) ?_
    intro k _
    by_contra! hh
    obtain ⟨i,hi,j,hj,hij⟩ := h _ (filter_subset _ _) hh
    exact hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [he,sum_const,card_range,nsmul_eq_mul] at ht
  push_cast at ht
  linarith

theorem cell_decomp {r p : ℕ} (hr : 0 < r) :
    ∃ m j : ℕ, j < r ∧ p = 32*r*m + r*cell r p + j := by
  refine ⟨p/(32*r),(p % (32*r)) % r,Nat.mod_lt _ hr,?_⟩
  unfold cell
  rw [add_assoc,Nat.div_add_mod,Nat.div_add_mod]

theorem cell_pair {r p p' q q' n : ℕ} (hr : 0 < r)
    (hp : cell r p = cell r p') (hq : cell r q = cell r q')
    (hl : p+q ≤ n) (hu : n < p+q+r) :
    p'+q'+8*r > n ∨ p'+q'+2*(8*r) ≤ n := by
  obtain ⟨u,b,hb,ep⟩ := cell_decomp (p:=p) hr
  obtain ⟨v,c,hc,eq⟩ := cell_decomp (p:=q) hr
  obtain ⟨s,e,he,ep'⟩ := cell_decomp (p:=p') hr
  obtain ⟨t,f,hf,eq'⟩ := cell_decomp (p:=q') hr
  rw [hp] at ep
  rw [hq] at eq
  by_cases h : u+v ≤ s+t
  · have z := Nat.mul_le_mul_left (32*r) h
    rw [Nat.mul_add,Nat.mul_add] at z
    omega
  · have z := Nat.mul_le_mul_left (32*r) (show s+t+1 ≤ u+v by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,mul_one] at z
    omega
end BuyiMove
end
end

-- Grid
section
open Finset
noncomputable section
namespace BuyiMove

structure ScaleData (T Y r : ℕ) : Prop where
  big : 4*(T+16) ≤ Y
  pos : 0 < r
  small : 24*(8*r) ≤ Y
  square : 4*((8*r)*(8*r)) ≤ Y
  upper : 8*r ≤ ⌊Real.log ((Y:ℝ)/4)^2⌋₊
  lower : Real.log Y ^ 2 ≤ 256*r
  moduli : ∀ k ∈ Icc 1 ⌊Real.log (Real.log Y)⌋₊, k ∣ 8*r

structure Pools (Y r : ℕ) (P Q : Finset ℕ) : Prop where
  left : ∀ p ∈ P, Y ≤ 6*p ∧ 5*p ≤ Y
  right : ∀ q ∈ Q, Y ≤ 4*q ∧ 3*q ≤ Y
  free : ∀ i ∈ P ∪ Q, i+8*r ∉ P ∪ Q
  decent : ∀ i ∈ P ∪ Q, 0 ≤ weight (8*r) i ∧ weight (8*r) i ≤ vm i

def supply : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ T : ℕ, ∃ (Y r : ℕ) (P Q : Finset ℕ),
    ScaleData T Y r ∧ Pools Y r P Q ∧
    a*Y ≤ ∑ p ∈ P, weight (8*r) p ∧ a*Y ≤ ∑ q ∈ Q, weight (8*r) q

theorem pool_sub {Y r : ℕ} {P Q U V : Finset ℕ} (h : Pools Y r P Q)
    (hu : U ⊆ P) (hv : V ⊆ Q) : Pools Y r U V := by
  have hs := union_subset_union hu hv
  exact ⟨fun p hp => h.left p (hu hp),fun q hq => h.right q (hv hq),
    fun i hi hh => h.free i (hs hi) (hs hh),fun i hi => h.decent i (hs hi)⟩

theorem transfer_scale {Y T r n : ℕ} (h : ScaleData T Y r)
    (hl : Y ≤ 4*n) (hu : n ≤ Y) :
    8*r ≤ ⌊Real.log n ^ 2⌋₊ ∧
    (∀ k ∈ Icc 1 ⌊Real.log (Real.log n)⌋₊, k ∣ 8*r) ∧
    Real.log n ^ 2 ≤ 256*r := by
  have hb := h.big
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hy : (4:ℝ) ≤ Y := by exact_mod_cast (show 4 ≤ Y by omega)
  have hl' : (Y:ℝ) ≤ 4*n := by exact_mod_cast hl
  have ha := Real.log_le_log (show 0 < (Y:ℝ)/4 by linarith) (show (Y:ℝ)/4 ≤ n by linarith)
  have hc := Real.log_le_log (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ Y by exact_mod_cast hu)
  refine ⟨h.upper.trans (Nat.floor_mono (pow_le_pow_left₀
    (Real.log_nonneg (by linarith)) ha 2)),?_,(pow_le_pow_left₀ (Real.log_nonneg hn.le) hc 2).trans h.lower⟩
  intro k hk
  apply h.moduli k
  exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans (Nat.floor_mono
    (Real.log_le_log (Real.log_pos hn) hc))⟩

theorem mass_scale {a : ℝ} {Y r n : ℕ} (hn : n ≤ Y)
    (ht : Real.log n ^ 2 ≤ 256*r) :
    3*(a^2/768*n*Real.log n ^ 2) ≤ 2*(a^2*Y*r/2) := by
  have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)
  have h' : (n:ℝ) ≤ Y := by exact_mod_cast hn
  have hh : (n:ℝ)*Real.log n^2 ≤ 256*Y*r := by
    linarith only [h,mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) r)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]
end BuyiMove
end
end

-- ToThick
section
open Finset
noncomputable section
namespace BuyiMove

theorem band_cert {Y T r n : ℕ} {P Q : Finset ℕ} {a : ℝ} (ha : 0 < a)
    (h : ScaleData T Y r) (s : Pools Y r P Q)
    (hp : ∀ i ∈ P, ∀ j ∈ P, cell r i = cell r j)
    (hq : ∀ i ∈ Q, ∀ j ∈ Q, cell r i = cell r j)
    (hu : n < Y) (hband : a^2*Y*r/2 ≤ band P Q (8*r) r n) :
    T+16 ≤ n ∧ Y ≤ 4*n ∧ certificate (a^2/768) n := by
  have hb := h.big
  have hr := h.pos
  have hs := h.small
  have hd := h.square
  have hy : 0 < Y := by omega
  obtain ⟨p,hp',q,hq',hl,hg⟩ := positive_pair (lt_of_lt_of_le (by positivity) hband)
  have h1 := s.left p hp'
  have h2 := s.right q hq'
  have hn : Y ≤ 4*n := by omega
  obtain ⟨hup,hmod,hlog⟩ := transfer_scale h hn hu.le
  have hw := s.decent
  refine ⟨by omega,hn,8*r,P,Q,?_,by omega,by omega,hup,hmod,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨?_,?_,s.free i hi⟩
    all_goals
      rcases mem_union.mp hi with hP | hQ
      · have := s.left i hP;omega
      · have := s.right i hQ;omega
  · rw [disjoint_left]
    intro i hP hQ
    have := s.left i hP
    have hv := s.right i hQ
    omega
  · exact fun i hP j hQ => cell_pair hr (hp p hp' i hP) (hq q hq' j hQ) hl hg
  · apply le_trans (mass_scale hu.le hlog)
    exact mul_le_mul_of_nonneg_left (hband.trans (strip_le_crossed (by omega)
      (fun i hi => (hw i hi).1))) (by norm_num)
  · intro i hi
    change |weight (8*r) i| ≤ vm i
    rw [abs_of_nonneg (hw i hi).1]
    exact (hw i hi).2

theorem supply_thick {C : ℝ} (hc : 0 < C) (hw : interiorBound centered C)
    (hm : supply) : thick := by
  obtain ⟨u,hu,supply'⟩ := hm
  let a := u/32
  have ha : 0 < a := by unfold a; positivity
  have hk : 0 < rowBudget C := by unfold rowBudget;positivity
  refine ⟨a^2/(16*rowBudget C),a^2/768,by positivity,by positivity,fun T => ?_⟩
  obtain ⟨Y,r,P,Q,h,s,hl,hr⟩ := supply' T
  obtain ⟨U,hU,hu',hP⟩ := pick_cell h.pos P (weight (8*r))
  obtain ⟨V,hV,hv',hQ⟩ := pick_cell h.pos Q (weight (8*r))
  have pool := pool_sub s hU hV
  have hm := h.big
  have hs := h.small
  have hy : 16 ≤ Y := by omega
  have cap := raw_cap hc hw hy h.pos (by omega) h.lower
  have hp : a*Y ≤ ∑ p ∈ U, weight (8*r) p := by unfold a; linarith only [hl,hu']
  have hq : a*Y ≤ ∑ q ∈ V, weight (8*r) q := by unfold a; linarith only [hr,hv']
  have hx : ∀ p ∈ U, ∀ q ∈ V, p+q+r ≤ Y := by
    intro p hL q hR
    have := pool.left p hL
    have hf := pool.right q hR
    omega
  have hz : ∀ i ∈ V, 1 ≤ i ∧ weight (8*r) i ≤ vm i := by
    intro i hi
    have := pool.right i hi
    exact ⟨by omega,(pool.decent i (mem_union_right _ hi)).2⟩
  obtain ⟨S,hS,hcard,hband⟩ := large_set ha (by omega) h.pos hk hx hz
    (fun i hi => (pool.decent i (mem_union_left _ hi)).1) cap hp hq
  exact ⟨Y,S,hy,hS,hcard,fun n hn =>
    band_cert ha h pool hP hQ (mem_range.mp (hS hn)) (hband n hn)⟩

end BuyiMove
end
end

-- Hits
section
open Finset
noncomputable section
namespace BuyiMove

def hit (x b p k : ℕ) : ℝ := if p ∣ x+b*k then 1 else 0

theorem one_cycle (x b p t : ℕ) (hp : 0 < p) (h : p.Coprime b) :
    (∑ i ∈ range p, hit x b p (t+i)) = 1 := by
  let f := fun i => (x+b*(t+i)) % p
  have inj : Set.InjOn f (range p) := by
    intro i hi j hj he
    have hm : x+b*(t+i) ≡ x+b*(t+j) [MOD p] := he
    have hn := Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' x hm)
    exact (Nat.ModEq.add_left_cancel' t hn).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have sub : (range p).image f ⊆ range p := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have he := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  have hs : (∑ j ∈ range p, if j=0 then (1:ℝ) else 0) = 1 := by simp [hp]
  rw [← he] at hs
  rw [sum_image inj] at hs
  simpa only [hit,Nat.dvd_iff_mod_eq_zero,f] using hs

theorem hit_count (x b p : ℕ) (hp : 0 < p) (h : p.Coprime b) (n : ℕ) :
    (n:ℝ)/p-1 ≤ ∑ i ∈ range n, hit x b p i ∧
    (∑ i ∈ range n, hit x b p i) ≤ (n:ℝ)/p+1 := by
  have hp' : (0:ℝ) < p := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ht : n < p
    · have h1 : (n:ℝ) / p ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast ht.le)
      have h2 : 0 ≤ ∑ i ∈ range n, hit x b p i :=
        sum_nonneg fun _ _ => by unfold hit;split <;> norm_num
      have h3 := sum_le_sum_of_subset_of_nonneg (f:=hit x b p) (range_mono ht.le)
        (fun _ _ _ => by unfold hit;split <;> norm_num)
      have hh := one_cycle x b p 0 hp h
      simp only [zero_add] at hh
      exact ⟨by linarith,by linarith [show 0 ≤ (n:ℝ)/p by positivity]⟩
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
    subst n
    rw [Nat.add_comm p u,sum_range_add,one_cycle x b p u hp h,Nat.cast_add,add_div,div_self hp'.ne']
    obtain ⟨l,r⟩ := ih u (by omega)
    constructor <;> linarith

theorem pair_count (x b n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h1 : p.Coprime b) (h2 : q.Coprime b) :
    (∑ i ∈ range n, hit x b p i * hit x b q i) ≤
      ((n:ℝ)/p)/q + 1 + if p=q then (n:ℝ)/p else 0 := by
  by_cases h : p = q
  · subst q
    have he (i : ℕ) : hit x b p i * hit x b p i = hit x b p i := by
      unfold hit;split <;> norm_num
    simp only [he,ite_true]
    linarith [(hit_count x b p hp.pos h1 n).2,show 0 ≤ (n:ℝ)/p/p by positivity]
  have ht := (Nat.coprime_primes hp hq).mpr h
  have hi (i : ℕ) : hit x b p i * hit x b q i ≤ hit x b (p*q) i := by
    unfold hit
    split_ifs with a c g <;> norm_num
    exact g (ht.mul_dvd_of_dvd_of_dvd a c)
  have hu := (sum_le_sum fun i (_:i ∈ range n) => hi i).trans
    (hit_count x b (p*q) (Nat.mul_pos hp.pos hq.pos) (Nat.coprime_mul_iff_left.mpr ⟨h1,h2⟩) n).2
  simp [h,div_div]
  simpa using hu
end BuyiMove
end
end

-- Moments
section
open Finset
noncomputable section
namespace BuyiMove

def mu (S : Finset ℕ) : ℝ := ∑ p ∈ S, (1:ℝ)/p
def score (S : Finset ℕ) (x b i : ℕ) := ∑ p ∈ S, hit x b p i

theorem first_hit {S : Finset ℕ} {b : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (x n : ℕ) :
    n*mu S - S.card ≤ ∑ i ∈ range n, score S x b i := by
  unfold score mu
  rw [sum_comm,mul_sum]
  have h := sum_le_sum (s:=S) fun p h => (hit_count x b p (hp p h).1.pos (hp p h).2 n).1
  simpa [sum_sub_distrib,div_eq_mul_inv] using h

theorem second_hit {S : Finset ℕ} {b : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (x n : ℕ) :
    (∑ i ∈ range n, score S x b i ^ 2) ≤ n*(mu S)^2+(S.card:ℝ)^2+n*mu S := by
  have he (i : ℕ) : score S x b i ^ 2 = ∑ p ∈ S, ∑ q ∈ S, hit x b p i * hit x b q i := by
    rw [pow_two,score,sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  have h1 (p : ℕ) (h : p ∈ S) :
      (∑ i ∈ range n, ∑ q ∈ S, hit x b p i * hit x b q i) ≤
        ((n:ℝ)/p)*mu S + S.card + (n:ℝ)/p := by
    rw [sum_comm]
    have hc := sum_le_sum fun q (hq:q ∈ S) =>
      pair_count x b n p q (hp p h).1 (hp q hq).1 (hp p h).2 (hp q hq).2
    unfold mu
    rw [mul_sum]
    simpa [sum_add_distrib,h,div_eq_mul_inv] using hc
  have hc := sum_le_sum h1
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at hc
  have hn : (∑ p ∈ S, (n:ℝ)/p) = n*mu S := by
    unfold mu;rw [mul_sum];simp [div_eq_mul_inv]
  rw [hn] at hc
  linarith only [hc]

theorem var_hit {S : Finset ℕ} {b n : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime b)
    (hm : 16 ≤ mu S) (hn : S.card*S.card ≤ n) (x : ℕ) :
    (∑ i ∈ range n, (mu S - score S x b i)^2) ≤ n*(mu S)^2/4 := by
  have h1 := first_hit hp x n
  have h2 := second_hit hp x n
  have h3 : (S.card:ℝ)^2 ≤ n := by rw [pow_two];exact_mod_cast hn
  have h4 : (S.card:ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by nlinarith)
  have he (i : ℕ) : (mu S - score S x b i)^2 =
      (mu S)^2 - 2*mu S*score S x b i + score S x b i^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have h0 : 0 ≤ 2*mu S := by linarith
  have h5 : 3*mu S+1 ≤ (mu S)^2/4 := by nlinarith
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 h0,mul_le_mul_of_nonneg_left h4 h0,
    mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α:=ℝ) n)]
end BuyiMove
end
end

-- Common
section
open Finset
noncomputable section
namespace BuyiMove

def losses (P : Finset ℕ) (b n i : ℕ) :=
  ∑ p ∈ P, if (p+b*(n+i)).Prime then Real.log p else 0
def logs (P : Finset ℕ) := ∑ p ∈ P, Real.log p

theorem misses {S : Finset ℕ} {b n : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime b)
    (hm : 16 ≤ mu S) (hn : S.card*S.card ≤ n) (p : ℕ)
    (hl : ∀ q ∈ S, q < p) :
    (∑ i ∈ range n, if (p+b*(n+i)).Prime then Real.log p else 0) ≤ n*Real.log p/4 := by
  have hm' : 0 < mu S := by linarith
  have hx : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hz (i : ℕ) (h : (p+b*(n+i)).Prime) : score S (p+b*n) b i = 0 := by
    refine sum_eq_zero fun q hq => ?_
    unfold hit
    rw [add_assoc,← Nat.mul_add]
    split
    · rename_i hd
      have hu := (hp q hq).1.two_le
      have hh := hl q hq
      rcases h.eq_one_or_self_of_dvd q hd with e | e <;> omega
    rfl
  have he (i : ℕ) :
      (if (p+b*(n+i)).Prime then Real.log p else 0)*(mu S)^2 ≤
        Real.log p * (mu S-score S (p+b*n) b i)^2 := by
    split
    · rename_i h
      rw [hz i h,sub_zero]
    · rw [zero_mul]
      positivity
  have h0 := sum_le_sum (s:=range n) (fun i _ => he i)
  rw [← sum_mul, ← mul_sum] at h0
  apply le_of_mul_le_mul_right _ (show 0 < mu S ^ 2 by positivity)
  linarith only [h0,mul_le_mul_of_nonneg_left (var_hit hp hm hn (p+b*n)) hx]

theorem avg_loss {S P : Finset ℕ} {b n : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime b)
    (hm : 16 ≤ mu S) (hn : S.card*S.card ≤ n)
    (hl : ∀ p ∈ P, ∀ q ∈ S, q < p) :
    (∑ i ∈ range n, losses P b n i) ≤ n*logs P/4 := by
  unfold losses logs
  rw [sum_comm,mul_sum,sum_div]
  exact sum_le_sum fun p h => misses hp hm hn p (hl p h)

theorem common_shift {S P Q : Finset ℕ} {b n : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime b)
    (hm : 16 ≤ mu S) (hn : S.card*S.card ≤ n) (hn' : 0 < n)
    (hl : ∀ p ∈ P, ∀ q ∈ S, q < p) (hr : ∀ p ∈ Q, ∀ q ∈ S, q < p)
    (hP : 0 < logs P) (hQ : 0 < logs Q) :
    ∃ i ∈ range n, losses P b n i ≤ logs P/2 ∧ losses Q b n i ≤ logs Q/2 := by
  have hu := avg_loss hp hm hn hl
  have hv := avg_loss hp hm hn hr
  have h0 (A : Finset ℕ) (i : ℕ) : 0 ≤ losses A b n i := by
    apply sum_nonneg
    intro p _
    split
    · exact Real.log_natCast_nonneg _
    exact le_rfl
  by_contra! h
  have h1 : (∑ _i ∈ range n, logs P*logs Q/2) <
      ∑ i ∈ range n, (losses P b n i*logs Q+losses Q b n i*logs P) := by
    refine sum_lt_sum_of_nonempty (by simp [hn'.ne']) ?_
    intro i hi
    by_cases u : losses P b n i ≤ logs P/2
    · linarith only [mul_lt_mul_of_pos_right (h i hi u) hP,mul_nonneg (h0 P i) hQ.le]
    linarith only [mul_lt_mul_of_pos_right (lt_of_not_ge u) hQ,mul_nonneg (h0 Q i) hP.le]
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← sum_mul,← sum_mul] at h1
  linarith only [h1,mul_le_mul_of_nonneg_right hu hQ.le,mul_le_mul_of_nonneg_right hv hP.le]
end BuyiMove
end
end

-- PrimeBand
section
open Finset Filter Topology
noncomputable section
namespace BuyiMove
open Chebyshev

def intervalPrimes (x y : ℝ) := (⌊y⌋₊).primesLE \ (⌊x⌋₊).primesLE
theorem primes_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℕ} :
    p ∈ intervalPrimes x y ↔ p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  simp only [intervalPrimes, Finset.mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h,hp⟩,hn⟩
    exact ⟨hp, (Nat.floor_lt hx).mp (lt_of_not_ge fun k => hn ⟨k,hp⟩),
      (Nat.le_floor_iff hy).mp h⟩
  · rintro ⟨hp,h,hy1⟩
    exact ⟨⟨Nat.le_floor hy1,hp⟩,fun t => (Nat.not_le.mpr ((Nat.floor_lt hx).mpr h)) t.1⟩

theorem theta_window {x y : ℝ} (hle : x ≤ y) :
    (∑ p ∈ intervalPrimes x y, Real.log p) = theta y - theta x := by
  have h : (⌊x⌋₊).primesLE ⊆ (⌊y⌋₊).primesLE := by
    intro i hi
    obtain ⟨ht,hp⟩ := Nat.mem_primesLE.mp hi
    exact Nat.mem_primesLE.mpr ⟨ht.trans (Nat.floor_mono hle),hp⟩
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,intervalPrimes,sum_sdiff_eq_sub h]

theorem theta_close : ∃ B : ℝ, 2 ≤ B ∧ ∀ x : ℝ, B ≤ x →
    99*x/100 ≤ theta x ∧ theta x ≤ 101*x/100 := by
  have hl := tendsto_theta_div_atTop.eventually (Ioi_mem_nhds (by norm_num : (99:ℝ)/100<1))
  have hu := tendsto_theta_div_atTop.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<101/100))
  obtain ⟨B,h⟩ := eventually_atTop.mp (hl.and hu)
  refine ⟨max B 2,le_max_right _ _,fun x hx => ?_⟩
  have hx' : 0 < x := by linarith [le_max_right B (2:ℝ)]
  obtain ⟨a,b⟩ := h x ((le_max_left _ _).trans hx)
  change (99:ℝ)/100 < theta x / x at a
  change theta x / x < 101/100 at b
  constructor
  · linarith [(lt_div_iff₀ hx').mp a]
  · linarith [(div_lt_iff₀ hx').mp b]
end BuyiMove
end
end

-- Recip
section
open Finset Chebyshev
noncomputable section
namespace BuyiMove
def reciprocal (x : ℝ) := mu (⌊x⌋₊.primesLE)

theorem rec_window {x y : ℝ} (hle : x ≤ y) :
    mu (intervalPrimes x y) = reciprocal y - reciprocal x := by
  have h : (⌊x⌋₊).primesLE ⊆ (⌊y⌋₊).primesLE := by
    intro i hi
    obtain ⟨ht,hp⟩ := Nat.mem_primesLE.mp hi
    exact Nat.mem_primesLE.mpr ⟨ht.trans (Nat.floor_mono hle),hp⟩
  unfold mu intervalPrimes reciprocal
  rw [sum_sdiff_eq_sub h]
  rfl

theorem rec_step {B : ℝ} (hh : ∀ x : ℝ, B ≤ x →
    99*x/100 ≤ theta x ∧ theta x ≤ 101*x/100)
    {t i : ℕ} (ht : 0 < t) (hb : B ≤ (2:ℝ)^t) (hi : t ≤ i) (hi' : i < 2*t) :
    1/(8*(t:ℝ)) ≤ reciprocal (2^(i+1)) - reciprocal (2^i) := by
  let x : ℝ := 2^i
  have h0 : 0 < x := by unfold x;positivity
  have hx : B ≤ x := hb.trans (pow_le_pow_right₀ (by norm_num) hi)
  have hl := (hh x hx).2
  have hu := (hh (x*2) (by linarith)).1
  have hd : x/2 ≤ theta (x*2)-theta x := by linarith
  have het : x ≤ x*2 := by linarith
  rw [← theta_window het] at hd
  rw [pow_succ, ← rec_window het]
  have hlo : Real.log (x*2) ≤ 2*t := by
    unfold x
    rw [← pow_succ,Real.log_pow]
    have ht' : ((i+1:ℕ):ℝ) ≤ 2*t := by exact_mod_cast (show i+1 ≤ 2*t by omega)
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α:=ℝ) (i+1)]
  have hs : x/2 ≤ (4*x*t)*mu (intervalPrimes x (x*2)) := by
    apply le_trans hd
    unfold mu
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,h1,h2⟩ := (primes_mem h0.le (by positivity)).mp hp
    have hp' := h0.trans h1
    apply le_trans ((Real.log_le_log hp' h2).trans hlo)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hp']
    nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) t)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 8*t)).mpr
  apply le_of_mul_le_mul_left _ h0
  linarith only [hs]

theorem rec_double {B : ℝ} (hh : ∀ x : ℝ, B ≤ x →
    99*x/100 ≤ theta x ∧ theta x ≤ 101*x/100)
    {t : ℕ} (ht : 0 < t) (hb : B ≤ (2:ℝ)^t) :
    1/8 ≤ reciprocal (2^(2*t)) - reciprocal (2^t) := by
  let f : ℕ → ℝ := fun i => reciprocal (2^i)
  have he : (∑ i ∈ Ico t (2*t), (1:ℝ)/(8*t)) ≤
      ∑ i ∈ Ico t (2*t), (f (i+1) - f i) :=
    sum_le_sum fun _ hi => rec_step hh ht hb (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [sum_const,Nat.card_Ico,show 2*t-t=t by omega,nsmul_eq_mul,
    sum_Ico_sub f (by omega : t ≤ 2*t)] at he
  rw [show (t:ℝ)*(1/(8*t))=1/8 by field_simp] at he
  exact he

theorem rec_many {B : ℝ} (hh : ∀ x : ℝ, B ≤ x →
    99*x/100 ≤ theta x ∧ theta x ≤ 101*x/100)
    {t : ℕ} (ht : 0 < t) (hb : B ≤ (2:ℝ)^t) (k : ℕ) :
    (k:ℝ)/8 ≤ reciprocal (2^(2^k*t)) - reciprocal (2^t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht' : t ≤ 2^k*t := Nat.le_mul_of_pos_left t (by positivity)
    have hx := rec_double hh (show 0 < 2^k*t by positivity)
      (hb.trans (pow_le_pow_right₀ (by norm_num) ht'))
    rw [pow_succ', Nat.mul_assoc]
    push_cast
    linarith
end BuyiMove
end
end

-- SieveScale
section
open Finset Filter Topology
noncomputable section
namespace BuyiMove

theorem quadratic_pow_two (t : ℕ) (ht : 5 ≤ t) : t*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith

theorem scale_primes :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ (S : Finset ℕ) (Z : ℕ),
      16 ≤ mu S ∧ 0 < Z ∧ Real.log Z ≤ (m:ℝ)/16 ∧
      S.card ≤ Z ∧ ∀ p ∈ S, p.Prime ∧ m < p ∧ p ≤ Z := by
  obtain ⟨B,_,hB⟩ := theta_close
  obtain ⟨J,hJ⟩ := exists_nat_gt B
  let K : ℕ := 2^128
  have hk : 0 < K := by unfold K;positivity
  refine ⟨J+(16*K)*(64*K+5), fun m hm => ?_⟩
  let t := m/(16*K)
  have ht : 64*K+5 ≤ t := (Nat.le_div_iff_mul_le (by positivity : 0 < 16*K)).mpr
    (by rw [Nat.mul_comm]; exact (Nat.le_add_left _ J).trans hm)
  have ht' : 0 < t := by omega
  have htm : 16*K*t ≤ m := Nat.mul_div_le m (16*K)
  have hx : m < 16*K*(t+1) := Nat.lt_mul_div_succ m (show 0<16*K by positivity)
  have hlow : m < 2^t := by
    apply lt_of_lt_of_le _ (quadratic_pow_two t (by omega))
    nlinarith [Nat.mul_le_mul_right t ht]
  let Z := 2^(K*t)
  have hu : 2^t ≤ Z := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left t hk)
  let S := intervalPrimes (2^t) Z
  have hl : B ≤ (2:ℝ)^t := hJ.le.trans (by exact_mod_cast (show J ≤ 2^t by omega))
  have he : (2:ℝ)^(K*t) = Z := by unfold Z;push_cast;rfl
  have hp : 0 < Z := by omega
  have hs (p : ℕ) (h : p ∈ S) : p.Prime ∧ m < p ∧ p ≤ Z := by
    obtain ⟨ha,hb,hc⟩ := (primes_mem (x:=(2:ℝ)^t) (y:=Z) (by positivity) (by positivity)).mp h
    exact ⟨ha, hlow.trans (by exact_mod_cast hb), by exact_mod_cast hc⟩
  refine ⟨S,Z,?_,hp,?_,?_,hs⟩
  · have h := rec_many hB ht' hl 128
    rw [show 2^128*t = K*t from rfl,he] at h
    unfold S
    rw [rec_window (by exact_mod_cast hu)]
    norm_num at h
    exact h
  · rw [← he,Real.log_pow]
    have hl' : (16:ℝ)*↑(K*t) ≤ m := by rw [Nat.mul_assoc] at htm; exact_mod_cast htm
    calc
      _ ≤ (↑(K*t):ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ _ := by rw [mul_one,le_div_iff₀ (by norm_num : (0:ℝ)<16),mul_comm];exact hl'
  · have hsub : S ⊆ Icc 1 Z := fun p h => mem_Icc.mpr ⟨(hs p h).1.pos,(hs p h).2.2⟩
    simpa using card_le_card hsub

theorem lcm_bound : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    Real.log (Nat.lcmUpto m) ≤ 3*(m:ℝ)/2 := by
  have h := Nat.tendsto_log_lcmUpto_div_atTop.eventually
    (Iio_mem_nhds (by norm_num : (1:ℝ) < 3/2))
  obtain ⟨M,hm⟩ := eventually_atTop.mp h
  refine ⟨M+1,fun m hM => ?_⟩
  have ht : Real.log (Nat.lcmUpto m) / m < 3/2 := hm m (by omega)
  have hn : 0 < m := by omega
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp ht]

theorem coprime_step {p m : ℕ} (hp : p.Prime) (h : m < p) (hm : 2 ≤ m) :
    p.Coprime (8*Nat.lcmUpto m) := by
  rw [Nat.coprime_mul_iff_right]
  have hc : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  constructor
  · exact hc.pow_right 3
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.lcmUpto_ne_zero m⟩
  rw [Nat.primeFactors_lcmUpto,Nat.mem_primesLE] at hmem
  omega
end BuyiMove
end
end

-- Fit
section
open Finset
noncomputable section
namespace BuyiMove

theorem log_four {Y : ℝ} (hy : 0 < Y) (hl : 256 ≤ Real.log Y) :
    (Real.log Y)^4 ≤ Y ∧ 256*(Real.log Y)^2 ≤ Y ∧
    (Real.log Y)^2 ≤ 4*(Real.log (Y/4))^2 := by
  let L := Real.log Y
  have h0 : 256 ≤ L := hl
  have hp : 0 < L := by linarith
  have hu : 4*Real.log L ≤ L := by
    have hz := Real.sqrt_nonneg L
    have hs := Real.sq_sqrt hp.le
    have ht : 16 ≤ Real.sqrt L := by nlinarith
    have hd := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hd
    nlinarith
  have hy' : L^4 ≤ Y := by
    rw [← Real.log_le_log_iff (by positivity : 0 < L^4) hy, Real.log_pow]
    norm_num
    exact hu
  refine ⟨hy',?_,?_⟩
  · change 256*L^2 ≤ Y
    have hc : 256 ≤ L^2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg L)
    linarith only [h1,hy']
  rw [Real.log_div hy.ne' (by norm_num)]
  have ht : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hp' : 0 ≤ Real.log Y := by linarith
  have hle : Real.log Y ≤ 2*(Real.log Y - Real.log 4) := by linarith
  linarith only [pow_le_pow_left₀ hp' hle 2]

theorem room {D Z m : ℕ} {L : ℝ} (hm : 1024 ≤ m) (hL : 0 < L)
    (hlog : (m:ℝ) ≤ Real.log L) (hd : 0 < D) (hz : 0 < Z)
    (h1 : Real.log D ≤ 3*(m:ℝ)/2) (h2 : Real.log Z ≤ (m:ℝ)/16) :
    128*(D:ℝ)*Z^2 ≤ L^2 := by
  have h3 : Real.log 128 ≤ 127 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]
  have hm' : (1024:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith

theorem choose_length {D Z : ℕ} {L : ℝ} (hd : 0 < D) (hz : 0 < Z)
    (hh : 128*(D:ℝ)*Z^2 ≤ L^2) :
    ∃ n : ℕ, 0 < n ∧ Z*Z ≤ n ∧ L^2 ≤ 128*(D:ℝ)*n ∧ 64*(D:ℝ)*n ≤ L^2 := by
  let x := L^2/(64*D)
  have h0 : 0 ≤ x := by unfold x; positivity
  have hn : Z*Z ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    unfold x
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [show 0 ≤ (D:ℝ)*Z^2 by positivity]
  have hpos := lt_of_lt_of_le (Nat.mul_pos hz hz) hn
  have hpos' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hpos
  have ht : x ≤ 2*⌊x⌋₊ := by linarith [Nat.lt_floor_add_one x]
  have hy := Nat.floor_le h0
  unfold x at ht hy
  refine ⟨⌊x⌋₊,hpos,hn,?_,?_⟩
  · linarith only [(div_le_iff₀ (by positivity)).mp ht]
  · linarith only [(le_div_iff₀ (by positivity)).mp hy]

theorem fit_scale {D n i Y T : ℕ} (hd : 0 < D) (hn : 0 < n) (hi : i < n)
    (hbig : 4*(T+16) ≤ Y) (hL : 256 ≤ Real.log Y)
    (hdiv : ∀ k ∈ Icc 1 ⌊Real.log (Real.log Y)⌋₊, k ∣ D)
    (h1 : (Real.log Y)^2 ≤ 128*(D:ℝ)*n) (h2 : 64*(D:ℝ)*n ≤ (Real.log Y)^2) :
    ScaleData T Y (D*(n+i)) := by
  have hy : 0 < Y := by omega
  obtain ⟨h3,h4,h5⟩ := log_four (by positivity) hL
  have hlo : D*n ≤ D*(n+i) := Nat.mul_le_mul_left _ (by omega)
  have hhi : D*(n+i) ≤ 2*(D*n) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 D,Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by omega)
  let r := D*(n+i)
  have h6 : (r:ℝ) ≤ 2*(D:ℝ)*n := by
    rw [mul_assoc]
    exact_mod_cast hhi
  have h7 : (D:ℝ)*n ≤ r := by exact_mod_cast hlo
  have h8 : 4*(8*(r:ℝ)) ≤ Real.log Y ^ 2 := by linarith only [h6,h2]
  refine ⟨hbig,by positivity,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show 24*(8*(r:ℝ)) ≤ Y by linarith only [h4,h8,Nat.cast_nonneg (α:=ℝ) r])
  · have hv := pow_le_pow_left₀ (by positivity) h8 2
    exact_mod_cast (show 4*((8*(r:ℝ))*(8*r)) ≤ Y by linarith only [hv,h3,sq_nonneg (r:ℝ)])
  · apply Nat.le_floor
    change ((8*r:ℕ):ℝ) ≤ _
    push_cast
    linarith only [h8,h5]
  · change Real.log Y ^ 2 ≤ 256*(r:ℝ)
    linarith only [h7,h1,Nat.cast_nonneg (α:=ℝ) r]
  · intro k hk
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hdiv k hk) _) _
end BuyiMove
end
end

-- TwoIntervals
section
open Finset
noncomputable section
namespace BuyiMove

theorem gain_prime {p d : ℕ} (hp : p.Prime) (h4 : 4 ≤ p) (hd : d ≤ p)
    (hh : ¬(p+d).Prime) :
    Real.log p / 4 ≤ weight d p ∧ 0 ≤ weight d p ∧ weight d p ≤ vm p := by
  have h0 := Real.log_natCast_nonneg p
  have hpos : 0 < p+d := by omega
  have h : 2*Real.log (↑(p+d:ℕ):ℝ) ≤ 3*Real.log p := by
    have hsq : (p+d)^2 ≤ p^3 := by
      calc
        _ ≤ (2*p)^2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (p^2) h4]
    have hle : (↑(p+d:ℕ):ℝ)^2 ≤ (p:ℝ)^3 := by exact_mod_cast hsq
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow,Real.log_pow] at this
    norm_num at this ⊢
    exact this
  have h1 : vm (p+d) ≤ 3*Real.log p/4 := by
    unfold vm
    rw [ArithmeticFunction.vonMangoldt_apply]
    split
    · have hsq : ((p+d).minFac:ℝ)^2 ≤ (↑(p+d:ℕ):ℝ) := by
        exact_mod_cast Nat.minFac_sq_le_self hpos hh
      have hmf := Nat.minFac_pos (p+d)
      have hu := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hu
      push_cast at hu h ⊢
      linarith
    · linarith
  have hz : 0 ≤ vm (p+d) := ArithmeticFunction.vonMangoldt_nonneg
  have he : vm p = Real.log p := ArithmeticFunction.vonMangoldt_apply_prime hp
  unfold weight centered
  constructor
  · linarith
  constructor <;> linarith

def keep (P : Finset ℕ) (d : ℕ) := P.filter fun p => ¬(p+d).Prime

theorem after_loss {P : Finset ℕ} {b n i d : ℕ} (hd : d=b*(n+i))
    (hp : ∀ p ∈ P, p.Prime ∧ 4 ≤ p ∧ d ≤ p)
    (h : losses P b n i ≤ logs P/2) :
    logs P / 8 ≤ ∑ p ∈ keep P d, weight d p := by
  have h1 : logs P ≤ losses P b n i + 4*(∑ p ∈ keep P d, weight d p) := by
    unfold logs losses keep
    rw [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hh => ?_
    rw [← hd]
    by_cases ht : (p+d).Prime
    · simp [ht]
    obtain ⟨h2,h3,h4⟩ := hp p hh
    simp only [ht,not_false_eq_true,ite_true,ite_false,zero_add]
    linarith [(gain_prime h2 h3 h4 ht).1]
  linarith

theorem two_intervals {B : ℝ} (hh : ∀ x : ℝ, B ≤ x →
    99*x/100 ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 101*x/100)
    {Y : ℕ} (hy : 6*B ≤ Y) :
    ∃ P Q : Finset ℕ, (Y:ℝ)/100 ≤ logs P ∧ (Y:ℝ)/100 ≤ logs Q ∧
    (∀ p ∈ P, p.Prime ∧ Y ≤ 6*p ∧ 5*p ≤ Y) ∧
    (∀ q ∈ Q, q.Prime ∧ Y ≤ 4*q ∧ 3*q ≤ Y) := by
  let y : ℝ := Y
  have hy0 : 0 ≤ y := by unfold y;positivity
  change 6*B ≤ y at hy
  refine ⟨intervalPrimes (y/6) (y/5),intervalPrimes (y/4) (y/3),?_,?_,?_,?_⟩
  · unfold logs
    rw [theta_window (by linarith)]
    change y/100 ≤ _
    linarith [(hh (y/6) (by linarith)).2,(hh (y/5) (by linarith)).1]
  · unfold logs
    rw [theta_window (by linarith)]
    change y/100 ≤ _
    linarith [(hh (y/4) (by linarith)).2,(hh (y/3) (by linarith)).1]
  · intro p h
    obtain ⟨hp,h1,h2⟩ := (primes_mem (by positivity) (by positivity)).mp h
    unfold y at h1 h2
    exact ⟨hp,by exact_mod_cast (show (Y:ℝ) ≤ 6*p by linarith),by exact_mod_cast (show 5*(p:ℝ) ≤ (Y:ℝ) by linarith)⟩
  · intro q h
    obtain ⟨hq,h1,h2⟩ := (primes_mem (by positivity) (by positivity)).mp h
    unfold y at h1 h2
    exact ⟨hq,by exact_mod_cast (show (Y:ℝ) ≤ 4*q by linarith),by exact_mod_cast (show 3*(q:ℝ) ≤ (Y:ℝ) by linarith)⟩
end BuyiMove
end
end

-- SelectPrimes
section
open Finset
noncomputable section
namespace BuyiMove

theorem pool_keep {Y r : ℕ} {P Q : Finset ℕ} (hY : 64 ≤ Y)
    (hsize : 24*(8*r) ≤ Y)
    (hl : ∀ p ∈ P, p.Prime ∧ Y ≤ 6*p ∧ 5*p ≤ Y)
    (hr : ∀ q ∈ Q, q.Prime ∧ Y ≤ 4*q ∧ 3*q ≤ Y) :
    Pools Y r (keep P (8*r)) (keep Q (8*r)) := by
  have hs : ∀ i ∈ keep P (8*r) ∪ keep Q (8*r),
      i.Prime ∧ 4 ≤ i ∧ 8*r ≤ i ∧ ¬(i+8*r).Prime := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨hp,ha,_⟩ := hl i h1
      exact ⟨hp,by omega,by omega,h2⟩
    · obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨hp,ha,_⟩ := hr i h1
      exact ⟨hp,by omega,by omega,h2⟩
  refine ⟨fun i hi => (hl i (mem_filter.mp hi).1).2,fun i hi => (hr i (mem_filter.mp hi).1).2,
    fun i hi hh => (hs i hi).2.2.2 (hs _ hh).1,?_⟩
  intro i hi
  obtain ⟨hp,h4,hd,hn⟩ := hs i hi
  exact (gain_prime hp h4 hd hn).2

theorem select_primes {T Y n D : ℕ} {B : ℝ} {S : Finset ℕ}
    (hh : ∀ x : ℝ, B ≤ x → 99*x/100 ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 101*x/100)
    (hy : 6*B ≤ Y) (hY : 64 ≤ Y)
    (hp : ∀ p ∈ S, p.Prime ∧ p.Coprime (8*D)) (hm : 16 ≤ mu S)
    (hn : S.card*S.card ≤ n) (hn' : 0 < n) (hz : ∀ p ∈ S, 6*p < Y)
    (hgrid : ∀ i < n, ScaleData T Y (D*(n+i))) :
    ∃ (r : ℕ) (P Q : Finset ℕ), ScaleData T Y r ∧ Pools Y r P Q ∧
      (1:ℝ)/800*Y ≤ ∑ p ∈ P, weight (8*r) p ∧
      (1:ℝ)/800*Y ≤ ∑ q ∈ Q, weight (8*r) q := by
  obtain ⟨P,Q,hP,hQ,hl,hr⟩ := two_intervals hh hy
  have hu : ∀ p ∈ P, ∀ q ∈ S, q < p := by
    intro p p' q q'
    have := hz q q'
    have ht := hl p p'
    omega
  have hv : ∀ p ∈ Q, ∀ q ∈ S, q < p := by
    intro p p' q q'
    have := hz q q'
    have ht := hr p p'
    omega
  have hy' : 0 < Y := by omega
  obtain ⟨i,hi,ha,hb⟩ := common_shift hp hm hn hn' hu hv (lt_of_lt_of_le (by positivity) hP)
    (lt_of_lt_of_le (by positivity) hQ)
  let r := D*(n+i)
  have hg : ScaleData T Y r := hgrid i (mem_range.mp hi)
  have hs := hg.small
  have hd : 8*r=(8*D)*(n+i) := (Nat.mul_assoc _ _ _).symm
  refine ⟨r,keep P (8*r),keep Q (8*r),hg,pool_keep hY hs hl hr,?_,?_⟩
  · have hu' : ∀ p ∈ P, p.Prime ∧ 4 ≤ p ∧ 8*r ≤ p := by
      intro p ht
      obtain ⟨hh',h',_⟩ := hl p ht
      exact ⟨hh',by omega,by omega⟩
    exact le_trans (by linarith only [hP]) (after_loss hd hu' ha)
  · have hv' : ∀ p ∈ Q, p.Prime ∧ 4 ≤ p ∧ 8*r ≤ p := by
      intro p ht
      obtain ⟨hh',h',_⟩ := hr p ht
      exact ⟨hh',by omega,by omega⟩
    exact le_trans (by linarith only [hQ]) (after_loss hd hv' hb)
end BuyiMove
end
end

-- Supply
section
open Finset Filter Topology
noncomputable section
namespace BuyiMove

theorem build_supply : supply := by
  obtain ⟨B,_,hB⟩ := theta_close
  obtain ⟨M,hM⟩ := scale_primes
  obtain ⟨K,hK⟩ := lcm_bound
  refine ⟨1/800,by norm_num,fun T => ?_⟩
  have hh : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => ⌊Real.log (Real.log (n:ℝ))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp hh)
  have h0 : ∀ᶠ Y : ℕ in atTop, 4*(T+16) ≤ Y ∧ 6*B ≤ Y ∧ 256 ≤ Real.log Y ∧
      M+K+1024 ≤ ⌊Real.log (Real.log Y)⌋₊ := by
    exact (eventually_ge_atTop _).and ((tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (6*B))).and ((hh.eventually (eventually_ge_atTop 256)).and
      (hm.eventually (eventually_ge_atTop _))))
  obtain ⟨Y,hbig,hy,hL,hml⟩ := h0.exists
  let m := ⌊Real.log (Real.log Y)⌋₊
  let D := Nat.lcmUpto m
  change M+K+1024 ≤ m at hml
  have hp : 0 < D := Nat.lcmUpto_pos m
  have hy' : 0 < Y := by omega
  obtain ⟨S,Z,hm',hz,hlog,hcard,hset⟩ := hM m (by omega)
  have hD : Real.log D ≤ 3*(m:ℝ)/2 := hK m (by omega)
  have hrm := room (show 1024 ≤ m by omega) (show 0 < Real.log Y by linarith)
    (Nat.floor_le (Real.log_nonneg (by linarith))) hp hz hD hlog
  obtain ⟨n,hn,hz',hl,hu⟩ := choose_length hp hz hrm
  have hdiv : ∀ k ∈ Icc 1 m, k ∣ D := by
    intro k hk
    exact Finset.dvd_lcm (f:=id) hk
  have hg : ∀ i < n, ScaleData T Y (D*(n+i)) :=
    fun i hi => fit_scale hp hn hi hbig hL hdiv hl hu
  have hs : ∀ p ∈ S, p.Prime ∧ p.Coprime (8*D) := by
    intro p hi
    obtain ⟨h1,h2,_⟩ := hset p hi
    exact ⟨h1,coprime_step h1 h2 (by omega)⟩
  have hsmall : ∀ p ∈ S, 6*p < Y := by
    intro p hi
    have hj := (hset p hi).2.2
    have hzn : Z ≤ n := (Nat.le_mul_of_pos_right _ hz).trans hz'
    have hzD : n ≤ D*(n+0) := by simpa using Nat.le_mul_of_pos_left n hp
    have hh' := (hg 0 hn).small
    omega
  refine ⟨Y,?_⟩
  exact select_primes hB hy (by omega) hs hm' ((Nat.mul_le_mul hcard hcard).trans hz') hn hsmall hg
end BuyiMove
end
end

-- FromW
section
open Finset
noncomputable section
namespace BuyiMove

theorem w01_windows (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ interiorBound centered C := by
  obtain ⟨C,hC,h⟩ := Conjectures.TriangleLogSaving.W01 rh
  exact ⟨C,hC,fun n hn => (h n hn).1⟩

theorem of_thick (h : RiemannHypothesis → thick) : X06 :=
  x06_of_primeInput (to_primeInput h w01_windows)

end BuyiMove
end
end

-- Reduce
section
namespace BuyiMove
theorem of_supply (h : supply) : X06 := by
  apply of_thick
  intro rh
  obtain ⟨C,hC,hc⟩ := w01_windows rh
  exact supply_thick hC hc h
end BuyiMove
end

open Finset

theorem Conjectures.TriangleLogSaving.X06 : (open scoped Classical in
RiemannHypothesis →
let E := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
 ∀ h ∈ Finset.Icc 1 N,
 (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
   if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
 B*h*N*(Real.log (2*(N:ℝ)/h))^2
let S := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j
let a : ℕ → ℝ := fun i => ArithmeticFunction.vonMangoldt i - 1
∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ T : ℕ, ∃ N : ℕ, T+16 ≤ N ∧
 let L := Real.log N
 let cnt := fun (f : ℕ → ℝ) (d r : ℕ) (w : ℝ) =>
  ((Finset.Icc 1 N).filter fun i => i % d = r ∧ f i = w).card
 ∃ σ : Equiv.Perm (Fin N), ∃ b : ℕ → ℝ,
 (∀ i : Fin N, Nat.dist i.val (σ i).val ≤ ⌊L^2⌋₊ ∧ b (i.val+1) = a ((σ i).val+1)) ∧
 (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ r < d, ∀ w, cnt a d r w = cnt b d r w) ∧
 E B N b ∧ c*N*L^2 ≤ |S N b-S N a|) := by
  exact BuyiMove.of_supply BuyiMove.build_supply
