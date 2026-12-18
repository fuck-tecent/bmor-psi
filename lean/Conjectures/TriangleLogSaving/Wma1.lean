import Mathlib
open Finset
open scoped Classical
namespace Ternary
abbrev Seq := ℕ → ℝ
def S (a : Seq) (N t : ℕ) :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def P (a : Seq) (N : ℕ) :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
def C (a : Seq) (N k : ℕ) := ∑ i ∈ Icc 1 (N-k), a i*a (i+k)
def ok (a : Seq) (N : ℕ) :=
  a 1 = 1 ∧ a N = 1 ∧ (∑ i ∈ Icc 1 N, a i) = 0 ∧
  ∀ i ∈ Icc 1 N, a i = -1 ∨ a i = 0 ∨ a i = 1
def free (N : ℕ) (a b : Seq) :=
 (∑ i ∈ Icc 1 N, (i:ℝ)*a i) = (∑ i ∈ Icc 1 N, (i:ℝ)*b i) ∧
 ∀ k < N, C a N k = C b N k
def J (N : ℕ) {r : ℕ} (v : Fin r → ℕ) :=
 (Icc 1 N).filter fun x => ∀ i, x + v i ≤ N
def Corr (N : ℕ) (a : Seq) {r : ℕ} (v : Fin r → ℕ) :=
 ∑ x ∈ J N v, a x * ∏ i, a (x+v i)
def Same (N g : ℕ) (a b : Seq) :=
 ∀ r : ℕ, 2 ≤ r → ∀ v : Fin r → ℕ, (∀ i, v i + g < N) →
 Corr N a v = Corr N b v
def Fail (g : ℕ) := ∀ X : ℕ, ∃ N ≥ max X (g+2), ∃ a b : Seq,
 ok a N ∧ ok b N ∧ free N a b ∧ P a N ≠ P b N ∧ Same N g a b

section Build
def L (d : ℕ) := 2*d+6
def u (h i : ℕ) : ℝ :=
 (if i = h+1 then 1 else 0) - (if i = h+2 then 1 else 0) -
 (if i = h+3 then 1 else 0) + (if i = h+5 then 1 else 0)
def W (d m i : ℕ) := u 0 i + u m i + u (2*d+1) i
def dot (f : Seq) (h : ℕ) := f (h+1)-f (h+2)-f (h+3)+f (h+5)
variable {d m : ℕ}

lemma uz {i h : ℕ} (hi : i ≤ h ∨ h+5 < i) : u h i = 0 := by
  simp [u,show i ≠ h+1 by omega,show i ≠ h+2 by omega,show i ≠ h+3 by omega,
    show i ≠ h+5 by omega]

lemma usum {N h : ℕ} (hN : h+5 ≤ N) (f : Seq) :
    ∑ x ∈ Icc 1 N, u h x * f x = dot f h := by
  simp only [u,dot,add_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_sub_distrib,sum_ite_eq',mem_Icc]
  split_ifs <;> first | rfl | omega

lemma wsum (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) (f : Seq) :
    ∑ x ∈ Icc 1 (L d), W d m x * f x = dot f 0 + dot f m + dot f (2*d+1) := by
  unfold L
  simp only [W,add_mul,sum_add_distrib]
  rw [usum (by omega),usum (by omega),usum (by omega)]

lemma well (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) : ok (W d m) (L d) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [W,uz (h:=m) (by omega),uz (h:=2*d+1) (by omega)]
    norm_num [u]
  · unfold L
    rw [W,uz (h:=0) (by omega),uz (h:=m) (by omega)]
    norm_num [u]
  · simpa [dot] using wsum hd hm (fun _ => 1)
  · have ht (i h : ℕ) : u h i = -1 ∨ u h i = 0 ∨ u h i = 1 := by
      unfold u
      split_ifs <;> first | omega | norm_num
    intro i _
    rw [W]
    by_cases hi : i ≤ m
    · rw [uz (h:=m) (by omega),uz (h:=2*d+1) (by omega),add_zero,add_zero]
      exact ht _ _
    by_cases hi' : i ≤ 2*d+1
    · rw [uz (h:=0) (by omega),uz (h:=2*d+1) (by omega),zero_add,add_zero]
      exact ht _ _
    rw [uz (h:=0) (by omega),uz (h:=m) (by omega),zero_add,zero_add]
    exact ht _ _

lemma wz {i : ℕ} (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) (hi : L d < i) :
    W d m i = 0 := by
  unfold L at hi
  rw [W,uz (by omega),uz (by omega),uz (by omega),add_zero,add_zero]

lemma score (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) {r : ℕ} (v : Fin r → ℕ) :
    Corr (L d) (W d m) v =
      dot (fun x => ∏ i, W d m (x+v i)) 0 + dot (fun x => ∏ i, W d m (x+v i)) m +
      dot (fun x => ∏ i, W d m (x+v i)) (2*d+1) := by
  unfold Corr J
  rw [← wsum hd hm]
  apply sum_subset (filter_subset _ _)
  intro i hi hj
  obtain ⟨j,h⟩ := not_forall.mp (fun he => hj (mem_filter.mpr ⟨hi,he⟩))
  rw [prod_eq_zero (mem_univ j) (wz hd hm (by omega)), mul_zero]

lemma tail (_hd : 12 ≤ d) {i : ℕ} (hi : d+6 < i) : W d d i = W d (d+1) i := by
  rw [W,W,uz (h:=d) (by omega),uz (h:=d+1) (by omega)]

lemma adj (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) {i : ℕ} (h : i ≤ 2*d+1) :
    W d m i = W d (2*d+1-m) (2*d+1-m+i) := by
  rw [W,W,uz (h:=2*d+1) (by omega),uz (h:=0) (i:=2*d+1-m+i) (by omega)]
  simp only [zero_add,add_zero,u]
  have he (k : ℕ) : (2*d+1-m+i = 2*d+1-m+k) ↔ i=k := by omega
  have he' (k : ℕ) : (2*d+1-m+i = 2*d+1+k) ↔ i=m+k := by omega
  simp only [he,he']

lemma dotPair {f q : Seq} (a b : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ 5 → f (a+i) = q (b+i)) : dot f a = dot q b := by
  unfold dot
  rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide),h 5 (by decide) (by decide)]

lemma same_scores (hd : 12 ≤ d) {r : ℕ} (v : Fin r → ℕ)
    (hv : ∀ i, v i + 9 < L d) :
    Corr (L d) (W d d) v = Corr (L d) (W d (d+1)) v := by
  rw [score hd (Or.inl rfl), score hd (Or.inr rfl),add_comm (dot _ 0)]
  congr 1
  · congr 1
    · symm
      apply dotPair
      intro i _ hi
      apply prod_congr rfl
      intro j _
      have x := hv j
      unfold L at x
      simpa only [zero_add,show 2*d+1-(d+1)=d by omega,add_assoc] using
        adj hd (Or.inr rfl) (i := i+v j) (by omega)
    · apply dotPair
      intro i _ hi
      apply prod_congr rfl
      intro j _
      have x := hv j
      unfold L at x
      simpa only [zero_add,show 2*d+1-d=d+1 by omega,add_assoc] using
        adj hd (Or.inl rfl) (i := i+v j) (by omega)
  · apply dotPair
    intro i _ _
    apply prod_congr rfl
    intro j _
    exact tail hd (by omega)

lemma cost_one (a : Seq) (n k : ℕ) : C a n k = Corr n a (fun _ : Fin 1 => k) := by
  have he : J n (fun _ : Fin 1 => k) = Icc 1 (n-k) := by
    ext i
    simp [J]
    omega
  simp [Corr, he, C]

lemma freely (hd : 12 ≤ d) : free (L d) (W d d) (W d (d+1)) := by
  constructor
  · have h (m : ℕ) (hm : m = d ∨ m = d+1) :
        (∑ i ∈ Icc 1 (L d), (i:ℝ) * W d m i) = 3 := by
      simp_rw [mul_comm (_ : ℝ) (W _ _ _)]
      rw [wsum hd hm (fun i => (i:ℝ))]
      unfold dot
      push_cast
      ring
    exact (h _ (Or.inl rfl)).trans (h _ (Or.inr rfl)).symm
  intro k hk
  by_cases small : k+9 < L d
  · rw [cost_one,cost_one]
    exact same_scores hd _ (fun _ => small)
  unfold C
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  unfold L at hi small
  rw [tail hd (i:=i+k) (by omega)]
  have h : W d d i = W d (d+1) i := by
    rw [W,W,uz (h:=d) (by omega),uz (h:=d+1) (by omega)]
  rw [h]

def run (a : Seq) (n t : ℕ) := ∑ i ∈ Icc 1 (min n t), a i

lemma run_empty {a : Seq} {n : ℕ} : run a n 0 = 0 := by simp [run]

lemma sexpand (a : Seq) (n t : ℕ) :
    S a n t = ∑ i ∈ Icc 1 n, a i * run a n (t-i) := by
  apply sum_subset
  · intro i h; simp only [mem_Icc] at *; omega
  · intro i h h'
    simp only [mem_Icc] at h h'
    simp [show t-i=0 by omega]

def step (t : ℕ) : ℝ := (if 1 ≤ t then 1 else 0) - (if 2 ≤ t then 1 else 0) -
  (if 3 ≤ t then 1 else 0) + (if 5 ≤ t then 1 else 0)
def wave (t : ℕ) := step (t-1)-step (t-2)-step (t-3)+step (t-5)

lemma urun {h n : ℕ} (hn : h+5 ≤ n) (t : ℕ) :
    run (u h) n t = step (t-h) := by
  simp only [run,u,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_Icc,step]
  have hh (j : ℕ) (h1 : 1 ≤ j) (h5 : j ≤ 5) :
      (1 ≤ h+j ∧ h+j ≤ min n t) ↔ j ≤ t-h := by omega
  simp only [hh 1 (by decide) (by decide),hh 2 (by decide) (by decide),
      hh 3 (by decide) (by decide),hh 5 (by decide) (by decide)]

lemma wrun (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) (t : ℕ) :
    run (W d m) (L d) t = step (t-0)+step (t-m)+step (t-(2*d+1)) := by
  simp only [run,W,sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (urun (by unfold L; omega) t)
    (urun (by unfold L; omega) t)) (urun (by unfold L; omega) t)

lemma wdot (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) (t h : ℕ) :
    dot (fun i => run (W d m) (L d) (t-i)) h =
    wave (t-h)+wave (t-(h+m))+wave (t-(h+(2*d+1))) := by
  simp only [dot,wrun hd hm,wave]
  have hh (j k : ℕ) : t-(h+j)-k = t-(h+k)-j := by omega
  rw [hh 1 0,hh 2 0,hh 3 0,hh 5 0,hh 1 m,hh 2 m,hh 3 m,hh 5 m,
    hh 1 (2*d+1),hh 2 (2*d+1),hh 3 (2*d+1),hh 5 (2*d+1)]
  simp only [add_zero]
  ring

lemma formula (hd : 12 ≤ d) (hm : m = d ∨ m = d+1) (t : ℕ) :
    S (W d m) (L d) t =
    wave t+2*wave (t-m)+(wave (t-(2*m))+2*wave (t-(2*d+1)))+
    2*wave (t-(m+(2*d+1)))+wave (t-(4*d+2)) := by
  rw [sexpand,wsum hd hm,wdot hd hm,wdot hd hm,wdot hd hm]
  rw [show m+m=2*m by omega,show 2*d+1+(2*d+1)=4*d+2 by omega,add_comm (2*d+1) m]
  simp only [Nat.sub_zero,zero_add]
  ring

lemma vanish {x : ℕ} (h : x < 2 ∨ 9 < x) : wave x = 0 := by
  rcases h with h|h
  · interval_cases x <;> norm_num [wave,step]
  by_cases ht : x = 10
  · subst x; norm_num [wave,step]
  have he (k : ℕ) (hk : k ≤ 5) : step (x-k) = 0 := by
    simp [step,show 1 ≤ x-k by omega,show 2 ≤ x-k by omega,show 3 ≤ x-k by omega,
      show 5 ≤ x-k by omega]
  simp [wave,he 1 (by decide),he 2 (by decide),he 3 (by decide),he 5 (by decide)]

lemma small_wave (x : ℕ) : |wave x| ≤ 3 := by
  by_cases h : x ≤ 9
  · interval_cases x <;> norm_num [wave,step]
  rw [vanish (by omega)]
  norm_num

lemma center (i : ℕ) : |wave (i-2) + 2*wave (i-1)| ≤ 6 := by
  by_cases hi : i ≤ 11
  · interval_cases i <;> norm_num [wave,step]
  rw [vanish (x:=i-2) (by omega),vanish (x:=i-1) (by omega)]
  norm_num

lemma high (hd : 12 ≤ d) : 7 ≤ P (W d d) (L d) := by
  have hh : 2*d+7 ∈ range (2*L d+1) := mem_range.mpr (by unfold L;omega)
  apply le_trans _ (le_sup' (fun t => |S (W d d) (L d) t|) hh)
  rw [formula hd (Or.inl rfl)]
  rw [vanish (x:=2*d+7) (by omega),vanish (x:=2*d+7-d) (by omega),
    show 2*d+7-2*d=7 by omega,show 2*d+7-(2*d+1)=6 by omega,
    show 2*d+7-(d+(2*d+1))=0 by omega,show 2*d+7-(4*d+2)=0 by omega]
  norm_num [wave,step]

lemma low (hd : 12 ≤ d) : P (W d (d+1)) (L d) ≤ 6 := by
  apply sup'_le
  intro t _
  rw [formula hd (Or.inr rfl)]
  have bnd (i) : |wave i| ≤ 6 := (small_wave i).trans (by norm_num)
  have bnd' (i) : |2*wave i| ≤ 6 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [small_wave i]
  have vv (i) (h : t ≤ i+1 ∨ i+9 < t) : wave (t-i) = 0 := vanish (by omega)
  by_cases ht : t ≤ 9
  · rw [vv (d+1) (by omega),vv (2*(d+1)) (by omega),vv (2*d+1) (by omega),
      vv (d+1+(2*d+1)) (by omega),vv (4*d+2) (by omega)]
    simpa using bnd t
  rw [vanish (x:=t) (by omega)]
  by_cases ht' : t ≤ d+10
  · rw [vv (2*(d+1)) (by omega),vv (2*d+1) (by omega),
      vv (d+1+(2*d+1)) (by omega),vv (4*d+2) (by omega)]
    simpa using bnd' (t-(d+1))
  rw [vv (d+1) (by omega)]
  by_cases ht'' : t ≤ 2*d+11
  · rw [vv (d+1+(2*d+1)) (by omega),vv (4*d+2) (by omega)]
    simpa [show 2*(d+1)=2*d+2 by omega,Nat.sub_sub] using center (t-2*d)
  rw [vv (2*(d+1)) (by omega),vv (2*d+1) (by omega)]
  by_cases ht3 : t ≤ 3*d+11
  · rw [vv (4*d+2) (by omega)]
    simpa using bnd' (t-(d+1+(2*d+1)))
  rw [vv (d+1+(2*d+1)) (by omega)]
  simpa using bnd (t-(4*d+2))

theorem construct {g : ℕ} (hg : 9 ≤ g) : Fail g := by
  intro X
  let d := X+g+12
  have hd : 12 ≤ d := by unfold d; omega
  refine ⟨L d,by unfold L d; omega,W d d, W d (d+1),well hd (Or.inl rfl),
    well hd (Or.inr rfl),freely hd,?_,?_⟩
  · linarith [high hd,low hd]
  · intro r _ v hv
    exact same_scores hd v fun i => by have := hv i;omega
end Build

section Recovery
variable {A B : Seq} {D h s k : ℕ}
def T (D : ℕ) := range (D+1)
@[simp] lemma mt {i : ℕ} : i ∈ T D ↔ i ≤ D := by simp [T]
def mass (A : Seq) (D : ℕ) := ∑ i ∈ T D, A i
def moment (A : Seq) (D : ℕ) := ∑ i ∈ T D, (i:ℝ)*A i
def pair (A : Seq) (D s : ℕ) := ∑ i ∈ T s, A i * A (D-s+i)
def tri (A : Seq) (D s j : ℕ) := ∑ i ∈ T s, A i * A (D-s+i) * A (i+j)
def turn (A : Seq) (D : ℕ) : Seq := fun i => A (D-i)
def Q (A : Seq) (D t : ℕ) :=
  ∑ i ∈ T D, ∑ j ∈ T D, if i+j+2 ≤ t then A i*A j else 0
def peak (A : Seq) (D : ℕ) :=
  (range (2*(D+1)+1)).sup' (by simp) (fun t => |Q A D t|)
def valid (A : Seq) (D : ℕ) :=
 A 0 = 1 ∧ A D = 1 ∧ mass A D = 0 ∧
 ∀ i ≤ D, A i = -1 ∨ A i = 0 ∨ A i = 1
structure Data (A B : Seq) (D : ℕ) : Prop where
  big : 200 ≤ D
  va : valid A D
  vb : valid B D
  mom : moment A D = moment B D
  p : ∀ s ≤ D, pair A D s = pair B D s
  t : ∀ s ≤ D, 8 ≤ s → ∀ j ≤ D-s, tri A D s j = tri B D s j
lemma Data.flip (e : Data A B D) : Data B A D :=
  ⟨e.big,e.vb,e.va,e.mom.symm,fun i h => (e.p i h).symm,
    fun i h u j v => (e.t i h u j v).symm⟩

lemma swap_sum (f : Seq) (D : ℕ) : ∑ i ∈ T D, f (D-i) = ∑ i ∈ T D, f i := by
  simpa [T] using sum_range_reflect f (D+1)

lemma pair_rev (A : Seq) (hs : s ≤ D) : pair (turn A D) D s = pair A D s := by
  unfold pair turn
  rw [← swap_sum (fun i => A i * A (D-s+i)) s]
  apply sum_congr rfl
  intro i hi
  rw [mt] at hi
  rw [show D-(D-s+i)=s-i by omega,show D-s+(s-i)=D-i by omega,mul_comm]

lemma complement {t : ℕ} (e : valid A D) (ht : t ≤ 2*(D+1)) :
    Q (turn A D) D t = - Q A D (2*(D+1)+1-t) := by
  unfold Q turn
  rw [← swap_sum _ D]
  apply eq_neg_of_add_eq_zero_left
  have hz : ∑ i ∈ T D, ∑ j ∈ T D, A i*A j = 0 := by
    simp_rw [← mul_sum, show (∑ j ∈ T D, A j) = 0 from e.2.2.1, mul_zero,sum_const_zero]
  refine Eq.trans ?_ hz
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mt] at hi
  rw [← swap_sum (fun j => if D-i+j+2 ≤ t then A (D-(D-i))*A (D-j) else 0) D,
     ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mt] at hj
  rw [show D-(D-i)=i by omega,show D-(D-j)=j by omega]
  split_ifs <;> first | omega | simp

lemma peak_rev (e : valid A D) : peak (turn A D) D = peak A D := by
  apply le_antisymm
  · apply sup'_le
    intro t ht
    rw [mem_range] at ht
    by_cases h : t=0
    · subst t
      exact le_trans (b:=|Q A D 0|) (by simp [Q]) (le_sup' (fun x => |Q A D x|) (mem_range.mpr ht))
    rw [complement e (by omega),abs_neg]
    exact le_sup' (fun x => |Q A D x|) (mem_range.mpr (by omega))
  apply sup'_le
  intro t ht
  rw [mem_range] at ht
  by_cases h : t=0
  · subst t
    exact le_trans (b:=|Q (turn A D) D 0|) (by simp [Q]) (le_sup' (fun x => |Q (turn A D) D x|) (mem_range.mpr ht))
  apply le_trans _ (le_sup' (fun x => |Q (turn A D) D x|)
      (mem_range.mpr (show 2*(D+1)+1-t < 2*(D+1)+1 by omega)))
  rw [complement e (by omega),abs_neg,show 2*(D+1)+1-(2*(D+1)+1-t)=t by omega]

lemma peak_congr (he : ∀ i ≤ D, A i = B i) : peak A D = peak B D := by
  have hq (t) : Q A D t = Q B D t := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [he _ (mt.mp hi),he _ (mt.mp hj)]
  simp only [peak,hq]

def Agree (A B : Seq) (D h : ℕ) := ∀ i < h, A i = B i ∧ A (D-i) = B (D-i)

lemma ends (e : valid A D) (f : valid B D) (hs : 0 < s) (hd : s ≤ D)
    (p : pair A D s = pair B D s) (a : Agree A B D s) :
    A (D-s)+A s = B (D-s)+B s := by
  have he : ∀ i < s-1, A (i+1)*A (D-s+(i+1)) = B (i+1)*B (D-s+(i+1)) := by
    intro i hi
    rw [(a _ (by omega : i+1<s)).1,show D-s+(i+1)=D-(s-(i+1)) by omega,
      (a _ (by omega : s-(i+1)<s)).2]
  unfold pair T at p
  rw [sum_range_succ,sum_range_succ,show D-s+s=D by omega,e.2.1,f.2.1,
      show s=s-1+1 by omega] at p
  simp only [sum_range_succ',Nat.add_zero,e.1,f.1,one_mul,mul_one] at p
  have hx : (∑ i ∈ range (s-1), A (i+1)*A (D-(s-1+1)+(i+1))) =
      ∑ i ∈ range (s-1), B (i+1)*B (D-(s-1+1)+(i+1)) := by
    rw [show s-1+1=s by omega]
    exact sum_congr rfl (fun i hi => he _ (mem_range.mp hi))
  rw [hx,show s-1+1=s by omega] at p
  linarith

lemma mirror (e : Data A B D) (hh : 0<h) (hd : h≤D)
    (hx : ∀ i<h, A i = B (D-i) ∧ A (D-i) = B i)
    (sh : ∀ i ≤ D-h, A (h+i) = B i) : peak A D = peak B D := by
  have v : valid (turn B D) D := by
    refine ⟨by simpa [turn] using e.vb.2.1,by simp [turn,e.vb.1],?_,?_⟩
    · exact (swap_sum B D).trans e.vb.2.2.1
    · intro i _
      exact e.vb.2.2.2 _ (by omega)
  have ha (s : ℕ) (hs : s ≤ D) : A s = B (D-s) ∧ A (D-s) = B s := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      by_cases sm : s<h
      · exact hx _ sm
      have a : Agree A (turn B D) D s := by
        intro i hi
        simpa [turn,show D-(D-i)=i by omega] using ih i hi (by omega)
      have b := ends e.va v (by omega) hs ((e.p s hs).trans (pair_rev _ hs).symm) a
      simp only [turn,show D-(D-s)=s by omega] at b
      have u := sh (s-h) (by omega)
      rw [show h+(s-h)=s by omega] at u
      have w := sh (D-s) (by omega)
      rw [show h+(D-s)=D-(s-h) by omega,(ih (s-h) (by omega) (by omega)).2] at w
      exact ⟨u.trans w,by linarith⟩
  exact (peak_congr (A:=A) (B:=turn B D) (fun i hi => (ha i hi).1)).trans (peak_rev e.vb)

lemma no_weight (e : Data A B D) (hd : h+h ≤ D)
    (a : Agree A B D h) (na : A h ≠ B h)
    (hs : 8 ≤ s) (hl : s < h) (i : ℕ) (hi : i ≤ s) : A i*A (D-s+i) = 0 := by
  by_contra hn
  let F := (T s).filter (fun k => A k*A (D-s+k) ≠ 0)
  have hf : F.Nonempty := ⟨i,mem_filter.mpr ⟨mt.mpr hi,hn⟩⟩
  let m := F.max' hf
  have hm := F.max'_mem hf
  change m ∈ F at hm
  obtain ⟨hm,hne⟩ := mem_filter.mp hm
  rw [mt] at hm
  have eq : (∑ k ∈ T s, A k*A (D-s+k)*(A (k+(h-m))-B (k+(h-m)))) = 0 := by
    simp_rw [mul_sub,sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine (e.t s (by omega) hs (h-m) (by omega)).trans ?_
    apply sum_congr rfl
    intro k hk
    rw [mt] at hk
    rw [(a k (by omega)).1,show D-s+k=D-(s-k) by omega,(a (s-k) (by omega)).2]
  rw [sum_eq_single_of_mem m (mt.mpr hm) ?_,show m+(h-m)=h by omega] at eq
  · exact (mul_ne_zero hne (sub_ne_zero.mpr na)) eq
  intro k hk hkm
  by_cases he : A k*A (D-s+k)=0
  · rw [he,zero_mul]
  have hle : k ≤ m := F.le_max' _ (mem_filter.mpr ⟨hk,he⟩)
  rw [(a (k+(h-m)) (by omega)).1,sub_self,mul_zero]

def Gap (A : Seq) (D h u : ℕ) := ∀ i, u ≤ i → i < h → A i = 0 ∧ A (D-i) = 0

lemma gap8 (e : Data A B D) (hd : h+h ≤ D)
    (a : Agree A B D h) (na : A h ≠ B h) : Gap A D h 8 := by
  intro i hi hl
  have e0 := no_weight e hd a na hi hl 0 (by omega)
  have ei := no_weight e hd a na hi hl i (by omega)
  simp only [e.va.1,one_mul,Nat.add_zero] at e0
  rw [show D-i+i=D by omega,e.va.2.1,mul_one] at ei
  exact ⟨ei,e0⟩

lemma tri_edge (e : valid A D) (hd : h+h ≤ D) (hl : 15 ≤ h)
    (u : Gap A D h 8) (j : ℕ) :
    tri A D h j = A (D-h)*A j + A h*A (h+j) := by
  unfold tri T
  rw [sum_range_succ, show D-h+h=D by omega,e.2.1,mul_one]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [e.1]
  intro i hi hn
  rw [mem_range] at hi
  by_cases h8 : 8 ≤ i
  · rw [(u i h8 hi).1,zero_mul,zero_mul]
  rw [show D-h+i=D-(h-i) by omega,(u (h-i) (by omega) (by omega)).2,mul_zero,zero_mul]

lemma aligned (e : Data A B D) (hd : h+h ≤ D) (hl : 15 ≤ h)
    (a : Agree A B D h) (na : B h < A h) :
    ∀ j ≤ D-h, A (h+j) = B j := by
  have u := gap8 e hd a na.ne'
  have z := gap8 e.flip hd (fun i hi => ⟨(a i hi).1.symm,(a i hi).2.symm⟩) na.ne
  have eq := ends e.va e.vb (by omega) (by omega : h ≤ D) (e.p _ (by omega)) a
  have te (j) (hj : j ≤ D-h) := e.t h (by omega) (by omega) j hj
  simp_rw [tri_edge e.va hd hl u, tri_edge e.vb hd hl z] at te
  have t0 := te 0 (by omega)
  have tl := te (D-h) (by omega)
  simp only [Nat.add_zero,e.va.1,e.vb.1,mul_one] at t0
  rw [show h+(D-h)=D by omega,e.va.2.1,e.vb.2.1,mul_one,mul_one] at tl
  have aa : A h = 1 ∧ B h = 0 := by
    rcases e.va.2.2.2 h (by omega) with l|l|l <;>
      rcases e.vb.2.2.2 h (by omega) with r|r|r <;> rw [l,r] at t0 <;>
      constructor <;> linarith
  have bb : A (D-h) = 0 ∧ B (D-h) = 1 := by
    have ne : A (D-h) < B (D-h) := by linarith
    rcases e.va.2.2.2 (D-h) (by omega) with l|l|l <;>
      rcases e.vb.2.2.2 (D-h) (by omega) with r|r|r <;> rw [l,r] at tl <;>
      constructor <;> linarith
  intro j hj
  simpa [aa.1,aa.2,bb.1,bb.2] using te j hj

lemma peel (e : valid A D) (hl : 15 ≤ h) (hd : h+h ≤ D) (hk : k ≤ 7)
    (u : Gap A D h (k+1)) :
    pair A D (D-k) = A k + ∑ i ∈ T (D-h-k), A (h+i)*A (h+(k+i)) := by
  unfold pair T
  rw [show D-(D-k)=k by omega,show D-k+1=h+(D-h-k+1) by omega,sum_range_add]
  congr 1
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [e.1]
    intro i hi hn
    rw [mem_range] at hi
    by_cases hki : k < i
    · rw [(u i hki hi).1,zero_mul]
    rw [(u (k+i) (by omega) (by omega)).1,mul_zero]
  apply sum_congr rfl
  intro i _
  rw [show k+(h+i)=h+(k+i) by omega]

lemma valid_turn (v : valid A D) : valid (turn A D) D := by
  refine ⟨by simpa [turn] using v.2.1,by simp [turn,v.1],?_,?_⟩
  · exact (swap_sum A D).trans v.2.2.1
  · intro i _
    exact v.2.2.2 _ (by omega)

lemma extra_gap (e : Data A B D) (hd : h+h ≤ D) (hl : 15 ≤ h)
    (a : Agree A B D h) (na : A h ≠ B h)
    (sh : ∀ i ≤ D-h, A (h+i) = B i)
    (hk : k ≤ 7) (hu : 4 ≤ k) (u : Gap A D h (k+1)) : Gap A D h k := by
  have z : Gap (turn B D) D h (k+1) := by
    intro i hi hj
    simp only [turn,show D-(D-i)=i by omega,← (a _ hj).1,← (a _ hj).2]
    exact (u i hi hj).symm
  have pe := (e.p (D-k) (by omega)).trans (pair_rev B (by omega : D-k≤D)).symm
  rw [peel e.va hl hd hk u,peel (valid_turn e.vb) hl hd hk z] at pe
  have eq : (∑ i ∈ T (D-h-k), A (h+i)*A (h+(k+i))) =
      ∑ i ∈ T (D-h-k), turn B D (h+i)*turn B D (h+(k+i)) := by
    rw [← swap_sum (fun i => turn B D (h+i)*turn B D (h+(k+i))) _]
    apply sum_congr rfl
    intro i hi
    rw [mt] at hi
    rw [sh i (by omega),sh (k+i) (by omega)]
    simp only [turn,show D-(h+(D-h-k-i))=k+i by omega,
      show D-(h+(k+(D-h-k-i)))=i by omega,mul_comm]
  rw [eq,add_left_inj,turn,← (a k (by omega)).2] at pe
  have w := no_weight e hd a na (by omega : 8 ≤ k+k) (by omega) k (by omega)
  rw [show D-(k+k)+k=D-k by omega,← pe] at w
  have hz := mul_self_eq_zero.mp w
  intro i hi hi'
  rcases hi.eq_or_lt with rfl|l
  · exact ⟨hz,pe.symm.trans hz⟩
  exact u i l hi'

lemma part4 (hd : h+h ≤ D) (hl : 15 ≤ h) (u : Gap A D h 4) (f : Seq) :
    (∑ i ∈ T D, A i*f i) = A 0*f 0+A 1*f 1+A 2*f 2+A 3*f 3+
      ∑ i ∈ T (D-h), A (h+i)*f (h+i) := by
  unfold T
  rw [show D+1=h+(D-h+1) by omega,sum_range_add]
  congr 1
  have he : (∑ i ∈ range 4, A i*f i) = ∑ i ∈ range h, A i*f i := by
    apply sum_subset (range_mono (by omega))
    intro i hi h'
    rw [(u i (by simp at *;omega) (mem_range.mp hi)).1,zero_mul]
  rw [← he]
  simp [sum_range_succ]

lemma edges4 (e : Data A B D) (hd : h+h ≤ D) (hl : 15 ≤ h)
    (a : Agree A B D h) (u : Gap A D h 4)
    (sh : ∀ i ≤ D-h, A (h+i) = B i) :
    A 1 = -1 ∧ A 2 = -1 ∧ A 3 = 1 ∧ B (D-1) = -1 ∧ B (D-2) = -1 ∧ B (D-3) = 1 := by
  have z : Gap (turn B D) D h 4 := by
    intro i hi hj
    simp only [turn,show D-(D-i)=i by omega,← (a _ hj).1,← (a _ hj).2]
    exact (u i hi hj).symm
  have aa (f : Seq) : (∑ i ∈ T D, A i*f i) =
      f 0+A 1*f 1+A 2*f 2+A 3*f 3+∑ i ∈ T (D-h), B i*f (h+i) := by
    rw [part4 hd hl u,e.va.1,one_mul]
    congr 1
    exact sum_congr rfl fun i hi => by rw [sh i (mt.mp hi)]
  have bb (f : Seq) : (∑ i ∈ T D, B i*f i) =
      f D+B (D-1)*f (D-1)+B (D-2)*f (D-2)+B (D-3)*f (D-3)+
      ∑ i ∈ T (D-h), B i*f i := by
    rw [← swap_sum _ D]
    rw [show (∑ i ∈ T D, B (D-i)*f (D-i)) =
      (∑ i ∈ T D, turn B D i*(fun j => f (D-j)) i) by rfl,part4 hd hl z]
    simp only [turn,Nat.sub_zero,e.vb.2.1,one_mul]
    congr 1
    rw [← swap_sum (fun i => B i * f i) _]
    exact sum_congr rfl fun i hi => by rw [show D-(h+i)=D-h-i by omega]
  have asu := aa (fun _ => 1)
  have bsu := bb (fun _ => 1)
  simp only [mul_one] at asu bsu
  change mass A D = _ + mass B (D-h) at asu
  change mass B D = _ + mass B (D-h) at bsu
  rw [e.va.2.2.1] at asu
  rw [e.vb.2.2.1] at bsu
  have mom : (∑ i ∈ T D, A i*(i:ℝ)) = (∑ i ∈ T D, B i*(i:ℝ)) := by
    simpa only [moment,mul_comm] using e.mom
  rw [aa,bb] at mom
  simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub (show 1≤D by omega),Nat.cast_sub (show 2≤D by omega),
    Nat.cast_sub (show 3≤D by omega),mul_add,sum_add_distrib,← sum_mul] at mom
  change _ + (mass B (D-h)*(h:ℝ) + _) = _ at mom
  let X := 1+A 1+A 2+A 3
  have he : X = 1+B (D-1)+B (D-2)+B (D-3) := by unfold X; linarith
  have hm : A 1+2*A 2+3*A 3 + B (D-1)+2*B (D-2)+3*B (D-3) = ((D:ℝ)+h)*X := by
    have h1 : mass B (D-h) = -X := by unfold X;linarith
    rw [h1] at mom
    linear_combination mom - (D:ℝ)*he
  have bnd (v : Seq) (hv : valid v D) (i) (hi : i ≤ D) : -1 ≤ v i ∧ v i ≤ 1 := by
    rcases hv.2.2.2 _ hi with t|t|t <;> rw [t] <;> norm_num
  have a1 := bnd A e.va 1 (by omega)
  have a2 := bnd A e.va 2 (by omega)
  have a3 := bnd A e.va 3 (by omega)
  have b1 := bnd B e.vb (D-1) (by omega)
  have b2 := bnd B e.vb (D-2) (by omega)
  have b3 := bnd B e.vb (D-3) (by omega)
  have ht : (200:ℝ) ≤ (D:ℝ)+h := by exact_mod_cast (show 200 ≤ D+h by have := e.big; omega)
  have small : -1 < X ∧ X < 1 := by
    constructor
    · by_contra! hw
      linarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ D+(h:ℝ) by linarith)]
    by_contra! hw
    linarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ D+(h:ℝ) by linarith)]
  have hz : X = 0 := by
    unfold X at small ⊢
    rcases e.va.2.2.2 1 (by omega) with r|r|r <;>
      rcases e.va.2.2.2 2 (by omega) with t|t|t <;>
      rcases e.va.2.2.2 3 (by omega) with l|l|l <;>
      rw [r,t,l] at small ⊢ <;> norm_num at small <;> norm_num
  rw [hz,mul_zero] at hm
  have hh : 1+A 1+A 2+A 3 = 0 := hz
  rw [hz] at he
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma interior (e : Data A B D) (hd : h+h ≤ D) (hl : 15 ≤ h)
    (a : Agree A B D h) (na : B h < A h) : peak A D = peak B D := by
  have sh := aligned e hd hl a na
  have ex := fun k => @extra_gap A B D h k e hd hl a na.ne' sh
  have u := ex 4 (by decide) (by decide) (ex 5 (by decide) (by decide)
    (ex 6 (by decide) (by decide) (ex 7 (by decide) (by decide) (gap8 e hd a na.ne'))))
  obtain ⟨x,y,z,l,m,n⟩ := edges4 e hd hl a u sh
  apply mirror e (by omega) (by omega) _ sh
  intro i hi
  have eq : A i = B (D-i) := by
    by_cases hi' : i ≤ 3
    · interval_cases i <;> simp [x,y,z,l,m,n,e.va.1,e.vb.2.1]
    rw [← (a i hi).2,(u i (by omega) hi).1,(u i (by omega) hi).2]
  exact ⟨eq,((a i hi).2.trans eq.symm).trans (a i hi).1⟩

lemma reduce (e : Data A B D)
    (edge : ∀ h < 15, A h ≠ B h → peak A D = peak B D) : peak A D = peak B D := by
  by_cases he : ∀ i ≤ D, A i = B i
  · exact peak_congr he
  push Not at he
  have ex : ∃ j, j ≤ D ∧ (A j ≠ B j ∨ A (D-j) ≠ B (D-j)) := by
    obtain ⟨i,hi,ne⟩ := he
    exact ⟨i,hi,Or.inl ne⟩
  let h := Nat.find ex
  obtain ⟨hd,ne⟩ := Nat.find_spec ex
  change h ≤ D at hd
  change A h ≠ B h ∨ A (D-h) ≠ B (D-h) at ne
  have a : Agree A B D h := by
    intro i hi
    have hn := Nat.find_min ex hi
    push Not at hn
    exact hn (by omega)
  have hh : 0 < h := by
    by_contra! nh
    rw [show h=0 by omega, Nat.sub_zero,e.va.1,e.va.2.1,e.vb.1,e.vb.2.1] at ne
    simp at ne
  have b := ends e.va e.vb hh hd (e.p h hd) a
  have na : A h ≠ B h := by
    intro heq
    rcases ne with n|n
    · exact n heq
    exact n (by linarith)
  have le : h+h ≤ D := by
    by_contra! hn
    have hc := (a (D-h) (by omega)).2
    rw [show D-(D-h)=h by omega] at hc
    exact na hc
  by_cases hl : h < 15
  · exact edge h hl na
  rcases lt_or_gt_of_ne na with l|l
  · exact (interior e.flip le (by omega)
      (fun i hi => ⟨(a i hi).1.symm,(a i hi).2.symm⟩) l).symm
  exact interior e le (by omega) a l

def slide (a : Seq) : Seq := fun i => a (i+1)
def look (A : Seq) (D K x i : ℕ) :=
  if K ≤ x+i ∧ x+i ≤ K+D then A (x+i-K) else 0
def mon (A : Seq) (D K x : ℕ) {r : ℕ} (v : Fin r → ℕ) :=
  ∏ i, look A D K x (v i)
def anchor (K m : ℕ) {r : ℕ} (v : Fin r → ℕ) : Fin (r+2) → ℕ :=
  Fin.cons 0 (Fin.cons (K-m) (fun i => v i-m))

lemma j_anch {r N K m y : ℕ} {v : Fin r → ℕ} :
    y ∈ J N (anchor K m v) ↔ 1 ≤ y ∧ y ≤ N ∧ y+(K-m) ≤ N ∧ ∀ i, y+(v i-m) ≤ N := by
  simp [J,anchor,Fin.forall_fin_succ,and_assoc]
lemma anch_sum {r K m : ℕ} {a : Seq} (e : valid (slide a) D) (v : Fin r → ℕ)
    (mk : m ≤ K) (mv : ∀ i, m ≤ v i) (hm : m=K ∨ ∃ i, m=v i) :
    (∑ x ∈ T D, slide a x * mon (slide a) D K x v) =
    Corr (D+1) a (anchor K m v) := by
  let G := (T D).filter fun x => ∀ i, K ≤ x+v i ∧ x+v i ≤ K+D
  have good (x) (hx : x ∈ G) : K ≤ x+m := by
    rcases hm with rfl|⟨i,hi⟩
    · omega
    · rw [hi]
      exact ((mem_filter.mp hx).2 i).1
  have sub : (∑ x ∈ T D, slide a x * mon (slide a) D K x v) =
      ∑ x ∈ G, slide a x * mon (slide a) D K x v := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hn (mem_filter.mpr ⟨hx,h⟩))
    unfold mon
    rw [prod_eq_zero (mem_univ i) (show look (slide a) D K x (v i)=0 from ite_eq_right hi),mul_zero]
  rw [sub]
  unfold Corr
  apply sum_bij' (fun x _ => x+m-K+1) (fun y _ => y-1+(K-m))
  · intro x hx
    have l := good x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    rw [mt] at hx
    rw [j_anch]
    refine ⟨by omega,by omega,by omega,fun i => ?_⟩
    have := hv i
    have := mv i
    omega
  · intro y hy
    obtain ⟨y1,yd,yk,yv⟩ := j_anch.mp hy
    refine mem_filter.mpr ⟨mt.mpr (by omega),fun i => ?_⟩
    have := yv i
    have := mv i
    omega
  · intro x hx
    have := good x hx
    omega
  · intro y hy
    have := (j_anch.mp hy).1
    omega
  intro x hx
  have hx' := good x hx
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  rw [mt] at hx
  have eq : mon (slide a) D K x v = ∏ i, a (x+m-K+1+(v i-m)) := by
    apply prod_congr rfl
    intro i _
    have := mv i
    rw [look,ite_eq_left (hv i),slide,show x+v i-K+1=x+m-K+1+(v i-m) by omega]
  rw [eq]
  simp only [anchor,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.add_zero,
    show x+m-K+1+(K-m)=x+1 by omega]
  change a (x+1)*_ = _
  have val := e.2.2.2 (x+m-K) (by omega)
  change a (x+m-K+1) = -1 ∨ a (x+m-K+1) = 0 ∨ a (x+m-K+1) = 1 at val
  rcases val with vt|vt|vt
  · rw [vt];ring
  · rw [vt,zero_mul]
    rcases hm with l|⟨i,li⟩
    · rw [show x+m-K+1=x+1 by omega] at vt
      rw [vt,zero_mul]
    rw [prod_eq_zero (mem_univ i) (by rw [show v i-m=0 by omega,Nat.add_zero,vt]),mul_zero]
  rw [vt];ring

def Test (A B : Seq) (D K : ℕ) (f g : Seq) :=
  ∀ (r : ℕ) (v : Fin r → ℕ), (∀ i, v i+8 ≤ D) →
  (∑ x ∈ T D, f x*mon A D K x v) = ∑ x ∈ T D, g x*mon B D K x v

lemma tested {a b : Seq} {K : ℕ} (e : Data (slide a) (slide b) D)
    (same : Same (D+1) 8 a b) (hk : K+8 ≤ D) :
    Test (slide a) (slide b) D K (slide a) (slide b) := by
  intro r v hv
  let M := insert K (univ.image v)
  have mn : M.Nonempty := ⟨K, mem_insert_self ..⟩
  let m := M.min' mn
  have mk : m ≤ K := M.min'_le _ (mem_insert_self ..)
  have mv (i) : m ≤ v i := M.min'_le _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have hm : m=K ∨ ∃ i, m=v i := by
    have h : m ∈ M := M.min'_mem _
    simpa [M,eq_comm] using h
  rw [anch_sum e.va v mk mv hm,anch_sum e.vb v mk mv hm]
  apply same _ (by omega)
  simp only [anchor,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨by omega,by omega,fun i => by have := hv i;omega⟩

variable {K : ℕ} {f g : Seq}
lemma Test.mul (u : Test A B D K f g) (i) (hi : i+8 ≤ D) :
    Test A B D K (fun x => f x * look A D K x i) (fun x => g x * look B D K x i) := by
  intro r v hv
  have hx := u (r+1) (Fin.cons i v) (by simp [Fin.forall_fin_succ,hi,hv])
  simpa only [mon,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using hx

lemma Test.diff (u : Test A B D K f g) (i) (hi : i+8 ≤ D) (c : ℝ) :
    Test A B D K (fun x => f x * (look A D K x i-c))
      (fun x => g x * (look B D K x i-c)) := by
  intro r v hv
  simp only [mul_sub,sub_mul,sum_sub_distrib,mul_right_comm (f _) c,
    mul_right_comm (g _) c,← sum_mul,(u.mul i hi) r v hv,u r v hv]

def Copy (A B : Seq) (D K : ℕ) :=
  ∃ y ≤ D, ∀ i, i+8 ≤ D → look A D K 0 i = look B D K y i

lemma Test.force (U : Finset ℕ) (u : Test A B D K f g)
    (nn : ∀ x ≤ D, 0 ≤ f x) (p : 0 < f 0)
    (sup : ∀ x ≤ D, g x ≠ 0 → x ∈ U) : Copy A B D K := by
  induction U using Finset.induction_on generalizing f g with
  | empty =>
    have zz := u 0 (fun _ => 0) (by intro i;exact Fin.elim0 i)
    have gg : ∀ x ∈ T D, g x = 0 := by
      intro x hx
      by_contra hn
      exact notMem_empty x (sup x (mt.mp hx) hn)
    simp only [mon,Finset.univ_eq_empty,prod_empty,mul_one] at zz
    rw [sum_eq_zero gg] at zz
    exact False.elim ((sum_pos' (fun i hi => nn i (mt.mp hi)) ⟨0,mt.mpr (by omega),p⟩).ne' zz)
  | @insert y U hy ih =>
    by_cases yD : y ≤ D
    · by_cases h : ∀ i, i+8 ≤ D → look A D K 0 i = look B D K y i
      · exact ⟨y,yD,h⟩
      push Not at h
      obtain ⟨i,hi,ne⟩ := h
      let c := look B D K y i
      apply ih (((u.diff i hi c).diff i hi c))
      · intro x hx
        rw [mul_assoc]
        exact mul_nonneg (nn x hx) (mul_self_nonneg _)
      · rw [mul_assoc]
        exact mul_pos p (mul_self_pos.mpr (sub_ne_zero.mpr ne))
      intro x hx hn
      have gx : g x ≠ 0 := by intro e; simp [e] at hn
      exact (mem_insert.mp (sup x hx gx)).resolve_left (by intro eq;subst x;simp [c] at hn)
    exact ih u nn p (fun x hx hn => (mem_insert.mp (sup x hx hn)).resolve_left (by omega))

lemma copying {a b : Seq} (e : Data (slide a) (slide b) D)
    (same : Same (D+1) 8 a b) (K) (hk : K+8 ≤ D) : Copy (slide a) (slide b) D K := by
  apply Test.force (T D) ((tested e same hk).mul K hk)
  · intro x hx
    simp only [look,ite_eq_left (show K ≤ x+K ∧ x+K ≤ K+D by omega),Nat.add_sub_cancel]
    exact mul_self_nonneg _
  · simp [look,e.va.1]
  exact fun x hx _ => mt.mpr hx

def Thin (A : Seq) (D : ℕ) := ∀ i, 22 ≤ i → i+22 ≤ D → A i = 0
def Copies (A B : Seq) (D : ℕ) := ∀ K, K+8 ≤ D → Copy A B D K

lemma lead (e : Data A B D) (c : Copies A B D) (_hl : h < 15) (ne : A h ≠ B h)
    (hk : K+8 ≤ D) (hk' : K+h+8 ≤ D) :
    ∃ y ≤ D, K<y ∧ B y = 1 ∧
      (∀ i, i<y → y ≤ i+K → B i=0) ∧
      ∀ i, K+i+8 ≤ D → A i = if y+i ≤ D then B (y+i) else 0 := by
  obtain ⟨y,hy,g⟩ := c K hk
  have rr (i) (hi : K+i+8≤D) : A i = if y+i ≤ D then B (y+i) else 0 := by
    have u := g (K+i) hi
    simp only [look,zero_add,show K ≤ K+i ∧ K+i ≤ K+D by omega,
      show K+i-K=i by omega,show y+(K+i)-K=y+i by omega,
      show (K ≤ y+(K+i) ∧ y+(K+i) ≤ K+D) ↔ y+i≤D by omega] at u
    exact u
  have hlft (i) (hil : i<y) (hig : y ≤ i+K) : B i=0 := by
    have f := g (i+K-y) (by omega)
    simp only [look,show ¬(K ≤ 0+(i+K-y) ∧ 0+(i+K-y) ≤ K+D) by omega,
      show K ≤ y+(i+K-y) ∧ y+(i+K-y) ≤ K+D by omega,↓reduceIte,
      show y+(i+K-y)-K=i by omega] at f
    exact f.symm
  have pos : 0<y := by
    by_contra! he
    have t := rr h hk'
    rw [show y=0 by omega,zero_add,ite_eq_left (by omega)] at t
    exact ne t
  refine ⟨y,hy,?_,?_,hlft,rr⟩
  · by_contra! hn
    have z := hlft 0 pos (by omega)
    rw [e.vb.1] at z
    norm_num at z
  · simpa [e.va.1,hy] using (rr 0 (by omega)).symm

lemma thin (e : Data A B D) (c : Copies A B D) (hl : h < 15) (ne : A h ≠ B h) :
    Thin B D := by
  have := e.big
  obtain ⟨y,hy,hk,_,z,_⟩ := lead e c hl ne (by omega : D-8-h+8 ≤ D) (by omega)
  intro i hi hi'
  exact z i (by omega) (by omega)

def Shifted (A B : Seq) (D y : ℕ) := y ≤ D ∧ D ≤ y+21 ∧
  ∀ f : Seq, (∑ i ∈ T D, B i * f i) =
    (∑ i ∈ T 21, B i * f i) + ∑ i ∈ T 21, A i * f (y+i)

lemma shifted (e : Data A B D) (c : Copies A B D) (hl : h < 15) (ne : A h ≠ B h) :
    ∃ y, Shifted A B D y := by
  have := e.big
  have u := thin e c hl ne
  obtain ⟨y,hy,hk,by1,z,l⟩ := lead e c hl ne (by omega : 22+8 ≤ D) (by omega)
  have yd : D ≤ y+21 := by
    by_contra! h'
    have hy0 := u y (by omega) (by omega)
    linarith
  refine ⟨y,hy,yd,?_⟩
  intro f
  unfold T
  rw [show D+1=y+(D-y+1) by omega,sum_range_add]
  congr 1
  · symm
    apply sum_subset (range_mono (by omega))
    intro i hi h'
    simp only [mem_range] at hi h'
    by_cases he : i+22 ≤ D
    · rw [u i (by omega) he,zero_mul]
    rw [z i hi (by omega),zero_mul]
  calc
    _ = ∑ i ∈ range (D-y+1), A i * f (y+i) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [l i (by omega),ite_eq_left (by omega)]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro i hi h'
      simp only [mem_range] at hi h'
      rw [l i (by omega),ite_eq_right (by omega),zero_mul]

variable {x y : ℕ}
lemma weigh (s : Shifted B A D x) :
    moment A D = moment A 21 + (x:ℝ)*mass B 21 + moment B 21 := by
  have eq := s.2.2 (fun i => (i:ℝ))
  simp only [Nat.cast_add,mul_add,sum_add_distrib,← sum_mul] at eq
  simpa only [moment,mass,mul_comm,add_assoc] using eq

lemma zero_mass (e : Data A B D) (s : Shifted B A D x) (r : Shifted A B D y) :
    mass A 21 = 0 ∧ mass B 21 = 0 := by
  have eq := s.2.2 (fun _ => 1)
  simp only [mul_one] at eq
  change mass A D = mass A 21 + mass B 21 at eq
  rw [e.va.2.2.1] at eq
  have h := e.mom
  rw [weigh s,weigh r] at h
  have pos : 0 < (x:ℝ)+y := by
    exact_mod_cast (show 0 < x+y by have := e.big;have := s.2.1;omega)
  have z : ((x:ℝ)+y)*mass A 21 = 0 := by
    linear_combination -h - (x:ℝ)*eq
  have h0 := (mul_eq_zero.mp z).resolve_left pos.ne'
  exact ⟨h0,by linarith⟩

def flag (t i j : ℕ) : ℝ := if i+j+2 ≤ t then 1 else 0
def block (A B : Seq) (t : ℕ) :=
  ∑ i ∈ T 21, A i * ∑ j ∈ T 21, B j * flag t i j
lemma block_symm (A B : Seq) (t) : block A B t = block B A t := by
  simp only [block,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show flag t j i=flag t i j by simp [flag,add_comm],mul_left_comm]

lemma bzero (A B : Seq) : block A B 0 = 0 := by simp [block,flag]
lemma bvanish (A : Seq) (z : mass B 21 = 0) {t : ℕ} (ht : 44 ≤ t) : block A B t = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [mt] at hi
  have hz : (∑ j ∈ T 21, B j * flag t i j) = mass B 21 := by
    apply sum_congr rfl
    intro j hj
    rw [mt] at hj
    rw [flag,ite_eq_left (by omega),mul_one]
  rw [hz,z,mul_zero]

lemma piece (s : Shifted B A D x) (t) :
    Q A D t = block A A t + 2*block A B (t-x) + block B B (t-(x+x)) := by
  have u : Q A D t = ∑ i ∈ T D, A i * ∑ j ∈ T D, A j * flag t i j := by
    simp only [Q,flag,mul_sum,mul_ite,mul_zero,mul_one]
  rw [u,s.2.2]
  have l (i j) : flag t i (x+j) = flag (t-x) i j := by
    unfold flag; split_ifs <;> first | rfl | omega
  have r (i j) : flag t (x+i) j = flag (t-x) i j := by
    unfold flag; split_ifs <;> first | rfl | omega
  have q (i j) : flag (t-x) (x+i) j = flag (t-(x+x)) i j := by
    unfold flag; split_ifs <;> first | rfl | omega
  simp_rw [s.2.2 (fun j => flag t _ j),l,r,q,mul_add,sum_add_distrib]
  rw [show (∑ i ∈ T 21, B i * ∑ j ∈ T 21, A j * flag (t-x) i j) =
    block A B (t-x) from block_symm B A _]
  unfold block
  ring

lemma under (e : valid A D) (t : ℕ) : |Q A D t| ≤ peak A D := by
  by_cases ht : t < 2*(D+1)+1
  · exact le_sup' (fun x => |Q A D x|) (mem_range.mpr ht)
  have z : Q A D t = mass A D * mass A D := by
    unfold mass
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mt] at hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mt] at hj
    rw [ite_eq_left (by omega)]
  rw [z,e.2.2.1,zero_mul,abs_zero]
  exact le_trans (abs_nonneg _) (le_sup' (fun x => |Q A D x|)
    (mem_range.mpr (show 0 < 2*(D+1)+1 by omega)))

lemma shuffled_le (e : Data A B D) (s : Shifted B A D x) (r : Shifted A B D y) :
    peak A D ≤ peak B D := by
  have hd := e.big
  have hx := s.2.1
  have hy := r.2.1
  obtain ⟨a,b⟩ := zero_mass e s r
  apply sup'_le
  intro t ht
  rw [mem_range] at ht
  rw [piece s]
  by_cases t1 : t ≤ x
  · apply le_trans _ (under e.vb (y+y+t))
    rw [piece r,bvanish B b (by omega : 44 ≤ y+y+t),
        bvanish B a (by omega : 44 ≤ y+y+t-y),
        show y+y+t-(y+y)=t by omega,show t-x=0 by omega,show t-(x+x)=0 by omega,
        bzero,bzero]
    simp
  rw [bvanish A a (by omega : 44 ≤ t)]
  by_cases t2 : t ≤ x+44
  · apply le_trans _ (under e.vb (y+(t-x)))
    rw [piece r,bvanish B b (by omega : 44 ≤ y+(t-x)),
        show y+(t-x)-(y+y)=0 by omega,show y+(t-x)-y=t-x by omega,
        show t-(x+x)=0 by omega,bzero,bzero,block_symm B A]
  rw [bvanish A b (by omega : 44 ≤ t-x)]
  apply le_trans _ (under e.vb (t-(x+x)))
  rw [piece r,show t-(x+x)-y=0 by omega,show t-(x+x)-(y+y)=0 by omega,bzero,bzero]
  simp

lemma recovery (e : Data A B D) (ca : Copies A B D) (cb : Copies B A D) :
    peak A D = peak B D := by
  apply reduce e
  intro h hl hn
  obtain ⟨x,s⟩ := shifted e.flip cb hl hn.symm
  obtain ⟨y,r⟩ := shifted e ca hl hn
  exact le_antisymm (shuffled_le e s r) (shuffled_le e.flip r s)

lemma change_sum (f : Seq) (D : ℕ) :
    ∑ i ∈ Icc 1 (D+1), f i = ∑ i ∈ T D, f (i+1) := by
  refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi
    rw [mt]
    omega
  · intro i hi
    rw [mt] at hi
    rw [mem_Icc]
    omega
  · intro i hi
    rw [mem_Icc] at hi
    omega
  · intro i _
    omega
  intro i hi
  rw [mem_Icc] at hi
  rw [show i-1+1=i by omega]

lemma to_valid {a : Seq} (e : ok a (D+1)) : valid (slide a) D := by
  refine ⟨e.1,e.2.1,(change_sum a D).symm.trans e.2.2.1,fun i hi =>
    e.2.2.2 (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)⟩
lemma to_moment {a : Seq} (e : ok a (D+1)) :
    (∑ i ∈ Icc 1 (D+1), (i:ℝ)*a i) = moment (slide a) D := by
  rw [change_sum]
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sum_add_distrib]
  have z := (change_sum a D).symm.trans e.2.2.1
  rw [z,add_zero]
  rfl
lemma to_pair (a : Seq) (hs : s ≤ D) :
    C a (D+1) (D-s) = pair (slide a) D s := by
  rw [C,show D+1-(D-s)=s+1 by omega,change_sum]
  apply sum_congr rfl
  intro i _
  simp only [slide,show i+1+(D-s)=D-s+i+1 by omega]
lemma to_tri (a : Seq) (hs : s ≤ D) {j : ℕ} (hj : j ≤ D-s) :
    Corr (D+1) a ![j,D-s] = tri (slide a) D s j := by
  have eq : J (D+1) ![j,D-s] = Icc 1 (s+1) := by
    ext i
    simp [J,Fin.forall_fin_succ]
    omega
  rw [Corr,eq,change_sum]
  apply sum_congr rfl
  intro i _
  simp only [slide,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    show i+1+(D-s)=D-s+i+1 by omega,show i+1+j=i+j+1 by omega]
  ring

lemma to_data {a b : Seq} (hd : 200 ≤ D) (ea : ok a (D+1)) (eb : ok b (D+1))
    (fr : free (D+1) a b) (same : Same (D+1) 8 a b) : Data (slide a) (slide b) D := by
  refine ⟨hd,to_valid ea,to_valid eb,?_,?_,?_⟩
  · rw [← to_moment ea,← to_moment eb]
    exact fr.1
  · intro s hs
    rw [← to_pair a hs,← to_pair b hs]
    exact fr.2 _ (by omega)
  intro s hs h8 j hj
  rw [← to_tri a hs hj,← to_tri b hs hj]
  apply same 2 le_rfl
  simp [Fin.forall_fin_succ]
  omega

lemma to_peak (a : Seq) (D : ℕ) : P a (D+1) = peak (slide a) D := by
  have eq (t) : S a (D+1) t = Q (slide a) D t := by
    rw [sexpand,change_sum]
    apply sum_congr rfl
    intro i _
    have hu : run a (D+1) (t-(i+1)) =
        ∑ j ∈ Icc 1 (D+1), if i+1+j ≤ t then a j else 0 := by
      rw [← Finset.sum_filter]
      have same : (Icc 1 (D+1)).filter (fun j => i+1+j ≤ t) =
          Icc 1 (min (D+1) (t-(i+1))) := by
        ext j
        simp
        omega
      rw [same]
      rfl
    rw [hu,change_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [slide,mul_ite,mul_zero,show i+1+(j+1)=i+j+2 by omega]
  simp only [P,peak,eq]

theorem necessary {g : ℕ} (hg : Fail g) : 9 ≤ g := by
  by_contra! sm
  obtain ⟨N,hN,a,b,ea,eb,fr,diff,same⟩ := hg 201
  obtain _|D := N
  · omega
  have t : Same (D+1) 8 a b := fun r hr v hv => same r hr v fun i => by
    have := hv i
    omega
  have e := to_data (by omega : 200 ≤ D) ea eb fr t
  have t' : Same (D+1) 8 b a := fun r hr v hv => (t r hr v hv).symm
  rw [to_peak,to_peak] at diff
  exact diff (recovery e (copying e t) (copying e.flip t'))
end Recovery
end Ternary

theorem Conjectures.TriangleLogSaving.Wma1 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let ok := fun (a : ℕ → ℝ) (N : ℕ) =>
  a 1 = 1 ∧ a N = 1 ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
  ∀ i ∈ Finset.Icc 1 N, a i = -1 ∨ a i = 0 ∨ a i = 1
let free := fun (N : ℕ) (a b : ℕ → ℝ) =>
 (∑ i ∈ Finset.Icc 1 N, (i:ℝ)*a i) = (∑ i ∈ Finset.Icc 1 N, (i:ℝ)*b i) ∧
 ∀ k < N, C a N k = C b N k
let fail := fun g : ℕ => ∀ X : ℕ, ∃ N ≥ max X (g+2), ∃ a b : ℕ → ℝ,
 ok a N ∧ ok b N ∧ free N a b ∧ P a N ≠ P b N ∧
 ∀ r : ℕ, 2 ≤ r → ∀ v : Fin r → ℕ, (∀ i, v i + g < N) →
 let J := (Finset.Icc 1 N).filter fun x => ∀ i, x + v i ≤ N
 (∑ x ∈ J, a x * ∏ i, a (x+v i)) = ∑ x ∈ J, b x * ∏ i, b (x+v i)
∀ g : ℕ, fail g ↔ 9 ≤ g) := by
  change ∀ g : ℕ, Ternary.Fail g ↔ 9 ≤ g
  exact fun _ => ⟨Ternary.necessary,Ternary.construct⟩
