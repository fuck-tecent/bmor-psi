import Mathlib

-- Triangular sums, peaks, and a family of periodic arrays of triangular tents.
noncomputable section
namespace TH
open Finset
open scoped Classical

abbrev Seq := ℕ → ℝ
def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def D (a : Seq) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j
def Energy (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
def Good (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  Energy a N B ∧ (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0
def P (a : Seq) (N : ℕ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
def peak (a : Seq) (N t r : ℕ) : Prop :=
  t ≤ 2*N ∧ 0 < P a N ∧ |S a N t| = P a N ∧ 1 ≤ r ∧
  (∃ y ≤ 2*N, Nat.dist t y = r ∧ 2*|S a N y| ≤ P a N) ∧
  ∀ y ≤ 2*N, Nat.dist t y < r → P a N < 2*|S a N y|
def F (a : Seq) (N x : ℕ) : ℝ := ∑ j ∈ Icc 1 (min N x), a j
def budget (a : Seq) (N H : ℕ) (R : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ H → (∑ x ∈ Icc 1 (2*N), (D a N d x)^2) ≤ d * R

def period (m : ℕ) : ℕ := 2^(10*m)
def copies (m : ℕ) : ℕ := 2^(16*m^2-10*m)
def lengthN (m : ℕ) : ℕ := copies m * period m
def width (m i : ℕ) : ℕ := 2^(6*m+i)
def broad (m : ℕ) : ℕ := 2^(7*m)
def tall (m : ℕ) : ℝ := (m:ℝ)^2 * 2^(5*m)
def amp (m i : ℕ) : ℝ := tall m / width m i

structure Pulse where
  c : ℕ
  w : ℕ
  a : ℝ

def ht (p : Pulse) (x : ℕ) : ℝ := p.a * ((p.w - Nat.dist p.c x : ℕ) : ℝ)
def slope (p : Pulse) (x : ℕ) : ℝ := ht p x - ht p (x-1)
def live (p : Pulse) (x : ℕ) : Prop := p.c < x + p.w ∧ x ≤ p.c + p.w

def sheet {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ :=
  ∑ b ∈ s, slope (p b) x
def roof {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ :=
  ∑ b ∈ s, ht (p b) x
structure Layout {ι : Type} (N : ℕ) (s : Finset ι) (p : ι → Pulse) : Prop where
  box : ∀ b ∈ s, (p b).w ≤ (p b).c ∧ (p b).c + (p b).w ≤ N
  amp : ∀ b ∈ s, 0 ≤ (p b).a ∧ (p b).a ≤ 1
  sep : ∀ b ∈ s, ∀ b' ∈ s, ∀ x, live (p b) x → live (p b') x → b = b'

abbrev Key := ℕ × ℕ × Bool
def keys (m : ℕ) : Finset Key := range (copies m) ×ˢ (range m ×ˢ univ)
def blocks (P U : ℕ) (w : ℕ → ℕ) (a : Seq) (b : Key) : Pulse :=
  let r := b.1
  let i := b.2.1
  let z := 8 * (i+1) * U
  ⟨if b.2.2 then (r+1)*P - z + w i else r*P + z, w i, a i⟩

end TH
end

-- Express any interval sum as a difference of cumulative sums.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem D_prefix (a : Seq) (N h x : ℕ) :
    D a N h x = F a N x - F a N (x-h) := by
  have hu : Icc 1 (min N x) = Icc 1 (min N (x-h)) ∪ Ioc (x-h) (min x N) := by
    ext i
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (min N (x-h))) (Ioc (x-h) (min x N)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hj
    omega
  rw [F,hu,sum_union hd,D,F,add_sub_cancel_left]

end TH
end

-- A dyadic telescoping identity bounds the change between the peak and
-- a point at half height. The number of scales depends on their distance.
noncomputable section
namespace TH
open Finset
open scoped Classical

private def cross (f g : Seq) (t : ℕ) : ℝ :=
  ∑ x ∈ Ico 1 t, f x * g (t-x)

private theorem cross_comm (f g : Seq) (t : ℕ) : cross f g t = cross g f t := by
  unfold cross
  apply sum_bij (fun x _ => t-x)
  · intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  · intro x hx y hy he
    rw [mem_Ico] at hx hy
    omega
  · intro y hy
    rw [mem_Ico] at hy
    exact ⟨t-y,mem_Ico.mpr (by omega),by omega⟩
  · intro x hx
    rw [mem_Ico] at hx
    rw [show t-(t-x) = x by omega,mul_comm]

private theorem cross_shift (f : Seq) {g : Seq} (hg : g 0 = 0) (d t : ℕ) :
    cross f (fun x => g (x-d)) t = cross f g (t-d) := by
  unfold cross
  have he (x : ℕ) : t-x-d = t-d-x := by omega
  simp only [he]
  symm
  apply sum_subset
  · intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  · intro x hx hn
    rw [mem_Ico] at hx hn
    rw [show t-d-x = 0 by omega,hg,mul_zero]

private theorem cross_step (b : Seq) (N d t : ℕ) :
    2 * cross (D b N d) (F b N) t - cross (D b N (2*d)) (F b N) t =
      cross (D b N d) (D b N d) t := by
  let f := D b N d
  let g := F b N
  have hf : f 0 = 0 := by simp [f,D]
  have hg : g 0 = 0 := by simp [g,F]
  have hd : D b N (2*d) = fun x => f x + f (x-d) := by
    funext x
    simp only [f,D_prefix,show x-d-d = x-2*d by omega]
    ring
  have he : cross (D b N (2*d)) g t = cross f g t + cross f g (t-d) := by
    rw [hd,show cross (fun x => f x + f (x-d)) g t =
        cross f g t + cross (fun x => f (x-d)) g t by
        simp only [cross,add_mul,sum_add_distrib]]
    rw [cross_comm (fun x => f (x-d)),cross_shift _ hf,cross_comm g f]
  have hs : cross f f t = cross f g t - cross f g (t-d) := by
    have h' : cross f f t = cross f (fun x => g x - g (x-d)) t := by
      exact congrArg (fun v => cross f v t) (funext (D_prefix b N d))
    rw [h',← cross_shift _ hg d t]
    simp only [cross,mul_sub,sum_sub_distrib]
  change 2 * cross f g t - cross (D b N (2*d)) g t = cross f f t
  rw [he,hs]
  ring

private theorem cross_one (b : Seq) (N t : ℕ) :
    cross (D b N 1) (F b N) t = S b N t := by
  have h0 : F b N 0 = 0 := by simp [F]
  have h1 (x : ℕ) (hx : 1 ≤ x) :
      D b N 1 x = if x ≤ N then b x else 0 := by
    by_cases h : x ≤ N
    · have hw : Ioc (x-1) (min x N) = {x} := by
        ext j
        rw [mem_Ioc,mem_singleton]
        omega
      rw [D,hw,sum_singleton,ite_eq_left h]
    · have hw : Ioc (x-1) (min x N) = ∅ := by
        ext j
        simp only [mem_Ioc,notMem_empty,iff_false]
        omega
      simp [D,h,hw]
  calc
    _ = ∑ x ∈ Icc 1 t, D b N 1 x * F b N (t-x) := by
      unfold cross
      apply sum_subset
      · intro x hx
        rw [mem_Ico] at hx
        exact mem_Icc.mpr (by omega)
      · intro x hx hn
        rw [mem_Icc] at hx
        rw [mem_Ico] at hn
        rw [show t-x=0 by omega,h0,mul_zero]
    _ = ∑ x ∈ (Icc 1 t).filter (fun x => x ≤ N), b x * F b N (t-x) := by
      rw [sum_filter]
      refine sum_congr rfl fun x hx => ?_
      rw [h1 x (mem_Icc.mp hx).1,ite_mul,zero_mul]
    _ = _ := by
      have he : (Icc 1 t).filter (fun x => x ≤ N) = Icc 1 (min N t) := by
        ext x
        simp only [mem_filter,mem_Icc]
        omega
      rw [he]
      rfl

private theorem cross_bound {N t : ℕ} (ht : t ≤ 2*N) (f g : Seq) :
    2*|cross f g t| ≤
      (∑ x ∈ Icc 1 (2*N), (f x)^2) + ∑ x ∈ Icc 1 (2*N), (g x)^2 := by
  have hs : Ico 1 t ⊆ Icc 1 (2*N) := by
    intro i hi
    rw [mem_Ico] at hi
    exact mem_Icc.mpr (by omega)
  have he : (∑ x ∈ Ico 1 t, (g (t-x))^2) = ∑ x ∈ Ico 1 t, (g x)^2 := by
    refine sum_bij (fun x _ => t-x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [mem_Ico] at hx ⊢
      omega
    · intro x hx y hy heq
      rw [mem_Ico] at hx hy
      omega
    · intro y hy
      rw [mem_Ico] at hy
      exact ⟨t-y,mem_Ico.mpr (by omega),by omega⟩
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ Ico 1 t, ((f x)^2 + (g (t-x))^2) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      nlinarith only [sq_nonneg (|f x| - |g (t-x)|),sq_abs (f x),sq_abs (g (t-x))]
    _ ≤ _ := by
      rw [sum_add_distrib,he]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)

private theorem cross_change (a : Seq) (N d h t : ℕ) :
    cross (D a N d) (F a N) t - cross (D a N d) (F a N) (t-h) =
      cross (D a N d) (D a N h) t := by
  have hf : F a N 0 = 0 := by simp [F]
  rw [← cross_shift _ hf h t]
  have he : D a N h = fun x => F a N x - F a N (x-h) := funext (D_prefix a N h)
  conv_rhs => rw [he]
  simp only [cross,mul_sub,sum_sub_distrib]

private theorem change_ordered (a : Seq) (N t y : ℕ) (ht : t ≤ 2*N) (hy : y ≤ t) :
    |S a N t - S a N y| ≤ ((t-y:ℕ):ℝ) * ∑ x ∈ Icc 1 (2*N), (D a N 1 x)^2 := by
  induction t,hy using Nat.le_induction with
  | base => simp
  | succ t hyt ih =>
    have hu := cross_change a N 1 1 (t+1)
    rw [Nat.add_sub_cancel,cross_one,cross_one] at hu
    have hb := cross_bound ht (D a N 1) (D a N 1)
    rw [← hu] at hb
    have hl := ih (by omega)
    rw [show t+1-y = t-y+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [hb,hl,abs_sub_le (S a N (t+1)) (S a N t) (S a N y)]

theorem S_change (a : Seq) (N t y : ℕ) (ht : t ≤ 2*N) (hy : y ≤ 2*N) :
    |S a N t - S a N y| ≤ (Nat.dist t y:ℝ) * ∑ x ∈ Icc 1 (2*N), (D a N 1 x)^2 := by
  rcases le_total y t with he|he
  · rw [Nat.dist_eq_sub_of_le_right he]
    exact change_ordered a N t y ht he
  · rw [Nat.dist_eq_sub_of_le he, abs_sub_comm]
    exact change_ordered a N y t hy he

private theorem cross_descent {a : Seq} {N t y H : ℕ} {R : ℝ}
    (ht : t ≤ 2*N) (hy : y ≤ t) (hH : H ≤ N) (hr : 0 ≤ R)
    (he : budget a N N R) (hdist : t-y ≤ N) (hs : t-y ≤ 2*H) :
    ∀ j d : ℕ, 1 ≤ d → d*2^j = H →
      |cross (D a N d) (F a N) t - cross (D a N d) (F a N) y| ≤
        (2+(j:ℝ))*d*R := by
  intro j
  induction j with
  | zero =>
    intro d hd hdk
    rw [pow_zero,mul_one] at hdk
    subst d
    rcases lt_or_eq_of_le hy with hy' | rfl
    · have hf := he H hd hH
      have hg := he (t-y) (by omega) hdist
      have hu : ((t-y:ℕ):ℝ) ≤ 2*H := by exact_mod_cast hs
      have hm := mul_le_mul_of_nonneg_right hu hr
      have hc := cross_change a N H (t-y) t
      rw [Nat.sub_sub_self hy] at hc
      rw [hc,Nat.cast_zero]
      linarith only [cross_bound ht (D a N H) (D a N (t-y)),hf,hg,hm,
        mul_nonneg (Nat.cast_nonneg H) hr]
    · rw [sub_self,abs_zero]
      positivity
  | succ j ih =>
    intro d hd hdk
    have hdk' : 2*d*2^j = H := by
      rw [← hdk,pow_succ]
      ring
    have hi := ih (2*d) (by omega) hdk'
    have hd' : d ≤ H := by
      rw [← hdk]
      exact Nat.le_mul_of_pos_right d (by positivity)
    let f := fun x => cross (D a N d) (F a N) x
    let g := fun x => cross (D a N (2*d)) (F a N) x
    have hu (x : ℕ) (hx : x ≤ 2*N) : |2*f x - g x| ≤ d*R := by
      unfold f g
      rw [cross_step]
      linarith only [cross_bound hx (D a N d) (D a N d),he d hd (hd'.trans hH)]
    have hw : 2 * |f t - f y| ≤ |g t - g y| + |2*f t - g t| + |2*f y - g y| := by
      have hz : 2 * |f t - f y| = |(g t - g y) + (2*f t - g t) - (2*f y - g y)| := by
        rw [show g t-g y+(2*f t-g t)-(2*f y-g y) = 2*(f t-f y) by ring,
          abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [hz]
      exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    change |f t - f y| ≤ _
    change |g t - g y| ≤ _ at hi
    push_cast at hi ⊢
    linarith only [hi,hw,hu t ht,hu y (hy.trans ht)]

private theorem coarse_step {a : Seq} {N t y k : ℕ} {R : ℝ}
    (ht : t ≤ 2*N) (hy : y ≤ t) (hH : 2^k ≤ N) (hr : 0 ≤ R)
    (he : budget a N N R) (hs : min (t-y) N ≤ 2*2^k) :
    |S a N t - S a N y| ≤ 2*((2+(k:ℝ))*R) := by
  have hseg (p q : ℕ) (hp : p ≤ 2*N) (hq : q ≤ p)
      (hd : p-q ≤ min (t-y) N) : |S a N p - S a N q| ≤ (2+(k:ℝ))*R := by
    have h := cross_descent hp hq hH hr he (hd.trans (min_le_right _ _)) (hd.trans hs)
      k 1 le_rfl (one_mul _)
    simpa only [cross_one,Nat.cast_one,mul_one] using h
  let z := min t (y+N)
  have h₁ := hseg t z ht (by omega) (by omega)
  have h₂ := hseg z y (by omega) (by omega) (by omega)
  linarith only [h₁,h₂,abs_sub_le (S a N t) (S a N z) (S a N y)]

private theorem peak_budget {N : ℕ} {B : ℝ} {a : Seq}
    (hn : 16 ≤ N) (hb : 0 < B) (hg : Good a N B) :
    budget a N N (4*B*N*Real.log N^2) := by
  intro d hd hdn
  have hm : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hdn' : (d:ℝ) ≤ N := by exact_mod_cast hdn
  have h₁ : 1 ≤ 2*(N:ℝ)/d := (one_le_div hdp).mpr (by linarith)
  have h₂ : 2*(N:ℝ)/d ≤ (N:ℝ)^2 := by
    apply le_trans (div_le_self (by positivity) hd')
    nlinarith
  have hu := Real.log_le_log (by linarith : (0:ℝ) < 2*N/d) h₂
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  refine (hg.1 d hd hdn).trans ?_
  calc
    _ ≤ B*d*N*(2*Real.log N)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h₁) hu 2) (by positivity)
    _ = d*(4*B*N*Real.log N^2) := by ring

private theorem peak_log {k r : ℕ} (h : 2^k ≤ r) : (k:ℝ) ≤ 2*Real.log r := by
  have h₁ : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    linarith
  have h₂ := Real.log_le_log (by positivity : (0:ℝ)<2^k)
    (show (2:ℝ)^k ≤ r by exact_mod_cast h)
  rw [Real.log_pow] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) k)]

theorem peak_upper : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧
    ∀ (N t r : ℕ) (a : Seq), 16 ≤ N → Good a N B → peak a N t r →
    P a N ≤ K*N*Real.log N^2*(1+Real.log r) := by
  intro B hb
  refine ⟨32*B,by positivity,?_⟩
  intro N t r a hn hg hp
  obtain ⟨ht,_,hval,hr,⟨y,hy,hdist,hdrop⟩,_⟩ := hp
  let R := 4*B*N*Real.log N^2
  have hr' : 0 ≤ R := by unfold R; positivity
  have he := peak_budget hn hb hg
  let k := Nat.log 2 (min r N)
  have hH : 2^k ≤ min r N := Nat.pow_log_le_self 2 (by omega)
  have hN := hH.trans (min_le_right _ _)
  have hs : min r N ≤ 2*2^k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (min r N)
    rw [pow_succ'] at h
    exact h.le
  have hd : |S a N t - S a N y| ≤ 2*((2+(k:ℝ))*R) := by
    rcases le_total y t with h|h
    · rw [Nat.dist_eq_sub_of_le_right h] at hdist
      exact coarse_step ht h hN hr' he (hdist.symm ▸ hs)
    · rw [Nat.dist_eq_sub_of_le h] at hdist
      rw [abs_sub_comm]
      exact coarse_step hy h hN hr' he (hdist.symm ▸ hs)
  have hk := peak_log (hH.trans (min_le_left _ _))
  calc
    _ ≤ 4*((2+(k:ℝ))*R) := by
      linarith only [hd,hdrop,hval,abs_sub_abs_le_abs_sub (S a N t) (S a N y)]
    _ ≤ 4*((2+2*Real.log r)*R) := by gcongr
    _ = _ := by unfold R; ring

end TH
end

-- Discrete derivatives of disjoint tents.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem live_ht {p : Pulse} {x : ℕ} (h : ht p x ≠ 0) : live p x := by
  have h' : p.w - Nat.dist p.c x ≠ 0 := fun h0 => h (by simp [ht,h0])
  unfold Nat.dist at h'
  unfold live
  omega

theorem live_slope {p : Pulse} {x : ℕ} (h : slope p x ≠ 0) : live p x := by
  by_contra hn
  have ha : p.w - Nat.dist p.c x = 0 := by unfold live at hn; unfold Nat.dist; omega
  have hb : p.w - Nat.dist p.c (x-1) = 0 := by unfold live at hn; unfold Nat.dist; omega
  exact h (by simp [slope,ht,ha,hb])

theorem slope_up {p : Pulse} {x : ℕ} (hx : 1 ≤ x)
    (h1 : p.c < x+p.w) (h2 : x ≤ p.c) : slope p x = p.a := by
  have he : p.w - Nat.dist p.c x = p.w - Nat.dist p.c (x-1) + 1 := by
    unfold Nat.dist
    omega
  rw [slope,ht,ht,he,Nat.cast_add,Nat.cast_one]
  ring

theorem slope_down {p : Pulse} {x : ℕ}
    (h1 : p.c < x) (h2 : x ≤ p.c+p.w) : slope p x = -p.a := by
  have he : p.w - Nat.dist p.c (x-1) = p.w - Nat.dist p.c x + 1 := by
    unfold Nat.dist
    omega
  rw [slope,ht,ht,he,Nat.cast_add,Nat.cast_one]
  ring

variable {ι : Type} {s : Finset ι} {p : ι → Pulse} {N : ℕ}

theorem sheet_eq (s : Finset ι) (p : ι → Pulse) (x : ℕ) :
    sheet s p x = roof s p x - roof s p (x-1) := by
  simp only [sheet,roof,slope,sum_sub_distrib]

theorem roof_zero (L : Layout N s p) : roof s p 0 = 0 := by
  apply sum_eq_zero
  intro b hb
  simp [ht,Nat.dist_zero_right,Nat.sub_eq_zero_of_le (L.box b hb).1]

theorem roof_end (L : Layout N s p) {x : ℕ} (hx : N ≤ x) : roof s p x = 0 := by
  apply sum_eq_zero
  intro b hb
  have hb' := (L.box b hb).2
  have hz : (p b).w - Nat.dist (p b).c x = 0 := by unfold Nat.dist; omega
  simp [ht,hz]

theorem sheet_sum (L : Layout N s p) (t : ℕ) :
    (∑ j ∈ Icc 1 t, sheet s p j) = roof s p t := by
  induction t with
  | zero => simp [roof_zero L]
  | succ t ih =>
    have he : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp),ih,sheet_eq,Nat.add_sub_cancel]
    ring

theorem prefix_sheet (L : Layout N s p) (t : ℕ) :
    (∑ j ∈ Icc 1 (min N t), sheet s p j) = roof s p t := by
  rw [sheet_sum L]
  rcases le_total t N with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h, roof_end L le_rfl,roof_end L h]

theorem D_sheet (L : Layout N s p) (h x : ℕ) :
    D (sheet s p) N h x = roof s p x - roof s p (x-h) := by
  by_cases hle : x-h ≤ N
  · have hu : Icc 1 (min N x) = (Icc 1 (x-h)) ∪ (Ioc (x-h) (min x N)) := by
      ext i
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 (x-h)) (Ioc (x-h) (min x N)) := by
      rw [disjoint_left]
      intro j hj hj'
      exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hj').1
    have hf := prefix_sheet L x
    rw [hu, sum_union hd, sheet_sum L] at hf
    unfold D
    exact eq_sub_of_add_eq' hf
  · rw [roof_end L (by omega : N ≤ x), roof_end L (by omega : N ≤ x-h), sub_self,D,
      Ioc_eq_empty_of_le (by omega),sum_empty]

theorem bounded_sheet (L : Layout N s p) {x : ℕ} (hx : 1 ≤ x) :
    |sheet s p x| ≤ 1 := by
  by_cases h : ∃ b ∈ s, slope (p b) x ≠ 0
  · obtain ⟨b,hb,hx'⟩ := h
    have hl := live_slope hx'
    have ht' : sheet s p x = slope (p b) x := by
      apply sum_eq_single_of_mem b hb
      intro y hy hne
      by_contra hny
      exact hne (L.sep y hy b hb x (live_slope hny) hl)
    rw [ht']
    have hm := L.amp b hb
    rcases le_or_gt x (p b).c with hc|hc
    · rw [slope_up hx hl.1 hc, abs_of_nonneg hm.1]
      exact hm.2
    · rw [slope_down hc hl.2, abs_neg, abs_of_nonneg hm.1]
      exact hm.2
  · push Not at h
    unfold sheet
    rw [sum_eq_zero h]
    norm_num

end TH
end

-- The square budget at each scale uses at most two active tents per window.
noncomputable section
namespace TH
open Finset
open scoped Classical

def band (p : Pulse) (h : ℕ) : Finset ℕ :=
  Ioc (p.c-p.w) (p.c+p.w) ∪ Ioc (p.c-p.w+h) (p.c+p.w+h)

theorem band_card (p : Pulse) (h : ℕ) : (band p h).card ≤ 4*p.w := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ioc,Nat.card_Ioc]
  omega

def inc (p : Pulse) (h x : ℕ) := ht p x - ht p (x-h)

theorem inc_in_band {p : Pulse} (hp : p.w ≤ p.c) {h x : ℕ}
    (hh : inc p h x ≠ 0) : x ∈ band p h := by
  simp only [band,mem_union,mem_Ioc]
  by_cases he : ht p x = 0
  · have hn : ht p (x-h) ≠ 0 := fun hz => hh (by simp [inc,he,hz])
    have hl := live_ht hn
    unfold live at hl
    omega
  have hl := live_ht he
  unfold live at hl
  omega

theorem inc_bound {p : Pulse} (ha : 0 ≤ p.a) (h x : ℕ) :
    |inc p h x| ≤ p.a * (min (h:ℝ) p.w) := by
  let u := p.w - Nat.dist p.c x
  let v := p.w - Nat.dist p.c (x-h)
  have he : inc p h x = p.a * ((u:ℝ)-(v:ℝ)) := by
    rw [mul_sub]
    rfl
  rw [he,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  have h₁ : u ≤ h+v := by unfold u v Nat.dist; omega
  have h₂ : v ≤ h+u := by unfold u v Nat.dist; omega
  have h₃ : u ≤ p.w := Nat.sub_le _ _
  have h₄ : v ≤ p.w := Nat.sub_le _ _
  have a₁ : (u:ℝ) ≤ h+(v:ℝ) := by exact_mod_cast h₁
  have a₂ : (v:ℝ) ≤ h+(u:ℝ) := by exact_mod_cast h₂
  have a₃ : (u:ℝ) ≤ p.w := by exact_mod_cast h₃
  have a₄ : (v:ℝ) ≤ p.w := by exact_mod_cast h₄
  have h₅ : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  have h₆ : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  rw [le_min_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem inc_energy {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a) (h : ℕ) (T : Finset ℕ) :
    (∑ x ∈ T, inc p h x ^ 2) ≤ 4 * (p.w:ℝ) * (p.a * min (h:ℝ) p.w)^2 := by
  calc
    _ = ∑ x ∈ T ∩ band p h, inc p h x ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hb
      have hz : inc p h x = 0 := by
        by_contra hne
        exact hb (mem_inter.mpr ⟨hx,inc_in_band hp hne⟩)
      simp [hz]
    _ ≤ ∑ _x ∈ T ∩ band p h, (p.a * min (h:ℝ) p.w)^2 := by
      apply sum_le_sum
      intro x _
      exact sq_le_sq.mpr ((inc_bound ha h x).trans (le_abs_self _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card inter_subset_right).trans (band_card p h)

variable {ι : Type} {s : Finset ι} {p : ι → Pulse} {N : ℕ}

theorem D_expand (L : Layout N s p) (h x : ℕ) :
    D (sheet s p) N h x = ∑ b ∈ s, inc (p b) h x := by
  simp only [D_sheet L, roof, inc, sum_sub_distrib]

theorem D_local_sq (L : Layout N s p) (h x : ℕ) :
    (D (sheet s p) N h x)^2 ≤ 2 * ∑ b ∈ s, inc (p b) h x ^ 2 := by
  let T := s.filter fun b => inc (p b) h x ≠ 0
  let B := fun y => s.filter fun b => ht (p b) y ≠ 0
  have hb (y : ℕ) : (B y).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    exact L.sep i hi j hj _ (live_ht h₁) (live_ht h₂)
  have hT : T ⊆ B x ∪ B (x-h) := by
    intro b hbt
    obtain ⟨hbs,hne⟩ := mem_filter.mp hbt
    simp only [mem_union,B,mem_filter,hbs,true_and]
    by_contra! hz
    exact hne (by simp [inc,hz.1,hz.2])
  have hc : (T.card : ℝ) ≤ 2 := by
    have ht' := (card_le_card hT).trans ((card_union_le _ _).trans (Nat.add_le_add (hb x) (hb (x-h))))
    exact_mod_cast ht'
  rw [D_expand L]
  calc
    _ = (∑ b ∈ T, inc (p b) h x)^2 := by
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb' ht'
      by_contra hn
      exact ht' (mem_filter.mpr ⟨hb',hn⟩)
    _ ≤ (T.card : ℝ) * ∑ b ∈ T, inc (p b) h x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul hc _ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem D_energy (L : Layout N s p) (h : ℕ) :
    (∑ x ∈ Icc 1 (2*N), (D (sheet s p) N h x)^2) ≤
      ∑ b ∈ s, 8 * ((p b).w:ℝ) * ((p b).a * min (h:ℝ) (p b).w)^2 := by
  apply (sum_le_sum (s:=Icc 1 (2*N)) (fun x _ => D_local_sq L h x)).trans
  rw [← mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro b hb
  have ht' := inc_energy (L.box b hb).1 (L.amp b hb).1 h (Icc 1 (2*N))
  exact (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end TH
end

-- Telescope over the widths.
noncomputable section
namespace TH
open Finset
open scoped Classical

def harmonic (h d : ℝ) : ℝ := h*d/(h+d)

theorem harmonic_step {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    (min h d)^2 / d ≤ 6 * (harmonic h (2*d) - harmonic h d) := by
  have he : harmonic h (2*d) - harmonic h d = d*h^2/((h+d)*(h+2*d)) := by
    unfold harmonic
    field_simp
    ring
  rw [he, ← mul_div_assoc,div_le_div_iff₀ hd (by positivity)]
  rcases le_total h d with hle|hle
  · rw [min_eq_left hle]
    calc
      _ ≤ h^2 * ((d+d)*(d+2*d)) := by gcongr
      _ = _ := by ring
  · rw [min_eq_right hle]
    calc
      _ ≤ d^2 * ((h+h)*(h+2*h)) := by gcongr
      _ = _ := by ring

theorem harmonic_le {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    harmonic h d ≤ min h d := by
  rw [harmonic,le_min_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [sq_nonneg d,sq_nonneg h]

theorem dyadic_sum {w : ℕ → ℕ} (m : ℕ) (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, w (i+1) = 2*w i) {h : ℝ} (hh : 0 < h) :
    (∑ i ∈ range m, (min h (w i:ℝ))^2 / (w i:ℝ)) ≤ 6 * min h (w m:ℝ) := by
  let f := fun i : ℕ => harmonic h (w i)
  have hp (i : ℕ) : 0 < (w i:ℝ) := by exact_mod_cast hw i
  calc
    _ ≤ ∑ i ∈ range m, 6 * (f (i+1) - f i) := by
      apply sum_le_sum
      intro i _
      simp only [f, hw' i,Nat.cast_mul,Nat.cast_ofNat]
      exact harmonic_step hh (hp _)
    _ = 6*(f m-f 0) := by rw [← mul_sum,sum_range_sub]
    _ ≤ _ := by
      have hz : 0 ≤ f 0 := by
        have := hp 0
        unfold f harmonic
        positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hz).trans
        (harmonic_le hh (hp m))) (by norm_num)

end TH
end

-- Reflection matches a rising slope with a nonnegative height. Summing
-- over the matched tents gives a lower bound at the central cutoff.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem slot_bounds {m P U i : ℕ} (hP : 64*(m+1)*U ≤ P) (hi : i < m) :
    8*U ≤ 8*(i+1)*U ∧ 8*(8*(i+1)*U) ≤ P := by
  constructor
  · exact Nat.mul_le_mul_right U (by omega)
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right U (show 64*(i+1) ≤ 64*(m+1) by omega)).trans hP

private theorem slot_unique {U i j : ℕ} (hU : 0 < U)
    (h₁ : 8*(i+1)*U ≤ 8*(j+1)*U + 4*U) (h₂ : 8*(j+1)*U ≤ 8*(i+1)*U + 4*U) :
    i = j := by
  have gap (u v : ℕ) (huv : u < v) : 8*(u+1)*U + 8*U ≤ 8*(v+1)*U := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases lt_trichotomy i j with h|h|h
  · have := gap i j h
    omega
  · exact h
  · have := gap j i h
    omega

private theorem same_period {P r s x : ℕ} (h₁ : r*P < x) (h₂ : x ≤ (r+1)*P)
    (h₃ : s*P < x) (h₄ : x ≤ (s+1)*P) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · have := Nat.mul_le_mul_right P (show r+1 ≤ s from h)
    omega
  · exact h
  · have := Nat.mul_le_mul_right P (show s+1 ≤ r from h)
    omega

variable {m P U : ℕ} {w : ℕ → ℕ} {a : Seq}

private theorem slot_box (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {r i : ℕ} {b : Bool} (hi : i < m) :
    let p := blocks P U w a (r,i,b)
    r*P + p.w ≤ p.c ∧ p.c + p.w < (r+1)*P := by
  have hs := slot_bounds hP hi
  have hd := hw i hi
  cases b <;> simp [blocks,Nat.add_mul] <;> omega

private theorem live_period (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {r i x : ℕ} {b : Bool} (hi : i < m)
    (hx : live (blocks P U w a (r,i,b)) x) : r*P < x ∧ x < (r+1)*P := by
  have hb := slot_box (a := a) (r := r) (b := b) hP hw hi
  dsimp only at hb
  unfold live at hx
  omega

theorem peak_layout (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1) :
    Layout (copies m*P) (keys m) (blocks P U w a) := by
  constructor
  · rintro ⟨r,i,b⟩ hb
    simp [keys] at hb
    have h := slot_box (a := a) (r := r) (b := b) hP hw hb.2
    dsimp only at h
    have := Nat.mul_le_mul_right P (show r+1 ≤ copies m from hb.1)
    omega
  · rintro ⟨r,i,b⟩ hb
    simp [keys] at hb
    exact ha i hb.2
  · rintro ⟨r,i,b⟩ hb ⟨s,j,c⟩ hc x hx hy
    simp [keys] at hb hc
    obtain ⟨h₁,h₂⟩ := live_period hP hw hb.2 hx
    obtain ⟨h₃,h₄⟩ := live_period hP hw hc.2 hy
    have he := same_period h₁ h₂.le h₃ h₄.le
    subst s
    have hi := slot_bounds hP hb.2
    have hj := slot_bounds hP hc.2
    have wi := hw i hb.2
    have wj := hw j hc.2
    cases b <;> cases c <;> simp [blocks,live,Nat.add_mul] at hx hy ⊢
    · exact slot_unique hU (by omega) (by omega)
    · omega
    · omega
    · exact slot_unique hU (by omega) (by omega)

private theorem meet_at_peak (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m)
    {x y k : ℕ} (hxy : x + y = k*P) (hx : live (blocks P U w a b) x)
    (hy : live (blocks P U w a c) y) : x ≤ (blocks P U w a b).c := by
  rcases b with ⟨r,i,b⟩
  rcases c with ⟨s,j,c⟩
  simp [keys] at hb hc
  obtain ⟨h₁,h₂⟩ := live_period hP hw hb.2 hx
  obtain ⟨h₃,h₄⟩ := live_period hP hw hc.2 hy
  have he : k = r+s+1 := by
    rcases lt_trichotomy k (r+s+1) with h|h|h
    · have hle := Nat.mul_le_mul_right P (show k ≤ r+s by omega)
      rw [Nat.add_mul] at hle
      omega
    · exact h
    · have hle := Nat.mul_le_mul_right P (show r+1+(s+1) ≤ k by omega)
      rw [Nat.add_mul] at hle
      omega
  subst k
  simp only [Nat.add_mul,one_mul] at hxy
  have hi := slot_bounds hP hb.2
  have hj := slot_bounds hP hc.2
  have wi := hw i hb.2
  have wj := hw j hc.2
  cases b <;> cases c <;> simp [blocks,live,Nat.add_mul] at hx hy ⊢
  · omega
  · have h : i = j := slot_unique hU (by omega) (by omega)
    subst j
    omega
  · have h : i = j := slot_unique hU (by omega) (by omega)
    subst j
    omega
  · omega

private theorem peak_term_nonneg (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1)
    {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m)
    {k x : ℕ} (hx : x ∈ Icc 1 (k*P)) :
    0 ≤ slope (blocks P U w a b) x * ht (blocks P U w a c) (k*P-x) := by
  by_cases hs : slope (blocks P U w a b) x = 0
  · simp [hs]
  by_cases ht' : ht (blocks P U w a c) (k*P-x) = 0
  · simp [ht']
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  have he := meet_at_peak hU hP hw hb hc (Nat.add_sub_of_le hx2) (live_slope hs) (live_ht ht')
  rw [slope_up hx1 (live_slope hs).1 he, ht]
  have L := peak_layout hU hP hw ha
  exact mul_nonneg (L.amp _ hb).1 (mul_nonneg (L.amp _ hc).1 (Nat.cast_nonneg _))

private theorem rising_sum {p q : Pulse} {t : ℕ} {f : ℕ → ℝ}
    (hw : 2 ≤ p.w) (hp : p.w ≤ p.c) (hc : p.c ≤ t)
    (he : p.c + q.c = t + p.w) (hq : q.w = p.w) (ha : q.a = p.a)
    (hf : ∀ x ∈ Icc 1 t, 0 ≤ f x)
    (hl : ∀ x ∈ Icc 1 t, slope p x * ht q (t-x) ≤ f x) :
    (p.a * p.w)^2 / 8 ≤ ∑ x ∈ Icc 1 t, f x := by
  let D := Ioc (p.c-p.w) (p.c-(p.w+1)/2)
  have hd : D ⊆ Icc 1 t := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega)
  have hcard : (p.w : ℝ) ≤ 4*D.card := by
    have : p.w ≤ 4*D.card := by rw [Nat.card_Ioc]; omega
    exact_mod_cast this
  calc
    _ ≤ (D.card : ℝ) * (p.a^2 * p.w / 2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ p.a^2 * p.w by positivity)]
    _ = ∑ _x ∈ D, p.a^2 * p.w / 2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ D, f x := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (hl x (hd hx))
      obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
      have hl' : p.w - Nat.dist q.c (t-x) = p.c-x := by
        unfold Nat.dist
        omega
      rw [slope_up (by omega) (by omega) (by omega), ht, hq, ha, hl']
      have hxw : (p.w : ℝ) ≤ 2 * ((p.c-x : ℕ) : ℝ) := by
        exact_mod_cast (show p.w ≤ 2*(p.c-x) by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hxw (sq_nonneg p.a)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hd fun x hx _ => hf x hx

private theorem mirror_center (hP : 64*(m+1)*U ≤ P)
    {k r i : ℕ} (hr : r < k) (hi : i < m) :
    (blocks P U w a (r,i,false)).c + (blocks P U w a (k-r-1,i,true)).c =
      k*P + w i := by
  have he : r*P + (k-r-1+1)*P = k*P := by
    rw [← Nat.add_mul,show r+(k-r-1+1) = k by omega]
  have hl : P ≤ (k-r-1+1)*P := by rw [Nat.add_mul,one_mul]; omega
  have hs := slot_bounds hP hi
  change r*P + 8*(i+1)*U + ((k-r-1+1)*P - 8*(i+1)*U + w i) = _
  omega

theorem peak_lower {Z : ℝ} (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1)
    (hz : ∀ i < m, a i * (w i : ℝ) = Z) (k : ℕ) (hk : k ≤ copies m) :
    (k:ℝ)*m*Z^2 / 8 ≤ S (sheet (keys m) (blocks P U w a)) (copies m*P) (k*P) := by
  let f (b : Key) (x : ℕ) := slope (blocks P U w a b) x *
    roof (keys m) (blocks P U w a) (k*P-x)
  let first : Finset Key := range k ×ˢ (range m ×ˢ {false})
  have hsub : first ⊆ keys m := by
    rintro ⟨r,i,b⟩ hb
    simp [first] at hb
    simp [keys, hb.1.trans_le hk,hb.2.1]
  have L := peak_layout hU hP hw ha
  have hf (b : Key) (hb : b ∈ keys m) (x : ℕ) (hx : x ∈ Icc 1 (k*P)) :
      0 ≤ f b x := by
    simp only [f,roof,mul_sum]
    exact sum_nonneg fun c hc => peak_term_nonneg hU hP hw ha hb hc hx
  have he : S (sheet (keys m) (blocks P U w a)) (copies m*P) (k*P) =
      ∑ b ∈ keys m, ∑ x ∈ Icc 1 (k*P), f b x := by
    rw [S]
    simp_rw [prefix_sheet L]
    rw [min_eq_right (Nat.mul_le_mul_right P hk)]
    simp only [sheet,sum_mul]
    exact sum_comm
  rw [he]
  calc
    _ = ∑ _b ∈ first, Z^2 / 8 := by
      rw [sum_const,nsmul_eq_mul]
      simp only [first,card_product,card_range,card_singleton,mul_one,Nat.cast_mul]
      ring
    _ ≤ ∑ b ∈ first, ∑ x ∈ Icc 1 (k*P), f b x := by
      apply sum_le_sum
      rintro ⟨r,i,b⟩ hb
      have hb' := hsub hb
      simp [first] at hb
      obtain ⟨hr,hi,rfl⟩ := hb
      have hc : (k-r-1,i,true) ∈ keys m := by simp [keys,hi]; omega
      have hs := slot_box (a := a) (r := r) (b := false) hP hw hi
      dsimp only at hs
      have hr' := Nat.mul_le_mul_right P (show r+1 ≤ k from hr)
      rw [← hz i hi]
      refine rising_sum (p := blocks P U w a (r,i,false))
        (q := blocks P U w a (k-r-1,i,true)) (hw i hi).1 (L.box _ hb').1 (by omega)
        (mirror_center hP hr hi) rfl rfl (hf _ hb') ?_
      intro x hx
      simp only [f,roof,mul_sum]
      exact single_le_sum (fun c hc' => peak_term_nonneg hU hP hw ha hb' hc' hx) hc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => sum_nonneg (hf b hb)

end TH
end

-- No pair of active tents can meet at a period midpoint. A global peak
-- therefore has a half-height point at distance at most one period.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem valley_near {m P U : ℕ} {w : ℕ → ℕ} {a : Seq}
    (hP : 64*(m+1)*U ≤ P) (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U)
    {b : Key} (hb : b ∈ keys m) {x : ℕ} (hx : live (blocks P U w a b) x) :
    ∃ r : ℕ, 6*x ≤ 6*(r*P)+P ∧ 6*(r*P) ≤ 6*x+P := by
  rcases b with ⟨r,i,b⟩
  simp [keys] at hb
  have hs := slot_bounds hP hb.2
  have hd := hw i hb.2
  cases b
  · refine ⟨r,?_⟩
    simp [blocks,live] at hx
    omega
  · refine ⟨r+1,?_⟩
    simp [blocks,live] at hx
    omega

private theorem valley_miss {m P U : ℕ} {w : ℕ → ℕ} {a : Seq}
    (hpos : 64 ≤ P) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U)
    {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m) {x y : ℕ}
    (hx : live (blocks P U w a b) x) (hy : live (blocks P U w a c) y) (k : ℕ) :
    x+y ≠ k*P + P/2 := by
  obtain ⟨r,hr⟩ := valley_near hP hw hb hx
  obtain ⟨s,hs⟩ := valley_near hP hw hc hy
  rcases le_or_gt (r+s) k with h|h
  · have hh := Nat.mul_le_mul_right P h
    rw [Nat.add_mul] at hh
    omega
  · have hh := Nat.mul_le_mul_right P (show k+1 ≤ r+s from h)
    rw [Nat.succ_mul,Nat.add_mul] at hh
    omega

theorem valley {m P U : ℕ} {w : ℕ → ℕ} {a : Seq}
    (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U)
    (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1) (t : ℕ) (ht : t ≤ 2*(copies m*P)) :
    ∃ y ≤ 2*(copies m*P), Nat.dist t y ≤ P ∧
      S (sheet (keys m) (blocks P U w a)) (copies m*P) y = 0 := by
  have hpos : 64 ≤ P := by
    apply le_trans _ hP
    exact (Nat.le_mul_of_pos_right 64 (Nat.succ_pos m)).trans (Nat.le_mul_of_pos_right _ hU)
  have hp : 0 < P := by omega
  have hc : 0 < copies m := by unfold copies; positivity
  let k := (t-1)/P
  have hk : k < 2*copies m := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_assoc]
    have : 0 < copies m*P := Nat.mul_pos hc hp
    omega
  have hu := Nat.mul_le_mul_right P (show k+1 ≤ 2*copies m from hk)
  rw [Nat.succ_mul,Nat.mul_assoc] at hu
  have hk₁ : k*P ≤ t-1 := Nat.div_mul_le_self _ _
  have hk₂ : t-1 < k*P+P := by
    have hi := Nat.mod_add_div (t-1) P
    rw [Nat.mul_comm] at hi
    have hr := Nat.mod_lt (t-1) hp
    unfold k
    omega
  refine ⟨k*P+P/2,by omega,by unfold Nat.dist; omega,?_⟩
  have L := peak_layout hU hP hw ha
  unfold S
  simp_rw [prefix_sheet L]
  apply sum_eq_zero
  intro x hx
  by_cases h : sheet (keys m) (blocks P U w a) x = 0
  · rw [h,zero_mul]
  obtain ⟨b,hb,hx'⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [roof,mul_sum]
  apply sum_eq_zero
  intro c hc'
  have hl := (le_min_iff.mp (mem_Icc.mp hx).2).2
  have hz : TH.ht (blocks P U w a c) (k*P+P/2-x) = 0 := by
    by_contra hn
    exact valley_miss hpos hP hw hb hc' (live_slope hx') (live_ht hn) k (Nat.add_sub_of_le hl)
  rw [hz,mul_zero]

theorem peak_of_valleys {a : Seq} {N L : ℕ} (hp : 0 < P a N)
    (hv : ∀ t ≤ 2*N, ∃ y ≤ 2*N, Nat.dist t y ≤ L ∧ S a N y = 0) :
    ∃ t r, peak a N t r ∧ r ≤ L := by
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup' (show (range (2*N+1)).Nonempty by simp)
    (fun t => |S a N t|)
  have ht' : t ≤ 2*N := Nat.le_of_lt_succ (mem_range.mp ht)
  have hmax : |S a N t| = P a N := he.symm
  obtain ⟨y,hy,hyL,hy0⟩ := hv t ht'
  let T := (range (2*N+1)).filter fun z => 2*|S a N z| ≤ P a N
  have hyT : y ∈ T := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    simpa [hy0] using hp.le
  obtain ⟨z,hz,hmin⟩ := T.exists_min_image (Nat.dist t) ⟨y,hyT⟩
  obtain ⟨hzN,hhalf⟩ := mem_filter.mp hz
  have hpos : 1 ≤ Nat.dist t z := by
    by_contra! h
    have htz : t = z := by unfold Nat.dist at h; omega
    subst z
    linarith
  refine ⟨t,Nat.dist t z,⟨ht',hp,hmax,hpos,⟨z,Nat.le_of_lt_succ (mem_range.mp hzN),rfl,hhalf⟩,
    ?_⟩,(hmin y hyT).trans hyL⟩
  intro u hu hdist
  by_contra! hn
  exact (not_le_of_gt hdist) (hmin u (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))

end TH
end

-- Exponential periods and widths, with log N quadratic in m.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {m i r : ℕ}

theorem copy_pos (m : ℕ) : 0 < copies m := by unfold copies; positivity
theorem period_pos (m : ℕ) : 0 < period m := by unfold period; positivity
theorem broad_pos (m : ℕ) : 0 < broad m := by unfold broad; positivity
theorem size_pos (m : ℕ) : 0 < lengthN m :=
  Nat.mul_pos (copy_pos m) (period_pos m)

theorem size_eq (hm : 32 ≤ m) : lengthN m = 2^(16*m^2) := by
  rw [lengthN,copies,period,← pow_add,Nat.sub_add_cancel (by nlinarith : 10*m ≤ 16*m^2)]

theorem room (hm : 32 ≤ m) : 64 * (m+1) * broad m ≤ period m := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (show m+1 ≤ 2^m from Nat.lt_two_pow_self))).trans
  rw [show (64:ℕ) = 2^6 by norm_num,← pow_add,broad,← pow_add,period]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_pos (m i : ℕ) : 0 < width m i := by unfold width; positivity
theorem width_min (m i : ℕ) : width m 0 ≤ width m i :=
  Nat.pow_le_pow_right (by decide) (by omega)
theorem width_succ (m i : ℕ) : width m (i+1) = 2*width m i := by
  rw [width,width,← Nat.add_assoc,pow_succ']
theorem width_bounds (hm : 32 ≤ m) (i : ℕ) (hi : i < m) :
    2 ≤ width m i ∧ width m i ≤ broad m := by
  constructor
  · exact Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ 6*m+i by omega)
  · exact Nat.pow_le_pow_right (by decide) (show 6*m+i ≤ 7*m by omega)

theorem tall_sq (m : ℕ) : tall m ^ 2 = (m:ℝ)^4 * period m := by
  rw [tall,mul_pow,← pow_mul,← pow_mul,period,Nat.cast_pow,Nat.cast_ofNat,
    show 5*m*2=10*m by omega]

theorem amp_height (m i : ℕ) : amp m i * width m i = tall m :=
  div_mul_cancel₀ _ (by exact_mod_cast (width_pos m i).ne' : (width m i:ℝ) ≠ 0)
theorem tall_pos (hm : 32 ≤ m) : 0 < tall m := by unfold tall; positivity

private theorem sq_small (hm : 32 ≤ m) : m^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem amp_bounds (hm : 32 ≤ m) (i : ℕ) (_hi : i < m) :
    0 ≤ amp m i ∧ amp m i ≤ 1 := by
  have h : m^2 * 2^(5*m) ≤ width m i := by
    apply (Nat.mul_le_mul_right _ (sq_small hm)).trans
    rw [← pow_add,width]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw : 0 < (width m i:ℝ) := by exact_mod_cast width_pos m i
  rw [amp,div_le_one hw]
  refine ⟨div_nonneg (tall_pos hm).le hw.le,?_⟩
  unfold tall
  exact_mod_cast h

theorem half_log_two : 1/2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num),
    (by norm_num : (2:ℝ)⁻¹=1/2)]
theorem one_log_two : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
theorem log_size (hm : 32 ≤ m) : Real.log (lengthN m) = 16*(m:ℝ)^2 * Real.log 2 := by
  rw [size_eq hm,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]

theorem log_control (hm : 32 ≤ m) :
    0 ≤ Real.log (lengthN m) ∧ Real.log (lengthN m) ≤ 16*(m:ℝ)^2 ∧
    Real.sqrt (Real.log (lengthN m)) ≤ 4*m := by
  have hl : 0 < Real.log 2 := by linarith [half_log_two]
  have hu : Real.log (lengthN m) ≤ 16*(m:ℝ)^2 := by
    rw [log_size hm]
    exact mul_le_of_le_one_right (by positivity) one_log_two
  refine ⟨by rw [log_size hm]; positivity,hu,?_⟩
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,hu.trans_eq (by ring)⟩

theorem log_radius_lower (hm : 32 ≤ m) (hl : width m 0 ≤ 256*r) :
    Real.sqrt (Real.log (lengthN m)) ≤ Real.log r := by
  have hr : 2^(6*m-8) ≤ r := by
    have h₁ : 256*2^(6*m-8) = width m 0 := by
      rw [show (256:ℕ) = 2^8 by norm_num,← pow_add,width,show 8+(6*m-8)=6*m+0 by omega]
    exact Nat.le_of_mul_le_mul_left (h₁.trans_le hl) (by decide : 0 < 256)
  have hi : 23*(m:ℝ) ≤ 4*((6*m-8:ℕ):ℝ) := by
    exact_mod_cast (show 23*m ≤ 4*(6*m-8) by omega)
  have ht := Real.log_le_log (by positivity : (0:ℝ)<2^(6*m-8))
    (show (2:ℝ)^(6*m-8) ≤ r by exact_mod_cast hr)
  rw [Real.log_pow] at ht
  have hp : 0 < Real.log 2 := by linarith [half_log_two]
  apply le_trans _ ht
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show 23/4*(m:ℝ) ≤ ((6*m-8:ℕ):ℝ) by linarith) hp.le)
  rw [Real.sqrt_le_iff,log_size hm]
  refine ⟨by positivity,?_⟩
  have he : 16 ≤ ((23:ℝ)/4)^2 * Real.log 2 := by linarith [half_log_two]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (m:ℝ)^2 * Real.log 2 by positivity)]

theorem log_radius_upper (hm : 32 ≤ m) (hr : 1 ≤ r) (hu : r ≤ period m) :
    Real.log r ≤ 3 * Real.sqrt (Real.log (lengthN m)) := by
  have hp : 0 < Real.log 2 := by linarith [half_log_two]
  have ht := Real.log_le_log (by positivity : (0:ℝ) < r)
    (show (r:ℝ) ≤ (period m:ℝ) by exact_mod_cast hu)
  rw [period,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
  apply ht.trans
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<3),Real.le_sqrt (by positivity) (log_control hm).1,
    log_size hm]
  have he : ((10:ℝ)/3)^2 * Real.log 2 ≤ 16 := by linarith [one_log_two]
  exact (show (10*(m:ℝ)*Real.log 2/3)^2 =
      ((10:ℝ)/3)^2 * Real.log 2 * ((m:ℝ)^2*Real.log 2) by ring).trans_le
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (m:ℝ)^2 * Real.log 2)).trans_eq (by ring))

end TH
end

-- The full energy estimate and a sharper estimate at unit length.
noncomputable section
namespace TH
open Finset
open scoped Classical
variable {m h : ℕ}

def pulses (m : ℕ) := blocks (period m) (broad m) (width m) (amp m)
def signal (m : ℕ) : Seq := sheet (keys m) (pulses m)

theorem signal_layout (hm : 32 ≤ m) : Layout (lengthN m) (keys m) (pulses m) :=
  peak_layout (broad_pos m) (room hm) (width_bounds hm) (amp_bounds hm)

theorem sum_keys (m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ keys m, f b.2.1) = 2*(copies m:ℝ)*∑ i ∈ range m, f i := by
  simp only [keys,sum_product]
  simp [sum_const,nsmul_eq_mul, ← mul_sum]
  ring

theorem all_scales (hm : 32 ≤ m) (h : ℕ) :
    (∑ x ∈ Icc 1 (2*lengthN m), (D (signal m) (lengthN m) h x)^2) ≤
    16 * (copies m:ℝ) * tall m ^ 2 *
      ∑ i ∈ range m, (min (h:ℝ) (width m i))^2 / (width m i:ℝ) := by
  apply (D_energy (signal_layout hm) h).trans
  let f := fun i => 8 * (width m i:ℝ) * (amp m i * min (h:ℝ) (width m i))^2
  change (∑ b ∈ keys m, f b.2.1) ≤ _
  rw [sum_keys,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hw : 0 < (width m i:ℝ) := by exact_mod_cast width_pos m i
  unfold f amp
  apply le_of_eq
  field_simp
  ring

theorem first_scale (hm : 32 ≤ m) :
    (∑ x ∈ Icc 1 (2*lengthN m), (D (signal m) (lengthN m) 1 x)^2) ≤
      16 * (copies m:ℝ) * tall m ^ 2 * ((m:ℝ) / width m 0) := by
  apply (all_scales hm 1).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _i ∈ range m, (1:ℝ) / width m 0 := by
      apply sum_le_sum
      intro i _
      have hw : (1:ℝ) ≤ width m i := by exact_mod_cast (show 1 ≤ width m i from width_pos m i)
      have hz : 0 < (width m 0:ℝ) := by exact_mod_cast width_pos m 0
      rw [Nat.cast_one,min_eq_left hw,one_pow]
      exact one_div_le_one_div_of_le hz (by exact_mod_cast width_min m i)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem absorb_height (hm : 32 ≤ m) (hh : 1 ≤ h) (hn : h ≤ lengthN m) :
    (m:ℝ)^4 * min (h:ℝ) (width m m:ℝ) ≤ 4*h*Real.log (2*(lengthN m:ℝ)/h)^2 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  by_cases he : h ≤ 2^(8*m^2)
  · have ha : 2^(8*m^2)*h ≤ 2*lengthN m := by
      apply (Nat.mul_le_mul_left _ he).trans
      rw [← pow_add,show 8*m^2+8*m^2=16*m^2 by ring,← size_eq hm]
      omega
    have hb := Real.log_le_log (by positivity : (0:ℝ)<2^(8*m^2))
      ((le_div_iff₀ hh').mpr (show (2:ℝ)^(8*m^2)*h ≤ 2*lengthN m by exact_mod_cast ha))
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hb
    have hc : (m:ℝ)^2 ≤ Real.log (2*(lengthN m:ℝ)/h) := by
      apply le_trans _ hb
      nlinarith [mul_le_mul_of_nonneg_left half_log_two (sq_nonneg (m:ℝ))]
    rw [mul_right_comm (4:ℝ),show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hc 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (min_le_left _ _)
      (by positivity) (by positivity)
  · have ha : (m:ℝ)^4 * width m m ≤ h := by
      have hx : m^4 * width m m ≤ h := by
        apply le_trans _ (not_le.mp he).le
        apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m.lt_two_pow_self.le 4)).trans
        rw [width,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
      exact_mod_cast hx
    have hb : (2:ℝ) ≤ 2*(lengthN m:ℝ)/h := by
      rw [le_div_iff₀ hh']
      exact_mod_cast Nat.mul_le_mul_left 2 hn
    have hc := half_log_two.trans (Real.log_le_log (by norm_num) hb)
    calc
      _ ≤ (m:ℝ)^4 * width m m := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ h := ha
      _ = 4*h*((1:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr

theorem signal_good (hm : 32 ≤ m) : Good (signal m) (lengthN m) 384 := by
  have L := signal_layout hm
  refine ⟨?_,fun _ hi => bounded_sheet L (mem_Icc.mp hi).1, (sheet_sum L _).trans (roof_end L le_rfl)⟩
  intro h hh hn
  apply (all_scales hm h).trans
  calc
    _ ≤ 16 * (copies m:ℝ) * tall m ^ 2 * (6 * min (h:ℝ) (width m m)) :=
      mul_le_mul_of_nonneg_left (dyadic_sum m (width_pos m) (width_succ m)
        (show 0 < (h:ℝ) by exact_mod_cast Nat.lt_of_succ_le hh)) (by positivity)
    _ = 96 * (lengthN m:ℝ) * ((m:ℝ)^4 * min (h:ℝ) (width m m)) := by
      rw [tall_sq,lengthN,Nat.cast_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (absorb_height hm hh hn)
        (show 0 ≤ 96*(lengthN m:ℝ) by positivity)).trans_eq (by ring)

end TH
end

-- The unit-length estimate limits the drop per step. This gives the
-- complementary lower bound on the width of a global peak.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {m t r : ℕ}

theorem P_lower (hm : 32 ≤ m) :
    (copies m:ℝ) * m * tall m ^ 2 / 8 ≤ P (signal m) (lengthN m) := by
  have h := peak_lower (broad_pos m) (room hm) (width_bounds hm) (amp_bounds hm)
    (fun i _ => amp_height m i) (copies m) le_rfl
  apply h.trans
  apply (le_abs_self _).trans
  exact le_sup' (fun t => |S (signal m) (lengthN m) t|)
    (mem_range.mpr (by omega : lengthN m < 2*lengthN m+1))

theorem P_log (hm : 32 ≤ m) :
    1/8192*(lengthN m:ℝ)*Real.log (lengthN m)^2*Real.sqrt (Real.log (lengthN m)) ≤
      P (signal m) (lengthN m) := by
  obtain ⟨h₁,h₂,h₃⟩ := log_control hm
  apply le_trans _ (P_lower hm)
  calc
    _ ≤ 1/8192 * (lengthN m:ℝ) * (16*(m:ℝ)^2)^2 * (4*m) := by gcongr
    _ = _ := by
      rw [lengthN,Nat.cast_mul,tall_sq]
      ring

theorem radius_large (hm : 32 ≤ m) (hp : peak (signal m) (lengthN m) t r)
    (hchange : ∀ y ≤ 2*lengthN m, |S (signal m) (lengthN m) t - S (signal m) (lengthN m) y| ≤
       (Nat.dist t y:ℝ) * ∑ x ∈ Icc 1 (2*lengthN m), D (signal m) (lengthN m) 1 x ^ 2) :
    width m 0 ≤ 256*r := by
  obtain ⟨_,_,he,_,⟨y,hy,hyr,hy'⟩,_⟩ := hp
  have hs := hchange y hy
  rw [hyr] at hs
  have hc := hs.trans (mul_le_mul_of_nonneg_left (first_scale hm) (Nat.cast_nonneg r))
  have hd := abs_sub_abs_le_abs_sub (S (signal m) (lengthN m) t) (S (signal m) (lengthN m) y)
  rw [he] at hd
  let Y : ℝ := (copies m:ℝ) * m * tall m ^ 2
  have hz : 0 < Y := by
    have := copy_pos m
    have := tall_pos hm
    unfold Y
    positivity
  have hw : 0 < (width m 0:ℝ) := by exact_mod_cast width_pos m 0
  have hu : Y/16 ≤ r * (16 * (copies m:ℝ) * tall m ^ 2 * ((m:ℝ) / width m 0)) := by
    unfold Y
    linarith only [hd,hc,hy',P_lower hm]
  have hb : Y * (width m 0:ℝ) ≤ Y * (256*(r:ℝ)) := by
    apply le_trans (b:=16 * ((r:ℝ) * (16 * (copies m:ℝ) * tall m ^ 2 *
       ((m:ℝ) / width m 0))) * width m 0)
    · apply mul_le_mul_of_nonneg_right _ hw.le
      linarith only [hu]
    · unfold Y
      apply le_of_eq
      field_simp
      ring
  exact_mod_cast (le_of_mul_le_mul_left hb hz)

theorem wide_peak (hm : 32 ≤ m) :
    ∃ t r, peak (signal m) (lengthN m) t r ∧ r ≤ period m := by
  have hc := copy_pos m
  have hz := tall_pos hm
  have he : 0 < P (signal m) (lengthN m) :=
    lt_of_lt_of_le (by positivity) (P_lower hm)
  exact peak_of_valleys he (valley (broad_pos m) (room hm) (width_bounds hm) (amp_bounds hm))

end TH
end

-- The resulting lengths are unbounded and the constants are uniform.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem peak_examples :
    ∃ B u : ℝ, 0 < B ∧ 0 < u ∧
    ∀ X : ℕ, ∃ N : ℕ, 16 ≤ N ∧ X ≤ N ∧
    ∃ (a : Seq) (t r : ℕ), Good a N B ∧ peak a N t r ∧
    Real.sqrt (Real.log N) ≤ Real.log r ∧ Real.log r ≤ 3*Real.sqrt (Real.log N) ∧
    u*N*Real.log N^2*Real.sqrt (Real.log N) ≤ P a N := by
  refine ⟨384,1/8192,by norm_num,by norm_num,?_⟩
  intro X
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 32+X ≤ m := ⟨_,le_rfl⟩
  have hm' : 32 ≤ m := by omega
  have hN : m < lengthN m := by
    rw [size_eq hm']
    exact lt_of_le_of_lt (by nlinarith : m ≤ 16*m^2) Nat.lt_two_pow_self
  obtain ⟨t,r,hp,hr⟩ := wide_peak hm'
  have hlow := radius_large hm' hp (fun y hy => S_change _ _ t y hp.1 hy)
  exact ⟨lengthN m,by omega,by omega,signal m,t,r,signal_good hm',hp,
    log_radius_lower hm' hlow,log_radius_upper hm' hp.2.2.2.1 hr,P_log hm'⟩

end TH
end

theorem Conjectures.TriangleLogSaving.H5 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let peak := fun (a : ℕ → ℝ) (N t r : ℕ) =>
  t ≤ 2*N ∧ 0 < P a N ∧ |S a N t| = P a N ∧ 1 ≤ r ∧
  (∃ y ≤ 2*N, Nat.dist t y = r ∧ 2*|S a N y| ≤ P a N) ∧
  ∀ y ≤ 2*N, Nat.dist t y < r → P a N < 2*|S a N y|
(∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∀ (N t r : ℕ) (a : ℕ → ℝ),
  16 ≤ N → Good a N B → peak a N t r →
  P a N ≤ K*N*Real.log N^2*(1+Real.log r)) ∧
(∃ B u : ℝ, 0 < B ∧ 0 < u ∧
∀ X : ℕ, ∃ N : ℕ, 16 ≤ N ∧ X ≤ N ∧
∃ (a : ℕ → ℝ) (t r : ℕ), Good a N B ∧ peak a N t r ∧
Real.sqrt (Real.log N) ≤ Real.log r ∧ Real.log r ≤ 3*Real.sqrt (Real.log N) ∧
u*N*Real.log N^2*Real.sqrt (Real.log N) ≤ P a N)) := by
  exact ⟨TH.peak_upper, TH.peak_examples⟩
