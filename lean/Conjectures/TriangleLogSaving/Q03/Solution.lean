import Conjectures.TriangleLogSaving.Q03.ContTransfer
namespace StepVariance
open CutAvg Finset
noncomputable section

def D (h x : ℕ) := E x - E (x-h)
def mirror (N h : ℕ) := ∑ x ∈ Ico 1 N, D h x * D h (N-x)
def levels (n : ℕ) := (range n).filter (fun i => 2 * 2^i ≤ n)

theorem E_zero : E 0 = 0 := by simp [E]

theorem mirror_square (N h : ℕ) :
    |mirror N h| ≤ ∑ x ∈ Ico 1 N, D h x ^ 2 := by
  have he : (∑ j ∈ Ico 1 N, D h (N-j)^2) = ∑ j ∈ Ico 1 N, D h j ^ 2 := by
    refine sum_bij' (fun j _ => N-j) (fun j _ => N-j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro j hj;simp only [mem_Ico] at hj ⊢;omega
  have hp (j : ℕ) : |D h j * D h (N-j)| ≤ (D h j^2+D h (N-j)^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (D h j-D h (N-j)),sq_nonneg (D h j+D h (N-j))]
  unfold mirror
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hp j))).trans
  rw [←sum_div,sum_add_distrib,he]
  linarith

theorem mirror_split {N h : ℕ} (hh : h < N) :
    (∑ x ∈ Ico 1 N, D h x^2) =
      (∑ x ∈ Icc 1 h, E x^2) + ∑ j ∈ Ico 1 (N-h), inc h j := by
  have hs : (∑ x ∈ Ico 1 N, D h x^2) =
      (∑ x ∈ Ico 1 (h+1), D h x^2) + ∑ x ∈ Ico (h+1) N, D h x^2 := by
    rw [sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega)]
    ring
  rw [hs]
  congr 1
  · rw [show Ico 1 (h+1) = Icc 1 h by ext i;simp only [mem_Icc,mem_Ico];omega]
    apply sum_congr rfl
    intro i hi
    rw [D,Nat.sub_eq_zero_of_le (mem_Icc.mp hi).2,E_zero,sub_zero]
  · rw [show Ico (h+1) N = Ico (1+h) (N-h+h) by rw [Nat.add_comm 1 h,Nat.sub_add_cancel hh.le],
      ←sum_Ico_add (fun x => D h x^2) 1 (N-h) h]
    apply sum_congr rfl
    intro i _
    rw [D,Nat.add_sub_cancel_left,add_comm h,inc]

theorem mirror_bound {A : ℝ} (ha : Cramer A) {h N P : ℕ}
    (hh : 1 ≤ h) (hn : h < N) (hp : N ≤ P) :
    |mirror N h| ≤ 17*A*(h:ℝ)^2 + scan P h := by
  apply (mirror_square N h).trans
  rw [mirror_split hn]
  have hb : (∑ j ∈ Ico 1 (N-h), inc h j) ≤ ∑ j ∈ Ico 1 P, inc h j := by
    apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
    exact fun _ _ _ => sq_nonneg _
  rw [split_inc h 1 h P hh (by omega)] at hb
  have hx := crude_diff ha (h:=h) (a:=1) (b:=h) (X:=2*h) le_rfl (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hx
  unfold scan
  linarith only [ha h,hb,hx]

theorem levels_eq {n : ℕ} (hn : 2 ≤ n) : levels n = range (Nat.log 2 n) := by
  ext i
  simp only [levels,mem_filter,mem_range,←pow_succ',
    ←Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)]
  have := Nat.log_le_self 2 n
  omega

theorem scale_le {n : ℕ} (hn : 2 ≤ n) :
    ell ((2:ℝ)^(Nat.log 2 n+1)) ≤ 4 * Real.log n := by
  have h : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd := Real.log_le_log (by norm_num : (0:ℝ)<2) ht
  calc
    _ ≤ Real.log ((2:ℝ)^3*n) := Real.log_le_log (by positivity) (by rw [pow_succ (2:ℝ) (Nat.log 2 n)];linarith)
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) (by linarith),Real.log_pow]
      norm_num
      linarith

theorem mirror_total (rh : RiemannHypothesis) (hi : SmallGood) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ i ∈ levels n, |mirror n (2^i)| / (2 * (2:ℝ)^i)) ≤ C*n*(Real.log n)^2 := by
  obtain ⟨A,hA,ha⟩ := energy rh
  obtain ⟨B,hB,hb⟩ := scan_total rh hi
  refine ⟨68*A+32*B,by positivity,fun n hn => ?_⟩
  let k := Nat.log 2 n
  have hk : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hP : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ht : (2:ℝ)^k ≤ n := by exact_mod_cast hk
  have hu : (2:ℝ)^(k+1) ≤ 2*n := by rw [pow_succ'];linarith
  have hy (i : ℕ) (hi' : i ∈ levels n) :
      |mirror n (2^i)|/(2 * (2:ℝ)^i) ≤
        17*A*(2:ℝ)^i + scan (2^(k+1)) (2^i)/(2:ℝ)^i := by
    have hh : 1 ≤ (2:ℕ)^i := one_le_pow₀ (by norm_num)
    have hw := (mem_filter.mp hi').2
    have hw' := mirror_bound ha hh (by omega : 2^i < n) hP.le
    rw [Nat.cast_pow,Nat.cast_ofNat] at hw'
    apply (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < (2:ℝ)^i)
      (by linarith [show 0 < (2:ℝ)^i by positivity] : (2:ℝ)^i ≤ 2*2^i)).trans
    apply (div_le_div_of_nonneg_right hw' (by positivity : 0 ≤ (2:ℝ)^i)).trans_eq
    rw [add_div]
    field_simp
  apply (sum_le_sum hy).trans
  rw [sum_add_distrib,←mul_sum]
  have hg : (∑ i ∈ levels n, (2:ℝ)^i) ≤ n := by
    rw [levels_eq hn,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
    norm_num
    exact ht.trans (le_add_of_nonneg_right zero_le_one)
  have hl : 1/2 ≤ Real.log n := logx (by exact_mod_cast hn)
  have hl' := pow_le_pow_left₀ (by norm_num) hl 2
  have hz := pow_le_pow_left₀ (ell_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n:=k+1))).le (scale_le hn) 2
  have hu' := mul_le_mul (mul_le_mul_of_nonneg_left hu hB.le) hz (sq_nonneg _) (by positivity)
  apply (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 17*A))
    ((hb (k+1) (levels n)).trans hu')).trans
  linarith only [mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ A*n)]

end
end StepVariance

namespace StepVariance
open CutAvg Finset
noncomputable section

def avg (n h : ℕ) := (∑ j ∈ range h, S (n-j))/(h:ℝ)
def layer (n h : ℕ) := avg n h - avg n (2*h)

theorem shift_conv (N a b : ℕ) :
    (∑ x ∈ Ico 1 N, E (x-a) * E (N-x-b)) = R (N-a-b) := by
  have hs : Ico (1+a) (N-b) ⊆ Ico 1 N := Ico_subset_Ico (by omega) (by omega)
  have hh (x : ℕ) (_ : x ∈ Ico 1 N) (hx : x ∉ Ico (1+a) (N-b)) :
      E (x-a)*E (N-x-b) = 0 := by
    rw [mem_Ico] at hx
    rcases (by omega : x ≤ a ∨ N-x ≤ b) with ha|hb
    · rw [Nat.sub_eq_zero_of_le ha,E_zero,zero_mul]
    · rw [Nat.sub_eq_zero_of_le hb,E_zero,mul_zero]
  rw [←sum_subset hs hh,R]
  refine sum_bij' (fun x _ => x-a) (fun j _ => j+a) ?_ ?_ ?_ ?_ ?_
  all_goals intro j hj;simp only [mem_Ico] at hj ⊢
  all_goals first | omega | rw [show N-j-b=N-a-b-(j-a) by omega]

theorem mirror_id (n h : ℕ) :
    mirror n h = R n-R (n-h)-R (n-h)+R (n-2*h) := by
  have hb (a b : ℕ) := shift_conv n a b
  have h₁ := hb 0 0
  have h₂ := hb 0 h
  have h₃ := hb h 0
  simp only [Nat.sub_zero] at h₁ h₂ h₃
  unfold mirror D
  simp_rw [sub_mul,mul_sub,sum_sub_distrib]
  rw [h₁,h₂,h₃,hb h h,Nat.sub_sub,←two_mul]
  ring

theorem sum_R (n : ℕ) :
    R n = ∑ x ∈ Icc 1 n, E x * E (n-x) := by
  apply sum_subset
  · intro x hx
    simp only [mem_Icc,mem_Ico] at hx ⊢
    omega
  · intro x hx hy
    simp only [mem_Icc,mem_Ico] at hx hy
    rw [show n-x=0 by omega,E_zero,mul_zero]

theorem R_step (n : ℕ) : R n - R (n-1) = S n := by
  cases n with
  | zero => simp [S]
  | succ n =>
    rw [show n+1-1=n by omega,R,show Ico 1 (n+1) = Icc 1 n by
      ext i;simp only [mem_Icc,mem_Ico];omega,sum_R n,←sum_sub_distrib]
    have he : S (n+1) = ∑ a ∈ Icc 1 n, z a * E (n+1-a) := by
      unfold S
      rw [sum_Icc_succ_top (by omega),Nat.sub_self,Icc_eq_empty_of_lt (by omega : (0:ℕ)<1),sum_empty,add_zero]
      apply sum_congr rfl
      intro a _
      rw [←mul_sum,E]
    rw [he]
    refine sum_bij' (fun x _ => n+1-x) (fun x _ => n+1-x) ?_ ?_ ?_ ?_ ?_
    all_goals intro x hx;simp only [mem_Icc] at hx ⊢
    all_goals try omega
    rw [show n+1-(n+1-x)=x by omega,←mul_sub,mul_comm (z _),
      show n+1-x=n-x+1 by omega]
    have ht : E (n-x+1)-E (n-x)=z (n-x+1) := by
      rw [E,E,sum_Icc_succ_top (by omega),add_sub_cancel_left]
    rw [ht]

theorem avg_id (n h : ℕ) : avg n h = (R n-R (n-h))/(h:ℝ) := by
  have ht := sum_range_sub' (fun j => R (n-j)) h
  simp only [Nat.sub_zero,←Nat.sub_sub,R_step] at ht
  rw [avg,ht]

theorem layer_id (n h : ℕ) (hh : 0 < h) :
    layer n h = mirror n h / (2*(h:ℝ)) := by
  rw [layer,avg_id,avg_id,mirror_id,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem telescope (n k : ℕ) :
    (∑ i ∈ range k, layer n (2^i)) = S n - avg n (2^k) := by
  have hu : avg n 1 = S n := by simp [avg]
  simpa only [layer,pow_succ',pow_zero,hu] using sum_range_sub' (fun i => avg n (2^i)) k

end
end StepVariance

namespace StepVariance
open CutAvg Finset
noncomputable section

theorem variation (rh : RiemannHypothesis) (hi : SmallGood) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ i ∈ levels n, |layer n (2^i)|) ≤ C*n*(Real.log n)^2 := by
  obtain ⟨C,hC,h⟩ := mirror_total rh hi
  refine ⟨C,hC,fun n hn => le_trans ?_ (h n hn)⟩
  apply sum_le_sum
  intro i _
  rw [layer_id _ _ (by positivity),Nat.cast_pow,Nat.cast_ofNat,abs_div,abs_of_pos
    (by positivity : 0 < 2*(2:ℝ)^i)]

theorem coarse (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |avg n (2^Nat.log 2 n)| ≤ A*n*(Real.log n)^2 := by
  obtain ⟨C,hC,h⟩ := R_bound rh
  refine ⟨16*C,by positivity,fun n hn => ?_⟩
  let H := (2:ℕ)^Nat.log 2 n
  have hh : 0 < H := by unfold H;positivity
  have hx : n ≤ 2*H := by
    unfold H
    rw [←pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) n).le
  have hy : (n:ℝ) ≤ 2*H := by exact_mod_cast hx
  have hz : ((n-H:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n H
  change |avg n H| ≤ _
  rw [avg_id,abs_div,abs_of_pos (by positivity : 0 < (H:ℝ))]
  have hu : |R n-R (n-H)| ≤ 2*C*(n:ℝ)^2 := by
    apply ((abs_sub _ _).trans (add_le_add (h n) (h (n-H)))).trans
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2) hC.le]
  refine (show |R n-R (n-H)| / (H:ℝ) ≤ 4*C*n from (div_le_iff₀ (by positivity)).mpr
    (hu.trans (by linarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ C*n)]))).trans ?_
  have hl : 1/2 ≤ Real.log n := logx (by exact_mod_cast hn)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2)
    (by positivity : 0 ≤ C*n)]

theorem complete (hi : RiemannHypothesis → Input) (rh : RiemannHypothesis) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ i ∈ levels n, |layer n (2^i)|) ≤ C*n*(Real.log n)^2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → |S n| ≤ C*n*(Real.log n)^2) := by
  have hv := variation rh (small_good (hi rh))
  refine ⟨hv,?_⟩
  obtain ⟨C,hC,hc⟩ := hv
  obtain ⟨A,hA,ha⟩ := coarse rh
  refine ⟨C+A,by positivity,fun n hn => ?_⟩
  have hh := hc n hn
  rw [levels_eq hn] at hh
  have hs := (abs_sum_le_sum_abs _ _).trans hh
  rw [telescope] at hs
  have h := (abs_add_le (S n - avg n (2^Nat.log 2 n)) (avg n (2^Nat.log 2 n))).trans
    (add_le_add hs (ha n hn))
  rw [sub_add_cancel] at h
  exact h.trans_eq (by ring)

end
end StepVariance
