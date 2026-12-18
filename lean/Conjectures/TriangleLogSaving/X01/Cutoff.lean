import Conjectures.TriangleLogSaving.Q03.Solution
import Conjectures.TriangleLogSaving.Am112.AmShift
namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem vm_mass (N : ℕ) (S : Finset ℕ) (hN : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S, Λ n) ≤ 8*N := by
  have hh : S ⊆ Icc 0 N := fun n h => mem_Icc.mpr ⟨Nat.zero_le _,hN n h⟩
  apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans
  have hv := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at hv
  apply hv.trans
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity)

theorem vm_nn (n : ℕ) : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg

def win (h a : ℕ) := Ioc (a-h) a
def massWin (h a : ℕ) := ∑ n ∈ win h a, Λ n

theorem D_repr (h a : ℕ) :
    D h a = massWin h a - ((win h a).card:ℝ) := by
  have hu : Icc 1 (a-h) ∪ win h a = Icc 1 a := by
    ext i; simp only [mem_union,mem_Icc,win,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 (a-h)) (win h a) := by
    rw [disjoint_left]; intro i hi hj; simp only [win,mem_Icc,mem_Ioc] at hi hj; omega
  rw [D,E,E,←hu,sum_union hd,add_sub_cancel_left]
  simp only [z,massWin,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]

theorem win_le (h a : ℕ) : ((win h a).card:ℝ) ≤ h := by
  rw [win,Nat.card_Ioc]
  exact_mod_cast (show a-(a-h) ≤ h by omega)

theorem sum_win (N h : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ a ∈ Ico 1 N, ∑ n ∈ win h a, f n) ≤ h * ∑ n ∈ Icc 1 N, f n := by
  have hw (a : ℕ) (ha : a ∈ Ico 1 N) : win h a = (Icc 1 N).filter (fun n => a ∈ Ico n (n+h)) := by
    ext n; simp only [win,mem_Ioc,mem_filter,mem_Icc,mem_Ico] at ha ⊢; omega
  have ht (a : ℕ) (ha : a ∈ Ico 1 N) : (∑ n ∈ win h a, f n) =
      ∑ n ∈ Icc 1 N, if a ∈ Ico n (n+h) then f n else 0 := by rw [hw a ha,sum_filter]
  rw [sum_congr rfl ht,sum_comm,mul_sum]
  refine sum_le_sum ?_
  intro n _
  rw [←sum_filter]
  have hs : ((Ico 1 N).filter (fun a => a ∈ Ico n (n+h))) ⊆ Ico n (n+h) :=
    fun _ ha => (mem_filter.mp ha).2
  refine (sum_le_sum_of_subset_of_nonneg hs (f:=fun _ => f n) (fun _ _ _ => hf n)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem card_le (N : ℕ) : ((Ico 1 N).card:ℝ) ≤ N := by
  rw [Nat.card_Ico]
  exact_mod_cast Nat.sub_le N 1

theorem abs_D (N h : ℕ) :
    (∑ a ∈ Ico 1 N, |D h a|) ≤ 9*N*(h:ℝ) := by
  have ha (a : ℕ) : |D h a| ≤ massWin h a + h := by
    have hp : 0 ≤ massWin h a := sum_nonneg (fun n _ => vm_nn n)
    rw [D_repr]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hp,abs_of_nonneg (Nat.cast_nonneg _)]
      exact add_le_add le_rfl (win_le h a))
  apply (sum_le_sum (s:=Ico 1 N) (fun a _ => ha a)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hb := (sum_win N h (fun n => Λ n) vm_nn).trans
    (mul_le_mul_of_nonneg_left (vm_mass N (Icc 1 N) (fun _ hn => (mem_Icc.mp hn).2))
      (Nat.cast_nonneg h))
  unfold massWin
  linarith only [hb,mul_le_mul_of_nonneg_right (card_le N) (Nat.cast_nonneg (α:=ℝ) h)]

def localWeight (h n : ℕ) := (Λ n)^2 + ∑ d ∈ Icc 1 h, Λ n * Λ (n+d)

theorem local_nonneg (h n : ℕ) : 0 ≤ localWeight h n :=
  by exact add_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => mul_nonneg (vm_nn _) (vm_nn _)))

theorem vm_half (h a n : ℕ) (hn : n ∈ win h a) :
    (∑ j ∈ win h a, if n ≤ j then Λ n*Λ j else 0) ≤ localWeight h n := by
  rw [←sum_filter]
  have hs : ((win h a).filter (fun j => n ≤ j)) ⊆ Icc n (n+h) := by
    intro j hj
    simp only [mem_filter,win,mem_Ioc,mem_Icc] at hn hj ⊢; omega
  apply (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun j => Λ n*Λ j) (fun _ _ _ => mul_nonneg (vm_nn _) (vm_nn _))).trans_eq
  have he : Icc n (n+h) = insert n (Ioc n (n+h)) := by
    ext i; simp only [mem_Icc,mem_insert,mem_Ioc]; omega
  rw [he,sum_insert (by simp),localWeight,sq]
  congr 1
  refine sum_bij' (fun j _ => j-n) (fun i _ => n+i) ?_ ?_ ?_ ?_ ?_
  all_goals intro j hj; simp only [mem_Icc,mem_Ioc] at hj ⊢
  all_goals first | omega | rw [Nat.add_sub_of_le (by omega : n ≤ j)]

theorem mass_sq (h a : ℕ) :
    massWin h a ^ 2 ≤ 2*∑ n ∈ win h a, localWeight h n := by
  let g (i j : ℕ) := if i ≤ j then Λ i*Λ j else 0
  have hx (i j : ℕ) : Λ i*Λ j ≤ g i j + g j i := by
    unfold g
    split_ifs <;> first | omega | linarith only [mul_nonneg (vm_nn i) (vm_nn j)]
  rw [massWin,sq,sum_mul]
  simp only [mul_sum]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hx i j))).trans
  simp only [sum_add_distrib]
  rw [sum_comm (s:=win h a) (t:=win h a) (f:=fun i j => g j i),←two_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun n hn => vm_half h a n hn)) (by norm_num : (0:ℝ) ≤ 2)

theorem D_sq_arith (h a : ℕ) :
    D h a ^ 2 ≤ 4*(∑ n ∈ win h a, localWeight h n) + 2*(h:ℝ)^2 := by
  rw [D_repr]
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) (win_le h a) 2
  linarith only [mass_sq h a,hw,sq_nonneg (massWin h a + ((win h a).card:ℝ))]

theorem diag (N : ℕ) (hn : 4 ≤ N) : (∑ n ∈ Icc 1 N, (Λ n)^2) ≤ 8*N*log N := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (vm_mass N (Icc 1 N) (fun _ hn => (mem_Icc.mp hn).2)) (zero_le_one.trans (logN hn)))
  rw [sum_mul]
  apply sum_le_sum
  intro n h
  obtain ⟨hn₀,hn'⟩ := mem_Icc.mp h
  rw [sq]
  exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by positivity) (by exact_mod_cast hn'))) (vm_nn _)

theorem short_D :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → h ≤ N → (h:ℝ) ≤ (log N)^2 →
      (∑ a ∈ Ico 1 N, D h a ^ 2) ≤ C*N*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := PairBudget.shift
  refine ⟨34+4*A,by positivity,fun N h hn hh hs => ?_⟩
  by_cases hi : h = 0
  · simp [hi,D]
  have hl := logN (by omega : 4 ≤ N)
  have hw : (∑ n ∈ Icc 1 N, localWeight h n) ≤ 8*N*log N + A*N*h := by
    unfold localWeight
    rw [sum_add_distrib,sum_comm (s:=Icc 1 N) (t:=Icc 1 h)]
    exact add_le_add (diag N (by omega)) (ha N h (by omega) hh)
  have hx := (sum_win N h (localWeight h) (local_nonneg h)).trans
    (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
  apply (sum_le_sum (fun a _ => D_sq_arith h a)).trans
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have ht := mul_le_mul_of_nonneg_right (card_le N) (by positivity : 0 ≤ 2*(h:ℝ)^2)
  have hh' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (4*A+2)*N*h)
  have hl' := mul_le_mul_of_nonneg_left (show log N ≤ (log N)^2 by nlinarith)
    (by positivity : 0 ≤ 32*(N:ℝ)*h)
  linarith only [hx,ht,hh',hl']

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section



theorem dyadic {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {a N : ℕ} {B C : ℝ} (hb : 0 ≤ B)
    (hbase : ∀ n : ℕ, n ≤ N → n ≤ 1 ∨ n ≤ 2*a → (∑ i ∈ Ico 1 n, f i) ≤ C)
    (hblock : ∀ M : ℕ, 1 ≤ M → a ≤ M → M ≤ N → (∑ i ∈ Ico M (2*M), f i) ≤ B*M) :
    ∀ n : ℕ, n ≤ N → (∑ i ∈ Ico 1 n, f i) ≤ C + 3*B*n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hj : n ≤ 1 ∨ n ≤ 2*a
    · exact (hbase n hn hj).trans (le_add_of_nonneg_right (by positivity))
    let M := (n+1)/2
    have hm : 1 ≤ M := by unfold M; omega
    have hm' : M < n := by unfold M; omega
    have ha : a ≤ M := by unfold M; omega
    have hf' : (∑ i ∈ Ico M n, f i) ≤ B*M :=
      (sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico le_rfl (by unfold M; omega : n ≤ 2*M))
        (fun i _ _ => hf i)).trans (hblock M hm ha (hm'.le.trans hn))
    have hs : (∑ i ∈ Ico 1 n, f i) = (∑ i ∈ Ico 1 M, f i) + ∑ i ∈ Ico M n, f i := by
      rw [sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ hm,sum_Ico_eq_sub _ hm'.le]
      ring
    rw [hs]
    have hc : 4*(M:ℝ) ≤ 3*n := by exact_mod_cast (show 4*M ≤ 3*n by unfold M; omega)
    linarith only [ih M hm' (hm'.le.trans hn),hf',mul_le_mul_of_nonneg_left hc hb]

theorem dyadic_zero {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {N : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hblock : ∀ M : ℕ, 1 ≤ M → M ≤ N → (∑ i ∈ Ico M (2*M), f i) ≤ B*M) :
    (∑ i ∈ Ico 1 N, f i) ≤ 3*B*N := by
  have hp (n : ℕ) (_ : n ≤ N) (hn : n ≤ 1 ∨ n ≤ 2*0) :
      (∑ i ∈ Ico 1 n, f i) ≤ 0 := by
    rw [Ico_eq_empty_of_le (by omega),sum_empty]
  simpa only [zero_add] using dyadic hf hb hp (fun M hm _ => hblock M hm) N le_rfl

theorem ell_le {N : ℕ} (hn : 16 ≤ N) {T : ℝ} (ht : 1 ≤ T) (hu : T ≤ 4*N) :
    (ell T)^2 ≤ 4*(log N)^2 := by
  have hv : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hw : 4*T ≤ (N:ℝ)^2 := by nlinarith
  have hk := log_le_log (by positivity : 0 < 4*T) hw
  rw [Real.log_pow,Nat.cast_ofNat] at hk
  exact (pow_le_pow_left₀ (ell_pos ht).le hk 2).trans_eq (by ring)

theorem time_le {M h : ℕ} (hh : 1 ≤ h) (hm : h ≤ M) :
    1 ≤ (M:ℝ)/h ∧ (M:ℝ)/h ≤ M := by
  have hr : (1:ℝ) ≤ h := by exact_mod_cast hh
  constructor
  · rw [le_div_iff₀ (by positivity),one_mul]; exact_mod_cast hm
  · exact div_le_self (by positivity) hr

theorem large_scalar {M h A B C U v t x y z L : ℝ}
    (hp : 0 < M) (hq : 1 ≤ h) (hA : 0 < A) (hB : 0 < B)
    (hl : L^2 ≤ h)
    (ha : U^2 ≤ 4*L^2) (hb : v^2 ≤ 4*L^2) (hc : t^2 ≤ 4*L^2)
    (hx : x ≤ B*M^2*t^2/(M/h)) (hy : y ≤ A*(4*M)*v^2) (hz : z ≤ A*(M/h)*t^2) :
    16*M*(C*U^2)^2+32*x+32*y+2*h^2*z ≤
      (256*C^2+128*B+520*A)*h*L^2*M := by
  have hh : 0 < h := by linarith
  have ha' : (U^2)^2 ≤ 16*h*L^2 := by
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans
      (by linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg L)])
  have hx' : x ≤ 4*B*M*h*L^2 := by
    apply (hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity))).trans_eq
    field_simp
  have hz' : h^2*z ≤ 4*A*M*h*L^2 := by
    apply (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
      (sq_nonneg h)).trans_eq
    field_simp
  have hy' : y ≤ A*(4*M)*(4*L^2)*h :=
    (hy.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) hq)
  linarith only [mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 16*M*C^2),hx',hy',hz']

theorem large_band (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N M h : ℕ, 16 ≤ N → 1 ≤ h → h ≤ M → M ≤ N →
      (log N)^2 ≤ (h:ℝ) → bandE M h ≤ C*h*(log N)^2*M := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨A,hA,ha⟩ := derivative_area rh Z
  obtain ⟨B,hB,hb⟩ := high_area rh Z
  obtain ⟨C,hC,hc⟩ := block_formula rh Z
  refine ⟨256*C^2+128*B+520*A,by positivity,fun N M h hn hh hhm hm hl => ?_⟩
  let T := (M:ℝ)/h
  obtain ⟨ht,hu⟩ := time_le hh hhm
  have hp : 0 < (M:ℝ) := by exact_mod_cast hh.trans hhm
  have ht' : (1:ℝ) ≤ 4*M := by exact_mod_cast (show 1 ≤ 4*M by omega)
  have h₁ := hb M T hp ht (high Z M T) (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
  have h₂ := ha M (4*M) hp ht' (high Z M T)
    (fun n hn => (finite_num_window Z _).mem_toFinset.mp (mem_filter.mp hn).1)
  have h₃ := ha M T hp ht (low Z M T) (fun n hn => (mem_filter.mp hn).2)
  have hv : (M:ℝ) ≤ N := by exact_mod_cast hm
  apply (hc M h (by omega) hhm T).trans
  exact large_scalar hp (by exact_mod_cast hh) hA hB hl
    (ell_le hn (by linarith : (1:ℝ) ≤ M) (by linarith)) (ell_le hn ht' (by linarith))
    (ell_le hn ht (by linarith)) h₁ h₂ h₃

theorem variance (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → h < N →
      (∑ a ∈ Ico 1 N, D h a ^ 2) ≤ C*N*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := energy rh
  obtain ⟨B,hB,hb⟩ := large_band rh
  obtain ⟨C,hC,hc⟩ := short_D
  refine ⟨37*A+3*B+C,by positivity,fun N h hn hh => ?_⟩
  rcases le_total (h:ℝ) ((log N)^2) with hs|hs
  · exact (hc N h hn hh.le hs).trans (by
      gcongr; linarith)
  have hl := one_le_pow₀ (n:=2) (logN (by omega : 4 ≤ N))
  have hp : 1 ≤ h := by exact_mod_cast (hl.trans hs)
  have hx (n : ℕ) (_ : n ≤ N) (he : n ≤ 1 ∨ n ≤ 2*h) :
      (∑ j ∈ Ico 1 n, inc h j) ≤ 36*A*(h:ℝ)^2 := by
    have hu := crude_diff (A:=A) ha (a:=1) (b:=n) (h:=h) (X:=3*h) le_rfl (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hu
    linarith only [hu]
  have hw := dyadic (f:=inc h) (fun _ => sq_nonneg _)
    (by positivity : 0 ≤ B*h*(log N)^2) hx
    (fun M _ hm hm' => hb N M h hn hp hm hm' hs) (N-h) (by omega)
  rw [mirror_split hh]
  have hy : A*(h:ℝ)^2 ≤ A*N*h*(log N)^2 := by
    rw [sq,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hh.le : (h:ℝ) ≤ N) hA.le) (Nat.cast_nonneg h)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have ht : ((N-h:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N h
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*(B*h*(log N)^2))
  linarith only [ha h,hw,hy,ht',show 0 ≤ C*N*h*(log N)^2 by positivity]

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def slice (Z : ZetaZeroEnumeration) (T : ℝ) := (finite_num_window Z T).toFinset

def beyond (Z : ZetaZeroEnumeration) (N : ℕ) (T : ℝ) :=
  (slice Z N).filter (fun n => ¬|(Z.zero n).im| ≤ T)

def W (Z : ZetaZeroEnumeration) (T : ℝ) (b : ℕ) := (b:ℝ)*(F Z (slice Z T) b).re

def tailW (Z : ZetaZeroEnumeration) (N : ℕ) (T : ℝ) (b : ℕ) :=
  (b:ℝ)*(F Z (beyond Z N T) b).re

def grad (Z : ZetaZeroEnumeration) (T : ℝ) (b : ℕ) := W Z T b - W Z T (b-1)

theorem slice_mem (Z : ZetaZeroEnumeration) (T : ℝ) (i : ℕ) :
    i ∈ slice Z T ↔ |(Z.zero i).im| ≤ T := (finite_num_window Z _).mem_toFinset

theorem W_zero (Z : ZetaZeroEnumeration) (T : ℝ) : W Z T 0 = 0 := by simp [W]

theorem slice_re (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (T : ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    (F Z (slice Z T) j).re = 2*(spec j (positiveOrdinates rh T)).re := by
  rw [←cut_real rh Z (by positivity : 0 < (j:ℝ)),
    tsum_eq_sum (f:=fun n => cut j T (Z.zero n)) (s:=slice Z T)
      (fun n hn => ite_eq_right (fun h => hn ((slice_mem Z T n).mpr h)))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [cut,ite_eq_left ((slice_mem Z T i).mp hi)]

theorem slice_parts (Z : ZetaZeroEnumeration) {N : ℕ} {T : ℝ}
    (ht : T ≤ N) (j : ℕ) :
    W Z T j + tailW Z N T j = (j:ℝ)*(F Z (slice Z N) j).re := by
  have he : slice Z T = (slice Z N).filter (fun n => |(Z.zero n).im| ≤ T) := by
    ext i
    simp only [slice_mem,mem_filter]
    exact ⟨fun h => ⟨h.trans ht,h⟩,And.right⟩
  rw [W,tailW,he,←mul_add,←Complex.add_re]
  unfold F beyond
  rw [sum_filter_add_sum_filter_not]

theorem uniform_err (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N b : ℕ) (T : ℝ), 16 ≤ N → 1 ≤ b → b ≤ N → T ≤ N →
      |(b:ℝ)*E b + W Z T b + tailW Z N T b| ≤ A*N*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := E_error rh
  refine ⟨A,hA,fun N b T hn hb hu ht => ?_⟩
  rw [add_assoc,slice_parts Z ht,←mul_add,slice_re rh Z (N:ℝ) hb,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul (by exact_mod_cast hu : (b:ℝ) ≤ N) (ha N (by omega) b hb hu)
    (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by rw [budget];ring)

theorem sq_re (z : ℂ) : z.re^2 ≤ ‖z‖^2 :=
  sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))

theorem low_area (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ A : ℝ, 0 < A ∧ ∀ M T : ℝ, 0 < M → 1 ≤ T →
      sqArea (F Z (slice Z T)) M (4*M) ≤ A*M^2*T*(ell T)^2 := by
  obtain ⟨A,hA,ha⟩ := zero_mean Z
  obtain ⟨B,hB,hb⟩ := low_energy Z
  refine ⟨16*A*B,by positivity,fun M T hm ht => ?_⟩
  let s := slice Z T
  have hx (i : ℕ) : ‖invCoef Z i‖ ≤ 2 := by
    have hy := Complex.re_le_norm (Z.zero i)
    rw [strip_re rh (Z.mem_strip i)] at hy
    rw [invCoef,norm_inv,inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hw : energyB Z s (invCoef Z) ≤ 4 * energyB Z s unitCoef := by
    rw [energyB,energyB,mul_sum]
    apply sum_le_sum
    intro i _
    rw [unitCoef,norm_one,one_pow,one_mul]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq (by norm_num)) (mass_pos _).le
  have hc := hw.trans (mul_le_mul_of_nonneg_left
    (hb T ht s (fun i hi => (slice_mem Z T i).mp hi)) (by norm_num))
  exact ((F_int rh Z s hm).trans (mul_le_mul_of_nonneg_left
    ((ha s (invCoef Z) M hm).trans (mul_le_mul_of_nonneg_left hc (by positivity)))
    (by positivity))).trans_eq (by ring)

theorem high_sample (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ A : ℝ, 0 < A ∧ ∀ N M h : ℕ, 16 ≤ N → 1 ≤ M → M ≤ N → 1 ≤ h → h < N →
      (∑ i ∈ Ico M (2*M), ‖F Z (beyond Z N ((N:ℝ)/h)) i‖^2) ≤ A*N*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := derivative_area rh Z
  obtain ⟨B,hB,hb⟩ := high_area rh Z
  refine ⟨8*A+8*B,by positivity,fun N M h hn hm hu hh hv => ?_⟩
  let T := (N:ℝ)/h
  let s := beyond Z N T
  obtain ⟨ht,ht'⟩ := time_le hh hv.le
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm' : (0:ℝ) < M := by positivity
  have hx : sqArea (F Z s) M (4*M) ≤ B*N*h*(4*(log N)^2) := by
    have hs := hb M T hm' ht s (fun n h => lt_of_not_ge (mem_filter.mp h).2)
    have he := ell_le hn ht (by linarith)
    have hp : (M:ℝ) ≤ N := by exact_mod_cast hu
    apply (hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left
         (pow_le_pow_left₀ (by positivity) hp 2) hB.le) he (by positivity) (by positivity))
      (by unfold T; positivity))).trans_eq
    unfold T
    field_simp
  have hy : sqArea (V Z s) M (4*M) ≤ A*N*h*(4*(log N)^2) := by
    have hs := ha M N hm' hn' s (fun n h => (slice_mem Z N n).mp (mem_filter.mp h).1)
    exact hs.trans (mul_le_mul
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hh : (1:ℝ) ≤ h))
      (ell_le hn hn' (by linarith)) (by positivity) (by positivity))
  apply (sample_sum (F_smooth Z s) (V_reg Z s) (by omega : 0 < M)
    (Ico_subset_Ico le_rfl (by omega : 2*M ≤ 4*M))).trans
  linarith only [hx,hy]

theorem tail_energy (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → 1 ≤ h → h < N →
      (∑ b ∈ Ico 1 N, tailW Z N ((N:ℝ)/h) b ^ 2) ≤ C*(N:ℝ)^3*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := high_sample rh Z
  refine ⟨12*A,by positivity,fun N h hn hh hv => ?_⟩
  let T := (N:ℝ)/h
  let s := beyond Z N T
  have hx (M : ℕ) (hm : 1 ≤ M) (hu : M ≤ N) :
      (∑ b ∈ Ico M (2*M), tailW Z N T b ^ 2) ≤ 4*A*(N:ℝ)^2*h*(log N)^2*M := by
    have hy (i : ℕ) (hi : i ∈ Ico M (2*M)) :
        tailW Z N T i ^ 2 ≤ 4*M*N*‖F Z s i‖^2 := by
      have h₁ : (i:ℝ) ≤ 2*M := by exact_mod_cast (mem_Ico.mp hi).2.le
      have h₂ : (i:ℝ) ≤ 2*N := by exact_mod_cast (show i ≤ 2*N by have := mem_Ico.mp hi; omega)
      rw [tailW,mul_pow]
      exact mul_le_mul ((show (i:ℝ)^2 ≤ (2*M:ℝ)*(2*N) by
        rw [sq]; exact mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring))
        (sq_re _) (by positivity) (by positivity)
    apply (sum_le_sum hy).trans
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (ha N M h hn hm hu hh hv)
      (by positivity : 0 ≤ 4*(M:ℝ)*N)).trans_eq (by ring)
  exact (dyadic_zero (f:=fun b => tailW Z N T b ^ 2) (fun _ => sq_nonneg _)
    (by positivity) hx).trans_eq (by ring)

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem low_sample (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N M : ℕ) (T : ℝ), 16 ≤ N → 1 ≤ M → 1 ≤ T → T ≤ N →
    (∑ i ∈ Ico M (2*M), ‖F Z (slice Z T) i‖^2) ≤ C*(M:ℝ)^2*T*(log N)^2 ∧
    (∑ i ∈ Ico M (2*M), ‖F Z (slice Z T) (i+1)-F Z (slice Z T) i‖^2) ≤ C*T*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := low_area rh Z
  obtain ⟨B,hB,hb⟩ := derivative_area rh Z
  refine ⟨8*A+8*B,by positivity,fun N M T hn hm ht hu => ?_⟩
  let s := slice Z T
  have he := ell_le hn ht (by linarith)
  have hp : 0 < (M:ℝ) := by positivity
  have hx := (ha M T hp ht).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hy := (hb M T hp ht s (fun n hi => (slice_mem Z T n).mp hi)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  constructor
  · apply (sample_sum (F_smooth Z s) (V_reg Z s) (by omega : 0 < M)
      (Ico_subset_Ico le_rfl (by omega : 2*M ≤ 4*M))).trans
    have hg := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (n:=2) (by exact_mod_cast hm : (1:ℝ) ≤ M))
      (by positivity : 0 ≤ B*T*(log N)^2)
    dsimp [s] at *
    linarith only [hx,hy,hg]
  · have hv := shift_sum (F_smooth Z s) (V_reg Z s) (by omega : 0 < M) hm
    rw [Nat.cast_one,one_pow,one_mul] at hv
    apply (hv.trans hy).trans
    linarith only [show 0 ≤ (8*A+4*B)*T*(log N)^2 by positivity]

theorem grad_scalar (a b : ℂ) {i M : ℝ} (hi : 0 ≤ i) (hu : i+1 ≤ 2*M) :
    ((i+1)*b.re-i*a.re)^2 ≤ 2*‖a‖^2 + 8*M^2*‖b-a‖^2 := by
  have h₁ := mul_le_mul (pow_le_pow_left₀ (by positivity) hu 2)
    (sq_re (b-a)) (sq_nonneg _) (sq_nonneg _)
  rw [Complex.sub_re] at h₁
  linarith only [h₁,sq_re a,sq_nonneg (a.re-(i+1)*(b.re-a.re))]

theorem grad_energy (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (T : ℝ), 16 ≤ N → 1 ≤ T → T ≤ N →
      (∑ b ∈ Ico 1 N, grad Z T b ^ 2) ≤ C*(N:ℝ)^2*T*(log N)^2 := by
  obtain ⟨C,hC,hc⟩ := low_sample rh Z
  refine ⟨31*C,by positivity,fun N T hn ht hu => ?_⟩
  let s := slice Z T
  have hbase : grad Z T (0+1) ^ 2 ≤ C*(N:ℝ)^2*T*(log N)^2 := by
    have hb := (hc N 1 T hn le_rfl ht hu).1
    rw [show Ico 1 (2*1:ℕ) = {1} by decide,sum_singleton,Nat.cast_one,one_pow,mul_one] at hb
    rw [zero_add,grad,Nat.sub_self,W_zero,sub_zero,W,Nat.cast_one,one_mul]
    apply ((sq_re _).trans hb).trans
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ C*T*(log N)^2)
      (one_le_pow₀ (n:=2) (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N))).trans_eq (by ring)
  have hx (M : ℕ) (hm : 1 ≤ M) (hm' : M ≤ N) :
      (∑ i ∈ Ico M (2*M), grad Z T (i+1)^2) ≤ 10*C*N*T*(log N)^2*M := by
    obtain ⟨h₁,h₂⟩ := hc N M T hn hm ht hu
    have hp (i : ℕ) (hi : i ∈ Ico M (2*M)) : grad Z T (i+1)^2 ≤
        2*‖F Z s i‖^2 + 8*(M:ℝ)^2*‖F Z s (i+1)-F Z s i‖^2 := by
      rw [grad,Nat.add_sub_cancel,W,W,Nat.cast_add,Nat.cast_one]
      apply grad_scalar _ _ (by positivity)
      exact_mod_cast (show i+1 ≤ 2*M from (mem_Ico.mp hi).2)
    apply (sum_le_sum hp).trans
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    have hy := mul_le_mul_of_nonneg_right (by exact_mod_cast hm' : (M:ℝ) ≤ N)
      (by positivity : 0 ≤ 10*C*M*T*(log N)^2)
    dsimp [s]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8*(M:ℝ)^2),hy]
  have hg := dyadic_zero (f:=fun i => grad Z T (i+1)^2) (fun _ => sq_nonneg _)
    (by positivity) hx
  have hy : (∑ b ∈ Ico 1 N, grad Z T b ^ 2) = ∑ i ∈ Ico 0 (N-1), grad Z T (i+1)^2 := by
    refine sum_bij' (fun b _ => b-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
    all_goals intro b hb; simp only [mem_Ico] at hb ⊢
    all_goals first | omega | rw [Nat.sub_add_cancel hb.1]
  rw [hy]
  apply (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico le_rfl (Nat.sub_le N 1)) (fun _ _ _ => sq_nonneg _)).trans
  rw [show Ico 0 N = insert 0 (Ico 1 N) by ext i; simp only [mem_Ico,mem_insert];omega,
    sum_insert (by simp)]
  linarith only [hbase,hg]

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem reflect_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Ico 1 N, f (N-j)) = ∑ j ∈ Ico 1 N, f j := by
  refine sum_bij' (fun j _ => N-j) (fun j _ => N-j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro j hj; simp only [mem_Ico] at hj ⊢; omega

theorem cross_bound {N : ℕ} (u v : ℕ → ℝ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    2*c*d*|∑ j ∈ Ico 1 N, u j * v (N-j)| ≤
      c^2 * (∑ j ∈ Ico 1 N, u j ^ 2) + d^2 * ∑ j ∈ Ico 1 N, v j ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*c*d)).trans
  rw [←reflect_sum N (fun i => v i ^ 2),mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←abs_of_pos (show 0 < 2*c*d by positivity),←abs_mul,abs_le]
  constructor <;> linarith only [sq_nonneg (c*u j - d*v (N-j)),sq_nonneg (c*u j + d*v (N-j))]

theorem tail_pair (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → 1 ≤ h → h < N →
      |∑ a ∈ Ico 1 N, D h a * tailW Z N ((N:ℝ)/h) (N-a)| ≤ C*N^2*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := variance rh
  obtain ⟨B,hB,hb⟩ := tail_energy rh Z
  refine ⟨(A+B)/2,by positivity,fun N h hn hh hv => ?_⟩
  have hx := cross_bound (N:=N) (D h) (tailW Z N ((N:ℝ)/h)) N 1 (by positivity) one_pos
  rw [mul_one,one_pow,one_mul] at hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(N:ℝ))
  linarith only [hx,mul_le_mul_of_nonneg_left (ha N h hn hv) (sq_nonneg (N:ℝ)),hb N h hn hh hv]

theorem grad_pair (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h i : ℕ, 16 ≤ N → 1 ≤ h → h < N → i < h →
      |∑ a ∈ Ico 1 N, D i a * grad Z ((N:ℝ)/h) (N-a)| ≤ C*N^2*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := variance rh
  obtain ⟨B,hB,hb⟩ := grad_energy rh Z
  refine ⟨(A+B)/2,by positivity,fun N h i hn hh hv hi => ?_⟩
  have hx := cross_bound (N:=N) (D i) (grad Z ((N:ℝ)/h)) N h (by positivity) (by positivity)
  have hy : (∑ a ∈ Ico 1 N, D i a ^ 2) ≤ A*N*h*(log N)^2 := by
    apply (ha N i hn (hi.trans hv)).trans
    gcongr
  obtain ⟨ht,hu⟩ := time_le hh hv.le
  have hz : (h:ℝ)^2 * (∑ a ∈ Ico 1 N, grad Z ((N:ℝ)/h) a ^ 2) ≤ B*(N:ℝ)^3*h*(log N)^2 := by
    exact (mul_le_mul_of_nonneg_left (hb N _ hn ht hu) (sq_nonneg (h:ℝ))).trans_eq
      (by field_simp)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(N:ℝ)*h)
  linarith only [hx,mul_le_mul_of_nonneg_left hy (sq_nonneg (N:ℝ)),hz]

def raw (N h : ℕ) := ∑ a ∈ Ico 1 N, D h a * (((N-a:ℕ):ℝ)*E (N-a))

def approx (Z : ZetaZeroEnumeration) (N h : ℕ) (T : ℝ) :=
  ∑ a ∈ Ico 1 N, D h a * W Z T (N-a)

def target (Z : ZetaZeroEnumeration) (N : ℕ) (T : ℝ) :=
  ∑ a ∈ Ico 1 N, z a * W Z T (N-a)

theorem raw_err (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → 1 ≤ h → h < N →
    |raw N h + approx Z N h ((N:ℝ)/h)| ≤ C*N^2*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := uniform_err rh Z
  obtain ⟨B,hB,hb⟩ := tail_pair rh Z
  refine ⟨9*A+B,by positivity,fun N h hn hh hv => ?_⟩
  let T := (N:ℝ)/h
  let y := ∑ a ∈ Ico 1 N, D h a * tailW Z N T (N-a)
  have hx : |raw N h + approx Z N h T + y| ≤ 9*A*N^2*h*(log N)^2 := by
    unfold raw approx y
    rw [←sum_add_distrib,←sum_add_distrib]
    simp only [←mul_add]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ ((mul_le_mul_of_nonneg_right (abs_D N h)
      (by positivity : 0 ≤ A*N*(log N)^2)).trans_eq (by ring))
    rw [sum_mul]
    apply sum_le_sum
    intro a ha'
    rw [abs_mul]
    have := mem_Ico.mp ha'
    exact mul_le_mul_of_nonneg_left
      (ha N (N-a) T hn (by omega) (by omega) (time_le hh hv.le).2) (abs_nonneg _)
  have hy : |y| ≤ B*N^2*h*(log N)^2 := hb N h hn hh hv
  rw [abs_le] at hx hy ⊢
  change _ ≤ raw N h + approx Z N h T ∧ raw N h + approx Z N h T ≤ _
  constructor <;> linarith only [hx,hy]

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem diff_E {a : ℕ} (ha : 1 ≤ a) : E a - E (a-1) = z a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,E,E,sum_Icc_succ_top (by omega),add_sub_cancel_left]

theorem diff_D {a : ℕ} (ha : 1 ≤ a) (h : ℕ) :
    (∑ i ∈ range h, (D i a - D i (a-1))) = h*z a - D h a := by
  have he (i : ℕ) : D i a - D i (a-1) = z a - (E (a-i) - E (a-(i+1))) := by
    rw [D,D,show a-1-i = a-(i+1) by omega,←diff_E ha]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
    sum_range_sub' (fun i => E (a-i)),Nat.sub_zero,D]

theorem shift_one (Z : ZetaZeroEnumeration) (T : ℝ) (N i : ℕ) :
    (∑ a ∈ Ico 1 N, D i (a-1) * W Z T (N-a)) =
    ∑ a ∈ Ico 1 N, D i a * W Z T (N-a-1) := by
  have hl : Ico 2 N ⊆ Ico 1 N := Ico_subset_Ico (by omega) le_rfl
  have hr : Ico 1 (N-1) ⊆ Ico 1 N := Ico_subset_Ico le_rfl (by omega)
  have ha (a : ℕ) (h : a ∈ Ico 1 N) (h' : a ∉ Ico 2 N) :
      D i (a-1) * W Z T (N-a) = 0 := by
    simp only [mem_Ico] at h h'
    simp [show a-1 = 0 by omega,D]
  have hb (a : ℕ) (h : a ∈ Ico 1 N) (h' : a ∉ Ico 1 (N-1)) :
      D i a * W Z T (N-a-1) = 0 := by
    simp only [mem_Ico] at h h'
    rw [show N-a-1=0 by omega,W_zero,mul_zero]
  rw [←sum_subset hl ha,←sum_subset hr hb]
  refine sum_bij' (fun a _ => a-1) (fun b _ => b+1) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha';simp only [mem_Ico] at ha' ⊢
  all_goals first | omega | rw [show N-(a-1)-1=N-a by omega]

theorem parts (Z : ZetaZeroEnumeration) (T : ℝ) (N h : ℕ) :
    h*target Z N T - approx Z N h T =
       ∑ i ∈ range h, ∑ a ∈ Ico 1 N, D i a * grad Z T (N-a) := by
  have hs (i : ℕ) :
      (∑ a ∈ Ico 1 N, D i a * grad Z T (N-a)) =
      ∑ a ∈ Ico 1 N, (D i a - D i (a-1))*W Z T (N-a) := by
    simp only [grad,mul_sub,sub_mul,sum_sub_distrib,shift_one]
  simp_rw [hs]
  rw [target,approx,mul_sum,←sum_sub_distrib,sum_comm (s:=range h)]
  apply sum_congr rfl
  intro a ha
  rw [←sum_mul,diff_D (mem_Ico.mp ha).1 h]
  ring

theorem replacement (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → 1 ≤ h → h < N →
    |raw N h + h*target Z N ((N:ℝ)/h)| ≤ C*(N:ℝ)^2*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := raw_err rh Z
  obtain ⟨B,hB,hb⟩ := grad_pair rh Z
  refine ⟨A+B,by positivity,fun N h hn hh hv => ?_⟩
  let T := (N:ℝ)/h
  have hx : |h*target Z N T - approx Z N h T| ≤ B*(N:ℝ)^2*h*(log N)^2 := by
    rw [parts]
    apply ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun i hi => hb N h i hn hh hv (mem_range.mp hi)))).trans_eq
    rw [sum_const,nsmul_eq_mul,card_range]
    ring
  have hy := ha N h hn hh hv
  unfold T at hx
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx,hy]

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def asym (N h : ℕ) := ∑ a ∈ Ico 1 N, E (a-h) * (((N-a:ℕ):ℝ) * E (N-a))

theorem asym_zero (N : ℕ) : 2 * asym N 0 = N*R N := by
  have he : asym N 0 = ∑ a ∈ Ico 1 N, E (N-a) * ((a:ℝ) * E a) := by
    unfold asym
    refine sum_bij' (fun a _ => N-a) (fun a _ => N-a) ?_ ?_ ?_ ?_ ?_
    all_goals intro a ha; simp only [mem_Ico] at ha ⊢
    all_goals first | omega | rw [Nat.sub_zero,Nat.sub_sub_self ha.2.le]
  rw [two_mul]
  conv => lhs; rhs; rw [he]
  rw [asym,←sum_add_distrib,R,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [Nat.sub_zero,Nat.cast_sub (mem_Ico.mp ha).2.le]
  ring

theorem asym_shift (N h : ℕ) : asym N h = asym (N-h) 0 := by
  have hs : Ico (1+h) N ⊆ Ico 1 N := Ico_subset_Ico (by omega) le_rfl
  have hz (a : ℕ) (_ : a ∈ Ico 1 N) (ha : a ∉ Ico (1+h) N) :
      E (a-h) * (((N-a:ℕ):ℝ) * E (N-a)) = 0 := by
    simp only [mem_Ico] at *
    rw [show a-h=0 by omega,E_zero,zero_mul]
  unfold asym
  rw [←sum_subset hs hz]
  refine sum_bij' (fun a _ => a-h) (fun i _ => i+h) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha; simp only [mem_Ico] at ha ⊢
  all_goals first | omega | rw [Nat.sub_zero,show N-h-(a-h)=N-a by omega]

theorem raw_id (N h : ℕ) : 2 * raw N h = N*R N - ((N-h:ℕ):ℝ)*R (N-h) := by
  have he : raw N h = asym N 0 - asym N h := by
    simp only [raw,asym,D,Nat.sub_zero,sub_mul,sum_sub_distrib]
  rw [he,mul_sub,asym_zero,asym_shift N h,asym_zero]

theorem boundary_err (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → 1 ≤ h → h < N →
    |((N:ℝ)-1)*h*avg N h - 2*raw N h| ≤ C*N^2*h*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := R_bound rh
  refine ⟨A,hA,fun N h hn hh hv => ?_⟩
  have hs : ((N:ℝ)-1)*h*avg N h - 2*raw N h = -R N - ((h:ℝ)-1)*R (N-h) := by
    rw [raw_id,Nat.cast_sub hv.le,avg_id]
    field_simp
    ring
  have hg := ha (N-h)
  have hx : |R (N-h)| ≤ A*N^2 := by
    apply hg.trans
    gcongr
    exact Nat.sub_le _ _
  have hp : 0 ≤ (h:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hh)
  rw [hs]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_nonneg hp]
  exact (add_le_add (ha N) (mul_le_mul_of_nonneg_left hx hp)).trans
    (by rw [show A*(N:ℝ)^2 + ((h:ℝ)-1)*(A*N^2) = A*N^2*h by ring]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (logN (by omega : 4 ≤ N))))

theorem cutoff (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N h : ℕ, 16 ≤ N → 1 ≤ h → h < N →
      |avg N h + 2*target Z N ((N:ℝ)/h)/((N:ℝ)-1)| ≤ C*N*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := boundary_err rh
  obtain ⟨B,hB,hb⟩ := replacement rh Z
  refine ⟨2*(A+2*B),by positivity,fun N h hn hh hv => ?_⟩
  have hp : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hq : 0 < ((N:ℝ)-1)*h := by positivity
  have hx := ha N h hn hh hv
  have hy := hb N h hn hh hv
  apply le_of_mul_le_mul_left _ hq
  rw [←abs_of_pos hq,←abs_mul,abs_of_pos hq]
  have he : ((N:ℝ)-1)*h*(avg N h + 2*target Z N ((N:ℝ)/h)/((N:ℝ)-1)) =
      (N-1:ℝ)*h*avg N h + 2*h*target Z N ((N:ℝ)/h) := by field_simp
  rw [he]
  have ht : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hz := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (A+2*B)*N*h*(log N)^2)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx,hy,hz]

theorem base_avg (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → |avg N (2^Nat.clog 2 N)| ≤ C*N*(log N)^2 := by
  obtain ⟨A,hA,ha⟩ := R_bound rh
  refine ⟨A,hA,fun N hn => ?_⟩
  have hx := Nat.le_pow_clog (by omega : 1 < 2) N
  rw [avg_id,Nat.sub_eq_zero_of_le hx,show R 0=0 by simp [R],sub_zero,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2^Nat.clog 2 N)),div_le_iff₀ (by positivity)]
  apply (ha N).trans
  have hy : (N:ℝ) ≤ ((2^Nat.clog 2 N : ℕ):ℝ) := by exact_mod_cast hx
  rw [sq,←mul_assoc]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (logN (by omega : 4 ≤ N))))
    hy (by positivity) (by positivity)

end
end EdgeCut

namespace EdgeCut
open CutAvg StepVariance Finset Real AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def P (N : ℕ) (y : ℝ) := ∑ a ∈ Ico 1 N,
  ((z a * ((N-a:ℕ):ℝ) / ((N:ℝ)-1) * sqrt (N-a:ℕ) : ℝ):ℂ) * e (y*log (N-a:ℕ))

def mode (N : ℕ) (y : ℝ) := (ord y:ℂ)*P N y/point y

def level (N j : ℕ) := (N:ℝ)/2^j

def Vj (Γ : Finset ℝ) (N j : ℕ) :=
  -4 * (∑ y ∈ Γ.filter (fun y => y ≤ level N j ∧
    (j+1 = Nat.clog 2 N ∨ level N (j+1) < y)), mode N y).re

def table (Γ : Finset ℝ) (N j : ℕ) :=
  if j = Nat.clog 2 N then 0 else -4 * (∑ y ∈ Γ.filter (fun y => y ≤ level N j), mode N y).re

def Uj (N j : ℕ) := avg N (2^j) - avg N (2^(j+1))

theorem mode_total (N : ℕ) (Γ : Finset ℝ) :
    (∑ y ∈ Γ, mode N y) =
    ∑ a ∈ Ico 1 N, ((z a * ((N-a:ℕ):ℝ) / ((N:ℝ)-1) : ℝ):ℂ) * spec (N-a:ℕ) Γ := by
  simp only [mode,P,mul_sum,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [spec,mul_sum]
  apply sum_congr rfl
  intro y _
  have hp : 0 < ((N-a:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (mem_Ico.mp ha).2
  rw [point_pow hp,Complex.ofReal_mul]
  ring

theorem freq_re (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (N : ℕ) (T : ℝ) :
    -4 * (∑ y ∈ positiveOrdinates rh T, mode N y).re =
    -(2*target Z N T/((N:ℝ)-1)) := by
  rw [mode_total,Complex.re_sum,mul_sum,target,mul_sum,sum_div,←sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have hp : 1 ≤ N-a := by have := mem_Ico.mp ha; omega
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,W,slice_re rh Z T hp]
  ring

theorem level_mono (N : ℕ) : Antitone (level N) := by
  intro i j h
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

theorem table_diff (Γ : Finset ℝ) (N j : ℕ) (hj : j < Nat.clog 2 N) :
    Vj Γ N j = table Γ N j - table Γ N (j+1) := by
  unfold Vj table
  rw [ite_eq_right (ne_of_lt hj)]
  by_cases he : j+1 = Nat.clog 2 N
  · simp only [he,true_or,and_true,ite_true,sub_zero]
  rw [ite_eq_right he]
  let s := Γ.filter (fun y => y ≤ level N j)
  have hl : s.filter (fun y => y ≤ level N (j+1)) =
      Γ.filter (fun y => y ≤ level N (j+1)) := by
    ext y
    simp only [s,mem_filter]
    have := level_mono N (Nat.le_succ j)
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans this⟩,h.2⟩⟩
  have hr : s.filter (fun y => ¬ y ≤ level N (j+1)) =
      Γ.filter (fun y => y ≤ level N j ∧ (j+1 = Nat.clog 2 N ∨ level N (j+1) < y)) := by
    ext y
    simp only [s,mem_filter,he,false_or,not_le,and_assoc]
  have ha := sum_filter_add_sum_filter_not s (fun y => y ≤ level N (j+1)) (mode N)
  rw [hl,hr] at ha
  have hb := congrArg Complex.re ha
  rw [Complex.add_re] at hb
  unfold s at hb
  linarith only [hb]

theorem table_value (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (N j : ℕ)
    (hj : j < Nat.clog 2 N) :
    table (positiveOrdinates rh N) N j = -(2*target Z N ((N:ℝ)/((2^j:ℕ):ℝ))/((N:ℝ)-1)) := by
  have ht : level N j ≤ N := (level_mono N (Nat.zero_le j)).trans_eq (by simp [level])
  have he : (positiveOrdinates rh N).filter (fun y => y ≤ level N j) =
      positiveOrdinates rh (level N j) := by
    ext y
    simp only [mem_filter,positiveOrdinates_spec,Set.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans ht⟩,h.2⟩,h.1.2⟩⟩
  rw [table,ite_eq_right (ne_of_lt hj),he,freq_re rh Z,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem linked (Γ : Finset ℝ) (N k : ℕ) (hk : k ≤ Nat.clog 2 N) :
    (∑ j ∈ Ico k (Nat.clog 2 N), (Uj N j - Vj Γ N j)) =
    (avg N (2^k) - table Γ N k) - avg N (2^Nat.clog 2 N) := by
  let f := fun i => avg N (2^i) - table Γ N i
  have he (j : ℕ) (hj : j ∈ Ico k (Nat.clog 2 N)) :
      Uj N j - Vj Γ N j = f j - f (j+1) := by
    rw [Uj,table_diff Γ N j (mem_Ico.mp hj).2]
    unfold f
    ring
  rw [sum_congr rfl he,sum_Ico_eq_sub _ hk,sum_range_sub',sum_range_sub']
  have hz : table Γ N (Nat.clog 2 N) = 0 := by simp [table]
  unfold f
  rw [hz]
  ring

theorem complete (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      ∀ k ≤ Nat.clog 2 N, |∑ j ∈ Ico k (Nat.clog 2 N),
        (Uj N j - Vj (positiveOrdinates rh N) N j)| ≤ C*N*(log N)^2 := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨A,hA,ha⟩ := cutoff rh Z
  obtain ⟨B,hB,hb⟩ := base_avg rh
  refine ⟨A+B,by positivity,fun N hn k hk => ?_⟩
  rcases hk.eq_or_lt with he|he
  · rw [he,Ico_self,sum_empty,abs_zero]
    positivity
  rw [linked _ N k hk,table_value rh Z N k he,sub_neg_eq_add]
  have hh := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp he
  exact ((abs_sub _ _).trans (add_le_add
    (ha N (2^k) hn (by exact Nat.one_le_pow _ _ (by decide)) hh) (hb N hn))).trans_eq (by ring)

end
end EdgeCut
