import Conjectures.TriangleLogSaving.Q03.WindowSpectra
namespace StepVariance
open CutAvg MeasureTheory
noncomputable section

def psi (x : ℝ) := ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt j
def horizon (X : ℝ) := X * Real.exp (-(Real.log X)^(2/3:ℝ))
def Jvar (X h : ℝ) := (∫ x in Set.Icc X (2*X), (psi (x+h)-psi x-h)^2)/h^2
def Input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 10 ≤ X →
  IntegrableOn (Jvar X) (Set.Icc 1 (horizon X)) ∧
  (∫ h in Set.Icc 1 (horizon X), Jvar X h) ≤ C*X*(Real.log X)^2

def bandE (M h : ℕ) := ∑ j ∈ Finset.Ico M (2*M), (E (j+h)-E j)^2

def small (M h : ℕ) : Prop :=
  3*(h:ℝ) ≤ horizon M ∧ 3*(h:ℝ) ≤ horizon (2*M)

def SmallGood : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 10 ≤ M → ∀ I : Finset ℕ,
    (∀ i ∈ I, 2^i ≤ M ∧ small M (2^i)) →
    (∑ i ∈ I, bandE M (2^i)/(2:ℝ)^i) ≤ C*M*(Real.log M)^2

end
end StepVariance

namespace StepVariance
open CutAvg Finset AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem scalar_err {a b K : ℝ} {p q x y : ℂ} (h : |a+p.re+x.re| ≤ K)
    (k : |b+q.re+y.re| ≤ K) :
    (a-b)^2 ≤ 16*K^2 + 8*‖x‖^2 + 8*‖y‖^2 + 2*‖p-q‖^2 := by
  have hs (w : ℂ) : w.re^2 ≤ ‖w‖^2 := by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have aux {u : ℝ} {v w : ℂ} (ht : |u+v.re+w.re| ≤ K) :
      (u+v.re)^2 ≤ 2*K^2+2*‖w‖^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at he
    linarith only [he,hs w,sq_nonneg (u+v.re+2*w.re)]
  have hh := hs (p-q)
  rw [Complex.sub_re] at hh
  linarith only [aux h,aux k,hh,sq_nonneg (a+p.re+(b+q.re)),
    sq_nonneg (a+p.re-(b+q.re)+(p.re-q.re))]

theorem block_pure {L V H W : ℝ → ℂ} (hl : smooth L V) (hv : regular V)
    (hh : smooth H W) (hw : regular W)
    {M h : ℕ} (hM : 0 < M) (hhM : h ≤ M) {K : ℝ}
    (he : ∀ j : ℕ, M ≤ j → j < 4*M → |E j+(L j).re + (H j).re| ≤ K) :
    bandE M h ≤ 16*M*K^2+32*sqArea H M (4*M)+32*sqArea W M (4*M)+
      2*(h:ℝ)^2*sqArea V M (4*M) := by
  have hm (j : ℕ) (hj : j ∈ Ico M (2*M)) :
      (E (j+h)-E j)^2 ≤ 16*K^2 + 8*‖H (j+h)‖^2 + 8*‖H j‖^2 + 2*‖L (j+h)-L j‖^2 := by
    rw [mem_Ico] at hj
    have hx := he (j+h) (by omega) (by omega)
    rw [Nat.cast_add] at hx
    exact scalar_err hx (he j (by omega) (by omega))
  have hs : Ico M (2*M) ⊆ Ico M (4*M) := by
    intro j hj
    simp only [mem_Ico] at hj ⊢
    omega
  have ht : Ico (M+h) (2*M+h) ⊆ Ico M (4*M) := by
    intro j hj
    simp only [mem_Ico] at hj ⊢
    omega
  have ha : (∑ j ∈ Ico M (2*M), ‖H (j+h)‖^2) ≤ 2*sqArea H M (4*M)+2*sqArea W M (4*M) := by
    have hh' := sample_sum hh hw hM ht
    rw [←sum_Ico_add (fun n : ℕ => ‖H n‖^2) M (2*M) h] at hh'
    simpa only [Nat.cast_add,add_comm (h:ℝ)] using hh'
  have hb := sample_sum hh hw hM hs
  have hc := shift_sum hl hv hM hhM
  apply (sum_le_sum hm).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,
    show 2*M-M=M by omega,←mul_sum,←mul_sum,←mul_sum]
  linarith only [ha,hb,hc]

def window (Z : ZetaZeroEnumeration) (M : ℕ) := (finite_num_window Z (4*(M:ℝ))).toFinset
def low (Z : ZetaZeroEnumeration) (M : ℕ) (T : ℝ) :=
  (window Z M).filter fun i => |(Z.zero i).im| ≤ T
def high (Z : ZetaZeroEnumeration) (M : ℕ) (T : ℝ) :=
  (window Z M).filter fun i => ¬|(Z.zero i).im| ≤ T

theorem band_link (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (M : ℕ) (T : ℝ)
    {j : ℕ} (hj : 0 < j) :
    (F Z (low Z M T) j).re + (F Z (high Z M T) j).re =
    2*(spec j (positiveOrdinates rh (4*M:ℝ))).re := by
  have he : F Z (window Z M) j = ∑' n, cut j (4*M) (Z.zero n) := by
    rw [tsum_eq_sum (f:=fun n => cut j (4*M) (Z.zero n)) (s:=window Z M)
      (fun n hn => ite_eq_right (fun h => hn ((finite_num_window Z _).mem_toFinset.mpr h)))]
    apply sum_congr rfl
    intro n hn
    rw [cut,ite_eq_left (show |(Z.zero n).im| ≤ 4*M from
      (finite_num_window Z _).mem_toFinset.mp hn)]
  rw [←Complex.add_re,←cut_real rh Z (by positivity : 0 < (j:ℝ)),←he]
  unfold low high F
  rw [sum_filter_add_sum_filter_not]

theorem block_formula (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ M h : ℕ, 1 ≤ M → h ≤ M → ∀ T : ℝ,
    bandE M h ≤ 16*M*(C*(Real.log (4*M))^2)^2 +
      32*sqArea (F Z (high Z M T)) M (4*M) + 32*sqArea (V Z (high Z M T)) M (4*M) +
      2*(h:ℝ)^2*sqArea (V Z (low Z M T)) M (4*M) := by
  obtain ⟨C,hC,he⟩ := E_error rh
  refine ⟨C,hC,fun M h hM hh T => ?_⟩
  apply block_pure (F_smooth Z _) (V_reg Z _) (F_smooth Z _) (V_reg Z _) hM hh
  intro j hj hj'
  have hm := he (4*M) (by omega) j (by omega) hj'.le
  rw [budget,Nat.cast_mul,Nat.cast_ofNat] at hm
  rw [add_assoc,band_link rh Z M T (by omega : 0 < j)]
  exact hm

end
end StepVariance

namespace StepVariance
open CutAvg
noncomputable section

def headroom (M : ℕ) := (Real.log M)^(2/3:ℝ)

theorem headroom_cube (M : ℕ) : headroom M ^ 3 = (Real.log M)^2 := by
  rw [headroom,←Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
  norm_num

theorem headroom_one {M : ℕ} (hM : 10 ≤ M) : 1 ≤ headroom M :=
  Real.one_le_rpow (logN (by omega)) (by norm_num)

theorem hor_lim {M : ℕ} (hM : 10 ≤ M) {X : ℝ} (hx : M ≤ X) (hx' : X ≤ 2*M) :
    (Real.log X)^(2/3:ℝ) ≤ 2*headroom M := by
  have h : (0:ℝ)<M := by positivity
  have hm := logN (by omega : 4 ≤ M)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast
    (show 2 ≤ M by omega) : (2:ℝ) ≤ M)
  have hr : Real.log X ≤ 2*Real.log M := by
    have he := Real.log_le_log (h.trans_le hx) hx'
    rw [Real.log_mul (by norm_num) h.ne'] at he
    linarith
  have h₁ : 0 ≤ Real.log X := Real.log_nonneg ((by exact_mod_cast
    (show 1 ≤ M by omega) : (1:ℝ) ≤ M).trans hx)
  apply (Real.rpow_le_rpow h₁ hr (by norm_num : (0:ℝ) ≤ 2/3)).trans
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  have ht : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (show (2/3:ℝ) ≤ 1 by norm_num)
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem short_count {M h : ℕ} (hM : 10 ≤ M) (hh : 0 < h) (hs : ¬ small M h) :
    Real.log M - Real.log h ≤ 3 + 2*headroom M := by
  have he : ∃ X : ℝ, M ≤ X ∧ X ≤ 2*M ∧ horizon X < 3*h := by
    rw [small,not_and_or] at hs
    rcases hs with hx|hx
    · exact ⟨M,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) M],lt_of_not_ge hx⟩
    · exact ⟨2*M,by linarith [Nat.cast_nonneg (α:=ℝ) M],le_rfl,lt_of_not_ge hx⟩
  obtain ⟨X,hx,hx',hu⟩ := he
  have hp : (0:ℝ) < M := by positivity
  have hxp := hp.trans_le hx
  have hi := Real.log_le_log hp hx
  unfold horizon at hu
  have hl := Real.log_le_log (by positivity) hu.le
  rw [Real.log_mul hxp.ne' (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [hi,hl,hor_lim hM hx hx',Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 3 by norm_num)]

theorem ell_count {M h : ℕ} (hM : 10 ≤ M) (hh : 0 < h) (hs : ¬ small M h) :
    ell ((M:ℝ)/h) ≤ 8*headroom M := by
  rw [ell,Real.log_mul (by norm_num) (by positivity),Real.log_div (by positivity) (by positivity)]
  linarith only [headroom_one hM,short_count hM hh hs,Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 4 by norm_num)]

theorem sqrt_count {M h : ℕ} (hM : 10 ≤ M) (hh : 0 < h) (hs : ¬ small M h) :
    Real.sqrt M ≤ Real.exp 35*h := by
  have he : 2*headroom M ≤ Real.log M/2 + 32 := by
    have hp := Real.log_natCast_nonneg M
    rcases le_total (headroom M) 16 with ht|ht
    · linarith
    have hh₁ : (4*headroom M)^2 ≤ (Real.log M)^2 := by
      linarith only [headroom_cube M,mul_le_mul_of_nonneg_right ht (sq_nonneg (headroom M))]
    have hh₂ := le_of_sq_le_sq hh₁ hp
    linarith
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity),
    ←Real.exp_log (show 0 < (h:ℝ) by positivity),←Real.exp_add,Real.exp_le_exp]
  linarith only [he,short_count hM hh hs]

def errConst := 16384*Real.exp 35

theorem err_pos : 0 < errConst := by unfold errConst;positivity

theorem log_fourth {M h : ℕ} (hM : 10 ≤ M) (hh : 0 < h) (hs : ¬ small M h) :
    ell (4*M)^4 ≤ errConst*h := by
  have hx : 0 < (4*(4*(M:ℝ))) := by positivity
  have hb := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/8)
  have hl := ell_pos (show (1:ℝ) ≤ 4*M by exact_mod_cast (show 1 ≤ 4*M by omega))
  apply (pow_le_pow_left₀ hl.le hb 4).trans
  rw [div_pow,←Real.rpow_mul_natCast hx.le,show (1/8:ℝ)*(4:ℕ)=(1/2:ℝ) by norm_num,
    ←Real.sqrt_eq_rpow,←mul_assoc,show (4:ℝ)*4=4^2 by norm_num,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  unfold errConst
  norm_num
  linarith only [sqrt_count hM hh hs]

theorem scale_reduce {M h : ℕ} (hM : 10 ≤ M) (hh : 0 < h) (hh' : h ≤ M)
    (hs : ¬small M h) :
    (Real.log (4*M))^4 ≤ errConst*h ∧ (ell (4*M))^2 ≤ errConst*h ∧
    (ell ((M:ℝ)/h))^2 ≤ 64*(headroom M)^2 := by
  have ha := log_fourth hM hh hs
  have hb := ell_one (by exact_mod_cast (show 1 ≤ 4*M by omega) : (1:ℝ) ≤ 4*M)
  have hc : 0 ≤ Real.log (4*M) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*M by omega))
  have hd : Real.log (4*M) ≤ ell (4*M) :=
    Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have hp := ell_pos (show (1:ℝ)≤M/h by
    rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast hh')
  exact ⟨(pow_le_pow_left₀ hc hd 4).trans ha,
    (pow_le_pow_right₀ hb (show 2 ≤ 4 by omega)).trans ha,
    (pow_le_pow_left₀ hp.le (ell_count hM hh hs) 2).trans_eq (by ring)⟩

end
end StepVariance

namespace StepVariance
open CutAvg Finset AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem scalar_scale {M h A B C U v t x y z L : ℝ}
    (hp : 0 < M) (hq : 0 < h) (hA : 0 < A) (hB : 0 < B)
    (hl : 1 ≤ L)
    (ha : U^4 ≤ errConst*h) (hb : v^2 ≤ errConst*h) (hc : t^2 ≤ 64*L^2)
    (hx : x ≤ B*M^2*t^2/(M/h)) (hy : y ≤ A*(4*M)*v^2) (hz : z ≤ A*(M/h)*t^2) :
    16*M*(C*U^2)^2+32*x+32*y+2*h^2*z ≤
      (16*C^2*errConst+2048*B+128*A*errConst+128*A)*M*L^2*h := by
  have hl' := one_le_pow₀ (n:=2) hl
  have ha' : U^4 ≤ errConst*h*L^2 := ha.trans
    (le_mul_of_one_le_right (mul_nonneg err_pos.le hq.le) hl')
  have hb' : v^2 ≤ errConst*h*L^2 := hb.trans
    (le_mul_of_one_le_right (mul_nonneg err_pos.le hq.le) hl')
  have hx' : x ≤ 64*B*M*h*L^2 := by
    apply (hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity))).trans_eq
    field_simp
  have hz' : h^2*z ≤ 64*A*M*h*L^2 := by
    apply (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
      (sq_nonneg h)).trans_eq
    field_simp
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
  linarith only [mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 16*M*C^2),hx',hy',hz']

theorem band_large (rh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ M h : ℕ, 10 ≤ M → 0 < h → h ≤ M → ¬ small M h →
      bandE M h / h ≤ D*M*(headroom M)^2 := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨A,hA,ha⟩ := derivative_area rh Z
  obtain ⟨B,hB,hb⟩ := high_area rh Z
  obtain ⟨C,hC,hc⟩ := block_formula rh Z
  have he := err_pos
  refine ⟨16*C^2*errConst+2048*B+128*A*errConst+128*A,by positivity,fun M h hM hh hhm hs => ?_⟩
  let T := (M:ℝ)/h
  have ht : 1 ≤ T := by
    rw [show T=(M:ℝ)/h from rfl,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hhm
  have hp : 0 < (M:ℝ) := by positivity
  have ht' : (1:ℝ) ≤ 4*M := by exact_mod_cast (show 1 ≤ 4*M by omega)
  have h₁ := hb M T hp ht (high Z M T) (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
  have h₂ := ha M (4*M) hp ht' (high Z M T)
    (fun n hn => (finite_num_window Z _).mem_toFinset.mp (mem_filter.mp hn).1)
  have h₃ := ha M T hp ht (low Z M T) (fun n hn => (mem_filter.mp hn).2)
  obtain ⟨hx,hy,hz⟩ := scale_reduce hM hh hhm hs
  rw [div_le_iff₀ (by positivity)]
  apply (hc M h (by omega) hhm T).trans
  exact scalar_scale hp (by positivity) hA hB (headroom_one hM) hx hy hz h₁ h₂ h₃

theorem bad_card {M : ℕ} (hM : 10 ≤ M) {I : Finset ℕ}
    (hh : ∀ i ∈ I, 2^i ≤ M ∧ ¬ small M (2^i)) : (I.card : ℝ) ≤ 11*headroom M := by
  have hl := headroom_one hM
  rcases I.eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,Nat.cast_zero];linarith
  let m := I.min' hne
  have hm : m ∈ I := I.min'_mem hne
  have hx := short_count hM (by positivity : 0 < 2^m) (hh m hm).2
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hx
  have hsub : I ⊆ Icc m (m+⌊10*headroom M⌋₊) := by
    intro i hi
    have h₁ : m ≤ i := I.min'_le i hi
    have h₂ := Real.log_le_log (show (0:ℝ) < 2^i by positivity)
      (show (2:ℝ)^i ≤ M by exact_mod_cast (hh i hi).1)
    rw [Real.log_pow] at h₂
    have hd : ((i-m:ℕ):ℝ) ≤ 10*headroom M := by
      have hi' : (m:ℝ) ≤ i := by exact_mod_cast h₁
      rw [Nat.cast_sub h₁]
      linarith only [hx,hl,h₂,mul_le_mul_of_nonneg_left
        (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr hi')]
    have h₃ := Nat.le_floor hd
    exact mem_Icc.mpr ⟨h₁,by omega⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [Nat.card_Icc,show m+⌊10*headroom M⌋₊+1-m=⌊10*headroom M⌋₊+1 by omega,Nat.cast_add_one]
  linarith only [hl,Nat.floor_le (show 0 ≤ 10*headroom M by linarith)]

theorem large_good (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 10 ≤ M → ∀ I : Finset ℕ,
      (∀ i ∈ I, 2^i ≤ M ∧ ¬small M (2^i)) →
      (∑ i ∈ I, bandE M (2^i)/(2:ℝ)^i) ≤ C*M*(Real.log M)^2 := by
  obtain ⟨D,hD,h⟩ := band_large rh
  refine ⟨11*D,by positivity,fun M hM I hi => ?_⟩
  have hb (i : ℕ) (hii : i ∈ I) :
      bandE M (2^i)/(2:ℝ)^i ≤ D*M*(headroom M)^2 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      h M (2^i) hM (by positivity) (hi i hii).1 (hi i hii).2
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (bad_card hM hi) (by positivity :
    0 ≤ D*M*(headroom M)^2)).trans_eq
  rw [←headroom_cube]
  ring

theorem band_good (rh : RiemannHypothesis) (h : SmallGood) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 10 ≤ M → ∀ I : Finset ℕ,
      (∀ i ∈ I, 2^i ≤ M) →
      (∑ i ∈ I, bandE M (2^i)/(2:ℝ)^i) ≤ C*M*(Real.log M)^2 := by
  classical
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := large_good rh
  refine ⟨A+B,by positivity,fun M hM I hi => ?_⟩
  let p := fun i : ℕ => small M (2^i)
  rw [←sum_filter_add_sum_filter_not I p]
  exact (add_le_add (ha M hM _ (fun i h' => ⟨hi i (mem_filter.mp h').1,(mem_filter.mp h').2⟩))
    (hb M hM _ (fun i h' => ⟨hi i (mem_filter.mp h').1,(mem_filter.mp h').2⟩))).trans_eq (by ring)

end
end StepVariance

namespace StepVariance
open CutAvg Finset
noncomputable section

def inc (h j : ℕ) := (E (j+h)-E j)^2
def scan (P h : ℕ) := ∑ j ∈ Ico h P, inc h j
def scans (P : ℕ) (I : Finset ℕ) := ∑ i ∈ I, scan P (2^i)/(2:ℝ)^i
def Cramer (A : ℝ) : Prop :=
  ∀ n : ℕ, (∑ i ∈ Icc 1 n, E i^2) ≤ A*(n:ℝ)^2

theorem split_inc (h a b c : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    (∑ j ∈ Ico a c, inc h j) = (∑ j ∈ Ico a b, inc h j) + ∑ j ∈ Ico b c, inc h j := by
  rw [sum_Ico_eq_sub _ (ha.trans hb),sum_Ico_eq_sub _ ha,sum_Ico_eq_sub _ hb]
  ring

theorem crude_diff {A : ℝ} (ha : Cramer A) {h a b X : ℕ} (hp : 1 ≤ a) (hx : b+h ≤ X) :
    (∑ j ∈ Ico a b, inc h j) ≤ 4*A*(X:ℝ)^2 := by
  have ht {u v : ℕ} (hu : 1 ≤ u) (hv : v ≤ X) :
      (∑ j ∈ Ico u v, E j^2) ≤ A*(X:ℝ)^2 := by
    apply le_trans _ (ha X)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro j hj
    simp only [mem_Icc,mem_Ico] at hj ⊢
    omega
  have hs : (∑ j ∈ Ico a b, E (j+h)^2) ≤ A*(X:ℝ)^2 := by
    have hh := ht (show 1 ≤ a+h by omega) hx
    rw [←sum_Ico_add (fun i => E i^2) a b h] at hh
    simpa only [Nat.add_comm h] using hh
  have he (j : ℕ) : inc h j ≤ 2*E (j+h)^2+2*E j^2 := by
    unfold inc
    linarith only [sq_nonneg (E (j+h)+E j)]
  apply (sum_le_sum (fun i _ => he i)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [hs,ht hp (by omega : b ≤ X)]

theorem band_all (rh : RiemannHypothesis) (hi : SmallGood) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 1 ≤ M → ∀ I : Finset ℕ,
      (∀ i ∈ I, 2^i ≤ M) →
      (∑ i ∈ I, bandE M (2^i)/(2:ℝ)^i) ≤ D*M*(ell M)^2 := by
  obtain ⟨C,hC,hc⟩ := band_good rh hi
  obtain ⟨A,hA,ha⟩ := energy rh
  refine ⟨C+3600*A,by positivity,fun M hM I hm => ?_⟩
  have hm₀ : (1:ℝ) ≤ M := by exact_mod_cast hM
  by_cases h : 10 ≤ M
  · apply (hc M h I hm).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) _ (sq_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (Real.log_natCast_nonneg _)
      (Real.log_le_log (by positivity) (by linarith)) 2
  have hx : I ⊆ range M := fun i hii => mem_range.mpr (Nat.lt_two_pow_self.trans_le (hm i hii))
  have hci : (I.card:ℝ) ≤ M := by
    exact_mod_cast (card_le_card hx).trans_eq (card_range M)
  have hs (i : ℕ) (hii : i ∈ I) : bandE M (2^i)/(2:ℝ)^i ≤ 360*A*M := by
    have hb : bandE M (2^i) ≤ 4*A*((3*M:ℕ):ℝ)^2 := by
      apply crude_diff ha hM
      have := hm i hii
      omega
    have he : 0 ≤ bandE M (2^i) := sum_nonneg fun _ _ => sq_nonneg _
    apply ((div_le_self he (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hb).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have h₁ : (M:ℝ) ≤ 10 := by exact_mod_cast (show M ≤ 10 by omega)
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*M)]
  apply (sum_le_sum hs).trans
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (C+3600*A)*M)
    (one_le_pow₀ (n:=2) (ell_one hm₀)))
  have h₁ : (I.card:ℝ) ≤ 10 := hci.trans (by exact_mod_cast (show M ≤ 10 by omega))
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ A*M),
    show 0 ≤ C*M by positivity]

theorem scan_succ (k i : ℕ) :
    scan (2^(k+1)) (2^i) = scan (2^k) (2^i) +
      if 2^i ≤ (2:ℕ)^k then bandE (2^k) (2^i) else 0 := by
  split_ifs with h
  · unfold scan
    rw [pow_succ',split_inc _ _ _ _ h (by omega)]
    rfl
  · have he : k < i := lt_of_not_ge (fun hn => h (Nat.pow_le_pow_right (by norm_num) hn))
    have hx : (2:ℕ)^(k+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) he
    rw [scan,scan,Ico_eq_empty_of_le hx,Ico_eq_empty_of_le (le_of_not_ge h),
      sum_empty,add_zero]

theorem scan_formula (k : ℕ) (I : Finset ℕ) :
    scans (2^(k+1)) I = scans (2^k) I +
      ∑ i ∈ I.filter (fun i => 2^i ≤ (2:ℕ)^k), bandE (2^k) (2^i)/(2:ℝ)^i := by
  rw [scans,scans,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [scan_succ,add_div]
  split <;> simp

theorem scan_total (rh : RiemannHypothesis) (hi : SmallGood) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ∀ I : Finset ℕ,
      scans (2^k) I ≤ D*(2:ℝ)^k*(ell (2^k))^2 := by
  obtain ⟨D,hD,h⟩ := band_all rh hi
  refine ⟨D,hD,fun k I => ?_⟩
  induction k with
  | zero =>
    have he (i : ℕ) : scan 1 (2^i) = 0 := by
      rw [scan,Ico_eq_empty_of_le (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2)),sum_empty]
    simp only [scans,pow_zero,he,zero_div,sum_const_zero]
    positivity
  | succ k ih =>
    rw [scan_formula]
    have hp : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by norm_num)
    have hb := h (2^k) hp (I.filter (fun i => 2^i ≤ (2:ℕ)^k)) (fun i hii => (mem_filter.mp hii).2)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hb
    apply (add_le_add ih hb).trans
    have he : ell (2^k) ≤ ell (2^(k+1)) := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k ≤ k+1))
        (by norm_num))
    have hl := pow_le_pow_left₀ (ell_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k))).le he 2
    have hw := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ D*2^k)
    rw [pow_succ (2:ℝ) k] at hw ⊢
    linarith only [hw]

end
end StepVariance
