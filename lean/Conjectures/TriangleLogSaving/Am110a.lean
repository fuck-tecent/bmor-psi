import Conjectures.TriangleLogSaving.Am110a.Kernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCounting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace AM110Proof
open Finset
noncomputable section

def pairs (S : Finset ℝ) (w : ℝ → ℝ) (D : ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, if |x-y| ≤ D then w x*w y else 0

theorem pairs_nonneg (S : Finset ℝ) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (D : ℝ) :
    0 ≤ pairs S w D := by
  unfold pairs
  apply sum_nonneg
  intro x hx
  apply sum_nonneg
  intro y hy
  split
  · exact mul_nonneg (hw _) (hw _)
  · exact le_rfl

theorem bin_close {r D x y : ℝ} (hr : 0 < r) (h : |x-y| ≤ D) :
    |⌊x/r⌋-⌊y/r⌋| ≤ ⌈D/r⌉+1 := by
  have hx : (⌊x/r⌋:ℝ) ≤ x/r := Int.floor_le _
  have hy : (⌊y/r⌋:ℝ) ≤ y/r := Int.floor_le _
  have hx' : x/r < (⌊x/r⌋:ℝ)+1 := Int.lt_floor_add_one _
  have hy' : y/r < (⌊y/r⌋:ℝ)+1 := Int.lt_floor_add_one _
  have hD : D/r ≤ (⌈D/r⌉:ℝ) := Int.le_ceil _
  have hp : (x-y)/r ≤ D/r := div_le_div_of_nonneg_right (abs_le.mp h).2 hr.le
  have hn : (y-x)/r ≤ D/r := div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).1]) hr.le
  rw [sub_div] at hp hn
  have h₁ : (-((⌈D/r⌉+1:ℤ)):ℝ) ≤ ((⌊x/r⌋-⌊y/r⌋:ℤ):ℝ) := by push_cast; linarith
  have h₂ : ((⌊x/r⌋-⌊y/r⌋:ℤ):ℝ) ≤ ((⌈D/r⌉+1:ℤ):ℝ) := by push_cast; linarith
  exact abs_le.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem bin_same {r x y : ℝ} (hr : 0 < r) (h : ⌊x/r⌋=⌊y/r⌋) : |x-y| ≤ r := by
  have hx : (⌊x/r⌋:ℝ) ≤ x/r := Int.floor_le _
  have hy : (⌊y/r⌋:ℝ) ≤ y/r := Int.floor_le _
  have hx' : x/r < (⌊x/r⌋:ℝ)+1 := Int.lt_floor_add_one _
  have hy' : y/r < (⌊y/r⌋:ℝ)+1 := Int.lt_floor_add_one _
  rw [h] at hx hx'
  rw [abs_le]
  constructor
  · have he : (y-x)/r ≤ 1 := by rw [sub_div]; linarith
    have ht := (div_le_iff₀ hr).mp he
    linarith
  · have he : (x-y)/r ≤ 1 := by rw [sub_div]; linarith
    have ht := (div_le_iff₀ hr).mp he
    linarith

theorem grouped {α β : Type*} [DecidableEq β] (S : Finset α) (b : α → β) (w : α → ℝ)
    (f : β → ℝ) :
    (∑ y ∈ S, f (b y)*w y) =
      ∑ j ∈ S.image b, f j * ∑ y ∈ S.filter (fun y => b y=j), w y := by
  rw [←sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem b hi)
    (fun y => f (b y)*w y)]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.mp hy).2]

theorem grouped_pair {α β : Type*} [DecidableEq β] (S : Finset α) (b : α → β) (w : α → ℝ)
    (f : β → β → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, if True then f (b x) (b y)*w x*w y else 0) =
     ∑ i ∈ S.image b, ∑ j ∈ S.image b, f i j *
      (∑ x ∈ S.filter (fun x => b x=i), w x) *
      (∑ y ∈ S.filter (fun y => b y=j), w y) := by
  simp only [ite_true]
  let B := S.image b
  let M := fun i => ∑ x ∈ S.filter (fun x => b x=i), w x
  calc
    _ = ∑ x ∈ S, (∑ j ∈ B, f (b x) j * M j) * w x := by
      apply sum_congr rfl
      intro x hx
      rw [←grouped S b w (f (b x)),sum_mul]
      apply sum_congr rfl
      intro y hy
      ring
    _ = ∑ i ∈ B, (∑ j ∈ B, f i j * M j) * M i :=
      grouped S b w (fun i => ∑ j ∈ B, f i j * M j)
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      ring

theorem sum_neighbor_bound (B : Finset ℤ) (M : ℤ → ℝ) {k : ℤ} (hk : 0 ≤ k) :
    (∑ i ∈ B, ∑ j ∈ B, if |i-j|≤k then M i*M j else 0) ≤
    ((2*k+1:ℤ):ℝ)*(∑ i ∈ B, (M i)^2) := by
  let f : ℤ → ℤ → ℝ := fun i j => if |i-j|≤k then (M i)^2 else 0
  have hSymm (i j : ℤ) : |i-j|≤k ↔ |j-i|≤k := by rw [abs_sub_comm i j]
  have hs : (∑ i ∈ B, ∑ j ∈ B, if |i-j|≤k then M i*M j else 0) ≤
      (∑ i ∈ B, ∑ j ∈ B, (f i j+f j i)/2) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    by_cases h : |i-j|≤k
    · simp only [h,ite_true,f,(hSymm i j).mp h]
      nlinarith [sq_nonneg (M i-M j)]
    · simp only [h,ite_false,f,mt (hSymm i j).mpr h,add_zero,zero_div,le_refl]
  have hs' : (∑ i ∈ B, ∑ j ∈ B, (f i j+f j i)/2) = ∑ i ∈ B, ∑ j ∈ B, f i j := by
    simp_rw [div_eq_mul_inv,←sum_mul,sum_add_distrib]
    rw [sum_comm (s:=B) (t:=B) (f:=fun i j => f j i)]
    ring
  refine hs.trans (hs'.le.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [show (∑ j ∈ B, f i j) = ∑ j ∈ B.filter (fun j => |i-j|≤k), (M i)^2 by
    unfold f; rw [sum_filter], sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc : (B.filter fun j => |i-j|≤k) ⊆ Icc (i-k) (i+k) := by
    intro j hj
    have h := abs_le.mp (mem_filter.mp hj).2
    exact mem_Icc.mpr (by omega)
  have h := card_le_card hc
  have he : ((Icc (i-k) (i+k)).card:ℤ) = 2*k+1 := by rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]; omega
  exact_mod_cast (Int.ofNat_le.mpr h).trans_eq he

theorem cluster (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    pairs S w D ≤ (2*D/r+5)*pairs S w r := by
  let b := fun x : ℝ => ⌊x/r⌋
  let B := S.image b
  let M := fun i => ∑ x ∈ S.filter (fun x => b x=i), w x
  let k := ⌈D/r⌉+1
  have hk : 0 ≤ k := by
    have : 0 ≤ ⌈D/r⌉ := by exact_mod_cast ((show (0:ℝ) ≤ D/r by positivity).trans (Int.le_ceil _))
    unfold k
    omega
  have hp : pairs S w D ≤ ∑ i ∈ B, ∑ j ∈ B, if |i-j|≤k then M i*M j else 0 := by
    let f : ℤ → ℤ → ℝ := fun i j => if |i-j|≤k then 1 else 0
    have hg := grouped_pair S b w f
    simp only [ite_true] at hg
    have hs : pairs S w D ≤ ∑ x ∈ S, ∑ y ∈ S, f (b x) (b y)*w x*w y := by
      unfold pairs
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases h : |x-y|≤D
      · have h' : |b x-b y|≤k := bin_close hr h
        simp [f,h,h']
      · rw [ite_eq_right h]
        unfold f
        split <;> simp [mul_nonneg (hw x) (hw y)]
    refine hs.trans ?_
    rw [hg]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    unfold f M
    split <;> simp
  have hm : (∑ i ∈ B, (M i)^2) ≤ pairs S w r := by
    let f : ℤ → ℤ → ℝ := fun i j => if i=j then 1 else 0
    have hg := grouped_pair S b w f
    simp only [ite_true] at hg
    have he : (∑ i ∈ B, ∑ j ∈ B, f i j*M i*M j) = ∑ i ∈ B, (M i)^2 := by
      apply sum_congr rfl
      intro i hi
      unfold f
      simp only [ite_mul,one_mul,zero_mul]
      rw [sum_ite_eq B i]
      simp only [hi,ite_true,pow_two]
    rw [←he,←hg]
    unfold pairs
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    by_cases h : b x=b y
    · have h' : |x-y|≤r := bin_same hr h
      simp [f,h,h']
    · rw [show f (b x) (b y)=0 by simp [f,h],zero_mul,zero_mul]
      split
      · exact mul_nonneg (hw x) (hw y)
      · exact le_rfl
  have hC : ((2*k+1:ℤ):ℝ) ≤ 2*D/r+5 := by
    have h := Int.ceil_lt_add_one (D/r)
    unfold k
    push_cast
    have he : 2*D/r = 2*(D/r) := by ring
    rw [he]
    linarith
  calc
    pairs S w D ≤ _ := hp
    _ ≤ ((2*k+1:ℤ):ℝ)*∑ i ∈ B, (M i)^2 := sum_neighbor_bound B M hk
    _ ≤ ((2*k+1:ℤ):ℝ)*pairs S w r := mul_le_mul_of_nonneg_left hm (by exact_mod_cast (show 0 ≤ 2*k+1 by omega))
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (pairs_nonneg S hw r)

end
end AM110Proof

namespace AM110Proof
open AM110Seed
open AnalyticNumberTheory.RiemannZeta
open Set Finset MeasureTheory Filter
noncomputable section

theorem posPart_mass (H : ℝ) :
    (∑ ρ ∈ AM110Seed.posPart H, (mult ρ:ℝ)) = zeroCountUpTo H := by
  have he : (AM110Seed.posPart H).map
      (⟨Subtype.val,Subtype.val_injective⟩ : CriticalStripZeros ↪ ℂ) =
      (criticalStripZeros_strip_finite 0 H).toFinset.filter (fun ρ : ℂ => 0 < ρ.im) := by
    ext ρ
    rw [Finset.mem_map,Finset.mem_filter,(criticalStripZeros_strip_finite 0 H).mem_toFinset]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hp := (Finset.mem_filter.mp hz).2
      have hW := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hz).1
      exact ⟨⟨z.property,hp.le,(le_abs_self _).trans hW⟩,hp⟩
    · rintro ⟨⟨hr,_,hH⟩,hp⟩
      refine ⟨⟨ρ,hr⟩,Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_,hp⟩,rfl⟩
      change |ρ.im| ≤ H
      rwa [abs_of_pos hp]
  rw [zeroCountUpTo_eq_sum,Nat.cast_sum,←he,Finset.sum_map]
  rfl

theorem ordinates_mass (hRH : RiemannHypothesis) (H : ℝ) :
    (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)) = zeroCountUpTo H := by
  rw [←posPart_mass H,positiveOrdinates,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro ρ hρ
  change (ord (ρ:ℂ).im:ℝ) = mult ρ
  rw [ord,mult,critPt_eta (root_re hRH ρ.property)]

theorem center_mass (hRH : RiemannHypothesis) (H : ℝ) :
    (∑ ρ ∈ centerPart H, (mult ρ:ℝ)) ≤ ord 0 := by
  have he : ∀ ρ ∈ centerPart H, (ρ:ℂ)=critPt 0 := by
    intro ρ hρ
    rw [←critPt_eta (root_re hRH ρ.property),(Finset.mem_filter.mp hρ).2]
  by_cases h : critPt 0 ∈ CriticalStripZeros
  · let ρ0 : CriticalStripZeros := ⟨critPt 0,h⟩
    have hh : centerPart H ⊆ {ρ0} := fun ρ hρ => Finset.mem_singleton.mpr (Subtype.ext (he ρ hρ))
    simpa [ρ0,mult,ord] using
      Finset.sum_le_sum_of_subset_of_nonneg hh
        (f:=fun ρ => (mult ρ:ℝ)) (fun a ha hb => Nat.cast_nonneg _)
  · have hh : centerPart H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun ρ hρ => h (he ρ hρ ▸ ρ.property))
    rw [hh,Finset.sum_empty]
    positivity

theorem num_window_count {Z : ZetaZeroEnumeration} (hRH : RiemannHypothesis) (H : ℝ) :
    ((finite_num_window Z H).toFinset.card:ℝ) ≤ 2*zeroCountUpTo H+ord 0 := by
  let K := (finite_num_window Z H).toFinset
  let W := complexWindow H
  let g := fun w : ℂ => if |w.im| ≤ H then (1:ℂ) else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) :=
    hasSum_sum_of_ne_finset_zero (s:=K) (fun n hn =>
      ite_eq_right (fun h => hn ((finite_num_window Z H).mem_toFinset.mpr h)))
  have hz (n : ℕ) (hn : n ∈ K) : g (Z.zero n)=1 :=
    ite_eq_left ((finite_num_window Z H).mem_toFinset.mp hn)
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s:=W) (fun ρ hρ => by
      have h : ¬|(ρ:ℂ).im| ≤ H := fun ht => hρ ((finite_complex_window H).mem_toFinset.mpr ht)
      simp [g,h])] at hD
  have hD' : (∑ ρ ∈ W, (mult ρ:ℂ)) = (K.card:ℂ) := by
    convert hD using 1
    · apply Finset.sum_congr rfl
      intro ρ hρ
      have h : |(ρ:ℂ).im|≤H := (finite_complex_window H).mem_toFinset.mp hρ
      simp [g,h,mult]
    · rw [show (K.card:ℂ) = ∑ n ∈ K, (1:ℂ) by simp]
      exact Finset.sum_congr rfl fun n hn => (hz n hn).symm
  have hc : (∑ ρ ∈ W, (mult ρ:ℝ)) = (K.card:ℝ) := by
    simpa only [Complex.re_sum,Complex.natCast_re] using congrArg Complex.re hD'
  have hN : (∑ ρ ∈ negPart H, (mult ρ:ℝ)) = ∑ ρ ∈ AM110Seed.posPart H, (mult ρ:ℝ) := by
    symm
    refine Finset.sum_bij (fun ρ _ => conjugateRoot ρ)
      (fun ρ hρ => conjugateRoot_mem_neg.mpr hρ)
      (fun a _ b _ h => conjugateRoot_involutive.injective h) ?_ ?_
    · intro ρ hρ
      refine ⟨conjugateRoot ρ,conjugateRoot_mem_neg.mp ?_,conjugateRoot_involutive ρ⟩
      rwa [conjugateRoot_involutive]
    · intro ρ _
      rw [conjugateRoot_mult]
  rw [←hc,show W = complexWindow H from rfl,complexWindow_split,hN,posPart_mass]
  linarith [center_mass hRH H]

theorem count_upper : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    (zeroCountUpTo T:ℝ) ≤ C*T*Real.log T := by
  obtain ⟨c,hc,h⟩ := riemannVonMangoldt_asymptotic
  let R : ℝ := 2*Real.pi*Real.exp 1
  refine ⟨1/(2*Real.pi)+c+1/Real.log 2,by positivity,fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have h2 := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hT
  have hR : 1 ≤ R := by
    have hp := Real.pi_gt_three
    have he := Real.exp_pos (1:ℝ)
    have h2 := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)
    unfold R
    nlinarith [mul_nonneg (show 0 ≤ Real.pi from Real.pi_pos.le)
      (show 0 ≤ Real.exp 1-1 by linarith)]
  have hlog : Real.log (T/R) ≤ Real.log T := Real.log_le_log (by positivity)
    ((div_le_iff₀ (by positivity : 0 < R)).mpr (by nlinarith))
  have b₁ := (abs_le.mp (h T hT)).2
  change (zeroCountUpTo T:ℝ)-(T/(2*Real.pi)*Real.log (T/R)+7/8) ≤ c*Real.log T at b₁
  have b₂ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ T/(2*Real.pi) by positivity)
  have b₃ : c*Real.log T ≤ c*T*Real.log T := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (by linarith)) hl.le
  have b₄ : (7/8:ℝ) ≤ (1/Real.log 2)*T*Real.log T := by
    have b := mul_le_mul_of_nonneg_left h2 (show 0 ≤ T/Real.log 2 by positivity)
    have h := ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))
    rw [div_mul_cancel₀ _ h] at b
    rw [show (1/Real.log 2)*T = T/Real.log 2 by ring]
    linarith
  calc
    _ ≤ T/(2*Real.pi)*Real.log T+c*T*Real.log T+(1/Real.log 2)*T*Real.log T := by linarith only [b₁,b₂,b₃,b₄]
    _ = _ := by ring

theorem count_lower : ∃ C T₀ : ℝ, 0 < C ∧ 20 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    C*T*Real.log T ≤ (zeroCountUpTo T:ℝ) := by
  obtain ⟨c,hc,h⟩ := riemannVonMangoldt_asymptotic
  let R : ℝ := 2*Real.pi*Real.exp 1
  refine ⟨1/(8*Real.pi),max 20 (max (R^2) (8*Real.pi*c)),by positivity,le_max_left _ _,fun T hT => ?_⟩
  have h20 : 20 ≤ T := (le_max_left _ _).trans hT
  have hR2 : R^2 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hcT : 8*Real.pi*c ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hR : 0 < R := by unfold R; positivity
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have ht : 0 < T := by linarith
  have hRl : 2*Real.log R ≤ Real.log T := by
    have he := Real.log_le_log (by positivity : 0 < R^2) hR2
    simpa only [Real.log_pow,Nat.cast_ofNat] using he
  have hlog : Real.log T/2 ≤ Real.log (T/R) := by rw [Real.log_div ht.ne' hR.ne']; linarith
  have b₁ := (abs_le.mp (h T (by linarith))).1
  change -(c*Real.log T) ≤ (zeroCountUpTo T:ℝ)-(T/(2*Real.pi)*Real.log (T/R)+7/8) at b₁
  have b₂ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ T/(2*Real.pi) by positivity)
  have b₃ : c*Real.log T ≤ T/(8*Real.pi)*Real.log T := by
    apply mul_le_mul_of_nonneg_right _ hl.le
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hcT])
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have he : T/(2*Real.pi)*(Real.log T/2) = 2*(T/(8*Real.pi)*Real.log T) := by ring
  rw [he] at b₂
  calc
    _ = T/(8*Real.pi)*Real.log T := by ring
    _ ≤ _ := by linarith only [b₁,b₂,b₃]

end
end AM110Proof

namespace AM110Proof
open AM110Seed AM110Tent
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section

def sincSq (x : ℝ) : ℝ := if x=0 then 1 else (Real.sin x/x)^2

theorem sincSq_nonneg (x : ℝ) : 0 ≤ sincSq x := by unfold sincSq; split <;> positivity

theorem sincSq_le_one (x : ℝ) : sincSq x ≤ 1 := by
  by_cases h : x=0
  · simp [sincSq,h]
  · rw [sincSq,ite_eq_right h,div_pow]
    exact (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr (by simpa using Real.sin_sq_le_sq (x:=x))

theorem sincSq_le_inv_sq {x : ℝ} (hx : x ≠ 0) : sincSq x ≤ (x^2)⁻¹ := by
  rw [sincSq,ite_eq_right hx,div_pow,←one_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one x) 2

theorem sincSq_lower {x : ℝ} (hx : |x| ≤ 1/2) : 1/4 ≤ sincSq x := by
  by_cases he : x=0
  · norm_num [he,sincSq]
  have h : |x-Real.sin x| ≤ |x|/2 := by
    refine (Real.abs_sub_sin_le x).trans ?_
    have hsq : |x|^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have ht := mul_le_mul_of_nonneg_right hsq (abs_nonneg x)
    nlinarith only [ht,abs_nonneg x]
  have hS : |x|/2 ≤ |Real.sin x| := by
    have hh := abs_add_le (x-Real.sin x) (Real.sin x)
    rw [sub_add_cancel] at hh
    linarith
  have hh : 1/2 ≤ |Real.sin x/x| := by
    rw [abs_div,le_div_iff₀ (abs_pos.mpr he)]
    linarith
  rw [sincSq,ite_eq_right he]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hh 2
  rw [sq_abs] at hp
  norm_num at hp
  exact hp

theorem tent_mass : (∫ u : ℝ, tent u) = 1 := by
  have hs : Function.support tent ⊆ Ioc (-1:ℝ) 1 := by
    intro u hu
    by_contra hh
    have ha : 1 ≤ |u| := by
      simp only [mem_Ioc,not_and_or] at hh
      rcases hh with h|h
      · exact (show 1 ≤ -u by linarith).trans (neg_le_abs _)
      · exact (show 1 ≤ u by linarith).trans (le_abs_self _)
    exact hu (tent_zero ha)
  rw [←intervalIntegral.integral_eq_integral_of_support_subset hs,
    ←intervalIntegral.integral_add_adjacent_intervals (tent_cont.intervalIntegrable (-1) 0)
      (tent_cont.intervalIntegrable 0 1)]
  have h₁ : (∫ u in (-1:ℝ)..0, tent u) = 1/2 := by
    have he : (∫ u in (-1:ℝ)..0, tent u) = ∫ u in (-1:ℝ)..0, 1+u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤0)] at hu
      have h1 := hu.1
      have h2 := hu.2
      rw [tent,abs_of_nonpos h2,max_eq_right (by linarith)]
      ring
    rw [he]
    have hD (u : ℝ) : HasDerivAt (fun x : ℝ => x+x^2/2) (1+u) u := by
      convert (hasDerivAt_id u).add (((hasDerivAt_id u).pow 2).div_const 2) using 1
      · ext x; simp [Pi.add_apply,Pi.pow_apply]
      · norm_num [id]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
      ((show Continuous (fun u : ℝ => 1+u) by fun_prop).intervalIntegrable _ _)]
    norm_num
  have h₂ : (∫ u in (0:ℝ)..1, tent u) = 1/2 := by
    have he : (∫ u in (0:ℝ)..1, tent u) = ∫ u in (0:ℝ)..1, 1-u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
      rw [tent,abs_of_nonneg hu.1,max_eq_right (sub_nonneg.mpr hu.2)]
    rw [he]
    have hD (u : ℝ) : HasDerivAt (fun x : ℝ => x-x^2/2) (1-u) u := by
      convert (hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 2) using 1
      · ext x; simp [Pi.sub_apply,Pi.pow_apply]
      · norm_num [id]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
      ((show Continuous (fun u : ℝ => 1-u) by fun_prop).intervalIntegrable _ _)]
    norm_num
  rw [h₁,h₂]
  norm_num

theorem tentScaled_mass {T : ℝ} (hT : 0 < T) : (∫ u : ℝ, tentScaled T u) = 1 := by
  unfold tentScaled
  rw [integral_const_mul,Measure.integral_comp_mul_left,
    abs_of_nonneg (inv_nonneg.mpr hT.le),smul_eq_mul,tent_mass,mul_one,mul_inv_cancel₀ hT.ne']

theorem tentWindow_mass {T : ℝ} (hT : 0 < T) (L : ℝ) :
    (∫ u : ℝ, tentWindow T L u) = 1 := by
  have hi (a : ℝ) : Integrable (fun u => tentScaled T (u-a)) := by
    convert (translateTent_integrable hT a 0).re using 1 with u
    simp
  unfold tentWindow
  rw [integral_div]
  simp_rw [←sub_neg_eq_add (b:=L)]
  rw [integral_add (hi L) (hi (-L))]
  simp_rw [sub_eq_add_neg,integral_add_right_eq_self,tentScaled_mass hT]
  norm_num

theorem tentAmp_im {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : d ≠ 0) :
    tentAmp T ((d:ℂ)*Complex.I) = (sincSq (d/(2*T)):ℂ) := by
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hd' : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hx := div_ne_zero hd (show 2*T≠0 from by positivity)
  rw [sincSq,ite_eq_right hx]
  unfold tentAmp
  have hs : ((d:ℂ)*Complex.I/(2*(T:ℂ))) = ((d/(2*T):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [neg_div,hs,show Complex.exp (((d/(2*T):ℝ):ℂ)*Complex.I) -
    Complex.exp (-(((d/(2*T):ℝ):ℂ)*Complex.I)) =
      2*Complex.sinh (((d/(2*T):ℝ):ℂ)*Complex.I) by unfold Complex.sinh; ring,
    Complex.sinh_mul_I,←Complex.ofReal_sin]
  push_cast
  field_simp [Complex.I_ne_zero]

theorem cos_integrand_re (f : ℝ → ℝ) (d u : ℝ) :
    ((f u:ℂ)*Complex.exp (((d:ℂ)*Complex.I)*(u:ℂ))).re = f u*Real.cos (d*u) := by
  rw [show ((d:ℂ)*Complex.I)*(u:ℂ) = ((d*u:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.add_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,zero_mul,sub_zero,mul_zero,add_zero]

theorem scaled_cos (d : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ u : ℝ, tentScaled T u * Real.cos (d*u)) = sincSq (d/(2*T)) := by
  by_cases hd : d=0
  · simpa [hd,sincSq] using tentScaled_mass hT
  have hc : (d:ℂ)*Complex.I≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero
  have he := congrArg Complex.re (tentScaled_lap hT hc)
  rw [tentAmp_im hT hd,Complex.ofReal_re] at he
  unfold lap at he
  have hi : Integrable (fun u : ℝ => (tentScaled T u:ℂ)*Complex.exp (((d:ℂ)*Complex.I)*(u:ℂ))) := by
    simpa only [sub_zero] using translateTent_integrable hT 0 ((d:ℂ)*Complex.I)
  have e := integral_re hi
  change (∫ u : ℝ, ((tentScaled T u:ℂ)*Complex.exp (((d:ℂ)*Complex.I)*(u:ℂ))).re) =
    (∫ u : ℝ, (tentScaled T u:ℂ)*Complex.exp (((d:ℂ)*Complex.I)*(u:ℂ))).re at e
  rw [←e] at he
  simpa only [cos_integrand_re] using he

theorem window_real {T : ℝ} (hT : 0 < T) (L y : ℝ) :
    2*(physicalPole (tentWindow T L) (critPt y)).re =
      sincSq (y/(2*T))*Real.cos (y*L) := by
  rw [tent_physicalPole_re_half hT L]
  by_cases hy : y=0
  · have he : (∫ u : ℝ, ((tentWindow T L u:ℂ)*Complex.exp (((y:ℂ)*Complex.I)*(u:ℂ))).re) = 1 := by
      simp only [cos_integrand_re,hy,zero_mul,Real.cos_zero,mul_one,tentWindow_mass hT L]
    have e := integral_re (tentWindow_integrable hT L ((y:ℂ)*Complex.I))
    change (∫ u : ℝ, ((tentWindow T L u:ℂ)*Complex.exp (((y:ℂ)*Complex.I)*(u:ℂ))).re) =
      (∫ u : ℝ, (tentWindow T L u:ℂ)*Complex.exp (((y:ℂ)*Complex.I)*(u:ℂ))).re at e
    rw [e] at he
    simpa [lap,hy,sincSq] using he
  · rw [tent_lap_critical hT L hy,Complex.ofReal_re,AM110Tent.oscWeight,sincSq,
      ite_eq_right (div_ne_zero hy (by positivity))]

def bump (A u : ℝ) : ℝ := tent (u/A)

theorem bump_nonneg (A u : ℝ) : 0 ≤ bump A u := tent_nonneg _
theorem bump_le_one (A u : ℝ) : bump A u ≤ 1 := tent_le_one _
theorem bump_even (A u : ℝ) : bump A (-u) = bump A u := by rw [bump,neg_div,tent_even]; rfl

theorem bump_support {A : ℝ} (hA : 0 < A) :
    Function.support (bump A) ⊆ Icc (-A) A := by
  intro u hu
  by_contra h
  have hu' : A ≤ |u| := by
    simp only [mem_Icc,not_and_or] at h
    rcases h with h|h
    · exact (show A ≤ -u by linarith).trans (neg_le_abs _)
    · exact (le_of_lt (lt_of_not_ge h)).trans (le_abs_self _)
  apply hu
  unfold bump
  apply tent_zero
  rw [abs_div,abs_of_pos hA,le_div_iff₀ hA,one_mul]
  exact hu'

theorem bump_integral_cos {A : ℝ} (hA : 0 < A) (d : ℝ) :
    (∫ u : ℝ, bump A u * Real.cos (d*u)) = A*sincSq (d*A/2) := by
  have he (u : ℝ) : bump A u * Real.cos (d*u) =
      A*(tentScaled A⁻¹ u * Real.cos (d*u)) := by
    unfold bump tentScaled
    rw [div_eq_inv_mul,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
  simp_rw [he]
  rw [integral_const_mul,scaled_cos d (inv_pos.mpr hA),
    show d/(2*A⁻¹) = d*A/2 by field_simp]

theorem bump_cont_mul {A : ℝ} {f : ℝ → ℝ} (hA : 0 < A) (hf : Continuous f) :
    Integrable (fun u => bump A u*f u) := by
  apply (((tent_cont.comp (continuous_id.div_const A)).mul hf).integrable_of_hasCompactSupport)
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  exact bump_support hA (fun h => hx (show bump A x*f x=0 by rw [h,zero_mul]))

theorem bump_cos_cos {A : ℝ} (hA : 0 < A) (d e : ℝ) :
    (∫ u : ℝ, bump A u*(Real.cos (d*u)*Real.cos (e*u))) =
      A/2*(sincSq ((d-e)*A/2) + sincSq ((d+e)*A/2)) := by
  have he (u : ℝ) : bump A u*(Real.cos (d*u)*Real.cos (e*u)) =
      (bump A u * Real.cos ((d-e)*u) + bump A u * Real.cos ((d+e)*u))/2 := by
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  simp_rw [he]
  rw [integral_div,integral_add (bump_cont_mul hA (by fun_prop)) (bump_cont_mul hA (by fun_prop)),
    bump_integral_cos hA,bump_integral_cos hA]
  ring

end
end AM110Proof

namespace AM110Proof
open AM110Seed AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem weight_count (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T → ∀ j : ℕ, ∀ s : Finset ℕ,
      (∀ n ∈ s, |(Z.zero n).im| ≤ T*2^j) →
      (s.card : ℝ) ≤ C*T*Real.log T*2^j*(j+1:ℝ) := by
  obtain ⟨C,hC,h⟩ := count_upper
  refine ⟨2*C+ord 0,by positivity,fun T hT j s hs => ?_⟩
  have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have ht : 0 < T := by linarith
  have hT' : T ≤ T*2^j := le_mul_of_one_le_right ht.le hp
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ T by linarith)
  have hL' : 1/2 ≤ Real.log (T*2^j) := by
    have he := Real.log_le_log ht hT'
    linarith [Real.log_two_gt_d9]
  have hmul : 1 ≤ T*2^j*Real.log (T*2^j) := by
    have htl : 2 ≤ T*2^j := by linarith
    nlinarith
  have sub : s ⊆ (finite_num_window Z (T*2^j)).toFinset :=
    fun n hn => (finite_num_window Z _).mem_toFinset.mpr (hs n hn)
  have hlog : Real.log (T*2^j) ≤ Real.log T*(j+1:ℝ) := by
    rw [Real.log_mul ht.ne' (by positivity),Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j)]
  calc
    (s.card:ℝ) ≤ 2*zeroCountUpTo (T*2^j)+ord 0 :=
      (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (num_window_count hRH _)
    _ ≤ (2*C+ord 0)*(T*2^j)*Real.log (T*2^j) := by
      have ha := h (T*2^j) (by linarith)
      have hb := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α:=ℝ) (ord 0))
      linarith only [ha,hb]
    _ ≤ (2*C+ord 0)*(T*2^j)*(Real.log T*(j+1:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

theorem weight_shell {T y : ℝ} (ht : 0 < T) {j : ℕ} (hy : T*2^j < |y|) :
    sincSq (y/(2*T)) ≤ 4/((2:ℝ)^j)^2 := by
  have h : 2^j/2 < |y/(2*T)| := by
    rw [abs_div, abs_of_pos (show 0 < 2*T by positivity),lt_div_iff₀ (by positivity)]
    linarith only [hy]
  have hp : 0 < |y/(2*T)| := lt_trans (by positivity) h
  refine (sincSq_le_inv_sq (abs_pos.mp hp)).trans ?_
  rw [←one_div,div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hp)) (by positivity)]
  have he := pow_le_pow_left₀ (by positivity) h.le 2
  rw [sq_abs] at he
  linarith only [he]

theorem weight_bound (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
    Summable (fun n : ℕ => sincSq ((Z.zero n).im/(2*T))) ∧
    (∑' n, sincSq ((Z.zero n).im/(2*T))) ≤ C*T*Real.log T := by
  obtain ⟨C,hC,h⟩ := weight_count Z hRH
  refine ⟨64*C,by positivity,fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  let f : ℕ → ℝ := fun n => sincSq ((Z.zero n).im/(2*T))
  have hf : 0 ≤ f := fun n => sincSq_nonneg _
  have hd (j : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, |(Z.zero n).im| ≤ T*2^j) :
      (∑ n ∈ s, f n) ≤ 16*(C*T*Real.log T)*(4-((j:ℝ)+3)/2^j) := by
    induction j generalizing s with
    | zero =>
      have he := Finset.sum_le_card_nsmul s f 1 (fun n _ => sincSq_le_one _)
      rw [nsmul_eq_mul,mul_one] at he
      have hh := h T hT 0 s hs
      norm_num at hh ⊢
      linarith only [he,hh,Nat.cast_nonneg (α:=ℝ) s.card]
    | succ j ih =>
      let p := fun n => |(Z.zero n).im| ≤ T*2^j
      rw [← Finset.sum_filter_add_sum_filter_not s p f]
      have ha := ih (s.filter p) (fun n hn => (Finset.mem_filter.mp hn).2)
      let b := s.filter (fun n => ¬p n)
      have he := Finset.sum_le_card_nsmul b f (4/((2:ℝ)^j)^2)
        (fun n hn => weight_shell ht (lt_of_not_ge (Finset.mem_filter.mp hn).2))
      rw [nsmul_eq_mul] at he
      have hb := he.trans (mul_le_mul_of_nonneg_right (h T hT (j+1) b
        (fun n hn => hs n (Finset.mem_filter.mp hn).1)) (by positivity))
      refine (add_le_add ha hb).trans (le_of_eq ?_)
      rw [pow_succ,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
  have hall (s : Finset ℕ) : (∑ n ∈ s, f n) ≤ 64*C*T*Real.log T := by
    rcases s.eq_empty_or_nonempty with he|hne
    · rw [he,Finset.sum_empty]
      positivity
    obtain ⟨m,_,hm⟩ := s.exists_max_image (fun n => |(Z.zero n).im|) hne
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (|(Z.zero m).im|/T) (by norm_num : (1:ℝ) < 2)
    rw [div_lt_iff₀ ht,mul_comm] at hj
    refine (hd j s (fun n hn => (hm n hn).trans hj.le)).trans ?_
    have he : 4-((j:ℝ)+3)/2^j ≤ 4 := sub_le_self _ (by positivity)
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*(C*T*Real.log T))).trans
      (le_of_eq (by ring))
  exact ⟨summable_of_sum_le hf hall,Real.tsum_le_of_sum_le hf hall⟩

end
end AM110Proof

namespace AM110Proof
open Finset
open scoped ArithmeticFunction.vonMangoldt
open LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

theorem prime_sq_weight {X : ℝ} (hX : 1≤X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, (Λ n)^2/(n:ℝ)) ≤
      Real.log X*(Real.log X+Real.log 4+8) := by
  have hp := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_le hX)).2
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, Real.log X*(Λ n/(n:ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hnX := (Nat.le_floor_iff (by linarith : 0≤X)).mp (mem_Icc.mp hn).2
      have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hL := (ArithmeticFunction.vonMangoldt_le_log (n:=n)).trans (Real.log_le_log hn0 hnX)
      have hN := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hL hN]) hn0.le
    _ = Real.log X * (∑ n ∈ Icc 1 ⌊X⌋₊, Λ n/(n:ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hp]) (Real.log_nonneg hX)

theorem prime_sq_for_t {T : ℝ} (hT : 4≤T) :
    (∑ n ∈ Icc 1 ⌊2*T^(1/4:ℝ)⌋₊, (Λ n)^2/(n:ℝ)) ≤ 12*(Real.log T)^2 := by
  have ht : 0<T := by linarith
  have hL : 1≤Real.log T :=
    (Real.le_log_iff_exp_le ht).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have hP : 1≤T^(1/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hQ : 1≤2*T^(1/4:ℝ) := by linarith
  have hU : Real.log (2*T^(1/4:ℝ))≤Real.log T := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow ht]
    have h₂ : Real.log 2≤Real.log T/2 := by
      have h₄ := Real.log_le_log (show (0:ℝ)<4 by norm_num) hT
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h₄
      norm_num at h₄
      linarith
    linarith
  have h4 : Real.log 4≤3 := by have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num); linarith
  refine (prime_sq_weight hQ).trans ?_
  calc
    _ ≤ Real.log T * (Real.log T+Real.log 4+8) :=
      mul_le_mul hU (by linarith only [hU])
        (by linarith [Real.log_nonneg hQ,Real.log_nonneg (show (1:ℝ)≤4 by norm_num)])
        (by linarith)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show Real.log T+Real.log 4+8≤12*Real.log T by linarith)
        (show 0≤Real.log T by linarith)
      linarith only [h]

end
end AM110Proof

namespace AM110Proof
open MeasureTheory Finset
open AM110Seed AM110Tent
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def pulse (T u : ℝ) (n : ℕ) : ℝ :=
  (Λ n / Real.sqrt n) * ((T/2)*tent (T*(Real.log n-u)))

def primeRange (T : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2*T^(1/4:ℝ)⌋₊
def primeBand (T : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (Real.log n - 1/T) (Real.log n + 1/T)
def primeWindow (T : ℝ) : Set ℝ := Set.Icc (2/T) (Real.log T/4)

theorem pulse_cont (T : ℝ) (n : ℕ) : Continuous (fun u => pulse T u n) := by
  unfold pulse
  exact continuous_const.mul (continuous_const.mul (tent_cont.comp (continuous_const.mul (continuous_const.sub continuous_id))))

theorem pulse_nonneg (T : ℝ) (hT : 0≤T) (n : ℕ) (u : ℝ) : 0≤pulse T u n := by
  unfold pulse
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (tent_nonneg _))

theorem pulse_bound (T : ℝ) (hT : 0≤T) (n : ℕ) (u : ℝ) :
    pulse T u n ≤ (Λ n / Real.sqrt n)*(T/2) := by
  unfold pulse
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (tent_le_one _))
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))

theorem pulse_in_band {T u : ℝ} (hT : 0<T) {n : ℕ} (h : pulse T u n≠0) :
    u∈primeBand T n := by
  have hA : |Real.log n-u|<1/T := by
    by_contra he
    apply h
    have hp := tentScaled_zero hT (le_of_not_gt he)
    unfold tentScaled at hp
    unfold pulse
    rw [show T/2 * tent (T*(Real.log n-u)) = (T*tent (T*(Real.log n-u)))/2 by ring,hp]
    simp
  have hB := abs_lt.mp hA
  exact ⟨by linarith,by linarith⟩

theorem pulse_in_range {T u : ℝ} (hT : 20≤T) {n : ℕ} (hn : 1≤n) (hu : u∈primeWindow T)
    (h : pulse T u n≠0) : n∈primeRange T := by
  have ht : 0<T := by linarith
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hLog : Real.log n ≤ Real.log T/4 + 1/T := by
    have hU := (pulse_in_band ht h).1
    change Real.log n-1/T≤u at hU
    have hR := hu.2
    change u≤Real.log T/4 at hR
    linarith only [hU,hR]
  have hT₂ : 1/T≤Real.log 2 := by
    have h₀ : (0:ℝ)<20 := by norm_num
    linarith only [one_div_le_one_div_of_le h₀ hT,Real.log_two_gt_d9]
  have hE : (n:ℝ) ≤ 2*T^(1/4:ℝ) := by
    have hL : Real.log n ≤ Real.log 2 + (1/4:ℝ)*Real.log T := by linarith
    have hExp := Real.exp_le_exp.mpr hL
    rw [Real.exp_log (by linarith : (0:ℝ)<n),Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),
      mul_comm (1/4:ℝ),←Real.rpow_def_of_pos ht] at hExp
    exact hExp
  exact mem_Icc.mpr ⟨hn,Nat.le_floor hE⟩

theorem log_gap {p q : ℕ} (hp : 1≤p) (hpq : p<q) : 1/(q:ℝ)≤Real.log q-Real.log p := by
  have hp' : (1:ℝ)≤p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hOne : (p:ℝ)+1≤q := by exact_mod_cast (show p+1≤q by omega)
  have hdiv : (0:ℝ)<(p:ℝ)/q := div_pos (by linarith) hq'
  have h := Real.log_le_sub_one_of_pos hdiv
  have he : (p:ℝ)/q-1=((p:ℝ)-(q:ℝ))/q := by field_simp
  rw [Real.log_div (by linarith : (p:ℝ)≠0) hq'.ne',he] at h
  have hA : (1:ℝ)/(q:ℝ) ≤ ((q:ℝ)-(p:ℝ))/q :=
    div_le_div_of_nonneg_right (by linarith) hq'.le
  have hB : ((p:ℝ)-(q:ℝ))/q = -(((q:ℝ)-(p:ℝ))/q) := by rw [←neg_div]; ring_nf
  rw [hB] at h
  linarith only [h,hA]

theorem cutoff_lt {T : ℝ} (hT : 20≤T) : 2*T^(1/4:ℝ) < T/2 := by
  have h₁ : T^(1/4:ℝ) ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h₂ : 4<Real.sqrt T := (Real.lt_sqrt (by norm_num : (0:ℝ)≤4)).mpr (by norm_num; linarith)
  have h₃ : Real.sqrt T^2=T := Real.sq_sqrt (by linarith)
  nlinarith only [h₁,h₂,h₃,mul_pos (sub_pos.mpr h₂) (show 0<Real.sqrt T by linarith)]

theorem pulse_disjoint {T : ℝ} (hT : 20≤T) {u : ℝ} {p q : ℕ} (hp : p∈primeRange T)
    (hq : q∈primeRange T) (he : p≠q) : pulse T u p * pulse T u q = 0 := by
  have hb {a b : ℕ} (ha : a∈primeRange T) (hb : b∈primeRange T) (h : a<b)
      (hA : pulse T u a≠0) (hB : pulse T u b≠0) : False := by
    have ht : 0<T := by linarith
    have hC : (b:ℝ) < T/2 := by
      exact ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hb).2).trans_lt (cutoff_lt hT)
    have hb0 : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
    have hInv : 2/T<1/(b:ℝ) := (div_lt_div_iff₀ ht hb0).mpr (by linarith)
    have hG := log_gap (mem_Icc.mp ha).1 h
    have hX := (pulse_in_band ht hA).2
    have hY := (pulse_in_band ht hB).1
    change u≤Real.log a+1/T at hX
    change Real.log b-1/T≤u at hY
    rw [show (2:ℝ)/T=1/T+1/T by ring] at hInv
    linarith only [hInv,hG,hX,hY]
  apply mul_eq_zero.mpr
  by_cases hP : pulse T u p=0
  · exact Or.inl hP
  · right
    by_contra hQ
    rcases lt_or_gt_of_ne he with h|h
    · exact hb hp hq h hP hQ
    · exact hb hq hp h hQ hP

theorem pulse_prime_eq {T u : ℝ} (ht : 0<T) (hu : 1/T≤u) (n : ℕ) :
    primeTerm (tentWindow T |u|) n = (pulse T u n:ℂ) := by
  by_cases hn : n=0
  · subst n
    simp [primeTerm,pulse]
  have hpos : 0≤u := (div_nonneg (by norm_num) ht.le).trans hu
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  rw [primeTerm,ite_eq_right hn,abs_of_nonneg hpos,tentWindow_pos ht hu (Real.log_nonneg hn1)]
  congr 1
  unfold pulse
  ring

end
end AM110Proof

namespace AM110Proof
open MeasureTheory Finset
open AM110Seed AM110Tent
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem square_sum_separated {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι→ℝ)
    (h : ∀ i∈s, ∀ j∈s, i≠j → f i*f j=0) :
    (∑ i∈s, f i)^2=∑ i∈s, f i^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hi := ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have hzero : f a * ∑ i∈s, f i = 0 := by
      rw [mul_sum]
      exact sum_eq_zero (fun i hi => h a (mem_insert_self _ _) i (mem_insert_of_mem hi)
        (fun e => ha (e ▸ hi)))
    rw [sum_insert ha,sum_insert ha,←hi]
    nlinarith only [hzero]

theorem prime_energy_eq {T : ℝ} (hT : 20≤T) {u : ℝ} (hu : u∈primeWindow T) :
    (∑' n : ℕ, primeTerm (tentWindow T |u|) n).re^2 =
      ∑ n∈primeRange T, (pulse T u n)^2 := by
  have ht : 0<T := by linarith
  have hu₀ := hu.1
  change 2/T≤u at hu₀
  have hu' : 1/T≤u := by
    refine (div_le_div_of_nonneg_right (by norm_num) ht.le).trans hu₀
  simp_rw [pulse_prime_eq ht hu']
  rw [tsum_eq_sum (s:=primeRange T)]
  · rw [←Complex.ofReal_sum,Complex.ofReal_re]
    exact square_sum_separated _ _ (fun p hp q hq => pulse_disjoint hT hp hq)
  · intro n hn
    have h : pulse T u n=0 := by
      by_cases h0 : n=0
      · subst n; simp [pulse]
      · by_contra hp
        exact hn (pulse_in_range hT (by omega) hu hp)
    rw [h,Complex.ofReal_zero]

theorem pulse_integral_le {T : ℝ} (hT : 0<T) (n : ℕ) :
    (∫ u in primeWindow T, (pulse T u n)^2) ≤ (T/2)*((Λ n)^2/(n:ℝ)) := by
  let V := ((Λ n / Real.sqrt n)*(T/2))^2
  let g : ℝ → ℝ := (primeBand T n).indicator (fun _ => V)
  have hBand : MeasurableSet (primeBand T n) := measurableSet_Icc
  have hV : IntegrableOn (fun _ : ℝ => V) (primeBand T n) volume :=
    continuous_const.integrableOn_Icc
  have hg : Integrable g := (integrable_indicator_iff hBand).mpr hV
  have hs : ∀ u, (pulse T u n)^2 ≤ g u := by
    intro u
    by_cases h : u∈primeBand T n
    · dsimp only [g]
      rw [Set.indicator_of_mem h]
      exact pow_le_pow_left₀ (pulse_nonneg T hT.le n u) (pulse_bound T hT.le n u) _
    · have hz : pulse T u n=0 := by by_contra he; exact h (pulse_in_band hT he)
      dsimp only [g]
      rw [hz,Set.indicator_of_notMem h]
      simp
  have hvol : (volume : Measure ℝ).real (primeBand T n) = 2/T := by
    rw [primeBand,measureReal_def,Real.volume_Icc,show Real.log n+1/T-(Real.log n-1/T)=2/T by ring,
      ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ ∫ u in primeWindow T, g u :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
        hg.integrableOn (Filter.Eventually.of_forall hs)
    _ ≤ ∫ u, g u :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall (fun u => Set.indicator_nonneg (fun _ _ => by positivity) _)) hg
    _ = _ := by
      dsimp only [g]
      rw [integral_indicator hBand,setIntegral_const,hvol,smul_eq_mul]
      unfold V
      rw [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp

theorem prime_energy : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 20≤T →
    let L := Real.log T/4
    let P := fun u : ℝ => (∑' n : ℕ, AM110Seed.primeTerm (AM110Tent.tentWindow T |u|) n).re
    IntegrableOn (fun u => (P u)^2) (Set.Icc (2/T) L) ∧
      (∫ u in Set.Icc (2/T) L, (P u)^2) ≤ C*T*(Real.log T)^2 := by
  refine ⟨6,by norm_num,fun T hT => ?_⟩
  let g := fun u : ℝ => ∑ n∈primeRange T, (pulse T u n)^2
  have hC : Continuous g := continuous_finsetSum _ (fun n _ => (pulse_cont T n).pow 2)
  have hh : Set.EqOn (fun u => (∑' n : ℕ, primeTerm (tentWindow T |u|) n).re^2)
      g (primeWindow T) := fun _ hu => prime_energy_eq hT hu
  have hi : IntegrableOn g (primeWindow T) := hC.integrableOn_Icc
  have hM : MeasurableSet (primeWindow T) := measurableSet_Icc
  change IntegrableOn _ (primeWindow T) ∧ (∫ u in primeWindow T, _) ≤ _
  refine ⟨hi.congr_fun hh.symm hM,?_⟩
  rw [setIntegral_congr_fun hM hh]
  change (∫ u, (∑ n∈primeRange T, (pulse T u n)^2) ∂volume.restrict (primeWindow T)) ≤ _
  have hPulse (n : ℕ) : IntegrableOn (fun u => (pulse T u n)^2) (primeWindow T) :=
    ((pulse_cont T n).pow 2).integrableOn_Icc
  rw [integral_finsetSum _ (fun n _ => hPulse n)]
  have h₁ : 0<T := by linarith
  calc
    _ ≤ ∑ n∈primeRange T, (T/2)*((Λ n)^2/(n:ℝ)) :=
      sum_le_sum (fun n _ => pulse_integral_le h₁ n)
    _ ≤ _ := by
      rw [←mul_sum]
      have h := mul_le_mul_of_nonneg_left (prime_sq_for_t (by linarith : 4≤T))
        (show 0≤T/2 by positivity)
      refine h.trans_eq ?_
      ring

end
end AM110Proof

namespace AM110Proof
open AM110Seed AM110Tent
open AnalyticNumberTheory.RiemannZeta
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

def W (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) : ℝ := sincSq ((Z.zero n).im/(2*T))

def wave (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  W Z T n * Real.cos ((Z.zero n).im*u)

def spectrum (Z : ZetaZeroEnumeration) (T u : ℝ) : ℝ := ∑' n, wave Z T n u

def wavePart (Z : ZetaZeroEnumeration) (T : ℝ) (K : Finset ℕ) (u : ℝ) :=
  ∑ n ∈ K, wave Z T n u

theorem W_nonneg (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) : 0 ≤ W Z T n :=
  sincSq_nonneg _

theorem wave_abs (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) (u : ℝ) :
    |wave Z T n u| ≤ W Z T n := by
  rw [wave,abs_mul,abs_of_nonneg (W_nonneg Z T n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((Z.zero n).im*u)) (W_nonneg Z T n)

theorem wave_summable {Z : ZetaZeroEnumeration} {T : ℝ} (h : Summable (W Z T)) (u : ℝ) :
    Summable (fun n => wave Z T n u) :=
  Summable.of_norm_bounded h (by simpa only [Real.norm_eq_abs] using fun n => wave_abs Z T n u)

theorem spectrum_cont {Z : ZetaZeroEnumeration} {T : ℝ} (h : Summable (W Z T)) :
    Continuous (spectrum Z T) := by
  apply continuous_tsum (u:=W Z T)
    (fun n => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) h
  intro n u
  exact wave_abs Z T n u

theorem spectrum_even (Z : ZetaZeroEnumeration) (T u : ℝ) :
    spectrum Z T (-u) = spectrum Z T u := by
  unfold spectrum wave
  simp only [mul_neg,Real.cos_neg]

theorem wavePart_abs {Z : ZetaZeroEnumeration} {T : ℝ} (h : Summable (W Z T))
    (K : Finset ℕ) (u : ℝ) : |wavePart Z T K u| ≤ ∑' n, W Z T n := by
  unfold wavePart
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun n _ => wave_abs Z T n u).trans
    (h.sum_le_tsum K (fun n _ => W_nonneg Z T n)))

theorem spectrum_abs {Z : ZetaZeroEnumeration} {T : ℝ} (h : Summable (W Z T)) (u : ℝ) :
    |spectrum Z T u| ≤ ∑' n, W Z T n := by
  have hs := h.of_nonneg_of_le (fun n => abs_nonneg (wave Z T n u)) (fun n => wave_abs Z T n u)
  have he := norm_tsum_le_tsum_norm (f:=fun n => wave Z T n u)
    (by simpa only [Real.norm_eq_abs] using hs)
  refine (by simpa only [spectrum,Real.norm_eq_abs] using he :
    |spectrum Z T u| ≤ ∑' n, |wave Z T n u|).trans ?_
  exact Summable.tsum_le_tsum (fun n => wave_abs Z T n u) hs h

def primeWave (T u : ℝ) : ℝ := (∑' n, primeTerm (tentWindow T u) n).re

def trivialWave (T u : ℝ) : ℂ := ∑' n, physicalPole (tentWindow T u) (trivialZetaZero n)

theorem compare_spec (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {T u : ℝ} (hT : 0 < T) (hu : 1/T ≤ u) :
    spectrum Z T u = 2*((physicalPole (tentWindow T u) 1).re -
      primeWave T u - (trivialWave T u).re) := by
  let f := tentWindow T u
  have hcl : Continuous (lineWeight f) :=
    (Complex.continuous_ofReal.comp (tentWindow_cont T u)).mul (by fun_prop)
  have hi : Integrable (lineWeight f) := tentWindow_integrable hT u (3/2)
  have hq : Integrable (linefun f) := tentLine_integrable hT u
  obtain ⟨hs,_,he⟩ := compare_L1 Z hcl hi hq (tentWindow_0 hT hu)
    (lineQ T u) (lineQ_nonneg T u) (tentLine_bound hT u)
  have hW (n : ℕ) : wave Z T n u = 2*(physicalPole f (Z.zero n)).re := by
    have hw := window_real hT u (Z.zero n).im
    rw [AM110Seed.critPt_eta (root_re hRH (Z.mem_strip n))] at hw
    exact hw.symm
  have hspec : spectrum Z T u = 2*(∑' n, physicalPole f (Z.zero n)).re := by
    unfold spectrum
    simp_rw [hW]
    rw [tsum_mul_left]
    congr 1
    exact (Complex.reCLM.map_tsum hs).symm
  unfold primeWave trivialWave
  change (∑' n, primeTerm (tentWindow T u) n) = _ at he
  rw [hspec,he]
  simp only [Complex.sub_re]
  ring

theorem trivial_bound {T u : ℝ} (hT : 0 < T) (hu : 2/T ≤ u) :
    ‖trivialWave T u‖ ≤ 1/u := by
  have hu0 : 0 < u := (by positivity : 0 < 2/T).trans_le hu
  have heT : 2/T = 1/T+1/T := by ring
  rw [heT] at hu
  have hu' : 1/T ≤ u := by linarith only [hu,show 0 ≤ 1/T by positivity]
  let q := Real.exp (-u)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq (n : ℕ) :
      ‖physicalPole (tentWindow T u) (trivialZetaZero n)‖ ≤ q^(n+1) := by
    have hRe : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
      simp [trivialZetaZero,Complex.mul_re]
    have hr : (trivialZetaZero n).re ≤ 1/2 := by rw [hRe]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine (tent_physical_negative_bound hT hu' hr).trans ?_
    rw [hRe,show q^(n+1) = Real.exp (-u*((n:ℝ)+1)) by
      unfold q; rw [←Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]; congr 1; ring]
    apply Real.exp_le_exp.mpr
    have h11 : u ≤ 2*(u-1/T) := by linarith
    have h12 := mul_le_mul_of_nonneg_right h11 (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith only [h12,sub_nonneg.mpr hu']
  have hS : Summable (fun n : ℕ => q^(n+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hq0.le hq1).mul_right q
  have hsn := hS.of_nonneg_of_le (fun n => norm_nonneg _) hq
  unfold trivialWave
  refine (norm_tsum_le_tsum_norm hsn).trans
    ((Summable.tsum_le_tsum hq hsn hS).trans ?_)
  simp_rw [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one hq0.le hq1]
  rw [inv_mul_eq_div,div_le_div_iff₀ (sub_pos.mpr hq1) hu0]
  have he : Real.exp u*q = 1 := by unfold q; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hle := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hq0.le
  linarith

end
end AM110Proof

namespace AM110Proof
open AM110Seed
open AnalyticNumberTheory.RiemannZeta
open Set Finset MeasureTheory Filter
open scoped Topology
noncomputable section

def gram (A x y : ℝ) : ℝ :=
  A/2*(sincSq ((x-y)*A/2)+sincSq ((x+y)*A/2))

theorem gram_nonneg {A : ℝ} (hA : 0 ≤ A) (x y : ℝ) : 0 ≤ gram A x y :=
  mul_nonneg (by positivity) (add_nonneg (sincSq_nonneg _) (sincSq_nonneg _))

theorem gram_close {A x y : ℝ} (hA : 0 ≤ A) (hxy : |x-y| *A ≤ 1) :
    A/8 ≤ gram A x y := by
  have h : |(x-y)*A/2| ≤ 1/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg hA,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  unfold gram
  have h0 : 1/4 ≤ sincSq ((x-y)*A/2)+sincSq ((x+y)*A/2) := by
    linarith only [sincSq_lower h,sincSq_nonneg ((x+y)*A/2)]
  have hb := mul_le_mul_of_nonneg_left h0 (show 0 ≤ A/2 by positivity)
  linarith

def energyPart (Z : ZetaZeroEnumeration) (T A : ℝ) (K : Finset ℕ) : ℝ :=
  ∫ u : ℝ, bump A u * (wavePart Z T K u)^2

def energy (Z : ZetaZeroEnumeration) (T A : ℝ) : ℝ :=
  ∫ u : ℝ, bump A u*(spectrum Z T u)^2

theorem wavePart_cont (Z : ZetaZeroEnumeration) (T : ℝ) (K : Finset ℕ) :
    Continuous (wavePart Z T K) := by
  unfold wavePart wave
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem energyPart_eq (Z : ZetaZeroEnumeration) (T : ℝ) {A : ℝ} (hA : 0 < A)
    (K : Finset ℕ) :
    energyPart Z T A K =
      ∑ i ∈ K, ∑ j ∈ K, W Z T i*W Z T j*gram A (Z.zero i).im (Z.zero j).im := by
  let F (i j : ℕ) (u : ℝ) :=
    (W Z T i*W Z T j)*(bump A u*(Real.cos ((Z.zero i).im*u)*Real.cos ((Z.zero j).im*u)))
  have hF (i j : ℕ) : Integrable (F i j) := by
    unfold F
    exact (bump_cont_mul hA (by fun_prop)).const_mul _
  have he (u : ℝ) : bump A u * (wavePart Z T K u)^2 = ∑ i ∈ K, ∑ j ∈ K, F i j u := by
    unfold wavePart
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    unfold F wave
    ring
  unfold energyPart
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hF i j)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold F gram
  rw [integral_const_mul,bump_cos_cos hA]

theorem energyPart_mono (Z : ZetaZeroEnumeration) (T : ℝ) {A : ℝ} (hA : 0 < A)
    {K J : Finset ℕ} (h : K ⊆ J) :
    energyPart Z T A K ≤ energyPart Z T A J := by
  let F := fun i j => W Z T i*W Z T j*gram A (Z.zero i).im (Z.zero j).im
  have hF (i j : ℕ) : 0 ≤ F i j :=
    mul_nonneg (mul_nonneg (W_nonneg Z T i) (W_nonneg Z T j)) (gram_nonneg hA.le _ _)
  rw [energyPart_eq Z T hA,energyPart_eq Z T hA]
  have he : (∑ i ∈ K, ∑ j ∈ K, F i j) ≤ ∑ i ∈ K, ∑ j ∈ J, F i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => hF i j)
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Finset.sum_nonneg fun j _ => hF i j))

theorem energyPart_le (Z : ZetaZeroEnumeration) (T : ℝ) {A : ℝ} (hA : 0 < A)
    (hW : Summable (W Z T)) (K : Finset ℕ) :
    energyPart Z T A K ≤ energy Z T A := by
  let F (m : ℕ) (u : ℝ) := bump A u*(wavePart Z T (Finset.range m) u)^2
  let B := ∑' n, W Z T n
  have hB : 0 ≤ B := tsum_nonneg (W_nonneg Z T)
  have hb : Integrable (fun u => bump A u*B^2) := bump_cont_mul hA continuous_const
  have hf (m : ℕ) : Integrable (F m) :=
    bump_cont_mul hA ((wavePart_cont Z T (Finset.range m)).pow 2)
  have hbd (m : ℕ) : ∀ᵐ u : ℝ, ‖F m u‖ ≤ bump A u*B^2 := by
    filter_upwards [] with u
    rw [Real.norm_of_nonneg (show 0 ≤ F m u by unfold F; exact mul_nonneg (bump_nonneg _ _) (sq_nonneg _))]
    unfold F
    apply mul_le_mul_of_nonneg_left _ (bump_nonneg _ _)
    have he := pow_le_pow_left₀ (abs_nonneg _) (wavePart_abs hW (Finset.range m) u) 2
    simpa only [sq_abs] using he
  have hlim : ∀ᵐ u : ℝ, Tendsto (fun m => F m u) atTop
      (𝓝 (bump A u*(spectrum Z T u)^2)) := by
    filter_upwards [] with u
    have he := (wave_summable hW u).hasSum.tendsto_sum_nat
    exact Tendsto.const_mul _ (he.pow 2)
  have ht := tendsto_integral_of_dominated_convergence _ (fun m => (hf m).aestronglyMeasurable) hb hbd hlim
  obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range K
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop m] with n hn
  exact energyPart_mono Z T hA (hm.trans (Finset.range_mono hn))

def posNum (Z : ZetaZeroEnumeration) (T : ℝ) : Finset ℕ :=
  (finite_num_window Z T).toFinset.filter (fun n => 0 < (Z.zero n).im)

theorem posNum_spec (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) :
    n ∈ posNum Z T ↔ (Z.zero n).im ∈ Set.Ioc 0 T := by
  rw [posNum,Finset.mem_filter,(finite_num_window Z T).mem_toFinset,Set.mem_Ioc]
  change (|(Z.zero n).im|≤T ∧ 0 < (Z.zero n).im) ↔ _
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,(le_abs_self _).trans h⟩
  · rintro ⟨hp,h⟩
    exact ⟨by simpa only [abs_of_pos hp] using h,hp⟩

theorem posNum_map (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) (T : ℝ) :
    ∀ n ∈ posNum Z T, (Z.zero n).im ∈ positiveOrdinates hRH T := by
  intro n hn
  rw [positiveOrdinates_spec]
  refine ⟨(posNum_spec Z T n).mp hn,(ord_pos_iff _).mpr ?_⟩
  rw [AM110Seed.critPt_eta (root_re hRH (Z.mem_strip n))]
  exact Z.mem_strip n

theorem posNum_fiber (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) {T y : ℝ}
    (hy : y ∈ positiveOrdinates hRH T) :
    ((posNum Z T).filter fun n => (Z.zero n).im=y).card = ord y := by
  have hp := (positiveOrdinates_spec hRH T y).mp hy
  let V : Set ℕ := {n | Z.zero n = critPt y}
  have hV : V.Finite := (Z.finite_norm_le ‖critPt y‖).subset (fun n hn => by
    change Z.zero n = critPt y at hn
    rw [Set.mem_ofPred_eq,hn])
  have hf : (posNum Z T).filter (fun n => (Z.zero n).im=y) = hV.toFinset := by
    ext n
    rw [Finset.mem_filter,hV.mem_toFinset]
    change (n ∈ posNum Z T ∧ (Z.zero n).im=y) ↔ Z.zero n=critPt y
    constructor
    · rintro ⟨hn,he⟩
      rw [←AM110Seed.critPt_eta (root_re hRH (Z.mem_strip n)),he]
    · intro h
      rw [h,AM110Seed.critPt_im]
      exact ⟨(posNum_spec Z T n).mpr (by simpa only [h,AM110Seed.critPt_im] using hp.1),rfl⟩
  rw [hf,←Set.ncard_eq_toFinset_card V hV]
  exact Z.count_fiber _ ((ord_pos_iff y).mp hp.2)

theorem posNum_sum (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) (T : ℝ) (f : ℝ → ℝ) :
    (∑ n ∈ posNum Z T, f (Z.zero n).im) =
      ∑ y ∈ positiveOrdinates hRH T, (ord y:ℝ)*f y := by
  rw [←Finset.sum_fiberwise_of_maps_to (posNum_map Z hRH T) (fun n => f (Z.zero n).im)]
  apply Finset.sum_congr rfl
  intro y hy
  have he : (∑ n ∈ (posNum Z T).filter (fun n => (Z.zero n).im=y), f (Z.zero n).im) =
      ∑ n ∈ (posNum Z T).filter (fun n => (Z.zero n).im=y), f y := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [(Finset.mem_filter.mp hn).2]
  rw [he,Finset.sum_const,nsmul_eq_mul,posNum_fiber Z hRH hy]

theorem posNum_pair (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) (T D : ℝ) :
    (∑ i ∈ posNum Z T, ∑ j ∈ posNum Z T,
      if |(Z.zero i).im-(Z.zero j).im|≤D then (1:ℝ) else 0) =
      pairs (positiveOrdinates hRH T) (fun y => (ord y:ℝ)) D := by
  let f := fun x y : ℝ => if |x-y|≤D then (1:ℝ) else 0
  have he (x : ℝ) : (∑ j ∈ posNum Z T, f x (Z.zero j).im) =
      ∑ y ∈ positiveOrdinates hRH T, (ord y:ℝ)*f x y := posNum_sum Z hRH T (f x)
  change (∑ i ∈ posNum Z T, ∑ j ∈ posNum Z T, f (Z.zero i).im (Z.zero j).im) = _
  simp_rw [he]
  rw [posNum_sum Z hRH T (fun x => ∑ y ∈ positiveOrdinates hRH T, (ord y:ℝ)*f x y)]
  unfold pairs
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  unfold f
  split <;> simp

theorem close_le_energy (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {T A r : ℝ} (hT : 0 < T) (hA : 0 < A) (hr : r*A ≤ 1) (hW : Summable (W Z T)) :
    (A/128)*pairs (positiveOrdinates hRH T) (fun y => (ord y:ℝ)) r ≤ energy Z T A := by
  rw [←posNum_pair Z hRH]
  refine le_trans ?_ (energyPart_le Z T hA hW (posNum Z T))
  rw [energyPart_eq Z T hA,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hw (n : ℕ) (hn : n ∈ posNum Z T) : 1/4 ≤ W Z T n := by
    have hp := (posNum_spec Z T n).mp hn
    apply sincSq_lower
    rw [abs_div,abs_of_pos hp.1,abs_of_nonneg (by positivity : 0 ≤ 2*T),div_le_iff₀ (by positivity : 0 < 2*T)]
    linarith [hp.2]
  split
  · rename_i hc
    have hh : |(Z.zero i).im-(Z.zero j).im| *A ≤ 1 :=
      (mul_le_mul_of_nonneg_right hc hA.le).trans hr
    have hg := gram_close hA.le hh
    have hp := mul_le_mul (hw i hi) (hw j hj) (by norm_num : 0 ≤ (1/4:ℝ)) (W_nonneg Z T i)
    have he := mul_le_mul hp hg (by positivity : 0 ≤ A/8)
      (mul_nonneg (W_nonneg Z T i) (W_nonneg Z T j))
    linarith only [he]
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (W_nonneg Z T i) (W_nonneg Z T j)) (gram_nonneg hA.le _ _)

end
end AM110Proof

namespace AM110Proof
open AM110Seed
open AnalyticNumberTheory.RiemannZeta
open Set Finset MeasureTheory Filter
noncomputable section

theorem energy_pos_le (Z : ZetaZeroEnumeration) {T A : ℝ} (hA : 0 < A) (hW : Summable (W Z T)) :
    energy Z T A ≤ 2*(∫ u in Icc (0:ℝ) A, (spectrum Z T u)^2) := by
  let V := fun u : ℝ => bump A u*(spectrum Z T u)^2
  have hI : Integrable V := bump_cont_mul hA ((spectrum_cont hW).pow 2)
  have he (u : ℝ) : V (-u) = V u := by unfold V; rw [bump_even,spectrum_even]
  have hb := integral_comp_neg_Ioi (0:ℝ) V
  simp_rw [he,neg_zero] at hb
  have hs := intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn (b:=(0:ℝ))
  rw [←hb] at hs
  have hcut : (∫ u in Ioi (0:ℝ), V u) = ∫ u in Icc (0:ℝ) A, V u := by
    rw [integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hu : u ∈ Ioc (0:ℝ) A
    · rw [indicator_of_mem hu,indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu.1)]
    · rw [indicator_of_notMem hu]
      by_cases hu' : u ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hu']
        have hl : A < u := lt_of_not_ge (fun h => hu ⟨hu',h⟩)
        have hm : u ∉ Icc (-A) A := fun h => (not_le_of_gt hl) h.2
        have hz : bump A u = 0 := by
          by_contra hn
          exact hm (bump_support hA hn)
        unfold V
        rw [hz,zero_mul]
      · rw [indicator_of_notMem hu']
  have hI2 : IntegrableOn (fun u => (spectrum Z T u)^2) (Icc (0:ℝ) A) :=
    ((spectrum_cont hW).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hcomp : (∫ u in Icc (0:ℝ) A, V u) ≤ ∫ u in Icc (0:ℝ) A, (spectrum Z T u)^2 := by
    apply integral_mono hI.integrableOn hI2
    intro u
    exact mul_le_of_le_one_left (sq_nonneg _) (bump_le_one _ _)
  change (∫ u : ℝ, V u) ≤ _
  rw [←hs,hcut]
  linarith

theorem microscopic (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {T B : ℝ} (hT : 20 ≤ T) (hW : Summable (W Z T))
    (hE : energy Z T (Real.log T/4) ≤ B*T*(Real.log T)^2) :
    pairs (positiveOrdinates hRH T) (fun y => (ord y:ℝ)) (1/Real.log T) ≤
      (512*B)*T*Real.log T := by
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hr : (1/Real.log T)*(Real.log T/4) ≤ 1 := by
    have h : (1/Real.log T)*(Real.log T/4) = (1/4:ℝ) := by field_simp
    rw [h]
    norm_num
  have he := (close_le_energy Z hRH (show 0 < T by linarith)
    (show 0 < Real.log T/4 by positivity) hr hW).trans hE
  apply (mul_le_mul_iff_right₀ (show 0 < Real.log T/512 by positivity)).mp
  calc
    _ = (Real.log T/4/128)*pairs (positiveOrdinates hRH T) (fun y => (ord y:ℝ)) (1/Real.log T) := by ring
    _ ≤ _ := he.trans_eq (by ring)

theorem pairs_trivial (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x) (D : ℝ) :
    pairs S w D ≤ (∑ x ∈ S, w x)^2 := by
  unfold pairs
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  split
  · exact le_rfl
  · exact mul_nonneg (hw x) (hw y)

theorem normalize_pairs (hRH : RiemannHypothesis)
    {B : ℝ} (hB : 0 < B)
    (h : ∀ T : ℝ, 20 ≤ T →
      pairs (positiveOrdinates hRH T) (fun y => (ord y:ℝ)) (1/Real.log T) ≤ B*T*Real.log T) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
      ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < ord y) ∧
      ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      pairs Γ (fun y => (ord y:ℝ)) D ≤ C*(1+D*Real.log T)*(∑ y ∈ Γ, (ord y:ℝ)) := by
  obtain ⟨c,T₀,hc,_,hC⟩ := count_lower
  let M : ℝ := zeroCountUpTo T₀
  let C := M+5*B/c
  have hM : 0 ≤ M := by unfold M; positivity
  have hCM : M ≤ C := le_add_of_nonneg_right (by positivity)
  have hCB : 5*B/c ≤ C := le_add_of_nonneg_left hM
  refine ⟨C,by unfold C M; positivity,fun T hT => ?_⟩
  let Γ := positiveOrdinates hRH T
  let S := ∑ y ∈ Γ, (ord y:ℝ)
  refine ⟨Γ,positiveOrdinates_spec hRH T,fun D hD _ => ?_⟩
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun x hx => Nat.cast_nonneg _)
  have hD0 : 0 ≤ D*Real.log T := mul_nonneg hD hlog.le
  by_cases h' : T₀ ≤ T
  · have hn := hC T h'
    rw [←ordinates_mass hRH T] at hn
    change c*T*Real.log T ≤ S at hn
    have hm : B*T*Real.log T ≤ (B/c)*S := by
      calc
        _ = (B/c)*(c*T*Real.log T) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
    have hp := (h T hT).trans hm
    have hstep := cluster Γ (fun y => (ord y:ℝ)) (fun _ => Nat.cast_nonneg _)
      (show 0 < 1/Real.log T by positivity) hD
    have hX : 2*D/(1/Real.log T)+5 ≤ 5*(1+D*Real.log T) := by
      rw [div_div_eq_mul_div,div_one]
      linarith only [hD0]
    calc
      _ ≤ _ := hstep
      _ ≤ (2*D/(1/Real.log T)+5)*((B/c)*S) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 5*(1+D*Real.log T)*((B/c)*S) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = (5*B/c)*(1+D*Real.log T)*S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCB (by positivity)) hS
  · have hm : S ≤ M := by
      change (∑ y ∈ positiveOrdinates hRH T, (ord y:ℝ)) ≤ (zeroCountUpTo T₀:ℝ)
      rw [ordinates_mass]
      exact_mod_cast zeroCountUpTo_mono (le_of_not_ge h')
    calc
      _ ≤ S^2 := pairs_trivial Γ (fun y => (ord y:ℝ)) (fun _ => Nat.cast_nonneg _) D
      _ ≤ M*S := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hm hS
      _ ≤ C*S := mul_le_mul_of_nonneg_right hCM hS
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by unfold C M; positivity) (by linarith)) hS

end
end AM110Proof

namespace AM110Proof
open AM110Seed AM110Tent
open AnalyticNumberTheory.RiemannZeta
open MeasureTheory Set
open scoped Interval
noncomputable section

theorem prefix_sq_const {f : ℝ→ℝ} (hf : Continuous f) {U M : ℝ} (hU : 0≤U)
    (h : ∀ u∈Icc 0 U, |f u|≤M) :
    (∫ u in Icc 0 U, f u^2)≤U*M^2 := by
  have hi : IntegrableOn (fun u : ℝ => M^2) (Icc 0 U) volume :=
    continuous_const.integrableOn_Icc
  have hA := setIntegral_mono_on (hf.pow 2).integrableOn_Icc hi measurableSet_Icc
    (fun u hu => by
      change f u^2≤M^2
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h u hu) 2)
  rw [setIntegral_const,measureReal_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hU,smul_eq_mul] at hA
  exact hA

theorem inv_square_int {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ u in Icc a b, (1/u)^2) = 1/a-1/b := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  have hn : (0:ℝ)∉[[a,b]] := by
    rw [uIcc_of_le hab,mem_Icc]
    exact fun h => ha.not_ge h.1
  have h := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,hn⟩)
  simp only [show (-2:ℤ)+1 = -1 by norm_num,zpow_neg,zpow_one,
    show ((-2:ℤ):ℝ)+1= -1 by norm_num,div_neg,div_one] at h
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro u hu
    change (1/u)^2=(u^2)⁻¹
    simp only [one_div,inv_pow]
    rfl
  · rw [one_div,one_div]
    ring

theorem large_energy {Z : ZetaZeroEnumeration} (hRH : RiemannHypothesis)
    {T : ℝ} (hT : 20≤T) (hW : Summable (W Z T)) :
    (∫ u in Icc (2/T) (Real.log T/4), (spectrum Z T u)^2) ≤
      96*T*(Real.log T)^2 := by
  let a : ℝ := 2/T
  let b : ℝ := Real.log T/4
  let I := Icc a b
  let P := primeWave T
  let l := Real.log T
  have ht : 0<T := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have hL : 1≤l :=
    (Real.le_log_iff_exp_le ht).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have ha' : a≤1/10 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT).trans_eq (by norm_num)
  have hab : a≤b := by dsimp [b]; linarith
  have hb : 0<b := ha.trans_le hab
  have hP₀ (u : ℝ) (hu : u∈I) : P u = (∑' n : ℕ, primeTerm (tentWindow T |u|) n).re := by
    rw [abs_of_nonneg (ha.le.trans hu.1)]
    rfl
  have hP : IntegrableOn (fun u => (P u)^2) I := by
    have h₀ : IntegrableOn
      (fun u : ℝ => (∑' n : ℕ, primeTerm (tentWindow T |u|) n).re^2) (primeWindow T) := by
      apply (continuous_finsetSum (primeRange T) (fun n _ => (pulse_cont T n).pow 2)).integrableOn_Icc.congr_fun
      · intro u h
        exact (prime_energy_eq hT h).symm
      · exact measurableSet_Icc
    exact h₀.congr_fun (fun u hu => congrArg (·^2) (hP₀ u hu).symm) measurableSet_Icc
  have hPi : (∫ u in I, (P u)^2) ≤ 6*T*l^2 := by
    have hh : (∫ u in I, (P u)^2) = ∫ u in I, ∑ n∈primeRange T, (pulse T u n)^2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      change (P u)^2=_
      rw [hP₀ u hu]
      exact prime_energy_eq hT hu
    rw [hh]
    have hPulse (n : ℕ) : IntegrableOn (fun u => (pulse T u n)^2) I :=
      ((pulse_cont T n).pow 2).integrableOn_Icc
    rw [integral_finsetSum _ (fun n _ => hPulse n)]
    calc
      _ ≤ ∑ n∈primeRange T, (T/2)*((ArithmeticFunction.vonMangoldt n)^2/(n:ℝ)) :=
        Finset.sum_le_sum (fun n _ => pulse_integral_le ht n)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        have h := mul_le_mul_of_nonneg_left (prime_sq_for_t (by linarith : 4≤T))
          (show 0≤T/2 by positivity)
        exact h.trans_eq (by dsimp [l]; ring)
  have hQ : IntegrableOn (fun u : ℝ => (1/u)^2) I := by
    have hc : ContinuousOn (fun u : ℝ => 1/u) I :=
      continuousOn_const.div continuousOn_id (fun u hu => (ha.trans_le hu.1).ne')
    exact (hc.pow 2).integrableOn_Icc
  have hT' : IntegrableOn (fun _ : ℝ => T) I volume := continuous_const.integrableOn_Icc
  have hDom : IntegrableOn (fun u => 12*(T+(P u)^2+(1/u)^2)) I :=
    ((hT'.add hP).add hQ).const_mul 12
  have hpt (u : ℝ) (hu : u∈I) : (spectrum Z T u)^2≤12*(T+(P u)^2+(1/u)^2) := by
    have hu₀ := ha.trans_le hu.1
    have hu₁ : 1/T≤u := (div_le_div_of_nonneg_right (by norm_num) ht.le).trans hu.1
    have hA : |(physicalPole (tentWindow T u) 1).re| ≤ Real.exp ((u+1/T)/2) :=
      (Complex.abs_re_le_norm _).trans (tent_physical_one_bound ht hu₁)
    have hB : |(trivialWave T u).re|≤1/u :=
      (Complex.abs_re_le_norm _).trans (trivial_bound ht hu.1)
    have hC : (Real.exp ((u+1/T)/2))^2≤T := by
      rw [←Real.exp_nat_mul]
      push_cast
      have hE : (2:ℝ)*((u+1/T)/2)≤l := by
        have h₂ := hu.2
        change u≤Real.log T/4 at h₂
        have h₃ : 1/T≤1/20 := one_div_le_one_div_of_le (by norm_num) hT
        dsimp [l] at hL ⊢
        linarith only [h₂,h₃,hL]
      exact (Real.exp_le_exp.mpr hE).trans_eq (Real.exp_log ht)
    have hAA : ((physicalPole (tentWindow T u) 1).re)^2≤T := by
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hA 2).trans hC
    have hBB : ((trivialWave T u).re)^2≤(1/u)^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have hba := sq_nonneg ((physicalPole (tentWindow T u) 1).re+P u)
    have hbb := sq_nonneg ((physicalPole (tentWindow T u) 1).re+(trivialWave T u).re)
    have hbc := sq_nonneg (P u-(trivialWave T u).re)
    rw [compare_spec Z hRH ht hu₁]
    change (2*((physicalPole (tentWindow T u) 1).re-P u-(trivialWave T u).re))^2≤_
    nlinarith only [hAA,hBB,hba,hbb,hbc]
  have hInt := setIntegral_mono_on ((spectrum_cont hW).pow 2).integrableOn_Icc hDom measurableSet_Icc hpt
  have hTI : (∫ _ in I, T) ≤ T*l^2 := by
    rw [setIntegral_const,measureReal_def]
    change (volume (Icc a b)).toReal • T ≤ T*l^2
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul]
    have hle : b-a≤l^2 := by dsimp [b,l] at *; nlinarith only [hL,ha,sq_nonneg (Real.log T-1)]
    exact (mul_le_mul_of_nonneg_right hle ht.le).trans_eq (by ring)
  have hQI : (∫ u in I, (1/u)^2) ≤ T*l^2 := by
    dsimp only [I]
    rw [inv_square_int ha hab]
    have h₀ : 1/a=T/2 := by dsimp [a]; field_simp
    rw [h₀]
    have h₁ : (0:ℝ)≤1/b := by positivity
    have h₂ : 1≤l^2 := by nlinarith only [hL,sq_nonneg (l-1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ ht.le
    linarith only [h₁,h₃,ht]
  have hIa : (∫ u in I, T+(P u)^2+(1/u)^2) =
      ((∫ _ in I, T)+(∫ u in I, (P u)^2))+(∫ u in I, (1/u)^2) := by
    have htp : IntegrableOn (fun u => T+(P u)^2) I volume := hT'.add hP
    have h1 := integral_add (μ:=volume.restrict I)
      (f:=fun u : ℝ => T+(P u)^2) (g:=fun u => (1/u)^2) htp hQ
    have h2 := integral_add (μ:=volume.restrict I) (f:=fun _ : ℝ => T) (g:=fun u => (P u)^2) hT' hP
    rw [h1,h2]
  change (∫ u in I, (spectrum Z T u)^2)≤96*T*l^2
  rw [integral_const_mul,hIa] at hInt
  exact hInt.trans (by linarith only [hTI,hPi,hQI])

theorem pos_energy (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) {T : ℝ}
    (hT : 20≤T) (C : ℝ) (hC : 0<C) (hW : Summable (W Z T))
    (hB : (∑' n, W Z T n) ≤ C*T*Real.log T) :
    (∫ u in Set.Icc 0 (Real.log T/4), (spectrum Z T u)^2) ≤
      (C*C*2+96)*T*(Real.log T)^2 := by
  have ht : 0<T := by linarith
  have ha : 0≤2/T := by positivity
  have hL : 1≤Real.log T :=
    (Real.le_log_iff_exp_le ht).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have ha' : 2/T≤1/10 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT).trans_eq (by norm_num)
  have hab : 2/T≤Real.log T/4 := by linarith
  have hf := (spectrum_cont hW).pow 2
  have hSplit :
      (∫ u in Icc 0 (Real.log T/4), (spectrum Z T u)^2) =
      (∫ u in Icc 0 (2/T), (spectrum Z T u)^2)+
      (∫ u in Icc (2/T) (Real.log T/4), (spectrum Z T u)^2) := by
    simp only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha,
      ←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le (ha.trans hab)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (2/T)) (hf.intervalIntegrable (2/T) (Real.log T/4))).symm
  rw [hSplit]
  have hNear := prefix_sq_const (spectrum_cont hW) ha
    (fun u _ => (spectrum_abs hW u).trans hB)
  have hFar := large_energy hRH hT hW
  refine (add_le_add hNear hFar).trans_eq ?_
  field_simp

end
end AM110Proof
/-!
  Microscopic distinct zeta ordinates counted with analytic multiplicity.
  Source: ShueiTsuki, centered.triangle.log.saving v1, AM110a.
  https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1
  The proof uses the classical triangular test: Fourier positivity bounds a
  finite pair sum by a square-integral over a short logarithmic interval.
  The centered pole formula, Riemann–von Mangoldt count, and Chebyshev bounds
  use registered lixiang90 results. No pair-correlation conjecture is used.
-/
theorem Conjectures.TriangleLogSaving.Am110a : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
(∑ y ∈ Γ, ∑ z ∈ Γ, if |y-z| ≤ D then (m y:ℝ)*m z else 0) ≤
 C*(1+D*Real.log T)*(∑ y ∈ Γ, (m y:ℝ))
) := by
  intro hRH
  dsimp only
  obtain ⟨Z,_⟩ := AnalyticNumberTheory.RiemannZeta.exists_centered_logDeriv_riemannZeta
  obtain ⟨C,hC,hB⟩ := AM110Proof.weight_bound Z hRH
  have hg := AM110Proof.normalize_pairs hRH
    (B:=512*(2*(C*C*2+96))) (by positivity) ?_
  · simpa only [AM110Proof.pairs,AM110Seed.ord,AM110Seed.critPt,mul_comm Complex.I] using hg
  · intro T hT
    obtain ⟨hW,hS⟩ := hB T hT
    have hPos := AM110Proof.pos_energy Z hRH hT C hC hW hS
    have hAt : 0 < Real.log T/4 := by
      have h : 1 < T := by linarith
      exact div_pos (Real.log_pos h) (by norm_num)
    have hE := (AM110Proof.energy_pos_le Z hAt hW).trans
      (mul_le_mul_of_nonneg_left hPos (by norm_num : (0:ℝ)≤2))
    exact AM110Proof.microscopic Z hRH hT hW (hE.trans_eq (by ring))
