import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.ZetaZeroCountExplicit
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section
open Filter MeasureTheory
private def znM (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
private def znMain (T : ℝ) :=
  T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))+7/8
private def znD (y : ℝ) := Real.log (y/(2*Real.pi))/(2*Real.pi)
private def znZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - znMain T| ≤
        0.2 * Real.log T + 5
private def znJ (Γ : Finset ℝ) (a b : ℝ) := Γ.filter (fun y => a < y ∧ y ≤ b)
private def znCnt (Γ : Finset ℝ) (a b : ℝ) := ∑ y ∈ znJ Γ a b, (znM y:ℝ)


set_option maxHeartbeats 900000 in
private lemma znDisc (Z : znZ) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b - (znMain b - znMain a)| ≤ 0.2*Real.log a+0.2*Real.log b+10 := by
  obtain ⟨S,hS,h1⟩ := Z a ha
  obtain ⟨T,hT,h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) := (1/2:ℂ)+(y:ℂ)*Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1/2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h,h',hx,hy,he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h,h',hx,hy.trans hab,he⟩
  have himg : (znJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hg,hy1,hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT,hS,hr,hi]
    exact ⟨⟨by norm_num,by norm_num,by linarith,hy2,he⟩,fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (znJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
    apply sum_subset himg
    intro z hz hn
    by_contra h0
    obtain ⟨hzt,hzs⟩ := mem_sdiff.mp hz
    obtain ⟨hu,hv,hw,hx,hz0⟩ := (hT z).mp hzt
    have hl : a < z.im := lt_of_not_ge fun h =>
      hzs ((hS z).mpr ⟨hu,hv,hw,h,hz0⟩)
    have htr : ¬ ∃ n : ℕ, z = -2*(n+1) := by
      rintro ⟨n,rfl⟩
      simp at hw
    have hn1 : z ≠ 1 := by intro h;subst z;simp at hw
    have hline : L z.im = z := Complex.ext ((hr _).trans (rh z hz0 htr hn1).symm) (hi _)
    have hm : 0 < znM z.im := by
      change 0 < f (L z.im)
      rw [hline];exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im,mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm,hl,hx⟩,hline⟩)
  rw [sum_image (show Set.InjOn L (znJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f:=f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z:ℝ)) = znCnt Γ a b + ∑ z ∈ S, (f z:ℝ) := by
    unfold znCnt znM
    have ht := congrArg (fun n : ℕ => (n:ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma ynMain {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hla : 12 ≤ Real.log a) :
    b-a ≤ znMain b-znMain a ∧ znMain b-znMain a ≤ (b-a)*Real.log b := by
  have ha0 : 0 < a := by linarith
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ha0 hab
  have h2 := Real.log_nonneg hp
  have h3 : Real.log (2*Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2*Real.pi)
      (show 2*Real.pi ≤ 2^3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h4 : a*(Real.log b-Real.log a) ≤ b-a := by
    rw [← Real.log_div (ha0.trans_le hab).ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)
    rw [div_sub_one ha0.ne',le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : znMain b-znMain a = ((b-a)*(Real.log b-Real.log (2*Real.pi)-1)+
      a*(Real.log b-Real.log a))/(2*Real.pi) := by
    rw [znMain,znMain,Real.log_div (ha0.trans_le hab).ne' (by positivity),
      Real.log_div ha0.ne' (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp]
    ring
  rw [he,le_div_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 2*Real.pi ≤ Real.log b-Real.log (2*Real.pi)-1 by linarith [Real.pi_le_four])
      (sub_nonneg.mpr hab),mul_nonneg ha0.le (sub_nonneg.mpr h1)]
  refine le_trans (b:=(b-a)*Real.log b/(2*Real.pi)) ?_
    (div_le_self (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) hp)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h2]) (by positivity)


private def uMass (G : Finset ℝ) := ∑ y ∈ G, (znM y:ℝ)
private lemma uNon (G : Finset ℝ) : 0 ≤ uMass G := by unfold uMass;positivity
private lemma uSub {G H : Finset ℝ} (h : G ⊆ H) : uMass G ≤ uMass H :=
  sum_le_sum_of_subset_of_nonneg h (by intros;positivity)
private lemma uUnion {G H J : Finset ℝ} (h : G ⊆ H ∪ J) : uMass G ≤ uMass H + uMass J := by
  have he : uMass (H ∪ J) + uMass (H ∩ J) = uMass H + uMass J := sum_union_inter
  linarith [uSub h,uNon (H ∩ J)]
private lemma uFull (Z : znZ) (a T : ℝ) (ha : 0 ≤ a) :
    ∃ G : Finset ℝ, ∀ y, y ∈ G ↔ a < y ∧ y ≤ T ∧ 0 < znM y := by
  obtain ⟨S,hS,_⟩ := Z (max 3 T) (le_max_left _ _)
  refine ⟨(S.image Complex.im).filter (fun y => a < y ∧ y ≤ T ∧ 0 < znM y),?_⟩
  intro y
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  let z := (1/2:ℂ)+(y:ℂ)*Complex.I
  have hi : z.im = y := by simp [z]
  have hr : z.re = 1/2 := by norm_num [z]
  refine mem_image.mpr ⟨z,(hS z).mpr ?_,hi⟩
  rw [hi,hr]
  exact ⟨by norm_num,by norm_num,ha.trans_lt h.1,h.2.1.trans (le_max_right _ _),
    apply_eq_zero_of_analyticOrderNatAt_ne_zero h.2.2.ne'⟩

private def uBound (G : Finset ℝ) (K : ℝ) : Prop :=
  ∀ (S : Finset ℝ), S ⊆ G → ∀ l u : ℝ, l ≤ u → (∀ y ∈ S, l < y ∧ y ≤ u) →
    uMass S ≤ (u-l+1)*K

private lemma uLog {T : ℝ} (hT : 2 ≤ T) : 1 ≤ Real.log (2+T) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ 2+T by linarith)
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith
private lemma uLocal (Z : znZ) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a T : ℝ, 2 ≤ T → 0 ≤ a →
    ∀ G : Finset ℝ, (∀ y, y ∈ G ↔ a < y ∧ y ≤ T ∧ 0 < znM y) →
    uBound G (C*Real.log (2+T)) := by
  let R := Real.exp 12
  have hr : 10 ≤ R := by unfold R;linarith [Real.add_one_le_exp 12]
  obtain ⟨D,hd⟩ := uFull Z 0 R le_rfl
  refine ⟨uMass D+20,by linarith [uNon D],?_⟩
  intro a T hT ha G hg S hS l u hlu hb
  let L := Real.log (2+T)
  have hl : 1 ≤ L := uLog hT
  let v := max R (max a l)
  let w := min T u
  have hv : R ≤ v := le_max_left _ _
  have hv' : max a l ≤ v := le_max_right _ _
  have hw : w ≤ T := min_le_left _ _
  have hw' : w ≤ u := min_le_right _ _
  have hsub : S ⊆ D ∪ znJ G v w := by
    intro y hy
    obtain ⟨h1,h2,h3⟩ := (hg y).mp (hS hy)
    rcases le_or_gt y R with h|h
    · exact mem_union_left _ ((hd y).mpr ⟨ha.trans_lt h1,h,h3⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hS hy,max_lt h (max_lt h1 (hb y hy).1),le_min h2 (hb y hy).2⟩)
  have hh : uMass (znJ G v w) ≤ (u-l+11)*L := by
    rcases le_or_gt v w with hvw|hvw
    · have hv1 := (le_max_left a l).trans hv'
      have hv2 := (le_max_right a l).trans hv'
      have h1 := znDisc Z rh (by linarith : 3 ≤ v) hvw G (fun y hy hy' =>
        (hg y).trans ⟨fun h => h.2.2,fun h => ⟨hv1.trans_lt hy,hy'.trans hw,h⟩⟩)
      have h2 := Real.log_le_log (by linarith : 0 < R) hv
      rw [show R = Real.exp 12 from rfl,Real.log_exp] at h2
      have h3 := (ynMain (by linarith : 10 ≤ v) hvw h2).2
      have h4 : Real.log w ≤ L := Real.log_le_log (by linarith) (by linarith)
      have h5 := Real.log_le_log (by linarith) hvw
      change znCnt G v w ≤ _
      linarith [(abs_le.mp h1).2,mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hvw),
        mul_le_mul_of_nonneg_right (show w-v ≤ u-l by linarith) (show 0 ≤ L by linarith)]
    · have he : znJ G v w = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        hvw.not_ge ((mem_filter.mp hy).2.1.le.trans (mem_filter.mp hy).2.2)
      rw [he,uMass,sum_empty]
      exact mul_nonneg (by linarith) (by linarith)
  apply (uUnion hsub).trans
  change _ ≤ (u-l+1)*((uMass D+20)*L)
  have h0 := uNon D
  have h1 := mul_le_mul_of_nonneg_left hl h0
  have h2 := mul_nonneg (sub_nonneg.mpr hlu) (mul_nonneg h0 (show 0 ≤ L by linarith))
  linarith [mul_nonneg (sub_nonneg.mpr hlu) (show 0 ≤ L by linarith)]

private def uBin (G : Finset ℝ) (k : ℕ) := G.filter fun y => ⌈y⌉₊ = k
private lemma uBinBound {G : Finset ℝ} {K : ℝ} (h : uBound G K) (hp : ∀ y ∈ G, 0 < y) (k : ℕ) :
    uMass (uBin G k) ≤ 2*K := by
  have hb := h (uBin G k) (filter_subset _ _) (k-1) k (by linarith) (by
    intro y hy
    obtain ⟨hy,hk⟩ := mem_filter.mp hy
    have h1 := Nat.ceil_lt_add_one (hp y hy).le
    have h2 := Nat.le_ceil y
    rw [hk] at h1 h2
    exact ⟨by linarith,h2⟩)
  linarith
private lemma uCeil {y : ℝ} (h : 0 < y) : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr h
private def qDist (y z : ℝ) := (⌈y⌉₊ - ⌈z⌉₊) + (⌈z⌉₊ - ⌈y⌉₊) + 1
private lemma qDistMem {N : ℕ} {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hy' : y ≤ N) (hz' : z ≤ N) :
    qDist y z ∈ Icc 1 N ∧ (qDist y z : ℝ) ≤ |y-z|+2 := by
  have h1 : 1 ≤ ⌈y⌉₊ := uCeil hy
  have h2 : 1 ≤ ⌈z⌉₊ := uCeil hz
  have h3 := Nat.ceil_le.mpr hy'
  have h4 := Nat.ceil_le.mpr hz'
  unfold qDist
  refine ⟨mem_Icc.mpr (by omega),?_⟩
  have hyc := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
  have hzc := Nat.ceil_lt_add_one (by linarith : 0 ≤ z)
  rcases le_total ⌈y⌉₊ ⌈z⌉₊ with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
    linarith [neg_le_abs (y-z),Nat.le_ceil y]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
  linarith [le_abs_self (y-z),Nat.le_ceil z]
private lemma uRow {G : Finset ℝ} {K T : ℝ} (h : uBound G K) (hk : 0 ≤ K)
    (hp : ∀ y ∈ G, 0 < y) (hu : ∀ y ∈ G, y ≤ T) (ht : 2 ≤ T)
    (hl : 1 ≤ Real.log (2+T)) (y : ℝ) (hy : y ∈ G) :
    ∑ z ∈ G,(znM z:ℝ)*(qDist y z:ℝ)⁻¹ ≤ 8*K*Real.log (2+T) := by
  let N := ⌈T⌉₊
  have hn : T ≤ (N:ℝ) := Nat.le_ceil T
  have hmap (z) (hz : z ∈ G) : qDist y z ∈ Icc 1 N :=
    (qDistMem (hp y hy) (hp z hz) ((hu y hy).trans hn) ((hu z hz).trans hn)).1
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ Icc 1 N, (4*K)*(k:ℝ)⁻¹ := by
      refine sum_le_sum fun k hk' => ?_
      let S := G.filter (fun z => qDist y z = k)
      have sub : S ⊆ uBin G (⌈y⌉₊+k-1) ∪ uBin G (⌈y⌉₊+1-k) := by
        intro z hz
        obtain ⟨hz,e⟩ := mem_filter.mp hz
        unfold qDist at e
        simp only [mem_union,uBin,mem_filter,hz,true_and]
        omega
      have ms : uMass S ≤ 4*K := by
        linarith [uUnion sub,uBinBound h hp (⌈y⌉₊+k-1),uBinBound h hp (⌈y⌉₊+1-k)]
      calc
        _ = ∑ z ∈ S,(znM z:ℝ)*(k:ℝ)⁻¹ := by
          apply sum_congr rfl
          intro z hz
          rw [(mem_filter.mp hz).2]
        _ ≤ _ := by rw [← sum_mul];exact mul_le_mul_of_nonneg_right ms (by positivity)
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at hh
      push_cast at hh
      have hu' : (N:ℝ) < T+1 := Nat.ceil_lt_add_one (by linarith)
      have hlog := Real.log_le_log (by linarith : 0 < (N:ℝ)) (show (N:ℝ) ≤ 2+T by linarith)
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hh.trans (show 1+Real.log N ≤ 2*Real.log (2+T) by linarith))
        (by positivity : 0 ≤ 4*K)).trans_eq (by ring)

private lemma uTel (k : ℕ) (hk : 1 ≤ k) :
    (Real.sqrt k)⁻¹ ≤ 2*(Real.sqrt k-Real.sqrt (↑(k-1):ℝ)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ (k:ℝ)-1 := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  rw [Nat.cast_sub hk,Nat.cast_one,inv_le_iff_one_le_mul₀ (by positivity)]
  have hm := Real.sqrt_le_sqrt (show (k:ℝ)-1 ≤ k by linarith)
  nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt h0,sq_nonneg (Real.sqrt k - Real.sqrt ((k:ℝ)-1))]
private lemma uRoots {G : Finset ℝ} {K T : ℝ} (h : uBound G K) (hk : 0 ≤ K)
    (hp : ∀ y ∈ G, 0 < y) (hu : ∀ y ∈ G, y ≤ T) (ht : 2 ≤ T) :
    ∑ y ∈ G,(znM y:ℝ)*(Real.sqrt ⌈y⌉₊)⁻¹ ≤ 8*K*Real.sqrt T := by
  let N := ⌈T⌉₊
  have hn : T ≤ (N:ℝ) := Nat.le_ceil T
  have hmap (z) (hz : z ∈ G) : ⌈z⌉₊ ∈ Icc 1 N :=
    mem_Icc.mpr ⟨uCeil (hp z hz),Nat.ceil_le.mpr ((hu z hz).trans hn)⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ Icc 1 N, 2*K*(2*(Real.sqrt k-Real.sqrt (↑(k-1):ℝ))) := by
      refine sum_le_sum fun k hk' => ?_
      calc
        _ = ∑ z ∈ uBin G k,(znM z:ℝ)*(Real.sqrt k)⁻¹ := by
          apply sum_congr rfl
          intro z hz
          rw [(mem_filter.mp hz).2]
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul (uBinBound h hp k) (uTel k (mem_Icc.mp hk').1) (by positivity) (by positivity)
    _ ≤ _ := by
      have he : (∑ k ∈ Icc 1 N, (Real.sqrt k-Real.sqrt (↑(k-1):ℝ))) = Real.sqrt N := by
        clear hmap hn
        generalize N = n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_Icc_succ_top (by omega)]
          simp [ih]
      rw [← mul_sum,← mul_sum,he]
      have hu' : (N:ℝ) < T+1 := Nat.ceil_lt_add_one (by linarith)
      have hs : Real.sqrt N ≤ 2*Real.sqrt T := (Real.sqrt_le_iff.mpr
        ⟨by positivity,by nlinarith [Real.sq_sqrt (show 0 ≤ T by linarith)]⟩)
      nlinarith [mul_le_mul_of_nonneg_left hs hk]

private def uEdge (a T y : ℝ) : Prop := min (y-a) (T-y) ≤ 4*Real.sqrt T
open scoped Classical in
private def uW (a T y : ℝ) := (Real.sqrt ⌈y⌉₊)⁻¹ + (if uEdge a T y then (1:ℝ) else 0)
private lemma uWnon (a T y : ℝ) : 0 ≤ uW a T y := by unfold uW;split <;> positivity
private lemma uWeights {G : Finset ℝ} {K T a : ℝ} (h : uBound G K) (hk : 0 ≤ K)
    (hp : ∀ y ∈ G, 0 < y) (hu : ∀ y ∈ G, y ≤ T) (ht : 2 ≤ T) (ha : ∀ y ∈ G, a < y) :
    ∑ y ∈ G,(znM y:ℝ)*uW a T y ≤ 20*K*Real.sqrt T := by
  classical
  let S := G.filter (uEdge a T)
  let D := G.filter (fun y => y-a ≤ 4*Real.sqrt T)
  let E := G.filter (fun y => T-y ≤ 4*Real.sqrt T)
  have hsub : S ⊆ D ∪ E := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rcases min_le_iff.mp he with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,he⟩)
  have hs : 1 ≤ Real.sqrt T := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hd := h D (filter_subset _ _) a (a+4*Real.sqrt T) (by linarith) (by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact ⟨ha y hy,by linarith⟩)
  have he := h E (filter_subset _ _) (T-4*Real.sqrt T-1) T (by linarith) (by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact ⟨by linarith,hu y hy⟩)
  simp only [uW,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,← sum_filter]
  have hm : (∑ y ∈ S, (znM y:ℝ)) ≤ 12*K*Real.sqrt T := by
    change uMass S ≤ _
    linarith [uUnion hsub,mul_le_mul_of_nonneg_left hs hk]
  exact (add_le_add (uRoots h hk hp hu ht) hm).trans_eq (by ring)

private lemma uPoint {y d q : ℝ} (hy : 0 < y) (hq : 0 < q) (hd : q ≤ |d|+2) :
    min 1 (d^2/y)/(1+d^2) ≤ 4*(Real.sqrt ⌈y⌉₊)⁻¹*q⁻¹ := by
  let m := min 1 (d^2/y)
  have hm : 0 ≤ m := by unfold m;positivity
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m*y ≤ d^2 := (le_div_iff₀ hy).mp (min_le_right _ _)
  have h3 : m^2 ≤ m := by nlinarith
  have h4 := Nat.ceil_lt_add_one hy.le
  have h5 : m*Real.sqrt ⌈y⌉₊ ≤ |d|+1 := by
    have h6 : (m*Real.sqrt ⌈y⌉₊)^2 ≤ (|d|+1)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h4.le (sq_nonneg m),
        mul_le_mul_of_nonneg_right h3 hy.le,h3,hm1,hm2,sq_abs d,abs_nonneg d]
    nlinarith [abs_nonneg d]
  have hp : 0 < (⌈y⌉₊:ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hy
  rw [← div_eq_mul_inv,← div_eq_mul_inv,le_div_iff₀ hq,le_div_iff₀ (by positivity)]
  change m / _ * q * _ ≤ _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul h5 hd hq.le (by positivity),sq_abs d,sq_nonneg (|d|-1),sq_nonneg d]
private lemma uMajor {a T y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hy' : y ≤ T) (hz' : z ≤ T) :
    (min 1 ((y-z)^2/min y z)+(if min (min (y-a) (T-y)) (min (z-a) (T-z)) ≤ 4*Real.sqrt T then 1 else 0))/
      (1+(y-z)^2) ≤ 4*(uW a T y+uW a T z)*(qDist y z:ℝ)⁻¹ := by
  classical
  have hd := qDistMem hy hz (hy'.trans (Nat.le_ceil T)) (hz'.trans (Nat.le_ceil T))
  let q : ℝ := qDist y z
  have hq : 0 < q := by unfold q;exact_mod_cast (show 0 < qDist y z from (mem_Icc.mp hd.1).1)
  have h1 := uPoint (lt_min hy hz) hq hd.2
  have h2 : (Real.sqrt ⌈min y z⌉₊)⁻¹ ≤ (Real.sqrt ⌈y⌉₊)⁻¹+(Real.sqrt ⌈z⌉₊)⁻¹ := by
    rcases le_total y z with h|h
    · rw [min_eq_left h];exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h];exact le_add_of_nonneg_left (by positivity)
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4)) (inv_nonneg.mpr hq.le))
  have h4 : 1/(1+(y-z)^2) ≤ 4*q⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hq]
    have hdq : q ≤ |y-z|+2 := hd.2
    nlinarith [hdq,sq_abs (y-z),sq_nonneg (|y-z|-1)]
  rw [add_div]
  unfold uW
  change _ + (if _ then (1:ℝ) else 0)/_ ≤ 4*(_+_)*q⁻¹
  have hi := inv_nonneg.mpr hq.le
  have he : (min (min (y-a) (T-y)) (min (z-a) (T-z)) ≤ 4*Real.sqrt T) ↔
      uEdge a T y ∨ uEdge a T z := min_le_iff
  simp only [he]
  by_cases h : uEdge a T y <;> by_cases h' : uEdge a T z <;>
    simp only [h,h',or_true,true_or,or_false,if_true,if_false,zero_div] <;> linarith


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Z05bV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∃ C : ℝ, 0 < C ∧ ∀ a T : ℝ, 2 ≤ T → 0 ≤ a → a < T →
 ∃ Γ : Finset ℝ, full (Set.Ioc a T) Γ ∧
 let b : ℝ → ℝ := fun y => min (y-a) (T-y)
 (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y*mult z:ℕ):ℝ)*
   (min 1 ((y-z)^2/min y z)+(if min (b y) (b z) ≤ 4*Real.sqrt T then 1 else 0))/
    (1+(y-z)^2)) ≤ C*(1+Real.sqrt T*Real.log (2+T)^3)) := by
  intro rh
  have Z : znZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C,hc,h⟩ := uLocal Z rh
  have hc0 : 0 < C := by linarith
  refine ⟨1280*C^2,by positivity,?_⟩
  intro a T ht ha hat
  obtain ⟨G,hg⟩ := uFull Z a T ha
  refine ⟨G,fun y => (hg y).trans ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2,h.2⟩⟩,?_⟩
  let L := Real.log (2+T)
  let K := C*L
  have hl : 1 ≤ L := uLog ht
  have hk : 0 ≤ K := mul_nonneg hc0.le (by linarith)
  have hub := h a T ht ha G hg
  have hp (y) (hy : y ∈ G) := ha.trans_lt ((hg y).mp hy).1
  have hu (y) (hy : y ∈ G) := ((hg y).mp hy).2.1
  let F (y z : ℝ) := 4*((znM y:ℝ)*uW a T y)*((znM z:ℝ)*(qDist y z:ℝ)⁻¹)
  have row : ∑ y ∈ G, ∑ z ∈ G, F y z ≤ 640*K^2*Real.sqrt T*L := by
    calc
      _ ≤ ∑ y ∈ G, 4*((znM y:ℝ)*uW a T y)*(8*K*L) := by
        refine sum_le_sum fun y hy => ?_
        unfold F
        rw [← mul_sum]
        have hw := uWnon a T y
        exact mul_le_mul_of_nonneg_left (uRow hub hk hp hu ht hl y hy) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum]
        have hw := uWeights hub hk hp hu ht (a:=a) (fun y hy => ((hg y).mp hy).1)
        have hl0 : 0 < L := by linarith
        have hh : ∑ y ∈ G,(znM y:ℝ)*uW a T y ≤ 20*K*Real.sqrt T := hw
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
          (by positivity : 0 ≤ 8*K*L)).trans_eq (by ring)
  calc
    _ ≤ ∑ y ∈ G, ∑ z ∈ G, (F y z+F z y) := by
      refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
      have hh := mul_le_mul_of_nonneg_left (uMajor (a:=a) (hp y hy) (hp z hz) (hu y hy) (hu z hz))
        (by positivity : 0 ≤ ((znM y*znM z:ℕ):ℝ))
      rw [← mul_div_assoc] at hh
      refine hh.trans_eq ?_
      have he : qDist z y = qDist y z := by unfold qDist;omega
      unfold F
      rw [he,Nat.cast_mul]
      ring
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun y z => F z y)]
      refine (add_le_add row row).trans ?_
      unfold K L
      linarith [sq_nonneg C]
