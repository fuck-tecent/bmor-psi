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

private lemma ynCap (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y)
    (hc : ((∑ y ∈ Γ, znM y:ℕ):ℝ) ≤ Real.sqrt N/4)
    (he : A+10 ≤ Real.sqrt N/4) : B ≤ Real.sqrt N := by
  have h := znDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2,fun hh => ⟨hy,hy',hh⟩⟩)
  have heq : znJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1,((hg y).mp hy).2.1⟩
  rw [znCnt,heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1,(ynMain ha hab hla).1,Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]


private def vOk (A : ℝ) (c : ℕ) (B : ℝ) : Prop :=
  ∃ S : Finset ℝ, (∀ y, y ∈ S ↔ y ∈ Set.Ioc A B ∧ 0 < znM y) ∧ B ∈ S ∧
    (∑ y ∈ S, znM y) ≤ c ∧ ∃ d, B < d ∧ 0 < znM d ∧
      (∀ y, B < y → y < d → znM y = 0) ∧ c < (∑ y ∈ S, znM y)+znM d

private lemma vOrd {A B C : ℝ} {c : ℕ} (hb : vOk A c B) (hc : vOk A c C) : C ≤ B := by
  by_contra! h
  obtain ⟨S,hs,hb,_,d,hd,hm,hg,ho⟩ := hb
  obtain ⟨T,ht,hc,hl,_⟩ := hc
  have ha := ((hs B).mp hb).1.1
  have he : d ≤ C := le_of_not_gt fun hh => ((ht C).mp hc).2.ne' (hg C h hh)
  have hi : insert d S ⊆ T := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact (ht _).mpr ⟨⟨ha.trans hd,he⟩,hm⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := (hs y).mp hy
    exact (ht _).mpr ⟨⟨h1,h2.trans h.le⟩,h3⟩
  have hh := (sum_le_sum_of_subset (f:=znM) hi).trans hl
  rw [sum_insert (show d ∉ S from fun hh => hd.not_ge ((hs d).mp hh).1.2),add_comm] at hh
  exact ho.not_ge hh

private lemma vCut {A N x : ℝ} {c : ℕ} (G : Finset ℝ)
    (hg : ∀ y, y ∈ G ↔ A < y ∧ y ≤ N ∧ 0 < znM y)
    (ht : c < ∑ y ∈ G, znM y) (hx : x ∈ G)
    (hl : (∑ y ∈ G.filter (· ≤ x), znM y) ≤ c) :
    ∃ B, vOk A c B ∧ x ≤ B := by
  let S (z : ℝ) := G.filter (· ≤ z)
  let H := G.filter (fun z => (∑ y ∈ S z, znM y) ≤ c)
  have hn : H.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hl⟩⟩
  let B := H.max' hn
  obtain ⟨hb,hm⟩ := mem_filter.mp (H.max'_mem hn)
  change (∑ y ∈ S B, znM y) ≤ c at hm
  have hb' := (hg B).mp hb
  let D := G.filter (B < ·)
  have hd : D.Nonempty := by
    by_contra h
    have he : S B = G := filter_eq_self.mpr fun y hy =>
      le_of_not_gt fun h' => h ⟨y,mem_filter.mpr ⟨hy,h'⟩⟩
    rw [he] at hm
    exact ht.not_ge hm
  let d := D.min' hd
  obtain ⟨hm',hbd⟩ := mem_filter.mp (D.min'_mem hd)
  have hd' := (hg d).mp hm'
  have gap (y : ℝ) (hy : y ∈ G) (h : B < y) : d ≤ y :=
    D.min'_le _ (mem_filter.mpr ⟨hy,h⟩)
  refine ⟨B,⟨S B,?_,mem_filter.mpr ⟨hb,le_rfl⟩,hm,d,hbd,hd'.2.2,?_,?_⟩,
    H.le_max' _ (mem_filter.mpr ⟨hx,hl⟩)⟩
  · intro y
    simp only [S,mem_filter,hg,Set.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩,fun h => ⟨⟨h.1.1,h.1.2.trans hb'.2.1,h.2⟩,h.1.2⟩⟩
  · intro y hy hy'
    by_contra h
    exact hy'.not_ge (gap y ((hg y).mpr ⟨hb'.1.trans hy,hy'.le.trans hd'.2.1,Nat.pos_of_ne_zero h⟩) hy)
  · have he : S d = insert d (S B) := by
      ext y
      simp only [S,mem_filter,mem_insert]
      constructor
      · rintro ⟨hy,h⟩
        rcases le_or_gt y B with h'|h'
        · exact Or.inr ⟨hy,h'⟩
        exact Or.inl (le_antisymm h (gap y hy h'))
      · rintro (rfl|⟨hy,h⟩)
        · exact ⟨hm',le_rfl⟩
        exact ⟨hy,h.trans (le_of_lt hbd)⟩
    have hh : c < ∑ y ∈ S d, znM y := lt_of_not_ge fun h =>
      hbd.not_ge (H.le_max' _ (mem_filter.mpr ⟨hm',h⟩))
    rw [he,sum_insert (show d ∉ S B from fun h => hbd.not_ge (mem_filter.mp h).2),add_comm] at hh
    exact hh

private lemma vFirst (t : ℕ → ℝ) (B : ℝ) (h : ∃ n, t n = B) :
    ∃ W, t W = B ∧ ∀ i < W, t i ≠ B := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hi => Nat.find_min h hi⟩
private lemma vWin {A B L : ℝ} (ha : 100 ≤ A) (hl : 2 ≤ L) (hb : A < B) :
    ∃ (W : ℕ) (t : ℕ → ℝ), 0 < W ∧ t 0 = A ∧ t W = B ∧
      ∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i+L^2*Real.sqrt (t i)) := by
  classical
  let t : ℕ → ℝ := Nat.rec A (fun _ x => min B (x+L^2*Real.sqrt x))
  have step (n : ℕ) : t (n+1) = min B (t n+L^2*Real.sqrt (t n)) := rfl
  have inc (n : ℕ) (h : A ≤ t n) : 1 ≤ L^2*Real.sqrt (t n) := by
    have hs : 1 ≤ Real.sqrt (t n) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hs
  have bounds (n : ℕ) : A ≤ t n ∧ t n ≤ B := by
    induction n with
    | zero => exact ⟨le_rfl,hb.le⟩
    | succ n ih =>
      rw [step]
      exact ⟨le_min hb.le (by linarith [inc n ih.1,ih.1]),min_le_left _ _⟩
  have ex : ∃ n, t n = B := by
    by_contra! h
    have grow (n : ℕ) : A+n ≤ t n := by
      induction n with
      | zero => simpa using (bounds 0).1
      | succ n ih =>
        have ht := lt_of_le_of_ne (bounds (n+1)).2 (h (n+1))
        rw [step] at ht ⊢
        rw [min_eq_right (lt_of_not_ge (fun hh => by rw [min_eq_left hh] at ht;exact lt_irrefl _ ht)).le]
        push_cast
        linarith [inc n (bounds n).1]
    obtain ⟨n,hn⟩ := exists_nat_gt B
    linarith [grow n,(bounds n).2]
  obtain ⟨W,hw,hmin⟩ := vFirst t B ex
  refine ⟨W,t,?_,rfl,hw,?_⟩
  · exact Nat.pos_of_ne_zero fun h => hb.ne (show t 0 = B by rw [← h];exact hw)
  intro i hi
  refine ⟨?_,step i⟩
  rw [step]
  exact lt_min (lt_of_le_of_ne (bounds i).2 (hmin i hi)) (by linarith [inc i (bounds i).1])

private lemma vCount (Z : znZ) (rh : RiemannHypothesis) (N : ℕ) (A : ℝ) (c : ℕ)
    (ha : 100 ≤ A) (hal : 12 ≤ Real.log A) (hL : 1000*Real.log N ≤ A)
    (hN : 8*A ≤ N) (hs : A^2 = Real.sqrt N)
    (hc : (c:ℝ) ≤ Real.sqrt N/4) (hc' : A^2/8 < (c:ℝ)+1) :
    ∃ B, vOk A c B ∧ A < B ∧ ∃ r : ℕ, r < N ∧ A ≤ (2:ℝ)^r ∧ (2:ℝ)^(r+1) ≤ B ∧
      ∃ y, y ∈ Set.Ioc ((2:ℝ)^r) ((2:ℝ)^(r+1)) ∧ 0 < znM y := by
  obtain ⟨S,hS,_⟩ := Z N (by linarith)
  let G := (S.image Complex.im).filter (fun y => A < y ∧ y ≤ N ∧ 0 < znM y)
  have hg (y : ℝ) : y ∈ G ↔ A < y ∧ y ≤ N ∧ 0 < znM y := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    let z := (1/2:ℂ)+(y:ℂ)*Complex.I
    have hi : z.im = y := by simp [z]
    have hr : z.re = 1/2 := by norm_num [z]
    refine mem_image.mpr ⟨z,(hS z).mpr ?_,hi⟩
    rw [hi,hr]
    exact ⟨by norm_num,by norm_num,by linarith [h.1],h.2.1,
      apply_eq_zero_of_analyticOrderNatAt_ne_zero h.2.2.ne'⟩
  have ht : c < ∑ y ∈ G, znM y := by
    by_contra! h
    have hh := ynCap Z rh G (by linarith : 10 ≤ A) hal (by linarith : A ≤ (N:ℝ)) hg
      ((Nat.cast_le.mpr h).trans hc) (by nlinarith)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  have bounds (a b : ℝ) (h : A ≤ a) (h' : a ≤ b) (hn : b ≤ N) :
      b-a-Real.log N-10 ≤ znCnt G a b ∧ znCnt G a b ≤ (b-a)*Real.log N+Real.log N+10 := by
    have hd := znDisc Z rh (by linarith : 3 ≤ a) h' G (fun y hy hy' =>
      (hg y).trans ⟨fun u => u.2.2,fun u => ⟨h.trans_lt hy,hy'.trans hn,u⟩⟩)
    have h1 := Real.log_le_log (by linarith) h
    have h2 := Real.log_le_log (by linarith) h'
    have h3 := Real.log_le_log (by linarith) hn
    have hm := ynMain (by linarith : 10 ≤ a) h' (by linarith)
    constructor
    · linarith [hm.1,(abs_le.mp hd).1]
    · linarith [hm.2,(abs_le.mp hd).2,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h')]
  have hit (a : ℝ) (h : A ≤ a) (h' : a ≤ 4*A) :
      ∃ y ∈ G, y ∈ Set.Ioc a (2*a) := by
    have hp : 0 < znCnt G a (2*a) := by
      linarith [(bounds a (2*a) h (by linarith) (by linarith)).1]
    obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y ∈ znJ G a (2*a), (znM y:ℝ)) ≠ 0 from hp.ne')
    exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by linarith : 1 ≤ A) (by norm_num : (1:ℝ)<2)
  have hk2 : (2:ℝ)^(k+1) ≤ 2*A := by rw [pow_succ];linarith
  obtain ⟨y,hy,hy'⟩ := hit _ hk'.le (by linarith)
  obtain ⟨x,hx,hx1,hx2⟩ := hit (4*A) (by linarith) le_rfl
  have hl : (∑ z ∈ G.filter (· ≤ x), znM z) ≤ c := by
    have he : znJ G A x = G.filter (· ≤ x) := by
      ext z
      simp only [znJ,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,((hg _).mp h.1).1,h.2⟩⟩
    have h := (bounds A x le_rfl (by linarith) (by linarith)).2
    rw [znCnt,he] at h
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_sum]
    have hn := Real.log_nonneg (by linarith : (1:ℝ) ≤ N)
    nlinarith only [h,hc',mul_le_mul_of_nonneg_right hx2 hn,
      mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ A),hL,ha,mul_self_le_mul_self (by norm_num) ha]
  obtain ⟨B,hb,hxb⟩ := vCut G hg ht hx hl
  refine ⟨B,hb,by linarith,k+1,?_,hk'.le,?_,y,?_,((hg _).mp hy).2.2⟩
  · have hh : ((k+1:ℕ):ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast Nat.lt_two_pow_self
    exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith)
  · rw [pow_succ];linarith
  · rw [pow_succ _ (k+1),mul_comm];exact hy'


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN1V2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt ((N:ℝ)/2*(1-(N:ℝ)^(-1/10:ℝ)))/4⌋₊
let ok : ℝ → Prop := fun B => ∃ Γ : Finset ℝ, full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧
 let m := ∑ y ∈ Γ, mult y
 m ≤ cap ∧ ∃ d : ℝ, B < d ∧ 0 < mult d ∧
 (∀ y : ℝ, B < y → y < d → mult y = 0) ∧ cap < m+mult d
(∃! B : ℝ, ok B) ∧ ∀ B : ℝ, ok B →
(∃ (W : ℕ) (t : ℕ → ℝ), 0 < W ∧ t 0 = A ∧ t W = B ∧
 ∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i+Real.log N^2*Real.sqrt (t i))) ∧
(∃ r : ℕ, r < N ∧ A ≤ (2:ℝ)^r ∧ (2:ℝ)^(r+1) ≤ B ∧
 ∃ y : ℝ, y ∈ Set.Ioc ((2:ℝ)^r) ((2:ℝ)^(r+1)) ∧ 0 < mult y)) := by
  intro rh
  have Z : znZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/4)).bound
    (by norm_num : (0:ℝ) < 1/1000)
  obtain ⟨N₀,h⟩ := eventually_atTop.1 ((eventually_ge_atTop 100).and
    ((hA.eventually_ge_atTop 100).and ((hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12)).and
    ((hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2)).and
    ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and (hn.eventually hs))))))
  refine ⟨N₀,(h N₀ le_rfl).1,?_⟩
  intro N hN
  obtain ⟨hn',ha,hal,hl,he,ho⟩ := h N hN
  let A := (N:ℝ)^(1/4:ℝ)
  let η := (N:ℝ)^(-1/10:ℝ)
  let X := (N:ℝ)/2*(1-η)
  let c := ⌊Real.sqrt X/4⌋₊
  change 100 ≤ A at ha
  change 12 ≤ Real.log A at hal
  change 2 ≤ Real.log N at hl
  have hp : (0:ℝ) < N := by positivity
  have heta : η ≤ 1/2 := by unfold η;rw [neg_div];exact le_of_lt he
  have hη : 0 < η := by unfold η;positivity
  have hx : (N:ℝ)/4 ≤ X := by unfold X;nlinarith
  have hx' : X ≤ N := by unfold X;nlinarith
  have hsq : A^2 = Real.sqrt N := by
    unfold A
    rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
    norm_num
  have hs' := Real.sq_sqrt hp.le
  have hn8 : 8*A ≤ N := by
    have h1 : 8*A ≤ Real.sqrt N := by nlinarith
    nlinarith
  have hc : (c:ℝ) ≤ Real.sqrt N/4 :=
    (Nat.floor_le (by positivity : 0 ≤ Real.sqrt X/4)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hx') (by norm_num))
  have hc' : A^2/8 < (c:ℝ)+1 := by
    have hh : Real.sqrt N/2 ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by linarith)).mpr (by linarith)
    have hf : Real.sqrt X/4 < (c:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hL : 1000*Real.log N ≤ A := by
    change ‖Real.log (N:ℝ) ^ (1:ℝ)‖ ≤ 1/1000 * ‖A‖ at ho
    rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith),
      abs_of_pos (by linarith)] at ho
    linarith
  obtain ⟨B,hb,hab,hr⟩ := vCount Z rh N A c ha hal hL hn8 hsq hc hc'
  have uniq (b : ℝ) (h : vOk A c b) : b = B := le_antisymm (vOrd hb h) (vOrd h hb)
  refine ⟨⟨B,hb,uniq⟩,?_⟩
  intro b h
  obtain rfl := uniq b h
  exact ⟨vWin ha hl hab,hr⟩
