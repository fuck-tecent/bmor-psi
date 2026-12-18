import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part029

section
open Finset

open Filter
open scoped Classical BigOperators

noncomputable def SqAnRowH (t K : ℕ) : ℝ := ((K:ℝ)+3)*Real.log t
noncomputable def SqAnRowTilt (t : ℕ) (α : ℝ) : ℝ := α/60*Real.log t
noncomputable def SqAnLossConstant (α : ℝ) (K : ℕ) : ℝ :=
  60*(6*((K:ℝ)+3)+2)/α
noncomputable def SqAnPeelDepth (α : ℝ) (K : ℕ) : ℕ := ⌈40*((K:ℝ)+2)/α⌉₊
noncomputable def SqAnComparisonSize (Δ : ℝ) : ℕ := ⌈2*Δ⌉₊
noncomputable def SqAnMomentIndex (t K : ℕ) : ℕ := ⌈3*SqAnRowH t K⌉₊

structure SqAnBlockScale (t K : ℕ) (α : ℝ) : Prop where
  large : 3 ≤ t
  log : 1 ≤ Real.log t
  thick : 100*SqAnRowH t K ≤ (t:ℝ)^(α/20)
  tilt : 3 ≤ (t:ℝ)^(α/60)
  shrink : 8*(SqAnLossConstant α K+1)*(t:ℝ)^(α/40) ≤ (t:ℝ)^(α/20)
  loss : 2*(t:ℝ)^(α/15) ≤ (t:ℝ)^(α/10)

variable {α Δ : ℝ} {t K : ℕ}

theorem SqAnBlockScale_eventually (hα : 0 < α) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqAnBlockScale t K α := by
  filter_upwards [eventually_ge_atTop (3:ℕ),SqMdLog_eventually 1,
    SqMdPolylog (by linarith : 0 < α/20) (100*((K:ℝ)+3)) 1,
    SqMdPower_eventually (by linarith : 0 < α/60) 3,
    SqMdPower_const (by linarith : α/40 < α/20) (8*(SqAnLossConstant α K+1)),
    SqMdPower_const (by linarith : α/15 < α/10) 2] with t ht hl hq ha hs he
  exact ⟨ht,hl,by rw [SqAnRowH,← mul_assoc];simpa using hq,ha,hs,he⟩

theorem SqAnBlockScale_h (hs : SqAnBlockScale t K α) : 1 ≤ SqAnRowH t K := by
  unfold SqAnRowH
  exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) K]) hs.log

theorem SqAnBlockScale_large (hs : SqAnBlockScale t K α) : 1 < (t:ℝ) :=
  by exact_mod_cast (show 1 < t by have := hs.large; omega)

theorem SqAnBlockScale_degree (hs : SqAnBlockScale t K α)
    (hΔ : (t:ℝ)^(α/20) ≤ 2*Δ) :
    50*SqAnRowH t K ≤ Δ ∧ 1 ≤ Δ := by
  constructor <;> linarith [hs.thick,SqAnBlockScale_h hs]

theorem SqAnBlockScale_size (hs : SqAnBlockScale t K α)
    (hΔ : (t:ℝ)^(α/20) ≤ 2*Δ) :
    0 < SqAnComparisonSize Δ ∧ 2*Δ ≤ SqAnComparisonSize Δ ∧
    (SqAnComparisonSize Δ:ℝ) ≤ 3*Δ ∧ 2*SqAnMomentIndex t K ≤ SqAnComparisonSize Δ ∧
    5*SqAnRowH t K ≤ 2*(SqAnMomentIndex t K:ℝ) := by
  obtain ⟨hd,h₁⟩ := SqAnBlockScale_degree hs hΔ
  have hh := SqAnBlockScale_h hs
  have h₂ : (SqAnComparisonSize Δ:ℝ) < 2*Δ+1 := Nat.ceil_lt_add_one (by linarith)
  have h₃ : (SqAnMomentIndex t K:ℝ) < 3*SqAnRowH t K+1 := Nat.ceil_lt_add_one (by linarith)
  have h₄ : 2*Δ ≤ SqAnComparisonSize Δ := Nat.le_ceil _
  have h₅ : 3*SqAnRowH t K ≤ SqAnMomentIndex t K := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (by linarith),h₄,by linarith,?_,by linarith⟩
  exact_mod_cast (show 2*(SqAnMomentIndex t K:ℝ) ≤ SqAnComparisonSize Δ by linarith)

theorem SqAnBlockScale_tilt (hs : SqAnBlockScale t K α) (hα : 0 < α) :
    3 ≤ Real.exp (SqAnRowTilt t α) ∧ 0 ≤ SqAnRowTilt t α ∧
    2 + 6*SqAnRowH t K ≤ SqAnRowTilt t α*SqAnLossConstant α K := by
  have ht := zero_lt_one.trans (SqAnBlockScale_large hs)
  have hl := hs.log
  have he : Real.exp (SqAnRowTilt t α) = (t:ℝ)^(α/60) := by
    rw [SqAnRowTilt,mul_comm,← Real.rpow_def_of_pos ht]
  refine ⟨he.ge.trans' hs.tilt,?_,?_⟩
  · exact mul_nonneg (by positivity) (by linarith)
  unfold SqAnRowTilt SqAnLossConstant SqAnRowH
  field_simp
  nlinarith


end


section
open Finset

open scoped Classical BigOperators

variable {α Δ δ : ℝ} {t K d Z : ℕ}

theorem SqAnBlockScale_tail (hs : SqAnBlockScale t K α) (hd : d ≤ t^K) :
    ((2*d:ℕ):ℝ) ≤ Real.exp (SqAnRowH t K) ∧
    6 * Real.exp (-(4 * SqAnRowH t K)) ≤ 1/(1000*(t:ℝ)^K) := by
  have ht := SqAnBlockScale_large hs
  have h₃ : (3:ℝ) ≤ t := by exact_mod_cast hs.large
  have hp := zero_lt_one.trans ht
  have hh : Real.exp (SqAnRowH t K) = (t:ℝ)^K * (t:ℝ)^3 := by
    rw [SqAnRowH,add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
    congr 1
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
  constructor
  · rw [hh,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul (by exact_mod_cast hd) (le_trans (by norm_num : (2:ℝ) ≤ 3^3) (pow_le_pow_left₀ (by norm_num) h₃ 3)) (by norm_num) (by positivity)
  rw [Real.exp_neg,← div_eq_mul_inv,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,hh,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_pow]
  have h₁ : (t:ℝ)^K ≤ ((t:ℝ)^K)^4 :=
    le_self_pow₀ (one_le_pow₀ ht.le) (by decide)
  have h₂ : (6000:ℝ) ≤ ((t:ℝ)^3)^4 :=
    le_trans (by norm_num : (6000:ℝ) ≤ ((3:ℝ)^3)^4)
      (pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h₃ _) _)
  convert mul_le_mul h₁ h₂ (by norm_num) (by positivity) using 1
  ring

theorem SqAnBlockScale_sparse (hs : SqAnBlockScale t K α) (hα : 0 < α)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hΔ : d*δ ≤ 2*(t:ℝ)^(α/20))
    (hz : Z*(t:ℝ)^(α/5) ≤ d) :
    Z ≤ d ∧ Z*δ*Real.exp (SqAnRowTilt t α) ≤ 1 ∧
      (d:ℝ)*Z*(δ*Real.exp (SqAnRowTilt t α))^2 ≤ 1 := by
  have ht := SqAnBlockScale_large hs
  have hp := zero_lt_one.trans ht
  have hw : (d:ℝ)*δ*Real.exp (SqAnRowTilt t α) ≤ (t:ℝ)^(α/10) := by
    refine (mul_le_mul_of_nonneg_right hΔ (Real.exp_pos _).le).trans (le_trans ?_ hs.loss)
    rw [SqAnRowTilt,mul_comm (α/60),← Real.rpow_def_of_pos hp,mul_assoc,
      ← Real.rpow_add hp,show α/20+α/60 = α/15 by ring]
  have h₀ : (1:ℝ) ≤ (t:ℝ)^(α/5) := Real.one_le_rpow ht.le (by positivity)
  have h₁ : ((d:ℝ)*δ*Real.exp (SqAnRowTilt t α))^2 ≤ (t:ℝ)^(α/5) := by
    refine (pow_le_pow_left₀ (by positivity) hw _).trans ?_
    rw [← Real.rpow_mul_natCast hp.le,show α/10*((2:ℕ):ℝ)=α/5 by norm_num;ring]
  have h₂ := hw.trans (Real.rpow_le_rpow_of_exponent_le ht.le (show α/10 ≤ α/5 by linarith))
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg Z) h₀).trans hz
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
    rw [mul_one]
    convert (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg Z)).trans hz using 1
    ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  rw [mul_one]
  convert (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg Z)).trans hz using 1
  ring

theorem SqAnBlockScale_peel (hs : SqAnBlockScale t K α) (hα : 0 < α)
    (hΔ : (t:ℝ)^(α/20) ≤ 2*Δ) (hz : Z ≤ t^K) :
    (4*(SqAnLossConstant α K+1)/Δ)^SqAnPeelDepth α K * Z < (1:ℝ) := by
  have ht := SqAnBlockScale_large hs
  have hp := zero_lt_one.trans ht
  have hd : 0 < Δ := by linarith [(SqAnBlockScale_degree hs hΔ).2]
  have hc : 0 < SqAnLossConstant α K := by unfold SqAnLossConstant; positivity
  have hβ : 4*(SqAnLossConstant α K+1)/Δ * (t:ℝ)^(α/40) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith [hs.shrink]
  have hr : 40*((K:ℝ)+2) ≤ (SqAnPeelDepth α K:ℝ)*α :=
    (div_le_iff₀ hα).mp (Nat.le_ceil _)
  have hw : (Z:ℝ) < ((t:ℝ)^(α/40))^(SqAnPeelDepth α K) := by
    refine lt_of_le_of_lt (by exact_mod_cast hz : (Z:ℝ) ≤ (t:ℝ)^K) ?_
    rw [← Real.rpow_natCast t K,← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_lt_rpow_of_exponent_lt ht (by linarith)
  refine (mul_lt_mul_of_pos_left hw (by positivity)).trans_le ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hβ

end


section
open Finset

open scoped Classical BigOperators

variable {ι κ I J : Type*} [Fintype ι] [Fintype I] {A : κ → ι → ℤ}
    {B : J → I → ℤ} {Z Z₁ Z₂ : ℕ} {C C₁ C₂ : ℝ}


def SqAnMixed (A : κ → ι → ℤ) (B : J → I → ℤ) : κ ⊕ J → ι ⊕ I → ℤ :=
  Sum.elim (fun j => Sum.elim (A j) (fun _ => 0))
    (fun j => Sum.elim (fun _ => 0) (B j))

theorem SqAnMixed_left {G : Type*} [AddCommGroup G]
    (A : κ → ι → ℤ) (B : J → I → ℤ) (a : ι ⊕ I → G) (j : κ) :
    SqAnDot (SqAnMixed A B (.inl j)) a = SqAnDot (A j) (a ∘ Sum.inl) := by
  simp [SqAnDot,SqAnMixed,Fintype.sum_sum_type]

theorem SqAnMixed_right {G : Type*} [AddCommGroup G]
    (A : κ → ι → ℤ) (B : J → I → ℤ) (a : ι ⊕ I → G) (j : J) :
    SqAnDot (SqAnMixed A B (.inr j)) a = SqAnDot (B j) (a ∘ Sum.inr) := by
  simp [SqAnDot,SqAnMixed,Fintype.sum_sum_type]

theorem SqAnRobust_mono (h : SqAnRobust A Z₁ C₁) (hz : Z ≤ Z₁) (hc : C₁ ≤ C) :
    SqAnRobust A Z C := by
  intro a ha S hs
  exact (h a ha S (hs.trans hz)).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))

theorem SqAnMixed_compl [DecidableEq (ι ⊕ I)] (a : ι ⊕ I → ℝ) (S : Finset (ι ⊕ I)) :
    ∑ i ∈ Sᶜ, a i = (∑ i ∈ S.toLeftᶜ, a (.inl i)) +
      ∑ i ∈ S.toRightᶜ, a (.inr i) := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  have hl : (Sᶜ).toLeft = S.toLeftᶜ := by ext; simp
  have hr : (Sᶜ).toRight = S.toRightᶜ := by ext; simp
  rw [hl,hr]

theorem SqAnMixed_robust (hA : SqAnRobust A Z₁ C₁) (hB : SqAnRobust B Z₂ C₂)
    (hz₁ : Z ≤ Z₁) (hz₂ : Z ≤ Z₂) (hc₁ : C₁ ≤ C) (hc₂ : C₂ ≤ C) :
    SqAnRobust (SqAnMixed A B) Z C := by
  intro a ha S hs
  have hl := SqAnRobust_mono hA hz₁ hc₁ (a ∘ Sum.inl)
    (fun j => (SqAnMixed_left A B a j).symm.trans (ha (.inl j))) S.toLeft
    (card_toLeft_le.trans hs)
  have hr := SqAnRobust_mono hB hz₂ hc₂ (a ∘ Sum.inr)
    (fun j => (SqAnMixed_right A B a j).symm.trans (ha (.inr j))) S.toRight
    (card_toRight_le.trans hs)
  rw [SqAnMass,Fintype.sum_sum_type,sum_sum_eq_sum_toLeft_add_sum_toRight,mul_add]
  apply add_le_add
  · refine hl.trans (le_of_eq ?_)
    congr 2
    ext i
    simp
  · refine hr.trans (le_of_eq ?_)
    congr 2
    ext i
    simp

theorem SqAnMixed_op [Fintype κ] [Fintype J] (hA : SqAnOperator A C₁)
    (hB : SqAnOperator B C₂) (hc₁ : C₁ ≤ C) (hc₂ : C₂ ≤ C) :
    SqAnOperator (SqAnMixed A B) C := by
  intro x
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  simp_rw [SqAnMixed_left,SqAnMixed_right]
  exact add_le_add (SqAnOperator_mono hA hc₁ (x ∘ Sum.inl))
    (SqAnOperator_mono hB hc₂ (x ∘ Sum.inr))

theorem SqAnMixed_integral {r : ι ⊕ I → ℝ} {a : κ → ℤ} {b : J → ℤ}
    (hA : ∀ j, SqAnDot (A j) (r ∘ Sum.inl) = (a j:ℝ))
    (hB : ∀ j, SqAnDot (B j) (r ∘ Sum.inr) = (b j:ℝ)) :
    ∀ j, SqAnDot (SqAnMixed A B j) r = ((Sum.elim a b j:ℤ):ℝ) := by
  rintro (j|j)
  · exact (SqAnMixed_left _ _ _ _).trans (hA j)
  exact (SqAnMixed_right _ _ _ _).trans (hB j)


end


section
open Finset

open Filter
open scoped Classical BigOperators

theorem SqAnBlock_mono {I J : Type*} [Fintype I] [Fintype J] {f : I ↪ J} {Y : ℤ}
    {A : I → J → ℤ} {Z r : ℕ} {U V Δ : ℝ} (hb : SqAnBlock f Y A Z U Δ r)
    (hu : 0 ≤ U) (hv : U ≤ V) (hd : 0 ≤ Δ) : SqAnBlock f Y A Z V Δ r := by
  have hc : SqAnShiftCost Y U ≤ SqAnShiftCost Y V := by unfold SqAnShiftCost; linarith
  refine ⟨SqAnOperator_mono hb.1 hv,SqAnOperator_mono hb.2.1 hc,
    SqAnRobust_mono hb.2.2 le_rfl ?_⟩
  apply pow_le_pow_left₀
  · unfold SqAnShiftCost
    positivity
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hc (by positivity))



def SqAnBlockAt (t K : ℕ) (α : ℝ) : Prop :=
  ∀ (I J Ω : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype Ω] [Nonempty Ω]
    (ξ : Ω → ℤ) (δ : ℝ), SqMdSparse ξ δ →
    Fintype.card J ≤ 2*Fintype.card I → Fintype.card I ≤ t^K →
    (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ) →
    Fintype.card I*δ ≤ 2*(t:ℝ)^(α/20) →
    ∀ Z : ℕ, Z*(t:ℝ)^(α/5) ≤ Fintype.card I →
    SqAnProb (fun w : I → J → Ω => ¬ ∀ (f : I ↪ J) (Y : ℤ),
      SqAnBlock f Y (SqAnSparseMatrix ξ w) Z (3000000*(Fintype.card I*δ))
        (Fintype.card I*δ) (SqAnPeelDepth α K)) ≤ 1/(1000*(t:ℝ)^K)

theorem SqAnBlockAt_of_scale {α : ℝ} {K t : ℕ} (hα : 0 < α)
    (hs : SqAnBlockScale t K α) : SqAnBlockAt t K α := by
  intro I J Ω _ _ _ _ _ _ _ ξ δ hξ hi hd h₁ h₂ Z hz
  obtain ⟨hΔ,hΔ'⟩ := SqAnBlockScale_degree hs h₁
  obtain ⟨hm,hc,hc',hl,hl'⟩ := SqAnBlockScale_size hs h₁
  obtain ⟨ha,ha',hk⟩ := SqAnBlockScale_tilt hs hα
  obtain ⟨hN,hp⟩ := SqAnBlockScale_tail hs hd
  obtain ⟨hZ,hz₁,hz₂⟩ := SqAnBlockScale_sparse hs hα Fintype.card_pos hξ.1 h₂ hz
  have hr := SqAnBlockScale_peel hs hα h₁ (hZ.trans hd)
  have he := SqAnBlock_probability hξ rfl hΔ ha ha'
    (zero_lt_one.trans_le (SqAnBlockScale_h hs)) hN hk
    (by unfold SqAnLossConstant; positivity) hz₁ hz₂ (by omega) hi (by omega)
    hm (by rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]; exact hc) hl hl' hr
  refine le_trans ?_ (he.trans hp)
  apply SqAnProb_mono
  intro w hbad hb
  apply hbad
  intro f Y
  refine SqAnBlock_mono (hb f Y) (SqAnSparseCost_pos hm).le ?_ (by linarith)
  rw [SqAnSparseCost_eq]
  have hv : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  linarith

theorem SqAnBlockEventually {α : ℝ} (hα : 0 < α) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqAnBlockAt t K α := by
  filter_upwards [SqAnBlockScale_eventually hα K] with t hs
  exact SqAnBlockAt_of_scale hα hs

end


section
open Finset

open Matrix
open scoped Classical BigOperators

variable {ι κ : Type*} [Fintype κ] {A : κ → ι → ℤ}
    {U : ℝ} {Y : ℤ}

noncomputable def SqAnRowCombination (A : κ → ι → ℤ) (y : κ → ℝ) (i : ι) : ℝ :=
  SqAnDot (fun j => A j i) y

theorem SqAnShift_combination (f : κ ↪ ι) (Y : ℤ) (A : κ → ι → ℤ)
    (y : κ → ℝ) (j : κ) :
    SqAnRowCombination (SqAnShift f Y A) y (f j) =
      (Y:ℝ)*y j + SqAnRowCombination A y (f j) := by
  simp [SqAnRowCombination,SqAnDot_apply,SqAnShift,SqAnDiagonal,add_mul,sum_add_distrib,ite_mul]

variable [Fintype ι]

theorem SqAnShift_lower (ho : SqAnOperator A U) (hu : 0 ≤ U) (f : κ ↪ ι) (Y : ℤ)
    (y : κ → ℝ) :
    ((Y:ℝ)^2/2-U)*SqPrSq y ≤ SqPrSq (SqAnRowCombination (SqAnShift f Y A) y ∘ f) := by
  let v := SqAnRowCombination A y
  have hv : SqPrSq (v ∘ f) ≤ U * SqPrSq y :=
    (SqAnDiagonal_sum f (fun i => (v i)^2) (fun _ => sq_nonneg _)).trans
      (SqAnOperator_transpose ho hu y)
  have he (j : κ) : (Y:ℝ)^2/2 * (y j)^2 ≤
      ((SqAnRowCombination (SqAnShift f Y A) y ∘ f) j)^2 + ((v ∘ f) j)^2 := by
    rw [Function.comp_apply,SqAnShift_combination,Function.comp_apply]
    change _ ≤ ((Y:ℝ)*y j + v (f j))^2 + _
    nlinarith [sq_nonneg ((Y:ℝ)*y j + 2*v (f j))]
  have hh := sum_le_sum (s:=univ) (fun j _ => he j)
  rw [← mul_sum,sum_add_distrib] at hh
  simp only [SqPrSq] at hv ⊢
  linarith

theorem SqAnShift_full (ho : SqAnOperator A U) (hu : 0 ≤ U)
    (hy : 2*U < (Y:ℝ)^2) (f : κ ↪ ι) :
    Function.Injective (fun y => SqAnRowCombination (SqAnShift f Y A) y ∘ f) := by
  intro x y he
  have hh := SqAnShift_lower ho hu f Y (x-y)
  have hz : SqAnRowCombination (SqAnShift f Y A) (x-y) ∘ f = 0 := by
    ext j
    rw [Function.comp_apply,SqAnRowCombination,SqAnDot_sub]
    exact sub_eq_zero.mpr (congrFun he j)
  rw [hz,show SqPrSq (0:κ → ℝ) = 0 by simp [SqPrSq]] at hh
  have hq : SqPrSq (x-y) ≤ 0 := nonpos_of_mul_nonpos_right hh (by linarith)
  funext j
  have hl := (SqPrSq_coord (x-y) j).trans hq
  rw [Pi.sub_apply] at hl
  nlinarith

noncomputable def SqAnRightBlock (f : κ ↪ ι) (R : κ → ι → ℤ) : Matrix κ κ ℤ :=
  Matrix.of fun j l => R j (f l)

theorem SqAnShift_det [DecidableEq κ] (ho : SqAnOperator A U) (hu : 0 ≤ U)
    (hy : 2*U < (Y:ℝ)^2) (f : κ ↪ ι) :
    (SqAnRightBlock f (SqAnShift f Y A)).det ≠ 0 := by
  let R := SqAnRightBlock f (SqAnShift f Y A)
  let M := (Int.castRingHom ℝ).mapMatrix R
  have h : Function.Injective (Mᵀ).mulVec := by
    have he (x : κ → ℝ) : (Mᵀ).mulVec x = SqAnRowCombination (SqAnShift f Y A) x ∘ f := by
      ext l
      rw [Function.comp_apply,SqAnRowCombination,SqAnDot_apply]
      rfl
    intro x y hx
    apply SqAnShift_full ho hu hy f
    exact (he x).symm.trans (hx.trans (he y))
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h)
  rw [Matrix.det_transpose] at hu'
  have he : (Int.castRingHom ℝ) R.det = M.det := RingHom.map_det _ R
  intro hz
  change R.det = 0 at hz
  rw [hz,map_zero] at he
  exact hu'.ne_zero he.symm

theorem SqAnShift_limit (ho : SqAnOperator A U) (hu : 0 ≤ U)
    (hy : 202*U ≤ (Y:ℝ)^2) (f : κ ↪ ι) (x : ι → ℝ) (hx : ∀ j, x (f j) = 0)
    (y : κ → ℝ) :
    SqPrSq x ≤ 5/4 * SqPrSq (x + SqAnRowCombination (SqAnShift f Y A) y) := by
  let v := SqAnRowCombination A y
  let z := SqAnRowCombination (SqAnShift f Y A) y
  have hv : SqPrSq v ≤ U*SqPrSq y := SqAnOperator_transpose ho hu y
  have hl : 100*U*SqPrSq y ≤ SqPrSq (x+z) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 100*U ≤ (Y:ℝ)^2/2-U)
      (SqPrSq_nonneg _)) ((SqAnShift_lower ho hu f Y y).trans ?_)
    have he : z ∘ f = (x+z) ∘ f := by ext j; simp [hx]
    change SqPrSq (z ∘ f) ≤ _
    rw [he]
    exact SqAnDiagonal_sum f (fun i => ((x+z) i)^2) (fun _ => sq_nonneg _)
  have hb (i : ι) : 10*(x i)^2 ≤ 11*((x+z) i)^2 + 110*(v i)^2 := by
    by_cases h : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := h
      rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    have he : z i = v i := by
      have hh (j : κ) : f j ≠ i := fun e => h ⟨j,e⟩
      simp [z,v,SqAnRowCombination,SqAnShift,SqAnDiagonal,hh]
    rw [Pi.add_apply,he]
    nlinarith [sq_nonneg (x i + 11*v i)]
  have he := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at he
  change SqPrSq x ≤ 5/4 * SqPrSq (x+z)
  have hq := SqPrSq_nonneg (x+z)
  simp only [SqPrSq] at hv hl hq ⊢
  linarith


end


section
open Finset

open scoped Classical BigOperators

noncomputable def SqAnFixedShift (Δ : ℝ) : ℤ := ↑⌈30000 * Real.sqrt Δ⌉₊
noncomputable def SqAnFixedDeletion (α : ℝ) (K : ℕ) : ℝ :=
  (1 + 4*10^10)^SqAnPeelDepth α K

theorem SqAnFixedDeletion_ge (α : ℝ) (K : ℕ) : 1 ≤ SqAnFixedDeletion α K :=
  one_le_pow₀ (by norm_num)

theorem SqAnFixedShift_cost {Δ : ℝ} (hd : 1 ≤ Δ) :
    202*(3000000*Δ) ≤ (SqAnFixedShift Δ:ℝ)^2 ∧
    SqAnShiftCost (SqAnFixedShift Δ) (3000000*Δ) ≤ 10^10*Δ := by
  have hp := zero_lt_one.trans_le hd
  have hl : 30000*Real.sqrt Δ ≤ (SqAnFixedShift Δ:ℝ) := by
    rw [SqAnFixedShift,Int.cast_natCast]
    exact Nat.le_ceil _
  have hu : (SqAnFixedShift Δ:ℝ) ≤ 30001*Real.sqrt Δ := by
    rw [SqAnFixedShift,Int.cast_natCast]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [Real.one_le_sqrt.mpr hd])
  have hl' := pow_le_pow_left₀ (by positivity) hl 2
  have hu' := pow_le_pow_left₀ ((by positivity : 0 ≤ 30000*Real.sqrt Δ).trans hl) hu 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hl' hu'
  unfold SqAnShiftCost
  constructor <;> linarith

variable {α Δ : ℝ} {K Z : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

structure SqAnChosen (f : I ↪ J) (R : I → J → ℤ) (Z : ℕ) (Δ α : ℝ) (K : ℕ) : Prop where
  op : SqAnOperator R (10^10*Δ)
  robust : SqAnRobust R Z (SqAnFixedDeletion α K)
  det : (SqAnRightBlock f R).det ≠ 0
  limit : ∀ x : J → ℝ, (∀ j, x (f j) = 0) → ∀ y : I → ℝ,
    SqPrSq x ≤ 5/4 * SqPrSq (x + SqAnRowCombination R y)

theorem SqAnChosen_of_block {A : I → J → ℤ} {f : I ↪ J} (hd : 1 ≤ Δ)
    (hb : SqAnBlock f (SqAnFixedShift Δ) A Z (3000000*Δ) Δ (SqAnPeelDepth α K)) :
    SqAnChosen f (SqAnShift f (SqAnFixedShift Δ) A) Z Δ α K := by
  obtain ⟨hl,hu⟩ := SqAnFixedShift_cost hd
  have hp := zero_lt_one.trans_le hd
  refine ⟨SqAnOperator_mono hb.2.1 hu,SqAnRobust_mono hb.2.2 le_rfl ?_,
    SqAnShift_det hb.1 (by positivity) (by linarith) f,
    SqAnShift_limit hb.1 (by positivity) hl f⟩
  apply pow_le_pow_left₀
  · unfold SqAnShiftCost
    positivity
  exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (by linarith))

omit [DecidableEq I] in
theorem SqAnChosen_lengths [DecidableEq I] {f : I ↪ J} {R : I → J → ℤ}
    (hc : SqAnChosen f R Z Δ α K) (hd : 0 ≤ Δ) :
    SqAnRealRobust R Z (SqAnFixedDeletion α K) ∧
      ∀ i, SqAnLength (R i) ≤ 10^10*Δ :=
  ⟨SqAnRobust_real hc.robust,SqAnOperator_length hc.op (by positivity)⟩

end


section
open Finset

open scoped Classical BigOperators

variable {α Δ δ : ℝ} {K t Z : ℕ} {I B Ω : Type}

def SqAnRight (I B : Type) : I ↪ B ⊕ I := ⟨Sum.inr,Sum.inr_injective⟩

noncomputable def SqAnRowShift (I B : Type) (Δ : ℝ) : I → B ⊕ I → ℤ :=
  SqAnDiagonal (SqAnRight I B) (SqAnFixedShift Δ)


theorem SqAnRight_eq (ξ : Ω → ℤ) (w : I → B ⊕ I → Ω) :
    SqAnShift (SqAnRight I B) (SqAnFixedShift Δ) (SqAnSparseMatrix ξ w) =
      SqMdRows ξ (SqAnRowShift I B Δ) w := rfl

theorem SqAnRight_restrict (ξ : Ω → ℤ) (X : I → B ⊕ I → ℤ) (w : I → B ⊕ I → Ω) :
    SqAnRightBlock (SqAnRight I B) (SqMdRows ξ X w) =
      Matrix.of (SqMdRows ξ (fun i j => X i (.inr j)) (fun i j => w i (.inr j))) := rfl

theorem SqAnRight_block (R : I → B ⊕ I → ℤ) :
    SqAnRightBlock (SqAnRight I B) R = SqMdRight R := rfl

variable [Fintype I] [Nonempty I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype Ω] [Nonempty Ω] {ξ : Ω → ℤ}

theorem SqAnRight_probability (hs : SqAnBlockAt t K α) (hξ : SqMdSparse ξ δ)
    (hb : Fintype.card B ≤ Fintype.card I) (hi : Fintype.card I ≤ t^K)
    (h₁ : (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ))
    (h₂ : Fintype.card I*δ ≤ 2*(t:ℝ)^(α/20))
    (hd : 1 ≤ Fintype.card I*δ)
    (hz : Z*(t:ℝ)^(α/5) ≤ Fintype.card I) :
    SqAnProb (fun w : I → B ⊕ I → Ω =>
      ¬ SqAnChosen (SqAnRight I B) (SqMdRows ξ (SqAnRowShift I B (Fintype.card I*δ)) w)
        Z (Fintype.card I*δ) α K) ≤ 1/(1000*(t:ℝ)^K) := by
  refine le_trans ?_ (hs I (B ⊕ I) Ω ξ δ hξ ?_ hi h₁ h₂ Z hz)
  · apply SqAnProb_mono
    intro w hbad hg
    exact hbad (SqAnChosen_of_block hd (hg _ _))
  rw [Fintype.card_sum]; omega

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {α C δ : ℝ} {K t d q N : ℕ}

structure SqAnRowBudget (t : ℕ) (α C : ℝ) : Prop where
  positive : 0 < (t:ℝ)
  large : 2 ≤ (t:ℝ)^(α/20)
  thick : C * (t:ℝ)^(α/5) ≤ (SqMdQ α t:ℝ)^(1/4:ℝ)
  length : 10^10*(2*(t:ℝ)^(α/20)) ≤ (SqMdQ α t:ℝ)^(1/12:ℝ)

theorem SqAnRowBudget_eventually (hα : 0 < α) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, SqAnRowBudget t α C := by
  filter_upwards [eventually_gt_atTop (0:ℕ),SqMdPower_eventually (by linarith : 0 < α/20) 2,
    SqMdQ_bounds hα,SqMdPower_const (by linarith : 9*α/10 < α) 2,
    SqMdPower_const (by linarith : α/5 < 9*α/10*(1/4)) C,
    SqMdPower_const (by linarith : α/20 < 9*α/10*(1/12)) (10^10 * 2)]
    with t ht hl hq he hz hr
  have hh : (t:ℝ)^(9*α/10) ≤ SqMdQ α t := by linarith [hq.2.1]
  rw [Real.rpow_mul (by positivity)] at hz hr
  refine ⟨by positivity,hl,hz.trans (Real.rpow_le_rpow (by positivity) hh (by norm_num)),?_⟩
  rw [← mul_assoc]
  exact hr.trans (Real.rpow_le_rpow (by positivity) hh (by norm_num))

theorem SqAnRowBudget_erase (hc : SqAnRowBudget t α C) (hα : 0 < α)
    (hq : q = SqMdQ α t) (hd : (N:ℝ) ≤ C*d) :
    (SqTgErase q N:ℝ)*(t:ℝ)^(α/5) ≤ d := by
  subst q
  have ht := hc.positive
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by exact_mod_cast ht)
  have he : (1:ℝ) ≤ (t:ℝ)^α := Real.one_le_rpow h₁ hα.le
  have hp : (0:ℝ) < SqMdQ α t := by
    exact_mod_cast (Nat.floor_pos.mpr he)
  have hf : (SqTgErase (SqMdQ α t) N:ℝ) ≤ N/(SqMdQ α t:ℝ)^(1/4:ℝ) :=
    Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (C*d)*(t:ℝ)^(α/5) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = d*(C*(t:ℝ)^(α/5)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.thick (Nat.cast_nonneg _)

variable {I B Ω : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype Ω] [Nonempty Ω] {ξ : Ω → ℤ}

def SqAnSized (R : I → B ⊕ I → ℤ) (q N : ℕ) (Δ α : ℝ) (K : ℕ) : Prop :=
  SqAnChosen (SqAnRight I B) R (SqTgErase q N) Δ α K ∧
  SqAnOperator R ((q:ℝ)^(1/12:ℝ))

theorem SqAnSized_probability (hs : SqAnBlockAt t K α) (hc : SqAnRowBudget t α C)
    (hα : 0 < α) (hq : q = SqMdQ α t) (hξ : SqMdSparse ξ δ)
    (hb : Fintype.card B ≤ Fintype.card I) (hi : Fintype.card I ≤ t^K)
    (h₁ : (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ))
    (h₂ : Fintype.card I*δ ≤ 2*(t:ℝ)^(α/20))
    (hd : (N:ℝ) ≤ C*Fintype.card I) :
    SqAnProb (fun w : I → B ⊕ I → Ω =>
      ¬ SqAnSized (SqMdRows ξ (SqAnRowShift I B (Fintype.card I*δ)) w)
        q N (Fintype.card I*δ) α K) ≤ 1/(1000*(t:ℝ)^K) := by
  have he := SqAnRowBudget_erase hc hα hq hd
  refine le_trans ?_ (SqAnRight_probability hs hξ hb hi h₁ h₂ (by linarith [hc.large]) he)
  apply SqAnProb_mono
  intro w hbad hg
  refine hbad ⟨hg,SqAnOperator_mono hg.op ?_⟩
  rw [hq]
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans hc.length

end




section
open Finset
variable {ι : Type} [DecidableEq ι] {b k G j q B L s h n d N l P : ℕ}
    {T : SqAnTower} {p : SqRdSetup} {I U S : Finset ι} {H cap loss : ℝ}
    {A : SqTwLayer b k} {x : ι → T.Sample (SqTwAlphabet b k) q B j}
variable {Δ₁ Δ₂ : ℝ} {l' : ℕ}

theorem SqRd_layer [Nonempty (Fin b)] [Nonempty (Fin k)]
    (hG : 0 < G) (hj : j < T.J)
    (hs : SqRdStage p (SqRdAt p cap T.t d N) T.t B n h H)
    (hx : T.Round p cap loss d N hj x)
    (hA : SqTwKills A.mat (sqMLayerMod T G j) A.val)
    (hr : SqAnSized A.R (SqTgQ p.α T.t) d Δ₁ p.α l)
    (ht : SqAnSized A.S (SqTgQ p.α T.t) d Δ₂ p.α l')
    (hD : SqAnFixedDeletion p.α l ≤ p.D) (hD' : SqAnFixedDeletion p.α l' ≤ p.D)
    (I : Finset ι) (hI : p.β*T.t ≤ I.card) (hI' : (I.card:ℝ) ≤ p.f*T.t) :
    ∃ (s : ℕ) (U S : Finset ι),
      SqRdTowerList p (SqRdAt p cap T.t d N) T G j s loss A.val x I U S (SqTwR A.mat) := by
  have hc : SqAnRobust (SqTwR A.mat) (SqTgErase (SqTgQ p.α T.t) d) p.D := by
    apply SqTwR_robust _ _ _ _ _ (SqAnRobust_mono hr.1.robust le_rfl hD)
    rw [SqTwFromCols]
    exact SqAnRobust_mono ht.1.robust le_rfl hD'
  have ho : SqAnOperator (SqTwR A.mat) ((SqTgQ p.α T.t:ℝ)^(1/12:ℝ)) := by
    apply SqTwR_operator _ _ _ _ _ hr.2
    rw [SqTwFromCols]
    exact ht.2
  exact SqRd_round_tower hG hj hs hx (SqTwR A.mat) A.val (SqTwKills_split hA).1
    hc (SqAnOperator_length ho (by positivity)) I hI hI'

end






section
open Finset

variable {ι J I Γ K : Type*} [Fintype ι] [Fintype K] [AddCommGroup Γ]
    {rel : J → ι → ℤ} {s L δ : ℝ} {β : ι → ℝ} {α : ι → Γ} {e g : Γ}
    {A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {rows : K → ι → ℤ}
    {offset : K → ℤ} {M R T r a h k d C m n Q l₀ : ℕ} {v : Fin r → SqAnSpace rel}
    {l : Fin r → I → ℤ} {S V : Finset I} {w : I → ι → ℤ} {z : I → ℤ} {b : I → ℤ}
    {p : SqTgParams} {j : J → ℤ}

set_option maxRecDepth 16384 in
theorem SqTr_theorem [IsAddTorsionFree Γ]
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (hrel : SqAnRelations rel j Q α e) (hM : 0 < M) (hT : 0 < T)
    (hscale : SqTgScaleInput p (R^1000) l₀ d C)
    (hi : SqTgInputs p A (SqAnRows α e g w z) V)
    (hc : SqTgChosen p (SqTgSchedule p (R^1000) l₀ d C) A (SqAnRows α e g w z) V S l v)
    (hround : SqCvGroupRound (fun i : S => SqTgRows (SqAnRows α e g w z) l i) a)
    (hπ : ∀ i ∈ S, π (SqAnRows α e g w z i) = b i)
    (hz : SqTrNoCharge b S h)
    (ho : SqTrOperator rel β rows offset R) (hs : |s| ≤ (R:ℝ)^500)
    (hb : SqTrNoBox rel w s δ n m) (hδ : 0 < δ)
    (hsize : (n:ℝ)*(SqTrRho R*a*δ) + m*(((k+1:ℕ):ℝ)*2^k) ≤ S.card*(SqTrRho R*a*δ))
    (hk : m+(2+r) ≤ k+1) (ha : 0 < a) (hh : 2*a ≤ h)
    (ht : SqTrSized R d C k) (Z : Finset Γ) :
    ∃ q : SqTrFamily Γ (SqAnKer rel) S r,
      SqTrResult q A α e g v l w z b π grade (SqTrKernelRows α e g rows offset)
        M R T a h k d C s L Z := by
  let : Module.Finite ℤ Γ := SqTr_finite hl.gen
  have hr : r ≤ d := hc.few.le
  have hr0 : 0 < R := by have := ht.large; omega
  have hρ : 0 < SqTrRho R := by unfold SqTrRho; positivity
  obtain ⟨len,hlen,ν,hν⟩ := SqTr_polar_tests hl.model hl.mainScale hl.scalarScale hrel hround
    hb ha hρ hδ hsize hk v
  have hκ := SqTr_operator hl hs ho
  have hg (i : I) (_ : i ∈ S) : grade (SqAnRows α e g w z i) = 1 := hl.grade_form _ _ _
  obtain ⟨q,hq⟩ := SqTr_transfer hscale hi hc hν hlen ha hh hπ hg hl.grade_one hκ (ht.bounds hr)
    (SqTrTargets A v g (R^998) Z)
  exact ⟨q,SqTr_result hq hl hκ.physical hM hT ht hr ho.dim hz⟩

end





section
open Finset
variable {ι Γ T A π : Type*} [Fintype T] [Fintype A] [AddCommGroup Γ]
    [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
    {t Q B N h M n : ℕ} {S U I J : Finset ι}
    {R : π → A → ℤ} {r : A → ℝ} {z labels : ι → ℤ}
    {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {x : ι → T → SqMdDraw A B} {φ ψ : Γ →+ ℤ} {Y H : ℝ}
    {tags : Fin N → ι → ℤ} {y : Fin N → SqAnSpace R}

omit [Fintype T] [Fintype A] [AddCommGroup Γ] [DecidableEq ι] in
theorem SqRdStage.main_scale {P : ℕ} (hs : SqRdStage p c t B n h H)
    (hd : c.d ≤ P^1000) : |c.s/B| ≤ (P:ℝ)^500 := by
  rw [abs_of_pos hs.scale_pos]
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by have := hs.calibration.range; omega)
  have hc := hs.calibration.sized
  refine (div_le_self hc.norm.le hb).trans ?_
  apply (sq_le_sq₀ hc.norm.le (by positivity : 0 ≤ (P:ℝ)^500)).mp
  rw [← pow_mul]
  have hd' : (c.d:ℝ) ≤ (P:ℝ)^1000 := by exact_mod_cast hd
  exact (le_mul_of_one_le_left (sq_nonneg c.s) hc.q1).trans (hc.scale.le.trans hd')

variable {P F m k r₀ v₀ : ℕ} {κ : Type*} [Fintype κ]
    {j : π → ℤ} {rows : κ → A → ℤ} {offset : κ → ℤ} {δ : ℝ}

theorem SqRdRealization.transfer [IsAddTorsionFree Γ]
    (hr : SqRdRealization p c t M Q Y r x z U S v e g W tags y φ ψ labels)
    (hs : SqRdStage p c t B r₀ v₀ H) (he : t = P^1000) (hd : c.d ≤ t)
    (hrel : SqAnRelations R j Q v e) (hM : 0 < M) (hF : 0 < F)
    (hz : SqTrNoCharge labels S h)
    (ho : SqTrOperator R ((Q:ℝ) • r) rows offset P)
    (hb : SqTrNoBox R (SqRdWords x) (c.s/B) δ n m) (hδ : 0 < δ)
    (hsize : (n:ℝ)*(SqTrRho P*p.a*δ) + m*(((k+1:ℕ):ℝ)*2^k) ≤
      S.card*(SqTrRho P*p.a*δ))
    (hk : m+(2+p.K) ≤ k+1) (ha : 0 < p.a) (hh : 2*p.a ≤ h)
    (ht : SqTrSized P p.K p.colors k) (Z : Finset Γ) :
    ∃ q : SqTrFamily Γ (SqAnKer R) S N,
      SqTrResult q W v e g y tags (SqRdWords x) z labels φ ψ (SqTrKernelRows v e g rows offset)
        M P F p.a h k p.K p.colors (c.s/B) Y Z := by
  subst t
  exact SqTr_theorem hr.lattice hrel hM hF hr.scale hr.inputs hr.witness.chosen
    hr.witness.rounding hr.labels hz ho (hs.main_scale hd) hb hδ hsize
    (by have := hr.witness.cap; omega) ha hh ht Z

end





section
open Finset
variable {ι : Type} [DecidableEq ι] {b k G j q B L s h n d N l P : ℕ}
    {T : SqAnTower} {p : SqRdSetup} {I U S : Finset ι} {H cap loss : ℝ}
    {A : SqTwLayer b k} {x : ι → T.Sample (SqTwAlphabet b k) q B j}
variable {c : SqPrSizes} {r₀ v₀ m : ℕ} {δ : ℝ}

def SqRdInstalled (p : SqRdSetup) (c : SqPrSizes) (T : SqAnTower)
    (G j s P h l : ℕ) (A : SqTwLayer b k) (x : ι → T.Sample (SqTwAlphabet b k) q B j)
    (U S : Finset ι) : Prop :=
  let M := sqMLayerMod T G j
  let Q := T.ratio s T.V
  let r := T.phase M A.val
  let a := (Q:ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales T.Q T.R s 0
  let R := SqTwR A.mat
  let v := SqAnLetter R a σ Y
  let e := SqAnUnit R a σ Y
  let g := SqAnGrade R a σ Y
  let W := SqAnAction R a σ Y
  let words := fun i => (x i).1.1
  let z := T.norm j s ∘ x
  let labels := sqMPhysical T G j A.val ∘ x
  let offset := SqRdOffset (SqTwShort A.mat) M Q A.val
  let κ := SqTrKernelRows v e g (SqTwShort A.mat) offset
  ∃ (u : ℕ) (tags : Fin u → ι → ℤ) (y : Fin u → SqAnSpace R) (φ ψ : SqAnImage R a σ Y →+ ℤ),
    SqRdRealization p c T.t (G^T.J*T.Q s) Q Y r words z U S v e g W tags y φ ψ labels ∧
    ∀ F : ℕ, 0 < F → ∀ Z : Finset (SqAnImage R a σ Y),
      ∃ f : SqTrFamily (SqAnImage R a σ Y) (SqAnKer R) S u,
        SqTrResult f W v e g y tags (SqRdWords words) z labels φ ψ κ
          (G^T.J*T.Q s) P F p.a h l p.K p.colors σ Y Z

theorem SqRdTowerList.transfer (hr : SqRdTowerList p c T G j s loss A.val x I U S (SqTwR A.mat))
    (hG : 0 < G) (hs : SqRdStage p c T.t B r₀ v₀ H) (he : T.t = P^1000)
    (hd : c.d ≤ T.t) (hd' : Fintype.card (SqTwAlphabet b k) = c.d)
    (hA : SqTwLocal A.mat (sqMLayerMod T G j) L A.val)
    (hc : SqTwBound A.mat ((P:ℝ)^4) ((P:ℝ)^4))
    (hz : SqTrNoCharge (sqMPhysical T G j A.val ∘ x) S h)
    (hb : SqTrNoBox (SqTwR A.mat) (SqRdWords (fun i => (x i).1.1)) (c.s/B) δ n m)
    (hδ : 0 < δ)
    (hsize : (n:ℝ)*(SqTrRho P*p.a*δ) + m*(((l+1:ℕ):ℝ)*2^l) ≤
      S.card*(SqTrRho P*p.a*δ))
    (hk : m+(2+p.K) ≤ l+1) (ha : 0 < p.a) (hh : 2*p.a ≤ h)
    (ht : SqTrSized P p.K p.colors l) :
    SqRdInstalled p c T G j s P h l A x U S := by
  obtain ⟨u,tags,y,φ,ψ,h⟩ := hr.witness
  refine ⟨u,tags,y,φ,ψ,h,fun F hF Z => ?_⟩
  have hm : 0 < G^T.J*T.Q s := mul_pos (pow_pos hG _) (T.Q_pos s)
  have hn : Fintype.card (Fin b ⊕ Fin k) ≤ P^1000 := by
    simp only [SqTwAlphabet,SqTwSlots,Fintype.card_sum,Fintype.card_fin] at hd' ⊢
    omega
  have hrel := SqRd_relations T hA.pos (rel := SqTwR A.mat) (SqTwKills_split hA.kills).1
    (T.ratio s T.V) (c.s/B) (SqAnScales T.Q T.R s 0)
  have := SqRd_image_torsion (SqTwR A.mat)
    ((T.ratio s T.V:ℝ) • T.phase (sqMLayerMod T G j) A.val) (c.s/B) (SqAnScales T.Q T.R s 0)
  exact h.transfer hs he hd hrel hm hF hz (SqRd_operator T hA hc hn (T.ratio s T.V))
    hb hδ hsize hk ha hh ht Z

end



section
open Finset Matrix
open scoped BigOperators Classical

variable {W : Type} [Fintype W] [DecidableEq W] {T : SqAnTower} {p : SqRdSetup}
    {b k G j d R h C P u l : ℕ} {Y : SqTwLayer b k} [Nonempty (SqTwAlphabet b k)]
    {X : W → T.Sample (SqTwAlphabet b k) d (SqMdB p.α (R^1000)) j}
    {S₀ I U S : Finset W} {Δ A₀ F H loss : ℝ} {a : SqPrSizes}

theorem sqMInstalled (ht : T.Root p.α R) (hG : 0 < G)
    (c : sqMCodeScale T (sqMLayerMod T G j) P R j)
    (hm : SqTwLocal Y.mat (sqMLayerMod T G j) (T.t^C) Y.val) (hk : 20000 ≤ C)
    (hsmall : sqMCodeSize (SqTwAlphabet b k) R d (SqMdB p.α (R^1000)))
    (hready : sqMCodeReady T hm.kills j P R d)
    (hb : sqMSampleBudget T.J T.F R h H Δ)
    (hreg : sqMRegularLayer T j R (sqMCount T.t h) X)
    (hlist : SqMdList p.α Δ A₀ 2 F R h C
      (fun w : T.Sample (SqTwAlphabet b k) d (SqMdB p.α (R^1000)) j => w.2)
      (T.index j) X S₀ S (T.localLabel j (sqMLayerMod T G j) Y.val)
      (fun w => SqMdEval (SqCgBasis (SqTwAlphabet b k)) w.1.1) (fun w => w.1.1))
    (hconst : F*(h:ℝ)^2 ≤ R) (hh : h ≤ 2*p.a)
    (hs : SqTrSized R p.K p.colors l)
    (hcover : SqCgPrimeCover G p.α Δ (R^1000))
    (hscale : |a.s/(SqMdB p.α (R^1000):ℝ)| ≤ (R:ℝ)^500)
    (hamp : SqAmCovers (SqAmCharged (sqMPhysical T G j Y.val ∘ X)) S₀ I h)
    (hinj : Set.InjOn (sqMPhysical T G j Y.val ∘ X) ↑S₀)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G j Y.val ∘ X)))
    (htw : SqRdTowerList p a T G j u loss Y.val X I U S (SqTwR Y.mat))
    (hi : SqRdInstalled p a T G j u R h l Y X U S) :
    (S₀.card:ℝ) < F*T.t ∧
    ∀ z, sqMDeeper T G j d (SqMdB p.α (R^1000)) Y.val z →
      ¬ SqAmAdmissible (insert z (S₀.image (sqMPhysical T G j Y.val ∘ X))) := by
  let D := SqTwR Y.mat
  let β := (T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G j) Y.val
  let s := a.s/(SqMdB p.α (R^1000):ℝ)
  let L := SqAnScales T.Q T.R u 0
  let v := SqAnLetter D β s L
  let e := SqAnUnit D β s L
  let g := SqAnGrade D β s L
  obtain ⟨r,n,y,π,grade,hr,hf⟩ := hi
  have hu := htw.start.trans_le (SqAnTower.end_le c.layer)
  obtain ⟨q,hq⟩ := hf (T.grid P u) (T.grid_pos c.pos c.fine hu.le)
    (SqCgTargets g R (SqCgLiftTargets T u d (SqMdB p.α (R^1000)) v e g))
  have hsc := hr.scale
  have htg := hr.witness.chosen
  rw [ht.time] at hsc htg
  obtain ⟨hrel,hshort⟩ := SqTwKills_split hm.kills
  exact sqMCodeClosed ht hG c hm hk hsmall hready hb hreg hu htw.lower hlist
    hconst hh hs hsc htg hr.lattice (sqMCode_rows_cover Y.mat)
    (SqRd_relations T hm.pos hrel _ _ _) (SqRd_offset T hm.pos hshort _)
    hq hcover hscale hamp htw.sub hinj hadm

end




section
open Finset

section
variable {A W : Type*} [Fintype A]


theorem SqAm_ball (A : Type*) [Fintype A] (r : ℕ) :
    ∃ C : Finset (A → ℤ),
      C.card ≤ 2^Fintype.card A * (Fintype.card A+r).choose (Fintype.card A) ∧
      ∀ x : A → ℤ, ∑ i, (x i).natAbs ≤ r → x ∈ C := by
  classical
  let code := (A → Bool) × Sym (Option A) r
  let e := Sym.equivNatSumOfFintype (Option A) r
  let read (c : code) (i : A) : ℤ :=
    let n : ℤ := (e c.2).val (some i)
    if c.1 i then n else -n
  refine ⟨univ.image read,card_image_le.trans ?_,?_⟩
  · rw [card_univ]
    unfold code
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Sym.card_sym_eq_choose,
      Fintype.card_option,show Fintype.card A + 1 + r - 1 = Fintype.card A + r by omega,
      Nat.choose_symm_add (a := Fintype.card A)]
  · intro x hx
    let u : Option A → ℕ
      | none => r - ∑ i, (x i).natAbs
      | some i => (x i).natAbs
    have hu : ∑ i, u i = r := by
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel hx
    let z : code := (fun i => decide (0 ≤ x i), e.symm ⟨u,hu⟩)
    refine mem_image.mpr ⟨z,mem_univ _,?_⟩
    funext i
    change (if decide (0 ≤ x i) then
      ((e (e.symm ⟨u,hu⟩)).val (some i):ℤ) else -((e (e.symm ⟨u,hu⟩)).val (some i):ℤ)) =
        x i
    rw [e.apply_symm_apply]
    by_cases h : 0 ≤ x i
    · simp [h,u,abs_of_nonneg h]
    · simp [h,u,abs_of_neg (not_le.mp h)]

lemma SqAm_l1_sum (w : W → A → ℤ) (I : Finset W) (r : ℕ)
    (hw : ∀ i ∈ I, ∑ a, (w i a).natAbs ≤ r) :
    ∑ a, ((∑ i ∈ I, w i) a).natAbs ≤ I.card*r := by
  simp only [Finset.sum_apply]
  refine (sum_le_sum (fun a _ => Int.natAbs_sum_le I (fun i => w i a))).trans ?_
  rw [sum_comm]
  exact (sum_le_sum hw).trans (by simp)

end


lemma SqAm_choose_exp (d r : ℕ) (s : ℝ) :
    ((d+r).choose d : ℝ) ≤ Real.exp (d*s + (d+r:ℕ)*Real.exp (-s)) := by
  have hh : ((d+r).choose d : ℝ) * Real.exp (-s)^d ≤
      (Real.exp (-s)+1)^(d+r) := by
    rw [add_pow]
    have hd : d ∈ range (d+r+1) := mem_range.mpr (by omega)
    have h := single_le_sum
      (f := fun i => Real.exp (-s)^i * (1:ℝ)^(d+r-i) * (d+r).choose i)
      (fun i _ => by positivity) hd
    simpa only [one_pow,mul_one,mul_comm ((d+r).choose d:ℝ)] using h
  have h := hh.trans (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp (Real.exp (-s))) _)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, add_comm _ ((d:ℝ)*s)] at h
  exact h

end





section
open Filter

section
variable {d n b t : ℕ} {u C α s r : ℝ}

lemma SqAm_volume (hs : 0 ≤ s) (hd : (d:ℝ) ≤ u*t)
    (hr : (d:ℝ)*s ≤ (r+u)*t) (hb : (b:ℝ)*Real.exp (-s) ≤ u) :
    ((2^d * (d+n*b).choose d : ℕ):ℝ) ≤ Real.exp ((r+3*u)*t + u*n) := by
  have hh : (2:ℝ)^d ≤ Real.exp d := by
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he d
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul hh (SqAm_choose_exp d (n*b) s) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_mul]
  have hx := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) d)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  linarith only [hd,hr,hx,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)]

lemma SqAm_dim_eventually (C : ℝ) (hu : 0 < u) :
    ∀ᶠ t : ℕ in atTop, ∀ d : ℕ, (d:ℝ)*Real.log t ≤ C*t → (d:ℝ) ≤ u*t := by
  filter_upwards [SqMdLog_eventually (C/u),SqMdLog_eventually 1] with t hl hp
  intro d hd
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hp)
  linarith only [hd,mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hl) (Nat.cast_nonneg t)]

lemma SqAm_tilt_eventually (hα : 0 < α) (hu : 0 < u) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ t : ℕ in atTop,
      ((SqMdQ α t * SqMdB α t:ℕ):ℝ)*Real.exp (-((101/100*α+v)*Real.log t)) ≤ u := by
  filter_upwards [SqMdB_bounds hα,SqMdQ_bounds hα,
    SqMdPower_eventually hv (2/u),eventually_ge_atTop (1:ℕ)] with t hb hq hu' ht
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h : ((SqMdQ α t * SqMdB α t:ℕ):ℝ) ≤ 2*(t:ℝ)^(101/100*α) := by
    rw [Nat.cast_mul,show 101/100*α = α + α/100 by ring,Real.rpow_add ht']
    refine (mul_le_mul hq.2.2 hb.2.1 (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    mul_comm (101/100*α+v),← Real.rpow_def_of_pos ht',Real.rpow_add ht']
  exact h.trans (by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hu')
      (show 0 ≤ (t:ℝ)^(101/100*α) by positivity)])

theorem SqAm_volume_eventually (hα : 0 < α) (hC : 0 < C) (hu : 0 < u) :
    ∀ᶠ t : ℕ in atTop, ∀ d n : ℕ, (d:ℝ)*Real.log t ≤ C*t →
      ((2^d * (d+n*(SqMdQ α t*SqMdB α t)).choose d : ℕ):ℝ) ≤
        Real.exp ((101/100*α*C + 3*u)*t + u*n) := by
  have hv := div_pos hu hC
  filter_upwards [SqAm_dim_eventually C hu, SqAm_tilt_eventually hα hu hv,
    SqMdLog_eventually 0] with t hd hb ht
  intro d n hr
  refine SqAm_volume (by positivity) (hd d hr) ?_ hb
  calc
    _ = (101/100*α + u/C) * (d*Real.log t) := by ring
    _ ≤ (101/100*α + u/C) * (C*t) := by gcongr
    _ = _ := by field_simp

end
end





section
open Finset

section
variable {A W : Type*} [Fintype A]

lemma SqAm_decode (J : Finset W) (x : W → A → ℤ) (v : A → ℤ) (z : W → ℕ)
    (P Q : ℤ) :
    (∑ i ∈ J, (P * (z i : ℤ) + Q * ∑ a, x i a • v a)) =
      P * (↑(J.sum z) : ℤ) + Q * ∑ a, ((J.sum x) a) • v a := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, Nat.cast_sum]
  simp only [Finset.sum_apply,sum_smul]
  rw [sum_comm (s := J)]

def SqAmCount (d n b Z : ℕ) :=
  (n+1)*(n*Z+1) * (2^d * (d+n*b).choose d)


theorem SqAm_charged_card (I : Finset W) (labels : W → ℤ) (x : W → A → ℤ)
    (v : A → ℤ) (z : W → ℕ) (P Q : ℤ) (b Z : ℕ)
    (hx : ∀ i ∈ I, ∑ a, (x i a).natAbs ≤ b)
    (hz : ∀ i ∈ I, z i ≤ Z)
    (he : ∀ i ∈ I, labels i = P * (z i : ℤ) + Q * ∑ a, x i a • v a) :
    (SqAmSumset (SqAmCharged labels) I).card ≤ SqAmCount (Fintype.card A) I.card b Z := by
  classical
  obtain ⟨C,hcard,hC⟩ := SqAm_ball A (I.card * b)
  let inputs := (range (I.card+1) ×ˢ range (I.card*Z+1)) ×ˢ C
  let read (w : (ℕ × ℕ) × (A → ℤ)) : ℤ × ℤ :=
    (P * w.1.2 + Q * ∑ a, w.2 a • v a, w.1.1)
  have hc : SqAmSumset (SqAmCharged labels) I ⊆ inputs.image read := by
    intro y hy
    obtain ⟨J,hJ,rfl⟩ := SqAmSumset_mem.mp hy
    have hn := card_le_card hJ
    have hw : J.sum x ∈ C := hC _ ((SqAm_l1_sum x J b
      (fun i hi => hx i (hJ hi))).trans (Nat.mul_le_mul_right _ hn))
    have hu : J.sum z ≤ I.card*Z := calc
      _ ≤ ∑ _i ∈ J, Z := sum_le_sum (fun i hi => hz i (hJ hi))
      _ = J.card*Z := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hn
    refine mem_image.mpr ⟨((J.card,J.sum z),J.sum x), mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),
        mem_range.mpr (Nat.lt_succ_of_le hu)⟩, hw⟩, ?_⟩
    rw [SqAmCharged_sum]
    dsimp only [read]
    congr 1
    rw [← SqAm_decode]
    exact sum_congr rfl fun i hi => (he i (hJ hi)).symm
  refine ((card_le_card hc).trans card_image_le).trans ?_
  unfold inputs SqAmCount
  rw [card_product,card_product,card_range,card_range]
  exact Nat.mul_le_mul_left _ hcard

end
end





section
open Finset

def SqAmHeight (T : SqAnTower) := T.Q T.V * T.t^(T.F*(T.V+1))

section
variable {A W : Type} {T : SqAnTower} {G j q B : ℕ}

def SqAmZ (T : SqAnTower) (j : ℕ) (w : T.Sample A q B j) :=
  T.R (T.index j w.2) + T.localStep j w.2 * (w.1.2 w.2).val

lemma SqAmZ_bound (ht : 1 ≤ T.t) (hj : j < T.J) (w : T.Sample A q B j) :
    SqAmZ T j w ≤ 2*SqAmHeight T := by
  have he : T.exponent (T.index j w.2) ≤ T.F*(T.V+1) := by
    refine Nat.mul_le_mul_left T.F ?_
    unfold SqAnLevelPower
    split <;> omega
  have hu : (w.1.2 w.2).val ≤ T.start (T.index j w.2) :=
    Nat.le_of_lt_succ (w.1.2 w.2).isLt
  have hc : T.localStep j w.2 * (w.1.2 w.2).val ≤ T.R (T.index j w.2) :=
    (Nat.mul_le_mul_left _ hu).trans_eq (SqAnTower.start_mul (SqAnTower.index_valid hj w.2).le)
  have hr : T.R (T.index j w.2) ≤ SqAmHeight T := by
    rw [T.R_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht he)
  rw [SqAmZ,two_mul]
  exact Nat.add_le_add hr (hc.trans hr)

variable [Fintype A]

lemma SqAmWord_bound (w : Fin q → SqMdDraw A B) :
    ∑ a, (SqAnWord w a).natAbs ≤ q*B := by
  apply (Nat.cast_le (α := ℝ)).mp
  simpa [SqAnLength,Int.norm_eq_abs] using SqAnWord_length w

lemma SqAmPhysical_eval (hj : j < T.J) (G : ℕ) (ρ : A → ℤ) (w : T.Sample A q B j) :
    sqMPhysical T G j ρ w = ((G^T.J:ℕ):ℤ) * (SqAmZ T j w:ℤ) +
      ((G^j:ℕ):ℤ)*T.Q T.V * ∑ a, SqAnWord w.1.1 a • SqMdRep ρ (sqMLayerMod T G j) a := by
  rw [sqMPhysical_eval hj,SqAmZ,Nat.cast_add,Nat.cast_mul,← SqAnWord_eval]
  rfl

theorem SqAm_sample_card (ht : 1 ≤ T.t) (hj : j < T.J) (G : ℕ) (ρ : A → ℤ)
    (x : W → T.Sample A q B j) (I : Finset W) :
    (SqAmSumset (SqAmCharged (sqMPhysical T G j ρ ∘ x)) I).card ≤
      SqAmCount (Fintype.card A) I.card (q*B) (2*SqAmHeight T) :=
  SqAm_charged_card I _ (fun i => SqAnWord (x i).1.1) (SqMdRep ρ (sqMLayerMod T G j))
    (SqAmZ T j ∘ x) ((G^T.J:ℕ):ℤ) (((G^j:ℕ):ℤ)*T.Q T.V) _ _
    (fun _ _ => SqAmWord_bound _) (fun _ _ => SqAmZ_bound ht hj _)
    (fun _ _ => SqAmPhysical_eval hj G ρ _)

end
end





section
open Filter

section
variable {α u : ℝ} {T : SqAnTower} {n t J H Y : ℕ}

lemma SqAmHeight_pos (ht : 1 ≤ T.t) : 0 < SqAmHeight T :=
  Nat.mul_pos (T.Q_pos _) (pow_pos ht _)

lemma SqAmHeight_log (ht : 1 ≤ T.t) :
    Real.log (SqAmHeight T) = Real.log (T.Q T.V) +
      (T.F:ℝ)*(T.V+1)*Real.log T.t := by
  have hp := T.Q_pos T.V
  have ht' : 0 < T.t := ht
  rw [SqAmHeight,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

lemma SqAm_height_eventually (ha : 0 < α) (ha' : α ≤ 1) (hu : 0 < u) (J H : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      (SqAmHeight (SqAnTower.actual α t J H):ℝ) ≤ Real.exp (2*(u*t)) := by
  filter_upwards [sqMJumpEventually ha ha' (by positivity : 0 < 2*(J:ℝ)+1),
    SqMdPower_const (by linarith : 1-α/3000 < 1) (1/u),
    SqMdPower_compare (by norm_num : (1/10:ℝ) < 1) ((H:ℝ)*(2*J+1)/u) 1,
    eventually_ge_atTop (1:ℕ)] with t hq he hh ht
  let T := SqAnTower.actual α t J H
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hlog := Real.log_nonneg ht'
  have hv : (T.V:ℝ)+1 ≤ (2*(J:ℝ)+1)*(t:ℝ)^(1/10:ℝ) := by
    rw [add_mul,one_mul]
    exact add_le_add (SqAnTower.actual_V α ht J H) (Real.one_le_rpow ht' (by norm_num))
  have hk : Real.log (T.Q T.V) ≤ (t:ℝ)^(1-α/3000) :=
    SqAnTower.actual_total hq ht (by positivity) (by linarith) H
  have hp : (0:ℝ) < SqAmHeight T := Nat.cast_pos.mpr (SqAmHeight_pos ht)
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ hu] at he
  rw [Real.rpow_one,pow_one,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hu] at hh
  apply (Real.log_le_iff_le_exp hp).mp
  rw [SqAmHeight_log (T:=T) ht]
  change Real.log (T.Q T.V) + (H:ℝ)*(T.V+1)*Real.log t ≤ _
  linarith only [hk,he,hh,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) H)) hlog]


lemma SqAm_scalar_cost (ht : 1 ≤ t) (hn : n ≤ t^2)
    (hy : 0 < Y) (hp : (t:ℝ)^2 + 1 ≤ Real.exp (u*t))
    (hY : (Y:ℝ) ≤ Real.exp (2*(u*t))) :
    2 * (((n+1)*(n*(2*Y)+1):ℕ):ℝ) ≤ Real.exp (6*(u*t)) := by
  have h₂ : (2:ℝ) ≤ Real.exp (u*t) := by
    have := one_le_pow₀ (by exact_mod_cast ht : (1:ℝ) ≤ t) (n:=2)
    linarith only [hp,this]
  have h₃ : (n:ℝ)+1 ≤ Real.exp (u*t) := by
    have h : (n:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hn
    linarith only [h,hp]
  have h₄ : (1:ℝ) ≤ Y := by exact_mod_cast hy
  push_cast
  calc
    _ ≤ 2 * (((n:ℝ)+1) * ((n+1)*(2*(Y:ℝ)))) := by
      gcongr
      linarith only [h₄]
    _ ≤ Real.exp (u*t) * (Real.exp (u*t) *
        (Real.exp (u*t)*(Real.exp (u*t) * Real.exp (2*(u*t))))) := by gcongr
    _ = _ := by simp_rw [← Real.exp_add]; exact congrArg Real.exp (by ring)

theorem SqAm_scalar_eventually (ha : 0 < α) (ha' : α ≤ 1) (hu : 0 < u) (J H : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ t^2 →
      2 * (((n+1)*(n*(2*SqAmHeight (SqAnTower.actual α t J H))+1):ℕ):ℝ) ≤
        Real.exp (6*(u*t)) := by
  filter_upwards [SqAm_height_eventually ha ha' hu J H, SqMdPoly_exp 2 hu,
    eventually_ge_atTop (1:ℕ)] with t hY hp ht
  exact fun n hn => SqAm_scalar_cost ht hn (SqAmHeight_pos ht) hp hY

end
end




section
open Filter

noncomputable def SqAmRate (h : ℕ) : ℝ := 1/(10^8*(h:ℝ)^2)

lemma SqAmRate_pos {h : ℕ} (hh : 0 < h) : 0 < SqAmRate h := by
  unfold SqAmRate
  positivity

section
variable {α C u : ℝ} {d n t h k : ℕ}


theorem SqAm_count_eventually (ha : 0 < α) (ha' : α ≤ 1) (hC : 0 < C)
    (hu : 0 < u) (J H : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ d n : ℕ, (d:ℝ)*Real.log t ≤ C*t → n ≤ t^2 →
      2 * (SqAmCount d n (SqMdQ α t*SqMdB α t)
        (2*SqAmHeight (SqAnTower.actual α t J H)):ℝ) ≤
          Real.exp ((101/100*α*C + 9*u)*t + u*n) := by
  filter_upwards [SqAm_volume_eventually ha hC hu,
    SqAm_scalar_eventually ha ha' hu J H] with t hv hs
  intro d n hd hn
  have he := mul_le_mul (hs n hn) (hv d n hd) (by positivity) (Real.exp_pos _).le
  rw [SqAmCount,Nat.cast_mul,← mul_assoc]
  refine he.trans_eq ?_
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

lemma SqAm_total_cost (hn : t ≤ n) (hu : C*α ≤ SqAmRate h) :
    (101/100*α*C + 9*SqAmRate h)*t + SqAmRate h*n + SqAmRate h*n ≤
      (1/1000:ℝ)^2 * n / (2 * (h:ℝ)^2) := by
  have hp : 0 ≤ SqAmRate h := by unfold SqAmRate; positivity
  have he : (1/1000:ℝ)^2 * n / (2 * (h:ℝ)^2) = 50*SqAmRate h*n := by
    unfold SqAmRate
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hp,
    mul_nonneg hp (Nat.cast_nonneg n)]

lemma SqAm_rank_extra (hC : 1 ≤ C) (ht : 1 ≤ t)
    (hd : (d:ℝ)*Real.log t ≤ C*t) {e : ℕ} (he : e ≤ d) :
    ((e:ℝ)+1)*Real.log t ≤ 2*C*t := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht')
  have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Real.log_nonneg ht')
  linarith only [hx,hd,hl,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg t)]


structure SqAmScale (T : SqAnTower) (α C : ℝ) (h k : ℕ) : Prop where
  time : 1 ≤ T.t
  dyadic : ∃ n : ℕ, h = 2^n
  cost : ∀ d n : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t → T.t ≤ n → n ≤ T.t^2 →
    (SqAmCount d n (SqMdQ α T.t*SqMdB α T.t) (2*SqAmHeight T):ℝ) *
      (2 * Real.exp (SqAmRate h*n)) ≤ Real.exp ((1/1000:ℝ)^2*n/(2*(h:ℝ)^2))
  masks : ∃ s : ℝ, 0 ≤ s ∧ ∀ d e n : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t → e ≤ d → T.t ≤ n →
    (SqMdTestCount T.L (T.t^k)+1) *
      Real.exp (2 * (((e:ℝ)+1)*s + n*Real.exp (-s))) ≤ Real.exp (SqAmRate h*n)

theorem SqAm_scale_eventually (ha : 0 < α) (ha' : α ≤ 1) (hC : 1 ≤ C)
    (hpow : ∃ i : ℕ, h = 2^i) (hu : C*α ≤ SqAmRate h) (J H k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqAmScale (SqAnTower.actual α t J H) α C h k := by
  have hp : 0 < h := by obtain ⟨i,rfl⟩ := hpow; positivity
  have hv := SqAmRate_pos hp
  obtain ⟨s,hs,hm⟩ := SqMdMasks_eventually k 2 (2*C) hv
  filter_upwards [SqAm_count_eventually ha ha' (zero_lt_one.trans_le hC) hv J H,
    hm,eventually_ge_atTop (1:ℕ)] with t hc hm' ht
  refine ⟨ht,hpow,?_,s,hs,?_⟩
  · intro d n hd hn hn'
    rw [← mul_assoc,mul_comm _ (2:ℝ)]
    refine (mul_le_mul_of_nonneg_right (hc d n hd hn') (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (SqAm_total_cost hn hu)
  · intro d e n hd he hn
    exact hm' _ _ _ (Nat.cast_le.mpr hn) (SqAnTower.actual_L_bounds α ht J H).2
      (SqAm_rank_extra hC ht hd he)

end
end




section
open Finset

section
variable {W A E : Type} [DecidableEq W] [AddCommGroup E] [Module ℝ E]
    {T : SqAnTower} {j G k h q B : ℕ} {α C : ℝ} {I I₀ : Finset W}


structure SqAmSelection (T : SqAnTower) (G j h k : ℕ) (ρ : A → ℤ) (v : A → E)
    (x : W → T.Sample A q B j) (I₀ I : Finset W) : Prop where
  covers : SqAmCovers (SqAmCharged (sqMPhysical T G j ρ ∘ x)) I₀ I h
  balance : SqAmBalanced I₀ I (T.masks j (sqMLayerMod T G j) k ρ v x I₀) h (1/1000)
  lower : 999*(I₀.card:ℝ)/1000 ≤ (h:ℝ)*I.card
  upper : (h:ℝ)*I.card ≤ 1001*(I₀.card:ℝ)/1000

lemma SqAm_masks_all (G j k : ℕ) (ρ : A → ℤ) (v : A → E)
    (x : W → T.Sample A q B j) (I₀ : Finset W) :
    I₀ ∈ T.masks j (sqMLayerMod T G j) k ρ v x I₀ :=
  SqMdMasks_all _ _ _ _ _ _ _

variable [Fintype A] [Module.Finite ℝ E]

lemma SqAm_masks_card (sc : SqAmScale T α C h k)
    (G j : ℕ) (ρ : A → ℤ) (v : A → E) (x : W → T.Sample A q B j)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A) (hn : T.t ≤ I₀.card) :
    ((T.masks j (sqMLayerMod T G j) k ρ v x I₀).card:ℝ) ≤
      Real.exp (SqAmRate h*I₀.card) := by
  obtain ⟨s,hs,hm⟩ := sc.masks
  unfold SqAnTower.masks
  refine (SqMdMasks_bound _ _ _ _ _ _ _ hs).trans ?_
  rw [Fintype.card_fin]
  exact hm _ _ _ ha he hn



theorem SqAm_select (sc : SqAmScale T α C h k) (hj : j < T.J) (G : ℕ)
    (ρ : A → ℤ) (v : A → E) (x : W → T.Draw A α j)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A)
    (I₀ : Finset W) (hn : T.t ≤ I₀.card) (hu : I₀.card ≤ T.t^2) :
    ∃ I, SqAmSelection T G j h k ρ v x I₀ I := by
  obtain ⟨i,hi⟩ := sc.dyadic
  let masks := T.masks j (sqMLayerMod T G j) k ρ v x I₀
  let letters := SqAmCharged (sqMPhysical T G j ρ ∘ x)
  have hc : ((SqAmSumset letters I₀).card:ℝ)*(2*masks.card) ≤
      Real.exp ((1/1000:ℝ)^2*I₀.card/(2*((2:ℝ)^i)^2)) := by
    have hc' := sc.cost _ _ ha hn hu
    rw [show (h:ℝ) = (2:ℝ)^i by exact_mod_cast hi] at hc'
    refine le_trans ?_ hc'
    exact mul_le_mul (Nat.cast_le.mpr (SqAm_sample_card sc.time hj G ρ x I₀))
      (mul_le_mul_of_nonneg_left (SqAm_masks_card sc G j ρ v x ha he hn) (by norm_num))
      (by positivity) (by positivity)
  obtain ⟨I,hI,hb⟩ := SqAm_balanced letters I₀ masks i (by norm_num : (0:ℝ) < 1/1000) hc
  rw [← hi] at hI hb
  obtain ⟨hl,hu'⟩ := SqAmBalanced_size hb (SqAm_masks_all G j k ρ v x I₀) hI.1
  exact ⟨I,hI,hb,by linarith only [hl],by linarith only [hu']⟩


theorem SqAm_select_layer (sc : SqAmScale T α C h k) (hj : j < T.J) (G : ℕ)
    (ρ : A → ℤ) (v : A → E) (x : W → T.Draw A α j)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A) (I₀ : Finset W)
    {F : ℕ} (hF : 1 ≤ F) (hFt : F ≤ T.t) (hn : I₀.card = T.t ∨ I₀.card = F*T.t) :
    ∃ I, SqAmSelection T G j h k ρ v x I₀ I := by
  apply SqAm_select sc hj G ρ v x ha he I₀
  · rcases hn with h|h
    · exact h.ge
    · rw [h]; exact Nat.le_mul_of_pos_left _ hF
  · rw [pow_two]
    rcases hn with h|h
    · rw [h]; exact Nat.le_mul_of_pos_left _ sc.time
    · rw [h]; exact Nat.mul_le_mul_right _ hFt

end
end





section
open Filter

section
variable {p : SqRdSetup} {α C C' F M : ℝ} {a h : ℕ}

lemma SqAm_alpha_room (hp : 0 < h) (hs : C*α ≤ SqAmRate h) :
    2*C*(α/1000) ≤ 1/100000 := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast hp
  have hu : SqAmRate h ≤ 1/10^8 := by
    unfold SqAmRate
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hh))
  linarith only [hs,hu]


theorem SqAm_choose_exponent (hC : 1 ≤ C) (ha : 0 < a) {α₁ : ℝ} (hα₁ : 0 < α₁) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ α₁ ∧ C*α₀ ≤ SqAmRate (2*a) := by
  have hc := zero_lt_one.trans_le hC
  have hv := SqAmRate_pos (show 0 < 2*a by positivity)
  exact ⟨min α₁ (SqAmRate (2*a)/C), by positivity,min_le_left _ _,
    (le_div_iff₀' hc).mp (min_le_right _ _)⟩


theorem SqAm_regime_power (hC : 1 ≤ C) (aMin : ℕ) :
    ∃ i : ℕ, aMin ≤ 2^i ∧ 208 ≤ 2^i ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        SqRdAdmits.{0,0} C (2^i) α ∧ C*α ≤ SqAmRate (2*2^i) ∧
          2*C*(α/1000) ≤ 1/100000 := by
  obtain ⟨i,hi,ha,α₁,hα₁,h⟩ := SqRd_regime_power.{0,0} hC aMin
  obtain ⟨α₀,hα₀,hle,he⟩ := SqAm_choose_exponent hC (show 0 < 2^i by positivity) hα₁
  refine ⟨i,hi,ha,α₀,hα₀,?_⟩
  intro α hp hs
  have hh := (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hC)).trans he
  exact ⟨h α hp (hs.trans hle),hh,SqAm_alpha_room (by positivity) hh⟩

structure SqAmCalibration (p : SqRdSetup) (C F : ℝ) : Prop where
  power : ∃ i : ℕ, p.a = 2^i
  mass : p.β ≤ SqRdMinMass p.a
  ceiling : F ≤ p.f
  small : C*p.α ≤ SqAmRate (2*p.a)


theorem SqAm_calibrate {D : ℝ} {i : ℕ}
    (hr : SqRdAdmits.{0,0} C (2^i) α) (hs : C*α ≤ SqAmRate (2*2^i))
    (F C' : ℝ) (hd : 1 ≤ D) :
    ∃ (p : SqRdSetup) (M : ℝ), p.a = 2^i ∧ p.α = α ∧ p.β = SqRdMinMass p.a ∧
      p.f = F ∧ p.D = D ∧ SqRdCurve.{0,0} p.Λ p.u p.a ∧ SqRdRegime p M C C' ∧
      SqAmCalibration p C F := by
  obtain ⟨p,M,h₁,h₂,h₃,h₄,h₅,hc,hg⟩ := hr (SqRdMinMass (2^i)) F D C' le_rfl hd
  rw [← h₁] at h₃
  refine ⟨p,M,h₁,h₂,h₃,h₄,h₅,hc,hg,⟨i,h₁⟩,h₃.le,h₄.ge,?_⟩
  rwa [h₁,h₂]

lemma SqAm_height_power (hc : SqAmCalibration p C F) :
    ∃ i : ℕ, 2*p.a = 2^i := by
  obtain ⟨i,hi⟩ := hc.power
  exact ⟨i+1,by rw [hi,pow_succ']⟩

lemma SqAm_height_pos (hc : SqAmCalibration p C F) : 0 < 2*p.a := by
  obtain ⟨i,hi⟩ := SqAm_height_power hc
  rw [hi]; positivity

theorem SqAm_regime_eventually (hr : SqRdRegime p M C C') (hc : SqAmCalibration p C F)
    (J H k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqAmScale (SqAnTower.actual p.α t J H) p.α C (2*p.a) k :=
  SqAm_scale_eventually hr.fixed.exponent (by linarith only [hr.fixed.exponentUpper])
    hr.fixed.dimension (SqAm_height_power hc) hc.small J H k

theorem SqAm_regime_roots (hr : SqRdRegime p M C C') (hc : SqAmCalibration p C F)
    (J H k : ℕ) :
    ∀ᶠ R : ℕ in atTop, SqAmScale (SqAnTower.actual p.α (R^1000) J H) p.α C (2*p.a) k :=
  (tendsto_pow_atTop (by norm_num : (1000:ℕ) ≠ 0)).eventually
    (SqAm_regime_eventually hr hc J H k)

end
end





section
open Finset

section
variable {W A E : Type} [DecidableEq W] [AddCommGroup E] [Module ℝ E]
    {T : SqAnTower} {G j k h q B : ℕ} {F C loss : ℝ} {I I₀ S : Finset W}
    {ρ : A → ℤ} {v : A → E} {x : W → T.Sample A q B j} {p : SqRdSetup}

theorem SqAm_round_bounds (cal : SqAmCalibration p C F)
    (sel : SqAmSelection T G j (2*p.a) k ρ v x I₀ I)
    (hf : 1 ≤ F) (hn : (I₀.card:ℝ) = T.t ∨ (I₀.card:ℝ) = F*T.t) :
    p.β*T.t ≤ I.card ∧ (I.card:ℝ) ≤ p.f*T.t := by
  have ha := SqAm_height_pos cal
  have hp : (0:ℝ) < p.a := by exact_mod_cast (show 0 < p.a by omega)
  have hlo : (T.t:ℝ) ≤ I₀.card := hn.elim (fun h => h.ge)
    (fun h => (le_mul_of_one_le_left (Nat.cast_nonneg _) hf).trans h.ge)
  have hhi : (I₀.card:ℝ) ≤ F*T.t := hn.elim
    (fun h => h.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf)) (fun h => h.le)
  have hl := sel.lower
  have hu := sel.upper
  push_cast at hl hu
  constructor
  · refine (mul_le_mul_of_nonneg_right cal.mass (Nat.cast_nonneg _)).trans ?_
    unfold SqRdMinMass
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hl,hlo,Nat.cast_nonneg (α:=ℝ) T.t]
  · have hm : (1:ℝ) ≤ p.a := by exact_mod_cast (show 1 ≤ p.a by omega)
    have hm' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) I.card)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cal.ceiling (Nat.cast_nonneg _))
    linarith only [hm',hu,hhi,Nat.cast_nonneg (α:=ℝ) I.card]


theorem SqAm_retained (sel : SqAmSelection T G j h k ρ v x I₀ I)
    (hl : loss ≤ 1/200) (hm : (1-loss)*I.card ≤ (S.card:ℝ)) :
    99*(I₀.card:ℝ)/100 ≤ (h:ℝ)*S.card := by
  have hm' : (199/200:ℝ)*I.card ≤ S.card :=
    (mul_le_mul_of_nonneg_right (by linarith only [hl]) (Nat.cast_nonneg _)).trans hm
  linarith only [sel.lower, mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) h),
    Nat.cast_nonneg (α:=ℝ) I₀.card]

theorem SqAm_retained_upper (sel : SqAmSelection T G j h k ρ v x I₀ I)
    (hs : S ⊆ I) : (h:ℝ)*S.card ≤ 1001*(I₀.card:ℝ)/1000 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _)).trans
    sel.upper

end

section
variable {W A E : Type} [Fintype W] [DecidableEq W] [AddCommGroup E] [Module ℝ E]
    {T : SqAnTower} {R G j k h : ℕ} {α D U F loss : ℝ} {I I₀ S : Finset W}
    {ρ : A → ℤ} {v : A → E}
    {x : W → T.Sample A (SqMdQ α (R^1000)) (SqMdB α (R^1000)) j}

theorem SqAm_root_list (hr : T.Root α R)
    (hs : SqMdDecisionScale α D U 2 R h k) (ha : 0 < α) (ha' : α ≤ 1) (hu : 100 ≤ U)
    (hf : 1 ≤ F) (hc : 10^10*D*U ≤ F^2) (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2)
    (he : T.Test j (sqMLayerMod T G j) k (T.t^10000) α D U 4 F ρ v x)
    (ht : (I₀.card:ℝ) = T.t ∨ (I₀.card:ℝ) = F*T.t) (hh : 0 < h)
    (sel : SqAmSelection T G j h k ρ v x I₀ I) (hi : S ⊆ I)
    (hl : loss ≤ 1/200) (hm : (1-loss)*I.card ≤ (S.card:ℝ)) :
    SqMdList α D U 2 F R h k (fun w : T.Sample A (SqMdQ α (R^1000))
      (SqMdB α (R^1000)) j => w.2) (T.index j) x I₀ S
      (T.localLabel j (sqMLayerMod T G j) ρ)
      (fun w => SqMdEval v w.1.1) (fun w => w.1.1) :=
  hr.list hs ha ha' hu hf hc hn he ht hh (SqAm_retained sel hl hm) sel.balance
    hi sel.covers.1 le_rfl

end
end





section
open Finset
open scoped Classical BigOperators

variable {V Ω : Type*} [Fintype V] [Fintype Ω]

noncomputable def SqTrCos (F : V → ℝ) : ℝ := ∑ x, ∑ y, Real.cos (F x - F y)

lemma SqTrCos_nonneg (F : V → ℝ) : 0 ≤ SqTrCos F := by
  have he : SqTrCos F = (∑ x, Real.cos (F x))^2 + (∑ x, Real.sin (F x))^2 := by
    simp only [SqTrCos,Real.cos_sub, sum_add_distrib,← mul_sum, ← sum_mul,pow_two]
  rw [he]
  positivity

lemma SqTrCos_high (F : V → ℝ) (h : ∀ x y, |F x - F y| ≤ 1) :
    (Fintype.card V:ℝ)^2 / 2 ≤ SqTrCos F := by
  have he (x y : V) : (1:ℝ)/2 ≤ Real.cos (F x - F y) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h x y) 2
    rw [sq_abs] at hh
    linarith
  refine le_trans ?_ (sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => he x y)))
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma SqTrCos_mean [Nonempty Ω] [Nonempty V] (F : Ω → V → ℝ)
    (h : ∀ x y, x ≠ y →
      (𝔼 w, Real.cos (F w x - F w y)) ≤ 1/(Fintype.card V:ℝ)) :
    (𝔼 w, SqTrCos (F w)) ≤ 2*Fintype.card V := by
  have he (x y : V) : (𝔼 w, Real.cos (F w x - F w y)) ≤
      (if y = x then 1 else 0) + 1/(Fintype.card V:ℝ) := by
    by_cases hxy : y = x
    · simp [hxy]
    · simpa only [ite_eq_right hxy,zero_add] using h x y (Ne.symm hxy)
  unfold SqTrCos
  simp_rw [expect_sum_comm]
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => he x y))) ?_
  have hp : (Fintype.card V:ℝ) ≠ 0 := by positivity
  simp [sum_add_distrib,hp]
  all_goals linarith

theorem SqTrCos_prob [Nonempty Ω] [Nonempty V] (F : Ω → V → ℝ) {P : Ω → Prop}
    (h : ∀ x y, x ≠ y →
      (𝔼 w, Real.cos (F w x - F w y)) ≤ 1/(Fintype.card V:ℝ))
    (hP : ∀ w, P w → ∀ x y, |F w x - F w y| ≤ 1) :
    SqPrProb P ≤ 4 / (Fintype.card V:ℝ) := by
  have hh := (SqPrProb_markov (fun w => SqTrCos (F w)) (fun w => SqTrCos_nonneg _)
    (fun w hw => SqTrCos_high _ (hP w hw))).trans (SqTrCos_mean F h)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card V:ℝ))
  linarith only [hh]

end





section
open Finset
open scoped BigOperators Classical

variable {A D Ω : Type*} {m Q : ℕ} {s r δ K : ℝ} {v : Fin m → A → ℝ}
    {G : Finset A} {c : Ω → ℝ}

noncomputable def SqTrDiff (x y : Fin m → Fin Q) (j : Fin m) : ℝ :=
  ((x j).val:ℝ) - (y j).val

lemma SqTrDiff_abs (x y : Fin m → Fin Q) (j : Fin m) : |SqTrDiff x y j| ≤ Q := by
  have hx : ((x j).val:ℝ) < Q := by exact_mod_cast (x j).isLt
  have hy : ((y j).val:ℝ) < Q := by exact_mod_cast (y j).isLt
  unfold SqTrDiff
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (x j).val,Nat.cast_nonneg (α:=ℝ) (y j).val]

lemma SqTrDiff_sq {x y : Fin m → Fin Q} (h : x ≠ y) : 1 ≤ SqPrSq (SqTrDiff x y) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (single_le_sum (f:=fun i => (SqTrDiff x y i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j))
  have hd : (x j).val ≠ (y j).val := fun he => hj (Fin.ext he)
  unfold SqTrDiff
  rcases hd.lt_or_gt with hh | hh
  · have hh' : ((x j).val:ℝ)+1 ≤ (y j).val := by exact_mod_cast hh
    nlinarith
  · have hh' : ((y j).val:ℝ)+1 ≤ (x j).val := by exact_mod_cast hh
    nlinarith

lemma SqTrDiff_sum (x y : Fin m → Fin Q) {z : Fin m → ℝ} (hz : ∀ j, |z j| ≤ r)
    (hr : m*((Q:ℝ)*r) ≤ 1) : |∑ j, SqTrDiff x y j * z j| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hr)
  have he (j : Fin m) : |SqTrDiff x y j * z j| ≤ Q*r := by
    rw [abs_mul]
    exact mul_le_mul (SqTrDiff_abs _ _ _) (hz j) (abs_nonneg _) (Nat.cast_nonneg _)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => he j)

noncomputable def SqTrCombo (v : Fin m → A → ℝ) (x y : Fin m → Fin Q) (a : A) :=
  ∑ j, SqTrDiff x y j * v j a

lemma SqTrCombo_small (hv : SqPrSmall G v s r) (hr : m*((Q:ℝ)*r) ≤ 1)
    (x y : Fin m → Fin Q) : ∀ a ∈ G, |s * SqTrCombo v x y a| ≤ 1 := by
  intro a ha
  unfold SqTrCombo
  rw [mul_sum]
  simp_rw [mul_left_comm s (SqTrDiff x y _)]
  exact SqTrDiff_sum x y (hv a ha) hr

lemma SqTrCombo_energy (hK : 0 ≤ K) (hG : SqPrGram G v K) {x y : Fin m → Fin Q} (h : x ≠ y) :
    K ≤ ∑ a ∈ G, (SqTrCombo v x y a)^2 :=
  (le_mul_of_one_le_right hK (SqTrDiff_sq h)).trans (hG _)

variable [Fintype D]

noncomputable def SqTrFreq (s : ℝ) (v : Fin m → A → ℝ) (c : Ω → ℝ)
    (g : D → A × Ω) (x : Fin m → Fin Q) : ℝ :=
  ∑ j, ((x j).val:ℝ) * (s * SqPrWord c g (v j))

lemma SqTrFreq_sub (g : D → A × Ω) (x y : Fin m → Fin Q) :
    SqTrFreq s v c g x - SqTrFreq s v c g y =
      ∑ j, SqTrDiff x y j * (s * SqPrWord c g (v j)) := by
  simp only [SqTrFreq,SqTrDiff,sub_mul,sum_sub_distrib]

lemma SqTrFreq_combo (g : D → A × Ω) (x y : Fin m → Fin Q) :
    SqTrFreq s v c g x - SqTrFreq s v c g y = s * SqPrWord c g (SqTrCombo v x y) := by
  rw [SqTrFreq_sub]
  simp only [SqPrWord,SqTrCombo,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω] [DecidableEq D]

theorem SqTr_anti (hc : SqPrLaw c) (hs : Fintype.card D*s^2 = (Fintype.card A:ℝ))
    (hG : SqPrGram G v K) (hv : SqPrSmall G v s r) (hK : 0 ≤ K)
    (hq : 0 < Q) (hr : m*((Q:ℝ)*r) ≤ 1) (hδ : m*((Q:ℝ)*δ) ≤ 1)
    (he : Real.exp (-K/64) ≤ 1/(Q:ℝ)^m) :
    SqPrProb (fun g : D → A × Ω => ∀ j, |s * SqPrWord c g (v j)| ≤ δ) ≤ 4/(Q:ℝ)^m := by
  let : Nonempty (Fin Q) := ⟨⟨0,hq⟩⟩
  have hcard : (Fintype.card (Fin m → Fin Q):ℝ) = (Q:ℝ)^m := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  rw [← hcard]
  apply SqTrCos_prob (fun g x => SqTrFreq s v c g x)
  · intro x y hxy
    simp_rw [SqTrFreq_combo]
    have hh := SqPr_cos_character (D := D) hc (SqTrCombo v x y) G hs
      (SqTrCombo_small hv hr x y) 0
    simp only [zero_add] at hh
    rw [hcard]
    refine hh.trans ((Real.exp_le_exp.mpr ?_).trans he)
    linarith only [SqTrCombo_energy hK hG hxy]
  · intro g hg x y
    rw [SqTrFreq_sub]
    exact SqTrDiff_sum x y hg hδ

end





section
open Finset
open scoped Classical BigOperators

variable {W A D Ω : Type*} [Fintype W] [Fintype A] [Fintype D] [Fintype Ω]
    {m n Q : ℕ} {s r δ H K : ℝ} {c : Ω → ℝ} {T : Finset W}

lemma SqTr_all_prob [Nonempty Ω] [DecidableEq W] (T : Finset W) (p : Ω → Prop) :
    SqPrProb (fun g : W → Ω => ∀ i ∈ T, p (g i)) = (SqPrProb p)^T.card := by
  unfold SqPrProb
  rw [← SqPrExpect_pi_pow T (fun x => if p x then (1:ℝ) else 0)]
  refine expect_congr rfl fun g _ => ?_
  by_cases h : ∀ i ∈ T, p (g i)
  · rw [ite_eq_left h]
    exact (prod_eq_one (fun i hi => ite_eq_left (h i hi))).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hp⟩ := h
    exact (prod_eq_zero hi (ite_eq_right hp)).symm

def SqTrNarrow (c : Ω → ℝ) (s δ : ℝ) (v : Fin m → A → ℝ)
    (T : Finset W) (g : W → D → A × Ω) : Prop :=
  ∀ i ∈ T, ∀ j, |s * SqPrWord c (g i) (v j)| ≤ δ

def SqTrTuple (s r K H δ : ℝ) (m : ℕ) (T : Finset W)
    (c : Ω → ℝ) (g : W → D → A × Ω) : Prop :=
  ∃ v : Fin m → A → ℝ, SqPrFeasible s r K H v ∧ SqTrNarrow c s δ v T g

def SqTrTupleCode (s r K H δ : ℝ) (T : Finset W)
    (c : Ω → ℝ) (p : Fin m → A → Bool × ℕ) (g : W → D → A × Ω) : Prop :=
  ∃ v : Fin m → A → ℝ, SqPrFeasible s r K H v ∧
    SqPrCode (s/δ * Fintype.card D) v = p ∧ SqTrNarrow c s δ v T g

variable [Nonempty D]

omit [Fintype W] [Fintype A] [Fintype Ω] in
lemma SqTrNarrow.approx {v u : Fin m → A → ℝ} (hc : ∀ i, |c i| ≤ 1) (hs : 0 < s)
    (hδ : 0 < δ) (hp : SqPrCode (s/δ * Fintype.card D) v = SqPrCode (s/δ * Fintype.card D) u)
    {g : W → D → A × Ω} (h : SqTrNarrow c s δ u T g) : SqTrNarrow c s (2*δ) v T g := by
  intro i hi j
  have hh : |s/δ * SqPrWord c (g i) (v j) - s/δ * SqPrWord c (g i) (u j)| ≤ 1 :=
    SqPrEval_mesh (fun a => (g i a).1) (fun a => hc (g i a).2) (by positivity)
      (fun a => congrFun (congrFun hp j) a)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hδ,
    div_le_iff₀ hδ,one_mul] at hh
  have h1 := abs_sub (s * SqPrWord c (g i) (v j) - s * SqPrWord c (g i) (u j))
    (-(s * SqPrWord c (g i) (u j)))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at h1
  linarith only [h1,hh,h i hi j]

variable [Nonempty A] [Nonempty Ω] [DecidableEq D] [DecidableEq W]

theorem SqTrTupleCode_bound (hc : SqPrLaw c) (hs : 0 < s)
    (hd : Fintype.card D*s^2 = (Fintype.card A:ℝ)) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hq : 0 < Q) (hr : m*((Q:ℝ)*r) ≤ 1) (hw : m*((Q:ℝ)*(2*δ)) ≤ 1)
    (he : Real.exp (-K/64) ≤ 1/(Q:ℝ)^m) (T : Finset W) (p : Fin m → A → Bool × ℕ) :
    SqPrProb (SqTrTupleCode (D := D) s r K H δ T c p) ≤ (4/(Q:ℝ)^m)^T.card := by
  by_cases hp : ∃ v : Fin m → A → ℝ, SqPrFeasible s r K H v ∧
      SqPrCode (s/δ * Fintype.card D) v = p
  · obtain ⟨v,⟨_,G,hG,hv⟩,hp⟩ := hp
    have hh := SqTr_anti hc hd hG hv hK hq hr hw he
    refine le_trans ?_ (pow_le_pow_left₀ (SqPrProb_nonneg _) hh T.card)
    rw [← SqTr_all_prob]
    apply SqPrProb_mono
    rintro g ⟨u,_,hu,h⟩
    exact h.approx hc.1 hs hδ (hp.trans hu.symm)
  · rw [SqPrProb_empty]
    · positivity
    · rintro g ⟨v,hv,he',_⟩
      exact hp ⟨v,hv,he'⟩

end




section
open Finset
open scoped Classical BigOperators

structure SqTrAntiBudget (d q m Q : ℕ) (s r K H δ U C : ℝ) : Prop where
  scale : 0 < s
  normalized : q*s^2 = (d:ℝ)
  window : 0 < δ
  gram : 0 ≤ K
  freq : 0 < Q
  coord : m*((Q:ℝ)*r) ≤ 1
  width : m*((Q:ℝ)*(2*δ)) ≤ 1
  decay : Real.exp (-K/64) ≤ 1/(Q:ℝ)^m
  radius : 0 < U
  grid : (q:ℝ)*H ≤ U^2*δ^2
  cost : 2*(1+U) ≤ Real.exp (C-1)

noncomputable def SqTrAntiCost (d N n m Q : ℕ) (C : ℝ) : ℝ :=
  Real.exp ((m:ℝ)*(d*C)) * (N*(4/(Q:ℝ)^m))^n

variable {W A D Ω : Type*} [Fintype W] [Fintype A] [Fintype D] [Fintype Ω]
    [Nonempty D] [Nonempty A] [Nonempty Ω] [DecidableEq A] [DecidableEq D] [DecidableEq W]
    {m n Q : ℕ} {s r δ H K U C : ℝ} {c : Ω → ℝ} {T : Finset W}

omit [Fintype W] [Fintype Ω] [Nonempty Ω] [Nonempty A] [Nonempty D]
  [DecidableEq D] [DecidableEq W] in
lemma SqTrAntiBudget.encoding
    (hb : SqTrAntiBudget (Fintype.card A) (Fintype.card D) m Q s r K H δ U C)
    {v : Fin m → A → ℝ} (hv : SqPrFeasible s r K H v) (j : Fin m) :
    SqPrCode (s/δ * Fintype.card D) v j ∈ SqPrGrid A U := by
  have hs := hb.scale
  have hw := hb.window
  refine SqPrGrid_member (m:=s/δ * Fintype.card D) (v:=v j) (by positivity) hb.radius.le ?_
  rw [div_mul_eq_mul_div,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = Fintype.card A * (Fintype.card D * SqPrSq (v j)) := by rw [← hb.normalized]; ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hv.1 j) (Nat.cast_nonneg _)).trans hb.grid)
        (Nat.cast_nonneg _)

theorem SqTrTuple_bound (hc : SqPrLaw c)
    (hb : SqTrAntiBudget (Fintype.card A) (Fintype.card D) m Q s r K H δ U C)
    (T : Finset W) :
    SqPrProb (SqTrTuple (D:=D) (A:=A) s r K H δ m T c) ≤
      Real.exp ((m:ℝ)*(Fintype.card A*C)) * (4/(Q:ℝ)^m)^T.card := by
  let V := Fintype.piFinset (fun _ : Fin m => SqPrGrid A U)
  have he (g : W → D → A × Ω) (h : SqTrTuple s r K H δ m T c g) :
      ∃ p ∈ V, SqTrTupleCode s r K H δ T c p g := by
    obtain ⟨v,hv,hn⟩ := h
    exact ⟨_,Fintype.mem_piFinset.mpr (hb.encoding hv),v,hv,rfl,hn⟩
  have hh (p : Fin m → A → Bool × ℕ) :=
    SqTrTupleCode_bound (H:=H) (D:=D) hc hb.scale hb.normalized hb.window hb.gram
      hb.freq hb.coord hb.width hb.decay T p
  refine (SqPrProb_union_le V (SqTrTupleCode (D:=D) s r K H δ T c) he
    (fun p _ => hh p)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold V
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (SqPrGrid_count hb.radius hb.cost) _

theorem SqTrTuple_law (hc : SqPrLaw c)
    (hb : SqTrAntiBudget (Fintype.card A) (Fintype.card D) m Q s r K H δ U C)
    (n : ℕ) :
    SqPrProb (fun g : W → D → A × Ω =>
      ∃ T : Finset W, n ≤ T.card ∧ SqTrTuple s r K H δ m T c g) ≤
      SqTrAntiCost (Fintype.card A) (Fintype.card W) n m Q C := by
  let V := (univ : Finset W).powersetCard n
  have hu (T : Finset W) (ht : T ∈ V) :
      SqPrProb (SqTrTuple (D:=D) (A:=A) s r K H δ m T c) ≤
      Real.exp ((m:ℝ)*(Fintype.card A*C)) * (4/(Q:ℝ)^m)^n := by
    simpa only [(mem_powersetCard.mp ht).2] using SqTrTuple_bound hc hb T
  have he : (V.card:ℝ) ≤ (Fintype.card W:ℝ)^n := by
    unfold V
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_le_pow (Fintype.card W) n
  refine (SqPrProb_union_le V _ ?_ hu).trans
    ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_)
  · rintro g ⟨T,ht,v,hv,hw⟩
    obtain ⟨Y,hy,hn⟩ := exists_subset_card_eq ht
    exact ⟨Y,mem_powersetCard.mpr ⟨subset_univ _,hn⟩,v,hv,fun i hi => hw i (hy hi)⟩
  · rw [SqTrAntiCost,mul_pow,mul_left_comm]

end





section
open Finset
open scoped Classical RealInnerProductSpace

variable {ι J I D : Type*} [Fintype ι] [Fintype D]
    {R : J → ι → ℤ} {s r δ K M H U C C₀ : ℝ} {m n B Q Z : ℕ}

lemma SqTr_word_dilate (hB : 0 < (B:ℝ)) (x : SqAnKer R) (w : D → SqMdDraw ι B) :
    s * SqPrWord SqPrDifference w (SqAnDilation M x) =
      M * (s/B * SqAnDot (SqAnWord w) (fun j => x.val j)) := by
  rw [SqAnWord_real hB,← mul_assoc (s/B),div_mul_cancel₀ _ hB.ne']
  change s * SqPrEval (fun i => (w i).1) (fun i => SqPrDifference (w i).2)
    (fun j => M * x.val j) = _
  rw [SqPrEval_scale,mul_left_comm]

theorem SqTr_bad_tuple (hB : 0 < (B:ℝ)) (hrob : SqAnRealRobust R Z C₀)
    (hc : 0 < C₀) (hM : 0 ≤ M) (hg : K*C₀ ≤ M^2)
    (hr : 0 < r) (hz : (m:ℝ)*(s^2*M^2) ≤ Z*r^2)
    (w : I → D → SqMdDraw ι B) (h : ¬ SqTrNoBox R (SqAnWord ∘ w) (s/B) δ n m) :
    ∃ T : Finset I, n ≤ T.card ∧ SqTrTuple s r K (M^2) (M*δ) m T SqPrDifference w := by
  unfold SqTrNoBox at h
  push Not at h
  obtain ⟨x,hx,T,hn,hw,_⟩ := h
  obtain ⟨S,hS,he⟩ := SqAnDilation_delete hx hr
    (by simpa only [Fintype.card_fin] using hz :
      (Fintype.card (Fin m):ℝ)*(s^2*M^2) ≤ Z*r^2)
  refine ⟨T,hn,fun j => SqAnDilation M (x j),⟨fun j => ?_,
    Sᶜ,SqAnDilation_gram hx hrob hc hg S hS,he⟩,fun i hi j => ?_⟩
  · rw [SqAnDilation_sq,hx.1 j,one_pow,mul_one]
  · rw [SqTr_word_dilate hB,abs_mul,abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (hw i hi j) hM

variable [Fintype I] [DecidableEq ι] [DecidableEq I] [DecidableEq D] [Nonempty ι] [Nonempty D]

theorem SqTr_no_box_law (hB : 2 ≤ B) (hrob : SqAnRealRobust R Z C₀)
    (hc : 0 < C₀) (hM : 0 ≤ M) (hg : K*C₀ ≤ M^2)
    (hr : 0 < r) (hz : (m:ℝ)*(s^2*M^2) ≤ Z*r^2)
    (hb : SqTrAntiBudget (Fintype.card ι) (Fintype.card D) m Q s r K (M^2) (M*δ) U C)
    (n : ℕ) :
    SqPrProb (fun w : I → D → SqMdDraw ι B =>
      ¬ SqTrNoBox R (SqAnWord ∘ w) (s/B) δ n m) ≤
      SqTrAntiCost (Fintype.card ι) (Fintype.card I) n m Q C := by
  let : Nonempty (Fin B) := ⟨⟨0,by omega⟩⟩
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  exact (SqPrProb_mono (SqTr_bad_tuple hB' hrob hc hM hg hr hz)).trans
    (SqTrTuple_law (SqPr_smooth_law hB) hb n)

end




section
open Filter

noncomputable def SqTrWindow (m Q : ℕ) : ℝ := 1/(2*m*(Q:ℝ)^2)
noncomputable def SqTrCoord (m Q : ℕ) : ℝ := 1/((m:ℝ)*Q)
noncomputable def SqTrNetWidth (m Q q : ℕ) : ℝ := 2*m*(Q:ℝ)^2*q
noncomputable def SqTrNetCost (R : ℕ) : ℝ := 8 * Real.log R

variable {m Q q d R n N Z : ℕ} {s : ℝ}

theorem SqTr_freq_eventually (m : ℕ) :
    ∀ᶠ Q : ℕ in atTop, 64*m*Real.log Q ≤ (Q:ℝ) := by
  have he := (Real.isLittleO_pow_log_id_atTop (n:=1)).bound
    (by positivity : 0 < 1 / (64*(m:ℝ)+1))
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually he] with Q hq hh
  have hl := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ Q)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one, id_eq, abs_of_nonneg hl,
    abs_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at hh
  linarith only [hh,hl]

lemma SqTr_freq_bound (hq : 0 < Q) (h : 64*m*Real.log Q ≤ (Q:ℝ)) :
    Real.exp (-(Q:ℝ)/64) ≤ 1/(Q:ℝ)^m := by
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
  rw [one_div, ← Real.exp_log (pow_pos hq' m),← Real.exp_neg,Real.log_pow]
  exact Real.exp_le_exp.mpr (by linarith)

lemma SqTr_grid_entropy (hr : 4 ≤ R) (hm : m ≤ R) (hQ : Q ≤ R) (hq : q ≤ R) :
    2*(1+SqTrNetWidth m Q q) ≤ Real.exp (SqTrNetCost R - 1) := by
  have hr' : (4:ℝ) ≤ R := by exact_mod_cast hr
  have hR : (0:ℝ) < R := by linarith
  have h1 : (1:ℝ) ≤ R := by linarith
  have hu : SqTrNetWidth m Q q ≤ 2*(R:ℝ)^4 := by
    refine le_trans ?_ (le_of_eq (show 2*(R:ℝ)*R^2*R = 2*(R:ℝ)^4 by ring))
    unfold SqTrNetWidth
    gcongr
  have hw : 2*(1+SqTrNetWidth m Q q) ≤ (R:ℝ)^7 := by
    have hh : (6:ℝ) ≤ (R:ℝ)^3 :=
      (show (6:ℝ) ≤ 4^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hr' _)
    rw [show (R:ℝ)^7 = (R:ℝ)^3 * (R:ℝ)^4 by ring]
    linarith only [hu,one_le_pow₀ (n:=4) h1,
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (R:ℝ)^4)]
  have he : Real.exp 1 ≤ R := by linarith [Real.exp_one_lt_three]
  rw [SqTrNetCost,Real.exp_sub,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log hR,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul hw he (Real.exp_pos _).le (by positivity)).trans_eq (pow_succ (R:ℝ) 7).symm

lemma SqTr_delete_budget (hm : 0 < m) (hq : 0 < Q)
    (hz : (m:ℝ)^3*s^2*(Q:ℝ)^4 ≤ Z) :
    (m:ℝ)*(s^2*(Q:ℝ)^2) ≤ Z*(SqTrCoord m Q)^2 := by
  unfold SqTrCoord
  field_simp
  linarith only [hz]

theorem SqTr_anti_numeric (hr : 4 ≤ R) (hm : 0 < m) (hm' : m ≤ R)
    (hQ : 0 < Q) (hQ' : Q ≤ R) (hq : 0 < q) (hq' : q ≤ R)
    (hs : 0 < s) (hscale : q*s^2 = (d:ℝ))
    (hf : 64*m*Real.log Q ≤ (Q:ℝ)) :
    SqTrAntiBudget d q m Q s (SqTrCoord m Q) Q ((Q:ℝ)^2) (Q*SqTrWindow m Q)
      (SqTrNetWidth m Q q) (SqTrNetCost R) := by
  refine ⟨hs,hscale,by unfold SqTrWindow; positivity,by positivity,hQ,?_,?_,
    SqTr_freq_bound hQ hf,by unfold SqTrNetWidth; positivity,?_,
    SqTr_grid_entropy hr hm' hQ' hq'⟩
  · unfold SqTrCoord
    field_simp
    exact le_rfl
  · unfold SqTrWindow
    field_simp
    exact le_rfl
  · unfold SqTrWindow SqTrNetWidth
    field_simp
    exact_mod_cast hq

end


section
open Finset
open scoped Classical

variable {m Q q d R n N Z : ℕ}

lemma SqTr_anti_pay (hr : 4 ≤ R) (hQ : 0 < Q) (hN : N ≤ R^2001)
    (hfreq : R^4000 ≤ Q^m) :
    (R:ℝ)^8*(N*(4/(Q:ℝ)^m)) ≤ 1/(R:ℝ)^1000 := by
  have hr' : (4:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : (1:ℝ) ≤ R := by linarith
  have h0 : (0:ℝ) < R := by linarith
  have hfreq' : (R:ℝ)^4000 ≤ (Q:ℝ)^m := by exact_mod_cast hfreq
  have hn : (N:ℝ) ≤ (R:ℝ)^2001 := by exact_mod_cast hN
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (R:ℝ)^8*(R^2001*R)*R^1000 := by gcongr
    _ ≤ (R:ℝ)^4000 := by
      rw [← pow_succ,← pow_add,← pow_add]
      exact pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := hfreq'

theorem SqTr_anti_decay (hr : 4 ≤ R) (hQ : 0 < Q) (hN : N ≤ R^2001)
    (hfreq : R^4000 ≤ Q^m) (hd : m*d ≤ n) (hn : 0 < n) :
    SqTrAntiCost d N n m Q (SqTrNetCost R) ≤ 1/(R:ℝ)^1000 := by
  have hR : (4:ℝ) ≤ R := by exact_mod_cast hr
  have h1 : (1:ℝ) ≤ R := by linarith
  have h0 : (0:ℝ) < R := by linarith
  have hl := Real.log_nonneg h1
  have he : Real.exp ((m:ℝ)*(d*SqTrNetCost R)) ≤ ((R:ℝ)^8)^n := by
    have hc : (m:ℝ)*d ≤ n := by exact_mod_cast hd
    rw [SqTrNetCost,← Real.exp_log (pow_pos h0 8),← Real.exp_nat_mul,Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hc hl]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((N:ℝ)*(4/(Q:ℝ)^m))^n)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (SqTr_anti_pay hr hQ hN hfreq) _).trans
    (pow_le_of_le_one (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity)) hn.ne')

variable {ι J I D : Type*} [Fintype ι] [Fintype D] [Fintype I] [DecidableEq ι]
    [DecidableEq I] [DecidableEq D] [Nonempty ι] [Nonempty D]
    {rel : J → ι → ℤ} {s C : ℝ} {B : ℕ}


theorem SqTr_no_box_numeric (hR : 4 ≤ R) (hB : 2 ≤ B) (hrob : SqAnRealRobust rel Z C)
    (hc : 0 < C) (hC : C ≤ Q)
    (hm : 0 < m) (hm' : m ≤ R) (hQ : 0 < Q) (hQ' : Q ≤ R)
    (hq : Fintype.card D ≤ R) (hs : 0 < s) (hscale : Fintype.card D*s^2 = (Fintype.card ι:ℝ))
    (hf : 64*m*Real.log Q ≤ (Q:ℝ)) (hz : (m:ℝ)^3*s^2*(Q:ℝ)^4 ≤ Z)
    (hN : Fintype.card I ≤ R^2001) (hfreq : R^4000 ≤ Q^m)
    (hd : m*Fintype.card ι ≤ n) (hn : 0 < n) :
    SqPrProb (fun w : I → D → SqMdDraw ι B =>
      ¬ SqTrNoBox rel (SqAnWord ∘ w) (s/B) (SqTrWindow m Q) n m) ≤ 1/(R:ℝ)^1000 := by
  have hg : (Q:ℝ)*C ≤ (Q:ℝ)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hC (by positivity)
  have he := SqTr_anti_numeric hR hm hm' hQ hQ' Fintype.card_pos hq hs hscale hf
  exact (SqTr_no_box_law hB hrob hc (by positivity) hg (by unfold SqTrCoord; positivity)
    (SqTr_delete_budget hm hQ hz) he n).trans (SqTr_anti_decay hR hQ hN hfreq hd hn)

end
