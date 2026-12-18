import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part002

section
open Finset
open scoped BigOperators Classical

section

variable {I : Type*}

lemma SqMdProd_lower (s : Finset I) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (1 + ∑ i ∈ s, x i) ≤ (∏ i ∈ s, (1 + x i)) ∧
    (∑ i ∈ s, x i)^2 - (∑ i ∈ s, (x i)^2) ≤ 2 * ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, prod_insert hi]
    have hm := mul_le_mul_of_nonneg_left ih.1 (hx i)
    have hs : 0 ≤ x i * ∑ j ∈ s, x j :=
      mul_nonneg (hx i) (sum_nonneg fun j _ => hx j)
    constructor <;> linarith [ih.1, ih.2, hx i]

lemma SqMdProd_quartic [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (hs : (∑ i, x i) = t^2/4) (hm : ∀ i, x i ≤ t^2/16) :
    t^4 ≤ 64 * ∏ i, (1 + x i) := by
  have he : (∑ i, x i ^2) ≤ (t^2/16) * ∑ i, x i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hm i) (hx i))
  have hl := (SqMdProd_lower univ x hx).2
  rw [hs] at he hl
  linarith [show 0 ≤ t^4 by positivity]

lemma SqMdProd_decay [Fintype I] (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (hs : (∑ i, x i) = t^2/4)
    (hm : ∀ i, x i ≤ t^2/16) (hd : ∀ i, y i ^ 2 * (1 + x i) ≤ 1) :
    (∏ i, y i) * t^2 ≤ 8 := by
  have hp := SqMdProd_quartic x hx t hs hm
  have hh : (∏ i, y i)^2 * (∏ i, (1 + x i)) ≤ 1 := by
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_le_one₀
    · exact fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hx i])
    · exact fun i _ => hd i
  have hg : ((∏ i, y i) * t^2)^2 ≤ 8^2 := by
    linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (∏ i, y i))]
  exact le_of_sq_le_sq hg (by norm_num)

variable [Fintype I] {B : ℕ}

def SqMdLin {A : Type*} [AddCommGroup A] (a : I → A) (u : I → Fin B) : A :=
  ∑ i, (u i).val • a i

lemma SqMdLin_coe (a : I → ℝ) (u : I → Fin B) :
    ((SqMdLin a u : ℝ) : UnitAddCircle) = SqMdLin (fun i => (a i : UnitAddCircle)) u := by
  unfold SqMdLin
  simp only [← AddCircle.coe_nsmul]
  exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) _ _

lemma SqMdLin_nsmul {A : Type*} [AddCommGroup A] (k : ℕ) (v : I → A) (u : I → Fin B) :
    k • SqMdLin v u = SqMdLin (fun i => k • v i) u := by
  rw [SqMdLin, smul_sum, SqMdLin]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem SqMdLin_char [DecidableEq I] (v : I → UnitAddCircle) (B : ℕ) :
    (𝔼 u : I → Fin B, SqMdE (SqMdLin v u)) = ∏ i, SqMdDir B (v i) := by
  simp only [SqMdLin, SqMdE_sum]
  exact SqMdExpectPi (fun i (u : Fin B) => SqMdE (u.val • v i))

lemma SqMdLin_freq [DecidableEq I] (a : I → ℝ) (c : ℝ) (k B : ℕ) :
    SqMdFreq (fun u : I → Fin B => ((SqMdLin a u - c : ℝ) : UnitAddCircle)) k =
      ∏ i, ‖SqMdDir B (k • (a i : UnitAddCircle))‖ := by
  simp only [SqMdFreq, AddCircle.coe_sub, smul_sub, SqMdE_sub, SqMdLin_coe, SqMdLin_nsmul]
  rw [← expect_mul, norm_mul, ← SqMdE_neg, SqMdE_norm, mul_one, SqMdLin_char, norm_prod]

lemma SqMdShort_digit {z : ℝ} {k : ℕ} (hk : k ≤ B)
    (hz : |(B:ℝ)*z| ≤ 1/2) :
    (B * ‖k • (z : UnitAddCircle)‖)^2 / 4 = ((k:ℝ)^2 / 4) * ((B:ℝ)*z)^2 := by
  have hh : (k:ℝ) * |z| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hz
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (abs_nonneg _)).trans hz
  have he : |k • z| = (k:ℝ) * |z| := by rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← AddCircle.coe_nsmul, SqMdShort (he.trans_le hh), he, mul_pow, mul_pow, sq_abs]
  ring



theorem SqMdLin_flat [DecidableEq I] {a : I → ℝ} (hB : 2 ≤ B)
    (hs : (∑ i, ((B:ℝ) * a i)^2) = 1) (hm : ∀ i, |(B:ℝ) * a i| ≤ 1/2)
    (c : ℝ) {k : ℕ} (hk : k ≤ B) :
    SqMdFreq (fun u : I → Fin B => ((SqMdLin a u - c : ℝ) : UnitAddCircle)) k * (k:ℝ)^2 ≤ 8 := by
  rw [SqMdLin_freq]
  let x (i : I) := (k:ℝ)^2 / 4 * ((B:ℝ) * a i)^2
  apply SqMdProd_decay x _ (fun i => by unfold x; positivity)
  · unfold x
    rw [← mul_sum, hs, mul_one]
  · intro i
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hm i) 2
    rw [sq_abs] at hh
    unfold x
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℝ))]
  · intro i
    have hd := SqMdDir_decay hB (k • (a i : UnitAddCircle))
    rw [SqMdShort_digit hk (hm i)] at hd
    exact hd

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {B : ℕ} {r : ℝ}

lemma SqMdDiameter (D : Finset (Fin B)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ D, ∀ j ∈ D, (j.val : ℝ) - i.val ≤ t) :
    (D.card : ℝ) ≤ t + 1 := by
  rcases D.eq_empty_or_nonempty with rfl | hn
  · simp; linarith
  obtain ⟨i,hi,hmin⟩ := D.exists_min_image Fin.val hn
  obtain ⟨j,hj,hmax⟩ := D.exists_max_image Fin.val hn
  have hh : D.card ≤ (Icc i.val j.val).card :=
    card_le_card_of_injOn Fin.val
      (fun x hx => mem_Icc.mpr ⟨hmin x hx, hmax x hx⟩) Fin.val_injective.injOn
  rw [Nat.card_Icc] at hh
  have hb : (D.card : ℝ) ≤ (j.val + 1 : ℝ) - i.val := by
    have := Nat.cast_le (α := ℝ) |>.mpr hh
    rwa [Nat.cast_sub (by have := hmin j hj; omega), Nat.cast_add, Nat.cast_one] at this
  linarith [h i hi j hj]

lemma SqMdOne_digit (hB : 0 < B) (hr : 0 ≤ r) {z : ℝ}
    (hz : 1/2 ≤ |(B:ℝ) * z|) (c : ℝ) :
    (𝔼 i : Fin B, SqMdInd (|i.val • z - c| ≤ r)) ≤ 4 * r + 1 / B := by
  have hp : (0:ℝ) < B := by exact_mod_cast hB
  have hd : ∀ i : Fin B, |i.val • z - c| ≤ r →
      ∀ j : Fin B, |j.val • z - c| ≤ r → (j.val : ℝ) - i.val ≤ 4 * B * r := by
    intro i hi j hj
    have hu := abs_sub (j.val • z - c) (i.val • z - c)
    rw [sub_sub_sub_cancel_right, nsmul_eq_mul, nsmul_eq_mul, ← sub_mul, abs_mul] at hu
    have he : |(j.val:ℝ) - i.val| * |z| ≤ 2*r := by
      rw [nsmul_eq_mul] at hi hj
      linarith
    rw [abs_mul, abs_of_pos hp] at hz
    linarith [mul_le_mul_of_nonneg_right hz (abs_nonneg ((j.val:ℝ) - i.val)),
      mul_le_mul_of_nonneg_left he hp.le, le_abs_self ((j.val:ℝ) - i.val)]
  rw [SqMdInd_card, Fintype.card_fin, div_le_iff₀ hp]
  refine (SqMdDiameter _ (by positivity : 0 ≤ 4 * (B:ℝ) * r)
    (fun i hi j hj => hd i (mem_filter.mp hi).2 j (mem_filter.mp hj).2)).trans ?_
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact le_of_eq (by ring)

variable {I : Type*} [Fintype I] {a : I → ℝ}

lemma SqMdSingle_heavy [DecidableEq I] (hB : 0 < B) (hr : 0 ≤ r) (i : I) (hi : 1/2 ≤ |(B:ℝ) * a i|)
    (c : ℝ) :
    (𝔼 u : I → Fin B, SqMdInd (|SqMdLin a u - c| ≤ r)) ≤ 4 * r + 1 / B := by
  have : NeZero B := ⟨hB.ne'⟩
  rw [SqMdReplace i]
  apply expect_le univ_nonempty
  intro u _
  let y := ∑ j ∈ univ.erase i, (u j).val • a j
  have he (v : Fin B) : SqMdLin a (Function.update u i v) - c = v.val • a i - (c-y) := by
    rw [SqMdLin, SqMdSum_update (fun j (b : Fin B) => b.val • a j)]
    unfold y
    abel
  simp_rw [he]
  exact SqMdOne_digit hB hr hi _

lemma SqMdInterval_cutoff (hB : 0 < B) (hr : 0 ≤ r) (hs : 16 * (r + 1 / B) ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ 16 * N * r ≤ 1 ∧ 1 / (N:ℝ) ≤ 32 * (r + 1 / B) := by
  have hp : (0:ℝ) < B := by exact_mod_cast hB
  let d := 16 * (r + 1 / B)
  have hd : 0 < d := by unfold d; positivity
  let N := ⌊1 / d⌋₊
  have hn : 0 < N := Nat.floor_pos.mpr ((le_div_iff₀ hd).mpr (by simpa [d] using hs))
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h₁ : (N:ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
  have h₂ : 1 / d < (N:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨N,hn,?_,?_,?_⟩
  · refine Nat.cast_le (α := ℝ) |>.mp (h₁.trans ((div_le_iff₀ hd).mpr ?_))
    have hh : (1:ℝ)/B ≤ d := by unfold d; linarith [show (0:ℝ) < 1 / B by positivity]
    linarith [(div_le_iff₀ hp).mp hh]
  · have hh : 16*r ≤ d := by unfold d; linarith [show (0:ℝ) < 1 / B by positivity]
    linarith [(le_div_iff₀ hd).mp h₁, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
    have hh := (div_lt_iff₀ hd).mp h₂
    have hc := mul_le_mul_of_nonneg_right hn' hd.le
    unfold d at hh hc
    linarith

theorem SqMdSingle_unit [DecidableEq I] (hB : 2 ≤ B) (hr : 0 ≤ r) (hs : (∑ i, ((B:ℝ) * a i)^2) = 1)
    (c : ℝ) : (𝔼 u : I → Fin B, SqMdInd (|SqMdLin a u - c| ≤ r)) ≤
      16384 * (r + 1 / B) := by
  have hb : 0 < B := by omega
  have : NeZero B := ⟨hb.ne'⟩
  have hh : (0:ℝ) < 1 / B := by positivity
  by_cases hu : 16 * (r + 1 / B) ≤ 1
  · by_cases hm : ∀ i, |(B:ℝ)*a i| ≤ 1/2
    · obtain ⟨N,hn,hN,h₁,h₂⟩ := SqMdInterval_cutoff hb hr hu
      refine (SqMdFejer hn (fun u : I → Fin B => SqMdLin a u - c) _ ?_ ?_).trans ?_
      · intro w hw
        exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans h₁
      · exact fun k hk => SqMdLin_flat hB hs hm c (hk.le.trans hN)
      · rw [show (384:ℝ) / N = 384 * (1/N) by ring]
        linarith
    · push Not at hm
      obtain ⟨i,hi⟩ := hm
      exact (SqMdSingle_heavy hb hr i hi.le c).trans (by linarith)
  · exact expect_le univ_nonempty fun _ _ => (SqMdInd_le _).trans (by linarith)

lemma SqMdLin_div (a : I → ℝ) (u : I → Fin B) (S : ℝ) :
    SqMdLin (fun i => a i / S) u = SqMdLin a u / S := by
  simp only [SqMdLin, nsmul_eq_mul, sum_div, mul_div_assoc]



theorem SqMdSingle [DecidableEq I] (hB : 2 ≤ B) (hr : 0 ≤ r) {S : ℝ} (hS : 0 < S)
    (hs : (∑ i, ((B:ℝ)*a i)^2) = S^2) (c : ℝ) :
    (𝔼 u : I → Fin B, SqMdInd (|SqMdLin a u - c| ≤ r)) ≤
      16384 * (r / S + 1 / B) := by
  have hu : (∑ i, ((B:ℝ) * (a i / S))^2) = 1 := by
    simp only [← mul_div_assoc, div_pow, ← sum_div, hs, div_self (by positivity : S^2 ≠ 0)]
  refine le_trans ?_ (SqMdSingle_unit hB (div_nonneg hr hS.le)
    (a := fun i => a i / S) hu (c/S))
  apply expect_le_expect
  intro u _
  rw [SqMdLin_div, ← sub_div, abs_div, abs_of_pos hS]
  exact SqMdInd_mono fun hw => div_le_div_of_nonneg_right hw hS.le

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I Ω : Type*} [Fintype I] [Fintype Ω] {B : ℕ}

noncomputable def SqMdEnergy (B : ℕ) (a : I → ℝ) : ℝ := ∑ i, ((B:ℝ) * a i)^2

noncomputable def SqMdScale (B : ℕ) (a : I → ℝ) : ℝ := Real.sqrt (SqMdEnergy B a)

lemma SqMdScale_nonneg (B : ℕ) (a : I → ℝ) : 0 ≤ SqMdScale B a := Real.sqrt_nonneg _

lemma SqMdScale_sq (B : ℕ) (a : I → ℝ) : (SqMdScale B a)^2 = SqMdEnergy B a :=
  Real.sq_sqrt (by unfold SqMdEnergy; positivity)

lemma SqMdEps_mean (hB : 0 < B) (t : ℝ) :
    (𝔼 d : Fin B × Fin B, SqMdEps d • t) = 0 := by
  have : NeZero B := ⟨hB.ne'⟩
  rw [SqMdExpectProd]
  simp only [SqMdEps, sub_smul, expect_sub_distrib, Fintype.expect_const, sub_self]

lemma SqMdEps_sq (d : Fin B × Fin B) (t : ℝ) :
    (SqMdEps d • t)^2 ≤ ((B:ℝ)*t)^2 := by
  have h₁ : (d.1.val:ℝ) ≤ B := by exact_mod_cast d.1.isLt.le
  have h₂ : (d.2.val:ℝ) ≤ B := by exact_mod_cast d.2.isLt.le
  have h : |(SqMdEps d : ℝ)| ≤ B := by
    simp only [SqMdEps, Int.cast_sub, Int.cast_natCast, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d.1.val, Nat.cast_nonneg (α := ℝ) d.2.val]
  rw [zsmul_eq_mul, sq_le_sq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem SqMdFix_second [DecidableEq I] (hB : 0 < B) (a : I → ℝ) :
    (𝔼 d : I → Fin B × Fin B, (SqMdFix a d)^2) ≤ SqMdEnergy B a := by
  have : NeZero B := ⟨hB.ne'⟩
  unfold SqMdFix
  rw [SqMdSecond (fun i (d : Fin B × Fin B) => SqMdEps d • a i)
    (fun _ => SqMdEps_mean hB _)]
  exact sum_le_sum fun i _ => expect_le univ_nonempty fun d _ => SqMdEps_sq d _

lemma SqMdFix_pair (a : I → ℝ) (u v : I → Fin B) :
    SqMdFix a (fun i => (u i,v i)) = SqMdLin a u - SqMdLin a v := by
  simp only [SqMdFix, SqMdLin, SqMdEps, sub_smul, natCast_zsmul, sum_sub_distrib]

lemma SqMdFix_zero (hB : 0 < B) {a : I → ℝ} (hz : SqMdEnergy B a = 0)
    (d : I → Fin B × Fin B) : SqMdFix a d = 0 := by
  have h : ∀ i, a i = 0 := by
    intro i
    have hh := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ i)
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hh)).resolve_left (by positivity)
  simp only [SqMdFix, h, smul_zero, sum_const_zero]

lemma SqMdSingle_center [DecidableEq I] (hB : 0 < B) (a : I → ℝ) :
    ∃ c : ℝ, (𝔼 u : I → Fin B, SqMdInd (1/4 ≤ |SqMdLin a u - c|)) ≤
      16 * SqMdEnergy B a := by
  have : NeZero B := ⟨hB.ne'⟩
  have hs := SqMdFix_second hB a
  rw [SqMdUnpair] at hs
  simp only [SqMdFix_pair] at hs
  rw [expect_comm] at hs
  obtain ⟨v, _, hv⟩ := exists_le_of_expect_le univ_nonempty hs
  refine ⟨SqMdLin a v, ?_⟩
  have ht := SqMdChebyshev (fun u : I → Fin B => SqMdLin a u - SqMdLin a v)
    (by norm_num : (0:ℝ) ≤ 1/4)
  linarith



theorem SqMdProduct_event {Λ : Type*} [Fintype Λ] (P : Ω → Prop) (Q : Ω → Λ → Prop)
    {A D : ℝ} (hP : (𝔼 u, SqMdInd (P u)) ≤ A)
    (hQ : ∀ u, (𝔼 v, SqMdInd (Q u v)) ≤ D) (hD : 0 ≤ D) :
    (𝔼 u, 𝔼 v, SqMdInd (P u ∧ Q u v)) ≤ A * D := by
  simp only [SqMdInd_and, ← mul_expect]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP hD)
  rw [expect_mul]
  exact expect_le_expect fun u _ => mul_le_mul_of_nonneg_left (hQ u) (SqMdInd_nonneg _)



theorem SqMdPair_tail (Y : Ω → ℝ) {r c A D : ℝ} (hr : r ≤ 1/2)
    (ht : (𝔼 u, SqMdInd (1/4 ≤ |Y u - c|)) ≤ A)
    (hi : ∀ z, (𝔼 v, SqMdInd (|Y v - z| ≤ r)) ≤ D) (hd : 0 ≤ D) :
    (𝔼 u, 𝔼 v, SqMdInd (|1 - (Y u - Y v)| ≤ r)) ≤ 2 * (A * D) := by
  let P (u : Ω) := 1/4 ≤ |Y u - c|
  let Q (u v : Ω) := |1 - (Y u - Y v)| ≤ r
  have h₁ (u : Ω) : (𝔼 v, SqMdInd (Q u v)) ≤ D := by
    have he (v : Ω) : 1 - (Y u - Y v) = Y v - (Y u - 1) := by ring
    simp only [Q, he]
    exact hi _
  have h₂ (v : Ω) : (𝔼 u, SqMdInd (Q u v)) ≤ D := by
    have he (u : Ω) : |1 - (Y u - Y v)| = |Y u - (1 + Y v)| := by
      rw [← abs_neg, show -(1 - (Y u - Y v)) = Y u - (1 + Y v) by ring]
    simp only [Q, he]
    exact hi _
  have ha := SqMdProduct_event P Q ht h₁ hd
  have hb := SqMdProduct_event P (fun v u => Q u v) ht h₂ hd
  rw [expect_comm] at hb
  rw [two_mul]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro u _
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro v _
  by_cases h : Q u v
  · have hh : P u ∨ P v := by
      unfold Q at h
      unfold P
      by_contra! hne
      linarith [abs_le.mp h, abs_lt.mp hne.1, abs_lt.mp hne.2]
    rcases hh with hu | hv
    · exact le_add_of_le_of_nonneg (SqMdInd_mono fun hu' => ⟨hu,hu'⟩) (SqMdInd_nonneg _)
    · exact le_add_of_nonneg_of_le (SqMdInd_nonneg _) (SqMdInd_mono fun hv' => ⟨hv,hv'⟩)
  · rw [show SqMdInd (|1 - (Y u - Y v)| ≤ r) = 0 from SqMdInd_zero h]
    exact add_nonneg (SqMdInd_nonneg _) (SqMdInd_nonneg _)


lemma SqMdSmall_scale_cost {S r δ u : ℝ} (hS : 0 < S) (hS' : S ≤ 1) (hr : 0 ≤ r)
    (hd : 0 ≤ δ) (hu : 0 ≤ u) :
    2 * (16 * S^2 * (16384 * ((r + δ*S)/S + u))) ≤ 524288 * (r + δ + u) := by
  calc
    _ = 524288 * (S*r + S^2 * (δ + u)) := by field_simp; ring
    _ ≤ _ := by
      have hh : S^2 ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hh (add_nonneg hd hu),
        mul_le_mul_of_nonneg_right hS' hr]

theorem SqMdFix_slab [DecidableEq I] (hB : 2 ≤ B) (a : I → ℝ) {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ δ) :
    (𝔼 d : I → Fin B × Fin B, SqMdInd (|1 - SqMdFix a d| ≤ r + δ * SqMdScale B a)) ≤
      524288 * (r + δ + 1 / B) := by
  have hb : 0 < B := by omega
  have : NeZero B := ⟨hb.ne'⟩
  let S := SqMdScale B a
  have hs : 0 ≤ S := SqMdScale_nonneg _ _
  have he : SqMdEnergy B a = S^2 := (SqMdScale_sq _ _).symm
  have hu : (0:ℝ) < 1 / B := by positivity
  by_cases hl : 1 ≤ S
  · have hi := SqMdSingle hB (add_nonneg hr (mul_nonneg hd hs)) (zero_lt_one.trans_le hl)
      (a := a) he
    rw [SqMdUnpair]
    simp only [SqMdFix_pair]
    apply expect_le univ_nonempty
    intro u _
    have h₁ (v : I → Fin B) : 1 - (SqMdLin a u - SqMdLin a v) =
        SqMdLin a v - (SqMdLin a u - 1) := by ring
    simp_rw [h₁]
    refine (hi _).trans ?_
    have h₂ : (r + δ * S)/S ≤ r + δ :=
      (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr (by nlinarith)
    linarith
  by_cases hw : 1/2 ≤ r + δ * S
  · apply expect_le univ_nonempty
    intro d _
    exact (SqMdInd_le _).trans (by nlinarith)
  by_cases hz : S = 0
  · have h₀ : SqMdEnergy B a = 0 := by rw [he, hz]; norm_num
    apply expect_le univ_nonempty
    intro d _
    rw [SqMdFix_zero hb h₀ d, sub_zero, abs_one, SqMdInd_zero (by change ¬1 ≤ r + δ*S; linarith)]
    positivity
  have hS := lt_of_le_of_ne hs (Ne.symm hz)
  obtain ⟨c,hc⟩ := SqMdSingle_center hb a
  rw [he] at hc
  rw [SqMdUnpair]
  simp only [SqMdFix_pair]
  have hi := SqMdSingle hB (add_nonneg hr (mul_nonneg hd hs)) hS (a := a) he
  exact (SqMdPair_tail (SqMdLin a) (not_le.mp hw).le hc hi (by positivity)).trans
    (SqMdSmall_scale_cost hS (not_le.mp hl).le hr hd hu.le)


theorem SqMdSlab [DecidableEq I] (hB : 2 ≤ B) (a : I → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (𝔼 d : I → Fin B × Fin B, SqMdInd (|1 - SqMdFix a d| ≤ r)) ≤ 524288 * (r + 1 / B) := by
  simpa only [zero_mul, add_zero] using SqMdFix_slab hB a hr (le_refl 0)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
lemma SqMdShare_eq [DecidableEq I] (i j : I) (f : ι → ℝ) :
    (𝔼 w : I → ι, f (w i) / (∑ k, f (w k))) =
      (𝔼 w : I → ι, f (w j) / (∑ k, f (w k))) := by
  let e := Equiv.swap j i
  have he : Function.Involutive (fun w : I → ι => w ∘ e) := by
    intro w
    funext k
    simp [e]
  apply Fintype.expect_bijective _ he.bijective
  intro w
  have ht := Equiv.sum_comp e (fun k => f (w k))
  simp only [Function.comp_apply, show e j = i from Equiv.swap_apply_left _ _, ht]

lemma SqMdShare_coordinate [DecidableEq I] (i : I) (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (𝔼 w : I → ι, f (w i) / (∑ k, f (w k))) ≤ 1 / Fintype.card I := by
  have : Nonempty I := ⟨i⟩
  have hp : (0:ℝ) < Fintype.card I := by positivity
  rw [le_div_iff₀ hp, mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ j : I, 𝔼 w : I → ι, f (w j) / (∑ k, f (w k)) :=
      sum_congr rfl fun j _ => SqMdShare_eq i j f
    _ = 𝔼 w : I → ι, (∑ k, f (w k)) / (∑ k, f (w k)) := by
      rw [← expect_sum_comm]
      exact expect_congr rfl fun _ _ => (sum_div ..).symm
    _ ≤ 1 := by
      apply expect_le univ_nonempty
      intro w _
      rcases (sum_nonneg (s := univ) (fun k _ => hf (w k))).eq_or_lt with h | h
      · rw [← h, div_zero]; norm_num
      · rw [div_self h.ne']

theorem SqMdShare_split (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (𝔼 u : I → ι, 𝔼 v : J → ι, (∑ i, f (u i)) /
      ((∑ i, f (u i)) + (∑ j, f (v j)))) ≤
      (Fintype.card I:ℝ) / (Fintype.card I + (Fintype.card J:ℝ)) := by
  let g (w : I ⊕ J → ι) := (∑ i, f (w (Sum.inl i))) / (∑ k, f (w k))
  have hs : (𝔼 w, g w) ≤ (Fintype.card I:ℝ) / Fintype.card (I ⊕ J) := by
    unfold g
    simp only [sum_div, expect_sum_comm]
    have h := sum_le_sum (s := univ) (fun i _ =>
      SqMdShare_coordinate (Sum.inl (β := J) (α := I) i) f hf)
    simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one] using h
  rw [SqMdSplit, Fintype.card_sum, Nat.cast_add] at hs
  simpa only [g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hs

theorem SqMdShare_energy (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (B : ℕ) (a : ι → ℝ) :
    (𝔼 u : I → ι, 𝔼 v : J → ι,
      SqMdEnergy B (a ∘ u) / (SqMdEnergy B (a ∘ u) + SqMdEnergy B (a ∘ v))) ≤
      (Fintype.card I:ℝ) / (Fintype.card I + (Fintype.card J:ℝ)) :=
  SqMdShare_split I J (fun i => ((B:ℝ)*a i)^2) (fun _ => sq_nonneg _)

end

section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]



theorem SqMdShare_tail (U : Ω → ℝ) {A S b : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ S) (hb : 1 ≤ b)
    (hu : (𝔼 w, (U w)^2) ≤ A) :
    (𝔼 w, SqMdInd (S / b < |U w|)) ≤ 2*b^2 * (A / (A + S^2)) := by
  have hp : 0 < b := zero_lt_one.trans_le hb
  by_cases hz : A = 0
  · have hh := hu.trans hz.le
    have he := (expect_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (le_antisymm hh (by positivity))
    apply expect_le univ_nonempty
    intro w _
    have h₀ : U w = 0 := sq_eq_zero_iff.mp (he w (mem_univ w))
    rw [h₀, abs_zero, SqMdInd_zero (not_lt.mpr (div_nonneg hs hp.le))]
    positivity
  have hd : 0 < A + S^2 := by have : 0 < A := lt_of_le_of_ne hA (Ne.symm hz); positivity
  rw [← mul_div_assoc, le_div_iff₀ hd, expect_mul]
  have h (w : Ω) : SqMdInd (S / b < |U w|) * (A + S^2) ≤ A + b^2 * (U w)^2 := by
    by_cases hw : S / b < |U w|
    · rw [SqMdInd_one hw, one_mul]
      have he := pow_le_pow_left₀ hs ((div_lt_iff₀ hp).mp hw).le 2
      rw [mul_pow, sq_abs] at he
      linarith
    · rw [SqMdInd_zero hw, zero_mul]; positivity
  refine (expect_le_expect (s := univ) (fun w _ => h w)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hc : 1 ≤ b^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hc hA, mul_le_mul_of_nonneg_left hu (sq_nonneg b)]

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
  {b : ℕ} {D A : ℝ} {Y : Λ → ℤ}

omit [Nonempty Λ] in
lemma SqMdMod_other (X : Ω → ℤ) (P : Ω → Prop) (hP : (𝔼 u, SqMdInd (P u)) ≤ A)
    (hy : SqMdMod Y b D) (hd : 0 ≤ D) (c : ℤ) :
    (𝔼 u, 𝔼 v, SqMdInd (P u ∧ (b:ℤ) ∣ X u + Y v - c)) ≤ A / b + D := by
  let Q u v := (b:ℤ) ∣ X u + Y v - c
  have hh (u : Ω) : (𝔼 v, SqMdInd (Q u v)) ≤ 1 / b + D := by
    have he (v : Λ) : X u + Y v - c = Y v - (c - X u) := by abel
    simp only [Q, he]
    exact hy _
  have hp : (𝔼 u, SqMdInd (P u)) ≤ 1 := expect_le univ_nonempty fun _ _ => SqMdInd_le _
  refine (SqMdProduct_event P Q le_rfl hh (by positivity)).trans ?_
  rw [mul_add, ← mul_div_assoc, mul_one]
  exact add_le_add (div_le_div_of_nonneg_right hP (by positivity))
    (mul_le_of_le_one_left hd hp)

theorem SqMdMod_blocks (X : Ω → ℤ) (Y : Λ → ℤ) (hb : 0 < b)
    (U : Ω → ℝ) (V : Λ → ℝ) {r s A D : ℝ}
    (hu : (𝔼 u, SqMdInd (s < |U u|)) ≤ A)
    (hv : (𝔼 v, SqMdInd (|1 - V v| ≤ r + s)) ≤ D) (c : ℤ) :
    (𝔼 u, 𝔼 v, SqMdInd ((b:ℤ) ∣ X u + Y v - c ∧ |1 - (U u + V v)| ≤ r)) ≤
      (A + D) / b + (SqMdErr X b + SqMdErr Y b) := by
  have h₁ := SqMdMod_other X _ hu (SqMdMod_err Y hb) (SqMdErr_nonneg _ _) c
  have h₂ := SqMdMod_other Y _ hv (SqMdMod_err X hb) (SqMdErr_nonneg _ _) c
  rw [expect_comm] at h₂
  have hh (u : Ω) (v : Λ) :
      SqMdInd ((b:ℤ) ∣ X u + Y v - c ∧ |1 - (U u + V v)| ≤ r) ≤
      SqMdInd (s < |U u| ∧ (b:ℤ) ∣ X u + Y v - c) +
      SqMdInd (|1 - V v| ≤ r + s ∧ (b:ℤ) ∣ Y v + X u - c) := by
    by_cases h : s < |U u|
    · exact le_add_of_le_of_nonneg (SqMdInd_mono fun p => ⟨h,p.1⟩) (SqMdInd_nonneg _)
    · apply le_add_of_nonneg_of_le (SqMdInd_nonneg _)
      refine SqMdInd_mono fun p => ⟨?_, by rw [add_comm]; exact p.1⟩
      have ht := abs_add_le (1 - (U u + V v)) (U u)
      rw [show 1 - (U u + V v) + U u = 1 - V v by ring] at ht
      exact ht.trans (add_le_add p.2 (not_lt.mp h))
  have hs := expect_le_expect (s := univ) (fun u _ =>
    expect_le_expect (s := univ) (fun v _ => hh u v))
  simp only [expect_add_distrib] at hs
  rw [add_div]
  linarith

end

section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {B b : ℕ} {r : ℝ}



theorem SqMdJoint_fixed (hB : 2 ≤ B) (hb : 0 < b) (hr : 0 ≤ r)
    (z : I → ℝ) (w : J → ℝ) (X : (I → Fin B × Fin B) → ℤ)
    (Y : (J → Fin B × Fin B) → ℤ) (c : ℤ) :
    (𝔼 u, 𝔼 v, SqMdInd ((b:ℤ) ∣ X u + Y v - c ∧
        |1 - (SqMdFix z u + SqMdFix w v)| ≤ r)) ≤
      (2 * B^2 * (SqMdEnergy B z / (SqMdEnergy B z + SqMdEnergy B w)) +
        524288 * (r + 1 / B + 1 / B)) / b + (SqMdErr X b + SqMdErr Y b) := by
  have h : 0 < B := by omega
  have : NeZero B := ⟨h.ne'⟩
  have ht := SqMdShare_tail (fun u : I → Fin B × Fin B => SqMdFix z u)
    (show 0 ≤ SqMdEnergy B z by unfold SqMdEnergy; positivity) (SqMdScale_nonneg B w)
    (show 1 ≤ (B:ℝ) by exact_mod_cast h) (SqMdFix_second h z)
  rw [SqMdScale_sq] at ht
  have hs := SqMdFix_slab hB w hr (by positivity : 0 ≤ (1:ℝ) / B)
  simp only [one_div, inv_mul_eq_div] at hs ⊢
  exact SqMdMod_blocks X Y hb _ _ ht hs c

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

lemma SqMdAvg_cost (F R : U → V → ℝ) (e : U → ℝ) (f : V → ℝ)
    {t c A b X Y : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ∀ u v, F u v ≤ (c * R u v + t) / b + (e u + f v))
    (hr : (𝔼 u, 𝔼 v, R u v) ≤ A) (hx : (𝔼 u, e u) ≤ X) (hy : (𝔼 v, f v) ≤ Y) :
    (𝔼 u, 𝔼 v, F u v) ≤ (c * A + t) / b + (X + Y) := by
  have hh := expect_le_expect (s := univ) (fun u _ =>
    expect_le_expect (s := univ) (fun v _ => h u v))
  simp only [expect_add_distrib, ← expect_div, ← mul_expect, Fintype.expect_const] at hh
  exact hh.trans (add_le_add (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hr hc) _) hb) (add_le_add hx hy))

end

section

variable {I J ι A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype ι] [Nonempty ι] {B b C m a : ℕ} {γ r : ℝ} {ρ : ι → ℤ}

omit [Fintype ι] [Nonempty ι] [DecidableEq I] [DecidableEq J] in
lemma SqMdEval_split [AddCommGroup A] (f : ι → A) (u : I → ι) (v : J → ι)
    (d : I → Fin B × Fin B) (e : J → Fin B × Fin B) :
    SqMdEval f (fun k : I ⊕ J => (Sum.elim u v k, Sum.elim d e k)) =
      SqMdFix (f ∘ u) d + SqMdFix (f ∘ v) e := by
  simp only [SqMdEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, SqMdFix, Function.comp_apply]

noncomputable def SqMdSplitCost (B b d n : ℕ) (γ r : ℝ) : ℝ :=
  (2 * (B:ℝ)^2 * ((d:ℝ) / (d + (n:ℝ))) + 524288 * (r + 1 / B + 1 / B)) / b +
    (Real.exp (-(d * γ)) + Real.exp (-(n * γ)))

theorem SqMdJoint_word (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m) (hB : 2 ≤ B)
    (hb : 0 < b) (hc : b ≤ C) (hd : b ∣ m) (hr : 0 ≤ r) (z : ι → ℝ) (c : ℤ) :
    (𝔼 w : I ⊕ J → SqMdDraw ι B, SqMdInd ((b:ℤ) ∣ (a:ℤ) * SqMdEval ρ w - c ∧
        |1 - SqMdEval z w| ≤ r)) ≤ SqMdSplitCost B b (Fintype.card I) (Fintype.card J) γ r := by
  rw [SqMdUnpair, SqMdSplit]
  simp_rw [SqMdSplit (I := I) (J := J) (Ω := Fin B × Fin B), SqMdEval_split, mul_add]
  let X (u : I → ι) (d : I → Fin B × Fin B) := (a:ℤ) * SqMdFix (ρ ∘ u) d
  let Y (v : J → ι) (e : J → Fin B × Fin B) := (a:ℤ) * SqMdFix (ρ ∘ v) e
  exact SqMdAvg_cost _ _ (fun u => SqMdErr (X u) b) (fun v => SqMdErr (Y v) b)
    (show 0 ≤ 2*(B:ℝ)^2 by positivity) (show (0:ℝ) ≤ b by positivity)
    (fun u v => SqMdJoint_fixed hB hb hr (z ∘ u) (z ∘ v) (X u) (Y v) c)
    (SqMdShare_energy I J B z) (SqMdErr_average hs ha hB hb hc hd)
    (SqMdErr_average hs ha hB hb hc hd)

lemma SqMdSplitCost_le {d n : ℕ} (hB : 2 ≤ B) (hb : 0 < b) (hr : 0 ≤ r)
    (he : (d:ℝ) / (d + (n:ℝ)) ≤ 1 / (B:ℝ)^3)
    (hx : Real.exp (-(d * γ)) ≤ 1 / ((B:ℝ) * b))
    (hy : Real.exp (-(n * γ)) ≤ 1 / ((B:ℝ) * b)) :
    SqMdSplitCost B b d n γ r ≤ 2097152 * (r + 1 / B) / b := by
  have hp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have h₀ : (0:ℝ) < b := by exact_mod_cast hb
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (B:ℝ)^2 by positivity)
  rw [show 2*(B:ℝ)^2 * (1 / (B:ℝ)^3) = 2 * (1 / B) by field_simp] at ht
  have hu : 0 < (1:ℝ) / B := by positivity
  unfold SqMdSplitCost
  refine le_trans (add_le_add le_rfl (add_le_add hx hy)) ?_
  rw [← div_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) h₀.le

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {b m N : ℕ}

theorem SqMdProgress_mod (hb : 0 < b) (hm : Nat.Coprime b m) (hN : b^2 ≤ N) :
    SqMdMod (fun u : Fin N => (m:ℤ)*u.val) b (1/b) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have : NeZero N := ⟨hn.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  apply SqMdMod_mono (SqMdMod_err _ hb)
  refine expect_le univ_nonempty fun k _ => ?_
  split
  · positivity
  · rename_i hk
    have hkx : b • k.val • SqMdRoot b = 0 := by
      rw [smul_comm, SqMdRoot_kill hb, smul_zero]
    have hx := SqMdCoprime_ne hm.symm hkx (SqMdRoot_ne k hk)
    have h := SqMdDir_rational hx hb (by rw [smul_comm, hkx, smul_zero]) hn
    simp only [mul_comm (m:ℤ), mul_smul, natCast_zsmul]
    refine le_trans h ?_
    have he : (b:ℝ)^2 ≤ N := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end

section

variable {I J ι A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype ι] [Nonempty ι] {B b C m a N : ℕ} {γ r : ℝ} {ρ : ι → ℤ}

theorem SqMdEval_slab (I : Type*) [Fintype I] [DecidableEq I] (hB : 2 ≤ B) (hr : 0 ≤ r)
    (z : ι → ℝ) :
    (𝔼 w : I → SqMdDraw ι B, SqMdInd (|1 - SqMdEval z w| ≤ r)) ≤ 524288 * (r + 1/B) := by
  rw [SqMdUnpair]
  apply expect_le univ_nonempty
  intro u _
  exact SqMdSlab hB (z ∘ u) hr

theorem SqMdLabel_slab_coprime (I : Type*) [Fintype I] [DecidableEq I] (ρ : ι → ℤ)
    (a : ℕ) (hB : 2 ≤ B) (hb : 0 < b) (hm : Nat.Coprime b m) (hN : b^2 ≤ N)
    (hr : 0 ≤ r) (z : ι → ℝ) (c y : ℤ) :
    (𝔼 w : (I → SqMdDraw ι B) × Fin N, SqMdInd
      ((b:ℤ) ∣ SqMdLabel ρ m a c w - y ∧ |1 - SqMdEval z w.1| ≤ r)) ≤
      2097152 * (r + 1 / B) / b := by
  rw [SqMdExpectProd]
  let P (w : I → SqMdDraw ι B) := |1 - SqMdEval z w| ≤ r
  let Q (w : I → SqMdDraw ι B) (u : Fin N) := (b:ℤ) ∣ SqMdLabel ρ m a c (w,u) - y
  have h (w : I → SqMdDraw ι B) : (𝔼 u, SqMdInd (Q w u)) ≤ 1 / (b:ℝ) + 1 / b := by
    have he (u : Fin N) : SqMdLabel ρ m a c (w,u) - y =
        (m:ℤ)*u.val - (y - (c + (a:ℤ)*SqMdEval ρ w)) := by unfold SqMdLabel; ring
    simp only [Q, he]
    exact SqMdProgress_mod hb hm hN _
  refine le_trans ?_ ((SqMdProduct_event P Q (SqMdEval_slab I hB hr z) h
    (by positivity)).trans ?_)
  · exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => SqMdInd_mono And.symm
  · rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [show (0:ℝ) ≤ 1 / B by positivity])
      (Nat.cast_nonneg _)

theorem SqMdLabel_slab_divisor (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m) (hB : 2 ≤ B)
    (hb : 0 < b) (hc : b ≤ C) (hd : b ∣ m) (hn : 0 < N)
    (hr : 0 ≤ r) (z : ι → ℝ) (c y : ℤ) :
    (𝔼 w : (I ⊕ J → SqMdDraw ι B) × Fin N, SqMdInd
      ((b:ℤ) ∣ SqMdLabel ρ m a c w - y ∧ |1 - SqMdEval z w.1| ≤ r)) ≤
      SqMdSplitCost B b (Fintype.card I) (Fintype.card J) γ r := by
  have : NeZero N := ⟨hn.ne'⟩
  rw [SqMdExpectProd, expect_comm]
  apply expect_le univ_nonempty
  intro u _
  have he (w : I ⊕ J → SqMdDraw ι B) : SqMdLabel ρ m a c (w,u) - y =
      (a:ℤ)*SqMdEval ρ w - (y - c - (m:ℤ)*u.val) := by unfold SqMdLabel; ring
  simp only [he]
  exact SqMdJoint_word I J hs ha hB hb hc hd hr z _

omit [Fintype ι] [Nonempty ι] [DecidableEq I] [DecidableEq J] in
lemma SqMdEval_equiv [AddCommGroup A] (e : I ≃ J) (f : ι → A) (w : I → SqMdDraw ι B) :
    SqMdEval f (w ∘ e.symm) = SqMdEval f w :=
  Equiv.sum_comp e.symm (fun i => SqMdEps (w i).2 • f (w i).1)

omit [Nonempty ι] in
lemma SqMdLabel_event_equiv (e : I ≃ J) (B N b m a : ℕ) (ρ : ι → ℤ) (z : ι → ℝ) (r : ℝ)
    (c y : ℤ) :
    (𝔼 w : (I → SqMdDraw ι B) × Fin N, SqMdInd
      ((b:ℤ) ∣ SqMdLabel ρ m a c w - y ∧ |1 - SqMdEval z w.1| ≤ r)) =
    (𝔼 w : (J → SqMdDraw ι B) × Fin N, SqMdInd
      ((b:ℤ) ∣ SqMdLabel ρ m a c w - y ∧ |1 - SqMdEval z w.1| ≤ r)) := by
  let E := Equiv.prodCongr (e.arrowCongr (Equiv.refl (SqMdDraw ι B))) (Equiv.refl (Fin N))
  apply Fintype.expect_equiv E
  intro w
  have h₁ : (E w).1 = w.1 ∘ e.symm := rfl
  have h₂ : (E w).2 = w.2 := rfl
  simp only [SqMdLabel, h₁, h₂, SqMdEval_equiv]


lemma SqMdSplitCost_choose {q d : ℕ} (hB : 2 ≤ B) (hb : 0 < b) (hr : 0 ≤ r)
    (hg : 0 ≤ γ) (hq : 0 < q) (hd : d * B^3 ≤ q)
    (hx : Real.exp (-(d * γ)) ≤ 1 / ((B:ℝ) * b)) :
    SqMdSplitCost B b d (q-d) γ r ≤ 2097152 * (r + 1 / B) / b := by
  have hh : 2 ≤ B^3 := by
    exact (by norm_num : 2 ≤ 2^3).trans (Nat.pow_le_pow_left hB _)
  have he := (Nat.mul_le_mul_left d hh).trans hd
  have hdq : d ≤ q := by omega
  have hl : (d:ℝ) + (↑(q-d):ℝ) = q := by rw [← Nat.cast_add, Nat.add_sub_of_le hdq]
  have hp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  apply SqMdSplitCost_le hB hb hr _ hx
  · exact le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : d ≤ q-d)) hg))) hx
  · rw [hl, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hd



theorem SqMdLabel_slab (I : Type*) [Fintype I] [DecidableEq I] {d : ℕ}
    (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m) (hB : 2 ≤ B)
    (hb : b.Prime) (hc : b ≤ C) (hN : b^2 ≤ N) (hg : 0 ≤ γ)
    (hq : 0 < Fintype.card I) (hd : d * B^3 ≤ Fintype.card I)
    (hx : Real.exp (-(d * γ)) ≤ 1 / ((B:ℝ) * b)) (hr : 0 ≤ r)
    (z : ι → ℝ) (c y : ℤ) :
    (𝔼 w : (I → SqMdDraw ι B) × Fin N, SqMdInd
      ((b:ℤ) ∣ SqMdLabel ρ m a c w - y ∧ |1 - SqMdEval z w.1| ≤ r)) ≤
      2097152 * (r + 1 / B) / b := by
  by_cases hm : b ∣ m
  · have hh : d ≤ Fintype.card I := le_trans
      (Nat.le_mul_of_pos_right d (pow_pos (by omega : 0 < B) _)) hd
    let n := Fintype.card I - d
    have he : Fintype.card I = Fintype.card (Fin d ⊕ Fin n) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact (Nat.add_sub_of_le hh).symm
    rw [SqMdLabel_event_equiv (Fintype.equivOfCardEq he)]
    have hn : 0 < N := lt_of_lt_of_le (pow_pos hb.pos _) hN
    refine (SqMdLabel_slab_divisor (Fin d) (Fin n) hs ha hB hb.pos hc hm hn hr z c y).trans ?_
    rw [Fintype.card_fin, Fintype.card_fin]
    exact SqMdSplitCost_choose hB hb.pos hr hg hq hd hx
  · exact SqMdLabel_slab_coprime I ρ a hB hb.pos (hb.coprime_iff_not_dvd.mpr hm) hN hr z c y

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {K Ω : Type*} [Fintype K] [Fintype Ω] {U : K → Type*} [∀ l, Fintype (U l)]



def SqMdStrata (level : Ω → K) (obs : ∀ l, Ω → U l) : Prop :=
  ∀ (l : K) (P : U l → Prop),
    SqAnProb (fun w => level w = l ∧ P (obs l w)) = SqAnProb P / Fintype.card K

lemma SqMdPiAt [DecidableEq K] [∀ l, Nonempty (U l)] (l : K) (f : U l → ℝ) :
    (𝔼 w : ∀ i, U i, f (w l)) = 𝔼 u, f u := by
  let e (z : (∀ i, U i) × U l) := (Function.update z.1 l z.2, z.1 l)
  have he : Function.Involutive e := by
    intro z
    simp [e, Function.update_idem, Function.update_eq_self]
  have h := Fintype.expect_bijective e he.bijective
    (fun z => f z.2) (fun z => f (z.1 l)) (fun z => by simp [e])
  rw [SqMdExpectProd, SqMdExpectProd] at h
  simp only [Fintype.expect_const] at h
  exact h.symm



theorem SqMdStrata_product [DecidableEq K] [∀ l, Nonempty (U l)] :
    SqMdStrata (fun w : Ω × K × (∀ i, U i) => w.2.1) (fun l w => (w.1,w.2.2 l)) := by
  intro l P
  unfold SqAnProb
  rw [SqMdExpectProd, SqMdExpectProd (fun w : Ω × U l => SqAnInd (P w)), expect_div]
  refine expect_congr rfl fun a _ => ?_
  rw [SqMdExpectProd]
  simp only [SqAnInd_and, ← mul_expect, SqMdPiAt l (fun u => SqAnInd (P (a,u))),
    ← expect_mul]
  have hh : (𝔼 j : K, SqAnInd (j = l)) = 1 / Fintype.card K := by
    rw [Fintype.expect_eq_sum_div_card]
    have e (j : K) : SqAnInd (j=l) = if j=l then (1:ℝ) else 0 := by
      by_cases hj : j = l <;> simp [SqAnInd,hj]
    simp [e]
  rw [hh]
  ring

variable {level : Ω → K} {obs : ∀ l, Ω → U l}

theorem SqMdStrata_broad (h : SqMdStrata level obs) (l : K)
    {L : U l → ℤ} {M : U l → Prop} {D : ℕ} {r ε : ℝ} (hb : SqMdBroad L M D r ε) :
    SqMdBroad (L ∘ obs l) (fun w => level w = l ∧ M (obs l w)) D (r / Fintype.card K) ε := by
  intro T hn ht τ
  simp only [and_assoc, Function.comp_apply]
  rw [h l (fun u => M u ∧ SqMdMany T τ (L u)), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb T hn ht τ) (by positivity)

theorem SqMdStrata_full (h : SqMdStrata level obs) (l : K)
    {L : U l → ℤ} {D C : ℕ} {ε : ℝ} [Nonempty (U l)] (hp : SqMdPoly L C ε)
    (hc : D*D ≤ C) (he : 0 ≤ ε) :
    SqMdBroad (L ∘ obs l) (fun w => level w = l) D (1 / Fintype.card K) ε := by
  simpa only [and_true] using SqMdStrata_broad h l (SqMdPoly_broad hp hc he)

end

section

variable {W Ω K A : Type*} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A]

def SqMdLevelGood (level : Ω → K) (L : K → Ω → ℤ) (hit : K → A → Ω → Prop)
    (D k : ℕ) (H : ℝ) (X : W → Ω) : Prop :=
  ∀ l, SqMdVoteUpper (L l) (fun w => level w = l) D k H X ∧
    ∀ a, SqMdVoteUpper (L l) (fun w => level w = l ∧ hit l a w) D k H X


theorem SqMdLevelGood_prob (W : Type*) [Fintype W] [DecidableEq W]
    (level : Ω → K) (L : K → Ω → ℤ) (hit : K → A → Ω → Prop)
    (D k : ℕ) (H : ℝ) :
    SqAnProb (fun X : W → Ω => ¬ SqMdLevelGood level L hit D k H X) ≤
      Fintype.card K * ((1 + (Fintype.card A:ℝ)) * ((((D:ℝ)+1)^3)^k * Real.exp (-H/2))) := by
  let bad (l : K) (j : Option A) (X : W → Ω) :=
    ¬ SqMdVoteUpper (L l) (fun w => level w = l ∧ (j.elim True (fun a => hit l a w))) D k H X
  have hh (l : K) := SqAnProb_union_le (bad l)
    (fun j => SqMdVoteUpper_prob W (L l)
      (fun w => level w = l ∧ (j.elim True (fun a => hit l a w))) D k H)
  have h := SqAnProb_union_le (fun l X => ∃ j, bad l j X) hh
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_comm (Fintype.card A:ℝ)] at h
  refine le_trans (SqAnProb_mono ?_) h
  intro X hx
  by_contra! hne
  apply hx
  intro l
  constructor
  · simpa only [bad, Option.elim, and_true, not_not] using hne l none
  · intro a
    simpa only [bad, Option.elim, not_not] using hne l (some a)

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I : Type*} [Fintype W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  {D C k P m B : ℕ} {γ ε H : ℝ} {a N : K → ℕ} {c : K → ℤ}
  {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {X : W → Ω} {Y : W → ℕ} {S : Finset W}

def SqMdLocal (ρ : A → ℤ) (m : ℕ) (a : K → ℕ) (c : K → ℤ)
    (obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)) (l : K) : Ω → ℤ :=
  (SqMdLabel ρ m (a l) (c l)) ∘ (obs l)

def SqMdMeets (obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l))
    (l : K) (v : A) (w : Ω) : Prop := SqMdHit v (obs l w).1



def SqMdLargeTests (S : Finset W) (Y : W → ℕ) (hit : A → W → Prop)
    (D P : ℕ) (f : ℕ → ℝ) : Prop :=
  SqCgEmpirical S Y D P ∧ ∀ T : Finset UnitAddCircle, T.Nonempty →
    (∀ x ∈ T, (∃ d : ℕ, 0 < d ∧ d ≤ D ∧ d • x = 0) ∧
      SqCgTest S Y x (1/100) (S.card/100)) →
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ v, ((U.filter (hit v)).card:ℝ) ≤ f T.card




theorem SqMdLarge_level
    (hl : SqMdStrata level obs) (hs : SqMdSpread ρ m C γ)
    (hB : 2 ≤ B) (hc : D*D ≤ C) (hg : 0 ≤ γ) (he : 0 ≤ ε)
    (hw : Real.exp (-(((Fintype.card I - 1 : ℕ):ℝ) * γ)) ≤ ε)
    (hk : 0 < k)
    (hgood : SqMdLevelGood level (SqMdLocal ρ m a c obs) (SqMdMeets obs) D k H X)
    (l : K) (ha : Nat.Coprime (a l) m) (hn : 0 < N l)
    (hprog : (C:ℝ) / (N l) ≤ ε) (hne : S.Nonempty)
    (hm : ∀ i ∈ S, level (X i) = l)
    (hL : ∀ i ∈ S, SqMdLocal ρ m a c obs l (X i) = (Y i : ℤ))
    (hsize : 2 * SqMdCountBound (Fintype.card W) (P+1) k (1 / Fintype.card K) ε H < S.card) :
    SqMdLargeTests S Y (fun v i => SqMdMeets obs l v (X i)) D P
      (fun j => SqMdCountBound (Fintype.card W) j k
        ((Fintype.card I / (Fintype.card A:ℝ)) / Fintype.card K) ε H) := by
  have : NeZero B := ⟨by omega⟩
  have : NeZero (N l) := ⟨hn.ne'⟩
  have hw' : Real.exp (-(Fintype.card I * γ)) ≤ ε :=
    le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) hg))) hw
  have hp := SqMdLabel_poly hs ha hB hn hprog hw' (c l)
  have hfull := SqMdStrata_full hl l hp hc he
  refine ⟨SqMdEmpirical hL hne hm hk (by positivity) hfull (hgood l).1 hsize, ?_⟩
  intro T ht htest
  have hv (v : A) := SqMdStrata_broad hl l
    (SqMdHit_broad I hs ha hB hn hc he hprog hw (c l) v)
  exact SqMdMeeting (hit := SqMdMeets obs l) hL hne hm hk hv (hgood l).2 ht htest

end
end




section
open Finset
open scoped BigOperators Classical

section

noncomputable def SqMdPenalty (x y : ℝ) : ℝ := (x-y)/4 - (x+y)/32

lemma SqMdPenalty_sym {x y : ℝ} (h : (x-y)^2 ≤ x+y) :
    (Real.exp (SqMdPenalty x y) + Real.exp (SqMdPenalty y x)) / 2 ≤ 1 := by
  have hh : Real.cosh ((x-y)/4) ≤ Real.exp ((x+y)/32) :=
    (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by linarith))
  unfold SqMdPenalty
  rw [show (y-x)/4 = -((x-y)/4) by ring, add_comm y x, Real.exp_sub, Real.exp_sub, ← add_div,
    div_right_comm, ← Real.cosh_eq, div_le_iff₀ (Real.exp_pos _), one_mul]
  exact hh

lemma SqMdPenalty_bool (p : Bool → Prop) :
    (𝔼 b : Bool, Real.exp (SqMdPenalty (SqAnInd (p b)) (SqAnInd (p (!b))))) ≤ 1 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  simp only [Bool.not_true, Bool.not_false, Nat.cast_ofNat]
  apply SqMdPenalty_sym
  by_cases h : p true <;> by_cases k : p false <;> norm_num [SqAnInd,h,k]

variable {I Ω : Type*} [Fintype I] [DecidableEq I]

noncomputable def SqMdPicked (D : Finset (I × Bool)) (b : I → Bool) : ℝ :=
  ∑ i, SqAnInd ((i,b i) ∈ D)

def SqMdImbalance (D : Finset (I × Bool)) (t : ℝ) (b : I → Bool) : Prop :=
  t ≤ SqMdPicked D b ∧ SqMdPicked D (fun i => !(b i)) ≤ t / 2

omit [DecidableEq I] in
lemma SqMdPenalty_sum (D : Finset (I × Bool)) (b : I → Bool) :
    SqMdPenalty (SqMdPicked D b) (SqMdPicked D (fun i => !(b i))) =
      ∑ i, SqMdPenalty (SqAnInd ((i,b i) ∈ D)) (SqAnInd ((i,!(b i)) ∈ D)) := by
  simp only [SqMdPicked, SqMdPenalty, ← sum_sub_distrib, ← sum_add_distrib, sum_div]

lemma SqMdPenalty_mean (D : Finset (I × Bool)) :
    (𝔼 b, Real.exp (SqMdPenalty (SqMdPicked D b)
      (SqMdPicked D (fun i => !(b i))))) ≤ 1 := by
  let f (i : I) (b : Bool) := Real.exp
    (SqMdPenalty (SqAnInd ((i,b) ∈ D)) (SqAnInd ((i,!b) ∈ D)))
  simp only [SqMdPenalty_sum, Real.exp_sum]
  rw [SqMdExpectPi f]
  exact prod_le_one₀ (fun i _ => expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun i _ => SqMdPenalty_bool (fun j => (i,j) ∈ D))

theorem SqMdImbalance_prob (D : Finset (I × Bool)) (t : ℝ) (ht : 0 ≤ t) :
    SqAnProb (SqMdImbalance D t) ≤ Real.exp (-(t/16)) := by
  have h := SqAnProb_markov (SqMdImbalance D t)
    (fun b => Real.exp (SqMdPenalty (SqMdPicked D b) (SqMdPicked D (fun i => !(b i)))))
    (fun _ => (Real.exp_pos _).le) (u := Real.exp (t/16)) (by
      intro b hb
      exact Real.exp_le_exp.mpr (by unfold SqMdPenalty; linarith [hb.1,hb.2]))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t/16))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact h.trans (SqMdPenalty_mean D)


def SqMdPool (x y : I → Ω) (i : I × Bool) : Ω := if i.2 then y i.1 else x i.1

def SqMdSwap (b : I → Bool) (x y : I → Ω) : I → Ω := fun i => SqMdPool x y (i,b i)

def SqMdFlip (b : I → Bool) (z : (I → Ω) × (I → Ω)) : (I → Ω) × (I → Ω) :=
  (SqMdSwap b z.1 z.2, SqMdSwap (fun i => !(b i)) z.1 z.2)

omit [Fintype I] [DecidableEq I] in
lemma SqMdFlip_inv (b : I → Bool) : Function.Involutive (SqMdFlip (Ω := Ω) b) := by
  intro z
  apply Prod.ext <;> funext i <;> cases h : b i <;> simp [SqMdFlip, SqMdSwap, SqMdPool,h]

theorem SqMdSwap_prob [Fintype Ω] (P : (I → Ω) → (I → Ω) → Prop) :
    (𝔼 x, SqAnProb (P x)) =
      𝔼 x, 𝔼 y, SqAnProb (fun b => P (SqMdSwap b x y) (SqMdSwap (fun i => !(b i)) x y)) := by
  let g (z : (I → Ω) × (I → Ω)) := SqAnInd (P z.1 z.2)
  have he (b : I → Bool) : (𝔼 z, g z) = 𝔼 z, g (SqMdFlip b z) :=
    (Fintype.expect_bijective _ (SqMdFlip_inv b).bijective _ g (fun _ => rfl)).symm
  have hh : (𝔼 z, g z) = 𝔼 z, 𝔼 b, g (SqMdFlip b z) := by
    rw [expect_comm]
    exact (Fintype.expect_const _).symm.trans (expect_congr rfl fun b _ => he b)
  rw [SqMdExpectProd, SqMdExpectProd] at hh
  exact hh

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {I Ω F : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
  {t H ρ : ℝ} {P : F → Ω → Prop}

def SqMdOvershoot (P : F → Ω → Prop) (t : ℝ) (x : I → Ω) : Prop :=
  ∃ f, t ≤ SqMdOcc (P f) x

def SqMdCross (P : F → Ω → Prop) (t : ℝ) (x y : I → Ω) : Prop :=
  ∃ f, t ≤ SqMdOcc (P f) x ∧ SqMdOcc (P f) y ≤ t/2



theorem SqMdGhost (ht : 0 < t) (h : ∀ f, Fintype.card I * SqAnProb (P f) ≤ t/4) :
    SqAnProb (SqMdOvershoot (I := I) P t) ≤ 2 * 𝔼 x, SqAnProb (SqMdCross (I := I) P t x) := by
  rw [SqAnProb, mul_expect]
  apply expect_le_expect
  intro x _
  by_cases hx : SqMdOvershoot P t x
  · rw [SqAnInd_true hx]
    obtain ⟨f,hf⟩ := hx
    let bad (y : I → Ω) := t/2 < SqMdOcc (P f) y
    have hu := SqAnProb_markov bad (SqMdOcc (P f)) (SqMdOcc_nonneg _)
      (u := t/2) (fun _ hy => le_of_lt hy)
    rw [SqMdOcc_mean] at hu
    have hbad : SqAnProb bad ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < t/2 by positivity)
      linarith [h f]
    have hg : SqAnProb (fun y => ¬bad y) ≤ SqAnProb (SqMdCross P t x) :=
      SqAnProb_mono fun _ hy => ⟨f,hf,le_of_not_gt hy⟩
    have he : SqAnProb (fun y => ¬bad y) = 1 - SqAnProb bad := by
      simp only [SqAnProb, SqAnInd_neg, expect_sub_distrib, Fintype.expect_const]
    linarith
  · rw [SqAnInd_false hx]
    exact mul_nonneg (by norm_num) (SqAnProb_nonneg _)


def SqMdTrace (P : Ω → Prop) (x y : I → Ω) (D : Finset (I × Bool)) : Prop :=
  ∀ i, i ∈ D ↔ P (SqMdPool x y i)

omit [Fintype Ω] [Nonempty Ω] [DecidableEq I] in
lemma SqMdTrace_count {Q : Ω → Prop} {x y : I → Ω} {D : Finset (I × Bool)}
    (hd : SqMdTrace Q x y D) (b : I → Bool) :
    SqMdPicked D b = SqMdOcc Q (SqMdSwap b x y) := by
  simp only [SqMdPicked, SqMdOcc, SqMdSwap, hd _]

omit [Fintype Ω] [Nonempty Ω] in
lemma SqMdCross_swap (ht : 0 ≤ t) (x y : I → Ω) (C : Finset (Finset (I × Bool)))
    (hc : ∀ f, ∃ D ∈ C, SqMdTrace (P f) x y D) :
    SqAnProb (fun b => SqMdCross P t (SqMdSwap b x y) (SqMdSwap (fun i => !(b i)) x y)) ≤
      C.card * Real.exp (-(t/16)) := by
  have hh := SqAnProb_union C (fun D => SqMdImbalance D t)
  refine le_trans (SqAnProb_mono ?_) (hh.trans ?_)
  · rintro b ⟨f,hx,hy⟩
    obtain ⟨D,hD,hd⟩ := hc f
    refine ⟨D,hD,?_⟩
    rwa [SqMdImbalance, SqMdTrace_count hd, SqMdTrace_count hd, and_iff_right hx]
  · have hs := sum_le_sum (s := C) fun D _ => SqMdImbalance_prob D t ht
    simpa only [sum_const, nsmul_eq_mul] using hs

omit [Fintype Ω] [Nonempty Ω] in
lemma SqMdCross_good (ht : 0 ≤ t) (hH : 0 ≤ H) (G : (I → Ω) → Prop)
    (x y : I → Ω)
    (hc : G x → G y → ∃ C : Finset (Finset (I × Bool)), C.card ≤ H ∧
        ∀ f, ∃ D ∈ C, SqMdTrace (P f) x y D) :
    SqAnProb (fun b => SqMdCross P t (SqMdSwap b x y) (SqMdSwap (fun i => !(b i)) x y)) ≤
      SqAnInd (¬G x) + SqAnInd (¬G y) + H * Real.exp (-(t/16)) := by
  have hu : ∀ Q : (I → Bool) → Prop, SqAnProb Q ≤ 1 :=
    fun _ => expect_le univ_nonempty fun _ _ => SqAnInd_le _
  have hn : 0 ≤ H * Real.exp (-(t/16)) := by positivity
  by_cases hx : G x
  · by_cases hy : G y
    · obtain ⟨C,hC,hc'⟩ := hc hx hy
      exact (SqMdCross_swap ht x y C hc').trans
        (le_add_of_nonneg_of_le (add_nonneg (SqAnInd_nonneg _) (SqAnInd_nonneg _))
          (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le))
    · rw [SqAnInd_true hy]
      exact (hu _).trans (by linarith [SqAnInd_nonneg (¬G x)])
  · rw [SqAnInd_true hx]
    exact (hu _).trans (by linarith [SqAnInd_nonneg (¬G y)])



theorem SqMdUniform (ht : 0 < t) (h : ∀ f, Fintype.card I * SqAnProb (P f) ≤ t/4)
    (hH : 0 ≤ H) {G : (I → Ω) → Prop} (hg : SqAnProb (fun x => ¬G x) ≤ ρ)
    (hc : ∀ x y, G x → G y → ∃ C : Finset (Finset (I × Bool)), C.card ≤ H ∧
        ∀ f, ∃ D ∈ C, SqMdTrace (P f) x y D) :
    SqAnProb (SqMdOvershoot (I := I) P t) ≤
      2 * (ρ + ρ + H * Real.exp (-(t/16))) := by
  refine (SqMdGhost ht h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [SqMdSwap_prob]
  have hh := expect_le_expect (s := univ) (fun x _ => expect_le_expect (s := univ)
    (fun y _ => SqMdCross_good ht.le hH G x y (hc x y)))
  simp only [expect_add_distrib, Fintype.expect_const] at hh
  exact hh.trans (add_le_add (add_le_add hg hg) le_rfl)

end
end




section
open Finset

section
variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {C : Finset (Finset ι)}


theorem SqAm_sauer (hC : C ⊆ T.powerset) {r : ℕ}
    (hd : ∀ D, C.Shatters D → D.card ≤ r) :
    C.card ≤ ∑ j ∈ range (r+1), T.card.choose j := by
  have hs : C.shatterer ⊆ (range (r+1)).biUnion (fun j => T.powersetCard j) := by
    intro D hD
    have hh := mem_shatterer.mp hD
    obtain ⟨A,hA,hda⟩ := hh.exists_superset
    refine mem_biUnion.mpr ⟨D.card,mem_range.mpr (Nat.lt_succ_iff.mpr (hd D hh)),?_⟩
    exact mem_powersetCard.mpr ⟨hda.trans (mem_powerset.mp (hC hA)),rfl⟩
  refine (card_le_card_shatterer C).trans ((card_le_card hs).trans ?_)
  simpa only [card_powersetCard] using
    (card_biUnion_le (s := range (r+1)) (t := fun j => T.powersetCard j))


theorem SqAm_sauer_weight (hC : C ⊆ T.powerset) {r : ℕ}
    (hd : ∀ D, C.Shatters D → D.card ≤ r) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (C.card:ℝ) * p^r ≤ (p+1)^T.card := by
  have hs : C.shatterer ⊆ T.powerset := by
    intro D hD
    obtain ⟨A,hA,hda⟩ := (mem_shatterer.mp hD).exists_superset
    exact mem_powerset.mpr (hda.trans (mem_powerset.mp (hC hA)))
  calc
    _ ≤ (C.shatterer.card:ℝ) * p^r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card_shatterer C)) (by positivity)
    _ = ∑ _D ∈ C.shatterer, p^r := by simp
    _ ≤ ∑ D ∈ C.shatterer, p^D.card := by
      exact sum_le_sum fun D hD => pow_le_pow_of_le_one hp hp' (hd D (mem_shatterer.mp hD))
    _ ≤ ∑ D ∈ T.powerset, p^D.card :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = _ := by simpa using (prod_add_one (f := fun _ : ι => p) T).symm


theorem SqAm_sauer_exp (hC : C ⊆ T.powerset) {r : ℕ}
    (hd : ∀ D, C.Shatters D → D.card ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    (C.card:ℝ) ≤ Real.exp (r*s + T.card*Real.exp (-s)) := by
  have hm := SqAm_sauer_weight hC hd (Real.exp_pos (-s)).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hn := hm.trans (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp (Real.exp (-s))) _)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, add_comm] at hn
  exact hn

end

section
variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]


noncomputable def SqAmCuts (T : Finset ι) (x : ι → E) : Finset (Finset ι) := by
  classical
  exact T.powerset.filter (fun S =>
    ∃ f : E →ₗ[ℝ] ℝ, ∀ i ∈ T, (i ∈ S ↔ 0 ≤ f (x i)))

lemma SqAmCuts_mem {T S : Finset ι} {x : ι → E} :
    S ∈ SqAmCuts T x ↔ S ⊆ T ∧
      ∃ f : E →ₗ[ℝ] ℝ, ∀ i ∈ T, (i ∈ S ↔ 0 ≤ f (x i)) := by
  classical
  simp only [SqAmCuts, mem_filter, mem_powerset]

lemma SqAmCuts_sub (T : Finset ι) (x : ι → E) : SqAmCuts T x ⊆ T.powerset :=
  fun _ h => mem_powerset.mpr (SqAmCuts_mem.mp h).1

lemma SqAmCuts_filter (T : Finset ι) (x : ι → E) (f : E →ₗ[ℝ] ℝ) :
    T.filter (fun i => 0 ≤ f (x i)) ∈ SqAmCuts T x :=
  SqAmCuts_mem.mpr ⟨filter_subset _ _, f, fun i hi => by simp [hi]⟩

variable [DecidableEq ι] {T D : Finset ι} {x : ι → E}

lemma SqAmCuts_sign (hs : (SqAmCuts T x).Shatters D) (c : D → ℝ) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ i : D, (0 ≤ c i ↔ 0 ≤ f (x i)) := by
  classical
  let A := (univ.filter (fun i : D => 0 ≤ c i)).image Subtype.val
  have hA : A ⊆ D := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have he (i : D) : i.val ∈ A ↔ 0 ≤ c i := by
    constructor
    · intro hi
      obtain ⟨j,hj,hij⟩ := mem_image.mp hi
      have : j = i := Subtype.ext hij
      subst j
      exact (mem_filter.mp hj).2
    · intro hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  obtain ⟨S,hS,htrace⟩ := hs hA
  obtain ⟨Z,hZ,hDZ⟩ := hs.exists_superset
  have hDT := hDZ.trans (SqAmCuts_mem.mp hZ).1
  obtain ⟨f,hf⟩ := (SqAmCuts_mem.mp hS).2
  refine ⟨f, fun i => ?_⟩
  rw [← he i, ← htrace, mem_inter, and_iff_right i.property, hf i (hDT i.property)]

lemma SqAmCuts_nonneg (hs : (SqAmCuts T x).Shatters D) (c : D → ℝ)
    (hc : ∑ i : D, c i • x i = 0) : ∀ i, 0 ≤ c i := by
  obtain ⟨f,hf⟩ := SqAmCuts_sign hs c
  have hpos : ∀ i ∈ (univ : Finset D), 0 ≤ c i * f (x i) := by
    intro i _
    by_cases h : 0 ≤ c i
    · exact mul_nonneg h ((hf i).mp h)
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp h).le
        (not_le.mp (mt (hf i).mpr h)).le
  have he : ∑ i : D, c i * f (x i) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg f hc
  intro i
  by_contra h
  have hp := mul_pos_of_neg_of_neg (not_le.mp h) (not_le.mp (mt (hf i).mpr h))
  exact hp.ne' ((sum_eq_zero_iff_of_nonneg hpos).mp he i (mem_univ i))


theorem SqAmCuts_independent (hs : (SqAmCuts T x).Shatters D) :
    LinearIndependent ℝ (fun i : D => x i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hm : ∑ j : D, (-c j) • x j = 0 := by
    simp only [neg_smul,sum_neg_distrib,hc,neg_zero]
  have h₁ := SqAmCuts_nonneg hs c hc i
  have h₂ : 0 ≤ -c i := SqAmCuts_nonneg hs (fun j => -c j) hm i
  linarith

variable [Module.Finite ℝ E]

theorem SqAmCuts_dim (hs : (SqAmCuts T x).Shatters D) :
    D.card ≤ Module.finrank ℝ E := by
  simpa only [Fintype.card_coe] using (SqAmCuts_independent hs).fintype_card_le_finrank

end

section
variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]


noncomputable def SqAmSlabs (T : Finset ι) (x : ι → E) : Finset (Finset ι) :=
  let C := SqAmCuts T (fun i => (x i, (1:ℝ)))
  (C ×ˢ C).image (fun z => z.1 ∩ z.2)

lemma SqAmSlabs_mem (T : Finset ι) (x : ι → E) (f : E →ₗ[ℝ] ℝ) (c r : ℝ) :
    T.filter (fun i => |f (x i) - c| ≤ r) ∈ SqAmSlabs T x := by
  let X (i : ι) := (x i, (1:ℝ))
  let a := f.comp (LinearMap.fst ℝ E ℝ)
  let b := LinearMap.snd ℝ E ℝ
  let l := a + (r-c) • b
  let u := (r+c) • b - a
  refine mem_image.mpr ⟨(T.filter (fun i => 0 ≤ l (X i)),
    T.filter (fun i => 0 ≤ u (X i))),mem_product.mpr
    ⟨SqAmCuts_filter T X l, SqAmCuts_filter T X u⟩, ?_⟩
  ext i
  simp only [mem_inter, mem_filter, X, l, u, a, b, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_one, abs_le]
  constructor
  · rintro ⟨⟨hi,h₁⟩,_,h₂⟩
    exact ⟨hi,by linarith,by linarith⟩
  · rintro ⟨hi,h₁,h₂⟩
    exact ⟨⟨hi,by linarith⟩,hi,by linarith⟩

theorem SqAmSlabs_count [Module.Finite ℝ E] (T : Finset ι) (x : ι → E) :
    (SqAmSlabs T x).card ≤
      (∑ j ∈ range (Module.finrank ℝ E + 2), T.card.choose j)^2 := by
  let C := SqAmCuts T (fun i => (x i, (1:ℝ)))
  have h : C.card ≤ ∑ j ∈ range (Module.finrank ℝ E + 2), T.card.choose j := by
    simpa using SqAm_sauer (SqAmCuts_sub T (fun i => (x i, (1:ℝ))))
      (fun _ h => SqAmCuts_dim h)
  refine (card_image_le (s := C ×ˢ C) (f := fun z => z.1 ∩ z.2)).trans ?_
  rw [card_product, pow_two]
  exact Nat.mul_le_mul h h

theorem SqAmSlabs_exp [Module.Finite ℝ E] (T : Finset ι) (x : ι → E)
    {s : ℝ} (hs : 0 ≤ s) :
    ((SqAmSlabs T x).card : ℝ) ≤
      Real.exp (2 * (((Module.finrank ℝ E:ℝ)+1)*s + T.card*Real.exp (-s))) := by
  let C := SqAmCuts T (fun i => (x i, (1:ℝ)))
  have h : (C.card:ℝ) ≤ Real.exp (((Module.finrank ℝ E:ℝ)+1)*s + T.card*Real.exp (-s)) := by
    simpa using SqAm_sauer_exp (SqAmCuts_sub T (fun i => (x i, (1:ℝ))))
      (fun _ h => SqAmCuts_dim h) hs
  have hc : (SqAmSlabs T x).card ≤ C.card * C.card :=
    card_image_le.trans (card_product ..).le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul, two_mul, Real.exp_add]
  exact mul_le_mul h h (by positivity) (Real.exp_pos _).le

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {I Ω E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℝ E]
  [Module.Finite ℝ E] {M : Ω → Prop} {V : Ω → E} {r H U s t : ℝ}

def SqMdRealMask (M : Ω → Prop) (V : Ω → E) (r : ℝ) (f : E →ₗ[ℝ] ℝ) (w : Ω) : Prop :=
  M w ∧ |1 - f (V w)| ≤ r

noncomputable def SqMdPooled (M : Ω → Prop) (x y : I → Ω) : Finset (I × Bool) :=
  univ.filter (fun i => M (SqMdPool x y i))

omit [DecidableEq I] in
lemma SqMdPooled_card (M : Ω → Prop) (x y : I → Ω) :
    ((SqMdPooled M x y).card : ℝ) = SqMdOcc M x + SqMdOcc M y := by
  unfold SqMdPooled
  rw [← SqAnSum_ind, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, SqMdPool, ite_true, Bool.false_eq_true,
    ite_false, sum_add_distrib, SqMdOcc, add_comm]

omit [Module.Finite ℝ E] in
lemma SqMdPooled_trace (M : Ω → Prop) (V : Ω → E) (r : ℝ)
    (x y : I → Ω) (f : E →ₗ[ℝ] ℝ) :
    ∃ D ∈ SqAmSlabs (SqMdPooled M x y) (V ∘ SqMdPool x y),
      SqMdTrace (SqMdRealMask M V r f) x y D := by
  refine ⟨_,SqAmSlabs_mem _ _ f 1 r,?_⟩
  intro i
  simp only [SqMdPooled, mem_filter, mem_univ, true_and, Function.comp_apply,
    SqMdRealMask, abs_sub_comm (f _)]

variable [Fintype Ω] [Nonempty Ω]

noncomputable def SqMdTraceExp (d : ℕ) (U H s : ℝ) : ℝ :=
  2 * (((d:ℝ)+1) * s + (4*U + 2*H) * Real.exp (-s))

omit [Nonempty Ω] in
lemma SqMdPooled_count (V : Ω → E) (hU : Fintype.card I * SqAnProb M ≤ U) (hs : 0 ≤ s)
    (x y : I → Ω) (hx : SqMdUpper M H x) (hy : SqMdUpper M H y) :
    ((SqAmSlabs (SqMdPooled M x y) (V ∘ SqMdPool x y)).card:ℝ) ≤
      Real.exp (SqMdTraceExp (Module.finrank ℝ E) U H s) := by
  have hh : ((SqMdPooled M x y).card : ℝ) ≤ 4 * U + 2 * H := by
    rw [SqMdPooled_card]
    unfold SqMdUpper at hx hy
    linarith
  refine (SqAmSlabs_exp _ _ hs).trans (Real.exp_le_exp.mpr ?_)
  unfold SqMdTraceExp
  gcongr

noncomputable def SqMdVCFailure (d : ℕ) (U H s t : ℝ) : ℝ :=
  2 * (Real.exp (-H/2) + Real.exp (-H/2) + Real.exp (SqMdTraceExp d U H s - t/16))



theorem SqMdVC_prob (hU : Fintype.card I * SqAnProb M ≤ U) (hs : 0 ≤ s)
    (ht : 0 < t) (h : ∀ f, Fintype.card I * SqAnProb (SqMdRealMask M V r f) ≤ t/4)
    (H : ℝ) :
    SqAnProb (SqMdOvershoot (I := I) (SqMdRealMask M V r) t) ≤
      SqMdVCFailure (Module.finrank ℝ E) U H s t := by
  unfold SqMdVCFailure
  rw [sub_eq_add_neg, Real.exp_add (SqMdTraceExp _ _ _ _)]
  refine SqMdUniform ht h (Real.exp_pos _).le (SqMdUpper_prob I M H) ?_
  intro x y hx hy
  exact ⟨_,SqMdPooled_count V hU hs x y hx hy,SqMdPooled_trace M V r x y⟩

theorem SqMdVC_many {Z : Type*} [Fintype Z] (A : Z → Ω → Prop) (R : Z → ℝ)
    (V : Ω → E) (hU : ∀ j, Fintype.card I * SqAnProb (A j) ≤ U) (hs : 0 ≤ s)
    (ht : 0 < t)
    (h : ∀ j f, Fintype.card I * SqAnProb (SqMdRealMask (A j) V (R j) f) ≤ t/4)
    (H : ℝ) :
    SqAnProb (fun x : I → Ω => ∃ j, SqMdOvershoot (SqMdRealMask (A j) V (R j)) t x) ≤
      Fintype.card Z * SqMdVCFailure (Module.finrank ℝ E) U H s t :=
  SqAnProb_union_le _ fun j => SqMdVC_prob (hU j) hs ht (h j) H

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {p c : ℕ}

lemma SqMdOrder_dvd (hp : 0 < p) (n : ℤ) :
    (SqCgOrder p c:ℤ) ∣ n ↔ (p:ℤ) ∣ n * c := by
  rw [Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,
    SqCgOrder_dvd_iff hp]

lemma SqMdClass_diff (hp : 0 < p) {u v d : ℤ}
    (hu : (p:ℤ) ∣ d*u - c) (hv : (p:ℤ) ∣ d*v - c) :
    (SqCgOrder p c:ℤ) ∣ u - v := by
  rw [SqMdOrder_dvd hp]
  have he : (u-v)*(c:ℤ) = v*(d*u-c) - u*(d*v-c) := by ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

lemma SqMdClass_prime (hp : p.Prime) (hc : ¬ p ∣ c) : SqCgOrder p c = p := by
  rw [SqCgOrder, (hp.coprime_iff_not_dvd.mpr hc).gcd_eq_one, Nat.div_one]


lemma SqMdClass_residue (hp : 0 < p) (c : ℕ) (d : ℤ) :
    ∃ b : ℤ, ∀ u : ℤ, (p:ℤ) ∣ d*u - c → (SqCgOrder p c:ℤ) ∣ u - b := by
  by_cases h : ∃ v : ℤ, (p:ℤ) ∣ d*v - c
  · obtain ⟨v,hv⟩ := h
    exact ⟨v,fun _ hu => SqMdClass_diff hp hu hv⟩
  · exact ⟨0,fun u hu => False.elim (h ⟨u,hu⟩)⟩

end

section

variable {K Ω : Type*} [Fintype K] [Fintype Ω] {U : K → Type*} [∀ l, Fintype (U l)]
  {level : Ω → K} {obs : ∀ l, Ω → U l} {M : Ω → Prop} {S : Finset K}
  {p c : ℕ} {u : ℝ}



theorem SqMdStrata_le (hl : SqMdStrata level obs) (Q : ∀ l, U l → Prop)
    (hm : ∀ w, M w → level w ∈ S ∧ Q (level w) (obs (level w) w))
    (hq : ∀ l ∈ S, SqAnProb (Q l) ≤ u) :
    SqAnProb M ≤ S.card * u / Fintype.card K := by
  let R (l : K) (w : Ω) := level w = l ∧ Q l (obs l w)
  have he (l : K) (h : l ∈ S) : SqAnProb (R l) ≤ u / Fintype.card K :=
    (hl l (Q l)).trans_le (div_le_div_of_nonneg_right (hq l h) (by positivity))
  have hs := sum_le_sum he
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc] at hs
  refine le_trans (SqAnProb_mono ?_) ((SqAnProb_union S R).trans hs)
  intro w hw
  exact ⟨level w,(hm w hw).1,rfl,(hm w hw).2⟩



theorem SqMdStrata_class (hl : SqMdStrata level obs) (hp : 0 < p)
    (L : ∀ l, U l → ℤ) (d : K → ℤ) (Q : ∀ l, U l → Prop)
    (hm : ∀ w, M w → level w ∈ S ∧
      (p:ℤ) ∣ d (level w) * L (level w) (obs (level w) w) - c ∧
      Q (level w) (obs (level w) w))
    (hq : ∀ l ∈ S, ∀ b : ℤ, SqAnProb
      (fun z => (SqCgOrder p c:ℤ) ∣ L l z - b ∧ Q l z) ≤ u) :
    SqAnProb M ≤ S.card * u / Fintype.card K := by
  choose b hb using (fun l => SqMdClass_residue hp c (d l))
  refine SqMdStrata_le hl (fun l z => (SqCgOrder p c:ℤ) ∣ L l z - b l ∧ Q l z) ?_
    (fun l h => hq l h (b l))
  intro w hw
  obtain ⟨hs,hd,hq'⟩ := hm w hw
  exact ⟨hs,hb _ _ hd,hq'⟩


theorem SqMdStrata_order (hl : SqMdStrata level obs) (hp : 0 < p)
    (L : ∀ l, U l → ℤ) (d : K → ℤ)
    (hm : ∀ w, M w → level w ∈ S ∧
      (p:ℤ) ∣ d (level w) * L (level w) (obs (level w) w) - c)
    (hq : ∀ l ∈ S, SqMdMod (L l) (SqCgOrder p c) u) :
    SqAnProb M ≤ S.card * (1 / (SqCgOrder p c:ℝ) + u) / Fintype.card K := by
  refine SqMdStrata_class hl hp L d (fun _ _ => True) (c := c) (fun w h =>
    ⟨(hm w h).1,(hm w h).2,trivial⟩) ?_
  intro l hs b
  simp only [and_true]
  exact hq l hs b

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I E : Type*} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  {C p y m B d : ℕ} {γ ε r : ℝ} {a N : K → ℕ} {c : K → ℤ}
  {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {M : Ω → Prop} {S : Finset K} {b : K → ℤ}



def SqMdConstraint (M : Ω → Prop) (level : Ω → K) (S : Finset K)
    (L : K → Ω → ℤ) (b : K → ℤ) (p y : ℕ) : Prop :=
  ∀ w, M w → level w ∈ S ∧ (p:ℤ) ∣ b (level w) * L (level w) w - y

omit [Nonempty Ω] in
theorem SqMdClass_mass (hl : SqMdStrata level obs) (hs : SqMdSpread ρ m C γ)
    (ha : ∀ l, Nat.Coprime (a l) m) (hB : 2 ≤ B) (hn : ∀ l, 0 < N l)
    (hp : 0 < p) (hc : p ≤ C) (he : 0 ≤ ε)
    (hw : Real.exp (-(Fintype.card I * γ)) ≤ ε) (hz : ∀ l, (C:ℝ) / N l ≤ ε)
    (hm : SqMdConstraint M level S (SqMdLocal ρ m a c obs) b p y) :
    SqAnProb M ≤ S.card * (1 / (SqCgOrder p y:ℝ) + ε) / Fintype.card K := by
  refine SqMdStrata_order hl hp (fun l => SqMdLabel ρ m (a l) (c l)) b hm ?_
  intro l _
  have : NeZero B := ⟨by omega⟩
  have : NeZero (N l) := ⟨(hn l).ne'⟩
  exact SqMdPoly_mod (SqMdLabel_poly hs (ha l) hB (hn l) (hz l) hw _) he
    (SqCgOrder_pos hp) ((Nat.le_of_dvd hp (SqCgOrder_dvd hp)).trans hc)

variable [AddCommGroup E] [Module ℝ E] {V : Ω → E} {v : A → E}

omit [Fintype A] [Nonempty A] [DecidableEq I] in
lemma SqMdEval_lin (v : A → E) (w : I → SqMdDraw A B) (f : E →ₗ[ℝ] ℝ) :
    f (SqMdEval v w) = SqMdEval (f ∘ v) w := by
  simp only [SqMdEval, map_sum, map_zsmul, Function.comp_apply]

omit [Nonempty Ω] in
theorem SqMdPrime_mass (hl : SqMdStrata level obs) (hs : SqMdSpread ρ m C γ)
    (ha : ∀ l, Nat.Coprime (a l) m) (hB : 2 ≤ B)
    (hp : p.Prime) (hy : ¬ p ∣ y) (hc : p ≤ C) (hn : ∀ l, p^2 ≤ N l)
    (hg : 0 ≤ γ) (hq : 0 < Fintype.card I) (hd : d * B^3 ≤ Fintype.card I)
    (hx : Real.exp (-(d * γ)) ≤ 1 / ((B:ℝ) * p)) (hr : 0 ≤ r)
    (hm : SqMdConstraint M level S (SqMdLocal ρ m a c obs) b p y)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1) (f : E →ₗ[ℝ] ℝ) :
    SqAnProb (SqMdRealMask M V r f) ≤
      S.card * (2097152 * (r + 1 / B) / p) / Fintype.card K := by
  let L (l : K) := (SqMdLabel (I := I) (B := B) (N := N l) ρ m (a l) (c l))
  let Q (l : K) (z : (I → SqMdDraw A B) × Fin (N l)) :=
    |1 - SqMdEval (f ∘ v) z.1| ≤ r
  refine SqMdStrata_class hl hp.pos L b Q (c := y) ?_ ?_
  · rintro w ⟨hw,hf⟩
    rw [hv, SqMdEval_lin] at hf
    exact ⟨(hm w hw).1,(hm w hw).2,hf⟩
  · intro l _ t
    rw [SqMdClass_prime hp hy]
    exact SqMdLabel_slab I hs (ha l) hB hp hc (hn l) hg hq hd hx hr (f ∘ v) _ t

variable [Module.Finite ℝ E] {U t s : ℝ}



theorem SqMdPrime_uniform (hl : SqMdStrata level obs) (hs : SqMdSpread ρ m C γ)
    (ha : ∀ l, Nat.Coprime (a l) m) (hB : 2 ≤ B)
    (hp : p.Prime) (hy : ¬ p ∣ y) (hc : p ≤ C) (hn : ∀ l, p^2 ≤ N l)
    (hg : 0 ≤ γ) (hq : 0 < Fintype.card I) (hd : d * B^3 ≤ Fintype.card I)
    (hx : Real.exp (-(d * γ)) ≤ 1 / ((B:ℝ) * p)) (hr : 0 ≤ r)
    (hm : SqMdConstraint M level S (SqMdLocal ρ m a c obs) b p y)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1)
    (he : 0 ≤ ε) (hw : Real.exp (-(Fintype.card I * γ)) ≤ ε)
    (hz : ∀ l, (C:ℝ) / N l ≤ ε)
    (hU : Fintype.card W * (S.card * (1 / (p:ℝ) + ε) / Fintype.card K) ≤ U)
    (ht : 0 < t) (hsmall : Fintype.card W *
      (S.card * (2097152 * (r + 1 / B) / p) / Fintype.card K) ≤ t/4)
    (hs' : 0 ≤ s) (H : ℝ) :
    SqAnProb (SqMdOvershoot (I := W) (SqMdRealMask M V r) t) ≤
      SqMdVCFailure (Module.finrank ℝ E) U H s t := by
  have hN (l : K) : 0 < N l := lt_of_lt_of_le (pow_pos hp.pos _) (hn l)
  have hc' := SqMdClass_mass hl hs ha hB hN hp.pos hc he hw hz hm
  rw [SqMdClass_prime hp hy] at hc'
  have hu := (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) (Fintype.card W))).trans hU
  refine SqMdVC_prob hu hs' ht (fun f => ?_) H
  exact (mul_le_mul_of_nonneg_left
    (SqMdPrime_mass hl hs ha hB hp hy hc hn hg hq hd hx hr hm hv f)
    (Nat.cast_nonneg _)).trans hsmall

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {B C q N b a m : ℕ} {γ δ T : ℝ}

noncomputable def SqMdError (C : ℕ) := 1 / (C:ℝ)^2

lemma SqMdError_nonneg (C : ℕ) : 0 ≤ SqMdError C := by unfold SqMdError; positivity

lemma SqMdError_le (hb : 0 < b) (hc : b ≤ C) :
    SqMdError C ≤ 1 / (b:ℝ) := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast hc.trans (Nat.le_self_pow (by decide : 2 ≠ 0) C)

lemma SqMdError_prog (hc : 0 < C) (hn : C^3 ≤ N) : (C:ℝ)/N ≤ SqMdError C := by
  have hc' : (0:ℝ) < C := by exact_mod_cast hc
  have hn' : 0 < N := lt_of_lt_of_le (pow_pos hc _) hn
  rw [SqMdError, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
  exact_mod_cast hn

structure SqMdReady (q B C : ℕ) (γ : ℝ) : Prop where
  digits : 2 ≤ B
  cutoff : B ≤ C
  draws : 0 < q
  energy : 0 ≤ γ
  error : Real.exp (-(((q/B^3:ℕ):ℝ)*γ)) ≤ SqMdError C

lemma SqMdReady_pos (h : SqMdReady q B C γ) : 0 < C :=
  (show 0 < B from lt_of_lt_of_le (by decide) h.digits).trans_le h.cutoff

lemma SqMdReady_left (h : SqMdReady q B C γ) : q/B^3 ≤ q-1 := by
  have hz : 2 ≤ B^3 := (by norm_num : 2 ≤ 2^3).trans (Nat.pow_le_pow_left h.digits _)
  have he := (Nat.mul_le_mul_left (q/B^3) hz).trans (Nat.div_mul_le_self q (B^3))
  omega

lemma SqMdReady_word (h : SqMdReady q B C γ) {n : ℕ} (hn : q-1 ≤ n) :
    Real.exp (-(n*γ)) ≤ SqMdError C :=
  (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((SqMdReady_left h).trans hn)) h.energy))).trans h.error

lemma SqMdReady_joint (h : SqMdReady q B C γ) (hb : 0 < b) (hc : b ≤ C) :
    Real.exp (-(((q/B^3:ℕ):ℝ)*γ)) ≤ 1/((B:ℝ)*b) := by
  have hB : 0 < B := lt_of_lt_of_le (by decide) h.digits
  refine h.error.trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [pow_two]
  exact_mod_cast Nat.mul_le_mul h.cutoff hc



theorem SqMdReady_base (hq : 0 < q) (hB : 2 ≤ B) (hc : B ≤ C)
    (ht : 0 ≤ T) (hC : (C:ℝ)^2 ≤ Real.exp T)
    (hδ : 0 < δ) (ha : 0 < a) (hd : a*δ ≤ ((q/B^3:ℕ):ℝ)) :
    SqMdReady q B C (T/δ/a) := by
  have hC' : 0 < C := lt_of_lt_of_le (by omega : 0 < B) hc
  refine ⟨hB,hc,hq,by positivity,?_⟩
  have hh : T ≤ ((q/B^3:ℕ):ℝ)*(T/δ/a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ T/δ/a))
    exact le_of_eq (by field_simp)
  refine (Real.exp_le_exp.mpr (neg_le_neg hh)).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hC

variable {A I : Type*} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] {ρ : A → ℤ}

theorem SqMdP (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m)
    (h : SqMdReady q B C γ) (hn : C^3 ≤ N) (hi : q-1 ≤ Fintype.card I) (c : ℤ) :
    SqMdPoly (SqMdLabel (I := I) (B := B) (N := N) ρ m a c) C (SqMdError C) :=
  SqMdLabel_poly hs ha h.digits (lt_of_lt_of_le (pow_pos (SqMdReady_pos h) _) hn)
    (SqMdError_prog (SqMdReady_pos h) hn) (SqMdReady_word h hi) c

theorem SqMdP_fixed (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m)
    (h : SqMdReady q B C γ) (hn : C^3 ≤ N) (hi : q-1 ≤ Fintype.card I)
    (c : ℤ) (d : SqMdDraw A B) :
    SqMdPoly (Ω := (I → SqMdDraw A B) × Fin N)
      (fun w => SqMdLabel ρ m a c w + (a : ℤ) * SqMdEps d.2 * ρ d.1) C (SqMdError C) :=
  SqMdLabel_fixed_poly hs ha h.digits (lt_of_lt_of_le (pow_pos (SqMdReady_pos h) _) hn)
    (SqMdError_prog (SqMdReady_pos h) hn) (SqMdReady_word h hi) c d

lemma SqMdReady_progression (hc : b ≤ C) (hC : 0 < C) (hn : C^3 ≤ N) : b^2 ≤ N :=
  (Nat.pow_le_pow_left hc _).trans ((Nat.pow_le_pow_right hC (by decide : 2 ≤ 3)).trans hn)

theorem SqMdS (hs : SqMdSpread ρ m C γ) (ha : Nat.Coprime a m)
    (h : SqMdReady (Fintype.card I) B C γ) (hn : C^3 ≤ N)
    (hb : b.Prime) (hc : b ≤ C) {r : ℝ} (hr : 0 ≤ r) (z : A → ℝ) (c y : ℤ) :
    (𝔼 w : (I → SqMdDraw A B) × Fin N, SqMdInd
      ((b:ℤ) ∣ SqMdLabel ρ m a c w - y ∧ |1 - SqMdEval z w.1| ≤ r)) ≤
      2097152 * (r + 1 / B) / b :=
  SqMdLabel_slab I hs ha h.digits hb hc (SqMdReady_progression hc (SqMdReady_pos h) hn)
    h.energy h.draws (Nat.div_mul_le_self _ _) (SqMdReady_joint h hb.pos hc) hr z c y

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K A I E : Type*} [Fintype W] [Fintype Ω] [Fintype K] [Fintype A]
  [Nonempty A] [Fintype I] [DecidableEq I] {C p y m B : ℕ} {γ r : ℝ}
  {a N : K → ℕ} {c : K → ℤ} {ρ : A → ℤ} {level : Ω → K}
  {obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l)}
  {M : Ω → Prop} {S : Finset K} {b : K → ℤ}


noncomputable def SqMdExposure (n l s p : ℕ) := (n:ℝ)*s/(l*p)

lemma SqMdExposure_nonneg (n l s p : ℕ) : 0 ≤ SqMdExposure n l s p := by
  unfold SqMdExposure
  positivity

lemma SqMdExposure_mul {l n s : ℕ} (hp : 0 < p) :
    SqMdExposure n l s p * p = (n:ℝ)*s/l := by
  rw [SqMdExposure, ← div_div, div_mul_cancel₀ _ (by positivity)]

lemma SqMdExposure_cap {l n s : ℕ} (hl : 0 < l) (hs : s ≤ l) :
    SqMdExposure n l s p ≤ (n:ℝ)/p := by
  rw [SqMdExposure, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  gcongr

lemma SqMdExposure_slab {l n s : ℕ} (r : ℝ) :
    n * ((s:ℝ) * (2097152 * (r + 1 / B) / p) / l) =
      2097152 * SqMdExposure n l s p * (r + 1 / B) := by
  simp only [SqMdExposure, div_eq_mul_inv, mul_inv]
  ring

lemma SqMdExposure_class {l n s : ℕ} (hp : 0 < p) (hc : p ≤ C) :
    n * ((s:ℝ) * (1 / (p:ℝ) + SqMdError C) / l) ≤ 2 * SqMdExposure n l s p := by
  refine le_trans (b := n * ((s:ℝ) * (1 / (p:ℝ) + 1 / p) / l)) ?_ ?_
  · have hh := SqMdError_le hp hc
    gcongr
  · simp only [SqMdExposure, div_eq_mul_inv, mul_inv]
    exact le_of_eq (by ring)

structure SqMdPopulation (ρ : A → ℤ) (m C : ℕ) (γ : ℝ)
    (level : Ω → K) (obs : ∀ l, Ω → (I → SqMdDraw A B) × Fin (N l))
    (a : K → ℕ) : Prop where
  strata : SqMdStrata level obs
  spread : SqMdSpread ρ m C γ
  ready : SqMdReady (Fintype.card I) B C γ
  units : ∀ l, Nat.Coprime (a l) m
  lengths : ∀ l, C^3 ≤ N l

variable (h : SqMdPopulation ρ m C γ level obs a)
include h

theorem SqMdPopulation_class (n : ℕ) (hp : 0 < p) (hc : p ≤ C)
    (hm : SqMdConstraint M level S (SqMdLocal ρ m a c obs) b p y) :
    n * SqAnProb M ≤ 2 * SqMdExposure n (Fintype.card K) S.card (SqCgOrder p y) := by
  have hn (l : K) : 0 < N l :=
    lt_of_lt_of_le (pow_pos (SqMdReady_pos h.ready) _) (h.lengths l)
  have he := SqMdClass_mass h.strata h.spread h.units h.ready.digits hn hp hc
    (SqMdError_nonneg C) (SqMdReady_word h.ready (Nat.sub_le _ _))
    (fun l => SqMdError_prog (SqMdReady_pos h.ready) (h.lengths l)) hm
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    (SqMdExposure_class (SqCgOrder_pos hp) ((Nat.le_of_dvd hp (SqCgOrder_dvd hp)).trans hc))

variable [AddCommGroup E] [Module ℝ E] {V : Ω → E} {v : A → E}

theorem SqMdPopulation_slab (n : ℕ) (hp : p.Prime) (hy : ¬ p ∣ y) (hc : p ≤ C)
    (hm : SqMdConstraint M level S (SqMdLocal ρ m a c obs) b p y)
    (hv : ∀ w, V w = SqMdEval v (obs (level w) w).1) (hr : 0 ≤ r)
    (f : E →ₗ[ℝ] ℝ) :
    n * SqAnProb (SqMdRealMask M V r f) ≤
      2097152 * SqMdExposure n (Fintype.card K) S.card p * (r + 1 / B) := by
  have he := SqMdPrime_mass h.strata h.spread h.units h.ready.digits hp hy hc
    (fun l => SqMdReady_progression hc (SqMdReady_pos h.ready) (h.lengths l))
    h.ready.energy h.ready.draws (Nat.div_mul_le_self _ _)
    (SqMdReady_joint h.ready hp.pos hc) hr hm hv f
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (SqMdExposure_slab r).le

end
end




section
open Filter Finset

section

variable {t k C D n m : ℕ} {u r ε : ℝ}

noncomputable def SqMdVotes (t : ℕ) := ⌈2000 * Real.log (t:ℝ)⌉₊
noncomputable def SqMdSlack (t : ℕ) := (Real.log (t:ℝ))^4/2
noncomputable def SqMdRationalErr (t : ℕ) := Real.exp (-((Real.log (t:ℝ))^4)/8)

lemma SqMdVote_order (ht : 1 ≤ Real.log (t:ℝ)) :
    0 < SqMdVotes t ∧ (SqMdVotes t:ℝ) ≤ 2001 * Real.log t := by
  have hh : 2000 * Real.log t ≤ (SqMdVotes t:ℝ) := Nat.le_ceil _
  have hu : (SqMdVotes t:ℝ) < 2000 * Real.log t + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨by exact_mod_cast (show (0:ℝ) < SqMdVotes t by linarith),by linarith⟩

lemma SqMdVote_tiny (ht : 1 ≤ t) : (49/50:ℝ)^SqMdVotes t ≤ 1/(t:ℝ)^10 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hl := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht)
  have hh : 2000 * Real.log t ≤ (SqMdVotes t:ℝ) := Nat.le_ceil _
  refine (SqMdVote_exp _).trans ?_
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← Real.exp_log (pow_pos ht' 10), Real.log_pow, Real.exp_le_exp]
  norm_num
  linarith

lemma SqMdTiny_error (ht : 1 ≤ t) (hC : 5 ≤ C) :
    SqMdError (t^C) ≤ 1/(t:ℝ)^10 := by
  rw [SqMdError, Nat.cast_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast ht) (by omega))

lemma SqMdCount_tiny (ht : 10 ≤ t) (hl : 2 ≤ Real.log t)
    (hn : (n:ℝ) ≤ (t:ℝ)^3) (hr : 0 ≤ r) (hr' : r ≤ t)
    (he : ε ≤ 1/(t:ℝ)^10) (m : ℕ) :
    SqMdCountBound n m (SqMdVotes t) r ε (SqMdSlack t) ≤
      (Real.log (t:ℝ))^4 + 8*n*r/m := by
  have hp : (10:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : 0 < (t:ℝ) := by linarith
  have hh : (1:ℝ) ≤ t := by linarith
  have hb : 4*ε*r + (49/50:ℝ)^SqMdVotes t ≤ 5*t/(t:ℝ)^10 := by
    have hu := mul_le_mul he hr' hr (by positivity)
    have hw : (1:ℝ)/(t:ℝ)^10 ≤ t/(t:ℝ)^10 :=
      div_le_div_of_nonneg_right hh (by positivity)
    have h₁ := (SqMdVote_tiny (show 1 ≤ t by omega)).trans hw
    simp only [div_eq_mul_inv] at hu h₁ ⊢
    linarith
  have hz : 2*n*(4*ε*r + (49/50:ℝ)^SqMdVotes t) ≤ 1 := by
    rw [mul_assoc]
    refine le_trans (b := 2*((t:ℝ)^3*(5*t/(t:ℝ)^10))) ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hn (by positivity))
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    have hu : (10:ℝ) ≤ (t:ℝ)^6 := hp.trans
      ((pow_one (t:ℝ)).ge.trans (pow_le_pow_right₀ hh (by decide)))
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (t:ℝ)^4 by positivity)]
  have hs := pow_le_pow_left₀ (by norm_num) hl 4
  unfold SqMdCountBound SqMdSlack
  simp only [div_eq_mul_inv] at hz ⊢
  linarith

lemma SqMdLog_cap (ht : 0 < t) (hl : 1 ≤ Real.log (t:ℝ)) (C : ℕ) :
    (t:ℝ)^C + 1 ≤ Real.exp (((C:ℝ)+1)*Real.log t) := by
  have hh : 1 ≤ (t:ℝ)^C := one_le_pow₀ (by exact_mod_cast ht)
  refine (add_le_add le_rfl hh).trans ?_
  rw [← two_mul, ← Real.exp_log (pow_pos (by positivity : 0 < (t:ℝ)) C), Real.log_pow]
  exact (SqMdExp_double hl _).trans (Real.exp_le_exp.mpr (by linarith))

lemma SqMdNet_exponent {z : ℝ} (hz : 1 ≤ z) (hu : 100000*((C:ℝ)+1) ≤ z)
    (hk : (k:ℝ) ≤ 2001*z) :
    ((C:ℝ)+1)*z + (((C:ℝ)+1)*z +
      (k*(3*(((C:ℝ)+1)*z)) + -(z^4/2)/2)) ≤ -(z^4)/8 := by
  have hp : 0 ≤ z := by linarith
  have hh := mul_le_mul_of_nonneg_right hu hp
  have hi := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  have hv := mul_le_mul_of_nonneg_right hk (show 0 ≤ ((C:ℝ)+1)*z by positivity)
  linarith [show 0 ≤ z^4 by positivity, pow_le_pow_right₀ hz (by decide : 2 ≤ 4),pow_le_pow_right₀ hz (by decide : 3 ≤ 4)]

theorem SqMdNet_eventually (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (l a D : ℕ), l ≤ t^C → a ≤ t^C → D ≤ t^C →
      l * ((1+(a:ℝ)) * ((((D:ℝ)+1)^3)^SqMdVotes t * Real.exp (-(SqMdSlack t)/2)))
        ≤ SqMdRationalErr t := by
  filter_upwards [SqMdLog_eventually (100000*((C:ℝ)+1)), SqMdLog_eventually 1,
    eventually_gt_atTop (0:ℕ)] with t hu hz ht
  intro l a D hl ha hd
  let v := ((C:ℝ)+1)*Real.log t
  have hv : (t:ℝ)^C + 1 ≤ Real.exp v := SqMdLog_cap ht hz C
  have hl' : (l:ℝ) ≤ Real.exp v :=
    (Nat.cast_le.mpr hl).trans (by rw [Nat.cast_pow]; linarith)
  have ha' : 1 + (a:ℝ) ≤ Real.exp v := by
    rw [add_comm]
    exact (add_le_add_left (show (a:ℝ) ≤ (t:ℝ)^C by exact_mod_cast ha) _).trans hv
  have hd' : (D:ℝ) + 1 ≤ Real.exp v :=
    (add_le_add_left (show (D:ℝ) ≤ (t:ℝ)^C by exact_mod_cast hd) _).trans hv
  refine le_trans (b := Real.exp v * (Real.exp v *
    ((Real.exp v ^ 3)^SqMdVotes t * Real.exp (-(SqMdSlack t)/2)))) (by gcongr) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, SqMdRationalErr, Real.exp_le_exp]
  push_cast
  exact SqMdNet_exponent hz hu (SqMdVote_order hz).2

end
end





section
open Filter Finset

section

variable {t l a n q M C : ℕ} {D : ℝ}

noncomputable def SqMdCap (t : ℕ) := ⌊(t:ℝ)^(1006/1000:ℝ)⌋₊

noncomputable def SqMdMeetingBound (t q : ℕ) (D : ℝ) (M : ℕ) :=
  (Real.log (t:ℝ))^4 + 16*D*(t:ℝ)^(9/10:ℝ)*q*(Real.log t)^2/M

lemma SqMdCap_main (ht : 0 < t) (hd : 0 ≤ D) (hn : (n:ℝ) ≤ D*(t:ℝ)^2)
    (hl : (t:ℝ)^(1/10:ℝ) ≤ 2*l) :
    8 * n * (1/(l:ℝ)) / ((SqMdCap t + 1:ℕ):ℝ) ≤ 16*D*(t:ℝ)^(894/1000:ℝ) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hl' : 0 < (l:ℝ) := by linarith [Real.rpow_pos_of_pos ht' (1/10:ℝ)]
  have hp : (t:ℝ)^(1006/1000:ℝ) ≤ ((SqMdCap t+1:ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have he : (t:ℝ)^(894/1000:ℝ) * (t:ℝ)^(1006/1000:ℝ) * (t:ℝ)^(1/10:ℝ) = (t:ℝ)^2 := by
    rw [← Real.rpow_add ht', ← Real.rpow_add ht',
      show (894/1000:ℝ)+1006/1000+1/10 = 2 by norm_num]
    norm_num
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hp hl (by positivity) (by positivity))
    (show 0 ≤ D*(t:ℝ)^(894/1000:ℝ) by positivity)
  rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ hl']
  rw [← he] at hn
  linarith

lemma SqMdMeeting_main (ht : 0 < t) (hd : 0 ≤ D) (hn : (n:ℝ) ≤ D*(t:ℝ)^2)
    (hl : (t:ℝ)^(1/10:ℝ) ≤ 2*l) (ha : (t:ℝ) ≤ a*(Real.log (t:ℝ))^2) (q : ℕ) :
    8 * n * ((q/(a:ℝ))/l) ≤ 16*D*(t:ℝ)^(9/10:ℝ)*q*(Real.log t)^2 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hl' : 0 < (l:ℝ) := by linarith [Real.rpow_pos_of_pos ht' (1/10:ℝ)]
  have ha' : 0 < (a:ℝ) := pos_of_mul_pos_left (ht'.trans_le ha) (sq_nonneg _)
  have he : (t:ℝ)^(9/10:ℝ) * (t:ℝ)^(1/10:ℝ) * t = (t:ℝ)^2 := by
    rw [← Real.rpow_add ht', show (9/10:ℝ)+1/10 = 1 by norm_num,Real.rpow_one,pow_two]
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hl ha (by positivity) (by positivity))
    (show 0 ≤ D*(t:ℝ)^(9/10:ℝ) by positivity)
  rw [← he] at hn
  have hh : (n:ℝ) ≤ 2*D*(t:ℝ)^(9/10:ℝ)*l*a*(Real.log t)^2 := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hl', ← mul_div_assoc, div_le_iff₀ ha']
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) q)]

structure SqMdLargeScale (t n l a q C : ℕ) (D : ℝ) : Prop where
  votes : 0 < SqMdVotes t
  cap : 2 * SqMdCountBound n (SqMdCap t+1) (SqMdVotes t) (1/(l:ℝ))
    (SqMdError (t^C)) (SqMdSlack t) < (t:ℝ)^(895/1000:ℝ)
  meetings : ∀ M, SqMdCountBound n M (SqMdVotes t) ((q/(a:ℝ))/l)
    (SqMdError (t^C)) (SqMdSlack t) ≤ SqMdMeetingBound t q D M

theorem SqMdLargeScale_eventually (hd : 0 ≤ D) (hC : 5 ≤ C) :
    ∀ᶠ t : ℕ in atTop, ∀ (n l a q : ℕ), (n:ℝ) ≤ D*(t:ℝ)^2 →
      (t:ℝ)^(1/10:ℝ) ≤ 2*l → (t:ℝ) ≤ a*(Real.log (t:ℝ))^2 → q ≤ t →
      SqMdLargeScale t n l a q C D := by
  filter_upwards [SqMdLog_eventually 2, eventually_ge_atTop (10:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop D,
    SqMdPower_const (by norm_num : (894/1000:ℝ) < 895/1000) (128*D),
    SqMdPolylog (by norm_num : (0:ℝ) < 895/1000) 8 4] with t hl ht hD hu hz
  intro n l a q hn hk ha hq
  have ht' : 0 < t := by omega
  have ht'' : 0 < (t:ℝ) := by exact_mod_cast ht'
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have hn' : (n:ℝ) ≤ (t:ℝ)^3 :=
    hn.trans (by rw [show (t:ℝ)^3 = t*(t:ℝ)^2 by ring]
                 exact mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (t:ℝ)^2))
  have hk' : (1:ℝ) ≤ l := by
    have hh : 0 < (l:ℝ) := by linarith [Real.rpow_pos_of_pos ht'' (1/10:ℝ)]
    exact_mod_cast (show 0 < l by exact_mod_cast hh)
  have ha' : (1:ℝ) ≤ a := by
    have hh : 0 < (a:ℝ) := pos_of_mul_pos_left (ht''.trans_le ha) (sq_nonneg _)
    exact_mod_cast (show 0 < a by exact_mod_cast hh)
  have he := SqMdTiny_error ht' hC
  refine ⟨(SqMdVote_order (by linarith : 1 ≤ Real.log (t:ℝ))).1,?_,fun M => ?_⟩
  · have hh : (1:ℝ)/l ≤ t := (div_le_self (by norm_num) hk').trans ht₁
    have h₁ := SqMdCount_tiny ht hl hn' (by positivity) hh he (SqMdCap t+1)
    have h₂ := SqMdCap_main ht' hd hn hk
    linarith [Real.rpow_pos_of_pos ht'' (895/1000:ℝ)]
  · have hh : ((q:ℝ)/a)/l ≤ t := (div_le_self (by positivity) hk').trans
      ((div_le_self (Nat.cast_nonneg _) ha').trans (Nat.cast_le.mpr hq))
    refine (SqMdCount_tiny ht hl hn' (by positivity) hh he M).trans ?_
    exact add_le_add_right
      (div_le_div_of_nonneg_right (SqMdMeeting_main ht' hd hn hk ha q) (Nat.cast_nonneg _)) _

end
end
