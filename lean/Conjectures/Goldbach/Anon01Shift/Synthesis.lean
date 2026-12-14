import Conjectures.Goldbach.Anon01Shift.Exceptional

/- On the unmarked set the shifted weight is completely multiplicative
after extension by zero. The Delta coefficient only needs multiplicativity
on coprime positive arguments and a divisor bound. -/


noncomputable section
open Finset Filter DeltaMean
open scoped Classical
namespace DeltaShift

lemma sign_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : sign (m*n) = sign m * sign n := by
  have h := (Nat.perm_primeFactorsList_mul hm.ne' hn.ne').length_eq
  rw [sign,h,List.length_append,pow_add]
  rfl

lemma missed_iff {Q : Finset ℕ} {n : ℕ} : missed Q n ↔ ∀ p ∈ Q, ¬ p ∣ n := by
  simp [missed,hits,filter_eq_empty_iff]

lemma missed_mul {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (m n : ℕ) :
    missed Q (m*n) ↔ missed Q m ∧ missed Q n := by
  rw [missed_iff,missed_iff,missed_iff]
  refine ⟨fun h => ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd n),
    fun p hp hd => h p hp (dvd_mul_of_dvd_right hd m)⟩,?_⟩
  exact fun h p hp => mt (hQ p hp).dvd_mul.mp (not_or.mpr ⟨h.1 p hp,h.2 p hp⟩)

def freeSign (Q : Finset ℕ) (n : ℕ) := if n ≠ 0 ∧ missed Q n then sign n else (0:ℝ)
def multiplier (Q : Finset ℕ) (n : ℕ) : ℂ := (freeSign Q n : ℂ)

lemma freeSign_le (Q : Finset ℕ) (n : ℕ) : |freeSign Q n| ≤ 1 := by
  unfold freeSign
  split <;> simp [abs_sign]

lemma free_one {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) : freeSign Q 1 = 1 := by
  have h : missed Q 1 := missed_iff.mpr fun p hp hd => (hQ p hp).ne_one (Nat.eq_one_of_dvd_one hd)
  simp [freeSign,h,sign]

lemma free_mul {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (m n : ℕ) :
    freeSign Q (m*n) = freeSign Q m * freeSign Q n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [freeSign]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [freeSign]
  simp only [freeSign, hm.ne',hn.ne',(Nat.mul_pos hm hn).ne', ne_eq, not_false_eq_true,
    true_and, missed_mul hQ, sign_mul hm hn]
  split_ifs <;> simp_all

lemma multiplier_le (Q : Finset ℕ) (n : ℕ) : ‖multiplier Q n‖ ≤ 1 := by
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs]
  exact freeSign_le Q n

lemma multiplier_mul {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (m n : ℕ) :
    multiplier Q (m*n) = multiplier Q m * multiplier Q n := by
  simp only [multiplier, free_mul hQ,Complex.ofReal_mul]

lemma multiplier_large {Q : Finset ℕ} {z : ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ z) {p : ℕ} (hp : p.Prime) (hz : z < p) :
    multiplier Q p = -1 := by
  have h : missed Q p := by
    refine missed_iff.mpr fun q hq hd => hz.not_ge ?_
    have he := (hp.dvd_iff_eq (hQ q hq).1.ne_one).mp hd
    exact he ▸ (hQ q hq).2
  simp [multiplier, freeSign, hp.ne_zero, h, sign, Nat.primeFactorsList_prime hp]

lemma unmarked_eq {X h : ℕ} (hh : 1 ≤ h) (Q : Finset ℕ) :
    unmarkedSum a Q X h = ∑ n ∈ Icc 1 X, a n * freeSign Q (n+h) := by
  rw [unmarkedSum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hm : missed Q (n+h)
  · rw [ite_eq_left (show hits Q (n+h) = ∅ from hm), freeSign, ite_eq_left ⟨by omega,hm⟩]
  · rw [ite_eq_right (show ¬ hits Q (n+h) = ∅ from hm), freeSign,ite_eq_right (fun he => hm he.2),mul_zero]

def aC (n : ℕ) : ℂ := a n

lemma aC_bound (hd : PrimeBound) (n : ℕ) : ‖aC n‖ ≤ (DeltaTransfer.d n:ℝ)^2 := by
  rw [aC,Complex.norm_real,Real.norm_eq_abs]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [a]
  have h : |a n| ≤ (DeltaTransfer.d n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact envelope hd n hn
  exact h.trans (le_self_pow₀ (by exact_mod_cast DeltaTransfer.d_pos hn) (by decide))

lemma aC_mul (m n : ℕ) (hc : m.Coprime n) : aC (m*n) = aC m * aC n := by
  rw [aC, a_mul m n hc,Complex.ofReal_mul]
  rfl

lemma aC_one : aC 1 = 1 := by simp [aC,a,tau_one]

end DeltaShift
end

noncomputable section
open Finset Filter DeltaMean
open scoped Classical
namespace DeltaShift

lemma transfer_budget {L H : ℝ} (hl : 1 ≤ L) (hh : 0 ≤ H) :
    (L^10)^3 * (H/L^40) + (H*(1+L)^15)/(L^10)^2 ≤
      (1+2^15)*H*L^(-(6/5):ℝ) := by
  have hl0 : 0 < L := by linarith
  have hv : 1/L^2 ≤ L^(-(6/5):ℝ) := by
    rw [one_div,← Real.rpow_natCast, ← Real.rpow_neg hl0.le]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h₁ : (L^10)^3 * (H/L^40) ≤ H * L^(-(6/5):ℝ) := by
    calc
      _ = H * (1/L^10) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl (by decide))).trans hv) hh
  have h₂ : (H*(1+L)^15)/(L^10)^2 ≤ 2^15 * H * L^(-(6/5):ℝ) := by
    calc
      _ ≤ (H*(2*L)^15)/(L^10)^2 := by gcongr; linarith
      _ = 2^15*H*(1/L^5) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl (by decide))).trans hv)
        (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def signed (Q : Finset ℕ) (h n : ℕ) : ℝ := a n * freeSign Q (n+h)

def cancellable (Q S : Finset ℕ) (H h : ℕ) : Prop :=
  DeltaTransfer.Cancellation S (fun n => multiplier Q (n+h)) ((H:ℝ)/Real.log H^40)

lemma typical_transfer {H h : ℕ} {Q S : Finset ℕ} (hd : PrimeBound)
    (hH : 1 ≤ H) (hl : 1 ≤ Real.log H) (hs : S ⊆ Icc 1 H)
    (hc : cancellable Q S H h) :
    |∑ n ∈ S, signed Q h n| ≤ (1+2^15)*H*Real.log H^(-(6/5):ℝ) := by
  have hl0 : 0 < Real.log H := by linarith
  have h4 : ∑ n ∈ S, (DeltaTransfer.d n : ℝ)^4 ≤ H*(1+Real.log H)^15 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (DeltaTransfer.moment hH)
  have h := DeltaTransfer.transfer (fun n hn => (mem_Icc.mp (hs hn)).1)
    (fun n => multiplier_le Q (n+h)) (by positivity) (by positivity : 0 < Real.log H^10)
    hc aC (aC_bound hd) aC_one aC_mul
  rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_sum]
  simp only [signed, Complex.ofReal_mul]
  refine h.trans ?_
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right h4 (by positivity))).trans
    (transfer_budget hl (Nat.cast_nonneg _))

lemma signed_le {Q : Finset ℕ} (S : Finset ℕ) (h : ℕ) :
    |∑ n ∈ S, signed Q h n| ≤ ∑ n ∈ S.filter (fun n => missed Q (n+h)), |a n| := by
  rw [sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [signed,abs_mul]
  split
  · exact mul_le_of_le_one_right (abs_nonneg _) (freeSign_le _ _)
  · rename_i hm
    rw [freeSign,ite_eq_right (fun e => hm e.2),abs_zero,mul_zero]

def Anchor (X h H : ℕ) := h ∣ H ∧ X+h < H ∧ H ≤ 4*X

lemma anchor_exists {X h : ℕ} (hh : 1 ≤ h) (hx : h ≤ X) : ∃ H, Anchor X h H := by
  refine ⟨h*((X+h)/h+1),dvd_mul_right _ _,Nat.lt_mul_div_succ _ hh,?_⟩
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (X+h) h
  omega

lemma lift_rate {X H : ℕ} {ε : ℝ} (hx : 0 < X) (hl : 1 ≤ Real.log X)
    (hxH : X ≤ H) (hH : H ≤ 4*X) (he : 0 < ε) :
    (H:ℝ)*Real.log H^(-(6/5):ℝ) ≤ 4*X*Real.log X^exponent ε := by
  have hl0 : 0 < Real.log X := by linarith
  have hmono := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxH)
  have he' : -(6/5:ℝ) ≤ exponent ε := by
    have hp : (4/5:ℝ) ≤ 8/(3*Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_d2]
    unfold exponent
    linarith
  refine mul_le_mul (by exact_mod_cast hH) ?_ (by positivity) (by positivity)
  exact (Real.rpow_le_rpow_of_nonpos hl0 hmono (by norm_num : -(6/5:ℝ) ≤ 0)).trans
    (Real.rpow_le_rpow_of_exponent_le hl he')

end DeltaShift
end

noncomputable section
open Finset Filter DeltaMean
open scoped Classical
namespace DeltaShift

def TypicalInput (η α : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ≤ X → Anchor X h H →
    ∃ (P : ℕ → Prop) (Y : ℕ) (D R : ℕ → ℕ),
      Factors H (ceiling α H) Y P D R ∧ family η H (rareSet H P) ∧
      cancellable (window α H) ((Icc 1 X).filter P) H h

lemma split_unmarked {X h H : ℕ} (hh : 1 ≤ h) (ha : Anchor X h H)
    {P : ℕ → Prop} {Q : Finset ℕ} {B : ℝ} (hd : PrimeBound)
    (hl : 1 ≤ Real.log H) (hc : cancellable Q ((Icc 1 X).filter P) H h)
    (hr : ∀ S ⊆ rareSet H P, (∀ n ∈ S, missed Q (n+h)) →
      ∑ n ∈ S, |a n| ≤ B*H*Real.log H^(-(6/5):ℝ)) :
    |unmarkedSum a Q X h| ≤ ((1+2^15)+B)*H*Real.log H^(-(6/5):ℝ) := by
  have hsize := ha.2.1
  have hsub : Icc 1 X ⊆ Icc 1 H := Icc_subset_Icc le_rfl (by omega)
  have h1 := typical_transfer hd (by omega) hl ((filter_subset _ _).trans hsub) hc
  let T := (Icc 1 X).filter fun n => ¬ P n
  have hs : T ⊆ rareSet H P := filter_subset_filter _ hsub
  have h2 := (signed_le (Q := Q) T h).trans (hr _ ((filter_subset _ _).trans hs)
    (fun _ h => (mem_filter.mp h).2))
  rw [unmarked_eq hh]
  change |∑ n ∈ Icc 1 X, signed Q h n| ≤ _
  rw [← sum_filter_add_sum_filter_not (Icc 1 X) P]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma rate2 {ε : ℝ} {L : ℝ} (he : 0 < ε) (hl : 1 ≤ L) :
    1 / L^2 ≤ L ^ exponent ε := by
  have hl0 : 0 < L := by linarith
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hl0.le]
  apply Real.rpow_le_rpow_of_exponent_le hl
  unfold exponent
  have : 0 < 8 / (3 * Real.pi) := by positivity
  push_cast
  linarith

/- All eventual bounds are fixed before X and h. The auxiliary multiple H of h
satisfies X+h < H and H ≤ 4*X. Use the window at H in the estimate at X. -/
set_option maxHeartbeats 800000 in
theorem synthesis {η α : ℝ} (hd : PrimeBound) (hm : DeltaTransfer.MertensUpper)
    (hη : η/8+3*DeltaTransfer.total*η ≤ 1/100)
    (hα : 0 < α) (ha : α ≤ 1/500)
    (ht : TypicalInput η α) {ε : ℝ} (he : 0 < ε) :
    goal a ε := by
  obtain ⟨A,hA,hmark⟩ := marked_uniform
  obtain ⟨B,hB,hrare⟩ := rare_bound hd hm hη hα ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((((hmark.and (window_band hα)).and (eventually_ge_atTop 1)).and
      (log_atTop.eventually_ge_atTop 1)).and (ht.and hrare))
  let C := (1:ℝ)+2^15+B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨A+C*4,by positivity,N,fun X hNX h hh hh' => ?_⟩
  obtain ⟨H,hanchor⟩ := anchor_exists hh hh'
  have hXH : X ≤ H := (Nat.le_add_right X h).trans hanchor.2.1.le
  obtain ⟨⟨⟨⟨hmark,hband⟩,hx⟩,hl⟩,_⟩ := hN X hNX
  obtain ⟨ht,hrare⟩ := (hN H (hNX.trans hXH)).2
  obtain ⟨P,Y,D,R,hf,hfam,hcanc⟩ := ht X h hh hh' hanchor
  have hlH := hl.trans (Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hXH))
  have hr := hrare h hh (hh'.trans hXH) P Y D R hf hfam
  have hfree := split_unmarked hh hanchor hd hlH hcanc hr
  have hwin := hband H hXH hanchor.2.2
  have hmain := hmark _ hwin h hh hh'
  rw [← mul_one_div] at hmain
  have h1 := hmain.trans (mul_le_mul_of_nonneg_left (rate2 he hl) (by positivity))
  have h2 : |unmarkedSum a (window α H) X h| ≤ C*4*X*Real.log X^exponent ε := by
    rw [mul_assoc,mul_assoc C,← mul_assoc (4:ℝ)]
    rw [mul_assoc] at hfree
    exact hfree.trans (mul_le_mul_of_nonneg_left (lift_rate hx hl hXH hanchor.2.2 he) hc.le)
  have h3 := abs_sub_le (corr a X h) (unmarkedSum a (window α H) X h) 0
  rw [sub_zero,sub_zero] at h3
  rw [add_mul,add_mul]
  exact h3.trans (add_le_add h1 h2)

lemma parameters : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η/8 ≤ 1/500 ∧
    η/8+3*DeltaTransfer.total*η ≤ 1/100 := by
  have ht := DeltaTransfer.total_nn
  let s := 3*DeltaTransfer.total + 1
  have hs : 1 ≤ s := by unfold s; linarith
  have hs0 : 0 < s := by linarith
  refine ⟨1/(1000*s),by positivity,?_,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [div_right_comm,div_le_iff₀ (by positivity)]; linarith
  · have he : s*(1/(1000*s)) = 1/1000 := by field_simp
    have hp : 0 < 1/(1000*s) := by positivity
    dsimp only [s] at he hp ⊢
    linarith

end DeltaShift
end
