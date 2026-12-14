import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Oscillation

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit ArithmeticFunction

lemma harmonic_real (n : ℕ) : (harmonic n:ℝ) = ∑ i ∈ Icc 1 n, (1:ℝ)/i := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

lemma rough_harmonic_product {N L X z : ℕ} (hl : z ≤ L) (hz : 1 ≤ z)
    (hzx : z ≤ X) (hn : N ≤ X) :
    (harmonic (z-1):ℝ) * (∑ n ∈ roughList N L, (1:ℝ)/n) ≤ (harmonic (X*X):ℝ) := by
  let T := (Icc 1 (z-1)) ×ˢ roughList N L
  let P (a : ℕ × ℕ) := a.1 * a.2
  have hv {a n b m : ℕ} (ha : (a,n) ∈ T) (hb : (b,m) ∈ T) (he : a*n = b*m) : a ∣ b := by
    have h1 : a ∈ Icc 1 (z-1) := (mem_product.mp ha).1
    have h2 : m ∈ roughList N L := (mem_product.mp hb).2
    obtain ⟨ha1,ha'⟩ := mem_Icc.mp h1
    have hc := rough_coprime ha1 (by omega) (mem_roughList.mp h2).2.2
    exact hc.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_right a n)
  have hi : Set.InjOn P ↑T := by
    rintro ⟨a,n⟩ ha ⟨b,m⟩ hb he
    have hab := Nat.dvd_antisymm (hv ha hb he) (hv hb ha (Eq.symm he))
    subst b
    have ha1 : 1 ≤ a := (mem_Icc.mp (mem_product.mp ha).1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha1 he)
  have hs : T.image P ⊆ Icc 1 (X*X) := by
    intro p hp
    obtain ⟨⟨a,n⟩,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp (mem_product.mp ha).1
    obtain ⟨hn1,hn2,_⟩ := mem_roughList.mp (mem_product.mp ha).2
    exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hn1, Nat.mul_le_mul
      (ha2.trans ((Nat.sub_le z 1).trans hzx)) (hn2.trans hn)⟩
  rw [harmonic_real,harmonic_real]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [sum_image hi]
  unfold T
  rw [sum_product,sum_mul]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  exact sum_le_sum fun n _ => by simp [P,mul_comm]

def thickness (X : ℕ) : ℝ := Real.log X / 2500

lemma rough_harmonic {N L X : ℕ} (hx : 0 < X) (hk : 1 ≤ thickness X)
    (hl : 1 ≤ L) (hlog : thickness X ≤ Real.log L) (hn : N ≤ X) :
    (∑ n ∈ roughList N L, (1:ℝ)/n) ≤ 5001 := by
  let z := min L X
  have hz : 1 ≤ z := le_min hl hx
  have hzk : thickness X ≤ Real.log z := by
    rcases min_choice L X with h|h
    · rw [show z = L from h];exact hlog
    · rw [show z = X from h];unfold thickness at *;linarith
  have h1 := log_add_one_le_harmonic (z-1)
  rw [Nat.sub_add_cancel hz] at h1
  have h2 := harmonic_le_one_add_log (X*X)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h2
  apply le_of_mul_le_mul_left _ (by linarith : 0 < thickness X)
  refine (mul_le_mul_of_nonneg_right (hzk.trans h1) (sum_nonneg fun _ _ => by positivity)).trans
    (((rough_harmonic_product (min_le_left L X) hz (min_le_right L X) hn).trans h2).trans ?_)
  unfold thickness at *
  linarith

lemma roughΛ_range (L M : ℕ) :
    ∑ n ∈ Icc L M, roughΛ L n ≤ 7 * (M:ℝ) := by
  have he := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg M : 0 ≤ (M:ℝ))
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at he
  have h0 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  calc
    _ ≤ ∑ n ∈ Icc L M, vonMangoldt n := by
      refine sum_le_sum fun n _ => ?_
      unfold roughΛ
      split
      · exact le_rfl
      · exact vonMangoldt_nonneg
    _ ≤ ∑ n ∈ Icc 0 M, vonMangoldt n := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (Nat.zero_le _) le_rfl) (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := he.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma rough_count_block {t N L : ℕ} {K : ℝ} (hk : 0 < K)
    (ht : 1 ≤ t) (hl : 1 ≤ L) (hlog : K ≤ Real.log L) :
    ‖∑ s ∈ Icc L (N/t), (invWeight t s:ℂ) * ((1:ℂ) * (roughΛ L s:ℂ))‖ ≤
      (7 * (N:ℝ)/K) * (1/t) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc L (N/t), (1/K) * roughΛ L s := by
      refine sum_le_sum fun s hs => ?_
      have hi := invWeight_mem hk ht hl hlog (mem_Icc.mp hs).1
      have hs0 : 0 ≤ roughΛ L s := by unfold roughΛ; split; exact vonMangoldt_nonneg;exact le_rfl
      rw [one_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos hi.1,abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_right hi.2 hs0
    _ ≤ (1/K) * (7 * (↑(N/t:ℕ):ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (roughΛ_range _ _) (by positivity)
    _ ≤ _ := by
      have hv : (↑(N/t:ℕ):ℝ)*t ≤ N := by exact_mod_cast Nat.div_mul_le_self N t
      field_simp
      linarith

lemma rough_cardinality {N L X : ℕ} (hx : 0 < X) (hk : 1 ≤ thickness X)
    (hl : 2 ≤ L) (hlog : thickness X ≤ Real.log L) (hn : N ≤ X) :
    ((roughList N L).card:ℝ) ≤ 1 + 40000 * (N:ℝ) / thickness X := by
  have hkp : 0 < thickness X := by linarith
  have heq : (↑((roughList N L).erase 1).card:ℝ) =
      ‖∑ n ∈ (roughList N L).erase 1, (1:ℂ)‖ := by simp
  have hd : ((roughList N L).card:ℝ) ≤ 1 + (↑((roughList N L).erase 1).card:ℝ) := by
    by_cases h1 : 1 ∈ roughList N L
    · have h2 := card_erase_add_one h1
      exact_mod_cast (show (roughList N L).card ≤ 1 + ((roughList N L).erase 1).card by omega)
    · simp [erase_eq_of_notMem h1]
  rw [heq,rough_sum_identity hl] at hd
  apply hd.trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun t ht => rough_count_block (N:=N) hkp (mem_roughList.mp ht).1
    (by omega) hlog).trans
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (rough_harmonic hx hk (by omega) hlog
    ((Nat.div_le_self N L).trans hn)) (by positivity)).trans ?_
  field_simp
  linarith

lemma real_polylog {r C : ℝ} (hr : 0 < r) (hc : 0 < C) (a : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x)^a ≤ x^r := by
  have h := (isLittleO_log_rpow_rpow_atTop (a:ℝ) hr).def (inv_pos.mpr hc)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx'
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hx') _), abs_of_nonneg (by positivity : 0 ≤ x^r)] at hx
  exact (le_inv_mul_iff₀ hc).mp hx

lemma polylog {r C : ℝ} (hr : 0 < r) (hc : 0 < C) (a : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * (Real.log X)^a ≤ (X:ℝ)^r :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (real_polylog hr hc a)

lemma thickness_large : Tendsto thickness atTop atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const
    (by norm_num : (0:ℝ)<2500)

lemma levels_log {X : ℕ} (hx : 0 < X) (hk : 1 ≤ thickness X) :
    (levels X:ℝ) ≤ 5*Real.log X := by
  have h1 := Nat.pow_log_le_self 2 hx.ne'
  have h2 := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 X)
    (show (2:ℝ)^Nat.log 2 X ≤ X by exact_mod_cast h1)
  rw [Real.log_pow] at h2
  unfold thickness at hk
  unfold levels
  push_cast
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]

lemma window_small (P : ℕ) {r C : ℝ} (hr : 0 < r) (hc : 0 < C) (a b : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      C * (↑(levels X^P:ℕ):ℝ)^a * (Real.log X)^b ≤ (X:ℝ)^r := by
  have h := polylog hr (show 0 < C * ((5:ℝ)^P)^a by positivity) (P*a+b)
  filter_upwards [h,thickness_large.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with X hl hk hx
  have hx' : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
  have hh := levels_log hx hk
  rw [Nat.cast_pow]
  apply le_trans (b:=C * ((5*Real.log X)^P)^a * (Real.log X)^b) (by gcongr)
  rw [mul_pow,mul_pow]
  rw [pow_add,pow_mul] at hl
  linarith only [hl]

def tolerance (X B : ℕ) := (1:ℝ)/((B:ℝ)^3 * thickness X)

lemma ap_log_bound {C : ℝ} (hc : 0 < C) {d N X : ℕ} (hd : 0 < d)
    (hdx : d ≤ X) (hn : 1 ≤ N) (hnx : N ≤ X) (hx : 2 ≤ X) (hk : 1 ≤ thickness X) :
    apErr C d N ≤ (9*C+2) * Real.sqrt N * (Real.log X)^2 := by
  have hlog : 1 ≤ Real.log X := by unfold thickness at hk; linarith
  have hh : (1:ℝ) ≤ 2 * d * (N:ℝ) := by
    exact_mod_cast (show 1 ≤ 2*d*N by exact Nat.mul_pos (Nat.mul_pos (by decide) hd) hn)
  have h0 : Real.log (2*(d:ℝ)*N) ≤ 3 * Real.log X := by
    have h1 : 2*(d:ℝ)*N ≤ (X:ℝ)^3 := by
      rw [pow_succ,sq]
      gcongr
      exact_mod_cast hx
    have he := Real.log_le_log (by positivity) h1
    rw [Real.log_pow,Nat.cast_ofNat] at he
    exact he
  have ht := (Real.log_le_log (by positivity : (0:ℝ) < N) (Nat.cast_le.mpr hnx)).trans
    (show Real.log X ≤ (Real.log X)^2 by nlinarith)
  have h2 := pow_le_pow_left₀ (Real.log_nonneg hh) h0 2
  exact (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * Real.sqrt N))
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.sqrt N))).trans_eq (by ring)

lemma waveErr_small {C : ℝ} (hc : 0 < C) {X B d N : ℕ}
    (hx : 2 ≤ X) (hk : 1 ≤ thickness X) (hd : 0 < d) (hdb : d ≤ B) (hbx : B ≤ X)
    (hn : 1 ≤ N) (hnx : N ≤ X)
    (hw : 27 * (9*C+2) * (B:ℝ)^5 * (Real.log X)^3 ≤ Real.sqrt N) :
    waveErr C d B N ≤ tolerance X B * N := by
  have hlog : 1 ≤ Real.log X := by unfold thickness at hk;linarith
  have hk0 : 0 < thickness X := by linarith
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have he := ap_log_bound hc hd (hdb.trans hbx) hn hnx hx hk
  have ha : 1 + 8*(B:ℝ) ≤ 9*B := by linarith
  have hδ : 0 < (B:ℝ) := by linarith
  unfold waveErr
  calc
    _ ≤ 9*(B:ℝ)*(B*(3*((9*C+2)*Real.sqrt N*(Real.log X)^2))) := by
      have := apErr_pos hc d N hn
      gcongr
    _ ≤ _ := by
      have ht : thickness X ≤ Real.log X := by unfold thickness;linarith
      rw [tolerance,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      calc
        _ = 27*(9*C+2)*(B:ℝ)^5*(Real.log X)^2 * thickness X * Real.sqrt N := by ring
        _ ≤ 27*(9*C+2)*(B:ℝ)^5*(Real.log X)^2 * Real.log X * Real.sqrt N := by gcongr
        _ = 27*(9*C+2)*(B:ℝ)^5*(Real.log X)^3 * Real.sqrt N := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)).trans_eq
          (by rw [← sq,Real.sq_sqrt (by positivity)])

lemma rough_log_threshold {X z : ℕ} (hx : 0 < X)
    (hz : (X:ℝ)^((1:ℝ)/2500) ≤ (z:ℝ)) : thickness X ≤ Real.log z := by
  have h := Real.log_le_log (by positivity) hz
  rw [Real.log_rpow (by positivity)] at h
  unfold thickness
  linarith

theorem eventually_regular {C : ℝ} (hc : APControl C) (P : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, (X:ℝ)^((1:ℝ)/2500) ≤ (z:ℝ) →
      Regular X z (levels X^P) (thickness X) 40000 (tolerance X (levels X^P)) := by
  have hc0 := hc.1
  have h1 := window_small P (show (0:ℝ)<1/5000 by norm_num)
    (show 0 < 27*(9*C+2) by positivity) 5 3
  have h2 := window_small P (show (0:ℝ)<1/2500 by norm_num) (show (0:ℝ)<3 by norm_num) 1 0
  filter_upwards [h1,h2,thickness_large.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2:ℕ)] with X hsmall hwin hk hx
  intro z hz
  let B := levels X^P
  have hb : 1 ≤ B := Nat.one_le_pow _ _ (by have := levels_three X;omega)
  have hxp : 0 < X := by omega
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  rw [pow_one,pow_zero,mul_one] at hwin
  have hh : 3*B ≤ z := by exact_mod_cast hwin.trans hz
  have hbx : B ≤ X := by
    have h3 : (X:ℝ)^((1:ℝ)/2500) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (show (1:ℝ)/2500 ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one _)
    have ht : 3*B ≤ X := by exact_mod_cast hwin.trans h3
    omega
  have hz3 : 3 ≤ z := by omega
  have hzlog := rough_log_threshold hxp hz
  refine ⟨hxp,hz3,by change 2*B ≤ z;omega,hk,by norm_num,?_,hzlog,
    ⟨C,hc,?_⟩,?_,?_⟩
  · unfold tolerance
    have : 0 < thickness X := by linarith
    positivity
  · intro d N hd hdb hzn hnx
    refine waveErr_small hc.1 hx hk hd hdb hbx (by omega) hnx (hsmall.trans ?_)
    have hv := Real.sqrt_le_sqrt (hz.trans (Nat.cast_le.mpr hzn))
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      show (1:ℝ)/2500*(1/2) = 1/5000 by norm_num] at hv
    exact hv
  · intro L Y hl hy
    exact rough_cardinality hxp hk (by omega) (hzlog.trans (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr hl))) hy
  · intro L Y hl hy
    exact (rough_harmonic hxp hk (by omega) (hzlog.trans (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr hl))) hy).trans (by norm_num)

end
end LargeBaseDigits
