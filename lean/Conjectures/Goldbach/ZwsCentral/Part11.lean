import Conjectures.Goldbach.ZwsCentral.Part08
import Conjectures.Goldbach.ZwsCentral.Part10
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- FixedFrequency.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped ComplexConjugate Classical
variable {r : ℕ} [NeZero r]

theorem charCoeff_positive (hr : 1 < r) (f : ZMod r → ℂ)
    (χ : DirichletCharacter ℂ r) :
    conj (charCoeff f χ) =
      ∑ i ∈ Ico 1 r, χ i * conj (f i) := by
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne'
  unfold charCoeff residues
  rw [sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  have hsub : (∑ a : ZMod r, conj (χ a) * f a) =
      ∑ a : ZMod r with a ≠ 0, conj (χ a) * f a := by
    symm
    apply sum_filter_of_ne
    intro a _ ha h0
    exact ha (by rw [h0, MulChar.map_nonunit χ (by simp)]; simp)
  rw [hsub, map_sum]
  apply sum_bij (fun a _ => a.val)
  · intro a ha
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (mem_filter.mp ha).2,a.val_lt⟩
  · exact fun _ _ _ _ h => ZMod.val_injective _ h
  · intro i hi
    have hi' := mem_Ico.mp hi
    have hv := ZMod.val_natCast_of_lt hi'.2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, ZMod.val_pos.mp (by rw [hv]; exact hi'.1)⟩,hv⟩
  · intro a _
    rw [map_mul, starRingEnd_self_apply, ZMod.natCast_zmod_val]

theorem signed_frequencies (hr : 1 < r) (f : ZMod r → ℂ)
    (χ : DirichletCharacter ℂ r) :
    conj (charCoeff f χ) =
      twisted (Ico 1 (r/2+1)) (fun i => conj (f i)) χ +
      χ (-1) * twisted (Ico 1 ((r-1)/2+1)) (fun i => conj (f (-i))) χ := by
  rw [charCoeff_positive hr, ← sum_Ico_consecutive _ (show 1 ≤ r/2+1 by omega)
    (show r/2+1 ≤ r by omega), twisted, twisted, mul_sum]
  congr 1
  · exact sum_congr rfl (fun _ _ => mul_comm _ _)
  · symm
    apply sum_bij (fun i _ => r-i)
    · intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [mem_Ico] at hi hj
      omega
    · intro j hj
      refine ⟨r-j, ?_, ?_⟩ <;> simp only [mem_Ico] at hj ⊢ <;> omega
    · intro i hi
      have hii := mem_Ico.mp hi
      rw [Nat.cast_sub (show i ≤ r by omega), ZMod.natCast_self, zero_sub,
        ← neg_one_mul (i : ZMod r), map_mul]
      ring

theorem interval_frequency_neg (r : ℕ) [NeZero r] (s : Finset ℕ) (x : ZMod r) :
    additiveImage r s (fun _ => 1) (-x) = conj (additiveImage r s (fun _ => 1) x) := by
  simp only [additiveImage, one_mul, mul_neg, AddChar.map_neg_eq_conj, map_sum]

theorem interval_frequency_bound {m n j : ℕ} (hmn : m ≤ n)
    (hj : j ∈ Ico 1 (r/2+1)) {X : ℝ} (hX : ((n-m:ℕ):ℝ) ≤ X) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ X ∧
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ (r:ℝ)/j := by
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simpa [ZMod.stdAddChar_apply] using hX
  · have hg := geometric_interval (r:=r) (j:=j) (mem_Ico.mpr ⟨hj₁,by omega⟩) hmn
    rw [geometricCap, min_eq_left (show j ≤ r-j by omega)] at hg
    exact hg.trans (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < j from hj₁)) (by linarith))

theorem fourth_add_bound (a b : ℂ) :
    ‖a+b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have h : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  rw [show ‖a+b‖^4 = (‖a+b‖^2)^2 by ring]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖a‖^2-‖b‖^2)])

theorem transformed_fourth (hr : 1 < r) {m n : ℕ} (hmn : m ≤ n)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) (hlen : ((n-m:ℕ):ℝ) ≤ X) :
    (∑ χ ∈ primitiveChars r, ‖charCoeff (additiveImage r (Ico m n) (fun _ => 1)) χ‖^4) ≤
    320*(r:ℝ)^3*X^2*dyadicLoss r := by
  let f := additiveImage r (Ico m n) (fun _ => 1)
  let A := Ico 1 (r/2+1)
  let B := Ico 1 ((r-1)/2+1)
  let p (i : ℕ) := conj (f i)
  let q (i : ℕ) := conj (f (-(i : ZMod r)))
  have hs : A ⊆ Icc 1 r := by
    intro i hi
    simp only [A, mem_Ico, mem_Icc] at hi ⊢
    omega
  have ht : B ⊆ A := by
    intro i hi
    simp only [A, B, mem_Ico] at hi ⊢
    omega
  have hp := four_geometric r A p hX hx hs (by
    intro i hi
    simpa only [p, f, RCLike.norm_conj] using interval_frequency_bound hmn hi hlen)
  have hq := four_geometric r B q hX hx (ht.trans hs) (by
    intro i hi
    simpa only [q, f, interval_frequency_neg, RCLike.norm_conj] using
      interval_frequency_bound hmn (ht hi) hlen)
  calc
    _ ≤ ∑ χ ∈ primitiveChars r, 8*(‖twisted A p χ‖^4 + ‖twisted B q χ‖^4) := by
      refine sum_le_sum fun χ _ => ?_
      rw [← RCLike.norm_conj, signed_frequencies hr]
      refine (fourth_add_bound _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add le_rfl
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) 4
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

end SpectralChen.LargeSieve
end
end

-- CharacterInduced.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset ArithmeticFunction DirichletCharacter
open scoped ArithmeticFunction.Moebius
variable {q r l : ℕ}

theorem coprime_sum {l : ℕ} (hl : l ≠ 0) (n : ℕ) :
    (∑ d ∈ l.divisors with d ∣ n, (μ d : ℂ)) =
      if n.Coprime l then 1 else 0 := by
  have hgcd : Nat.gcd n l ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hl))
  have hs : (l.divisors.filter fun d => d ∣ n) = (Nat.gcd n l).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hμ : (μ : ArithmeticFunction ℂ) * zeta = 1 := by
    rw [mul_comm, coe_zeta_mul_coe_moebius]
  simp only [hs, Nat.coprime_iff_gcd_eq_one]
  rw [← ArithmeticFunction.one_apply, ← hμ,
    coe_mul_zeta_apply]
  rfl

theorem sum_on_multiples (ξ : DirichletCharacter ℂ r) {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    (∑ i ∈ Ioc m n with d ∣ i, ξ i) =
      ξ d * ∑ j ∈ Ioc (m/d) (n/d), ξ j := by
  rw [Finset.mul_sum]
  symm
  apply sum_bij (fun j _ => j*d)
  · intro j hj
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hm,
      (Nat.le_div_iff_mul_le hd).mp hn⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro i hi
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hi
    refine ⟨i/d, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_, Nat.div_le_div_right hn⟩,
      Nat.div_mul_cancel hdi⟩
    rwa [Nat.div_mul_cancel hdi]
  · intro j _
    rw [Nat.cast_mul, map_mul, mul_comm]

theorem induced_interval_eq (ξ : DirichletCharacter ℂ r) (hl : l ≠ 0) (h : q = r*l)
    (m n : ℕ) :
    (∑ i ∈ Ioc m n, changeLevel (show r ∣ q from ⟨l,h⟩) ξ i) =
      ∑ d ∈ l.divisors, (μ d : ℂ) * (ξ d * ∑ j ∈ Ioc (m/d) (n/d), ξ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ l.divisors, if d ∣ i then (μ d : ℂ) * ξ i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [induced_nat ξ h, ← sum_filter, ← sum_mul, coprime_sum hl i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, sum_on_multiples ξ (Nat.pos_of_mem_divisors hd)]

theorem induced_interval [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ioc m n, χ i‖ ≤
      ((q / χ.conductor).divisors.card : ℝ) *
         (Real.sqrt χ.conductor * (1 + Real.log χ.conductor)) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ξ := χ.primitiveCharacter
  let l := q / χ.conductor
  have h : q = χ.conductor * l := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
  have hl : l ≠ 0 := by
    intro he
    exact NeZero.ne q (by rw [h, he, mul_zero])
  have hi := induced_interval_eq ξ hl h m n
  unfold ξ at hi
  rw [changeLevel_primitiveCharacter] at hi
  rw [hi]
  refine (norm_sum_le _ _).trans ?_
  have hnξ : ξ ≠ 1 := mt (conductor_decomposition χ).2.2.2.1.mp hne
  let B := Real.sqrt χ.conductor * (1 + Real.log χ.conductor)
  calc
    _ ≤ ∑ _ ∈ l.divisors, B := by
      apply sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
      refine le_trans (mul_le_of_le_one_left (by positivity) hμ) ?_
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (ξ.norm_le_one _)) ?_
      have he : Ioc (m/d) (n/d) = Ico (m/d+1) (n/d+1) := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [he]
      exact primitive_interval χ.primitiveCharacter_isPrimitive hnξ _ _
    _ = _ := by simp [l,B]

end SpectralChen.LargeSieve
end
end

-- FixedInterval.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
variable {r : ℕ} [NeZero r]

theorem four_long (hr : 1 < r) {m n : ℕ} (hmn : m ≤ n)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) (hlen : ((n-m:ℕ):ℝ) ≤ X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ico m n, χ i‖^4) ≤
    320*(r:ℝ)*X^2*dyadicLoss r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^2 by positivity)
  calc
    _ = ∑ χ ∈ primitiveChars r, ‖charCoeff (additiveImage r (Ico m n)
        (fun _ => 1)) χ‖^4 := by
      rw [sum_mul]
      refine sum_congr rfl fun χ hχ => ?_
      have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
      rw [primitive_transform hp, norm_mul, mul_pow, show 4 = 2*2 by rfl,
        pow_mul ‖gaussSum χ⁻¹ ZMod.stdAddChar‖, gauss_norm_sq hp.inv]
      simp [twisted]
    _ ≤ _ := (transformed_fourth hr hmn hX hx hlen).trans_eq (by ring)

theorem four_short (hr : 1 < r) {X : ℕ} (hX : 0 < X) (hx : (X:ℝ)^2 ≤ r)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ s, χ i‖^4) ≤
    320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r := by
  have hb := fourpoly r s (fun _ => 1) hs (A:=1) (by simp)
  simp only [twisted, one_mul, one_pow, mul_one] at hb
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hlog : (1+log ((X:ℝ)^2))^4 ≤ dyadicLoss r := by
    have hn : 0 ≤ log ((X:ℝ)^2) := log_nonneg (one_le_pow₀ hx')
    unfold dyadicLoss frequencyLoss
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
    have hle : (X:ℝ)^2 ≤ (2*r:ℝ)^2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right (log_le_log (by positivity) hle) _) 4
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith :
    (r:ℝ)+X^2 ≤ 320*r) (sq_nonneg _)) hlog (by positivity) (by positivity))

theorem four_interval (hr : 1 < r) {m n X : ℕ} (hmn : m ≤ n) (hn : n ≤ X) (hX : 0 < X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n, χ i‖^4) ≤
    320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r := by
  rcases le_total ((X:ℝ)^2) r with h|h
  · exact four_short hr hX h _ (by intro i hi; simp only [mem_Ioc, mem_Icc] at hi ⊢; omega)
  · have he : Ioc m n = Ico (m+1) (n+1) := by ext i; simp only [mem_Ioc,mem_Ico]; omega
    rw [he]
    exact four_long hr (by omega) (by positivity) h (by norm_cast; omega)

omit [NeZero r] in
theorem coprime_interval_eq (χ : DirichletCharacter ℂ r) {N : ℕ} (hN : N ≠ 0) (m n : ℕ) :
    (∑ i ∈ Ioc m n with i.Coprime N, χ i) =
      ∑ d ∈ N.divisors, (μ d : ℂ) * (χ d * ∑ j ∈ Ioc (m/d) (n/d), χ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ N.divisors, if d ∣ i then (μ d : ℂ) * χ i else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, ← sum_mul, coprime_sum hN i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, ← mul_sum, sum_on_multiples χ (Nat.pos_of_mem_divisors hd)]


theorem fourint (hr : 1 < r) {N : ℕ} (hN : N ≠ 0) {m n X : ℕ}
    (hmn : m ≤ n) (hn : n ≤ X) (hX : 0 < X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4) ≤
    tau N ^ 4 * (320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r) := by
  simp_rw [coprime_interval_eq _ hN]
  refine fourth_blocks N.divisors (primitiveChars r)
    (fun d χ => (μ d : ℂ) * (χ d * ∑ j ∈ Ioc (m/d) (n/d), χ j)) ?_
  intro d _
  refine le_trans ?_ (four_interval hr (Nat.div_le_div_right hmn : m/d ≤ n/d)
    ((Nat.div_le_self n d).trans hn) hX)
  refine sum_le_sum fun χ _ => ?_
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
  rw [norm_mul, norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (by positivity) hμ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))) 4

end SpectralChen.LargeSieve
end
end

-- FixedSubpower.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Filter Real

theorem log_loss_eventually (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (C*(1+log N))^k ≤ (N:ℝ)^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).bound
    (show 0 < ((2*C)^k)⁻¹ by positivity)
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hlog] with N hN hL
  change 1 ≤ log N at hL
  have hp : 0 ≤ log N := by linarith
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
  calc
    _ ≤ (2*C*log N)^k := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ ≤ _ := by
      rw [mul_pow]
      exact (le_inv_mul_iff₀ (by positivity)).mp hN

theorem tau_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ N → tau n ≤ (N:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk' : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 2/ε) hk)
  have he : 2 ≤ ε*k := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le
  filter_upwards [log_loss_eventually (2^k) (C:=1) (ε:=1) one_pos one_pos,
    eventually_ge_atTop 1] with N hN hN₁
  rw [one_mul, Real.rpow_one] at hN
  intro n hn hn'
  apply (pow_le_pow_iff_left₀ (tau_nonneg n) (by positivity) hk'.ne').mp
  calc
    _ ≤ ∑ i ∈ Icc 1 N, tau i ^ k := single_le_sum
      (fun i _ => pow_nonneg (tau_nonneg i) k) (mem_Icc.mpr ⟨hn,hn'⟩)
    _ ≤ N * (1 + log N)^(2^k) := tau_moment N k
    _ ≤ (N:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN₁) (by simpa using he)

def logScale := 2 + (log 2)⁻¹ + 2*log 2

theorem logScale_pos : 0 < logScale := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold logScale
  positivity

theorem logScale_bound {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (hx : X ≤ 2*N) :
    1+log ((X:ℝ)^2) ≤ logScale*(1+log N) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hL := log_nonneg hN'
  have ht := log_le_log (by positivity : 0 < (X:ℝ)) (show (X:ℝ) ≤ 2*N by exact_mod_cast hx)
  rw [log_mul (by norm_num) (by positivity)] at ht
  rw [log_pow, Nat.cast_ofNat]
  unfold logScale
  have hi : 0 < (log 2)⁻¹ := by positivity
  nlinarith

theorem dyadicLoss_nonneg (r : ℕ) : 0 ≤ dyadicLoss r := by
  unfold dyadicLoss frequencyLoss
  positivity

theorem dyadicLoss_bound {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    dyadicLoss r ≤ (logScale*(1+log N))^8 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hN : 1 ≤ N := hr.trans hrN
  have hL := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  have ht := log_le_log (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ N by exact_mod_cast hrN)
  have h₁ : ((Nat.log 2 r : ℕ):ℝ)+1 ≤ logScale*(1+log N) := by
    have hb := Real.natLog_le_logb r 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at hb
    unfold logScale
    have hi : 0 < (log 2)⁻¹ := by positivity
    nlinarith
  have h₂ := logScale_bound hN (X:=2*r) (by omega) (by omega)
  push_cast at h₂
  have h₃ : 0 ≤ log ((2*(r:ℝ))^2) :=
    log_nonneg (one_le_pow₀ (by have : 1 ≤ (r:ℝ) := (by exact_mod_cast hr); linarith))
  unfold dyadicLoss frequencyLoss
  rw [show 8 = 4+4 by rfl, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
    (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)

theorem fourint_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, [NeZero r] → 1 < r → r ≤ N →
      ∀ m n X : ℕ, m ≤ n → n ≤ X → 0 < X →
      (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4) ≤
        320*(r:ℝ)*(X:ℝ)^2*(N:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1, tau_subpower (show 0 < ε/8 by positivity),
    log_loss_eventually 8 logScale_pos (show 0 < ε/2 by positivity)] with N hN ht hl
  intro r _ hr hrN m n X hmn hn hX
  refine (fourint hr (by omega : N ≠ 0) hmn hn hX).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (tau_nonneg N) (ht N hN le_rfl) 4)
    ((dyadicLoss_bound hr.le hrN).trans hl) (dyadicLoss_nonneg _) (by positivity)).trans_eq ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem fourpoly_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) [NeZero r] (X : ℕ) (s : Finset ℕ) (a : ℕ → ℂ),
      1 ≤ X → X ≤ 2*N → s ⊆ Icc 1 X → (∀ i ∈ s, ‖a i‖ ≤ (N:ℝ)^(ε/8)) →
      (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
        ((r:ℝ)+X^2)*(X:ℝ)^2*(N:ℝ)^ε := by
  filter_upwards [eventually_ge_atTop 1,
    log_loss_eventually 4 logScale_pos (show 0 < ε/2 by positivity)] with N hN hl
  intro r _ X s a hX hx hs ha
  refine (fourpoly r s a hs ha).trans ?_
  rw [mul_assoc _ _ (((N:ℝ)^(ε/8))^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : 0 ≤ log ((X:ℝ)^2) :=
    log_nonneg (one_le_pow₀ (by exact_mod_cast hX))
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
    (logScale_bound hN hX hx) 4).trans hl) (by positivity : 0 ≤ ((N:ℝ)^(ε/8))^4)).trans_eq ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

end SpectralChen.LargeSieve
end
end

-- FixedPair.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Filter Real

def separatedTerm (s : Finset ℕ) (a : ℕ → ℂ) (N m n : ℕ)
    {r : ℕ} (χ : DirichletCharacter ℂ r) :=
  twisted s a χ * ∑ i ∈ Ioc m n with i.Coprime N, χ i

theorem separated_cauchy {r : ℕ} [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ)
    (N m n : ℕ) :
    (∑ χ ∈ primitiveChars r, ‖separatedTerm s a N m n χ‖^2)^2 ≤
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) *
      ∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4 := by
  have h := sum_mul_sq_le_sq_mul_sq (primitiveChars r) (fun χ => ‖twisted s a χ‖^2)
    (fun χ => ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^2)
  simpa only [separatedTerm, norm_mul, mul_pow, ← pow_mul] using h

theorem paired_scale {N D X r : ℝ} (hN : 0 < N) (hD : 0 < D) (hX : 0 < X)
    (hr : 0 < r) (hD₂ : D^2 ≤ N) (hrN : r ≤ N) (hDX : D*X ≤ 2*N)
    {δ ε : ℝ} (hδ : r ≤ N^(1-δ)) :
    ((r+D^2)*D^2*N^(ε/2)) * (320*r*X^2*N^(ε/2)) ≤ 2560*N^(4-δ+ε) := by
  calc
    _ = 320*(r+D^2)*r*(D*X)^2*(N^(ε/2)*N^(ε/2)) := by ring
    _ ≤ 320*(2*N)*N^(1-δ)*(2*N)^2*(N^(ε/2)*N^(ε/2)) := by
      have : r+D^2 ≤ 2*N := by linarith
      gcongr
    _ = 2560*(N^3*N^(1-δ)*(N^(ε/2)*N^(ε/2))) := by ring
    _ = _ := by
      rw [← rpow_natCast _ 3, ← rpow_add hN, ← rpow_add hN, ← rpow_add hN]
      congr 2
      push_cast
      ring


theorem separated_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (δ : ℝ) (r : ℕ) [NeZero r] (D X m n : ℕ)
      (s : Finset ℕ) (a : ℕ → ℂ), 1 < r → r ≤ N → (r:ℝ) ≤ (N:ℝ)^(1-δ) →
      1 ≤ D → D^2 ≤ N → 0 < X → D*X ≤ 2*N → m ≤ n → n ≤ X →
      s ⊆ Icc 1 D → (∀ i ∈ s, ‖a i‖ ≤ (N:ℝ)^(ε/16)) →
      (∑ χ ∈ primitiveChars r, ‖separatedTerm s a N m n χ‖^2)^2 ≤
        2560*(N:ℝ)^(4-δ+ε) := by
  filter_upwards [fourpoly_subpower (show 0 < ε/2 by positivity),
    fourint_subpower (show 0 < ε/2 by positivity), eventually_ge_atTop 1] with N hp hi hN
  intro δ r _ D X m n s a hr hrN hδ hD hD₂ hX hDX hmn hn hs ha
  have hDN : D ≤ 2*N := by nlinarith
  rw [show ε/16 = (ε/2)/8 by ring] at ha
  have h₁ := hp r D s a hD hDN hs ha
  have h₂ := hi r hr hrN m n X hmn hn hX
  refine (separated_cauchy s a N m n).trans ((mul_le_mul h₁ h₂
    (by positivity) (by positivity)).trans ?_)
  exact paired_scale (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hD₂) (by exact_mod_cast hrN) (by exact_mod_cast hDX) hδ

end SpectralChen.LargeSieve
end
end

-- FixedParseval.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped ComplexConjugate Classical

variable {N : ℕ} [NeZero N]

def middleChars (N : ℕ) [NeZero N] (δ : ℝ) : Finset (DirichletCharacter ℂ N) :=
  univ.filter fun χ : DirichletCharacter ℂ N =>
    1 < χ.conductor ∧ (χ.conductor:ℝ) ≤ (N:ℝ)^(1-δ)

theorem unit_delta {m y : ℕ} (hm : m < N) (hy : y < N) :
    (∑ χ : DirichletCharacter ℂ N, conj (χ m) * χ y) =
    if m = y ∧ m.Coprime N then (N.totient : ℂ) else 0 := by
  have he : ((m : ZMod N) = (y : ZMod N)) ↔ m = y := by
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hy] at hh
    · exact fun h => congrArg Nat.cast h
  by_cases hc : m.Coprime N
  · rw [char_delta ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    simp only [he, and_iff_left hc]
  · simp [hc, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]

theorem unit_parseval (s : Finset ℕ) (hs : s ⊆ range N) (J : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, ‖unitTransform s J χ‖^2) =
      (N.totient:ℝ) * ∑ m ∈ s with m.Coprime N, J m ^ 2 := by
  have he (χ : DirichletCharacter ℂ N) :
      ((‖unitTransform s J χ‖^2:ℝ):ℂ) =
      ∑ m ∈ s, ∑ y ∈ s, (conj (χ m) * χ y) * ((J m:ℂ) * J y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      unitTransform, map_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sum_filter,
    Complex.ofReal_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have hm' := mem_range.mp (hs hm)
  have aux : (∑ y ∈ s, ∑ χ : DirichletCharacter ℂ N,
      (conj (χ m) * χ y) * ((J m:ℂ) * J y)) =
      ∑ y ∈ s, if m = y ∧ m.Coprime N then (N.totient:ℂ)*((J m:ℂ)*J y) else 0 := by
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_mul, unit_delta hm' (mem_range.mp (hs hy)), ite_mul, zero_mul]
  rw [aux]
  by_cases hc : m.Coprime N
  · rw [ite_eq_left hc]
    simp [and_iff_left hc, hm, sq]
  · simp [hc]

theorem center_parseval (N : ℕ) [NeZero N] (J : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ N, ‖unitTransform (center N) J χ‖^2) =
      (N.totient:ℝ) * ∑ m ∈ center N, J m ^ 2 := by
  have h : (center N).filter (fun m => m.Coprime N) = center N :=
    filter_true_of_mem (fun _ hm => (mem_center.mp hm).2.2.2)
  rw [unit_parseval (center N) (filter_subset _ _), h]

end SpectralChen.LargeSieve
end
end

-- FixedMesh.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real
open scoped Classical

def cellKey (K d : ℕ) := (Nat.log 2 d, d*K/2^(Nat.log 2 d))
def cells (S : Finset ℕ) (K : ℕ) := S.image (cellKey K)
def cell (S : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) := S.filter (fun d => cellKey K d = i)
def anchor (S : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) :=
  if h : (cell S K i).Nonempty then (cell S K i).min' h else 1

theorem cell_occupied {S : Finset ℕ} {K : ℕ} {i : ℕ × ℕ} (hi : i ∈ cells S K) :
    (cell S K i).Nonempty := by
  obtain ⟨d,hd,he⟩ := mem_image.mp hi
  exact ⟨d,mem_filter.mpr ⟨hd,he⟩⟩

theorem anchor_mem {S : Finset ℕ} {K : ℕ} {i : ℕ × ℕ} (hi : i ∈ cells S K) :
    anchor S K i ∈ cell S K i := by
  rw [anchor, dite_eq_left (cell_occupied hi)]
  exact min'_mem _ _

theorem anchor_le {S : Finset ℕ} {K d : ℕ} {i : ℕ × ℕ} (hd : d ∈ cell S K i) :
    anchor S K i ≤ d := by
  rw [anchor, dite_eq_left (show (cell S K i).Nonempty from ⟨d,hd⟩)]
  exact min'_le _ _ hd

theorem cell_close {K d e : ℕ} (he : 0 < e) (hk : cellKey K d = cellKey K e) :
    d*K ≤ e*(K+1) := by
  obtain ⟨hl,hq⟩ := Prod.mk.inj hk
  rw [hl] at hq
  let t := 2^Nat.log 2 e
  have ht : 0 < t := by unfold t; positivity
  have hl' : t ≤ e := Nat.pow_log_le_self _ he.ne'
  calc
    _ ≤ (d*K/t + 1)*t := (Nat.lt_mul_div_succ _ ht).le.trans_eq (by ring)
    _ = e*K/t*t+t := by unfold t; rw [hq, add_mul, one_mul]
    _ ≤ e*K+e := Nat.add_le_add (Nat.div_mul_le_self _ _) hl'
    _ = _ := by ring

theorem cells_card {N K : ℕ} (hK : 0 < K) {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    (cells S K).card ≤ (Nat.log 2 N + 1) * (2*K) := by
  rw [← card_range (2*K), ← card_range (Nat.log 2 N+1), ← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (b:=2) (mem_Icc.mp (hS hd)).2)), mem_range.mpr ?_⟩
  change d*K/2^(Nat.log 2 d) < 2*K
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ'] at he
  exact (Nat.mul_lt_mul_of_pos_right he hK).trans_eq (by ring)

theorem band_square {b : Band} (hb : b.size ≤ 1/2) {N d : ℕ}
    (hN : 2 ≤ N) (hd : d ∈ b.mods N) : d^2 ≤ N := by
  obtain ⟨⟨hp,_⟩,_,_,hlen⟩ := Band.mem.mp hd
  have hlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from hN))
  have h : log d / log N < 1/2 := hlen.trans_le hb
  have he := (div_lt_iff₀ hlog).mp h
  have hh : log ((d:ℝ)^2) < log N := by rw [log_pow]; push_cast; linarith
  exact_mod_cast ((log_lt_log_iff (by positivity) (by positivity)).mp hh).le

def inMiddle (N x : ℕ) := N ≤ 4*x ∧ 4*x ≤ 3*N

def edges (N K : ℕ) :=
  Icc (N/4) (N/4+3*N/K+1) ∪ Icc (3*N/4) (3*N/4+3*N/K+1)

theorem edges_card (N K : ℕ) : (edges N K).card ≤ 2*(3*N/K+2) := by
  unfold edges
  refine (card_union_le _ _).trans ?_
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

theorem drift {x p N K : ℕ} (hK : 4 ≤ K) (hu : 4*p ≤ 3*N)
    (hc : x*K ≤ p*(K+1)) : 4*x ≤ 4*p+3*N/K := by
  have h₁ : (4*x-4*p)*K ≤ 3*N := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
  have h₂ := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr h₁
  omega

theorem moved_inside {x p N K : ℕ} (hK : 4 ≤ K) (hN : 0 < N)
    (hu : 4*p ≤ 3*N) (hc : x*K ≤ p*(K+1)) : x < N := by
  have h := drift hK hu hc
  have ht : 3*N/K < N := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by nlinarith)
  omega

theorem away_edges {x p N K : ℕ} (hK : 4 ≤ K) (hp : p ≤ x)
    (hc : x*K ≤ p*(K+1)) (he : x ∉ edges N K) :
    inMiddle N x ↔ inMiddle N p := by
  simp only [edges, mem_union, mem_Icc] at he
  unfold inMiddle
  by_cases hu : 4*p ≤ 3*N
  · have h := drift hK hu hc
    omega
  · omega

end SpectralChen.LargeSieve
end
end

-- FixedShift.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real
open scoped Classical
variable {N K : ℕ}

def rows (N : ℕ) := (Ico 1 N).filter fun x => x.Coprime N
def refPoint (S : Finset ℕ) (K d : ℕ) := anchor S K (cellKey K d)
def movedRow (N K : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ d ∈ S, if d ∣ x ∧ inMiddle N (refPoint S K d * (x/d)) then a d else 0
def originalRow (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ d ∈ S, if d ∣ x ∧ inMiddle N x then a d else 0

theorem row_expand [NeZero N] (b : Band) (χ : DirichletCharacter ℂ N) :
    unitTransform (center N) (b.weight N) χ =
    unitTransform (rows N) (originalRow N (b.mods N) (b.cf N)) χ := by
  have he : center N = (rows N).filter (inMiddle N) := by
    ext x
    simp only [rows, inMiddle, mem_filter, mem_center, mem_Ico]
    omega
  unfold unitTransform
  rw [he, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  by_cases hu : inMiddle N x
  · have hm : x ∈ center N := he.symm ▸ (mem_filter.mpr ⟨hx,hu⟩ :
      x ∈ (rows N).filter (inMiddle N))
    simp only [ite_eq_left hu, b.expand hm, originalRow, and_iff_left hu]
  · simp [originalRow, hu]

theorem moved_eq {S : Finset ℕ} (hs : S ⊆ Icc 1 N) (a : ℕ → ℝ) (hK : 4 ≤ K)
    {x : ℕ} (hx : x ∉ edges N K) : originalRow N S a x = movedRow N K S a x := by
  refine sum_congr rfl fun d hd => ?_
  by_cases hv : d ∣ x
  · have hi := mem_image_of_mem (cellKey K) hd
    have ha := mem_filter.mp (anchor_mem (show cellKey K d ∈ cells S K from hi))
    have hp : 0 < refPoint S K d := (mem_Icc.mp (hs ha.1)).1
    have hc := cell_close hp (K:=K) (d:=d) ha.2.symm
    have hl : refPoint S K d ≤ d := anchor_le (mem_filter.mpr ⟨hd,rfl⟩)
    have he : refPoint S K d * (x/d) ≤ x :=
      (Nat.mul_le_mul_right _ hl).trans_eq (Nat.mul_div_cancel' hv)
    have hh : x*K ≤ refPoint S K d*(x/d)*(K+1) := by
      simpa only [mul_right_comm d K, Nat.mul_div_cancel' hv,
        mul_right_comm (refPoint S K d) (K+1)] using Nat.mul_le_mul_right (x/d) hc
    simp only [away_edges hK he hh hx]
  · simp [hv]

theorem move_pointwise {S : Finset ℕ} {a : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ d ∈ S, |a d| ≤ A) {x : ℕ} (hx : 0 < x) :
    |originalRow N S a x - movedRow N K S a x| ≤ tau x * A := by
  rw [originalRow, movedRow, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ S, if d ∣ x then A else 0 := by
      refine sum_le_sum fun d hd => ?_
      have hb := ha d hd
      by_cases hv : d ∣ x
      · simp only [hv, true_and, ↓reduceIte]
        split_ifs <;> simp [hA, hb]
      · simp [hv]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hx.ne'⟩))) hA

theorem moved_error [NeZero N] (b : Band) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ d ∈ b.mods N, |b.cf N d| ≤ A) (ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ B)
    (hK : 4 ≤ K) (δ : ℝ) :
    (∑ χ ∈ middleChars N δ, ‖unitTransform (center N) (b.weight N) χ -
        unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ‖^2) ≤
    (N:ℝ) * ((edges N K).card * (B*A)^2) := by
  let f (x : ℕ) := originalRow N (b.mods N) (b.cf N) x -
    movedRow N K (b.mods N) (b.cf N) x
  have he (χ : DirichletCharacter ℂ N) :
      unitTransform (center N) (b.weight N) χ -
        unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ =
      unitTransform (rows N) f χ := by
    rw [row_expand]
    simp only [unitTransform, f, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  simp_rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [unit_parseval (rows N) (fun x hx => mem_range.mpr (mem_Ico.mp (mem_filter.mp hx).1).2)]
  apply mul_le_mul (by exact_mod_cast Nat.totient_le N) _ (by positivity) (by positivity)
  calc
    _ ≤ ∑ x ∈ rows N with x.Coprime N, if x ∈ edges N K then (B*A)^2 else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1
      by_cases hv : x ∈ edges N K
      · rw [ite_eq_left hv, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((move_pointwise hA ha h₁).trans
          (mul_le_mul_of_nonneg_right (ht x h₁ h₂.le) hA)) _
      · simp [f, moved_eq (S:=b.mods N) (filter_subset _ _) (b.cf N) hK hv, hv]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun _ h => (mem_filter.mp h).2))) (sq_nonneg _)

end SpectralChen.LargeSieve
end
end
