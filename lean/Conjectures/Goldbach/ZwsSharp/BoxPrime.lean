import Conjectures.Goldbach.ZwsSharp.BoxShort

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: BoxVaughan, BoxPrime. Grouped and scoped for this proof. -/
/- BoxVaughan.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve ArithmeticFunction Vaughan
open scoped Classical ArithmeticFunction.Moebius




variable {N h r m n : ℕ} {Z W : ℝ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem mangoldt_size (p : Frame N Z W) {i : ℕ} (hi : i ∈ Icc 1 N) : Λ i ≤ Z := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hi
  exact vonMangoldt_le_log.trans ((log_le_log (by positivity) (Nat.cast_le.mpr hq)).trans
    (by linarith [p.log_one]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem mu_short (u d : ℕ) : |short u μ d| ≤ 1 := by
  rw [short_apply]
  split
  · change |((μ d : ℤ):ℝ)| ≤ 1
    exact_mod_cast (abs_moebius_le_one (n:=d))
  · simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem mu_mangoldt_bound (p : Frame N Z W) (u : ℕ) {d : ℕ} (hd : d ∈ Icc 1 N) :
    |(short u μ * short u Λ : ArithmeticFunction ℝ) d| ≤ W^2 := by
  rw [← convolve_eq, convolve]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.divisors, W := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_short u i)).trans ?_
      have hv : d/i ∈ Icc 1 N :=
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hd).1
          (Nat.dvd_of_mem_divisors hi)) (Nat.pos_of_mem_divisors hi),
          (Nat.div_le_self _ _).trans (mem_Icc.mp hd).2⟩
      rw [short_apply]
      split
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        exact (mangoldt_size p hv).trans p.zw
      · simpa using p.wpos.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (p.ht d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) p.wpos.le

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem vaughan_window (u H m n : ℕ) (hu : u ≤ m) :
    window H m n Λ =
      window H m n (convolve (short u μ) ArithmeticFunction.log) -
      window H m n (convolve (short u μ * short u Λ : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ)) +
      window H m n (convolve (long u Λ) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ)) := by
  funext r χ
  simp only [Pi.add_apply,Pi.sub_apply,window_eq,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h₁ := hu.trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1
  have he := congrArg (fun f : ArithmeticFunction ℝ => f i) (vaughan u)
  simp only [add_apply,sub_apply,short_apply,not_le.mpr h₁,↓reduceIte,zero_add] at he
  rw [he,convolve_eq,convolve_eq,convolve_eq]
  push_cast
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem vaughan_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n Λ) ≤ 3*cap N h Z := by
  let u := cut Z
  have hw := p.wone
  have hz := p.zpos
  have hc : 1 ≤ W^2 := one_le_pow₀ hw
  have h₁ := short_cost p ht hh hm hn (short u μ) ArithmeticFunction.log
    (fun i _ => (mu_short u i).trans hc) (by
      intro i hi
      have hh : ¬i ≤ u := by unfold u; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (cut Z)]
      rw [short_apply,ite_eq_right hh]) (Or.inl rfl)
  have h₂ := short_cost p ht hh hm hn (short u μ * short u Λ : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ)
    (fun _ hi => mu_mangoldt_bound p u hi)
    (fun _ hi => short_product_zero hi _ _) (Or.inr (by
      intro i hi
      simp [hi.ne']))
  have h₃ : blockCost T h (window (N*h) m n
      (convolve (long u Λ) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ))) ≤ cap N h Z := by
    refine balanced_cost p (ht.high p) (mem_Icc.mp hh).1 (N*h) _ _ hm hn ?_ ?_ ?_ ?_
    · intro i _ hv
      have hg : u < i := by
        by_contra hg
        exact hv (by rw [long_apply,ite_eq_right hg])
      exact (Nat.floor_lt (by positivity : 0 ≤ Z^80)).mp hg |>.le
    · intro i hi
      rw [long_apply]
      split
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        exact mangoldt_size p hi
      · simpa using hz.le
    · intro i _ hv
      have hg : u < i := lt_of_not_ge (fun h => hv (long_product_zero h _ _))
      exact (Nat.floor_lt (by positivity : 0 ≤ Z^80)).mp hg |>.le
    · intro K hK
      refine le_trans ?_ ((p.tau_cut hK).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ p.zone (by decide : (2:ℕ) ≠ 0))
          (Nat.cast_nonneg K)))
      exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        ((coeff_bound (N*h) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) i).trans (abs_long_moebius_zeta u i)) _
  rw [vaughan_window u _ _ _ hu]
  exact (blockCost_add _ _ _ _).trans ((add_le_add
    ((blockCost_sub _ _ _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end SpectralChen.Boxes
end
end


/- BoxPrime.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed ArithmeticFunction
open scoped Classical

variable {N h r m n : ℕ} {Z W : ℝ}

def primeLog (i : ℕ) := if i.Prime then Real.log i else 0
def primeOne (i : ℕ) : ℝ := if i.Prime then 1 else 0

theorem prime_correction {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hn : n ≤ N) (m : ℕ) :
    blockCost T h (window (N*h) m n primeLog - window (N*h) m n Λ) ≤ cap N h Z := by
  refine summing_small p ht hh _ ?_
  intro r _ χ _
  rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev,window_eq,window_eq]
  have hN := p.hn
  have hu := Vaughan.twisted_prime_error χ (by exact_mod_cast (show 2 ≤ N by omega) :
    (2:ℝ) ≤ N) (s:=(Ioc m n).filter (fun i => i.Coprime (N*h))) (by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hi).1
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h₁,by simpa using h₂.trans hn⟩)
  rw [sum_filter Nat.Prime] at hu
  simp only [primeLog, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  have hw := p.wpos
  have hl : Real.log N ≤ W := by linarith [p.zw,p.log_one]
  have h₂ : Real.log N / Real.log 2 ≤ 2*W := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    nlinarith
  refine hu.trans ?_
  calc
    _ ≤ 2*W*(√(N:ℝ)*W) := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hl
      (by positivity)) (mul_nonneg (by positivity) p.hL) (by positivity)
    _ = 2*W^2*√(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ p.wone (by decide : 2 ≤ 7)) (by norm_num)) (by positivity)

theorem prime_log_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n primeLog) ≤ 4*cap N h Z := by
  rw [← sub_add_cancel (window (N*h) m n primeLog) (window (N*h) m n Λ)]
  exact (blockCost_add _ _ _ _).trans ((add_le_add
    (prime_correction p ht hh hn m) (vaughan_cost p ht hh hu hm hn)).trans_eq (by ring))

def primeAtom (H i : ℕ) : Spectrum := fun _ χ => coeff H primeLog i * χ i

theorem atom_sum (H m n : ℕ) :
    (∑ i ∈ Ioc m n, primeAtom H i) = window H m n primeLog := by
  funext r χ
  rw [spectrum_apply]
  rfl

theorem inv_atom_sum (H m n : ℕ) :
    (∑ i ∈ Ioc m n, (Real.log i)⁻¹ • primeAtom H i) = window H m n primeOne := by
  funext r χ
  rw [spectrum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,Complex.real_smul,primeAtom,coeff,primeOne,primeLog]
  by_cases hv : i.Coprime H
  · rw [ite_eq_left hv,ite_eq_left hv]
    by_cases hi : i.Prime
    · have hx := Real.log_pos (show 1 < (i:ℝ) by exact_mod_cast hi.one_lt)
      rw [ite_eq_left hi,ite_eq_left hi,Complex.ofReal_inv,Complex.ofReal_one,
        ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hx.ne')]
    · simp [hi]
  · simp [hv]

theorem prime_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n primeOne) ≤ 16*cap N h Z := by
  have hz := p.zpos
  have hk : 2 ≤ m := by
    refine le_trans (Nat.le_floor ?_) hu
    exact (by norm_cast; linarith [p.hz] : ((2:ℕ):ℝ) ≤ Z).trans
      (le_self_pow₀ p.zone (by decide : (80:ℕ) ≠ 0))
  have hd (i : ℕ) (hi : m ≤ i) : (1:ℝ)/2 ≤ Real.log i := by
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact hx.trans (log_le_log (by norm_num) (by exact_mod_cast hk.trans hi))
  have hi (i : ℕ) (h : m ≤ i) : 0 < Real.log i := by linarith [hd i h]
  have h₂ (i : ℕ) (h : m ≤ i) : (Real.log i)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (hi i h)]
    linarith [hd i h]
  rw [← inv_atom_sum]
  have hh' := hi n hm
  refine le_trans (abel_bound (blockCost T h) (cost_zero _ _) (blockCost_add _ _)
    (cost_smul _ _) hm (primeAtom (N*h)) (fun i => (Real.log i)⁻¹)
    (fun i => 2-(Real.log i)⁻¹) (C:=4*cap N h Z) (A:=2)
    (by unfold cap; positivity)
    (by rw [abs_of_pos (by positivity)]; exact h₂ n hm)
    (by simp [inv_nonneg,hh'.le]) (sub_nonneg.mpr (h₂ m le_rfl)) ?_ ?_) (by ring_nf; exact le_rfl)
  · intro i hi' _
    have hc : (Real.log (↑(i+1:ℕ)))⁻¹ ≤ (Real.log i)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (hi i hi') (log_le_log
        (by have : 2 ≤ i := hk.trans hi'; positivity) (by norm_cast; omega))
    rw [abs_of_nonneg (sub_nonneg.mpr hc)]
    linarith
  · intro i hi' hi''
    rw [atom_sum]
    exact prime_log_cost p ht hh hu hi' (hi''.trans hn)

end SpectralChen.Boxes
end
end
