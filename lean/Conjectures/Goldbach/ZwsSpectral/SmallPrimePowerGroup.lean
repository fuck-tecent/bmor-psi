import Conjectures.Goldbach.ZwsSpectral.BoxBilinearGroup
import Conjectures.Goldbach.ZwsSpectral.FixedDivisorsGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- SmallPrimePower.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Filter Real LargeSieve
open scoped Classical Topology

def prefixLog {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℕ) :=
  ∑ p ∈ Ioc 0 x with p.Prime, (log p : ℂ) * χ p

def prefixOne {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℕ) :=
  ∑ p ∈ Ioc 0 x with p.Prime, χ p

lemma range_log {δ : ℝ} (_hδ : 0 < δ) {N x : ℕ}
    (hN : 1 < N) (hx : (N:ℝ)^δ ≤ x) :
    δ * log N ≤ log x := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  simpa [Real.log_rpow hp] using log_le_log (by positivity) hx

lemma log_budget (A : ℕ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * (log N)^A ≤ (N:ℝ)^δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) hδ).bound
    (show 0 < (|C|+1)⁻¹ by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2] with N hx hN
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp.le _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hx
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C|+1)
    (by positivity)).trans ((le_inv_mul_iff₀ (by positivity)).mp hx)

lemma rescale_log (A : ℕ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, (N:ℝ)^δ ≤ x →
      C * (log N)^A ≤ (log x)^(A+1) := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually (eventually_ge_atTop (C/δ^(A+1))),
    eventually_ge_atTop 2] with N hx hN
  intro x hu
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have hq : C ≤ log N * δ^(A+1) := (div_le_iff₀ (by positivity)).mp hx
  exact (mul_le_mul_of_nonneg_right hq (pow_nonneg hp.le A)).trans
    ((show log N * δ^(A+1) * log N^A = (δ*log N)^(A+1) by
      rw [mul_pow,pow_succ (log N)]; ring).le.trans
      (pow_le_pow_left₀ (by positivity) (range_log hδ hN hu) _))

lemma uniform_power_error (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, (N:ℝ)^δ ≤ x → x ≤ N →
      (Real.log x / Real.log 2) * (Real.sqrt x * Real.log x)
        ≤ (x:ℝ)/(log N)^A := by
  filter_upwards [log_budget (A+2) (half_pos hδ) ((log 2)⁻¹),eventually_ge_atTop 2]
    with N hl hN
  intro x hx hxN
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx' : (0:ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have hm := log_le_log hx' (Nat.cast_le.mpr hxN)
  have hxL := (mul_pos hδ hp).le.trans (range_log hδ hN hx)
  have ht : (log 2)⁻¹ * (log N)^(A+2) ≤ √(x:ℝ) := by
    refine hl.trans ?_
    rw [sqrt_eq_rpow,div_eq_mul_one_div δ,Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have ha := log_pos (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (log N / log 2) * (√(x:ℝ) * log N) * log N ^ A := by gcongr
    _ = ((log 2)⁻¹ * (log N)^(A+2)) * √(x:ℝ) := by rw [pow_add]; ring
    _ ≤ √(x:ℝ)*√(x:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem prime_abel {r : ℕ} (χ : DirichletCharacter ℂ r) {x m : ℕ}
    (hm : 2 ≤ m) (hx : m ≤ x) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, m ≤ i → i ≤ x → ‖prefixLog χ i‖ ≤ C) :
    ‖prefixOne χ x‖ ≤ m + 8*C := by
  let f (p : ℕ) := if p.Prime then (log p : ℂ)*χ p else 0
  have hd (i : ℕ) (hi : m ≤ i) : (1:ℝ)/2 ≤ log i := by
    have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at ht
    exact ht.trans (log_le_log (by norm_num) (by exact_mod_cast hm.trans hi))
  have hi (i : ℕ) (hh : m ≤ i) : 0 < log i := by linarith [hd i hh]
  have h₂ (i : ℕ) (hh : m ≤ i) : (log i)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (hi i hh)]
    linarith [hd i hh]
  have ht : ‖∑ j ∈ Ioc m x, (log j)⁻¹ • f j‖ ≤ 2*2*(2*C) := by
    refine abel_bound (fun z : ℂ => ‖z‖) (by simp) norm_add_le
      (by intros; simp) hx f (fun i => (log i)⁻¹)
      (fun i => 2-(log i)⁻¹) (by positivity) ?_ ?_
      (sub_nonneg.mpr (h₂ m le_rfl)) ?_ ?_
    · rw [abs_of_pos (inv_pos.mpr (hi x hx))]
      exact h₂ x hx
    · simpa using (inv_nonneg.mpr (hi x hx).le)
    · intro i hh _
      have hv : (log (↑(i+1:ℕ)))⁻¹ ≤ (log i)⁻¹ :=
        by simpa only [one_div] using one_div_le_one_div_of_le (hi i hh) (log_le_log
          (by have : 2 ≤ i := hm.trans hh; positivity) (by norm_cast; omega))
      rw [abs_of_nonneg (sub_nonneg.mpr hv)]
      linarith
    · intro i hm' hx'
      have he : (∑ j ∈ Ioc m i, f j) = prefixLog χ i - prefixLog χ m := by
        simp only [prefixLog,sum_filter, f]
        exact eq_sub_of_add_eq' (sum_Ioc_consecutive _ (Nat.zero_le m) hm')
      rw [he]
      exact (norm_sub_le _ _).trans ((add_le_add (h i hm' hx') (h m le_rfl hx)).trans_eq
        (by ring))
  have hsum : prefixOne χ x =
      prefixOne χ m + ∑ j ∈ Ioc m x, (log j)⁻¹ • f j := by
    simp only [prefixOne,sum_filter]
    rw [← sum_Ioc_consecutive (fun p : ℕ => if p.Prime then χ p else 0) (Nat.zero_le m) hx]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    unfold f
    split
    · next hp =>
      have hl := log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
      rw [Complex.real_smul,Complex.ofReal_inv,← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast hl.ne'),one_mul]
    · simp
  have hm' : ‖prefixOne χ m‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun (p : ℕ) _ => χ.norm_le_one (p:ZMod r)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (by simp))
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add hm' (ht.trans_eq (by ring)))

end SpectralChen.Boxes
end
end

-- SmallRanges.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Filter Real
open scoped Classical Topology

def LogInput : Prop :=
  ∀ (A C : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
      1 < r → r ≤ cutoff C N → χ.IsPrimitive →
        ∀ x : ℕ, (N:ℝ)^δ ≤ x → x ≤ N → ‖prefixLog χ x‖ ≤ 2*x/(log N)^A

def noStar (C N : ℕ) : Star N (cutoff C N) := ⟨N+1,1,Or.inl rfl⟩

theorem small_of_log (h : LogInput) : SmallInput := by
  intro C A δ hδ
  refine ⟨noStar C, tendsto_atTop.2 (fun b => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop b] with N hN
    exact le_trans hN (Nat.le_succ _)
  have hu := half_pos hδ
  have ht := (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h (A+1) C _ hu, log_budget A hu 4,
    ht.eventually (eventually_ge_atTop 2),hl.eventually (eventually_ge_atTop 32)]
    with N hw hq hp hh
  change (2:ℝ) ≤ (N:ℝ)^(δ/2) at hp
  change (32:ℝ) ≤ log N at hh
  have hL : 0 < log N := by linarith
  let m := ⌈(N:ℝ)^(δ/2)⌉₊
  have hm : (N:ℝ)^(δ/2) ≤ m := Nat.le_ceil _
  have hm' : 2 ≤ m := by exact_mod_cast hp.trans hm
  have hm'' : (m:ℝ) ≤ 2*(N:ℝ)^(δ/2) := by
    have hc : (m:ℝ) < (N:ℝ)^(δ/2)+1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    linarith
  intro r inst χ hr hQ hχ _ x hx hu'
  have hp' := Real.rpow_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (δ/2)
  have hx' : (N:ℝ)^(δ/2)*(N:ℝ)^(δ/2) ≤ x := by
    have hn : 0 < (N:ℝ) := by
      by_contra! hz
      rw [le_antisymm hz (Nat.cast_nonneg N),Real.zero_rpow hu.ne'] at hp
      norm_num at hp
    rw [← Real.rpow_add hn,add_halves]
    exact hx
  have hmx : m ≤ x := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact hm''.trans ((mul_le_mul_of_nonneg_right hp hp').trans hx')
  have ha : (m:ℝ) * (log N)^A ≤ (x:ℝ)/2 := by
    have h₀ := mul_le_mul_of_nonneg_left hq hp'
    have h₁ := mul_le_mul_of_nonneg_right hm'' (pow_nonneg hL.le A)
    linarith
  have hb : 8*(2*x/(log N)^(A+1)) ≤ ((x:ℝ)/2)/(log N)^A := by
    rw [pow_succ]
    have he : 0 < (log N)^A := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  have hc : (Icc 1 x : Finset ℕ) = Ioc 0 x := by ext; simp only [mem_Icc,mem_Ioc]; omega
  rw [hc]
  refine le_trans (prime_abel χ hm' hmx (C:=2*x/(log N)^(A+1)) (by positivity)
    (fun i hi ht' => (hw r χ hr hQ hχ i (hm.trans (by exact_mod_cast hi))
      (ht'.trans hu')).trans (by gcongr))) ?_
  have hd := (le_div_iff₀ (show 0 < (log N)^A by positivity)).mpr ha
  exact (add_le_add hd hb).trans_eq (by rw [← add_div,add_halves])

end SpectralChen.Boxes
end
end

-- SmallTransfer.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Filter Real
open scoped Classical Topology

def AbscissaBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*χ n‖ ≤
          M*x*(Real.log x)^(-A)

theorem log_input (h : AbscissaBound) : LogInput := by
  intro A C δ hδ
  obtain ⟨M,hM,x₀,h₀,hs⟩ := h ((A+1:ℕ):ℝ) ((C+1:ℕ):ℝ)
    (by positivity) (by positivity)
  have ht := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (max 2 x₀)),
    uniform_power_error A hδ,rescale_log A hδ M,rescale_log C hδ 1,
    eventually_ge_atTop 2] with N hN hw ha hc h₂
  intro r inst χ hr hQ hχ x hx hxN
  have hLog := log_pos (show 1 < (N:ℝ) by exact_mod_cast h₂)
  have hh : max 2 x₀ ≤ (x:ℝ) := le_trans hN hx
  have h₂x := (le_max_left _ _).trans hh
  have h₀x := (le_max_right _ _).trans hh
  have hX := log_pos (h₀.trans_le h₀x)
  have hq : (r:ℝ) ≤ log x ^ ((C+1:ℕ):ℝ) := by
    have h₁ : (r:ℝ) ≤ log N ^ C := (Nat.cast_le.mpr hQ).trans
      (Nat.floor_le (pow_nonneg hLog.le C))
    simpa only [Real.rpow_natCast,one_mul] using h₁.trans (by simpa using hc x hx :
      log N ^ C ≤ log x ^ (C+1))
  have hχ' : χ ≠ 1 := by
    intro he
    have hh := (DirichletCharacter.isPrimitive_def _).mp hχ
    rw [he,DirichletCharacter.conductor_one] at hh
    omega
  have hb := hs x h₀x r (NeZero.pos _) hq χ hχ hχ'
  rw [Nat.floor_natCast,Real.rpow_neg hX.le,Real.rpow_natCast] at hb
  have hmain : M*x*((log x)^(A+1))⁻¹ ≤ (x:ℝ)/(log N)^A := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (show M*(x:ℝ)*log N^A = (x:ℝ)*(M*log N^A) by ring).le.trans
      (mul_le_mul_of_nonneg_left (ha x hx) (by positivity))
  have ht' := Vaughan.twisted_prime_error χ h₂x (s:=Ioc 0 x)
    (by rw [Nat.floor_natCast])
  unfold prefixLog
  have hnorm (z w : ℂ) : ‖w‖ ≤ ‖z‖ + ‖z-w‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z-w)
  exact (le_trans (hnorm _ _)
    (add_le_add (hb.trans hmain) (ht'.trans (hw x hx hxN)))).trans_eq (by ring)

end SpectralChen.Boxes
end
end
