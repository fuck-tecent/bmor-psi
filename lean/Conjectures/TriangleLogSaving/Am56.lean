import Mathlib

open MeasureTheory Set

namespace Mean56

theorem shift_support (f : ℝ → ℝ) (hs : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) (B : ℝ) :
    ∃ S : Finset ℤ, ∀ s : ℝ, |s| ≤ B → ∀ k ∉ S, f (s+(k:ℝ)*h) = 0 := by
  obtain ⟨C, hC⟩ := hs.isCompact.isBounded.exists_norm_le
  let N := ⌈(C+B)/h⌉
  refine ⟨Finset.Icc (-N) N, fun s hsb k hk => ?_⟩
  by_contra he
  have hq : |s+(k:ℝ)*h| ≤ C := hC _ (subset_tsupport f he)
  have hr : |(k:ℝ)| ≤ (N:ℝ) := by
    refine le_trans ((le_div_iff₀ hh).mpr ?_) (Int.le_ceil _)
    rw [← abs_of_pos hh, ← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hq).1,(abs_le.mp hq).2,
      (abs_le.mp hsb).1,(abs_le.mp hsb).2]
  apply hk
  exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp hr)

theorem period (f : ℝ → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) :
    (∀ s : ℝ, Summable (fun k : ℤ => f (s+k*h))) ∧
    IntegrableOn (fun s : ℝ => ∑' k : ℤ, f (s+k*h)) (Icc 0 h) ∧
    (∫ s in Icc 0 h, ∑' k : ℤ, f (s+k*h)) = ∫ t : ℝ, f t := by
  constructor
  · intro s
    obtain ⟨S,hS⟩ := shift_support f hs hh |s|
    exact summable_of_ne_finset_zero (hS s le_rfl)
  obtain ⟨S,hS⟩ := shift_support f hs hh h
  have he : EqOn (fun s : ℝ => ∑' k : ℤ, f (s+k*h))
      (fun s : ℝ => ∑ k ∈ S, f (s+k*h)) (Icc 0 h) := by
    intro s hsh
    exact tsum_eq_sum (hS s (by rw [abs_of_nonneg hsh.1]; exact hsh.2))
  have c (k : ℤ) : Continuous (fun s : ℝ => f (s+k*h)) :=
    hc.comp (continuous_id.add continuous_const)
  constructor
  · exact (Continuous.integrableOn_Icc (continuous_finsetSum _ (fun k _ => c k))).congr_fun
      he.symm measurableSet_Icc
  rw [setIntegral_congr_fun measurableSet_Icc he,
    integral_finsetSum S (fun k _ => (c k).integrableOn_Icc)]
  have fd : IsAddFundamentalDomain (AddSubgroup.zmultiples h) (Ioc 0 h) volume := by
    simpa using isAddFundamentalDomain_Ioc hh 0
  let b : ℤ → AddSubgroup.zmultiples h :=
    fun k => ⟨(k:ℝ)*h, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, zsmul_eq_mul h k⟩⟩
  have hb : Function.Bijective b := by
    constructor
    · intro k l hkl
      have e : (k:ℝ)*h = (l:ℝ)*h := congrArg Subtype.val hkl
      exact_mod_cast mul_right_cancel₀ hh.ne' e
    · intro z
      obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
      exact ⟨k, Subtype.ext ((zsmul_eq_mul h k).symm.trans hk)⟩
  rw [fd.integral_eq_tsum'' f (hc.integrable_of_hasCompactSupport hs),
      ← (Equiv.ofBijective b hb).tsum_eq]
  have key (k : ℤ) :
      (∫ x in Ioc 0 h, f ((Equiv.ofBijective b hb) k +ᵥ x)) =
        ∫ x in Icc 0 h, f (x+k*h) := by
    change (∫ x in Ioc 0 h, f ((k:ℝ)*h + x)) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc (fun x _ => by rw [add_comm])
  simp_rw [key]
  symm
  apply tsum_eq_sum
  intro k hk
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hsh
  exact hS s (by rw [abs_of_nonneg hsh.1]; exact hsh.2) k hk

end Mean56



open MeasureTheory Set

namespace Mean56

lemma supp_fin {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℂ) (G : ℝ → ℝ)
    (hs : HasCompactSupport G) (S : Finset (Fin n)) :
    HasCompactSupport (fun t : ℝ => ∑ j ∈ S, a j*(G (x j-t):ℂ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasCompactSupport, tsupport, Function.support]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    have hq : HasCompactSupport (fun t : ℝ => (G (x j-t):ℂ)) :=
      (hs.comp_homeomorph (Homeomorph.subLeft (x j))).comp_left
        (g:=fun u : ℝ => (u:ℂ)) (by simp)
    exact HasCompactSupport.add (f:=fun t => a j*(G (x j-t):ℂ))
      (hq.mul_left (f:=fun _ => a j)) ih

lemma eval_inner {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ) :
    ‖∑ i, a i * (u i:ℂ)‖^2 =
    ∑ i, ∑ j, (a i * star (a j)).re * (u i * u j) := by
  have h (z : ℂ) : ‖z‖^2 = (z * (starRingEnd ℂ) z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rfl

lemma energy {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℂ) (G : ℝ → ℝ)
    (hc : Continuous G) (hs : HasCompactSupport G) :
    (∫ t : ℝ, ‖∑ j, a j*(G (x j-t):ℂ)‖^2) =
    ∑ i, ∑ j, (a i * star (a j)).re * ∫ t : ℝ, G t * G (t+(x j-x i)) := by
  have hint (i j : Fin n) : Integrable (fun t : ℝ =>
      (a i * star (a j)).re * (G (x i-t)*G (x j-t))) := by
    apply Integrable.const_mul
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · fun_prop
    · exact (hs.comp_homeomorph (Homeomorph.subLeft (x i))).mul_right
        (f':=fun t => G (x j-t))
  simp_rw [show ∀ t, ‖∑ j, a j*(G (x j-t):ℂ)‖^2 =
      ∑ i, ∑ j, (a i * star (a j)).re * (G (x i-t)*G (x j-t))
      from fun t => eval_inner a (fun j => G (x j-t))]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, ← integral_sub_left_eq_self
    (fun t : ℝ => G t * G (t+(x j-x i))) volume (x i)]
  simp_rw [show ∀ t : ℝ, x i-t+(x j-x i) = x j-t from fun t => by ring]

end Mean56

theorem Conjectures.TriangleLogSaving.Am56 : open MeasureTheory in
open scoped Classical in
∀ (n : ℕ) (x : Fin n → ℝ) (a : Fin n → ℂ) (G : ℝ → ℝ) (h : ℝ),
Continuous G → HasCompactSupport G → 0 < h →
let W := fun t : ℝ => ∑ j, a j*(G (x j-t):ℂ)
let P := fun s : ℝ => ∑' k : ℤ, ‖W (s+k*h)‖^2
let K := fun d : ℝ => ∫ t : ℝ, G t * G (t+d)
(∀ s, Summable (fun k : ℤ => ‖W (s+k*h)‖^2)) ∧
IntegrableOn P (Set.Icc 0 h) ∧
(∫ s in Set.Icc 0 h, P s) = ∑ i, ∑ j, (a i * star (a j)).re * K (x j-x i) := by
  intro n x a G h hc hs hh W P K
  have hw : Continuous W := by
    unfold W
    fun_prop
  have hwc : HasCompactSupport W := Mean56.supp_fin x a G hs Finset.univ
  have hsq : HasCompactSupport (fun t : ℝ => ‖W t‖^2) :=
    hwc.norm.comp_left (g:=fun u : ℝ => u^2) (by simp)
  obtain ⟨h₁,h₂,h₃⟩ := Mean56.period (fun t : ℝ => ‖W t‖^2) (hw.norm.pow 2) hsq hh
  exact ⟨h₁, h₂, h₃.trans (Mean56.energy x a G hc hs)⟩
