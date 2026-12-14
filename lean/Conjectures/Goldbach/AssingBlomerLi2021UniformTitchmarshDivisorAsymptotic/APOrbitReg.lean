import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitLattice

/-! Uniform derivative bounds for the compact weights at either completion. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {n : ℕ} {A B S T : ℝ}

structure Reg (n : ℕ) (A S : ℝ) (f : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  base : 1 ≤ A
  scale : 1 ≤ S
  bound : ∀ x j, j ≤ n → ‖iteratedDeriv j f x‖ ≤ A * S^j

theorem Reg.le (h : Reg n A S f) (ha : A ≤ B) (hs : S ≤ T) : Reg n B T f := by
  refine ⟨h.smooth,h.base.trans ha,h.scale.trans hs,fun x j hj => (h.bound x j hj).trans ?_⟩
  have := h.scale
  have := h.base.trans ha
  gcongr

theorem Reg.val (h : Reg n A S f) (x : ℝ) : ‖f x‖ ≤ A := by
  simpa using h.bound x 0 (Nat.zero_le _)

theorem Reg.const (c : E) (hc : ‖c‖ ≤ A) (ha : 1 ≤ A) (hs : 1 ≤ S) :
    Reg n A S (fun _ : ℝ => c) := by
  refine ⟨contDiff_const,ha,hs,?_⟩
  intro x j _
  cases j with
  | zero => simpa
  | succ j =>
    rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _), norm_zero]
    positivity

theorem Reg.affine (h : Reg n A 1 f) (s b : ℝ) (hs : |s| ≤ S) (hS : 1 ≤ S) :
    Reg n A S (fun x => f (s*x+b)) := by
  have hd : ContDiff ℝ ∞ (fun x : ℝ => f (x+b)) :=
    h.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨hd.comp (contDiff_const.mul contDiff_id),h.base,hS,?_⟩
  intro x j hj
  rw [iteratedDeriv_comp_const_smul (hd.of_le (show (j:WithTop ℕ∞) ≤ ∞ by simp)) s,
    iteratedDeriv_comp_add_const,norm_smul,norm_pow,Real.norm_eq_abs,mul_comm]
  have hb := h.bound (s*x+b) j hj
  rw [one_pow,mul_one] at hb
  have := h.base
  gcongr

theorem Reg.comp {u : ℝ → ℝ} (h : Reg n A S f) (hu : Reg n B 1 u) :
    Reg n ((n.factorial:ℝ)*A*B^n) S (f ∘ u) := by
  have hA := h.base
  have hB := hu.base
  have hs := h.scale
  have hl : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  refine ⟨h.smooth.comp hu.smooth,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hl hA) (one_le_pow₀ hB), hs, ?_⟩
  intro x j hj
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hc : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f (u x)‖ ≤ A * S^j := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (h.bound _ _ (hi.trans hj)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hi)
      (zero_le_one.trans hA))
  have hd : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i u x‖ ≤ B^i := by
    intro i hi hij
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa only [one_pow,mul_one] using (hu.bound x i (hij.trans hj)).trans
      (by simpa using le_self_pow₀ hB (show i ≠ 0 by omega) : B * 1^i ≤ B ^ i)
  refine (norm_iteratedFDeriv_comp_le h.smooth hu.smooth (by simp) x hc hd).trans ?_
  rw [show (n.factorial:ℝ)*A*B^n*S^j = n.factorial * (A*S^j)*B^n by ring]
  have hfac := Nat.factorial_le hj
  gcongr

theorem Reg.mul {v w : ℝ → ℂ} (hf : Reg n A S v) (hg : Reg n B S w) :
    Reg n (2^n*A*B) S (fun x => v x*w x) := by
  have hA := hf.base
  have hB := hg.base
  have hs := hf.scale
  refine ⟨hf.smooth.mul hg.smooth,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hB,hs,?_⟩
  intro x j hj
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℝ) * (A * B * S ^ j) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have ha := hf.bound x i (hi'.trans hj)
      have hb := hg.bound x (j-i) ((Nat.sub_le _ _).trans hj)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      calc
        _ ≤ (j.choose i : ℝ) * (A * S ^ i) * (B * S ^ (j-i)) := by gcongr
        _ = _ := by
          rw [show S ^ j = S ^ i * S ^ (j-i) by rw [← pow_add,Nat.add_sub_of_le hi']]
          ring
    _ = (2:ℝ)^j * (A * B * S ^ j) := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2^n * A * B * S ^ j := by
      rw [show (2:ℝ)^n*A*B*S^j = 2^n*(A*B*S^j) by ring]
      gcongr
      norm_num

theorem reg_schwartz (F : 𝓢(ℝ, E)) (n : ℕ) :
    ∃ A : ℝ, Reg n A 1 (F : ℝ → E) := by
  have h : ∀ j : Fin (n+1), ∃ C : ℝ, ∀ x, ‖iteratedDeriv j.val (F : ℝ → E) x‖ ≤ C := by
    intro j
    obtain ⟨C,_,hC⟩ := F.decay 0 j.val
    refine ⟨C,fun x => ?_⟩
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x
  choose c hc using h
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 D,F.smooth ⊤,le_max_left _ _,le_rfl,?_⟩
  intro x j hj
  rw [one_pow,mul_one]
  exact (hc ⟨j,Nat.lt_succ_iff.mpr hj⟩ x).trans
    ((hD (Set.mem_range_self _)).trans (le_max_right _ _))

end TDAP.Complete
end
