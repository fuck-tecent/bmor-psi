import Conjectures.TriangleLogSaving.SM12.RealDefs
import Conjectures.TriangleLogSaving.SM12.Remainder

open Complex Set Finset
open scoped ComplexConjugate

noncomputable section

namespace Mesh12

private def freq (K n : ℕ) (p : Fin (K+1)) : ℝ :=
  if K < p.val^2 then 2*Real.pi*(n.factorization p.val:ℝ) else 0

private def phase (K n : ℕ) (x : Fin (K+1) → ℝ) : ℝ :=
  ∑ p : Fin (K+1), freq K n p * x p

private def term (n : ℕ) (z : ℂ) : ℂ := (n:ℂ)^(-1/2-Complex.I*z)

private theorem F_eq (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) :
    F K x z = ∑ n ∈ Finset.Icc 1 K, e (phase K n x) * term n z := by
  unfold F phase term
  apply sum_congr rfl
  intro n hn
  congr 2
  apply sum_congr rfl
  intro p hp
  by_cases h : K < p.val^2
  · simp only [freq, ite_eq_left h]
    ring
  · simp [freq, h]

private theorem term_analytic {n : ℕ} (hn : 1 ≤ n) (z : ℂ) : AnalyticAt ℂ (term n) z := by
  have h : (n:ℂ) ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 0 < n))
  have ha : AnalyticAt ℂ (fun v : ℂ => -1/2-Complex.I*v) z := by fun_prop
  exact analyticAt_const.cpow ha h

private theorem F_analytic (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) :
    AnalyticAt ℂ (F K x) z := by
  simp_rw [show F K x = fun v => ∑ n ∈ Finset.Icc 1 K, e (phase K n x) * term n v
    from funext (F_eq K x)]
  apply Finset.analyticAt_fun_sum
  intro n hn
  exact analyticAt_const.mul (term_analytic (Finset.mem_Icc.mp hn).1 z)

private theorem F_cont : ∀ K : ℕ, Continuous (Function.uncurry (F K)) := by
  intro K
  have hp (n : ℕ) : Continuous (phase K n) := by unfold phase; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have heq : Function.uncurry (F K) =
      fun u => ∑ n ∈ Finset.Icc 1 K, e (phase K n u.1) * term n u.2 :=
    funext fun u => F_eq K u.1 u.2
  rw [heq]
  exact continuous_finsetSum _ fun n hn =>
    (he.comp ((hp n).comp continuous_fst)).mul
      ((continuous_iff_continuousAt.mpr (fun z => (term_analytic (Finset.mem_Icc.mp hn).1 z).continuousAt)).comp
        continuous_snd)

private def E (G : ℂ → ℂ) (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I*SM23.th G z)*F K x z +
    Complex.exp (-Complex.I*SM23.th G z)*star (F K x (star z))

private theorem E_analytic (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (K : ℕ) (x : Fin (K+1) → ℝ) {z : ℂ} (hz : |z.im| < 1/2) :
    AnalyticAt ℂ (E G K x) z := by
  have hθ := theta_analytic G hG z hz
  have hc : AnalyticAt ℂ (fun v => star (F K x (star v))) z := by
    apply Differentiable.analyticAt
    intro v
    have h := (F_analytic K x ((starRingEnd ℂ) v)).differentiableAt.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableAt
  unfold E
  exact (((analyticAt_const.mul hθ).cexp').mul (F_analytic K x z)).add
    (((analyticAt_const.mul hθ).cexp').mul hc)

private theorem norm_e_sub (s t : ℝ) : ‖e s - e t‖ ≤ ‖s-t‖ := by
  have he : e s - e t = (Complex.exp (Complex.I * ((s-t:ℝ):ℂ)) - 1) * e t := by
    rw [sub_mul, one_mul]; unfold e; rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, show ‖e t‖ = 1 from Complex.norm_exp_I_mul_ofReal t, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem phase_lip (K n : ℕ) (x y : Fin (K+1) → ℝ) :
    ‖phase K n x - phase K n y‖ ≤ (∑ p, ‖freq K n p‖) * dist x y := by
  unfold phase
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
  rw [← mul_sub, norm_mul, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y p) (norm_nonneg _)

private def lip (G : ℂ → ℂ) (K : ℕ) (z : ℂ) : ℝ :=
  ‖Complex.exp (Complex.I*SM23.th G z)‖ *
    (∑ n ∈ Finset.Icc 1 K, (∑ p, ‖freq K n p‖) * ‖term n z‖) +
  ‖Complex.exp (-Complex.I*SM23.th G z)‖ *
    (∑ n ∈ Finset.Icc 1 K, (∑ p, ‖freq K n p‖) * ‖term n (star z)‖)

private theorem F_lip (K : ℕ) (x y : Fin (K+1) → ℝ) (z : ℂ) :
    ‖F K x z - F K y z‖ ≤
      (∑ n ∈ Finset.Icc 1 K, (∑ p, ‖freq K n p‖) * ‖term n z‖) * dist x y := by
  rw [F_eq, F_eq, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  rw [← sub_mul, norm_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((norm_e_sub ..).trans (phase_lip ..)) (norm_nonneg _)

private theorem Y_lip (G : ℂ → ℂ) (K : ℕ) (x y : Fin (K+1) → ℝ) (z : ℂ) :
    ‖Y G K x z - Y G K y z‖ ≤ lip G K z * dist x y := by
  rw [show Y G K x z - Y G K y z = (Complex.exp (Complex.I*SM23.th G z) * (F K x z - F K y z)) +
      (Complex.exp (-Complex.I*SM23.th G z) * star (F K x (star z) - F K y (star z))) by
    simp only [Y, star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [lip, add_mul, norm_mul, norm_mul, norm_star, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (F_lip ..) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (F_lip ..) (norm_nonneg _))

set_option maxHeartbeats 800000 in
theorem regular (K : ℕ) (hK : 1000 ≤ K) (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (D : Set ℂ) (hD : IsCompact D) (hd : D ⊆ SM23.Dom K) : Regular D (Y G K) := by
  have hθ (z : ℂ) (hz : z ∈ D) : AnalyticAt ℂ (SM23.th G) z :=
    theta_analytic G hG z (((hd hz).2.2).trans (by norm_num))
  have hθc : ContinuousOn (SM23.th G) D := fun z hz => (hθ z hz).continuousAt.continuousWithinAt
  have hR : ContinuousOn (SM23.Rr K) D := fun z hz =>
    (SM23.analyticAt_Rr K hK z (hd hz)).continuousAt.continuousWithinAt
  have hExp (c : ℂ) : Continuous (fun z : ℂ => Complex.exp (c*z)) := by fun_prop
  have phase_cont (c : ℂ) : ContinuousOn (fun z => Complex.exp (c*SM23.th G z)) D := by
    intro z hz
    exact (hExp c).continuousAt.comp_continuousWithinAt (hθc z hz)
  have hT : ContinuousOn (Function.uncurry (Y G K)) (univ ×ˢ D) := by
    have h₂ : MapsTo (fun u : (Fin (K+1) → ℝ) × ℂ => u.2) (univ ×ˢ D) D := fun _ h => h.2
    have hRe := hR.comp continuous_snd.continuousOn h₂
    have hf := F_cont K
    have hs : Continuous (fun u : (Fin (K+1) → ℝ) × ℂ => (u.1, star u.2)) :=
      continuous_fst.prodMk ((continuous_star : Continuous (star : ℂ → ℂ)).comp continuous_snd)
    let Fc : ((Fin (K+1) → ℝ) × ℂ) → ℂ :=
      (star : ℂ → ℂ) ∘ Function.uncurry (F K) ∘ (fun u => (u.1, star u.2))
    have hfc : Continuous Fc := by
      unfold Fc
      exact (continuous_star : Continuous (star : ℂ → ℂ)).comp (hf.comp hs)
    have hfc' : ContinuousOn Fc (univ ×ˢ D) := hfc.continuousOn
    have hfull : Function.uncurry (Y G K) =
        fun u => SM23.Rr K u.2 + Complex.exp (I*SM23.th G u.2)*Function.uncurry (F K) u +
          Complex.exp (-I*SM23.th G u.2)*Fc u := rfl
    rw [hfull]
    have hplus := (phase_cont I).comp continuous_snd.continuousOn h₂
    have hminus := (phase_cont (-I)).comp continuous_snd.continuousOn h₂
    exact (hRe.add (hplus.mul hf.continuousOn)).add (hminus.mul hfc')
  refine ⟨hT, ?_, ?_⟩
  · intro x z hz
    have hE (v : ℂ) (hv : |v.im| < 1/2) := E_analytic G hG K x hv
    have he : Y G K x = fun v => SM23.Rr K v + E G K x v := by funext v; unfold Y E; ac_rfl
    rw [he]
    exact ⟨(SM23.analyticAt_Rr K hK z (hd hz)).add (hE z (((hd hz).2.2).trans (by norm_num))),
      remainder_order_ne_top K hK hE (hd hz)⟩
  · have hLip : ContinuousOn (lip G K) D := by
      unfold lip
      have hp := phase_cont I
      have hm := phase_cont (-I)
      have ht (n : ℕ) (hn : n ∈ Finset.Icc 1 K) : Continuous (term n) :=
        continuous_iff_continuousAt.mpr (fun z => (term_analytic (Finset.mem_Icc.mp hn).1 z).continuousAt)
      have hsum : Continuous (fun z => ∑ n ∈ Finset.Icc 1 K, (∑ p, ‖freq K n p‖) * ‖term n z‖) :=
        continuous_finsetSum _ fun n hn => continuous_const.mul (ht n hn).norm
      exact (hp.norm.mul hsum.continuousOn).add (hm.norm.mul ((hsum.comp continuous_star).continuousOn))
    obtain ⟨B, hB⟩ := hD.bddAbove_image hLip
    refine ⟨max 1 B, by positivity, fun x hx y hy z hz => (Y_lip ..).trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)) dist_nonneg

private theorem update_phase (K n : ℕ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) :
    phase K n (Function.update x p 1) = phase K n (Function.update x p 0) + freq K n p := by
  unfold phase
  have h (u : ℝ) : (∑ q : Fin (K+1), freq K n q * Function.update x p u q) =
      (∑ q ∈ univ.erase p, freq K n q * x q) + freq K n p * u := by
    rw [← sum_erase_add _ _ (mem_univ p)]
    simp only [Function.update_self]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
  rw [h 0, h 1]
  ring

private theorem freq_exp_one (K n : ℕ) (p : Fin (K+1)) :
    e (freq K n p) = 1 := by
  unfold e freq
  split
  · push_cast
    have h : Complex.I * (2*(Real.pi:ℂ)*(n.factorization p.val:ℂ)) =
        (n.factorization p.val:ℂ) * (2*(Real.pi:ℂ)*Complex.I) := by ring
    rw [h, Complex.exp_nat_mul_two_pi_mul_I]
  · simp

private theorem e_add (u v : ℝ) : e (u+v) = e u * e v := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem periodic (K : ℕ) (G : ℂ → ℂ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) :
    Y G K (Function.update x p 0) = Y G K (Function.update x p 1) := by
  have h : F K (Function.update x p 1) = F K (Function.update x p 0) := by
    funext z
    rw [F_eq, F_eq]
    exact sum_congr rfl fun n _ => by rw [update_phase, e_add, freq_exp_one, mul_one]
  funext z
  simp only [Y, h]

end Mesh12
