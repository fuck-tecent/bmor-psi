import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev021
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev044

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.AssembleY -/
section
open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

lemma Hyp.errX_le (hA : A.Hyp a) (s : ℕ) {x t : ℝ} (h : |x| ≤ t) :
    A.errX a s x ≤ A.errX a s t := by
  have ht : |x| ≤ |t| := h.trans (le_abs_self t)
  have hL := A.hP.L_nonneg
  have ha := hA.ha A.j₀
  have hk : 0 ≤ A.P.L / a A.j₀ * ‖A.Lam‖ := by positivity
  have hd : 0 ≤ 2 * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)) := by
    have : 0 < A.P.eta := by unfold MData.eta etaP; positivity
    positivity
  unfold errX
  have h1 : |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ ≤ |t| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right ht hk
  have h0 : 0 ≤ |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by positivity
  gcongr

lemma Hyp.norm_exp_dot_vs_le (hA : A.Hyp a) (s : ℕ) (x : ℝ) :
    ‖Complex.exp (A.dot (A.vs s) * x)‖ ≤ exp (|x| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta))) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hA.norm_dot_vs_le s) (abs_nonneg _)

set_option maxHeartbeats 1000000 in 
 
theorem Hyp.fS_add_delta0_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (M : ℕ) (hM : M ≤ A.P.M0) (X T : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hnodes : ∀ k < X, ∃ x : ℤ, (x : ℝ) = apPt X δ k ∧
      ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0)
    (m : ι → ℕ) (hmT : ∑ j, m j + T ≤ M) {z z₀ : ℝ} (hzn : ∀ k < X, z ≠ apPt X δ k)
    (hzz : |z| ≤ z₀) (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) (hR : z₀ < ρ) :
    ‖A.fS s m z‖ + ‖A.delta0 s m z‖ ≤
      (∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm *
        (ρ / (ρ - z₀) * ((z₀ / ρ) ^ (X * (T + 1)) *
            exp (ρ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) +
              A.P.L / a A.j₀ * ‖A.Lam‖))) +
          X * (T + 1) * ((T + 1) * (exp (z₀ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta))) *
            exp (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)) * A.errX a s z₀) *
            (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) +
          exp (z₀ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta))) * A.errX a s z₀) := by
  set S := ∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ with hS
  set d := ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) with hd
  set ρe := d + A.P.L / a A.j₀ * ‖A.Lam‖ with hρe
  set R := ρ with hRdef
  have hS0 : 0 ≤ S := sum_nonneg fun u _ ↦ by
    have := exp_pos (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))); unfold MData.qw; positivity
  have hc := A.cTerm_pos
  have hz₀0 : 0 ≤ z₀ := (abs_nonneg z).trans hzz
  have hm : ∑ j, m j ≤ A.P.M0 := by omega
  have hd0 : 0 ≤ d := by
    have := A.hP.L_nonneg
    have : 0 < A.P.eta := by unfold MData.eta etaP; positivity
    positivity
  have hE0 : 0 ≤ A.errX a s z₀ := by
    have := A.hP.L_nonneg; have := hA.ha A.j₀; unfold errX; positivity
  
  have hB : ∀ ζ : ℂ, ‖ζ‖ = R → ‖A.fS s m ζ‖ ≤ S * A.cTerm * exp (R * ρe) := by
    intro ζ hζ
    have h := hA.norm_fS_le hρ m hm ζ hζ.le
    rwa [hζ] at h
  
  have hjet : ∀ k < X, ∀ τ ≤ T, ‖iteratedDeriv τ (A.fS s m) (apPt X δ k : ℂ)‖ /
      τ.factorial ≤ S * A.cTerm * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀)) := by
    intro k hk τ hτ
    obtain ⟨x, hxk, hΦ⟩ := hnodes k hk
    have hxa : |(x : ℝ)| ≤ z₀ := by
      rw [hxk]
      have := abs_apPt_le X hδ hk
      have : ((X : ℝ) - 1) / 2 * δ ≤ (X : ℝ) / 2 * δ := by nlinarith
      linarith
    have hxR : ‖((x : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hpsi : ∀ i ≤ τ, ‖iteratedDeriv i (A.psi s m) ((x : ℝ) : ℂ)‖ / i.factorial ≤
        (T + 1) * (S * A.cTerm * A.errX a s z₀) := by
      intro i hi
      have h := hA.norm_jet_psi_le hρ x hxR M hM hΦ m i (by omega)
      have hxc : ((x : ℂ)) = ((x : ℝ) : ℂ) := by push_cast; rfl
      rw [hxc, norm_div, Complex.norm_natCast] at h
      refine h.trans ?_
      have hi1 : ((i : ℝ) + 1) ≤ (T + 1) := by
        have : (i : ℝ) ≤ T := by exact_mod_cast hi.trans hτ
        linarith
      have hEX := hA.errX_le s hxa
      have h0 : 0 ≤ S * A.cTerm * A.errX a s x := by
        have := A.hP.L_nonneg; have := hA.ha A.j₀; unfold errX; positivity
      calc ((i : ℝ) + 1) * (S * A.cTerm * A.errX a s x)
          ≤ (T + 1) * (S * A.cTerm * A.errX a s x) := mul_le_mul_of_nonneg_right hi1 h0
        _ ≤ (T + 1) * (S * A.cTerm * A.errX a s z₀) := by gcongr
    have h := A.norm_jet_fS_le s m ((x : ℝ) : ℂ) τ hpsi
    rw [← hxk]
    refine h.trans ?_
    have h1 : ‖Complex.exp (A.dot (A.vs s) * ((x : ℝ) : ℂ))‖ ≤ exp (z₀ * d) :=
      (hA.norm_exp_dot_vs_le s x).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxa hd0))
    have h2 : Real.exp ‖A.dot (A.vs s)‖ ≤ exp d := exp_le_exp.mpr (hA.norm_dot_vs_le s)
    have h3 : 0 ≤ (T + 1) * (S * A.cTerm * A.errX a s z₀) := by positivity
    calc ‖Complex.exp (A.dot (A.vs s) * ((x : ℝ) : ℂ))‖ * Real.exp ‖A.dot (A.vs s)‖ *
          ((T + 1) * (S * A.cTerm * A.errX a s z₀))
        ≤ exp (z₀ * d) * exp d * ((T + 1) * (S * A.cTerm * A.errX a s z₀)) := by gcongr
      _ = S * A.cTerm * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀)) := by ring
  
  have hf := extrap_bound (A.differentiable_fS s m) X T hX hδ hδ2 hzn hzz hz₀ hR hB hjet
  
  have hzR : |z| ≤ R := by linarith
  have hD := hA.norm_delta0_le hρ m hm z hzR
  have hD' : ‖A.delta0 s m z‖ ≤ S * A.cTerm * (exp (z₀ * d) * A.errX a s z₀) := by
    refine hD.trans ?_
    have h1 : ‖Complex.exp (A.dot (A.vs s) * z)‖ ≤ exp (z₀ * d) :=
      (hA.norm_exp_dot_vs_le s z).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzz hd0))
    have hEX := hA.errX_le s hzz
    have h0 : 0 ≤ S * A.cTerm * A.errX a s z := by
      have := A.hP.L_nonneg; have := hA.ha A.j₀; unfold errX; positivity
    calc ‖Complex.exp (A.dot (A.vs s) * z)‖ * (S * A.cTerm * A.errX a s z)
        ≤ exp (z₀ * d) * (S * A.cTerm * A.errX a s z₀) := by gcongr
      _ = S * A.cTerm * (exp (z₀ * d) * A.errX a s z₀) := by ring
  have e : S * A.cTerm * (R / (R - z₀) * ((z₀ / R) ^ (X * (T + 1)) * exp (R * ρe)) +
      X * (T + 1) * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) *
        (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) + exp (z₀ * d) * A.errX a s z₀) =
      R / (R - z₀) * ((z₀ / R) ^ (X * (T + 1)) * (S * A.cTerm * exp (R * ρe))) +
        X * (T + 1) * (S * A.cTerm * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀)) *
          (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) +
        S * A.cTerm * (exp (z₀ * d) * A.errX a s z₀) := by ring
  rw [e]
  linarith

end AuxSetup

end Matveev
end

/- Matveev.ZeroTestGen -/
section
open Real Finset Height AdmissibleAbsValues NumberField

namespace Matveev

set_option maxHeartbeats 1000000 in 
 
theorem zero_test_gen {L : Type*} [Field L] [NumberField L] {U : Type*} [Fintype U]
    [Nonempty U] (γ : L) (k : U → ℤ) (δ p : U → L)
    (hγ : γ = ∑ u, (k u : L) * δ u * p u) (q : U → ℝ) (hq : ∀ u, 0 < q u) {c : ℝ} (hc : 0 < c)
    (hk : ∀ u, |(k u : ℝ)| * q u ≤ c) (E : AbsoluteValue L ℝ → ℝ) (hE : FinNA E)
    (hδ : ∀ u (w : AbsoluteValue L ℝ), w (δ u) ≤ exp (E w)) (hp : p ≠ 0) (σ' : L →+* ℂ)
    {Y : ℝ} (hY0 : 0 < Y)
    (hσ : ‖σ' γ‖ ≤ exp (E (place σ')) * ((∑ u, ‖σ' (p u)‖ * (q u)⁻¹) * c * Y))
    {Et Lp : ℝ} (hEt : placeSum E ≤ Et) (hLp : log (wLen (fun u ↦ (q u)⁻¹) p) ≤ Lp)
    (hneg : Et + Module.finrank ℚ L * (log c + log √(Fintype.card U : ℝ)) + Lp +
      (by classical exact ((archAbsVal (K := L)).count (place σ') : ℝ)) * log Y < 0) :
    γ = 0 := by
  classical
  by_contra hΓ
  set w : U → ℝ := fun u ↦ (q u)⁻¹ with hw
  have hw0 : ∀ u, 0 < w u := fun u ↦ inv_pos.mpr (hq u)
  have hJ0 : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hsJ : 0 < √(Fintype.card U : ℝ) := sqrt_pos.mpr hJ0
  have hvΓ : ∀ v : AbsoluteValue L ℝ, 0 < v γ := fun v ↦ v.pos hΓ
  
  have harch : ∀ v ∈ archAbsVal (K := L), log (v γ) ≤
      E v + (log c + log √(Fintype.card U : ℝ)) + log (wArch w v p) +
        (if v = place σ' then log Y else 0) := by
    intro v hv
    have hW := wArch_pos w hw0 v hp
    by_cases hvσ : v = place σ'
    · subst hvσ
      simp only [↓reduceIte]
      have hS : ∑ u, ‖σ' (p u)‖ * (q u)⁻¹ ≤ √(Fintype.card U : ℝ) * wArch w (place σ') p := by
        unfold wArch
        simp only [place_apply, hw]
        exact sum_le_sqrt_card_mul (fun u ↦ ‖σ' (p u)‖ * (q u)⁻¹)
      have h2 : (place σ') γ ≤ exp (E (place σ')) *
          (√(Fintype.card U : ℝ) * wArch w (place σ') p * c * Y) := by
        rw [place_apply]
        refine hσ.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
        gcongr
      have h3 := log_le_log (hvΓ _) h2
      rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul (by positivity) hY0.ne',
        log_mul (by positivity) hc.ne', log_mul hsJ.ne' hW.ne'] at h3
      linarith
    · simp only [hvσ, ↓reduceIte, add_zero]
      have h1 : v γ ≤ c * exp (E v) * (√(Fintype.card U : ℝ) * wArch w v p) := by
        rw [hγ]
        refine (v.sum_le _ _).trans ?_
        have hterm : ∀ u, v ((k u : L) * δ u * p u) ≤ c * exp (E v) * (v (p u) * w u) := by
          intro u
          rw [map_mul, map_mul, arch_intCast hv]
          have h1 := hk u
          have h2 := hδ u v
          have hq0 := hq u
          calc |(k u : ℝ)| * v (δ u) * v (p u)
              = (|(k u : ℝ)| * q u) * v (δ u) * (v (p u) * w u) := by
                rw [hw]; field_simp
            _ ≤ c * exp (E v) * (v (p u) * w u) := by
                have : 0 ≤ v (p u) * w u := by have := hw0 u; positivity
                gcongr
        refine (sum_le_sum fun u _ ↦ hterm u).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold wArch
        exact sum_le_sqrt_card_mul _
      have h3 := log_le_log (hvΓ v) h1
      rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (exp_pos _).ne', log_exp,
        log_mul hsJ.ne' hW.ne'] at h3
      linarith
  
  have hna : ∀ v : nonarchAbsVal (K := L), log (v.val γ) ≤
      E v.val + log (⨆ u, v.val (p u)) := by
    intro v
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
    have hsup : 0 < ⨆ u, v.val (p u) :=
      lt_of_lt_of_le (v.val.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
    have h1 : v.val γ ≤ exp (E v.val) * ⨆ u, v.val (p u) := by
      rw [hγ]
      have h := abv_dot_le_iSup (isNonarchimedean v.val v.prop) (fun u ↦ (k u : L) * δ u) p
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg_of_nonnegHomClass _ _))
      refine ciSup_le fun u ↦ ?_
      rw [map_mul]
      have := nonarch_intCast_le_one v.prop (k u)
      calc v.val (k u : L) * v.val (δ u) ≤ 1 * exp (E v.val) :=
            mul_le_mul this (hδ u v.val) (v.val.nonneg _) zero_le_one
        _ = exp (E v.val) := one_mul _
    have h3 := log_le_log (hvΓ _) h1
    rw [log_mul (exp_pos _).ne' hsup.ne', log_exp] at h3
    exact h3
  
  have h0 := placeSum_log hΓ
  unfold placeSum at h0
  have hFΓ : FinNA fun v : AbsoluteValue L ℝ ↦ log (v γ) := FinNA.comp hΓ log_one
  have hFsup : FinNA fun v : AbsoluteValue L ℝ ↦ log (⨆ u, v (p u)) := by
    have hm := hasFiniteMulSupport_iSup (x := p) hp
    refine Set.Finite.subset hm fun v hv ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
    intro h; rw [h, log_one] at hv; exact hv rfl
  have hA1 := Multiset.sum_map_le_sum_map _ _ harch
  have hA2 : ((archAbsVal (K := L)).map fun v ↦ E v + (log c + log √(Fintype.card U : ℝ)) +
        log (wArch w v p) + (if v = place σ' then log Y else 0)).sum =
      ((archAbsVal (K := L)).map E).sum +
        Module.finrank ℚ L * (log c + log √(Fintype.card U : ℝ)) +
        ((archAbsVal (K := L)).map fun v ↦ log (wArch w v p)).sum +
        ((archAbsVal (K := L)).count (place σ') : ℝ) * log Y := by
    rw [Multiset.sum_map_add, Multiset.sum_map_add, Multiset.sum_map_add, sum_map_ite_eq,
      Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    have hcard : ((archAbsVal (K := L)).card : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast totalWeight_eq_finrank (K := L)
    rw [hcard]
  have hN1 : ∑ᶠ v : nonarchAbsVal (K := L), log (v.val γ) ≤
      ∑ᶠ v : nonarchAbsVal (K := L), (E v.val + log (⨆ u, v.val (p u))) :=
    finsum_le_finsum hFΓ (hE.add hFsup) hna
  have hN2 : ∑ᶠ v : nonarchAbsVal (K := L), (E v.val + log (⨆ u, v.val (p u))) =
      ∑ᶠ v : nonarchAbsVal (K := L), E v.val +
        ∑ᶠ v : nonarchAbsVal (K := L), log (⨆ u, v.val (p u)) :=
    finsum_add_distrib hE hFsup
  have hlog := log_wLen_eq w hw0 hp
  unfold placeSum at hEt
  linarith

lemma wLen_pos {L : Type*} [Field L] [NumberField L] {U : Type*} [Fintype U] (w : U → ℝ)
    (hw : ∀ j, 0 < w j) {p : U → L} (hp : p ≠ 0) : 0 < wLen w p := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
  have : Nonempty U := ⟨j₀⟩
  have hsup : ∀ v : AbsoluteValue L ℝ, 0 < ⨆ u, v (p u) := fun v ↦
    lt_of_lt_of_le (v.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
  unfold wLen
  refine mul_pos (Multiset.prod_pos fun x hx ↦ ?_) ?_
  · obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
    exact wArch_pos w hw v hp
  · have hm := hasFiniteMulSupport_iSup (x := p) hp
    rw [finprod_eq_prod _ hm]
    exact prod_pos fun v _ ↦ hsup v.val

end Matveev
end
