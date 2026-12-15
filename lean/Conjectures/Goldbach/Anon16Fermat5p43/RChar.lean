import Conjectures.Goldbach.Anon16Fermat5p43.Bounds
/- Unramified class characters and the logarithmic derivative on the real ray.
The idele conventions and derivative calculation follow ArithAdele, ArithCFT
and PeriodRelationsFrobenius (Apache-2.0)
of the OpenAI number theory library. -/
noncomputable section
namespace Fermat543.Analytic
open Fermat529.HalfPlane
open Filter NumberField IsDedekindDomain OAI.NumberTheory.Transcendence
  OAI.NumberTheory.Transcendence.Arith
open scoped Topology nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma char_square {m : ℕ} (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ x, χ (x^m) = 1)
    (g : ClassGroup (𝓞 K)) : (χ g : ℂ)^m = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow,hq,Units.val_one]

def primeClass (v : FinPlace K) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

theorem lift_character {m : ℕ} (hm : 0 < m) (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ x, χ (x^m) = 1) :
    ∃ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) ∧ (∀ w, ψ.parityBit w = 0) ∧
      (ψ = 1 ↔ χ = 1) ∧ ∀ v, (ψ.euler v : ℂ) = χ (primeClass v) := by
  let f : ClassGroup (𝓞 K) →* ℂ := (Units.coeHom ℂ).comp χ
  have halg (g : ClassGroup (𝓞 K)) : f g ∈ qbar := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (hm : 0 < m)
    change IsAlgebraic ℚ ((χ g : ℂ)^m)
    rw [char_square χ hq]
    exact isAlgebraic_one
  let φ := f.codRestrict qbar halg
  let θ := φ.comp Idele.classMap
  have hopen : IsOpen (θ.ker : Set (Idele K)) :=
    Idele.isLocallyConstant_classMap (φ.ker : Set (ClassGroup (𝓞 K)))
  have hdiag (a : Kˣ) : θ (Idele.diag a) = 1 := by
    rw [MonoidHom.comp_apply,Idele.classMap_diag,map_one]
  let ψ : CFT.Hecke K := {toChar := ⟨θ,hopen⟩, principal := hdiag}
  have he (x : Idele K) : (ψ x : ℂ) = χ (Idele.classMap x) := rfl
  have hu (v : FinPlace K) : ψ.Unramified v := by
    apply CFT.Hecke.unramified_iff.mpr
    intro x hx
    change φ (Idele.classMap (Idele.single (.fin v) x)) = 1
    rw [Idele.classMap_single,hx,zpow_zero,map_one]
  refine ⟨ψ,hu,?_,?_,?_⟩
  · intro w
    have hp : ψ.parity w = 1 := by
      change φ (ClassGroup.mk K (Idele.ideal (Idele.single (.inf w) (-1)))) = 1
      rw [Idele.ideal_single_inf,map_one,map_one]
    rw [CFT.Hecke.parityBit,ite_eq_left hp]
  · constructor
    · intro h
      apply MonoidHom.ext
      intro g
      obtain ⟨x,rfl⟩ := Idele.classMap_surjective g
      apply Units.ext
      rw [← he,h]
      rfl
    · intro h
      apply CFT.Hecke.ext
      intro x
      apply Subtype.ext
      rw [he,h]
      rfl
  · intro v
    rw [(hu v).euler_eq,CFT.Hecke.component_apply,he,Idele.classMap_single,v.ord_uniformizer,zpow_one]
    rfl

open PeriodRelations.Frobenius.CharacterSums
open Arith.Prime.PIT.Analytic (normReal)


def twist (χ : ClassGroup (𝓞 K) →* ℂˣ) (i : Powers K) : ℂ :=
  χ (ClassGroup.mk0 (powerIdeal i))

theorem norm_value {m : ℕ} (hm : 0 < m)
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ c, χ (c^m) = 1)
    (g : ClassGroup (𝓞 K)) : ‖(χ g:ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (char_square χ hq g) hm.ne'

private theorem twist_power (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (v : FinPlace K) (n : ℕ) :
    twist χ (v,n) = (χ (primeClass v) : ℂ)^(n+1) := by
  unfold twist powerIdeal primeClass
  rw [map_pow,map_pow,Units.val_pow_eq_pow_val]

private theorem term_power (v : FinPlace K) (n : ℕ) (s : ℝ) :
    (term (v,n) s : ℂ) = Real.log (normReal v) *
      Complex.exp (-(s:ℂ) * Real.log (normReal v)) ^ (n+1) := by
  have ht : logNorm (v,n) = ((n+1:ℕ):ℝ) * Real.log (normReal v) := by
    change Real.log (Ideal.absNorm (v.asIdeal ^ (n+1)) : ℝ) = _
    rw [map_pow,Nat.cast_pow,Real.log_pow]
    rfl
  unfold Fermat529.HalfPlane.term
  rw [ht,Complex.ofReal_mul,Complex.ofReal_exp,← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring_nf

private theorem local_sum (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (ψ : CFT.Hecke K) (hψ : ∀ v, (ψ.euler v : ℂ) = χ (primeClass v))
    (v : FinPlace K) (s : ℝ) (hs : 11/10 ≤ s) :
    HasSum (fun n : ℕ => twist χ (v,n) * (term (v,n) s : ℂ)) (logDeriv (d ψ v) s) := by
  have hnorm : ‖x ψ v s‖ < 1 := by
    apply lt_of_le_of_lt (x_bound ψ v (s:=s) le_rfl)
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · unfold normReal
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    · rw [Complex.ofReal_re]; linarith
  have hd : HasDerivAt (d ψ v) (x ψ v s * Real.log (normReal v)) (s : ℂ) := by
    unfold d x
    simpa [mul_assoc] using
      ((((((hasDerivAt_id' (s:ℂ)).neg.mul_const (Real.log (normReal v) : ℂ)).cexp).const_mul
        (ψ.euler v : ℂ)).neg).const_add 1)
  rw [logDeriv_apply,hd.deriv,div_eq_mul_inv,show d ψ v s = 1 - x ψ v s from rfl]
  refine ((hasSum_geometric_of_norm_lt_one hnorm).mul_left
    (x ψ v s * Real.log (normReal v))).congr_fun ?_
  intro n
  rw [twist_power χ,term_power]
  unfold x
  rw [hψ,mul_pow,pow_succ,pow_succ]
  ring

theorem log_sum {m : ℕ} (hm : 0 < m) (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (hq : ∀ c, χ (c^m) = 1) (ψ : CFT.Hecke K)
    (he : ∀ v, (ψ.euler v : ℂ) = χ (primeClass v))
    {s : ℝ} (hs : 11/10 ≤ s) :
    HasSum (fun i : Powers K => twist χ i * (term i s : ℂ)) (-logDeriv (ψ.L ∅) (s:ℂ)) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hs' : 1 < (s:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hn := ψ.L_ne_zero ∅ hs'
  have hd := (ψ.L_analyticAt ∅ (s:=s) (fun _ h => by rw [h] at hs'; simp at hs')).differentiableAt
  have hn' : (L ψ)⁻¹ = fun z => 1 / ψ.L ∅ z := by ext; simp [L]
  have hsumm : Summable (fun i : Powers K => twist χ i * (term i s : ℂ)) := by
    apply Summable.of_norm
    simpa only [norm_mul,twist,norm_value hm χ hq,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (term_nonneg _ _)] using (summable_term (K:=K) hs)
  have hb := hsumm.hasSum.prod_fiberwise (g:=fun v => logDeriv (d ψ v) s)
    (fun v => local_sum χ ψ he v s hs)
  have hh := (logDerivative ψ hs').unique hb
  rw [hn',logDeriv_fun_div (f:=fun _ => (1:ℂ)) _ (fun h => one_ne_zero h) hn
    (differentiableAt_const _) hd,logDeriv_const,Pi.zero_apply,zero_sub] at hh
  exact hh.symm ▸ hsumm.hasSum

end Fermat543.Analytic
end
