import Conjectures.Goldbach.Anon16Fermat5p29.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p29.Part2HalfPlane

noncomputable section
namespace Fermat529.HalfPlane
open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors
open Fermat529.Certificate

theorem separate {G : Type*} [CommGroup G] [Finite G] {g : G} (h : ¬ IsSquare g) :
    ∃ χ : G →* ℂˣ, χ g ≠ 1 ∧ ∀ x : G, χ (x^2) = 1 := by
  let S : Subgroup G := (powMonoidHom (α := G) 2).range
  have he (x : G) : (QuotientGroup.mk x : G ⧸ S) = 1 ↔ IsSquare x := by
    rw [QuotientGroup.eq_one_iff, isSquare_iff_exists_sq]
    exact exists_congr fun _ => eq_comm
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ S) ℂ
    (mt (he g).mp h)
  refine ⟨φ.comp (QuotientGroup.mk' S),hφ, fun x => ?_⟩
  change φ (QuotientGroup.mk (x^2)) = 1
  rw [(he (x^2)).mpr ⟨x,sq _⟩,map_one]

variable {K : Type*} [Field K] [NumberField K]

abbrev Powers (K : Type*) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K) × ℕ

def powerIdeal (i : Powers K) : (Ideal (𝓞 K))⁰ :=
  (⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩ : (Ideal (𝓞 K))⁰) ^ (i.2+1)

def logNorm (i : Powers K) : ℝ :=
  Real.log (absNorm (powerIdeal i : Ideal (𝓞 K)) : ℝ)

def term (i : Powers K) (x : ℝ) : ℝ :=
  Real.log (i.1.asIdeal.absNorm : ℝ) * Real.exp (-(logNorm i * x))

lemma term_nonneg (i : Powers K) (x : ℝ) : 0 ≤ term i x := by
  have hp : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (Real.exp_pos _).le

open scoped Classical in
def sign (χ : ClassGroup (𝓞 K) →* ℂˣ) (i : Powers K) : ℝ :=
  if χ (ClassGroup.mk0 (powerIdeal i)) = 1 then 1 else -1

/-- The analytic input. F and G represent the logarithmic derivatives of the
completed zeta function with both poles removed and the completed unramified
quadratic L-function with an extra factor s. The common archimedean term
at 11/10 may be discarded for the upper bound. -/
def EulerData (χ : ClassGroup (𝓞 K) →* ℂˣ) : Prop :=
  ∃ (F G : ℂ → ℂ) (a : ℝ → ℝ), Right F ∧ Right G ∧
    a (11/10) ≤ Real.log |(discr K : ℝ)| / 2 + 10/11 ∧
    ∀ x : ℝ, 11/10 ≤ x → ∃ u v : ℝ,
      F x = ↑(a x + 1 / (x-1) - u) ∧ G x = ↑(a x - v) ∧
      HasSum (fun i : Powers K => term i x) u ∧
      HasSum (fun i : Powers K => sign χ i * term i x) v

lemma initial_bound {χ : ClassGroup (𝓞 K) →* ℂˣ} {u v : ℝ}
    (hu : HasSum (fun i : Powers K => term i (11/10)) u)
    (hv : HasSum (fun i : Powers K => sign χ i * term i (11/10)) v) : 0 ≤ u + v := by
  apply (hu.add hv).nonneg
  intro i
  unfold sign
  split <;> linarith [term_nonneg i (11/10)]

lemma difference {χ : ClassGroup (𝓞 K) →* ℂˣ} {F G : ℂ → ℂ} {x a u v : ℝ}
    (he : F x = ↑(a + 1 / (x-1) - u)) (he' : G x = ↑(a - v))
    (hu : HasSum (fun i : Powers K => term i x) u)
    (hv : HasSum (fun i : Powers K => sign χ i * term i x) v) :
    HasSum (fun i : Powers K => (1 - sign χ i) * term i x)
      ‖F x - G x - 1 / ((x:ℂ)-1)‖ := by
  have ht : HasSum (fun i : Powers K => (1 - sign χ i) * term i x) (u - v) := by
    simp only [sub_mul,one_mul]
    exact hu.sub hv
  have hp : 0 ≤ u - v := by
    apply ht.nonneg
    intro i
    apply mul_nonneg _ (term_nonneg _ _)
    unfold sign
    split <;> norm_num
  rw [he,he',show ((↑(a + 1 / (x-1) - u) : ℂ) - ↑(a - v) - 1 / ((x:ℂ)-1)) =
    -↑(u-v) by push_cast; ring,norm_neg,Complex.norm_of_nonneg hp]
  exact ht


lemma term_bound {χ : ClassGroup (𝓞 K) →* ℂˣ}
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ 500000 →
      χ (ClassGroup.mk0 I) = 1) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log 500000 * x) * ((1 - sign χ i) * term i x) ≤
    Real.exp (Real.log 500000 * 2) * ((1 - sign χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal (𝓞 K)) ≤ 500000
  · simp [sign,hχ _ h]
  have hl : Real.log 500000 ≤ logNorm i := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - sign χ i := by unfold sign; split <;> norm_num
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log 500000 * y) * ((1 - sign χ i) * term i y) =
      ((1 - sign χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log 500000 - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log 500000), sub_eq_add_neg (Real.log 500000 * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))

theorem detects {χ : ClassGroup (𝓞 K) →* ℂˣ} (hd : EulerData χ)
    (hb : Real.log |(discr K : ℝ)| ≤ 173) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ 500000 ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  obtain ⟨F,G,a,hf,hg,ha,he⟩ := hd
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := he (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply pole hf hg hu hv
  · linarith [initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := he 2 (by norm_num)
  refine ⟨Real.exp (Real.log 500000 * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := he x (by linarith)
  exact hasSum_le (fun i => term_bound hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem generation_of_euler
    (hd : ∀ χ : ClassGroup (𝓞 K) →* ℂˣ, χ ≠ 1 → (∀ x, χ (x^2) = 1) → EulerData χ)
    (hb : Real.log |(discr K : ℝ)| ≤ 173)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ 500000 := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects (hd χ (by rintro rfl; exact hχ rfl) hq) hb
  by_contra! hn
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hn))
  exact hne (hx.symm ▸ hq x)

end Fermat529.HalfPlane
end
