import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part04

namespace B22V3Proof

/- Source unit LongAverage.lean -/
section UnitLongAverage
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

lemma nested_comm {α β M : Type*} [AddCommMonoid M] {γ : α → Type*} {δ : β → Type*}
    (A : Finset α) (B : (x : α) → Finset (γ x)) (C : Finset β) (D : (y : β) → Finset (δ y))
    (f : (x : α) → γ x → (y : β) → δ y → M) :
    (∑ x ∈ A, ∑ i ∈ B x, ∑ y ∈ C, ∑ j ∈ D y, f x i y j) =
      ∑ y ∈ C, ∑ j ∈ D y, ∑ x ∈ A, ∑ i ∈ B x, f x i y j := by
  simp_rw [sum_sigma' A B,sum_sigma' C D]
  exact sum_comm

lemma divisor_double_bound {h : ℕ} {C : ℝ} {f : ℕ → ℕ → ℝ}
    (hC : 0 ≤ C) (hf : ∀ k ∈ h.divisors, ∀ l ∈ k.divisors, f k l ≤ C) :
    (∑ k ∈ h.divisors, ∑ l ∈ k.divisors, f k l) ≤ divCount h ^ 2 * C := by
  have hi (k : ℕ) (hk : k ∈ h.divisors) : (∑ l ∈ k.divisors, f k l) ≤ divCount h * C := by
    refine (sum_le_card_nsmul _ _ _ (hf k hk)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (divCount_dvd (Nat.mem_divisors.mp hk).2 (Nat.dvd_of_mem_divisors hk)) hC
  refine (sum_le_card_nsmul _ _ _ hi).trans ?_
  rw [nsmul_eq_mul,sq,mul_assoc]
  exact le_rfl

def liftChar (q : ℕ) {r : ℕ} (ξ : X r) : X q :=
  if hr : r ∣ q then DirichletCharacter.changeLevel hr ξ else 1

lemma liftChar_mul {r : ℕ} (h : ℕ) (ξ : X r) :
    liftChar (r*h) ξ = DirichletCharacter.changeLevel (dvd_mul_right r h) ξ := by
  simp only [liftChar,dite_eq_left (dvd_mul_right r h)]

lemma liftChar_prim {q : ℕ} (χ : X q) : liftChar q χ.primitiveCharacter = χ := by
  simp only [liftChar,dite_eq_left χ.conductor_dvd_level,χ.changeLevel_primitiveCharacter]

def OnChoice (S : (q : ℕ) → Finset (X q)) (a : ℕ → ℂ) (N Q : ℕ) (V B : ℝ) : Prop :=
  ∀ r h : ℕ, 0 < r → 0 < h → r*h ≤ Q → ∀ ξ ∈ primList r, liftChar (r*h) ξ ∈ S (r*h) →
    ShortControl a N r h ξ V B

lemma cover_level {q : ℕ} (hq : 0 < q) (S : Finset (X q)) (F : X q → ℝ)
    (G : (r : ℕ) → X r → ℝ) (hG : ∀ r ξ, 0 ≤ G r ξ)
    (h : ∀ r ∈ q.divisors, ∀ ξ ∈ primList r, liftChar q ξ ∈ S →
      F (liftChar q ξ) ≤ G r ξ) :
    (∑ χ ∈ S, F χ) ≤ ∑ r ∈ q.divisors, ∑ ξ ∈ primList r, G r ξ := by
  rw [sum_sigma']
  apply sum_surject_le (fun p => liftChar q p.2) (fun i _ => hG i.1 i.2)
  intro χ hχ
  have hd : χ.conductor ∈ q.divisors := Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩
  have hp : χ.primitiveCharacter ∈ primList χ.conductor :=
    mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩
  refine ⟨⟨χ.conductor,χ.primitiveCharacter⟩,mem_sigma.mpr ⟨hd,hp⟩,liftChar_prim χ,?_⟩
  have he := h _ hd _ hp (by rwa [liftChar_prim])
  rwa [liftChar_prim] at he

end B22V2
end
end UnitLongAverage

/- Source unit FrequencyAverage.lean -/
section UnitFrequencyAverage
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

variable {a b : ℕ → ℂ} {N Q : ℕ} {V W B : ℝ} {S : (q : ℕ) → Finset (X q)}

lemma lift_div_swap (F : ℕ → ℕ → ℝ) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ r ∈ q.divisors, F r (q/r)) =
      ∑ h ∈ Icc 1 Q, ∑ r ∈ Icc 1 (Q/h), F r h := by
  have he (q : ℕ) : (∑ r ∈ q.divisors, F r (q/r)) = ∑ h ∈ q.divisors, F (q/h) h := by
    rw [← Nat.sum_divisorsAntidiagonal F,Nat.sum_divisorsAntidiagonal' F]
  simp_rw [he]
  rw [div_swap Q (fun q h => F (q/h) h)]
  refine sum_congr rfl fun h hh => ?_
  simp_rw [Nat.mul_div_cancel_left _ (mem_Icc.mp hh).1]

end B22V2
end
end UnitFrequencyAverage

/- Source unit FrequencyChoice.lean -/
section UnitFrequencyChoice
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

/-- Fixed sets, chosen before the inverse transform and independent of s,t. -/
def primForbidden (a : ℕ → ℂ) (N K r h : ℕ) (V : ℝ) : Finset (X r) :=
  if (h:ℝ) ≤ ((r*h:ℕ):ℝ)^(3/5:ℝ) then
    h.divisors.biUnion (fun k => k.divisors.biUnion (fun l =>
      largeList (extracted a N l (k/l)) N r V (divCount l / logs N^K)))
  else primList r

def spikes (a : ℕ → ℂ) (N K : ℕ) (V : ℝ) (q : ℕ) : Finset (X q) :=
  q.divisors.biUnion (fun r => (primForbidden a N K r (q/r) V).image (liftChar q))

def quiet (a : ℕ → ℂ) (N K : ℕ) (V : ℝ) (q : ℕ) := univ \ spikes a N K V q

lemma quiet_control (a : ℕ → ℂ) (N Q K : ℕ) (V : ℝ) :
    OnChoice (quiet a N K V) a N Q V (1/logs N^K) := by
  intro r h hr hh _ ξ hξ hm
  have hx : ξ ∉ primForbidden a N K r h V := by
    intro ht
    have he : r ∈ (r*h).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_right r h,(Nat.mul_pos hr hh).ne'⟩
    exact (mem_sdiff.mp hm).2 (mem_biUnion.mpr
      ⟨r,he,mem_image.mpr ⟨ξ,by rwa [Nat.mul_div_cancel_left _ hr],rfl⟩⟩)
  unfold primForbidden at hx
  split at hx
  · intro k hk l hl t ht
    rw [← mul_div_assoc,mul_one]
    by_contra! h
    exact hx (mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨l,hl,
      mem_filter.mpr ⟨hξ,t,ht,h⟩⟩⟩)
  · exact (hx hξ).elim

/-- Keep the factor l in the conductor bound r*l ≤ Q. This extra room
allows intervals shifted by a polylogarithmic multiple of H. -/
lemma spike_span {N Q r h l : ℕ} {V : ℝ} (_hr : 0 < r) (hl : 0 < l)
    (hd : l ≤ h) (hv : 0 < V) (hQ : (Q:ℝ) ≤ (N:ℝ)^(1/3:ℝ)) (hq : r*h ≤ Q)
    (hh : (h:ℝ) ≤ ((r*h:ℕ):ℝ)^(3/5:ℝ))
    (hV : (Q:ℝ)^2*(V+1) ≤ (N:ℝ)^(6/5:ℝ)) :
    (r:ℝ)^2*(V+1) ≤ ((N:ℝ)^(1/4:ℝ)/l)^16 := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have h₁ : (l:ℝ) ≤ (N:ℝ)^(1/5:ℝ) := by
    have he : ((r*h:ℕ):ℝ) ≤ (N:ℝ)^(1/3:ℝ) := le_trans (by exact_mod_cast hq) hQ
    refine (show (l:ℝ) ≤ h by exact_mod_cast hd).trans (hh.trans ?_)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) he (show (0:ℝ) ≤ 3/5 by norm_num)).trans ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hn : (0:ℝ) < N := by
    by_contra! hn
    have he : (N:ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [he,Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0)] at h₁
    linarith
  have h₂ : (r:ℝ)*l ≤ Q := by exact_mod_cast (Nat.mul_le_mul_left r hd).trans hq
  rw [div_pow,le_div_iff₀ (pow_pos hp _)]
  calc
    _ = ((r:ℝ)*l)^2*(V+1)*(l:ℝ)^14 := by ring
    _ ≤ (N:ℝ)^(6/5:ℝ)*((N:ℝ)^(1/5:ℝ))^14 :=
      mul_le_mul ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)).trans hV)
        (pow_le_pow_left₀ (by positivity) h₁ 14) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
      norm_num

end B22V2
end
end UnitFrequencyChoice

/- Source unit SpikeCount.lean -/
section UnitSpikeCount
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

lemma union_card_real {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    ((s.biUnion f).card:ℝ) ≤ ∑ x ∈ s, ((f x).card:ℝ) := by
  exact_mod_cast (card_biUnion_le (s := s) (t := f))

lemma character_count {q : ℕ} (hq : 0 < q) :
    (univ : Finset (X q)).card = q.totient := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [card_univ,← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

lemma prim_count {r : ℕ} (hr : 0 < r) : ((primList r).card:ℝ) ≤ r := by
  have h := (card_le_card (subset_univ (primList r))).trans
    ((character_count hr).le.trans (Nat.totient_le r))
  exact_mod_cast h

lemma small_source {r h : ℕ} (hr : 0 < r) (hh : 0 < h)
    (he : ¬ (h:ℝ) ≤ ((r*h:ℕ):ℝ)^(3/5:ℝ)) :
    (r:ℝ) ≤ ((r*h:ℕ):ℝ)^(2/5:ℝ) := by
  have hp : (0:ℝ)<↑(r*h:ℕ) := by exact_mod_cast Nat.mul_pos hr hh
  apply (mul_le_mul_iff_left₀ (show 0 < ((r*h:ℕ):ℝ)^(3/5:ℝ) by positivity)).mp
  rw [← Real.rpow_add hp,show (2/5:ℝ)+3/5=1 by norm_num, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (not_le.mp he).le (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_mul]

end B22V2
end
end UnitSpikeCount

/- Source unit TargetPieces.lean -/
section UnitTargetPieces
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

def selectCoord {q : ℕ} (S : Finset (X q)) (z : X q → ℂ) (χ : X q) :=
  if χ ∈ S then z χ else 0

def vectorMass {q : ℕ} (S : Finset (X q)) (z : X q → ℂ) := ∑ χ ∈ S, ‖z χ‖^2

lemma vectorMass_nonneg {q : ℕ} (S : Finset (X q)) (z : X q → ℂ) :
    0 ≤ vectorMass S z := sum_nonneg fun _ _ => sq_nonneg _

lemma vectorMass_le {q : ℕ} (S : Finset (X q)) (z : X q → ℂ) :
    vectorMass S z ≤ vectorMass univ z :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma vectorMass_sel {q : ℕ} (S : Finset (X q)) (z : X q → ℂ) :
    vectorMass univ (selectCoord S z) = vectorMass S z := by
  unfold vectorMass
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
  · exact fun χ h => by simp [selectCoord,(mem_sdiff.mp h).2]
  · exact fun χ h => by simp [selectCoord,h]

variable {q : ℕ} [NeZero q]

lemma targetPieces (z w : X q → ℂ) (S T : Finset (X q)) (d : ZMod q) :
    targetForm (selectCoord S z) (selectCoord T w) d =
      (∑ χ ∈ S, ∑ ψ ∈ T, z χ * w ψ * af (⇑(χ*ψ)) d) / (q.totient:ℂ) := by
  unfold targetForm
  congr 1
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
  · intro χ h
    simp [selectCoord,(mem_sdiff.mp h).2]
  · intro χ h
    refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
    · intro ψ hh
      simp [selectCoord,(mem_sdiff.mp hh).2]
    · intro ψ hh
      simp [selectCoord,h,hh]

lemma targetSplit (z w : X q → ℂ) (S T : Finset (X q)) (d : ZMod q) :
    targetForm z w d =
       targetForm (selectCoord (univ \ S) z) w d +
       targetForm (selectCoord S z) (selectCoord (univ \ T) w) d +
       targetForm (selectCoord S z) (selectCoord T w) d := by
  unfold targetForm
  rw [← add_div,← add_div]
  congr 1
  simp_rw [← sum_add_distrib]
  exact sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => by
    by_cases hs : χ ∈ S <;> by_cases ht : ψ ∈ T <;> simp [selectCoord,hs,ht]

lemma scaled_cauchy {x y z M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < M) (h : z^2 ≤ x*y) : z ≤ M*x + y/M := by
  have h1 : 0 ≤ M*x + y/M := by positivity
  refine le_of_sq_le_sq (h.trans ?_) h1
  have he : M*x*(y/M) = x*y := by field_simp
  nlinarith [sq_nonneg (M*x),sq_nonneg (y/M),mul_nonneg hx hy]

end B22V2
end
end UnitTargetPieces

/- Source unit GammaIntegral.lean -/
section UnitGammaIntegral
noncomputable section
namespace B22Gamma
open MeasureTheory Set Real

/-- Estimate through a differentiable primitive with a controlled error. -/
lemma ibp_bound {a b : ℝ} (hab : a ≤ b) {F P R : ℝ → ℂ} {g : ℝ → ℝ} {z : ℂ}
    (hF : Continuous F) (hR : Continuous R) (hg : Continuous g)
    (hp : ∀ x, HasDerivAt P (z*F x + R x) x)
    (hr : ∀ x ∈ Icc a b, ‖R x‖ ≤ g x) :
    ‖z‖ * ‖∫ x in a..b, F x‖ ≤ ‖P b‖ + ‖P a‖ + ∫ x in a..b, g x := by
  have hf : Continuous (fun x => z*F x) := continuous_const.mul hF
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hp x) ((hf.add hR).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hR.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,← eq_sub_iff_add_eq] at he
  rw [← norm_mul,he]
  exact (norm_sub_le _ _).trans <| add_le_add (norm_sub_le _ _)
    (intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun x h => hr x ⟨h.1.le,h.2⟩) (hg.intervalIntegrable _ _))

end B22Gamma
end
end UnitGammaIntegral

/- Source unit GammaTarget.lean -/
section UnitGammaTarget
noncomputable section
namespace B22Gamma
open Complex Real MeasureTheory Set

def oscillation (s : ℝ) := Complex.exp (-(s:ℂ)*Complex.I)

lemma oscillation_norm (s : ℝ) : ‖oscillation s‖ = 1 := by
  simp [oscillation,Complex.norm_exp]

def reg (T w : ℝ) := -w/(T+w^2)
def regD (T w : ℝ) := (w^2-T)/(T+w^2)^2

lemma reg_bound {T : ℝ} (hT : 0 < T) (w : ℝ) : |reg T w| ≤ 1/√T := by
  rw [reg,abs_div,abs_neg,abs_of_pos (show 0 < T+w^2 by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (|w| - √T),Real.sq_sqrt hT.le,sq_abs w]

lemma regD_bound {T : ℝ} (hT : 0 < T) (w : ℝ) : |regD T w| ≤ 1/(T+w^2) := by
  rw [regD,abs_div,abs_of_pos (show 0 < (T+w^2)^2 by positivity)]
  have ha : |w^2-T| ≤ T+w^2 := by
    rw [abs_le]; constructor <;> nlinarith
  refine (div_le_div_of_nonneg_right ha (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp

lemma reg_deriv {T : ℝ} (hT : 0 < T) (c s : ℝ) :
    HasDerivAt (fun y => reg T (y+c)) (regD T (s+c)) s := by
  have hs := (hasDerivAt_id' s).add_const c
  convert hs.neg.div ((hs.pow 2).const_add T) (by dsimp; positivity) using 1
  · rfl
  unfold regD
  dsimp
  ring

end B22Gamma
end
end UnitGammaTarget

/- Source unit GammaInversion.lean -/
section UnitGammaInversion
noncomputable section
namespace B22Gamma
open Complex Real MeasureTheory Set

def power (x t : ℝ) : ℂ := (x:ℂ) ^ (-(t*Complex.I))

lemma power_unit {x : ℝ} (hx : 0 < x) (t : ℝ) : ‖power x t‖ = 1 := by
  rw [power,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma continuous_power {x : ℝ} (hx : 0 < x) : Continuous (power x) := by
  exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hx))

end B22Gamma
end
end UnitGammaInversion

/- Source unit GammaSwap.lean -/
section UnitGammaSwap
noncomputable section
namespace B22Gamma
open MeasureTheory Set
open scoped ComplexConjugate

lemma swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} {f : ℝ → ℝ → E}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  exact intervalIntegral_intervalIntegral_swap
    ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

lemma cont_param {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {f : X → ℝ → E} {a b : ℝ}
    (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) :
    Continuous (fun x => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

lemma swap_product {Z : ℝ → ℂ} {F G : ℝ → ℝ → ℂ} {a b c d : ℝ}
    (hz : Continuous Z) (hf : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) :
    (∫ s in a..b, Z s * (∫ t in c..d, F s t) * (∫ u in c..d, G s u)) =
      ∫ t in c..d, ∫ u in c..d, ∫ s in a..b, Z s * F s t * G s u := by
  have hq : Continuous (fun s => ∫ u in c..d, G s u) := cont_param (f := G) hg
  have hs : (∫ s in a..b, Z s * (∫ t in c..d, F s t) * (∫ u in c..d, G s u)) =
      ∫ t in c..d, ∫ s in a..b, Z s * F s t * ∫ u in c..d, G s u := by
    rw [← swap (f := fun s t => Z s * F s t * ∫ u in c..d, G s u)
      (((hz.comp continuous_fst).mul hf).mul (hq.comp continuous_fst))]
    simp_rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  rw [hs]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have ht : Continuous fun s => F s t := hf.comp (continuous_id.prodMk continuous_const)
  rw [← swap (f := fun s u => Z s * F s t * G s u)
    (((hz.mul ht).comp continuous_fst).mul hg)]
  simp_rw [intervalIntegral.integral_const_mul]

end B22Gamma
end
end UnitGammaSwap

/- Source unit GammaSchur.lean -/
section UnitGammaSchur
noncomputable section
namespace B22Gamma
open Complex Real MeasureTheory Set
open scoped ComplexConjugate

lemma double_estimate {F : ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (h : ∀ x y, ‖F x y‖ ≤ g x y) :
    ‖∫ x in a..b, ∫ y in a..b, F x y‖ ≤ ∫ x in a..b, ∫ y in a..b, g x y := by
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun x _ => ?_)
    ((cont_param (f := g) hg).intervalIntegrable _ _)
  have hx : Continuous (fun y => g x y) := hg.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun y _ => h x y)
    (hx.intervalIntegrable _ _)

end B22Gamma
end
end UnitGammaSchur

/- Source unit ArcTarget.lean -/
section UnitArcTarget
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory B22Gamma
open scoped Classical

lemma E_neg_std {q : ℕ} [NeZero q] (N c : ℕ) :
    E (-(N:ℝ)*(c/q:ℝ)) = ZMod.stdAddChar (-(N:ZMod q)*(c:ZMod q)) := by
  simpa only [Int.cast_neg,Int.cast_natCast] using E_std (q := q) (-(N:ℤ)) c

end B22V2
end
end UnitArcTarget

/- Source unit FareyPacking.lean -/
section UnitFareyPacking
/- A one-step packing bound. The numerator may be any integer, so the
inequality holds with all translated centers, even when the widths exceed 1. -/
noncomputable section
namespace B22V2
open Finset
open scoped Classical

lemma det_unique {a₀ a c : ℤ} {b₀ b d : ℕ} (hc : IsCoprime a₀ (b₀:ℤ))
    (h₁ : 1 ≤ b) (h₂ : b ≤ b₀) (h₃ : 1 ≤ d) (h₄ : d ≤ b₀)
    (he : a*b₀ - a₀*b = c*b₀ - a₀*d) :
    b = d ∧ a = c := by
  have hd : (b₀:ℤ) ∣ a₀*((d:ℤ)-b) := by
    exact ⟨c-a,by linarith⟩
  have hm : b-1 ≡ d-1 [MOD b₀] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_sub h₃,Nat.cast_sub h₁,sub_sub_sub_cancel_right]
    exact hc.symm.dvd_of_dvd_mul_left hd
  have eq := hm.eq_of_lt_of_lt (by omega) (by omega)
  have eq' : b = d := by omega
  have hp : (b₀:ℤ) ≠ 0 := by omega
  rw [eq'] at he
  exact ⟨eq',mul_right_cancel₀ hp (sub_left_inj.mp he)⟩

theorem farey_packing {α : Type*} (s : Finset α) (a : α → ℤ) (b : α → ℕ)
    {Q : ℕ} {u θ : ℝ} (hu : 0 ≤ u)
    (hb : ∀ i ∈ s, b i ∈ Icc 1 Q)
    (hc : ∀ i ∈ s, IsCoprime (a i) (b i:ℤ))
    (hi : ∀ i ∈ s, ∀ j ∈ s, b i = b j → a i = a j → i = j)
    (hθ : ∀ i ∈ s, |θ*b i-a i| ≤ u) :
    (s.card:ℝ) ≤ 1+4*u*Q := by
  rcases s.eq_empty_or_nonempty with he | hn
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨i₀,h₀,hm⟩ := exists_max_image s b hn
  let det := fun i => a i * (b i₀:ℤ) - a i₀ * b i
  have hdet (i : α) (hs : i ∈ s) : |det i| ≤ ⌊2*u*Q⌋ := by
    rw [Int.le_floor,Int.cast_abs]
    have h (i j : α) (hi : i ∈ s) (hj : j ∈ s) :
        |(θ*b i-a i)*b j| ≤ u*Q := by
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul (hθ i hi) (Nat.cast_le.mpr (mem_Icc.mp (hb j hj)).2) (by positivity) hu
    have h₁ := abs_le.mp (h i i₀ hs h₀)
    have h₂ := abs_le.mp (h i₀ i h₀ hs)
    unfold det
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have hcard : s.card ≤ (Icc (-⌊2*u*Q⌋) ⌊2*u*Q⌋).card := by
    apply card_le_card_of_injOn det
    · intro i hs
      exact mem_Icc.mpr (abs_le.mp (hdet i hs))
    · intro i h₁ j h₂ he
      have ht := det_unique (hc i₀ h₀) (mem_Icc.mp (hb i h₁)).1 (hm i h₁)
        (mem_Icc.mp (hb j h₂)).1 (hm j h₂) he
      exact hi _ h₁ _ h₂ ht.1 ht.2
  rw [Int.card_Icc] at hcard
  have hn' : 0 ≤ ⌊2*u*Q⌋ := Int.floor_nonneg.mpr (by positivity)
  have hd : (s.card:ℤ) ≤ ⌊2*u*Q⌋+1- -⌊2*u*Q⌋ := by omega
  have hd' := Int.cast_le (R := ℝ) |>.mpr hd
  push_cast at hd'
  linarith [Int.floor_le (2*u*Q)]

abbrev Frac := Σ _ : ℕ, ℕ
def fareySet (Q : ℕ) : Finset Frac := (Icc 1 Q).sigma reduced
def packed (u : ℝ) (i : Frac) := arc (u/i.1) i.1 i.2

lemma packed_count {Q : ℕ} {u : ℝ} (hu : 0 ≤ u) (θ : ℝ) :
    (((fareySet Q).filter (fun i => θ ∈ packed u i)).card:ℝ) ≤ 1 + 4*u*Q := by
  apply farey_packing _ (fun i => (i.2:ℤ)) (fun i => i.1) (θ := θ) hu
  · exact fun _ hi => (mem_sigma.mp (mem_filter.mp hi).1).1
  · exact fun _ hi => (mem_filter.mp (mem_sigma.mp (mem_filter.mp hi).1).2).2.isCoprime
  · rintro ⟨b,a⟩ _ ⟨d,c⟩ _ hb ha
    simp only at hb ha
    have he : a = c := by exact_mod_cast ha
    rw [hb,he]
  · intro i hi
    obtain ⟨h,hθ⟩ := mem_filter.mp hi
    have hp : 0 < (i.1:ℝ) := by
      exact_mod_cast (show 0 < i.1 from (mem_Icc.mp (mem_sigma.mp h).1).1)
    obtain ⟨h₁,h₂⟩ := hθ
    have he : |θ - (i.2:ℝ)/i.1| ≤ u/i.1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [le_div_iff₀ hp,← Nat.abs_cast (R := ℝ) i.1,← abs_mul,Nat.abs_cast,
      sub_mul,div_mul_cancel₀ _ hp.ne'] at he
    simpa only [Int.cast_natCast] using he

end B22V2
end
end UnitFareyPacking

/- Source unit PeriodicPacking.lean -/
section UnitPeriodicPacking
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def unitMass (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t
def arcMass (f : ℝ → ℝ) (x r : ℝ) := ∫ t in x-r..x+r, f t
def boxMass (f : ℝ → ℝ) (A : Set ℝ) := ∫ t in Set.Icc (-1:ℝ) 2, A.indicator f t

structure PositivePeriod (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  periodic : Function.Periodic f 1
  pos : ∀ t, 0 ≤ f t

variable {f : ℝ → ℝ} {u r : ℝ}

lemma PositivePeriod.unit_nonneg (hf : PositivePeriod f) : 0 ≤ unitMass f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => hf.pos _)

lemma PositivePeriod.arc_nonneg (hf : PositivePeriod f) (x : ℝ) (hr : 0 ≤ r) :
    0 ≤ arcMass f x r :=
  intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hf.pos _)

lemma PositivePeriod.arc_mono (hf : PositivePeriod f) (x : ℝ) (hr : 0 ≤ r) (h : r ≤ u) :
    arcMass f x r ≤ arcMass f x u :=
  intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall hf.pos) (hf.cont.intervalIntegrable _ _)

lemma PositivePeriod.many (hf : PositivePeriod f) (x : ℝ) (j : ℤ) :
    (∫ t in x..x+j, f t) = (j:ℝ) * unitMass f := by
  have h := hf.periodic.intervalIntegral_add_zsmul_eq j x
    (fun s t => hf.cont.intervalIntegrable s t)
  rw [hf.periodic.intervalIntegral_add_eq x 0,zero_add] at h
  simpa only [zsmul_eq_mul,mul_one,unitMass] using h

lemma PositivePeriod.over (hf : PositivePeriod f) (x : ℝ) (hr : 1 ≤ r) :
    arcMass f x r ≤ 3*r*unitMass f := by
  have h := Int.le_ceil (2*r)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (⌈2*r⌉:ℝ) ≤ 3*r by linarith [Int.ceil_lt_add_one (2*r)]) hf.unit_nonneg)
  rw [← hf.many (x-r)]
  exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall hf.pos) (hf.cont.intervalIntegrable _ _)

lemma PositivePeriod.box (hf : PositivePeriod f) :
    (∫ t in Set.Icc (-1:ℝ) 2, f t) = 3*unitMass f := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2)]
  have h := hf.many (-1) 3
  norm_num at h
  exact h

lemma PositivePeriod.box_le (hf : PositivePeriod f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ r) :
    arcMass f x r ≤ boxMass f (Set.Icc (x-r) (x+r)) + 3*r*unitMass f := by
  rcases le_total r 1 with h | h
  · have hsub : Set.Icc (x-r) (x+r) ⊆ Set.Icc (-1:ℝ) 2 :=
      Set.Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
    rw [boxMass,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr hsub,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x-r ≤ x+r)]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hf.unit_nonneg)
  · exact (hf.over x h).trans (le_add_of_nonneg_left
      (integral_nonneg (fun _ => Set.indicator_nonneg (fun x _ => hf.pos x) _)))

lemma packed_meas (u : ℝ) (i : Frac) : MeasurableSet (packed u i) := measurableSet_Icc

lemma PositivePeriod.box_sum (hf : PositivePeriod f) (Q : ℕ) (hu : 0 ≤ u) :
    (∑ i ∈ fareySet Q, boxMass f (packed u i)) ≤ (1+4*u*Q) * (3*unitMass f) := by
  have hfi : IntegrableOn f (Set.Icc (-1:ℝ) 2) volume := hf.cont.integrableOn_Icc
  have hg (i : Frac) (_ : i ∈ fareySet Q) :
      IntegrableOn ((packed u i).indicator f) (Set.Icc (-1:ℝ) 2) volume :=
    hfi.indicator (packed_meas _ _)
  unfold boxMass
  rw [← integral_finsetSum _ hg,← hf.box,← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hg) (hfi.const_mul _)
  intro θ
  simp only [Set.indicator,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (packed_count hu θ) (hf.pos _)

lemma packed_cost (Q : ℕ) (hu : 0 ≤ u) :
    (∑ i ∈ fareySet Q, u/i.1) ≤ u*Q := by
  rw [fareySet,sum_sigma,mul_comm]
  have he : (Q:ℝ)*u = ∑ _q ∈ Icc 1 Q, u := by simp [Nat.card_Icc]
  rw [he]
  refine sum_le_sum fun q hq => ?_
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
  have hb : (reduced q).card ≤ q := (card_filter_le _ _).trans_eq (card_range _)
  simp only [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity : 0 ≤ u/q)).trans_eq
    (mul_div_cancel₀ _ hp.ne')

lemma reduced_mem {q a : ℕ} (ha : a ∈ reduced q) : (a:ℝ)/q ∈ Set.Icc (0:ℝ) 1 := by
  have h := mem_range.mp (mem_filter.mp ha).1
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  exact ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast h.le)⟩

theorem PositivePeriod.pack (hf : PositivePeriod f) (Q : ℕ) (hu : 0 ≤ u) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ reduced q, arcMass f ((a:ℝ)/q) (u/q)) ≤
      (3+15*u*Q)*unitMass f := by
  have h : (∑ i ∈ fareySet Q, arcMass f ((i.2:ℝ)/i.1) (u/i.1)) ≤
      ∑ i ∈ fareySet Q, (boxMass f (packed u i) + 3*(u/i.1)*unitMass f) :=
    sum_le_sum fun i hi => hf.box_le (reduced_mem (mem_sigma.mp hi).2) (by positivity)
  rw [sum_add_distrib,← sum_mul,← mul_sum] at h
  have ht := h.trans (add_le_add (hf.box_sum Q hu) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (packed_cost Q hu) (by norm_num : (0:ℝ) ≤ 3)) hf.unit_nonneg))
  rw [fareySet,sum_sigma] at ht
  exact ht.trans_eq (by ring)

end B22V2
end
end UnitPeriodicPacking

/- Source unit Dilation.lean -/
section UnitDilation
/- Multiplication by a unit permutes the reduced residues. -/
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

lemma periodic_nat {F : ℝ → ℂ} (h : Function.Periodic F 1) (j : ℕ) (x : ℝ) :
    F (x+j) = F x := by
  simpa only [mul_one] using h.nat_mul j x

lemma periodic_reduce {F : ℝ → ℂ} (h : Function.Periodic F 1)
    {b : ℕ} (hb : 0 < b) (a : ℕ) :
    F ((a:ℝ)/b) = F (((a % b:ℕ):ℝ)/b) := by
  have hp : (b:ℝ) ≠ 0 := by positivity
  have he : ((a % b:ℕ):ℝ) + b*((a/b:ℕ):ℝ) = a := by exact_mod_cast Nat.mod_add_div a b
  rw [← he,add_div,mul_div_cancel_left₀ _ hp,periodic_nat h]

lemma permute_reduced {b w : ℕ} (hb : 0 < b) (hc : w.Coprime b)
    {F : ℝ → ℂ} (hf : Function.Periodic F 1) :
    (∑ a ∈ reduced b, ‖F (((w*a:ℕ):ℝ)/b)‖) ≤ ∑ a ∈ reduced b, ‖F ((a:ℝ)/b)‖ := by
  apply sum_le_sum_of_injOn (fun a => (w*a) % b)
  · intro a ha a' ha' he
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm he).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp ha').1)
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb),?_⟩
    rw [← Nat.coprime_add_mul_left_left _ _ ((w*a)/b),Nat.mod_add_div]
    exact Nat.coprime_mul_iff_left.mpr ⟨hc,(mem_filter.mp ha).2⟩
  · exact fun _ _ => le_of_eq (congrArg norm (periodic_reduce hf hb _))
  · exact fun _ _ _ => norm_nonneg _

def liftTerm (n d q a : ℕ) (F : ℝ → ℂ) :=
  E (-(n:ℝ)*((a:ℝ)/q)) * F ((d:ℝ)*((a:ℝ)/q))

def liftRow (n d q : ℕ) (F : ℝ → ℂ) :=
  ∑ a ∈ reduced q, liftTerm n d q a F

def partLift (n d q b j : ℕ) (F : ℝ → ℂ) :=
  ∑ a ∈ range q, if j ∣ a then
    (if a.Coprime b then liftTerm n d q a F else 0) else 0

theorem lift_mobius (n d b : ℕ) {v : ℕ} (hv : 0 < v) (F : ℝ → ℂ) :
    liftRow n d (v*b) F = ∑ j ∈ v.divisors, mob j * partLift n d (v*b) b j F := by
  unfold liftRow reduced partLift
  rw [sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm (s := v.divisors)]
  refine sum_congr rfl fun a _ => ?_
  simp only [Nat.coprime_mul_iff_right,ite_and]
  have h := congrArg (fun c : ℂ => c * (if a.Coprime b then liftTerm n d (v*b) a F else 0))
    (sieve_coprime a v hv).symm
  by_cases hb : a.Coprime b
  · simpa only [ite_eq_left hb,mob,sum_mul,ite_mul,mul_ite,one_mul,zero_mul,mul_zero] using h
  · simp [hb]

lemma lift_period {j s b : ℕ} (hj : 0 < j) (hs : 0 < s) (hb : 0 < b)
    (w n a i : ℕ) {F : ℝ → ℂ} (hf : Function.Periodic F 1) :
    liftTerm n (j*s*w) (j*s*b) (j*(a+b*i)) F =
     E (-(n:ℝ)*((a:ℝ)/(s*b:ℝ))) * F ((((j*w)*a:ℕ):ℝ)/b) * E (-(n:ℝ)*((i:ℝ)/s)) := by
  unfold liftTerm
  push_cast
  have he : (j:ℝ)*(a+(b:ℝ)*i)/(j*s*b) = (a:ℝ)/(s*b:ℝ) + (i:ℝ)/s := by
    field_simp
  rw [he,mul_add,E_add,show (j:ℝ)*s*w*((a:ℝ)/(s*b:ℝ)+(i:ℝ)/s) =
    (j:ℝ)*w*a/b + (((j*w)*i:ℕ):ℝ) by push_cast; field_simp,periodic_nat hf]
  ring

end B22V2
end
end UnitDilation

/- Source unit TargetLift.lean -/
section UnitTargetLift
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

variable {F : ℝ → ℂ} {j s v b w : ℕ}

def liftNorm (b : ℕ) (F : ℝ → ℂ) := ∑ a ∈ reduced b, ‖F ((a:ℝ)/b)‖
lemma liftNorm_nonneg (b : ℕ) (F : ℝ → ℂ) : 0 ≤ liftNorm b F :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma part_lift_eq (hj : 0 < j) (hs : 0 < s) (hb : 0 < b) (w n : ℕ)
    (hf : Function.Periodic F 1) :
    partLift n (j*s*w) (j*s*b) b j F =
      (if j.Coprime b then ∑ a ∈ reduced b, E (-(n:ℝ)*((a:ℝ)/(s*b:ℝ))) *
        F ((((j*w)*a:ℕ):ℝ)/b) else 0) * (if s ∣ n then (s:ℂ) else 0) := by
  let G := fun a => if a.Coprime b then liftTerm n (j*s*w) (j*s*b) a F else 0
  have he := range_mult (b*s) hj G
  rw [show j*(b*s)=j*s*b by ring,range_groups b s] at he
  have ho : (∑ i ∈ range s, E (-(n:ℝ)*((i:ℝ)/s))) = if s ∣ n then (s:ℂ) else 0 := by
    simpa only [Int.cast_neg,Int.cast_natCast,Int.natAbs_neg,Int.natAbs_natCast]
      using signed_orth (-(n:ℤ)) hs
  rw [partLift,he,← ho]
  dsimp only [G]
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_add_mul_left_left,
    lift_period hj hs hb w n _ _ hf]
  by_cases hc : j.Coprime b
  · rw [ite_eq_left hc,reduced,sum_filter,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : a.Coprime b
    · rw [ite_eq_left (And.intro hc ha),ite_eq_left ha]
    · simp [ha]
  · simp [hc]

lemma part_lift_bound (hj : 0 < j) (hs : 0 < s) (hb : 0 < b) (hw : w.Coprime b)
    (n : ℕ) (hf : Function.Periodic F 1) :
    ‖partLift n (j*s*w) (j*s*b) b j F‖ ≤
      (if s ∣ n then (s:ℝ) else 0) * liftNorm b F := by
  rw [part_lift_eq hj hs hb w n hf,norm_mul,mul_comm]
  have he : ‖(if s ∣ n then (s:ℂ) else 0)‖ = if s ∣ n then (s:ℝ) else 0 := by
    split <;> simp
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by split <;> positivity)
  by_cases hc : j.Coprime b
  · rw [ite_eq_left hc]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,E_norm,one_mul]
    exact permute_reduced hb (Nat.coprime_mul_iff_left.mpr ⟨hc,hw⟩) hf
  · rw [ite_eq_right hc,norm_zero]
    exact liftNorm_nonneg _ _

def liftFactor (v n : ℕ) : ℝ := ∑ s ∈ v.divisors, if s ∣ n then (s:ℝ) else 0

theorem lift_bound (hv : 0 < v) (hb : 0 < b) (hw : w.Coprime b)
    (n : ℕ) (hf : Function.Periodic F 1) :
    ‖liftRow n (v*w) (v*b) F‖ ≤ liftFactor v n * liftNorm b F := by
  rw [lift_mobius _ _ _ hv]
  apply (norm_sum_le _ _).trans
  have he : liftFactor v n = ∑ j ∈ v.divisors, if v/j ∣ n then ((v/j:ℕ):ℝ) else 0 := by
    unfold liftFactor
    rw [← Nat.sum_divisorsAntidiagonal' (fun _ s => if s ∣ n then (s:ℝ) else 0),
      Nat.sum_divisorsAntidiagonal (fun _ s => if s ∣ n then (s:ℝ) else 0)]
  rw [he,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (mob_norm _)).trans
  have h₁ := Nat.pos_of_mem_divisors hj
  have h₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)
  have h₃ : 0 < v/j := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at h₂; omega
  have H := part_lift_bound h₁ h₃ hb hw n hf
  rwa [h₂] at H

lemma liftFactor_small {p : ℕ} [hp : Fact p.Prime] (hv : 0 < v) (hl : v < p) :
    liftFactor v (target p) ≤ 3 := by
  rw [liftFactor,← sum_filter]
  have h : (v.divisors.filter (· ∣ target p)) ⊆ {1,2} := by
    intro s hs
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    have ht := (Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hs)).trans_lt hl
    have hc := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mem_divisors hs) ht)
    have h₂ : s ∣ 2 := hc.symm.dvd_of_dvd_mul_right hn
    exact (show ∀ d : ℕ, d ∣ 2 → d ∈ ({1,2}:Finset ℕ) from fun d hd =>
      by simpa only [mem_insert,mem_singleton] using (Nat.dvd_prime Nat.prime_two).mp hd) s h₂
  apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.cast_nonneg _)).trans
  rw [sum_pair (by decide : (1:ℕ) ≠ 2)]
  norm_num

theorem target_lift {p : ℕ} [Fact p.Prime] (hv : 0 < v) (hl : v < p) (hb : 0 < b)
    (hw : w.Coprime b) (hf : Function.Periodic F 1) :
    ‖liftRow (target p) (v*w) (v*b) F‖ ≤ 3 * liftNorm b F :=
  (lift_bound hv hb hw _ hf).trans
    (mul_le_mul_of_nonneg_right (liftFactor_small hv hl) (liftNorm_nonneg _ _))

end B22V2
end
end UnitTargetLift

/- Source unit DilatedArc.lean -/
section UnitDilatedArc
/- Cancellation is taken before the numerator sum is estimated. The scaled
radii are enlarged to the same family for every divisor v of d. -/
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def wave (n : ℕ) (θ : ℝ) := E (-(n:ℝ)*θ)
def integralW (n : ℕ) (F : ℝ → ℂ) := ∫ θ in unitWide n, wave n θ * F θ
def dilate (d : ℕ) (F : ℝ → ℂ) (θ : ℝ) := F (d*θ)
def localTransform (n d q : ℕ) (F : ℝ → ℂ) (x : ℝ) :=
  ∫ t in -width n q..width n q, wave n t * F (d*t+x)

structure ContPeriod (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  periodic : Function.Periodic F 1

variable {F G : ℝ → ℂ} {n p q d b : ℕ}

lemma wave_cont (n : ℕ) : Continuous (wave n) :=
  E_cont.comp (continuous_const.mul continuous_id')

lemma wave_periodic (n : ℕ) : Function.Periodic (wave n) 1 := by
  intro θ
  unfold wave
  have hi := int_E (-(n:ℤ))
  push_cast at hi
  rw [mul_add,mul_one,E_add,hi,mul_one]

lemma ContPeriod.mul (hf : ContPeriod F) (hg : ContPeriod G) :
    ContPeriod (fun θ => F θ * G θ) := by
  refine ⟨hf.cont.mul hg.cont,?_⟩
  intro θ
  simp only [hf.periodic θ,hg.periodic θ]

lemma ContPeriod.norm (hf : ContPeriod F) : PositivePeriod (fun θ => ‖F θ‖) := by
  refine ⟨hf.cont.norm,?_,fun _ => norm_nonneg _⟩
  intro θ
  simp only [hf.periodic θ]

lemma ContPeriod.dilated (hf : ContPeriod F) (d : ℕ) : ContPeriod (dilate d F) := by
  refine ⟨hf.cont.comp (continuous_const.mul continuous_id'),?_⟩
  intro θ
  rw [dilate,dilate,mul_add,mul_one,periodic_nat hf.periodic]

lemma ContPeriod.local_period (hf : ContPeriod F) (n d q : ℕ) :
    Function.Periodic (localTransform n d q F) 1 := by
  intro x
  simp only [localTransform,← add_assoc,hf.periodic _]

lemma integralW_dilate (hw : WideRegular n) (hf : ContPeriod F) (d : ℕ) :
    integralW n (dilate d F) =
      ∑ q ∈ Icc 1 (B₂ n), liftRow n d q (localTransform n d q F) := by
  have hc := ContPeriod.mul (F := wave n) ⟨wave_cont n,wave_periodic n⟩ (hf.dilated d)
  rw [integralW,unwrap_wide hw hc.cont hc.periodic]
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  unfold liftTerm localTransform dilate wave
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [mul_add,E_add]
  ring

def scaleRadius (n d : ℕ) := (d:ℝ)*H n / n
def packedRow (F : ℝ → ℂ) (u : ℝ) (b : ℕ) :=
  ∑ a ∈ reduced b, arcMass (fun θ => ‖F θ‖) ((a:ℝ)/b) (u/b)

lemma radius_nonneg (n d : ℕ) : 0 ≤ scaleRadius n d := by unfold scaleRadius; positivity

lemma ContPeriod.row_nonneg (hf : ContPeriod F) {u : ℝ} (hu : 0 ≤ u) (b : ℕ) :
    0 ≤ packedRow F u b :=
  sum_nonneg fun _ _ => hf.norm.arc_nonneg _ (by positivity)

lemma local_norm (_hf : ContPeriod F) (n q : ℕ) (hd : 0 < d) (x : ℝ) :
    ‖localTransform n d q F x‖ ≤
      (d:ℝ)⁻¹ * arcMass (fun θ => ‖F θ‖) x (d*width n q) := by
  have hr : 0 ≤ width n q := by unfold width; positivity
  have hp : (d:ℝ) ≠ 0 := by positivity
  unfold localTransform
  apply (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
  simp only [norm_mul,wave,E_norm,one_mul]
  have h := intervalIntegral.integral_comp_mul_add (a := -width n q) (b := width n q)
    (fun t => ‖F t‖) hp x
  rw [smul_eq_mul,mul_neg,neg_add_eq_sub,add_comm ((d:ℝ)*width n q)] at h
  exact h.le

lemma norm_lift_le (hf : ContPeriod F) (hn : 0 < n) (hd : 0 < d)
    (hb : 0 < b) (hbq : b ≤ q) :
    liftNorm b (localTransform n d q F) ≤
      (d:ℝ)⁻¹ * packedRow F (scaleRadius n d) b := by
  have hr : (d:ℝ)*width n q ≤ scaleRadius n d / b := by
    unfold width scaleRadius
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (Nat.cast_nonneg (H n)) _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbq)
        (Nat.cast_nonneg n))) (Nat.cast_nonneg d)).trans
    · apply le_of_eq
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · positivity
  unfold liftNorm packedRow
  rw [mul_sum]
  refine sum_le_sum fun a _ => (local_norm hf n q hd _).trans ?_
  exact mul_le_mul_of_nonneg_left (hf.norm.arc_mono _ (by unfold width; positivity) hr) (by positivity)

end B22V2
end
end UnitDilatedArc

/- Source unit DilatedBound.lean -/
section UnitDilatedBound
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical
variable {F : ℝ → ℂ} {p : ℕ} [Fact p.Prime] {q d : ℕ}

theorem scaled_target (P : 8 ≤ p) (hd : 0 < d) (hf : ContPeriod F)
    (hq : q ∈ Icc 1 (B₂ (target p))) :
    ∃ z ∈ d.divisors ×ˢ Icc 1 (B₂ (target p)), z.1*z.2 = q ∧
      ‖liftRow (target p) d q (localTransform (target p) d q F)‖ ≤
      3*((d:ℝ)⁻¹ * packedRow F (scaleRadius (target p) d) z.2) := by
  let v := d.gcd q
  have hp : 0 < v := Nat.gcd_pos_of_pos_left _ hd
  have he : v*(q/v) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have he' : v*(d/v) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
  have hw : (d/v).Coprime (q/v) := Nat.coprime_div_gcd_div_gcd hp
  obtain ⟨hq₀,hq₁⟩ := mem_Icc.mp hq
  have hb : 0 < q/v := Nat.div_pos (Nat.gcd_le_right _ hq₀) hp
  have ht : q < p := hq₁.trans_lt (floor_power_lt P (1/3) (by norm_num))
  have hv : v < p := (Nat.gcd_le_right d hq₀).trans_lt ht
  refine ⟨(v,q/v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d q,hd.ne'⟩,
      mem_Icc.mpr ⟨hb,(Nat.div_le_self _ _).trans hq₁⟩⟩,he,?_⟩
  have h := target_lift hp hv hb hw (hf.local_period (target p) d q)
  rw [he,he'] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (norm_lift_le hf (target_pos p) hd hb (Nat.div_le_self _ _)) (by norm_num))

def dilationCost (n d : ℕ) : ℝ :=
  divCount d * (3 * ((d:ℝ)⁻¹ * (3+15*scaleRadius n d*B₂ n)))

lemma dilationCost_nonneg (n d : ℕ) : 0 ≤ dilationCost n d := by
  have h := divCount_nonneg d
  have hu := radius_nonneg n d
  unfold dilationCost
  positivity

theorem dilated_bound (P : 8 ≤ p) (hw : WideRegular (target p)) (hd : 0 < d)
    (hf : ContPeriod F) :
    ‖integralW (target p) (dilate d F)‖ ≤
      dilationCost (target p) d * unitMass (fun θ => ‖F θ‖) := by
  rw [integralW_dilate hw hf d]
  apply (norm_sum_le _ _).trans
  let n := target p
  let u := scaleRadius n d
  have hu := radius_nonneg n d
  let g := fun z : ℕ × ℕ => 3*((d:ℝ)⁻¹*packedRow F u z.2)
  apply le_trans (b := ∑ z ∈ d.divisors ×ˢ Icc 1 (B₂ n), g z)
  · apply sum_surject_le (fun z => z.1*z.2) _ (fun q hq => scaled_target P hd hf hq)
    exact fun z _ => mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hf.row_nonneg hu _))
  · rw [sum_product]
    simp only [g,← mul_sum,sum_const,nsmul_eq_mul]
    have h := hf.norm.pack (B₂ n) hu
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d.divisors.card))
      (by positivity : 0 ≤ (d:ℝ)⁻¹)) (by norm_num : (0:ℝ) ≤ 3)).trans
    unfold n dilationCost divCount
    exact le_of_eq (by ring)

end B22V2
end
end UnitDilatedBound

/- Source unit FourierEnergy.lean -/
section UnitFourierEnergy
/- Finite Parseval, and bilinear bounds on arbitrary subsets of one period. -/
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical ComplexConjugate

def series (n : ℕ) (f : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ x ∈ Icc 1 n, f x * E ((x:ℝ)*θ)
def energy (n : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ x ∈ Icc 1 n, ‖f x‖ ^ 2

lemma energy_nonneg (n : ℕ) (f : ℕ → ℂ) : 0 ≤ energy n f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma E_conj (x : ℝ) : conj (E x) = E (-x) := by
  unfold E
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

lemma series_cont (n : ℕ) (f : ℕ → ℂ) : Continuous (series n f) := by
  unfold series
  apply continuous_finsetSum
  exact fun _ _ => continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id'))

lemma series_period (n : ℕ) (f : ℕ → ℂ) : ContPeriod (series n f) := by
  refine ⟨series_cont _ _,?_⟩
  intro θ
  simp only [series,mul_add,mul_one,E_add,E_nat]

lemma series_sq (n : ℕ) (f : ℕ → ℂ) (θ : ℝ) :
    ((‖series n f θ‖ ^ 2 : ℝ):ℂ) =
      ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
        f x * conj (f y) * E ((((x:ℤ)-y:ℤ):ℝ)*θ) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',series,map_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul,E_conj,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,sub_eq_add_neg,E_add]
  ring

theorem series_parseval (n : ℕ) (f : ℕ → ℂ) :
    unitMass (fun θ => ‖series n f θ‖ ^ 2) = energy n f := by
  let g := fun x y : ℕ => fun θ : ℝ => f x * conj (f y) * E ((((x:ℤ)-y:ℤ):ℝ)*θ)
  have hc (x y : ℕ) : Continuous (g x y) :=
    continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id'))
  have hj (x : ℕ) : Continuous (fun θ => ∑ y ∈ Icc 1 n, g x y θ) :=
    continuous_finsetSum _ fun y _ => hc x y
  apply Complex.ofReal_injective
  rw [unitMass,← intervalIntegral.integral_ofReal]
  simp_rw [series_sq]
  rw [intervalIntegral.integral_finsetSum (fun x _ => (hj x).intervalIntegrable _ _),
    energy,Complex.ofReal_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [intervalIntegral.integral_finsetSum (fun y _ => (hc x y).intervalIntegrable _ _)]
  simp only [g,intervalIntegral.integral_const_mul,integral_E,sub_eq_zero,Int.natCast_inj,
    mul_ite,mul_one,mul_zero,sum_ite_eq,hx,ite_true,Complex.mul_conj',Complex.ofReal_pow]

lemma square_integrable {F : ℝ → ℂ} (hf : Continuous F) :
    MemLp (fun t => ‖F t‖) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc 0 1)) := by
  rw [show ENNReal.ofReal 2 = 2 by norm_num]
  apply (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).mpr
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((hf.norm.pow 2).intervalIntegrable _ _)

lemma cauchy_period {F G : ℝ → ℂ} (hf : Continuous F) (hg : Continuous G) :
    unitMass (fun θ => ‖F θ * G θ‖) ≤
      Real.sqrt (unitMass (fun θ => ‖F θ‖^2)) * Real.sqrt (unitMass (fun θ => ‖G θ‖^2)) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (square_integrable hf) (square_integrable hg)
  simpa only [norm_mul,unitMass,intervalIntegral.integral_of_le zero_le_one,
    Real.sqrt_eq_rpow,Real.rpow_two] using h

theorem series_cauchy (n : ℕ) (f g : ℕ → ℂ) :
    unitMass (fun θ => ‖series n f θ * series n g θ‖) ≤
      Real.sqrt (energy n f) * Real.sqrt (energy n g) := by
  simpa only [series_parseval] using cauchy_period (series_cont n f) (series_cont n g)

theorem period_restrict {s : Set ℝ} (hs : s ⊆ Set.Ioc (0:ℝ) 1)
    (n : ℕ) {F : ℝ → ℂ} (hf : Continuous F) :
    ‖∫ θ in s, wave n θ * F θ‖ ≤ unitMass (fun θ => ‖F θ‖) := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,wave,E_norm,one_mul,unitMass,intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hf.norm.intervalIntegrable 0 1)) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ h => hs h)

end B22V2
end
end UnitFourierEnergy

/- Source unit WideForm.lean -/
section UnitWideForm
noncomputable section
namespace B22V2
open Finset MeasureTheory B22Mob
open scoped Classical

def forms (n : ℕ) (f g : ℕ → ℂ) (θ : ℝ) := wave n θ * (series n f θ * series n g θ)
def bilinear (s : Set ℝ) (n : ℕ) (f g : ℕ → ℂ) := ∫ θ in s, forms n f g θ
def wideForm (n : ℕ) (f g : ℕ → ℂ) := bilinear (unitWide n) n f g

def slice (d : ℕ) (f : ℕ → ℂ) (x : ℕ) := if d ∣ x then f x else 0
def along (d : ℕ) (f : ℕ → ℂ) (x : ℕ) := f (d*x)
def Dominated (n : ℕ) (f : ℕ → ℂ) := ∀ x ∈ Icc 1 n, ‖f x‖ ≤ rawMass n x

variable {f g : ℕ → ℂ} {n p d : ℕ}

lemma forms_cont (n : ℕ) (f g : ℕ → ℂ) : Continuous (forms n f g) :=
  (wave_cont _).mul ((series_cont _ _).mul (series_cont _ _))

lemma forms_sum (n : ℕ) (f g : ℕ → ℂ) (θ : ℝ) :
    forms n f g θ = ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, f x * g y * E ((offset n x y:ℝ)*θ) := by
  unfold forms wave series
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [offset,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
    show ((x:ℝ)+y-n)*θ = -(n:ℝ)*θ+((x:ℝ)*θ+(y:ℝ)*θ) by ring,E_add,E_add]
  ring

lemma wideForm_sum (n : ℕ) (f g : ℕ → ℂ) :
    wideForm n f g = ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, f x * g y * kernelW n x y := by
  let h := fun x y : ℕ => fun θ : ℝ => f x * g y * E ((offset n x y:ℝ)*θ)
  have hi (x y : ℕ) : IntegrableOn (h x y) (unitWide n) volume :=
    in_unit_integrable (continuous_const.mul (E_cont.comp (continuous_const.mul continuous_id')))
      Set.inter_subset_left
  unfold wideForm bilinear
  simp_rw [forms_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  refine sum_congr rfl fun y _ => ?_
  rw [kernelW,major_set,← integral_const_mul]

theorem bilinear_bound {s : Set ℝ} (hs : s ⊆ Set.Ioc (0:ℝ) 1) (n : ℕ) (f g : ℕ → ℂ) :
    ‖bilinear s n f g‖ ≤ Real.sqrt (energy n f) * Real.sqrt (energy n g) :=
  (period_restrict hs n ((series_cont n f).mul (series_cont n g))).trans (series_cauchy _ _ _)

lemma series_slice (n : ℕ) (hd : 0 < d) (f : ℕ → ℂ) :
    series n (slice d f) = dilate d (series (n/d) (along d f)) := by
  funext θ
  unfold series slice dilate along
  simp only [ite_mul,zero_mul]
  rw [multiples n d hd (fun x => f x * E ((x:ℝ)*θ))]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul,mul_comm (d:ℝ) (a:ℝ),mul_assoc]

lemma slice_one (f : ℕ → ℂ) : slice 1 f = f := by ext; simp [slice]

lemma Dominated.energy_le (hf : Dominated n f) : energy n f ≤ (n:ℝ)*logs n^17 :=
  (sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2).trans (sharp_energy n)

lemma Dominated.along_energy (hf : Dominated n f) (hd : 0 < d) :
    energy (n/d) (along d f) ≤ tau 16 d * ((n:ℝ)/d*logs n^17) := by
  have hl := logs_pos n
  have ht := tau_nonneg 16 d
  have hm := (tau_sum 15 (n/d)).trans
    (mul_le_mul (Nat.cast_div_le (m := n) (n := d) (α := ℝ))
      (pow_le_pow_left₀ (logs_pos _).le (logs_mono (Nat.div_le_self n d)) _)
      (by have := logs_pos (n/d); positivity) (by positivity))
  apply le_trans (b := tau 16 d * (∑ x ∈ Icc 1 (n/d), tau 16 x) * logs n ^ 2)
  · rw [mul_sum,sum_mul]
    unfold energy along
    refine sum_le_sum fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    have h : d*x ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.mul_pos hd h₁,
      (Nat.mul_le_mul_left d h₂).trans (Nat.mul_div_le n d)⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf _ h) 2).trans
      ((sharp_square _ _).trans (mul_le_mul_of_nonneg_right (tau_mul 16 d x) (sq_nonneg _)))
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ht) (sq_nonneg _)).trans
    exact le_of_eq (by ring)

theorem common_term [Fact p.Prime] (P : 8 ≤ p) (hw : WideRegular (target p))
    (hd : 0 < d) (hf : Dominated (target p) f) (hg : Dominated (target p) g) :
    ‖wideForm (target p) (slice d f) (slice d g)‖ ≤
      dilationCost (target p) d * (tau 16 d * ((target p:ℝ)/d*logs (target p)^17)) := by
  let n := target p
  let A := series (n/d) (along d f)
  let B := series (n/d) (along d g)
  have hc : ContPeriod (fun θ => A θ * B θ) := (series_period _ _).mul (series_period _ _)
  have he : wideForm n (slice d f) (slice d g) =
      integralW n (dilate d (fun θ => A θ * B θ)) := by
    simp only [wideForm,bilinear,forms,series_slice n hd,integralW,dilate,A,B]
  rw [he]
  apply (dilated_bound P hw hd hc).trans
  apply mul_le_mul_of_nonneg_left _ (dilationCost_nonneg _ _)
  apply (series_cauchy _ _ _).trans
  have h := hf.along_energy hd
  apply (mul_le_mul (Real.sqrt_le_sqrt h) (Real.sqrt_le_sqrt (hg.along_energy hd))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  rw [← sq,Real.sq_sqrt ((energy_nonneg _ _).trans h)]

end B22V2
end
end UnitWideForm

/- Source unit LargeArcBlock.lean -/
section UnitLargeArcBlock
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

def spanR (N q : ℕ) := 2*Real.pi*(H N:ℝ)/q
lemma spanR_nonneg (N q : ℕ) : 0 ≤ spanR N q := by unfold spanR; positivity

end B22V2
end
end UnitLargeArcBlock

/- Source unit ResidueInput.lean -/
section UnitResidueInput
noncomputable section
namespace B22V2
open Finset B22Finite MeasureTheory
open scoped Classical

def maskL {q : ℕ} (a : ℕ → ℂ) (v : ZMod q) (j : ℕ) :=
  if (j:ZMod q) = v then a j else 0

def maskR {q : ℕ} [NeZero q] (b : ℕ → ℂ) (v c : ZMod q) (j : ℕ) :=
  b j * ZMod.stdAddChar (v*(j:ZMod q)*c)

lemma square_piece {F : ℝ → ℂ} {V : ℝ} (hv : 0 < V) (hf : Continuous F) :
    MemLp (fun t => ‖F t‖) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (-V) V)) := by
  rw [show ENNReal.ofReal 2 = 2 by norm_num]
  apply (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).mpr
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self hv.le)).mp
    ((hf.norm.pow 2).intervalIntegrable _ _)

lemma cauchy_piece {F G : ℝ → ℂ} {V : ℝ} (hv : 0 < V) (hf : Continuous F) (hg : Continuous G) :
    (∫ t in -V..V, ‖F t * G t‖) ≤
      Real.sqrt (∫ t in -V..V, ‖F t‖^2) * Real.sqrt (∫ t in -V..V, ‖G t‖^2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (square_piece hv hf) (square_piece hv hg)
  simpa only [norm_mul,intervalIntegral.integral_of_le (neg_le_self hv.le),
    Real.sqrt_eq_rpow,Real.rpow_two] using h

end B22V2
end
end UnitResidueInput

/- Source unit ArcScales.lean -/
section UnitArcScales
noncomputable section
namespace B22V2
open Finset Real Filter
open scoped Classical

def longStart (N D : ℕ) := (N:ℝ)^(2/3:ℝ) / logs N ^ D
lemma longStart_pos {N : ℕ} (hn : 1 ≤ N) (D : ℕ) : 0 < longStart N D := by
  have hl := logs_pos N
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  unfold longStart; positivity

structure ScaleGood (N : ℕ) : Prop where
  big : 24 ≤ N
  huge : 100000000 ≤ logs N
  top : 2*Real.pi*(H N:ℝ) ≤ (N:ℝ)^(1/3:ℝ) * logs N ^ 3
  gap : logs N^5 ≤ (N:ℝ)^(2/15:ℝ)

theorem eventual_scale : ∀ᶠ N : ℕ in atTop, ScaleGood N := by
  filter_upwards [eventually_ge_atTop 24,logs_tendsto.eventually (eventually_ge_atTop 100000000),
    logs_tendsto.eventually (eventually_ge_atTop (2*Real.pi*256*(2/Real.log 2)^2)),
    logs_lt_power (show (0:ℝ)<2/15 by norm_num) 5] with N hN hl hc hg
  refine ⟨hN,hl,?_,hg⟩
  have hL := logs_pos N
  refine (mul_le_mul_of_nonneg_left (height_bound (by omega : 1 ≤ N))
    (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  refine le_trans (b := (2*Real.pi*256*(2/Real.log 2)^2) *
    ((N:ℝ)^(1/3:ℝ)*logs N^2)) (le_of_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

lemma spanR_mono (N : ℕ) {l q : ℕ} (hl : 0 < l) (hq : l ≤ q) : spanR N q ≤ spanR N l := by
  have hp : (0:ℝ)<l := by exact_mod_cast hl
  exact div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hq)

lemma ScaleGood.nat1 {N : ℕ} (h : ScaleGood N) : 1 ≤ N := by have := h.big; omega
lemma ScaleGood.real1 {N : ℕ} (h : ScaleGood N) : (1:ℝ) ≤ N := by exact_mod_cast h.nat1
lemma ScaleGood.real0 {N : ℕ} (h : ScaleGood N) : (0:ℝ) < N := zero_lt_one.trans_le h.real1

lemma ScaleGood.den_lt {N p : ℕ} (h : ScaleGood N) (hp : N = 2*p) : B₂ N < p := by
  have hl := h.huge
  have hL := logs_pos N
  have ht : 2 < (N:ℝ)^(2/3:ℝ) :=
    (show (2:ℝ) < logs N^5 by linarith [le_self_pow₀ (logs_ge N) (by decide : 5 ≠ 0)]).trans_le
      (h.gap.trans (Real.rpow_le_rpow_of_exponent_le h.real1 (by norm_num)))
  have hi := mul_lt_mul_of_pos_left ht (Real.rpow_pos_of_pos h.real0 (1/3:ℝ))
  rw [← Real.rpow_add h.real0,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one] at hi
  have hn : (N:ℝ) = 2*p := by exact_mod_cast hp
  have hh := B₂_le N
  exact_mod_cast (show (B₂ N:ℝ) < p by linarith)

lemma ScaleGood.space {N : ℕ} (h : ScaleGood N) :
    (N:ℝ)^(2/3:ℝ) * logs N ^ 5 ≤ (N:ℝ)^(4/5:ℝ) := by
  refine (mul_le_mul_of_nonneg_left h.gap (show 0 ≤ (N:ℝ)^(2/3:ℝ) by positivity)).trans ?_
  rw [← Real.rpow_add h.real0]
  norm_num

def binCap (N i : ℕ) := min (B₂ N) (binEnd i)
def binSpan (N i : ℕ) := 1 + spanR N (2^i)

lemma binCap_le (N i : ℕ) : binCap N i ≤ B₂ N := min_le_left _ _
lemma binSpan_ge (N i : ℕ) : 1 ≤ binSpan N i := le_add_of_nonneg_right (spanR_nonneg _ _)

lemma bin_bound {N i q : ℕ} (hq : q ∈ Icc 1 (B₂ N)) (hi : Nat.log 2 q = i) :
    q ≤ binCap N i ∧ spanR N q ≤ binSpan N i := by
  subst i
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  refine ⟨le_min hq' (bin_upper q).le,?_⟩
  exact (spanR_mono N (by positivity) (Nat.pow_log_le_self _ (by omega))).trans
    (le_add_of_nonneg_left zero_le_one)

lemma cap_pos (i : ℕ) {N : ℕ} (h : ScaleGood N) : 1 ≤ binCap N i := by
  have hq : 1 ≤ B₂ N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow h.real1 (by norm_num))
  exact le_min hq (show 0 < binEnd i by unfold binEnd; positivity)

end B22V2
end
end UnitArcScales

/- Source unit DyadicIntervals.lean -/
section UnitDyadicIntervals
noncomputable section
namespace B22V2
open Finset Filter MeasureTheory
open scoped Classical

lemma dyadic_segment {F : ℝ → ℂ} (hF : Continuous F) {A B C : ℝ}
    (hA : 0 < A) (hB : A ≤ B) (hC : 0 ≤ C) (k : ℕ)
    (hk : B ≤ 2^k*A)
    (hf : ∀ x y : ℝ, A ≤ x → x ≤ y → y ≤ B → y ≤ 2*x → ‖∫ s in x..y, F s‖ ≤ C) :
    ‖∫ s in A..B, F s‖ ≤ k*C := by
  induction k generalizing B with
  | zero =>
    rw [pow_zero,one_mul] at hk
    simp [le_antisymm hB hk]
  | succ k ih =>
    by_cases hb : B ≤ 2^k*A
    · exact (ih hB hb hf).trans (mul_le_mul_of_nonneg_right (by norm_cast; omega) hC)
    have h₁ : A ≤ 2^k*A := le_mul_of_one_le_left hA.le (one_le_pow₀ (by norm_num))
    have h₂ := (not_le.mp hb).le
    have hi := ih h₁ le_rfl (fun x y hx hy hz => hf x y hx hy (hz.trans h₂))
    have hj := hf _ _ h₁ h₂ le_rfl (by rw [pow_succ] at hk; linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable A (2^k*A)) (hF.intervalIntegrable (2^k*A) B)]
    exact (norm_add_le _ _).trans ((add_le_add hi hj).trans (le_of_eq (by push_cast; ring)))

lemma two_tails {F : ℝ → ℂ} (hF : Continuous F) {A B C : ℝ}
    (hA : 0 < A) (hB : A ≤ B) (hC : 0 ≤ C) (k : ℕ)
    (hk : B ≤ 2^k*A)
    (hf : ∀ T x y : ℝ, A ≤ T → T ≤ B → x ≤ y →
      (∀ s ∈ Set.Icc x y, T ≤ |s| ∧ |s| ≤ 2*T) → ‖∫ s in x..y, F s‖ ≤ C) :
    ‖(∫ s in -B..B, F s) - (∫ s in -A..A, F s)‖ ≤ 2*k*C := by
  have h₁ := dyadic_segment hF hA hB hC k hk (fun x y hx hy hz h₂ =>
    hf x x y hx (hy.trans hz) hy (fun s hs => by
      rw [abs_of_pos (hA.trans_le (hx.trans hs.1))]
      exact ⟨hs.1,hs.2.trans h₂⟩))
  have h₂ : Continuous (fun s : ℝ => F (-s)) := hF.comp continuous_neg
  have h₃ := dyadic_segment h₂ hA hB hC k hk (fun x y hx hy hz h₂ => by
    rw [intervalIntegral.integral_comp_neg]
    apply hf x _ _ hx (hy.trans hz) (neg_le_neg hy)
    intro s hs
    rw [abs_of_nonpos (by linarith [hs.2])]
    constructor <;> linarith [hs.1,hs.2])
  rw [intervalIntegral.integral_comp_neg] at h₃
  have he : (∫ s in -B..B, F s) - (∫ s in -A..A, F s) =
      (∫ s in -B..-A, F s) + ∫ s in A..B, F s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (-B) (-A)) (hF.intervalIntegrable (-A) B)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (-A) A) (hF.intervalIntegrable A B)]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₃ h₁).trans (le_of_eq (by ring)))

end B22V2
end
end UnitDyadicIntervals

/- Source unit ArcNesting.lean -/
section UnitArcNesting
noncomputable section
namespace B22V2
open Finset Filter MeasureTheory
open scoped Classical

def centerQ (N J : ℕ) := ⌊logs N ^ J⌋₊
lemma centerQ_le (N J : ℕ) : (centerQ N J:ℝ) ≤ logs N ^ J :=
  Nat.floor_le (pow_nonneg (logs_pos N).le _)

structure NestedCenter (N J T : ℕ) : Prop where
  pos : 1 ≤ N
  wide : WideRegular N
  den : centerQ N J ≤ B₂ N
  size : ∀ q ∈ Icc 1 (centerQ N J), logs N ^ T * q ≤ H N

lemma H_lower (N : ℕ) : B₂ N ≤ H N := by
  have hp := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
  exact le_trans (Nat.le_mul_of_pos_left (B₂ N) (by decide : 0 < 256))
    (Nat.le_mul_of_pos_right _ (pow_pos hp 2))

theorem eventual_nesting (J T : ℕ) : ∀ᶠ N : ℕ in atTop, NestedCenter N J T := by
  filter_upwards [eventual_wide,eventual_scale,logs_lt_power
    (show (0:ℝ)<1/3 by norm_num) (T+J+1)] with N hw h hL
  have hl := logs_pos N
  have hp : logs N^(T+J) ≤ B₂ N := by
    have ht : (N:ℝ)^(1/3:ℝ) < (B₂ N:ℝ)+1 := Nat.lt_floor_add_one _
    rw [pow_succ] at hL
    have he := one_le_pow₀ (logs_ge N) (n := T+J)
    nlinarith [h.huge]
  have hd : (centerQ N J:ℝ) ≤ B₂ N :=
    (centerQ_le N J).trans ((pow_le_pow_right₀ (logs_ge N) (Nat.le_add_left J T)).trans hp)
  refine ⟨h.nat1,hw,by exact_mod_cast hd,?_⟩
  intro q hq
  have hq' := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (centerQ_le N J)
  refine (mul_le_mul_of_nonneg_left hq' (pow_nonneg hl.le T)).trans ?_
  rw [← pow_add]
  exact hp.trans (Nat.cast_le.mpr (H_lower N))

namespace NestedCenter
variable {N J T q : ℕ}

lemma radius (h : NestedCenter N J T) (hq : q ∈ Icc 1 (centerQ N J)) :
    logs N^T/N ≤ width N q := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast (mem_Icc.mp hq).1
  have hn : (0:ℝ)<N := by exact_mod_cast h.pos
  rw [width,div_le_div_iff₀ hn (by positivity), ←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.size q hq) hn.le

lemma included (h : NestedCenter N J T) : centers J T N ⊆ W N := by
  rw [W_arcs]
  intro s hs
  obtain ⟨q,c,hq,hQ,hc,hd,ht⟩ := mem_arcs.mp hs
  exact mem_arcs.mpr ⟨q,c,hq,hQ.trans h.den,hc,hd,ht.trans (h.radius (mem_Icc.mpr ⟨hq,hQ⟩))⟩

lemma separated (h : NestedCenter N J T) :
    SeparatedArcs (centerQ N J) (fun _ => logs N^T/N) (H N/N:ℝ) := by
  have hh := h.wide
  have hl := logs_pos N
  refine ⟨hh.nonneg,?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.den) (by norm_num : (0:ℝ) ≤ 2)) hh.nonneg)
      hh.sep
  · intro q hq
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.size q hq) (Nat.cast_nonneg _)

end NestedCenter
end B22V2
end
end UnitArcNesting

/- Source unit SmallPrincipal.lean -/
section UnitSmallPrincipal
noncomputable section
namespace B22V2
open Finset Filter Topology B22Mob
open scoped Classical

lemma Y_large : ∀ᶠ n : ℕ in atTop, 2 ≤ Y n := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/48)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 2)] with n hn
  apply Nat.le_floor
  rw [Nat.cast_ofNat]
  exact hn

lemma Y_floor {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)^(1/48:ℝ) ≤ 2 * Y n := by
  have h : (1:ℝ) ≤ Y n := by exact_mod_cast Y_pos hn
  have hh : (n:ℝ)^(1/48:ℝ) < (Y n:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

variable {p : ℕ} [hp : Fact p.Prime]

lemma passX_out {x : ℕ} (hy : 2 ≤ Y (target p)) (hx : x ∈ Icc 1 (target p))
    (h : x ∉ badX p) : passX p x := by
  have hd : ¬ p ∣ x := fun hh => h
    (mem_union_right _ (mem_filter.mpr ⟨hx,hh⟩) |> mem_union_left _)
  have hl : low (target p) < x := by
    by_contra! hh
    exact h (mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hx).1,hh⟩)))
  refine ⟨fun he => hd ((ZMod.natCast_eq_zero_iff x p).mp he),hl,?_,?_⟩
  · have hc := hp.out.coprime_iff_not_dvd.mpr hd
    rw [Nat.gcd_comm,target,hc.gcd_mul_right_cancel]
    exact (Nat.gcd_le_left _ (by decide : 0 < 2)).trans hy
  · exact fun _ hb hd' => h (mem_union_right _ (square_mem hx hb hd'))

lemma passPair_out {x y : ℕ} (hy : 2 ≤ Y (target p)) (hx : x ∈ Icc 1 (target p))
    (hz : y ∈ Icc 1 (target p)) (h : (x,y) ∉ badPairs p) : passPair p x y := by
  have h₁ : x ∉ badX p := fun ha => h
    (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨ha,hz⟩)))
  have h₂ : y ∉ badX p := fun ha => h
    (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hx,ha⟩)))
  have h₃ : x.gcd y ≤ Y (target p) := not_lt.mp fun ha => h (mem_union_right _ (common_mem hx hz ha))
  exact ⟨passX_out hy hx h₁,passX_out hy hz h₂,h₃.trans (by nlinarith)⟩

omit hp in
lemma passX_lt {x : ℕ} (hx : x ∈ Icc 1 (target p)) (h : passX p x) :
    x < target p := by
  apply lt_of_le_of_ne (mem_Icc.mp hx).2
  intro h'
  exact h.1 ((ZMod.natCast_eq_zero_iff _ _).mpr (h' ▸ dvd_mul_left _ _))

omit hp in
lemma passPair_lt {x y : ℕ} (hx : x ∈ Icc 1 (target p)) (hy : y ∈ Icc 1 (target p))
    (h : passPair p x y) : x+y < 4*p := by
  have h₁ := passX_lt hx h.1
  have h₂ := passX_lt hy h.2.1
  unfold target at *
  omega

lemma full_contract (p : ℕ) [Fact p.Prime] :
    fullPrincipal p = contract (target p) (fun x y =>
      if x+y < 4*p then principalK p ((x+y)/p) else 0) := by
  rw [fullPrincipal_eq]
  simp only [contract,pairCore,mul_ite_zero]

lemma principal_contract (p : ℕ) [Fact p.Prime] :
    principal p = contract (target p) (fun x y =>
      if passPair p x y then principalK p ((x+y)/p) else 0) :=
  physical_contract _ _

theorem principal_diff (hy : 2 ≤ Y (target p)) :
    ‖principal p - fullPrincipal p‖ ≤ Real.sqrt (badPairs p).card *
    ((target p:ℝ) * logs (target p) ^ 66) * (32 * logs (target p)/(target p:ℝ)) := by
  have hl := logs_pos (target p)
  rw [principal_contract,full_contract,contract_sub]
  apply contract_sparse (by positivity)
  intro x hx y hz
  by_cases h : passPair p x y
  · rw [ite_eq_left h,ite_eq_left (passPair_lt hx hz h),sub_self,norm_zero]
    split <;> positivity
  · have hb : (x,y) ∈ badPairs p := by
      by_contra hn
      exact h (passPair_out hy hx hz hn)
    rw [ite_eq_left hb,ite_eq_right h,zero_sub,norm_neg]
    split
    · exact principalK_bound _
    · rw [norm_zero]; positivity

lemma sqrt_badPairs (p : ℕ) [Fact p.Prime] :
    Real.sqrt (badPairs p).card ≤ 6 * (target p:ℝ) / (target p:ℝ)^(1/96:ℝ) := by
  have hn := target_pos p
  have hx : (0:ℝ) < target p := by exact_mod_cast (show 0 < target p from hn)
  have hy : (0:ℝ) < Y (target p) := by exact_mod_cast (show 0 < Y (target p) from Y_pos hn)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,(badPairs_count p).trans ?_⟩
  rw [div_pow,← Real.rpow_mul_natCast hx.le,
    show (1/96:ℝ)*((2:ℕ):ℝ) = 1/48 by norm_num,div_le_div_iff₀ hy (by positivity)]
  have he := mul_le_mul_of_nonneg_left (Y_floor hn) (sq_nonneg (target p:ℝ))
  nlinarith [mul_nonneg (sq_nonneg (target p:ℝ)) hy.le]

end B22V2
end
end UnitSmallPrincipal

/- Source unit CommonExpansion.lean -/
section UnitCommonExpansion
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

def filteredForm (n : ℕ) (f g : ℕ → ℂ) :=
  ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, if x.gcd y ≤ Y n ^ 2 then f x * g y * kernelW n x y else 0

def removed (Z d : ℕ) := ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * above Z) d

lemma eta_split (Z d : ℕ) :
    eta Z d = (if d = 1 then 1 else 0) - removed Z d := rfl

lemma removed_sum (Z d : ℕ) : removed Z d =
    ∑ j ∈ d.divisors, if Z < d/j then mob j else 0 := by
  rw [removed,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) a * above Z b)]
  refine sum_congr rfl fun j _ => ?_
  change mob j * (if Z < d/j then 1 else 0) = _
  simp only [mul_ite,mul_one,mul_zero]

lemma removed_vanish {Z d : ℕ} (h : d ≤ Z) : removed Z d = 0 := by
  rw [removed_sum]
  exact sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr ((Nat.div_le_self _ _).trans h))

lemma removed_bound (Z d : ℕ) : ‖removed Z d‖ ≤ divCount d := by
  rw [removed_sum]
  apply (norm_sum_le _ _).trans
  have he : divCount d = ∑ _j ∈ d.divisors, (1:ℝ) := by simp [divCount]
  rw [he]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mob_norm _
  · simp

lemma eta_small {Z d : ℕ} (h : d ≤ Z) :
    commonCoeff Z d = if d = 1 then 1 else 0 := by
  change eta Z d = _
  rw [eta_split,removed_vanish h,sub_zero]

theorem filtered_expansion (n : ℕ) (f g : ℕ → ℂ) :
    filteredForm n f g =
    ∑ d ∈ Icc 1 n, eta (Y n ^ 2) d * wideForm n (slice d f) (slice d g) := by
  simp_rw [wideForm_sum]
  rw [swapPair]
  unfold filteredForm
  refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
  have hg := Nat.gcd_pos_of_pos_left y (mem_Icc.mp hx).1
  have hl := (Nat.gcd_le_left y (mem_Icc.mp hx).1).trans (mem_Icc.mp hx).2
  have he := congrArg (fun c : ℂ => c * (f x * g y * kernelW n x y))
    (div_gate x y n (Y n ^ 2) hg hl).symm
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at he
  rw [he]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ x <;> by_cases hd' : d ∣ y <;> simp [slice,hd,hd']

theorem filtered_diff {n : ℕ} (hn : 1 ≤ n) (f g : ℕ → ℂ) :
    wideForm n f g - filteredForm n f g =
    ∑ d ∈ Ioc (Y n ^ 2) n, removed (Y n ^ 2) d * wideForm n (slice d f) (slice d g) := by
  have he : Ioc (Y n ^ 2) n = (Icc 1 n).filter (fun d => Y n ^ 2 < d) := by
    ext d
    simp only [mem_Ioc,mem_filter,mem_Icc]
    omega
  have ht : wideForm n f g = ∑ d ∈ Icc 1 n, (if d = 1 then (1:ℂ) else 0) *
      wideForm n (slice d f) (slice d g) := by
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_Icc,le_refl,hn,and_self,ite_true,slice_one]
  rw [he,sum_filter,filtered_expansion,ht,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [eta_split,sub_mul,sub_sub_cancel]
  split
  · rfl
  · rw [removed_vanish (by omega),zero_mul]

end B22V2
end
end UnitCommonExpansion

/- Source unit CommonTail.lean -/
section UnitCommonTail
noncomputable section
namespace B22V2
open Finset
open scoped Classical

def commonBracket (n : ℕ) := 9*(n:ℝ)/(Y n:ℝ)^2 + 45*H n*(B₂ n:ℝ)
def commonCost (n : ℕ) := commonBracket n * logs n^81

lemma bracket_nonneg (n : ℕ) : 0 ≤ commonBracket n := by unfold commonBracket; positivity
lemma commonCost_nonneg (n : ℕ) : 0 ≤ commonCost n :=
  mul_nonneg (bracket_nonneg _) (pow_nonneg (logs_pos _).le _)

lemma tau64 (d : ℕ) : divCount d * divCount d * tau 16 d ≤ tau 64 d := by
  rw [← tau_two]
  exact (mul_le_mul_of_nonneg_right (tau_pointwise 2 2 d)
    (tau_nonneg _ _)).trans (tau_pointwise 4 16 d)

lemma common_factor {n d : ℕ} (hn : 1 ≤ n) (hd : Y n ^ 2 < d) :
    divCount d * (dilationCost n d * (tau 16 d * ((n:ℝ)/d*logs n^17))) ≤
      tau 64 d / d * (commonBracket n * logs n^17) := by
  have hl := logs_pos n
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hy : 0 < (Y n:ℝ) := by exact_mod_cast (show 0 < Y n from Y_pos hn)
  have ht : (Y n:ℝ)^2 < d := by exact_mod_cast hd
  have hd' := (sq_nonneg _).trans_lt ht
  have hu : 9*(n:ℝ)/d + 45*H n*(B₂ n:ℝ) ≤ commonBracket n := add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ht.le) _

  calc
    _ = (divCount d * divCount d * tau 16 d / d) *
        ((9*(n:ℝ)/d + 45*H n*(B₂ n:ℝ)) * logs n^17) := by
          unfold dilationCost scaleRadius
          field_simp
          ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (tau64 d) hd'.le)
      (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
      (div_nonneg (tau_nonneg _ _) hd'.le)

theorem common_tail {p : ℕ} [Fact p.Prime] (P : 8 ≤ p) (hw : WideRegular (target p))
    {f g : ℕ → ℂ} (hf : Dominated (target p) f) (hg : Dominated (target p) g) :
    ‖wideForm (target p) f g - filteredForm (target p) f g‖ ≤ commonCost (target p) := by
  let n := target p
  have hn := target_pos p
  have hl := logs_pos n
  rw [filtered_diff hn]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ d ∈ Ioc (Y n ^ 2) n, tau 64 d / d * (commonBracket n * logs n^17))
  · refine sum_le_sum fun d hd => ?_
    have hh := (mem_Ioc.mp hd).1
    have hd' : 0 < d := (Nat.zero_le _).trans_lt hh
    rw [norm_mul]
    exact (mul_le_mul (removed_bound _ _) (common_term P hw hd' hf hg)
      (norm_nonneg _) (divCount_nonneg _)).trans (common_factor hn hh)
  · have hs : Ioc (Y n^2) n ⊆ Icc 1 n := by
      intro d hd
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2⟩
    have ht := sum_le_sum_of_subset_of_nonneg (f := fun d => tau 64 d / (d:ℝ)) hs
      (fun _ _ _ => div_nonneg (tau_nonneg _ _) (Nat.cast_nonneg _))
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (ht.trans (tau_harm 64 n))
      (mul_nonneg (bracket_nonneg n) (pow_nonneg hl.le _))).trans
    change _ ≤ commonCost n
    exact le_of_eq (by unfold commonCost; ring)

end B22V2
end
end UnitCommonTail

/- Source unit StarRemoval.lean -/
section UnitStarRemoval
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def starred (p : ℕ) (f : ℕ → ℂ) (x : ℕ) := if passX p x then f x else 0
def lostCost (n : ℕ) : ℝ := 8*(n:ℝ)/(n:ℝ)^(1/96:ℝ)
def starCost (n : ℕ) : ℝ := 6*(n:ℝ)*powError 9 (1/192) n

variable {p n : ℕ} {f g : ℕ → ℂ}

lemma Dominated.starredDom (hf : Dominated (target p) f) :
    Dominated (target p) (starred p f) := by
  intro x hx
  unfold starred
  split
  · exact hf x hx
  · rw [norm_zero]; exact mass_positive _ _

lemma lostCost_nonneg (n : ℕ) : 0 ≤ lostCost n := by unfold lostCost; positivity
lemma starCost_nonneg (n : ℕ) : 0 ≤ starCost n := by
  have h := logs_pos n
  unfold starCost powError
  positivity

def UniformMass (n : ℕ) := ∀ x ∈ Icc 1 n, rawMass n x ≤ (n:ℝ)^(1/192:ℝ)
theorem eventual_uniform : ∀ᶠ n : ℕ in atTop, UniformMass n :=
  mass_subpower (by norm_num : (0:ℝ)<1/192)

lemma lost_algebra (hn : 1 ≤ n) :
    4*(n:ℝ)/Y n * ((n:ℝ)^(1/192:ℝ))^2 ≤ lostCost n := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hy : 0 < (Y n:ℝ) := by exact_mod_cast (show 0 < Y n from Y_pos hn)
  have hu : (n:ℝ)^(1/96:ℝ)*(n:ℝ)^(1/96:ℝ) ≤ 2*Y n := by
    rw [← Real.rpow_add hx,show (1/96:ℝ)+1/96 = 1/48 by norm_num]
    exact Y_floor hn
  rw [← Real.rpow_mul_natCast hx.le,show (1/192:ℝ)*((2:ℕ):ℝ) = 1/96 by norm_num,lostCost]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu hx.le]

lemma lost_energy [Fact p.Prime] (hy : 2 ≤ Y (target p)) (hm : UniformMass (target p))
    (hf : Dominated (target p) f) :
    energy (target p) (f - starred p f) ≤ lostCost (target p) := by
  let n := target p
  apply le_trans _ (lost_algebra (target_pos p))
  apply le_trans _ (mul_le_mul_of_nonneg_right (badX_count p) (sq_nonneg _))
  let t := (Icc 1 n).filter (· ∈ badX p)
  have ht : t ⊆ badX p := fun _ hi => (mem_filter.mp hi).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht)) (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  unfold t
  rw [sum_filter,energy]
  refine sum_le_sum fun x hx => ?_
  by_cases hb : x ∈ badX p
  · rw [ite_eq_left hb,Pi.sub_apply,starred]
    split
    · simp; positivity
    · rw [sub_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hf _ hx).trans (hm _ hx)) _
  · rw [ite_eq_right hb,Pi.sub_apply,starred,ite_eq_left (passX_out hy hx hb)]
    simp

lemma wideForm_sub (n : ℕ) (f f' g g' : ℕ → ℂ) :
    wideForm n f g - wideForm n f' g' =
    wideForm n (f-f') g + wideForm n f' (g-g') := by
  simp only [wideForm_sum,← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma star_algebra (hn : 1 ≤ n) :
    2*(Real.sqrt (lostCost n)*Real.sqrt ((n:ℝ)*logs n^17)) ≤ starCost n := by
  have hl := logs_pos n
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hp := lostCost_nonneg n
  have hu : ((n:ℝ)^(1/192:ℝ))^2 = (n:ℝ)^(1/96:ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le,show (1/192:ℝ)*((2:ℕ):ℝ) = 1/96 by norm_num]
  apply le_of_sq_le_sq _ (starCost_nonneg _)
  rw [mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (by positivity),starCost,powError,mul_pow,
    div_pow,hu,lostCost]
  have ht := logs_ge n
  field_simp
  linarith

theorem star_removal [Fact p.Prime] (hy : 2 ≤ Y (target p))
    (hm : UniformMass (target p)) (hf : Dominated (target p) f) (hg : Dominated (target p) g) :
    ‖wideForm (target p) f g - wideForm (target p) (starred p f) (starred p g)‖ ≤
    starCost (target p) := by
  let n := target p
  have h (u v : ℕ → ℂ) : ‖wideForm n u v‖ ≤ Real.sqrt (energy n u)*Real.sqrt (energy n v) :=
    bilinear_bound Set.inter_subset_left _ _ _
  rw [wideForm_sub]
  apply (norm_add_le _ _).trans
  apply le_trans _ (star_algebra (target_pos p))
  rw [two_mul]
  refine add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_)
  · exact mul_le_mul (Real.sqrt_le_sqrt (lost_energy hy hm hf))
      (Real.sqrt_le_sqrt hg.energy_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [mul_comm]
    exact mul_le_mul (Real.sqrt_le_sqrt (lost_energy hy hm hg))
      (Real.sqrt_le_sqrt hf.starredDom.energy_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end B22V2
end
end UnitStarRemoval

/- Source unit PhaseFold.lean -/
section UnitPhaseFold
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def PhaseOK (z : ℕ → ℂ) := ∀ a, ‖z a‖ ≤ 1
def signal (n : ℕ) (z : ℕ → ℂ) (x : ℕ) :=
  ∑ a ∈ atPos n x, z a.2.1 * bare n a
def discrete (n : ℕ) (f g : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :=
  ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, f x * g y * K x y

lemma signal_dom (n : ℕ) {z : ℕ → ℂ} (hz : PhaseOK z) : Dominated n (signal n z) := by
  intro x _
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun a _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hz _)

lemma phase_norm {m : ℕ} [NeZero m] (k : ZMod m) : ‖ZMod.stdAddChar k‖ = 1 := by
  have h := E_std (q := m) 1 k.val
  simp only [Int.cast_one,one_mul,ZMod.natCast_zmod_val] at h
  rw [← h,E_norm]

lemma left_ok (p : ℕ) (k : ZMod (modulus p)) : PhaseOK (leftPhase p k) :=
  fun _ => (phase_norm _).le
lemma right_ok (p : ℕ) (k : ZMod (modulus p)) : PhaseOK (rightPhase p k) :=
  fun _ => (phase_norm _).le

lemma discrete_signal (n : ℕ) (z w : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :
    discrete n (signal n z) (signal n w) K =
      ∑ a ∈ pool n, ∑ b ∈ pool n,
        z a.2.1 * bare n a * (w b.2.1 * bare n b) * K a.1 b.1 := by
  rw [double_atPos,grid,sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [signal,signal,sum_mul,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun b hb => by rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2]

variable {p : ℕ} {β : Beta p}

def leftInput (p : ℕ) (k : ZMod (modulus p)) := signal (target p) (leftPhase p k)
def rightInput (p : ℕ) (k : ZMod (modulus p)) := signal (target p) (rightPhase p k)

lemma left_dom (p : ℕ) (k : ZMod (modulus p)) : Dominated (target p) (leftInput p k) :=
  signal_dom _ (left_ok p k)
lemma right_dom (p : ℕ) (k : ZMod (modulus p)) : Dominated (target p) (rightInput p k) :=
  signal_dom _ (right_ok p k)

theorem contract_phase (hr : ratioOK p β) (K : ℕ → ℕ → ℂ) :
    contract (target p) K =
      ∑ k, β k * discrete (target p) (leftInput p k) (rightInput p k) K := by
  simp_rw [leftInput,rightInput,discrete_signal]
  rw [B22Finite.swapPair]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [pairCore,hr a ha b hb,sum_mul,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma star_contract (p : ℕ) (f g : ℕ → ℂ) :
    discrete (target p) f g
      (fun x y => if passPair p x y then kernelW (target p) x y else 0) =
    filteredForm (target p) (starred p f) (starred p g) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : passX p x <;> by_cases hy : passX p y <;>
    by_cases hg : x.gcd y ≤ Y (target p)^2 <;> simp [passPair,starred,hx,hy,hg]

theorem restricted_phase (hr : ratioOK p β) :
    restrictedW p = ∑ k, β k * filteredForm (target p)
      (starred p (leftInput p k)) (starred p (rightInput p k)) := by
  rw [restrictedW,contract_phase hr]
  simp_rw [star_contract]

theorem wide_phase (hr : ratioOK p β) :
    wideTotal (target p) = ∑ k, β k * wideForm (target p) (leftInput p k) (rightInput p k) := by
  rw [wide_contract,contract_phase hr]
  simp_rw [wideForm_sum]
  rfl

theorem tone_phase (hr : ratioOK p β) (θ : ℝ) :
    allTone (target p) θ = ∑ k, β k * forms (target p) (leftInput p k) (rightInput p k) θ := by
  rw [allTone_contract,contract_phase hr]
  simp only [forms_sum,offset,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  rfl

theorem integral_phase (hr : ratioOK p β) {s : Set ℝ} (hs : s ⊆ Set.Ioc (0:ℝ) 1) :
    (∫ θ in s, allTone (target p) θ) =
      ∑ k, β k * bilinear s (target p) (leftInput p k) (rightInput p k) := by
  simp_rw [tone_phase hr]
  rw [integral_finsetSum _ (f := fun k θ => β k *
    forms (target p) (leftInput p k) (rightInput p k) θ)
    (fun k _ => in_unit_integrable (continuous_const.mul (forms_cont _ _ _)) hs)]
  simp only [bilinear,integral_const_mul]

lemma beta_norm [Fact p.Prime] : ∃ β : Beta p, ratioOK p β ∧
    (∑ k, ‖β k‖) ≤ 41*logs (target p) := by
  obtain ⟨β,_,h,_,hr,_⟩ := gates p
  refine ⟨β,hr,h.trans ?_⟩
  have hl := logs_mono (B₂_small (target_pos p))
  have he := logs_ge (target p)
  unfold logs at *
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<37)]

end B22V2
end
end UnitPhaseFold

/- Source unit KeptMass.lean -/
section UnitKeptMass
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

/-- Retain the long labels before Fourier separation. -/
def retain (N d : ℕ) (z : ℕ → ℂ) (x : ℕ) :=
  ∑ a ∈ atPos N x,
    if longStart N d ≤ ((a.1/a.2.1:ℕ):ℝ) then z a.2.1 * bare N a else 0

variable {N d x : ℕ} {z : ℕ → ℂ}

lemma retain_dom (hz : PhaseOK z) : Dominated N (retain N d z) := by
  intro x _
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => ?_
  split
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hz _)
  · rw [norm_zero]; exact norm_nonneg _

end B22V2
end
end UnitKeptMass

/- Source unit TwoCuts.lean -/
section UnitTwoCuts
noncomputable section
namespace B22V2
open Finset B22Finite B22Mob
open scoped Classical

abbrev GateFreq (N : ℕ) := ZMod (2*N+1)
def cutCoeff (N l : ℕ) : GateFreq N → ℂ :=
  cyclicCoeff (intervalGate (2*N+1) l (2*N+1))
def cutChar {N : ℕ} (k : GateFreq N) (x : ℕ) : ℂ := ZMod.stdAddChar (k*(x:ZMod (2*N+1)))

lemma cutChar_norm {N : ℕ} (k : GateFreq N) (x : ℕ) : ‖cutChar k x‖ = 1 :=
  phase_norm _

lemma cut_budget {N l : ℕ} (hn : 1 ≤ N) (hl : l ≤ 2*N+1) :
    (∑ k, ‖cutCoeff N l k‖) ≤ 4*logs N := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht : ((2*N+1:ℕ):ℝ) ≤ 3*N := by push_cast; linarith
  have hh := Real.log_le_log (show (0:ℝ)<((2*N+1:ℕ):ℝ) by positivity) ht
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  refine (interval_budget hl le_rfl).trans ?_
  unfold logs
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),Real.log_nonneg hp]

lemma cut_sum {x y N : ℕ} (l : ℕ) (hx : x ≤ N) (hy : y ≤ N) :
    (∑ k, cutCoeff N l k * cutChar k x * cutChar k y) =
      if l ≤ x+y then (1:ℂ) else 0 := by
  have hu : x+y < 2*N+1 := by omega
  rw [cutCoeff]
  simp only [cutChar]
  rw [cyclic_sum,intervalGate,← Nat.cast_add,ZMod.val_natCast_of_lt hu]
  simp only [mem_Ico,hu,and_true]

/-- Both arguments are at most N, so the cyclic sum cannot wrap. -/
lemma product_gate {i m N k : ℕ} (hi : 1 ≤ i) (hm : m ≤ N) (hk : k ≤ N) :
    (∑ r, cutCoeff N N r * cutChar r (k/i) * cutChar r (N-m)) =
      if i*m ≤ k then (1:ℂ) else 0 := by
  rw [cut_sum _ ((Nat.div_le_self _ _).trans hk) (Nat.sub_le _ _)]
  have hu : m ≤ k/i ↔ i*m ≤ k := by rw [Nat.le_div_iff_mul_le hi,Nat.mul_comm]
  exact if_congr (by omega) rfl rfl

/-- Truncated subtraction N-D also handles D>N. The cutoff is strict. -/
lemma rest_gate {m j N : ℕ} (hm : m ≤ N) (hj : j ∈ m.divisors) (i v : ℕ) :
    (∑ r, cutCoeff N (N+1) r * cutChar r (N-D N i) * cutChar r (min j v)) =
      if D N i < j ∧ D N i < v then (1:ℂ) else 0 := by
  have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hj))
    (Nat.dvd_of_mem_divisors hj)).trans hm
  rw [cut_sum _ (Nat.sub_le _ _) ((min_le_left j v).trans h)]
  exact if_congr (by omega) rfl rfl

end B22V2
end
end UnitTwoCuts

/- Source unit SplitPieces.lean -/
section UnitSplitPieces
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

def longTwist {N : ℕ} (s : GateFreq N) (m : ℕ) :=
  ∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors,
    ((mu j * mangoldt v : ℝ) : ℂ) * cutChar s (min j v)

def baseShort (N : ℕ) (z : ℕ → ℂ) (i : ℕ) :=
  if B₁ N < i ∧ i ≤ B₂ N then z i * (short (U N) i:ℂ) else 0
def baseLong (N d m : ℕ) : ℂ :=
  if U N < m ∧ longStart N d ≤ m then 1 else 0

variable {N i m : ℕ}

lemma longTwist_abs (hm : m ≤ N) (s : GateFreq N) :
    ‖longTwist s m‖ ≤ divCount m * logs N := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (rest_mass hm))
  refine sum_le_sum fun j _ => (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  rw [norm_mul,cutChar_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma short_abs (N : ℕ) (hi : 1 ≤ i) : |short (U N) i| ≤ divCount i := by
  rw [← labelsD_sum hi]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold divCount
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (filter_subset (· ≤ U N) i.divisors)))
  simpa only [sum_const,nsmul_eq_mul,mul_one,labelsD] using
    (sum_le_sum (s := labelsD N i) (fun d _ => by rw [abs_neg]; exact mu_le d :
      ∀ d ∈ labelsD N i, |-μ d| ≤ (1:ℝ)))

end B22V2
end
end UnitSplitPieces

/- Source unit PieceRestore.lean -/
section UnitPieceRestore
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

variable {N i m : ℕ}

lemma twist_restore (hm : m ≤ N) (i : ℕ) :
    (∑ s, cutCoeff N (N+1) s * cutChar s (N-D N i) * longTwist s m) =
    (R N i m:ℂ) := by
  simp only [rest_expand,Complex.ofReal_sum,longTwist,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have hr := rest_gate hm hj i v
  refine Eq.trans ?_ (show ((mu j * mangoldt v : ℝ):ℂ) *
      (∑ s, cutCoeff N (N+1) s * cutChar s (N-D N i) * cutChar s (min j v)) = _ from ?_)
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · rw [hr]
    split <;> simp

def plainAtom (N d : ℕ) (z : ℕ → ℂ) (i m : ℕ) (θ : ℝ) : ℂ :=
  if i*m ≤ N then baseShort N z i * baseLong N d m * (R N i m:ℂ) *
    E (((i*m:ℕ):ℝ)*θ) else 0

end B22V2
end
end UnitPieceRestore

/- Source unit KeptSeries.lean -/
section UnitKeptSeries
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

variable {N i m : ℕ}

lemma plain_support (hn : 1 ≤ N) (hm : m ∈ Icc 1 N)
    (d : ℕ) (z : ℕ → ℂ) (θ : ℝ) (h : plainAtom N d z i m θ ≠ 0) :
    m ∈ mRange N ∧ i ∈ aRange N m := by
  have ha : B₁ N < i ∧ i ≤ B₂ N := by
    by_contra h₀
    exact h (by simp [plainAtom,baseShort,h₀])
  have hb : U N < m ∧ longStart N d ≤ m := by
    by_contra h₀
    exact h (by simp [plainAtom,baseLong,h₀])
  have hc : i*m ≤ N := by
    by_contra h₀
    exact h (by simp [plainAtom,h₀])
  rw [mRange,aRange,mem_Ioc,mem_Ioc,le_min_iff,Nat.le_div_iff_mul_le (B₁_pos hn),
    Nat.le_div_iff_mul_le (mem_Icc.mp hm).1]
  exact ⟨⟨hb.1,(Nat.mul_le_mul_left m ha.1.le).trans (by rwa [Nat.mul_comm])⟩,ha.1,ha.2,hc⟩

lemma plain_triangle (hn : 1 ≤ N) (d : ℕ) (z : ℕ → ℂ) (θ : ℝ) :
    (∑ i ∈ Icc 1 N, ∑ m ∈ Icc 1 N, plainAtom N d z i m θ) =
    ∑ m ∈ mRange N, ∑ i ∈ aRange N m, plainAtom N d z i m θ := by
  rw [sum_comm]
  have he : mRange N ⊆ Icc 1 N := fun _ hm => mem_Icc.mpr (mRange_mem hm)
  rw [← sum_subset he]
  · refine sum_congr rfl fun m hm => Eq.symm (sum_subset ?_ ?_)
    · exact fun i hi => mem_Icc.mpr ⟨(aRange_mem hi).1,
        (mem_Ioc.mp hi).2.trans ((min_le_left _ _).trans (B₂_small hn))⟩
    · intro i _ h
      by_contra h₀
      exact h (plain_support hn (he hm) d z θ h₀).2
  · intro m hm h
    refine sum_eq_zero fun i _ => ?_
    by_contra h₀
    exact h (plain_support hn hm d z θ h₀).1

lemma series_labels (N d : ℕ) (z : ℕ → ℂ) (θ : ℝ) :
    series N (retain N d z) θ =
      ∑ a ∈ pool N, (if longStart N d ≤ ((a.1/a.2.1:ℕ):ℝ) then
        z a.2.1 * bare N a else 0) * E ((a.1:ℝ)*θ) := by
  rw [sum_atPos,series]
  refine sum_congr rfl fun x _ => ?_
  rw [retain,sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem series_plain (hn : 1 ≤ N) (d : ℕ) (z : ℕ → ℂ) (θ : ℝ) :
    series N (retain N d z) θ =
      ∑ i ∈ Icc 1 N, ∑ m ∈ Icc 1 N, plainAtom N d z i m θ := by
  rw [series_labels,sum_pool hn,plain_triangle hn]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i hi => ?_
  obtain ⟨hi₁,hi₂⟩ := aRange_mem hi
  have ha : B₁ N < i ∧ i ≤ B₂ N := ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans (min_le_left _ _)⟩
  have hu := (mem_Ioc.mp hm).1
  simp only [plainAtom,baseShort,baseLong,ha,hu,hi₂,bare,Nat.mul_div_cancel_left _ hi₁,
    ite_true,true_and,Complex.ofReal_mul]
  by_cases h : longStart N d ≤ m
  · simp only [h,ite_true,mul_one,← sum_mul,← mul_sum,← Complex.ofReal_sum,labelsD_sum hi₁]
    ring
  · simp [h]

end B22V2
end
end UnitKeptSeries

/- Source unit ProjectionBounds.lean -/
section UnitProjectionBounds
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def sideK (p : ℕ) [Fact p.Prime] (t : ℕ) (u v : ZMod p) :=
  let m := ((p-1:ℕ):ℂ)
  (sheet p t u + sheet p t v)/m - 3 * kernelCoeff p t 1 / m^2
def lineK (p : ℕ) [Fact p.Prime] (t : ℕ) (u v : ZMod p) :=
  if u+v = 0 then kernelCoeff p t 1 / ((p-1:ℕ):ℂ) else 0
def sideTotal (p : ℕ) [Fact p.Prime] := physicalSum p (sideK p)
def lineTotal (p : ℕ) [Fact p.Prime] := physicalSum p (lineK p)

theorem correction_split (p : ℕ) [Fact p.Prime] :
    correction p = sideTotal p + lineTotal p := by
  simp only [correction,sideTotal,lineTotal,physicalSum,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold correctionK sideK lineK
  dsimp only
  ring

def sideCap (n : ℕ) : ℝ :=
  (2 * (widthConst * logs n ^ 2 / (n:ℝ)^(1/3:ℝ))) * (4 / (n:ℝ)) +
  3 * (8 * logs n) * (4 / (n:ℝ)) ^ 2

lemma sideCap_nonneg (n : ℕ) : 0 ≤ sideCap n := by
  have hl := logs_pos n
  have hc := widthConst_pos
  unfold sideCap
  positivity

theorem sideK_le (p : ℕ) [Fact p.Prime] (t : ℕ) (u v : ZMod p) :
    ‖sideK p t u v‖ ≤ sideCap (target p) := by
  let w := widthConst * logs (target p)^2 / (target p:ℝ)^(1/3:ℝ)
  have hu : ‖sheet p t u‖ ≤ w := (sheet_bound _ _).trans (width_bound (target_pos p))
  have hv : ‖sheet p t v‖ ≤ w := (sheet_bound _ _).trans (width_bound (target_pos p))
  have hsum : ‖sheet p t u + sheet p t v‖ ≤ 2*w := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add hu hv)
  unfold sideK
  dsimp only
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_div,Complex.norm_natCast,← mul_one_div]
    exact mul_le_mul hsum (denominator_bound p) (by positivity) ((norm_nonneg _).trans hsum)
  · have hl := logs_pos (target p)
    rw [norm_div,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_natCast,← mul_one_div,
        show 1/((p-1:ℕ):ℝ)^2 = (1/((p-1:ℕ):ℝ))^2 by rw [div_pow,one_pow]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (kernel_bound _) (by norm_num))
      (pow_le_pow_left₀ (by positivity) (denominator_bound p) _) (by positivity) (by positivity)

theorem sideTotal_bound (p : ℕ) [Fact p.Prime] :
    ‖sideTotal p‖ ≤ ((target p:ℝ)*logs (target p)^4)^2 * sideCap (target p) := by
  rw [sideTotal,physical_contract]
  apply (contract_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (joint_mass (target_pos p)) (sideCap_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (joint_nonneg _ _)
  split
  · exact sideK_le _ _ _ _
  · rw [norm_zero]; exact sideCap_nonneg _

def sideRate (n : ℕ) := 8 * widthConst * powError 10 (1/3) n + 384 * powError 9 1 n

def diagonals (n : ℕ) (s : Finset ℕ) :=
  s.biUnion (fun r => (Icc 1 n).image (fun x => (x,r-x)))

lemma diag_mem {n x y : ℕ} {s : Finset ℕ} (h : x+y ∈ s) (hx : x ∈ Icc 1 n) :
    (x,y) ∈ diagonals n s := by
  exact mem_biUnion.mpr ⟨x+y,h,mem_image.mpr ⟨x,hx,by simp⟩⟩

lemma diag_count (n : ℕ) (s : Finset ℕ) :
    (diagonals n s).card ≤ s.card*n := by
  unfold diagonals
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun _ _ => card_image_le)).trans
  simp [Nat.card_Icc]

def residueLines (p : ℕ) := diagonals (target p) (mults (2*target p) p)

lemma lines_count (p : ℕ) [h : Fact p.Prime] : (residueLines p).card ≤ 4 * target p := by
  apply (diag_count _ _).trans
  rw [mult_count _ h.out.pos,show 2*target p = 4*p by unfold target; ring,
    Nat.mul_div_cancel _ h.out.pos]

theorem lineTotal_bound (p : ℕ) [Fact p.Prime] :
    ‖lineTotal p‖ ≤ Real.sqrt (residueLines p).card *
      ((target p:ℝ)*logs (target p)^66) * (32*logs (target p)/(target p:ℝ)) := by
  rw [lineTotal,physical_contract]
  have hl := logs_pos (target p)
  apply contract_sparse (by positivity)
  intro x hx y hy
  by_cases h : passPair p x y
  · rw [ite_eq_left h,lineK]
    by_cases hz : (x:ZMod p)+y = 0
    · have hd : p ∣ x+y := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add,hz])
      have hm : (x,y) ∈ residueLines p := by
        have hx' := mem_Icc.mp hx
        have hy' := mem_Icc.mp hy
        exact diag_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hd⟩) hx
      rw [ite_eq_left hz,ite_eq_left hm]
      exact oneker_div _ _
    · rw [ite_eq_right hz,norm_zero]
      split <;> positivity
  · rw [ite_eq_right h,norm_zero]
    split <;> positivity

end B22V2
end
end UnitProjectionBounds

/- Source unit Restoration.lean -/
section UnitRestoration
noncomputable section
namespace B22V2
open Finset Filter Topology
open scoped Classical

def restorationRate (n : ℕ) := 41*(36*powError 82 (1/24) n +
    45*widthConst*powError 84 (1/3) n + 6*powError 10 (1/192) n)

lemma bracket_rate {n : ℕ} (hn : 1 ≤ n) :
    commonBracket n ≤ 36*(n:ℝ)/(n:ℝ)^(1/24:ℝ) +
        45*widthConst*n*logs n^2/(n:ℝ)^(1/3:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hy : 0 < (Y n:ℝ) := by exact_mod_cast (show 0 < Y n from Y_pos hn)
  unfold commonBracket
  apply add_le_add
  · have ht := pow_le_pow_left₀ (by positivity) (Y_floor hn) 2
    rw [← Real.rpow_mul_natCast hp.le,show (1/48:ℝ)*((2:ℕ):ℝ) = 1/24 by norm_num,
      mul_pow] at ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht hp.le]
  · apply le_trans (b := 45*(n:ℝ)*(B₂ n * (4*((H n:ℝ)/n))))
    · have he : 45*(n:ℝ)*(B₂ n * (4*((H n:ℝ)/n))) = 4*(45*H n*(B₂ n:ℝ)) := by
        field_simp
      rw [he]
      linarith [show 0 ≤ 45*H n*(B₂ n:ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_left (width_bound hn)
      (by positivity : (0:ℝ) ≤ 45*n)).trans_eq (by ring)

lemma restoration_rate {n : ℕ} (hn : 1 ≤ n) :
    41*logs n*(commonCost n + starCost n) ≤ (n:ℝ)*restorationRate n := by
  have hl := logs_pos n
  unfold commonCost
  apply (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (bracket_rate hn) (pow_nonneg hl.le 81)) _) (by positivity)).trans
  unfold starCost restorationRate powError
  exact le_of_eq (by ring)

theorem restoration_bound {p : ℕ} [Fact p.Prime] (P : 8 ≤ p) (hw : WideRegular (target p))
    (hy : 2 ≤ Y (target p)) (hm : UniformMass (target p)) :
    ‖restrictedW p - wideTotal (target p)‖ ≤ (target p:ℝ)*restorationRate (target p) := by
  obtain ⟨β,hr,hb⟩ := beta_norm (p := p)
  rw [restricted_phase hr,wide_phase hr,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (restoration_rate (target_pos p))
  apply le_trans _ (mul_le_mul_of_nonneg_right hb
    (add_nonneg (commonCost_nonneg _) (starCost_nonneg _)))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hf := left_dom p k
  have hg := right_dom p k
  have hc := common_tail P hw hf.starredDom hg.starredDom
  have hs := star_removal hy hm hf hg
  rw [norm_sub_rev] at hc hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc hs)

end B22V2
end
end UnitRestoration

/- Source unit LogSaving.lean -/
section UnitLogSaving
/- Arbitrary fixed logarithmic savings. The threshold is allowed to
depend on the exponent. Each occurrence is uniform over prime targets. -/
noncomputable section
namespace B22V2
open Finset Filter Topology
open scoped Classical

def LogSaving (f : PrimeExpr) : Prop :=
  ∀ m : ℕ, primeBound f (fun n => 1 / logs n ^ m)

def LogDecay (E : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Tendsto (fun n => E n * logs n^m) atTop (𝓝 0)

lemma LogDecay.const_mul {E : ℕ → ℝ} (h : LogDecay E) (C : ℝ) :
    LogDecay (fun n => C * E n) := by
  intro m
  simpa only [mul_zero,mul_assoc] using (h m).const_mul C

lemma LogDecay.add {E F : ℕ → ℝ} (h : LogDecay E) (k : LogDecay F) :
    LogDecay (fun n => E n + F n) := by
  intro m
  simpa only [add_zero,add_mul] using (h m).add (k m)

lemma logDecay_pow (k : ℕ) {a : ℝ} (ha : 0 < a) : LogDecay (powError k a) := by
  intro m
  apply (powError_limit (k+m) ha).congr'
  filter_upwards with n
  rw [powError,powError,pow_add,div_mul_eq_mul_div]

lemma log_extra (C : ℝ) (m : ℕ) :
    Tendsto (fun n => C/logs n^(m+1)*logs n^m) atTop (𝓝 0) := by
  apply (logs_tendsto.const_div_atTop C).congr'
  filter_upwards with n
  have hl := logs_pos n
  rw [pow_succ]
  field_simp

lemma saving_at {m : ℕ} {f : PrimeExpr} {E : ℕ → ℝ}
    (h : primeBound f E) (he : Tendsto (fun n => E n * logs n^m) atTop (𝓝 0)) :
    primeBound f (fun n => 1/logs n^m) := by
  filter_upwards [h,target_tendsto.eventually (he.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))] with p hp he'
  intro hp'
  refine (hp hp').trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (le_div_iff₀ (pow_pos (logs_pos _) _)).mpr he'

lemma saving_of_bound {f : PrimeExpr} {E : ℕ → ℝ}
    (h : primeBound f E) (he : LogDecay E) : LogSaving f :=
  fun m => saving_at h (he m)

namespace LogSaving
variable {f g : PrimeExpr}

theorem neg (h : LogSaving f) : LogSaving (fun p _ => - f p) := by
  simpa only [LogSaving,primeBound,norm_neg] using h

theorem add (h : LogSaving f) (k : LogSaving g) : LogSaving (fun p _ => f p + g p) := by
  intro m
  apply saving_at (E := fun n => 2/logs n^(m+1)) _ (log_extra _ _)
  filter_upwards [h (m+1),k (m+1)] with p hf hg
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  exact (norm_add_le _ _).trans ((add_le_add (hf hp) (hg hp)).trans (le_of_eq (by ring)))

theorem sub (h : LogSaving f) (k : LogSaving g) : LogSaving (fun p _ => f p - g p) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem transfer (h : LogSaving f)
    (he : ∀ p : ℕ, ∀ [Fact p.Prime], 8 ≤ p → f p = g p) : LogSaving g := by
  intro m
  filter_upwards [h m,eventually_ge_atTop 8] with p hf hp
  intro hp'
  let _ : Fact p.Prime := ⟨hp'⟩
  rw [← he p hp]
  exact hf hp'

theorem small (h : LogSaving f) : Sublinear f := by
  apply sublinear_of_bound (h 1)
  simpa only [pow_one] using logs_tendsto.const_div_atTop 1

end LogSaving
end B22V2
end
end UnitLogSaving

/- Source unit LogRemainders.lean -/
section UnitLogRemainders
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

theorem saving_principal_diff : LogSaving (fun p _ => principal p - fullPrincipal p) := by
  apply saving_of_bound (E := fun n => 192*powError 67 (1/96) n)
  · filter_upwards [target_tendsto.eventually Y_large] with p hy
    intro hp
    let _ : Fact p.Prime := ⟨hp⟩
    have hn : 0 < (target p:ℝ) := by exact_mod_cast (show 0 < target p from target_pos _)
    have hl := logs_pos (target p)
    apply (principal_diff hy).trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sqrt_badPairs p) (by positivity))
      (by positivity : 0 ≤ 32 * logs (target p) / (target p:ℝ))).trans
    unfold powError
    exact le_of_eq (by field_simp; ring)
  · exact (logDecay_pow _ (by norm_num : (0:ℝ)<1/96)).const_mul _

theorem saving_side : LogSaving sideTotal := by
  apply saving_of_bound (E := sideRate)
  · filter_upwards with p
    intro hp
    let _ : Fact p.Prime := ⟨hp⟩
    have h : 0 < (target p:ℝ) := by exact_mod_cast (show 0 < target p from target_pos p)
    apply (sideTotal_bound p).trans
    unfold sideRate sideCap powError
    rw [Real.rpow_one]
    exact le_of_eq (by field_simp; ring)
  · exact ((logDecay_pow 10 (by norm_num : (0:ℝ)<1/3)).const_mul (8*widthConst)).add
      ((logDecay_pow 9 zero_lt_one).const_mul 384)

theorem saving_line : LogSaving lineTotal := by
  apply saving_of_bound (E := fun n => 64 * powError 67 (1/2) n)
  · filter_upwards with p
    intro hp
    let _ : Fact p.Prime := ⟨hp⟩
    have h : 0 < (target p:ℝ) := by exact_mod_cast (show 0 < target p from target_pos p)
    have hl := logs_pos (target p)
    have hs : Real.sqrt (residueLines p).card ≤ 2 * Real.sqrt (target p) := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt h.le,show (2:ℝ)^2 = 4 by norm_num]
      exact_mod_cast lines_count p
    apply (lineTotal_bound p).trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (by positivity))
      (by positivity : 0 ≤ 32 * logs (target p) / (target p:ℝ))).trans
    unfold powError
    rw [← Real.sqrt_eq_rpow]
    apply le_of_eq
    field_simp
    ring_nf
    rw [Real.sq_sqrt h.le]
  · exact (logDecay_pow _ (by norm_num : (0:ℝ)<1/2)).const_mul _

theorem saving_correction : LogSaving correction := by
  apply (saving_side.add saving_line).transfer
  exact fun p _ _ => (correction_split p).symm

theorem saving_restoration :
    LogSaving (fun p _ => restrictedW p - wideTotal (target p)) := by
  have h : LogDecay restorationRate :=
    ((((logDecay_pow 82 (by norm_num : (0:ℝ)<1/24)).const_mul 36).add
    ((logDecay_pow 84 (by norm_num : (0:ℝ)<1/3)).const_mul (45*widthConst))).add
    ((logDecay_pow 10 (by norm_num : (0:ℝ)<1/192)).const_mul 6)).const_mul 41
  apply saving_of_bound _ h
  filter_upwards [eventually_ge_atTop 8,target_tendsto.eventually eventual_wide,
    target_tendsto.eventually Y_large,target_tendsto.eventually eventual_uniform] with p P hw hy hm
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  exact restoration_bound P hw hy hm

end B22V2
end
end UnitLogRemainders

/- Source unit QuantitativeV2.lean -/
section UnitQuantitativeV2
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

lemma widthConst_8590 : widthConst ≤ 8590 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 2 / Real.log 2 ≤ 289/100 := by
    rw [div_le_iff₀ hp]
    linarith [Real.log_two_gt_d9]
  unfold widthConst
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem from_projected_rate {m : ℕ} {C : ℝ}
    (h : primeBound projectedValue (fun n => C/logs n^m)) : FrozenQuantGoal m C := by
  change ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p →
    letI : Fact p.Prime := ⟨hp⟩
    Witness p (fun β γ S => S = ∅ ∧
      ‖lastBlock p β γ S‖ ≤ (target p:ℝ)*(C/logs (target p)^m))
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp h
  refine ⟨max p₀ 8,?_⟩
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  apply with_empty (p := p) (by omega)
  intro β γ hβ hγ
  rw [empty_value hβ hγ]
  exact ⟨rfl,hp₀ p (by omega) hp⟩

end B22V2

end
end UnitQuantitativeV2

/- Source unit WindowRate.lean -/
section UnitWindowRate
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

lemma lineBill_log (m : ℕ) : ∀ᶠ p : ℕ in atTop, ∀ _hp : p.Prime,
    lineBill p ≤ (target p:ℝ) * (4*widthConst/logs (target p)^m) := by
  filter_upwards [target_tendsto.eventually
    (logs_lt_power (by norm_num : (0:ℝ)<1/3) (m+19))] with p h
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hl := logs_pos (target p)
  have hw := widthConst_pos
  apply (lineBill_le p).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ widthConst * logs (target p)^2) (by positivity) h)
    (mul_nonneg (by norm_num) (lineEnergy_nonneg (target p)))).trans
  unfold lineEnergy
  exact le_of_eq (by rw [pow_add]; field_simp)

lemma endBill_log (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    endBill n ≤ (n:ℝ) * ((16/Real.pi)/logs n ^ m) := by
  filter_upwards [endBill_le,logs_lt_power (by norm_num : (0:ℝ)<1/30) m,
    eventually_ge_atTop 1] with n he hg hn
  have hl := logs_pos n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hg) hn'.le)
  have hu : (n:ℝ)^(8/5:ℝ)*(n:ℝ)^(1/60:ℝ)*(n:ℝ)^(1/60:ℝ)*
      (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/30:ℝ) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_add hn',
      show (8/5:ℝ)+1/60+1/60+1/3+1/30 = 2 by norm_num,Real.rpow_two]
  unfold endCost
  apply le_of_eq
  field_simp
  linear_combination 16 * hu

end B22V2

end
end UnitWindowRate

/- Source unit TurnGate.lean -/
section UnitTurnGate
/- Fourier expansion of the sharp near interval including its origin.
The origin here carries only the wide-arc kernel. -/
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

variable {n G : ℕ}

def turnIndex (k : GateFreq n) : ℤ :=
  if k.val ≤ n then (k.val:ℤ) else (k.val:ℤ) - (2*n+1:ℕ)
def turnSize (k : GateFreq n) : ℕ := min k.val (2*n+1-k.val)
def turn (k : GateFreq n) : ℝ := (turnIndex k:ℝ) / ((2*n+1:ℕ):ℝ)

lemma turn_size (k : GateFreq n) : (turnIndex k).natAbs = turnSize k := by
  have h := k.val_lt
  unfold turnIndex turnSize
  split <;> omega

lemma turn_size_le (k : GateFreq n) : turnSize k ≤ n := by unfold turnSize; omega

lemma turn_abs (k : GateFreq n) :
    |turn k| = (turnSize k:ℝ) / ((2*n+1:ℕ):ℝ) := by
  rw [turn,abs_div,Nat.abs_cast,← turn_size,Nat.cast_natAbs,Int.cast_abs]

lemma turn_cast (k : GateFreq n) : (turnIndex k : ZMod (2*n+1)) = k := by
  unfold turnIndex
  split <;> simp only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_zmod_val,ZMod.natCast_self,
    sub_zero]

lemma turn_inj : Function.Injective (turnIndex (n := n)) := by
  intro k l h
  rw [← turn_cast k,h,turn_cast]

lemma turn_char (k : GateFreq n) (x : ℕ) :
    E ((x:ℝ)*turn k) = ZMod.stdAddChar (k*(x:ZMod (2*n+1))) := by
  rw [turn,show (x:ℝ)*((turnIndex k:ℝ)/((2*n+1:ℕ):ℝ)) =
    (turnIndex k:ℝ)*((x:ℝ)/((2*n+1:ℕ):ℝ)) by ring,E_std,turn_cast]

def swingCoeff (G : ℕ) (k : GateFreq n) :=
  cyclicCoeff (intervalGate (2*n+1) (n-G) (n+G+1)) k * E ((n:ℝ)*turn k)

lemma swing_norm (G : ℕ) (k : GateFreq n) :
    ‖swingCoeff G k‖ = ‖cyclicCoeff (intervalGate (2*n+1) (n-G) (n+G+1)) k‖ := by
  rw [swingCoeff,norm_mul,E_norm,mul_one]

lemma swing_budget (hn : 1 ≤ n) (hg : G ≤ n) :
    (∑ k : GateFreq n, ‖swingCoeff G k‖) ≤ 4*logs n := by
  simp only [swing_norm]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : ((2*n+1:ℕ):ℝ) ≤ 3*n := by push_cast; linarith
  have hh := Real.log_le_log (show (0:ℝ)<((2*n+1:ℕ):ℝ) by positivity) ht
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  refine (interval_budget (by omega : n-G ≤ n+G+1) (by omega : n+G+1 ≤ 2*n+1)).trans ?_
  unfold logs
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),Real.log_nonneg hp]

lemma swing_low (hG : 1 ≤ G) (hg : G ≤ n) (k : GateFreq n) :
    ‖swingCoeff G k‖ ≤ 3*(G:ℝ)/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast hG.trans hg
  rw [swing_norm,coeff_as_geom (by omega : n+G+1 ≤ 2*n+1),norm_div,Complex.norm_natCast]
  refine div_le_div₀ (by positivity) ((norm_sum_le _ _).trans ?_) hn (by push_cast; linarith)
  simp only [norm_pow,phase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast (show n+G+1-(n-G) ≤ 3*G by omega)

lemma swing_high (hg : G ≤ n) (k : GateFreq n) (hk : 1 ≤ turnSize k) :
    ‖swingCoeff G k‖ ≤ 1 / (turnSize k:ℝ) := by
  have ht := coeff_bound (by omega : n-G ≤ n+G+1) (by omega : n+G+1 ≤ 2*n+1)
    k.val (by unfold turnSize at hk; omega) k.val_lt
  rw [ZMod.natCast_zmod_val] at ht
  rw [swing_norm]
  have hp : (0:ℝ) < turnSize k := by exact_mod_cast hk
  refine ht.trans (one_div_le_one_div_of_le hp ?_)
  unfold turnSize
  linarith [Nat.cast_nonneg (α := ℝ) (min k.val (2*n+1-k.val))]

theorem swing_gate {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hg : G ≤ n) :
    (∑ k : GateFreq n, swingCoeff G k * E ((offset n x y:ℝ)*turn k)) =
      if (offset n x y).natAbs ≤ G then 1 else 0 := by
  have he (k : GateFreq n) :
      swingCoeff G k * E ((offset n x y:ℝ)*turn k) =
      cyclicCoeff (intervalGate (2*n+1) (n-G) (n+G+1)) k *
        ZMod.stdAddChar (k*((x+y:ℕ):ZMod (2*n+1))) := by
    rw [swingCoeff,mul_assoc,← E_add,← add_mul,← turn_char]
    simp only [offset,Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,add_sub_cancel]
  simp_rw [he]
  rw [cyclic_recovery,intervalGate,ZMod.val_natCast_of_lt (by omega : x+y < 2*n+1)]
  simp only [mem_Ico]
  exact if_congr (by unfold offset; omega) rfl rfl

end B22V2
end
end UnitTurnGate

/- Source unit TurnCount.lean -/
section UnitTurnCount
noncomputable section
namespace B22V2
open Finset
open scoped Classical

lemma count_integers {α : Type*} (s : Finset α) (f : α → ℤ) (hf : Function.Injective f)
    {a b : ℝ} (hle : a ≤ b) (hs : ∀ i ∈ s, a ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ b) :
    (s.card:ℝ) ≤ b-a+1 := by
  have ht : s.card ≤ (Icc ⌈a⌉ ⌊b⌋).card := by
    exact card_le_card_of_injOn f
      (fun i hi => mem_Icc.mpr ⟨Int.ceil_le.mpr (hs i hi).1,Int.le_floor.mpr (hs i hi).2⟩) hf.injOn
  rw [Int.card_Icc] at ht
  rcases le_total (⌊b⌋+1-⌈a⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h] at ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.cast_zero]
    linarith
  have hr : (s.card:ℤ) ≤ ⌊b⌋+1-⌈a⌉ := by omega
  have he := Int.cast_le (R := ℝ) |>.mpr hr
  push_cast at he
  linarith [Int.floor_le b,Int.le_ceil a]

def turnBand {n : ℕ} (q : ℕ) (k : GateFreq n) :=
  Set.Icc (turn k - width n q) (turn k + width n q)

lemma width_nonneg (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

lemma count_turns {n q : ℕ} (hn : 1 ≤ n) (hq : q ∈ Icc 1 (B₂ n))
    (s : Finset (GateFreq n)) (t : ℝ) :
    (((s.filter (fun k => t ∈ turnBand q k)).card):ℝ) ≤ 7*H n/q := by
  let m : ℝ := ((2*n+1:ℕ):ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le hp
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
  have hH : (q:ℝ) ≤ H n := by exact_mod_cast (mem_Icc.mp hq).2.trans (H_lower n)
  have h₁ : m ≤ 3*n := by unfold m; push_cast; linarith
  have h₂ : m * width n q ≤ 3*H n/q := by
    refine (mul_le_mul_of_nonneg_right h₁ (width_nonneg _ _)).trans ?_
    rw [width]
    exact le_of_eq (by field_simp)
  have h₃ : (1:ℝ) ≤ H n/q := (one_le_div hq').mpr hH
  refine (count_integers _ turnIndex turn_inj (a := (t - width n q)*m)
    (b := (t + width n q)*m) (mul_le_mul_of_nonneg_right
      (by linarith [width_nonneg n q]) hm.le) ?_).trans ?_
  · intro k hk
    obtain ⟨h₁',h₂'⟩ := (mem_filter.mp hk).2
    rw [← le_div_iff₀ hm,← div_le_iff₀ hm]
    change t - width n q ≤ turn k ∧ turn k ≤ t + width n q
    constructor <;> linarith
  · rw [mul_div_assoc] at h₂ ⊢
    linarith

end B22V2
end
end UnitTurnCount

/- Source unit TurnArc.lean -/
section UnitTurnArc
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def numeratorWave (F : ℝ → ℂ) (q : ℕ) (t : ℝ) := ∑ c ∈ reduced q, F (t + (c:ℝ)/q)
def arcCharge (F : ℝ → ℂ) (q : ℕ) (R : ℝ) :=
  ∫ t in -R..R, ‖numeratorWave F q t‖
def movedArc (F : ℝ → ℂ) (n q : ℕ) (δ : ℝ) :=
  ∫ t in δ-width n q..δ+width n q, numeratorWave F q t
def movedWide (F : ℝ → ℂ) (n : ℕ) (δ : ℝ) :=
  ∫ t in unitWide n, F (t+δ)

variable {n q : ℕ} {F : ℝ → ℂ} {R X : ℝ}

lemma numerator_cont (hF : Continuous F) (q : ℕ) : Continuous (numeratorWave F q) :=
  continuous_finsetSum _ fun _ _ => hF.comp (continuous_id'.add continuous_const)

lemma arcCharge_nonneg (F : ℝ → ℂ) (q : ℕ) (hR : 0 ≤ R) : 0 ≤ arcCharge F q R :=
  intervalIntegral.integral_nonneg (neg_le_self hR) fun _ _ => norm_nonneg _

lemma moved_unwrap (hF : ContPeriod F) (hw : WideRegular n) (δ : ℝ) :
    movedWide F n δ = ∑ q ∈ Icc 1 (B₂ n), movedArc F n q δ := by
  have hh : ContPeriod (fun t => F (t+δ)) := by
    refine ⟨hF.cont.comp (continuous_id'.add continuous_const),?_⟩
    intro t
    dsimp only
    rw [add_right_comm,hF.periodic]
  rw [movedWide,unwrap_wide hw hh.cont hh.periodic]
  refine sum_congr rfl fun q _ => ?_
  unfold movedArc numeratorWave
  rw [intervalIntegral.integral_finsetSum
    (f := fun (c : ℕ) t => F (t + (c:ℝ)/q))
    (fun _ _ => (hF.cont.comp (continuous_id'.add continuous_const)).intervalIntegrable _ _)]
  refine sum_congr rfl fun c _ => ?_
  simp_rw [add_right_comm _ ((c:ℝ)/q) δ]
  have ht := intervalIntegral.integral_comp_add_right (a := -width n q) (b := width n q)
    (fun t => F (t+(c:ℝ)/q)) δ
  rw [neg_add_eq_sub,add_comm (width n q)] at ht
  exact ht

lemma moved_charge (k : GateFreq n) (hR : |turn k| + width n q ≤ R) :
    ‖movedArc F n q (turn k)‖ ≤
      ∫ t in Set.Icc (-R) R, (turnBand q k).indicator (fun u => ‖numeratorWave F q u‖) t := by
  have hs : turnBand q k ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith [neg_le_abs (turn k)]) (by linarith [le_abs_self (turn k)])
  have hm : MeasurableSet (turnBand q k) := measurableSet_Icc
  rw [integral_indicator hm,Measure.restrict_restrict hm,Set.inter_eq_left.mpr hs,turnBand,
    integral_Icc_eq_integral_Ioc,movedArc,
    intervalIntegral.integral_of_le (by linarith [width_nonneg n q])]
  exact norm_integral_le_integral_norm _

lemma charge_packing (hF : Continuous F) (hn : 1 ≤ n) (hq : q ∈ Icc 1 (B₂ n))
    (s : Finset (GateFreq n)) (hR : 0 ≤ R) (hs : ∀ k ∈ s, |turn k| + width n q ≤ R) :
    (∑ k ∈ s, ‖movedArc F n q (turn k)‖) ≤ 7*H n/q * arcCharge F q R := by
  have hf : IntegrableOn (fun t => ‖numeratorWave F q t‖) (Set.Icc (-R) R) volume :=
    (numerator_cont hF q).norm.integrableOn_Icc
  have hi (k : GateFreq n) (_ : k ∈ s) :
      IntegrableOn ((turnBand q k).indicator (fun t => ‖numeratorWave F q t‖))
        (Set.Icc (-R) R) volume := hf.indicator measurableSet_Icc
  refine (sum_le_sum fun k hk => moved_charge k (hs k hk)).trans ?_
  rw [← integral_finsetSum _ hi,arcCharge,intervalIntegral.integral_of_le (neg_le_self hR),
    ← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi) (hf.const_mul _) ?_
  intro t
  simp only [Set.indicator,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_turns hn hq s t) (norm_nonneg _)

theorem weighted_charge (hF : Continuous F) (hn : 1 ≤ n) (hq : q ∈ Icc 1 (B₂ n))
    (s : Finset (GateFreq n)) (hR : 0 ≤ R) (hs : ∀ k ∈ s, |turn k| + width n q ≤ R)
    {G : ℕ} (hX : 0 ≤ X) (hg : ∀ k ∈ s, ‖swingCoeff G k‖ ≤ X) :
    (∑ k ∈ s, ‖swingCoeff G k‖ * ‖movedArc F n q (turn k)‖) ≤
      X * (7*H n/q) * arcCharge F q R := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_packing hF hn hq s hR hs) hX)
  rw [mul_sum]
  exact sum_le_sum fun _ hk => mul_le_mul_of_nonneg_right (hg _ hk) (norm_nonneg _)

end B22V2
end
end UnitTurnArc

/- Source unit TurnPacking.lean -/
section UnitTurnPacking
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

variable {n q Q : ℕ} {F : ℝ → ℂ} {R : ℝ}

lemma arcCharge_le (hF : Continuous F) (q : ℕ) (hR : 0 ≤ R) :
    arcCharge F q R ≤ ∑ c ∈ reduced q,
      arcMass (fun t => ‖F t‖) ((c:ℝ)/q) R := by
  let f := fun (c : ℕ) t => ‖F (t + (c:ℝ)/q)‖
  have hc (c : ℕ) : Continuous (f c) := (hF.comp (continuous_id'.add continuous_const)).norm
  have hs : Continuous (fun t => ∑ c ∈ reduced q, f c t) :=
    continuous_finsetSum _ fun _ _ => hc _
  refine (intervalIntegral.integral_mono_on (neg_le_self hR)
    ((numerator_cont hF q).norm.intervalIntegrable _ _) (hs.intervalIntegrable _ _)
      (fun _ _ => norm_sum_le _ _)).trans ?_
  rw [intervalIntegral.integral_finsetSum (fun c _ => (hc c).intervalIntegrable _ _)]
  refine le_of_eq (sum_congr rfl fun c _ => ?_)
  rw [arcMass]
  have he := intervalIntegral.integral_comp_add_right (a := -R) (b := R)
    (fun x => ‖F x‖) ((c:ℝ)/q)
  rw [neg_add_eq_sub,add_comm R] at he
  exact he

lemma charge_sum (hF : ContPeriod F) (hR : 0 ≤ R) {s : Finset ℕ} (hs : s ⊆ Icc 1 Q) :
    (∑ q ∈ s, arcCharge F q R) ≤
      (3+15*(R*Q)*Q) * unitMass (fun t => ‖F t‖) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => arcCharge_nonneg _ _ hR)) ?_
  refine le_trans ?_ (hF.norm.pack Q (show 0 ≤ R*Q by positivity))
  refine sum_le_sum fun q hq => (arcCharge_le hF.cont q hR).trans ?_
  have hp : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
  have hh : R ≤ R*Q/q :=
    (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hq).2) hR)
  exact sum_le_sum fun _ _ => hF.norm.arc_mono _ hR hh

def turnPrice (F : ℝ → ℂ) (G n : ℕ) (D : Finset (GateFreq n)) (P : Finset ℕ) :=
  ∑ q ∈ P, ∑ k ∈ D, ‖swingCoeff G k‖ * ‖movedArc F n q (turn k)‖

lemma turnPrice_nonneg (F : ℝ → ℂ) (G n : ℕ) (D : Finset (GateFreq n)) (P : Finset ℕ) :
    0 ≤ turnPrice F G n D P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem price_packing (hF : ContPeriod F) (hn : 1 ≤ n)
    {G : ℕ} {D : Finset (GateFreq n)} {P : Finset ℕ} {X Y : ℝ}
    (hP : P ⊆ Icc 1 (B₂ n)) (hQ : P ⊆ Icc 1 Q) (hR : 0 ≤ R)
    (hs : ∀ q ∈ P, ∀ k ∈ D, |turn k| + width n q ≤ R)
    (hX : 0 ≤ X) (hg : ∀ k ∈ D, ‖swingCoeff G k‖ ≤ X)
    (hY : 0 ≤ Y) (hy : ∀ q ∈ P, X*(7*H n/q) ≤ Y) :
    turnPrice F G n D P ≤ Y * (3+15*(R*Q)*Q) * unitMass (fun t => ‖F t‖) := by
  rw [mul_assoc Y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_sum hF hR hQ) hY)
  rw [mul_sum]
  exact sum_le_sum fun q hq => (weighted_charge hF.cont hn (hP hq) D hR (hs q hq) hX hg).trans
    (mul_le_mul_of_nonneg_right (hy q hq) (arcCharge_nonneg _ _ hR))

end B22V2
end
end UnitTurnPacking

/- Source unit HighTurns.lean -/
section UnitHighTurns
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def lowTurns (n B : ℕ) :=
  univ.filter (fun k : GateFreq n => (turnSize k:ℝ) ≤ H n*logs n^B)
def highTurns (n B : ℕ) :=
  univ.filter (fun k : GateFreq n => ¬ (turnSize k:ℝ) ≤ H n*logs n^B)

lemma width_basic {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : width n q ≤ (H n:ℝ)/n := by
  rw [width,← div_div]
  exact div_le_div_of_nonneg_right (div_le_self (by positivity)
    (by exact_mod_cast hq : (1:ℝ) ≤ q)) (Nat.cast_nonneg _)

lemma turn_bound {n : ℕ} (hn : 1 ≤ n) (k : GateFreq n) : |turn k| ≤ (turnSize k:ℝ)/n := by
  rw [turn_abs]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])

lemma bin_both {i a : ℕ} (ha : 1 ≤ a) (hi : Nat.log 2 a = i) :
    (2:ℝ)^i ≤ a ∧ (a:ℝ) ≤ 2*(2:ℝ)^i := by
  subst i
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (show 0 < a from ha).ne'
  · have hh := (bin_upper a).le
    rw [binEnd,pow_succ,mul_comm] at hh
    exact_mod_cast hh

lemma binCap_twice (n i : ℕ) : (binCap n i:ℝ) ≤ 2*(2:ℝ)^i := by
  exact_mod_cast (min_le_right (B₂ n) (binEnd i)).trans
    (show binEnd i ≤ 2*2^i by rw [binEnd,pow_succ,mul_comm])

lemma high_price {A I P Q N L : ℝ} (hA : 0 ≤ A) (hI : 0 < I) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hN : 0 < N) (hL : 0 < L)
    (hi : A*L ≤ 2*I) (hp : Q ≤ 2*P) (ha : A*Q/N ≤ 1/L) :
    1/I * (7*A/P) * (3 + 15*(4*I/N * Q)*Q) ≤ 1000/L := by
  have hp' : 0 < P := by linarith
  have hu : Q/P ≤ 2 := (div_le_iff₀ hp').mpr hp
  have he : A/I ≤ 2/L := (div_le_div_iff₀ hI hL).mpr hi
  have ht : A*Q/N * (Q/P) ≤ 1/L * 2 := mul_le_mul ha hu (by positivity) (by positivity)
  calc
    _ = 21*(A/I/P) + 420*(A*Q/N * (Q/P)) := by field_simp; ring
    _ ≤ 21*(2/L) + 420*(1/L * 2) := add_le_add (mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hP).trans he)

        (by norm_num)) (mul_le_mul_of_nonneg_left ht (by norm_num))
    _ ≤ _ := by field_simp; norm_num

lemma height_decay (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, (H n:ℝ)*B₂ n/n ≤ 1/logs n^B := by
  filter_upwards [eventual_scale,logs_lt_power (show (0:ℝ)<1/3 by norm_num) (3+B)] with n h he
  have hp := h.real0
  have hl := logs_pos n
  have hh : (H n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) * logs n ^ 3 :=
    (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*Real.pi)).trans h.top
  rw [div_le_div_iff₀ hp (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hh (B₂_le n) (by positivity)
    (by positivity)) (by positivity)).trans ?_
  rw [mul_right_comm _ (logs n^3),mul_assoc,← pow_add]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  norm_num

end B22V2
end
end UnitHighTurns

end B22V3Proof
