import Conjectures.Goldbach.Anon03Single.AsSpot

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
namespace DeltaShift

lemma hm_chars {ι τ : Type} [Fintype τ] [Nonempty τ]
    {S U : Finset ι} {T : Finset τ} {w : ι → ℝ}
    {c : ι → ℂ} {e : τ → ι → ℂ} {A : τ → ℂ} {L δ η : ℝ}
    (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsub : S ⊆ U) (hw : ∀ i ∈ U, 0 ≤ w i) (hws : ∑ i ∈ S, w i = 1)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ 4 * w i) (hA : ∀ t, A t = ∑ i ∈ S, c i * e t i)
    (h4 : ∀ t, ‖A t‖ ≤ 4) (hbad : ∀ t ∈ T, δ ≤ ‖A t‖ ^ 2)
    (hg : ∀ t ∈ T, ∀ u ∈ T,
      ‖∑ i ∈ U, (w i : ℂ) * (e t i * conj (e u i))‖ ≤ (if t = u then 16 * L else 0) + 8 * η) :
    ((T.card : ℝ) * δ) ^ 2 ≤ 256 * T.card * (16 * L + T.card * 8 * η) := by
  let j : τ → ℝ := fun x => ((Fintype.equivFin τ x).val : ℝ)
  have hj : Function.Injective j := by
    intro a b he
    exact (Fintype.equivFin τ).injective (Fin.ext (Nat.cast_injective he))
  have hl := Function.leftInverse_invFun hj
  have h := ASingle.MA.spot_hm (T := T.image j) (A := fun x => A (Function.invFun j x))
    (e := fun x => e (Function.invFun j x)) hL hδ hη hsub hw hws hc
    (fun x => hA _) (fun x => h4 _) ?_ ?_
  · rwa [card_image_of_injective _ hj] at h
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    rw [hl t]
    exact hbad t ht
  · intro x hx y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    simp only [hl t, hl u, hj.eq_iff]
    exact hg t ht u hu

theorem ratio_char {Q : ℕ} (χ ψ : DirichletCharacter ℂ Q) (a : ZMod Q) :
    (χ / ψ) a = χ a * conj (ψ a) := by
  rw [div_eq_mul_inv, MulChar.mul_apply]
  by_cases hu : IsUnit a
  · have hn : ‖ψ a‖ = 1 := ψ.unit_norm_eq_one hu.unit
    have hnz : ψ a ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    congr 1
    rw [← Complex.inv_eq_conj hn]
    apply mul_right_cancel₀ hnz
    rw [inv_mul_cancel₀ hnz, ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
  · rw [MulChar.map_nonunit χ hu, zero_mul, zero_mul]

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
/- SPDX-License-Identifier: Apache-2.0
The product over tuples follows AsSpotKernel by Goldbach-Proofs contributors.
The frequency and the Dirichlet character vary simultaneously. -/
namespace DeltaShift
open Complex
variable {k Q : ℕ}

def wave (t : ℝ) (x : Fin k → ℕ) : ℂ :=
  ((∏ i, x i : ℕ) : ℂ) ^ ((t:ℂ) * I)

def test (χ : DirichletCharacter ℂ Q) (t : ℝ) (x : Fin k → ℕ) : ℂ :=
  χ ((∏ i, x i : ℕ) : ZMod Q) * wave t x

private theorem wave_sub (t u : ℝ) (x : Fin k → ℕ) (hx : 0 < ∏ i, x i) :
    wave t x * conj (wave u x) = wave (t-u) x := by
  have hpos : ((∏ i, x i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hconj : conj (((∏ i, x i : ℕ) : ℂ)^((u:ℂ)*I)) =
      ((∏ i, x i : ℕ) : ℂ)^(-((u:ℂ)*I)) := by
    have he := Complex.cpow_conj ((∏ i, x i : ℕ) : ℂ) ((u:ℂ)*I)
      (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
    simpa using he.symm
  unfold wave
  rw [hconj, ← Complex.cpow_add _ _ hpos, Complex.ofReal_sub, sub_mul, sub_eq_add_neg]

private def F (χ : DirichletCharacter ℂ Q) (v : ℝ) (n : ℕ) : ℂ :=
  χ (n:ZMod Q) * (n:ℂ)^((v:ℂ)*I) / (n:ℂ)

private theorem F_prod (χ : DirichletCharacter ℂ Q) (v : ℝ)
    (x : Fin k → ℕ) (T : Finset (Fin k)) :
    F χ v (∏ i ∈ T, x i) = ∏ i ∈ T, F χ v (x i) := by
  induction T using Finset.induction_on with
  | empty => simp [F]
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih]
    unfold F
    rw [Nat.cast_mul, map_mul, Nat.cast_mul, ← Complex.ofReal_natCast (x i),
      ← Complex.ofReal_natCast (∏ j ∈ T, x j),
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

theorem test_bound (χ : DirichletCharacter ℂ Q) (v : ℝ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, 0 < p) :
    ‖∑ p ∈ S, χ (p:ZMod Q) * (p:ℂ)^((v:ℂ)*I) / (p:ℂ)‖ ≤ ∑ p ∈ S, (1:ℝ)/p := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (hs p hp)]
  simpa using div_le_div_of_nonneg_right (χ.norm_le_one (p:ZMod Q))
    (Nat.cast_nonneg (α := ℝ) p)

private theorem ratio_eq (V : Fin k → ℝ) (J : Fin k → Finset ℕ)
    (hJ : ∀ i, ∀ n ∈ J i, 0 < n) (χ ψ : DirichletCharacter ℂ Q) (t u : ℝ) :
    ∑ x ∈ Fintype.piFinset J, (((1 / ((∏ i, x i : ℕ) : ℝ)) / (∏ i, V i) : ℝ) : ℂ) *
      (test χ t x * conj (test ψ u x)) =
      (∏ i, ∑ p ∈ J i, F (χ / ψ) (t-u) p) / ((∏ i, V i : ℝ) : ℂ) := by
  rw [prod_univ_sum J (fun _ p => F (χ / ψ) (t-u) p), sum_div]
  refine sum_congr rfl fun x hx => ?_
  have hx' : 0 < ∏ i, x i :=
    prod_pos fun i _ => hJ i (x i) (Fintype.mem_piFinset.mp hx i)
  rw [← F_prod]
  unfold test F
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    ratio_char, map_mul, ← mul_mul_mul_comm, wave_sub t u x hx']
  unfold wave
  ring

theorem ratio_gram {V : Fin k → ℝ} {J : Fin k → Finset ℕ} {i : Fin k}
    (hVp : ∀ j, 0 < V j) (hV : ∀ j, j ≠ i → V j = ∑ p ∈ J j, (1:ℝ)/p)
    (hV₀ : (1/8:ℝ) ≤ V i) (hJ : ∀ j, ∀ n ∈ J j, 0 < n)
    {χ ψ : DirichletCharacter ℂ Q} {t u B : ℝ}
    (hB : ‖∑ p ∈ J i, (χ / ψ) (p:ZMod Q) * (p:ℂ)^(((t-u:ℝ):ℂ)*I) / (p:ℂ)‖ ≤ B) :
    ‖∑ x ∈ Fintype.piFinset J, (((1 / ((∏ j, x j : ℕ) : ℝ)) / (∏ j, V j) : ℝ) : ℂ) *
      (test χ t x * conj (test ψ u x))‖ ≤ 8 * B := by
  have hVprod : 0 < ∏ j, V j := prod_pos fun j _ => hVp j
  have hB' : 0 ≤ B := (norm_nonneg _).trans hB
  rw [ratio_eq V J hJ, norm_div, Complex.norm_real, Real.norm_of_nonneg hVprod.le,
    div_le_iff₀ hVprod, norm_prod, ← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ V (mem_univ i)]
  have herase : (∏ j ∈ univ.erase i, ‖∑ p ∈ J j, F (χ / ψ) (t-u) p‖) ≤
      ∏ j ∈ univ.erase i, V j := by
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    rw [hV j (mem_erase.mp hj).1]
    exact test_bound _ _ _ (hJ j)
  rw [mul_left_comm (8*B)]
  refine mul_le_mul herase ?_ (norm_nonneg _) (prod_nonneg fun j _ => (hVp j).le)
  refine hB.trans ?_
  nlinarith

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
/- SPDX-License-Identifier: Apache-2.0
The dyadic decomposition below follows AsSpotPrime by Goldbach-Proofs contributors.
Here the character is nonprincipal and its modulus can grow quadratically. -/
open private ASingle.MA.dyadic_sum from Conjectures.Goldbach.Anon03Single.AsSpotPrime
open private ASingle.MA.prime_mass from Conjectures.Goldbach.Anon03Single.AsSpotPrime
open private ASingle.MA.dyadic_count from Conjectures.Goldbach.Anon03Single.AsSpotPrime
open private ASingle.MA.pay from Conjectures.Goldbach.Anon03Single.AsSpotPrime
namespace DeltaShift

lemma char_log {Q H b : ℕ} [NeZero Q] {u : ℝ} (hH : 10 ≤ (H:ℝ))
    (hQ : (Q:ℝ) ≤ (H:ℝ)^2) (hb : b ≤ H) (hu : |u| ≤ (H:ℝ)^3) :
    Real.log (2 * (Q:ℝ) * (2 + |u| + (b:ℝ))) ^ 2 ≤ (6 * Real.log (H:ℝ)) ^ 2 := by
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hn : 1 ≤ 2 * (Q:ℝ) * (2 + |u| + (b:ℝ)) := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) b])
  refine pow_le_pow_left₀ (Real.log_nonneg hn) ?_ 2
  have h3 := le_self_pow₀ (by linarith : (1:ℝ) ≤ H) (by decide : (3:ℕ) ≠ 0)
  have hbh : (b:ℝ) ≤ H := by exact_mod_cast hb
  calc
    _ ≤ Real.log ((H:ℝ)^6) := by
      refine Real.log_le_log (zero_lt_one.trans_le hn) ?_
      calc
        _ ≤ 2 * (H:ℝ)^2 * (5 * (H:ℝ)^3) := by gcongr; linarith
        _ = (H:ℝ)^5 * 10 := by ring
        _ ≤ (H:ℝ)^5 * H := by gcongr
        _ = (H:ℝ)^6 := by ring
    _ = _ := by rw [Real.log_pow]; norm_num

theorem char_prime {ε D : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∃ S : Finset ℕ, (∀ p ∈ S, 0 < p) ∧
      (∀ p : ℕ, p.Prime → Real.exp (L^(ε/8)) < (p:ℝ) → p ≤ H → p ∈ S) ∧
      (∑ p ∈ S, (1:ℝ)/p) ≤ 2 * L ∧
      ∀ (Q : ℕ) [NeZero Q], (Q:ℝ) ≤ (H:ℝ)^2 →
      ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 →
      ∀ u : ℝ, |u| ≤ (H:ℝ)^3 →
      ‖∑ p ∈ S, χ (p:ZMod Q) * (p:ℂ)^((u:ℂ)*Complex.I) / (p:ℂ)‖ ≤ L^(-D) := by
  let J := D+2
  obtain ⟨C,hC,hr⟩ := GoldbachSubexp.grh_twisted_prime_reciprocal_sum
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := GoldbachSubexpMajor.eventually_C_log_pow_le_exp_rpow 2 (4*(J+4)) (ε/8) (by positivity)
  filter_upwards [ht.eventually hg, ht.eventually_ge_atTop 16,
    ht.eventually_ge_atTop (37*C), eventually_ge_atTop 10] with H hbig h16 hc hH
  intro L
  have hL : 16 ≤ L := h16
  have hL1 : 1 ≤ L := by linarith
  have hL0 := zero_lt_one.trans_le hL1
  have hHr : 10 ≤ (H:ℝ) := by exact_mod_cast hH
  let A := ⌊Real.exp (L^(ε/8))⌋₊
  have hpow : L ≤ L^(4*(J+4)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
      (show 1 ≤ 4*(J+4) by unfold J; linarith)
  have ha : L^(4*(J+4)) ≤ (A:ℝ) := by
    change 2 * L^(4*(J+4)) ≤ Real.exp (L^(ε/8)) at hbig
    have hu : Real.exp (L^(ε/8)) < (A:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hA : 16 ≤ A := by exact_mod_cast hL.trans (hpow.trans ha)
  have hAH : A ≤ H := by
    have he : L^(ε/8) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
        (show ε/8 ≤ 1 by linarith)
    exact_mod_cast ((Nat.floor_le (Real.exp_nonneg _)).trans
      (Real.exp_le_exp.mpr he)).trans_eq (Real.exp_log (by linarith : 0 < (H:ℝ)))
  refine ⟨(Ioc A H).filter Nat.Prime,fun _ hp => (mem_filter.mp hp).2.pos,?_,
    ASingle.MA.prime_mass hL1,?_⟩
  · intro p hp hl hh
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (Real.exp_nonneg _)).mpr hl,hh⟩,hp⟩
  intro Q _ hQ χ hχ u hu'
  have hsize : H ≤ 2^(Nat.log 2 H + 1)*A :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H).le.trans
      (Nat.le_mul_of_pos_right _ (by omega))
  refine (ASingle.MA.dyadic_sum (fun p => χ (p:ZMod Q) * (p:ℂ)^((u:ℂ)*Complex.I) / (p:ℂ)) (L^(-J)) ?_
    (Nat.log 2 H + 1) hAH hsize le_rfl).trans ?_
  · intro a b hAa hab hb hbh
    have h16a := hA.trans hAa
    have hlarge := ha.trans (Nat.cast_le.mpr hAa)
    have hrec := hr Q χ a b h16a hab hb u
    rw [ite_eq_right hχ] at hrec
    exact hrec.trans (ASingle.MA.pay hC hL1 hc hlarge (by positivity) (char_log hHr hQ hbh hu'))
  · refine (mul_le_mul_of_nonneg_right (ASingle.MA.dyadic_count (by omega : 1 ≤ H)
      (by linarith : 3 ≤ Real.log (H:ℝ))) (by positivity : 0 ≤ L^(-J))).trans_eq ?_
    change L^2 * L^(-J) = _
    rw [← Real.rpow_two,← Real.rpow_add hL0]
    unfold J
    ring_nf

end DeltaShift
end

/- SPDX-License-Identifier: Apache-2.0
Adapted from AsHybridMean by Goldbach-Proofs contributors. Only characters
with a nonempty exceptional set contribute to the second term. -/
open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace DeltaShift

private theorem small_region (A B : ℝ → ℝ) {T Y δ V W : ℝ} (hT : T ≤ Y)
    (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hA : Continuous A) (hB : Continuous B)
    (hb : ∀ t, 0 ≤ B t)
    (hgood : (volume {t : ℝ | |t| ≤ Y ∧ δ < A t}).toReal ≤ V)
    (hbad : ∀ t, |t| ≤ T → A t * B t ≤ W) :
    (∫ t in Set.Icc (-T) T, A t * B t) ≤
      δ * (∫ t in Set.Icc (-T) T, B t) + V * W := by
  let S := {t : ℝ | |t| ≤ Y ∧ δ < A t}
  have hm : MeasurableSet S :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isOpen_lt continuous_const hA).measurableSet
  have hs : S ⊆ Set.Icc (-Y) Y := fun _ ht => abs_le.mp ht.1
  let g := S.indicator (fun _ => W)
  have hi : IntegrableOn (fun _ => W) S volume :=
    continuous_const.integrableOn_Icc.mono_set hs
  have hg : Integrable g volume := hi.integrable_indicator hm
  have hgn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun t =>
    Set.indicator_nonneg (fun _ _ => hW) t
  have hcost : (∫ t in Set.Icc (-T) T, g t) ≤ V*W := by
    refine (setIntegral_le_integral hg hgn).trans ?_
    unfold g
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hgood hW
  have hd : IntegrableOn (fun t => δ * B t) (Set.Icc (-T) T) volume :=
    (continuous_const.mul hB).integrableOn_Icc
  refine (setIntegral_mono_on (hA.mul hB).integrableOn_Icc
    (hd.add hg.integrableOn) measurableSet_Icc ?_).trans ?_
  · intro t ht
    have ht' := abs_le.mpr ht
    simp only [Pi.add_apply,g]
    by_cases he : δ < A t
    · rw [Set.indicator_of_mem (show t ∈ S from ⟨ht'.trans hT,he⟩)]
      exact (hbad t ht').trans (le_add_of_nonneg_left (mul_nonneg hδ (hb t)))
    · rw [Set.indicator_of_notMem (show t ∉ S from fun h => he h.2),add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt he) (hb t)
  · simp only [Pi.add_apply]
    rw [integral_add hd hg.integrableOn,integral_const_mul]
    exact add_le_add le_rfl hcost


def active {ι : Type*} [Fintype ι] (A : ι → ℝ → ℝ) (Y δ : ℝ) : Finset ι :=
  univ.filter fun i => ∃ t : ℝ, |t| ≤ Y ∧ δ < A i t

theorem mean {ι : Type*} [Fintype ι] (A B : ι → ℝ → ℝ)
    {T Y δ V W φ K X : ℝ} (hT : T ≤ Y) (hφ : 0 < φ)
    (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hb : ∀ i t, 0 ≤ B i t)
    (hgood : ∀ i, (volume {t : ℝ | |t| ≤ Y ∧ δ < A i t}).toReal ≤ V)
    (hbad : ∀ i t, |t| ≤ T → A i t * B i t ≤ W)
    (hls : (∑ i, ∫ t in Set.Icc (-T) T, B i t) ≤ φ * K * T / X) :
    (∫ t in Set.Icc (-T) T, φ⁻¹ * ∑ i, A i t * B i t) ≤
      δ * (K*T/X) + φ⁻¹ * (((active A Y δ).card:ℝ) * ((2*V)*W)) := by
  let E := active A Y δ
  have hV' (i : ι) : (volume {t : ℝ | |t| ≤ Y ∧ δ < A i t}).toReal ≤
      if i ∈ E then V else 0 := by
    split
    · exact hgood i
    · rename_i hi
      have he : {t : ℝ | |t| ≤ Y ∧ δ < A i t} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun t ht => hi ?_
        exact mem_filter.mpr ⟨mem_univ i, t, ht⟩
      rw [he, measure_empty, ENNReal.toReal_zero]
  have hi : (∫ t in Set.Icc (-T) T, ∑ i, A i t * B i t) ≤
      δ * (φ * K * T / X) + (E.card:ℝ)*((2*V)*W) := by
    rw [integral_finsetSum _ (f := fun i t => A i t * B i t)
      (fun i _ => ((hA i).mul (hB i)).integrableOn_Icc)]
    refine (sum_le_sum (fun i _ => small_region (A i) (B i) hT hδ hW
      (hA i) (hB i) (hb i) (hV' i) (hbad i))).trans ?_
    rw [sum_add_distrib,← mul_sum, ← sum_mul, ← sum_filter,
      show univ.filter (fun i => i ∈ E) = E by ext; simp, sum_const, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hls hδ) ?_
    rw [mul_assoc]
    gcongr
    linarith
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ φ⁻¹)).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
/- SPDX-License-Identifier: Apache-2.0
The large-value threshold and choice of the first pool follow AsSpot
by Goldbach-Proofs contributors. Here each character gets its own frequency. -/
open ASingle.MA GoldbachQuasiRh ChowlaMajor
open private ASingle.MA.pay_card from Conjectures.Goldbach.Anon03Single.AsSpot
namespace DeltaShift

theorem char_count {ε D : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (P : PrimePoolData k),
      (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) → (1/8:ℝ) ≤ P.V ⟨0,hk⟩ →
      (∀ i, ∀ p ∈ P.pool i, Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
      ∀ (q Q : ℕ) [NeZero Q], (Q:ℝ) ≤ (H:ℝ)^2 →
      ∀ (j a : ℤ) (ω : ℝ),
        let A := fun (χ : DirichletCharacter ℂ Q) (t : ℝ) =>
          ‖Anorm P (∏ i : Fin k, P.V i) j q a ω Q χ t‖^2
        ((active A ((H:ℝ)^2) (L^(-D))).card:ℝ) ≤ L^(2*D+2) := by
  have hlog : ∀ᶠ H : ℕ in atTop, (8192:ℝ) ≤ Real.log (H:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [char_prime hε hε' (show 1 ≤ 2*D+1 by linarith), hlog, eventually_ge_atTop 2]
    with H hprime hl hH L P hV hV₀ hpool q Q inst hQ j a ω A
  obtain ⟨S, hS, hmem, hsum, hkernel⟩ := hprime
  have hL : 8192 ≤ L := hl
  have hL' : 0 < L := by linarith
  let i : Fin k := ⟨0,hk⟩
  let J := Spot.enlarge P i S
  have hsub : P.pool i ⊆ S := by
    intro p hp
    exact hmem p (P.prime_mem _ _ hp) (hpool _ p hp).1 (hpool _ p hp).2
  have hJ (r : Fin k) : ∀ p ∈ J r, 0 < p := by
    unfold J Spot.enlarge
    split
    · exact hS
    · exact fun p hp => (P.prime_mem r p hp).pos
  have hJv (r) (hr : r ≠ i) : P.V r = ∑ p ∈ J r, (1:ℝ)/p := by
    rw [hV r, show J r = P.pool r from ite_eq_right hr]
  have hJi : J i = S := by simp [J, Spot.enlarge]
  let T := active A ((H:ℝ)^2) (L^(-D))
  have hex (χ) : ∃ t : ℝ, χ ∈ T → |t| ≤ (H:ℝ)^2 ∧ L^(-D) < A χ t := by
    by_cases hχ : χ ∈ T
    · obtain ⟨t,ht⟩ := (mem_filter.mp hχ).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0,fun h => (hχ h).elim⟩
  choose f hf using hex
  let W := fun χ => Anorm P (∏ r : Fin k, P.V r) j q a ω Q χ (f χ)
  have hw (χ) : W χ = ∑ x ∈ Fintype.piFinset P.pool,
      Spot.coeff P q 1 j a ω 1 x * test χ (f χ) x := by
    unfold W
    rw [Spot.expand]
    refine sum_congr rfl fun x _ => ?_
    simp only [Spot.coeff, DirichletCharacter.modOne_eq_one', test, wave, Spot.freq]
    ring
  refine ASingle.MA.pay_card (Nat.cast_nonneg _) hL ?_
  refine hm_chars (A := W) (e := fun χ => test χ (f χ)) (by linarith : 1 ≤ L)
    (by positivity) (by positivity) (Spot.sub hsub) (fun x _ => Spot.mass_nonneg P x)
    (Spot.mass_sum P hV) (fun x _ => Spot.coeff_le P q 1 j a ω 1 x) hw
    (fun χ => Anorm_le_four P hV j q a ω Q χ _) (fun χ hχ => (hf χ hχ).2.le) ?_
  intro χ hχ ψ hψ
  by_cases he : χ = ψ
  · rw [ite_eq_left he]
    refine (ratio_gram (i := i) (J := J) (χ := χ) (ψ := ψ) (t := f χ) (u := f ψ)
      (B := 2*L) P.V_pos hJv hV₀ hJ ?_).trans ?_
    · rw [hJi]
      exact (test_bound _ _ _ hS).trans hsum
    · rw [show 8*(2*L) = 16*L by ring]
      exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right he, zero_add]
    refine ratio_gram (i := i) (J := J) (χ := χ) (ψ := ψ) (t := f χ) (u := f ψ)
      P.V_pos hJv hV₀ hJ ?_
    rw [hJi]
    refine hkernel Q hQ (χ / ψ) (mt div_eq_one.mp he) _ ?_
    have hH' : (2:ℝ) ≤ H := by exact_mod_cast hH
    calc
      |f χ - f ψ| ≤ |f χ| + |f ψ| := abs_sub _ _
      _ ≤ (H:ℝ)^2 + (H:ℝ)^2 := add_le_add (hf χ hχ).1 (hf ψ hψ).1
      _ ≤ (H:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hH' (sq_nonneg (H:ℝ))]

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
namespace DeltaShift

theorem conductor {L A t : ℝ} {Q h H : ℕ} (hH : 2 ≤ H)
    (hL : Real.exp L = H) (hd : 2 * L^A ≤ (H:ℝ))
    (hQ : (Q:ℝ) ≤ L^A * H) (hh : h ≤ H) (hτ : |t| ≤ (H:ℝ)^2) :
    (Q:ℝ) * h * (2+|t|) ≤ Real.exp (5*L) := by
  have hp : (2:ℝ) ≤ H := by exact_mod_cast hH
  have ht2 : 2 + |t| ≤ 2 * (H:ℝ)^2 := by nlinarith
  rw [mul_comm (5:ℝ),Real.exp_mul,hL,show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ L^A * (H:ℝ) * H * (2 * (H:ℝ)^2) :=
      mul_le_mul (mul_le_mul hQ (Nat.cast_le.mpr hh) (by positivity)
        ((Nat.cast_nonneg Q).trans hQ)) ht2 (by positivity)
        (mul_nonneg ((Nat.cast_nonneg Q).trans hQ) (by positivity))
    _ = 2 * L^A * (H:ℝ)^4 := by ring
    _ ≤ (H:ℝ) * (H:ℝ)^4 := by gcongr
    _ = (H:ℝ)^5 := by ring

end DeltaShift
end
