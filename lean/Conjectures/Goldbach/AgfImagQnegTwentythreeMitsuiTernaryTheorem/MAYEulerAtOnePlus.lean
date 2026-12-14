import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealMertens

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardIdealDirichlet

open NumberField Filter Finset MaynardIdealMertens
open scoped nonZeroDivisors Topology

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private theorem linear_count : ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
    ((boundedIdeals K N).card : ℝ) ≤ D * N := by
  have ht := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_order.mp ht).2 (dedekindZeta_residue K + 1) (by dsimp [dedekindZeta_residue]; linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  let A := (boundedIdeals K M).card
  let D := dedekindZeta_residue K + 1 + (A : ℝ)
  have hρ := dedekindZeta_residue_pos K
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  refine ⟨D, by dsimp [D]; positivity, fun N hN => ?_⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  by_cases h : M ≤ N
  · have hc : Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ N} =
        (boundedIdeals K N).card := by
      rw [← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      apply Equiv.subtypeEquivProp
      funext I; apply propext
      simpa only [Nat.cast_le] using (mem_boundedIdeals (K := K) (I := I) (N := N)).symm
    have hx := hM N h
    dsimp only [Function.comp_apply] at hx
    rw [hc] at hx
    apply ((div_lt_iff₀ hn).mp hx).le.trans
    apply mul_le_mul_of_nonneg_right _ hn.le
    dsimp [D]; linarith
  · have hsub : boundedIdeals K N ⊆ boundedIdeals K M := by
      intro I hi; exact (mem_boundedIdeals K).mpr (((mem_boundedIdeals K).mp hi).trans (by omega))
    have hle : ((boundedIdeals K N).card : ℝ) ≤ A := by exact_mod_cast card_le_card hsub
    have hd : (A : ℝ) ≤ D := by dsimp [D]; linarith
    exact hle.trans (hd.trans (le_mul_of_one_le_right (hA.trans hd) (by exact_mod_cast hN)))

theorem bounded_ideals_count_linear : ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
    ((boundedIdeals K N).card : ℝ) ≤ D * N := linear_count K

private theorem inverse_geometric (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    (1 - (2 : ℝ)^(-t))⁻¹ ≤ (2 / Real.log 2) / t := by
  let b := (2 : ℝ)^t
  let r := (2 : ℝ)^(-t)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb : b ≤ 2 := by
    calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht₁
         _ = _ := Real.rpow_one _
  have he : Real.log 2 * t + 1 ≤ b := by
    dsimp [b]; rw [Real.rpow_def_of_pos (by norm_num)]; exact Real.add_one_le_exp _
  have hbr : b*r = 1 := by
    dsimp [b,r]; rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hx : t * Real.log 2 ≤ 2 * (1-r) := by
    nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr.le)]
  apply (le_div_iff₀ ht).mpr
  apply (le_div_iff₀ hlog).mpr
  change (1-r)⁻¹*t*Real.log 2 ≤ 2
  rw [show (1-r)⁻¹*t*Real.log 2 = (t*Real.log 2)/(1-r) by ring]
  exact (div_le_iff₀ (sub_pos.mpr hr)).mpr hx

theorem dirichlet_partial_le : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ A : Finset (Ideal (𝓞 K))⁰, (∑ I ∈ A, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)^(-(1+t))) ≤ C/t := by
  classical
  obtain ⟨D,hD,counts⟩ := linear_count K
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*D*(2/Real.log 2), by positivity, fun t ht ht₁ A => ?_⟩
  let normI := fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K))
  let bin := fun I => Nat.log 2 (normI I)
  let f := fun I => (normI I : ℝ)^(-(1+t))
  let r := (2:ℝ)^(-t)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have block (j : ℕ) : (∑ I ∈ A.filter (fun I => bin I = j), f I) ≤ 2*D*r^j := by
    let S := A.filter (fun I => bin I = j)
    have hB : S ⊆ boundedIdeals K (2^(j+1)) := by
      intro I hI
      have hj := (mem_filter.mp hI).2
      apply (mem_boundedIdeals K).mpr
      change normI I ≤ 2 ^ (j+1)
      rw [← hj]
      exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    have hcnt : (S.card : ℝ) ≤ D * (2 : ℝ)^(j+1) := by
      have hd := counts (2^(j+1)) (Nat.pow_pos (by decide))
      push_cast at hd
      exact le_trans (by exact_mod_cast Finset.card_le_card hB) hd
    calc
      _ ≤ ∑ _I ∈ S, ((2:ℝ)^j)^(-(1+t)) := by
        apply sum_le_sum
        intro I hI
        have hj := (mem_filter.mp hI).2
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        rw [← hj]
        exact_mod_cast Nat.pow_log_le_self 2 (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
      _ = (S.card : ℝ) * ((2:ℝ)^j)^(-(1+t)) := by simp
      _ ≤ (D * (2:ℝ)^(j+1)) * ((2:ℝ)^j)^(-(1+t)) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 2*D*r^j := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), pow_succ,
          ← Real.rpow_natCast (2:ℝ) j]
        calc
          _ = 2*D*((2:ℝ)^(j:ℝ)*(2:ℝ)^((j:ℝ)*(-(1+t)))) := by ring
          _ = _ := by
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
              show (j:ℝ) + j * (-(1+t)) = (-t) * (j:ℝ) by ring, Real.rpow_mul_natCast (by norm_num)]
  change (∑ I ∈ A, f I) ≤ _
  calc
    _ = ∑ j ∈ A.image bin, ∑ I ∈ A.filter (fun I => bin I = j), f I :=
      (Finset.sum_fiberwise_of_maps_to (fun I hi => mem_image_of_mem bin hi) f).symm
    _ ≤ ∑ j ∈ A.image bin, 2*D*r^j := sum_le_sum fun j _ => block j
    _ = 2*D*∑ j ∈ A.image bin, r^j := (mul_sum ..).symm
    _ ≤ 2*D*∑' j : ℕ, r^j := mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hr₀ hr).sum_le_tsum _ (fun j _ => pow_nonneg hr₀ j)) (by positivity)
    _ = 2*D*(1-r)⁻¹ := by rw [tsum_geometric_of_lt_one hr₀ hr]
    _ ≤ 2*D*((2/Real.log 2)/t) := mul_le_mul_of_nonneg_left (inverse_geometric t ht ht₁) (by positivity)
    _ = _ := by ring

end
end MaynardIdealDirichlet

namespace MaynardIdealEuler

open Finset Filter Topology UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

private theorem nonnegative_prod_rpow {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i) (s : ℝ) : (∏ i ∈ T, f i)^s = ∏ i ∈ T, (f i)^s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow (h i)
      (Finset.prod_nonneg fun j _ => h j), ih]

variable {K : Type*} [Field K] [NumberField K]

theorem product_le_uniform_sum_bound (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ J ∈ P, J ≠ ⊥ ∧ J.IsPrime) (s B : ℝ) (hs : 0 < s)
    (H : ∀ A : Finset (Ideal (𝓞 K))⁰,
      ∑ I ∈ A, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)^(-s) ≤ B) :
    ∏ J ∈ P, (1 - (J.absNorm : ℝ)^(-s))⁻¹ ≤ B := by
  classical
  let facts := fun v : ↥P → ℕ => ∑ p : ↥P, Multiset.replicate (v p) p.1
  have hprime (v : ↥P → ℕ) (q : Ideal (𝓞 K)) (hq : q ∈ facts v) : Prime q := by
    obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp hq
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hp
    exact Ideal.prime_of_isPrime (hP p.1 p.property).1 (hP p.1 p.property).2
  let mk (v : ↥P → ℕ) : (Ideal (𝓞 K))⁰ := ⟨(facts v).prod, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun hz => (hprime v 0 (Multiset.prod_eq_zero_iff.mp hz)).ne_zero rfl)⟩
  have count_facts (v : ↥P → ℕ) (q : ↥P) : (facts v).count q.1 = v q := by
    simp [facts, Multiset.count_sum', Multiset.count_replicate]
  have hinj : Function.Injective mk := by
    intro u v huv
    have hprod := congrArg (fun I : (Ideal (𝓞 K))⁰ => normalizedFactors (I : Ideal (𝓞 K))) huv
    change normalizedFactors (facts u).prod = normalizedFactors (facts v).prod at hprod
    rw [normalizedFactors_prod_of_prime (hprime u), normalizedFactors_prod_of_prime (hprime v)] at hprod
    funext q
    rw [← count_facts u q, ← count_facts v q, hprod]
  let r := fun J : ↥P => (J.1.absNorm : ℝ)^(-s)
  have hweight (v : ↥P → ℕ) : ∏ J : ↥P, (r J)^(v J) =
      (Ideal.absNorm (mk v : Ideal (𝓞 K)) : ℝ)^(-s) := by
    have hnat : Ideal.absNorm (mk v : Ideal (𝓞 K)) = ∏ J : ↥P, J.1.absNorm ^ v J := by
      change Ideal.absNorm (facts v).prod = _
      simp only [facts, Multiset.prod_sum, Multiset.prod_replicate, map_prod, map_pow]
    rw [hnat, Nat.cast_prod, nonnegative_prod_rpow _ _ (fun _ => Nat.cast_nonneg _) _]
    apply prod_congr rfl
    intro J _
    simp only [r, Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)]
  have hfinite (L : ℕ) : ∏ J : ↥P, ∑ k ∈ range L, (r J)^k ≤ B := by
    let T := Fintype.piFinset (fun _ : ↥P => range L)
    calc
      _ = ∑ v ∈ T, ∏ J : ↥P, (r J)^(v J) := (sum_prod_piFinset _ _).symm
      _ = ∑ I ∈ T.image mk, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)^(-s) := by
        rw [sum_image hinj.injOn]
        exact sum_congr rfl fun v _ => hweight v
      _ ≤ B := H _
  have hrlt (J : ↥P) : r J < 1 := by
    have hJ := hP J.1 J.property
    have hNorm : 1 < J.1.absNorm := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨fun hz => hJ.1 (Ideal.absNorm_eq_zero_iff.mp hz), fun ho => hJ.2.ne_top (Ideal.absNorm_eq_one_iff.mp ho)⟩
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hNorm) (neg_lt_zero.mpr hs)
  have hlim : Tendsto (fun L : ℕ => ∏ J : ↥P, ∑ k ∈ range L, (r J)^k) atTop
      (𝓝 (∏ J : ↥P, (1-r J)⁻¹)) :=
    tendsto_finsetProd _ fun J _ => (hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hrlt J)).tendsto_sum_nat
  have hh := le_of_tendsto' hlim hfinite
  dsimp only [r] at hh
  rw [Finset.univ_eq_attach, Finset.prod_attach P (fun J => (1 - (J.absNorm : ℝ)^(-s))⁻¹)] at hh
  exact hh

theorem euler_at_one_plus (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ P : Finset (Ideal (𝓞 K)),
      (∀ J ∈ P, J ≠ ⊥ ∧ J.IsPrime) →
      (∏ J ∈ P, (1 - (J.absNorm : ℝ)^(-(1+t)))⁻¹) ≤ C/t := by
  obtain ⟨C,hC,H⟩ := MaynardIdealDirichlet.dirichlet_partial_le K
  exact ⟨C, hC, fun t ht ht' P hP =>
    product_le_uniform_sum_bound P hP (1+t) (C/t) (by linarith) (H t ht ht')⟩

end MaynardIdealEuler
