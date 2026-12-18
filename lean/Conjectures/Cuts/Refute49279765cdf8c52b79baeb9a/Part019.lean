import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part005
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part011
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part015
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part017
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part018

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open scoped BigOperators

theorem crt_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : (p : ℕ) → Finset (ZMod p × ZMod p)) :
    ∃ R : Finset (ZMod (∏ p ∈ P, p) × ZMod (∏ p ∈ P, p)),
      R.card = ∏ p ∈ P, (A p).card ∧
      ∀ a b : ℤ, ((a : ZMod (∏ p ∈ P, p)), (b : ZMod (∏ p ∈ P, p))) ∈ R ↔
        ∀ p ∈ P, ((a : ZMod p), (b : ZMod p)) ∈ A p := by
  classical
  suffices hmain : ∀ D : ℕ, D = (∏ p ∈ P, p) →
      ∃ R : Finset (ZMod D × ZMod D),
        R.card = ∏ p ∈ P, (A p).card ∧
        ∀ a b : ℤ, ((a : ZMod D), (b : ZMod D)) ∈ R ↔
          ∀ p ∈ P, ((a : ZMod p), (b : ZMod p)) ∈ A p by
    exact hmain _ rfl
  induction P using Finset.induction_on with
  | empty =>
    intro D hD
    have hOne : D = 1 := hD.trans (Finset.prod_empty)
    clear hD
    subst D
    simp only [Finset.prod_empty]
    refine ⟨{(0, 0)}, Finset.card_singleton _, ?_⟩
    intro a b
    have hpair : ((a : ZMod 1), (b : ZMod 1)) = (0, 0) :=
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [hpair] <;> simp
  | @insert p P hp ih =>
    intro D hD
    have hMul : D = p * (∏ q ∈ P, q) := hD.trans (Finset.prod_insert hp)
    clear hD
    subst D
    have hp' : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp' (hP' q hq)).mpr (fun he => hp (he.symm ▸ hq))
    obtain ⟨R, hcard, hR⟩ := ih hP' _ rfl
    simp only [Finset.prod_insert hp]
    refine ⟨liftResiduePairs hcop (A p) R, by rw [card_liftResiduePairs, hcard], ?_⟩
    intro a b
    rw [mem_liftResiduePairs, hR]
    simp only [Finset.forall_mem_insert]

private noncomputable def badLatticeResidues (θ : PlaneIndex) (p : ℕ) :
    Finset (ZMod p × ZMod p) := by
  classical
  cases p with
  | zero => exact ∅
  | succ p =>
    exact (Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter fun nm =>
      ∃ i : Fin 6, (integralRowMod θ (p + 1) i).eval nm.1 nm.2 = 0

private theorem mem_badLatticeResidues (θ : PlaneIndex) {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    ((a : ZMod p), (b : ZMod p)) ∈ badLatticeResidues θ p ↔
      ∃ i : Fin 6, (p : ℤ) ∣ (sextupleOn θ (a, b)).coord i := by
  classical
  cases p with
  | zero => exact (Nat.not_prime_zero hp).elim
  | succ p =>
    simp only [badLatticeResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    apply exists_congr
    intro i
    rw [show (integralRowMod θ (p + 1) i).eval (a : ZMod (p + 1)) (b : ZMod (p + 1)) =
        ((sextupleOn θ (a, b)).coord i : ZMod (p + 1)) from integralRowMod_eval_cast θ _ (a, b) i]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

noncomputable def localBadDensity (θ : PlaneIndex) (p : ℕ) : ℝ :=
  ((badLatticeResidues θ p).card : ℝ) / (p : ℝ) ^ 2

theorem localBadDensity_eq_one_sub_good (θ : PlaneIndex) {p : ℕ} [Fact p.Prime] :
    localBadDensity θ p = 1 - ((goodLatticeResiduePairs θ p).card : ℝ) / (p : ℝ) ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hbad : badLatticeResidues θ p =
      Finset.univ.filter fun nm : ZMod p × ZMod p =>
        ¬ (∀ i, (integralRowMod θ p i).eval nm.1 nm.2 ≠ 0) := by
    cases p with
    | zero => exact (Nat.not_prime_zero hp).elim
    | succ p =>
      ext nm
      simp only [badLatticeResidues, Finset.mem_filter, Finset.mem_univ, true_and]
      push_neg <;> rfl
  have hcard : (goodLatticeResiduePairs θ p).card + (badLatticeResidues θ p).card = p * p := by
    rw [hbad, goodLatticeResiduePairs]
    simpa only [Finset.card_univ, Fintype.card_prod, ZMod.card] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p × ZMod p)))
        (fun nm => ∀ i, (integralRowMod θ p i).eval nm.1 nm.2 ≠ 0)
  have hc : ((goodLatticeResiduePairs θ p).card : ℝ) + ((badLatticeResidues θ p).card : ℝ) =
      (p : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast hcard
  unfold localBadDensity
  field_simp [hp0.ne'] <;> linarith only [hc]

theorem localBadDensity_bounds (θ : PlaneIndex) {p : ℕ} (hp : p.Prime) :
    0 ≤ localBadDensity θ p ∧ localBadDensity θ p ≤ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · unfold localBadDensity
    positivity
  · rw [localBadDensity_eq_one_sub_good]
    exact sub_le_self _ (by positivity)

theorem localBadDensity_le_six_div {θ : PlaneIndex} (hθ : LocallyAdmissible θ)
    {p : ℕ} (hp : p.Prime) : localBadDensity θ p ≤ 6 / (p : ℝ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNat := Nat.sub_le_iff_le_add.mp (card_goodLatticeResiduePairs_ge (p := p) hθ)
  have hcount : (p : ℝ) ^ 2 ≤ ((goodLatticeResiduePairs θ p).card : ℝ) + 6 * (p : ℝ) := by
    rw [pow_two]
    exact_mod_cast hNat
  rw [localBadDensity_eq_one_sub_good, sub_le_iff_le_add]
  calc
    1 ≤ (((goodLatticeResiduePairs θ p).card : ℝ) + 6 * (p : ℝ)) / (p : ℝ) ^ 2 :=
      (le_div_iff₀ (pow_pos hp0 2)).mpr (by simpa using hcount)
    _ = _ := by field_simp [hp0.ne'] <;> ring

noncomputable def badIntersection (θ : PlaneIndex) (P : Finset ℕ)
    (start₁ len₁ start₂ len₂ : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((interval start₁ len₁).product (interval start₂ len₂)).filter fun nm =>
    ∀ p ∈ P, ∃ i : Fin 6, (p : ℤ) ∣ (sextupleOn θ nm).coord i

theorem badIntersection_discrepancy (θ : PlaneIndex) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (start₁ len₁ start₂ len₂ : ℤ) (h₁ : 0 ≤ len₁) (h₂ : 0 ≤ len₂) :
    let D := (∏ p ∈ P, p)
    |((badIntersection θ P start₁ len₁ start₂ len₂).card : ℝ) -
      (len₁ : ℝ) * (len₂ : ℝ) * (∏ p ∈ P, localBadDensity θ p)| ≤
      ((len₁ : ℝ) + (len₂ : ℝ)) * (D : ℝ) + (D : ℝ) ^ 2 := by
  classical
  let D : ℕ := ∏ p ∈ P, p
  change _ ≤ ((len₁ : ℝ) + (len₂ : ℝ)) * (D : ℝ) + (D : ℝ) ^ 2
  have hD : 0 < D := Finset.prod_pos fun p hp => (hP p hp).pos
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  letI : NeZero D := ⟨hD.ne'⟩
  obtain ⟨R, hRcard, hR⟩ := crt_prime_product P hP (badLatticeResidues θ)
  have he : badIntersection θ P start₁ len₁ start₂ len₂ =
      rectangleWithResidues start₁ len₁ start₂ len₂ R := by
    ext nm
    simp only [badIntersection, rectangleWithResidues, Finset.mem_filter]
    rw [hR]
    apply and_congr_right
    intro _
    constructor
    · intro h p hp
      exact (mem_badLatticeResidues θ (hP p hp) _ _).mpr (h p hp)
    · intro h p hp
      exact (mem_badLatticeResidues θ (hP p hp) _ _).mp (h p hp)
  have hprod : (∏ p ∈ P, localBadDensity θ p) = (R.card : ℝ) / (D : ℝ) ^ 2 := by
    simp only [localBadDensity, Finset.prod_div_distrib, hRcard, Nat.cast_prod, D, Finset.prod_pow]
  have hcard : (R.card : ℝ) ≤ (D : ℝ) ^ 2 := by
    have hcard' : R.card ≤ D * D := by
      simpa only [Fintype.card_prod, ZMod.card] using Finset.card_le_univ R
    rw [pow_two]
    exact_mod_cast hcard'
  rw [he, hprod]
  have hmain : (len₁ : ℝ) * (len₂ : ℝ) * (R.card / (D : ℝ) ^ 2) =
      (R.card : ℝ) * ((len₁ : ℝ) / (D : ℝ) * ((len₂ : ℝ) / (D : ℝ))) := by
    field_simp [hDr.ne'] <;> ring
  rw [hmain]
  have h₁' : (0 : ℝ) ≤ len₁ := by exact_mod_cast h₁
  have h₂' : (0 : ℝ) ≤ len₂ := by exact_mod_cast h₂
  calc
    _ ≤ (R.card : ℝ) * ((len₁ : ℝ) / (D : ℝ) + (len₂ : ℝ) / (D : ℝ) + 1) :=
      rectangleWithResidues_discrepancy hD start₁ len₁ start₂ len₂ h₁ h₂ R
    _ ≤ (D : ℝ) ^ 2 * ((len₁ : ℝ) / (D : ℝ) + (len₂ : ℝ) / (D : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp [hDr.ne'] <;> ring

end Jsp000881

end

section
namespace Jsp000881

open scoped BigOperators

export PrimeUniformity (independentTruncation independentTruncation_ge_product_sub_tail)

private noncomputable def boxIntersectionError (J : Finset ℕ) (len₁ len₂ : ℤ) : ℝ :=
  let D := (∏ p ∈ J, p)
  ((len₁ : ℝ) + (len₂ : ℝ)) * (D : ℝ) + (D : ℝ) ^ 2

noncomputable def boxSieveError (P : Finset ℕ) (len₁ len₂ : ℤ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), ∑ J ∈ P.powersetCard j, boxIntersectionError J len₁ len₂

theorem rectangleSieveLowerBound (θ : PlaneIndex) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (start₁ len₁ start₂ len₂ : ℤ) (h₁ : 0 ≤ len₁) (h₂ : 0 ≤ len₂) (L : ℕ) (hL : Odd L) :
    let X := (interval start₁ len₁).product (interval start₂ len₂)
    let bad := fun (p : ℕ) (nm : ℤ × ℤ) => ∃ i : Fin 6, (p : ℤ) ∣ (sextupleOn θ nm).coord i
    (len₁ : ℝ) * (len₂ : ℝ) * independentTruncation P (localBadDensity θ) L -
        boxSieveError P len₁ len₂ L ≤ survivingWeight P X bad (fun _ => 1) := by
  classical
  let X := (interval start₁ len₁).product (interval start₂ len₂)
  let bad := fun (p : ℕ) (nm : ℤ × ℤ) => ∃ i : Fin 6, (p : ℤ) ∣ (sextupleOn θ nm).coord i
  let area := (len₁ : ℝ) * (len₂ : ℝ)
  change area * independentTruncation P (localBadDensity θ) L -
    boxSieveError P len₁ len₂ L ≤ survivingWeight P X bad (fun _ => 1)
  let main := fun J : Finset ℕ => area * (∏ p ∈ J, localBadDensity θ p)
  let obs := fun J : Finset ℕ => intersectionWeight J X bad (fun _ => 1)
  have hpoint (J : Finset ℕ) (hJ : J ⊆ P) :
      |obs J - main J| ≤ boxIntersectionError J len₁ len₂ := by
    have hobs : obs J = ((badIntersection θ J start₁ len₁ start₂ len₂).card : ℝ) := by
      unfold obs intersectionWeight
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      apply congrArg (fun R : Finset (ℤ × ℤ) => (R.card : ℝ))
      ext nm
      simp only [badIntersection, Finset.mem_filter, X, bad]
    rw [hobs]
    exact badIntersection_discrepancy θ J (fun p hp => hP p (hJ hp)) start₁ len₁ start₂ len₂ h₁ h₂
  let E := fun j : ℕ => ∑ J ∈ P.powersetCard j, boxIntersectionError J len₁ len₂
  let D := fun j : ℕ => ∑ J ∈ P.powersetCard j, (obs J - main J)
  have hper (j : ℕ) : |D j| ≤ E j := by
    calc
      _ ≤ ∑ J ∈ P.powersetCard j, |obs J - main J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun J hJ => hpoint J (Finset.mem_powersetCard.mp hJ).1
  have hdiff : truncation P X bad (fun _ => 1) L - area * independentTruncation P (localBadDensity θ) L =
      ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * D j := by
    unfold truncation independentTruncation
    rw [Finset.mul_sum (Finset.range (L + 1)) _ area, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (-1 : ℝ) ^ j * (∑ J ∈ P.powersetCard j, obs J) -
      area * ((-1 : ℝ) ^ j * (∑ J ∈ P.powersetCard j, ∏ p ∈ J, localBadDensity θ p)) =
      (-1 : ℝ) ^ j * D j
    have hm : area * (∑ J ∈ P.powersetCard j, ∏ p ∈ J, localBadDensity θ p) =
        ∑ J ∈ P.powersetCard j, main J := Finset.mul_sum _ _ _
    calc
      _ = (-1 : ℝ) ^ j * ((∑ J ∈ P.powersetCard j, obs J) -
          area * (∑ J ∈ P.powersetCard j, ∏ p ∈ J, localBadDensity θ p)) := by ring
      _ = _ := by rw [hm, ← Finset.sum_sub_distrib] <;> rfl
  have habs : |truncation P X bad (fun _ => 1) L - area * independentTruncation P (localBadDensity θ) L| ≤
      boxSieveError P len₁ len₂ L := by
    rw [hdiff]
    calc
      _ ≤ ∑ j ∈ Finset.range (L + 1), |(-1 : ℝ) ^ j * D j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hper j
  have hleft := (abs_le.mp habs).1
  have hsurv := (bonferroni P X bad (fun _ => 1) (by intros; norm_num) L hL).1
  linarith only [hleft, hsurv]

theorem boxSieveError_le {P : Finset ℕ} {Q L : ℕ} (hQ : 1 ≤ Q)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boxSieveError P a b L ≤
      ((a : ℝ) + (b : ℝ)) * ((Q ^ L : ℕ) : ℝ) ^ 2 + ((Q ^ L : ℕ) : ℝ) ^ 3 := by
  classical
  let S := P.powerset.filter fun J => J.card ≤ L
  let B : ℕ := Q ^ L
  let E := ((a : ℝ) + (b : ℝ)) * (B : ℝ) + (B : ℝ) ^ 2
  let modulus := fun J : Finset ℕ => ∏ p ∈ J, p
  have hpJ (J : Finset ℕ) (hJ : J ⊆ P) (hL : J.card ≤ L) :
      0 < modulus J ∧ modulus J ≤ B := by
    refine ⟨Finset.prod_pos (fun p hp => (hP p (hJ hp)).1.pos), ?_⟩
    exact (Finset.prod_le_pow_card J id Q (fun p hp => (hP p (hJ hp)).2)).trans
      (pow_right_mono₀ hQ hL)
  have hScard : S.card ≤ B := by
    have hcard : S.card ≤ (Finset.Icc 1 B).card := by
      apply Finset.card_le_card_of_injOn modulus
      · intro J hJ
        have hj := Finset.mem_filter.mp hJ
        obtain ⟨hlo, hhi⟩ := hpJ J (Finset.mem_powerset.mp hj.1) hj.2
        exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
      · intro J hJ K hK he
        have hJP := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        have hKP := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        simpa only [modulus, Nat.primeFactors_prod (fun p hp => (hP p (hJP hp)).1),
          Nat.primeFactors_prod (fun p hp => (hP p (hKP hp)).1)] using
            congrArg Nat.primeFactors he
    simpa [Nat.card_Icc] using hcard
  have hsum : S.card = ∑ j ∈ Finset.range (L + 1), (P.powersetCard j).card := by
    have hf : ∀ J ∈ S, J.card ∈ Finset.range (L + 1) := by
      intro J hJ
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hJ).2)
    rw [Finset.card_eq_sum_card_fiberwise hf]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ext J
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hj'⟩, h.2⟩⟩
  have hA : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := add_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  unfold boxSieveError
  calc
    _ ≤ ∑ j ∈ Finset.range (L + 1), ∑ _J ∈ P.powersetCard j, E := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨hsub, hj'⟩ := Finset.mem_powersetCard.mp hJ
      have hD := (hpJ J hsub (hj'.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
      have hDr : (modulus J : ℝ) ≤ (B : ℝ) := by exact_mod_cast hD
      exact add_le_add (mul_le_mul_of_nonneg_left hDr hA)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hDr 2)
    _ = (S.card : ℝ) * E := by simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      hsum, Nat.cast_sum]
    _ ≤ (B : ℝ) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hE
    _ = _ := by dsimp [B, E]; ring

end Jsp000881

end

section
namespace PrimeUniformity

open scoped BigOperators

theorem norm_sum_mul_le_card_threshold {I : Type*} (s : Finset I) (a F : I → ℂ)
    {W M T : ℝ} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ W) (hF : ∀ i ∈ s, ‖F i‖ ≤ M) :
    ‖∑ i ∈ s, a i * F i‖ ≤
      W * ((s.card : ℝ) * T + ((s.filter (fun i => T ≤ ‖F i‖)).card : ℝ) * M) := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i * F i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, W * (T + if T ≤ ‖F i‖ then M else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hW
      by_cases ht : T ≤ ‖F i‖
      · rw [if_pos ht]
        exact (hF i hi).trans (le_add_of_nonneg_left hT)
      · simpa only [if_neg ht, add_zero] using (lt_of_not_ge ht).le
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [nsmul_eq_mul]

noncomputable def typeIMultipleSum (L X d : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (X / d), if L ≤ d * m then f (d * m) else 0

theorem typeIMultipleSum_eq_divisibleSum (L X d : ℕ) (hL : 0 < L) (hd : 0 < d)
    (f : ℕ → ℂ) :
    typeIMultipleSum L X d f = ∑ n ∈ (Finset.Icc L X).filter (d ∣ ·), f n := by
  rw [typeIMultipleSum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    have ⟨hm, hLdm⟩ := Finset.mem_filter.mp hm
    have hdm : d * m ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (Finset.mem_Icc.mp hm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLdm, hdm⟩, ⟨m, rfl⟩⟩
  · intro m _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨hn, k, rfl⟩ := Finset.mem_filter.mp hn
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    have hk : 1 ≤ k := by
      by_cases hz : k = 0
      · subst k
        rw [Nat.mul_zero] at hlo
        omega
      · exact Nat.pos_of_ne_zero hz
    have hkd : k ≤ X / d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkd⟩, hlo⟩, rfl⟩
  · intro _ _
    rfl

theorem norm_typeIMultipleSum_le (L X d : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, L ≤ n → n ≤ X → ‖f n‖ ≤ B) :
    ‖typeIMultipleSum L X d f‖ ≤ ((X / d : ℕ) : ℝ) * B := by
  unfold typeIMultipleSum
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 (X / d), ‖if L ≤ d * m then f (d * m) else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 (X / d), B := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hL : L ≤ d * m
      · rw [if_pos hL]
        have hm' := (Finset.mem_Icc.mp hm).2
        exact hf _ hL ((Nat.mul_le_mul_left d hm').trans (Nat.mul_div_le X d))
      · simpa only [if_neg hL, norm_zero] using hB
    _ = _ := by simp [nsmul_eq_mul, Nat.card_Icc]

theorem norm_typeISum_le_card_threshold (s : Finset ℕ) (L X D : ℕ) (hD : 0 < D)
    (a f : ℕ → ℂ) {W B T : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hd : ∀ d ∈ s, D ≤ d) (ha : ∀ d ∈ s, ‖a d‖ ≤ W)
    (hf : ∀ n, L ≤ n → n ≤ X → ‖f n‖ ≤ B) :
    ‖∑ d ∈ s, a d * typeIMultipleSum L X d f‖ ≤
      W * ((s.card : ℝ) * T +
        ((s.filter (fun d => T ≤ ‖typeIMultipleSum L X d f‖)).card : ℝ) *
          ((X : ℝ) / D * B)) := by
  apply norm_sum_mul_le_card_threshold s a (fun d => typeIMultipleSum L X d f) hW hT ha
  intro d hds
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDd : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd d hds
  refine (norm_typeIMultipleSum_le L X d f hB hf).trans ?_
  refine mul_le_mul_of_nonneg_right (Nat.cast_div_le.trans ?_) hB
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD' hDd

private theorem log_sum_successive_differences {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) =
      Real.log (b : ℝ) - Real.log (a : ℝ) :=
  Finset.sum_Ico_sub (fun k : ℕ => Real.log (k : ℝ)) hab

theorem log_nat_eq_prefix_sum {n X : ℕ} (hn : 0 < n) (hnX : n ≤ X) :
    Real.log (n : ℝ) =
      Real.log (X : ℝ) - ∑ k ∈ Finset.Ico 1 X,
        if n ≤ k then Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) else 0 := by
  have hset : (Finset.Ico 1 X).filter (n ≤ ·) = Finset.Ico n X := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hset, log_sum_successive_differences hnX]
  ring

theorem log_prefix_coeff_l1 (X : ℕ) (hX : 0 < X) :
    |Real.log (X : ℝ)| +
      (∑ k ∈ Finset.Ico 1 X, |Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)|) =
        2 * Real.log (X : ℝ) := by
  have hlogX : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hX))
  have hstep (k : ℕ) (hk : k ∈ Finset.Ico 1 X) :
      0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    have hk' : 0 < k := (Finset.mem_Ico.mp hk).1
    apply sub_nonneg.mpr
    apply Real.log_le_log
    · exact_mod_cast hk'
    · exact_mod_cast Nat.le_succ k
  have hsum :
      (∑ k ∈ Finset.Ico 1 X, |Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)|) =
        ∑ k ∈ Finset.Ico 1 X, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
    Finset.sum_congr rfl fun k hk => abs_of_nonneg (hstep k hk)
  rw [abs_of_nonneg hlogX, hsum, log_sum_successive_differences (Nat.succ_le_of_lt hX)]
  simp [two_mul]

end PrimeUniformity

end
