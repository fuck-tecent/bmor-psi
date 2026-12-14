import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Sieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Comparison
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms

open Finset
namespace BilateralAnchor

abbrev Vertex := Bool × Bool × Bool

def quadForm {α : Type*} [AddCommMonoid α] (i : Vertex) (x y h k : α) :=
  (if i.1 then y else x) + (if i.2.1 then h else 0) + (if i.2.2 then k else 0)

noncomputable def atom (p : ℕ) (z : ZMod p) : ℝ :=
  (if z = 0 then 1 else 0) - 1 / (p : ℝ)

noncomputable def localAtom (p : ℕ) [NeZero p] (s : Finset Vertex) : ℝ :=
  ((p : ℝ)^4)⁻¹ * ∑ x : ZMod p, ∑ y : ZMod p, ∑ h : ZMod p, ∑ k : ZMod p,
    ∏ i ∈ s, atom p (quadForm i x y h k)

def used (A : Vertex → Finset ℕ) := univ.biUnion A

def factors (A : Vertex → Finset ℕ) (p : ℕ) := univ.filter fun i => p ∈ A i

end BilateralAnchor

open Finset
namespace BilateralAnchor

noncomputable def atomTerm (U : Finset ℕ) (v : ℕ) : ℝ :=
  ∏ p ∈ U, atom p (v : ZMod p)

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomSets (R k : ℕ) : Finset (Finset ℕ) :=
  (primesTo R).powerset.filter fun s => s.card ≤ k

noncomputable def atomCoeff (R k : ℕ) (U : Finset ℕ) : ℝ :=
  scaleM R * ∑ T ∈ (atomSets R k).filter (U ⊆ ·),
    (-1 : ℝ)^T.card * ∏ p ∈ T \ U, 1 / (p : ℝ)

private theorem atom_indicator {R : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo R) (n : ℕ) :
    (if (∏ p ∈ T, p) ∣ n then (1 : ℝ) else 0) =
      ∑ U ∈ T.powerset, atomTerm U n * ∏ p ∈ T \ U, 1 / (p : ℝ) := by
  unfold atomTerm
  rw [← prod_add]
  have h (p : ℕ) : atom p (n : ZMod p) + 1 / (p : ℝ) = if p ∣ n then 1 else 0 := by
    simp only [atom, ZMod.natCast_eq_zero_iff, sub_add_cancel]
  simp_rw [h]
  by_cases hd : (∏ p ∈ T, p) ∣ n
  · rw [ite_eq_left hd]
    exact (prod_eq_one fun p hp => ite_eq_left
      (dvd_trans (dvd_prod_of_mem (fun p => p) hp) hd)).symm
  · have hb : ¬ ∀ p ∈ T, p ∣ n := fun hv => hd <|
      prod_primes_dvd n (fun _ hp => (mem_filter.mp (hT hp)).2.prime) hv
    push Not at hb
    obtain ⟨p, hp, hv⟩ := hb
    rw [ite_eq_right hd, prod_eq_zero hp (ite_eq_right hv)]

private theorem atom_downward {R k : ℕ} {T : Finset ℕ} (hT : T ∈ atomSets R k) :
    (atomSets R k).filter (· ⊆ T) = T.powerset := by
  obtain ⟨hsub, hcard⟩ := mem_filter.mp hT
  ext U
  rw [mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (h.trans (mem_powerset.mp hsub)), (card_le_card h).trans hcard⟩, h⟩⟩

theorem truncWeight_expand (R k n : ℕ) :
    truncWeight R k n = ∑ U ∈ atomSets R k, atomCoeff R k U * atomTerm U n := by
  change scaleM R * (∑ T ∈ atomSets R k,
      (-1 : ℝ)^T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0)) = _
  unfold atomCoeff
  simp_rw [mul_assoc (scaleM R)]
  rw [← mul_sum]
  apply congrArg (scaleM R * ·)
  simp_rw [sum_mul, sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter, atom_downward hT, atom_indicator (mem_powerset.mp (mem_filter.mp hT).1) n,
    mul_sum]
  exact sum_congr rfl fun U _ => by ring

private theorem atom_euler_truncated (R : ℕ) :
    (∏ p ∈ primesTo R, (1 + 1 / (p : ℝ))) ≤ scaleM R := by
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have h₀ : 0 < (p : ℝ) := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  nlinarith

theorem atomCoeff_bound (R k : ℕ) {U : Finset ℕ} (hu : U ∈ atomSets R k) :
    |atomCoeff R k U| ≤ scaleM R ^ 2 := by
  let S := (atomSets R k).filter (U ⊆ ·)
  let F := fun T : Finset ℕ => ∏ p ∈ T, 1 / (p : ℝ)
  have hU : U ⊆ primesTo R := mem_powerset.mp (mem_filter.mp hu).1
  have hs : 0 ≤ scaleM R :=
    (prod_nonneg fun p _ => by positivity).trans (atom_euler_truncated R)
  have hinj : Set.InjOn (fun T => T \ U) (S : Set (Finset ℕ)) :=
    (superset_injOn_sdiff U).mono fun _ hT => (mem_filter.mp hT).2
  have hsub : S.image (fun T => T \ U) ⊆ (primesTo R \ U).powerset := by
    intro V hV
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hV
    exact mem_powerset.mpr (sdiff_subset_sdiff_left U
      (mem_powerset.mp (mem_filter.mp (mem_filter.mp hT).1).1))
  have hF (T : Finset ℕ) : 0 ≤ F T := prod_nonneg fun _ _ => by positivity
  rw [atomCoeff, abs_mul, abs_of_nonneg hs, sq]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ T ∈ S, F (T \ U) := by
      refine sum_congr rfl fun T _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hF _)]
    _ = ∑ V ∈ S.image (fun T => T \ U), F V := (sum_image hinj).symm
    _ ≤ ∑ V ∈ (primesTo R \ U).powerset, F V :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _)
    _ = ∏ p ∈ primesTo R \ U, (1 + 1 / (p : ℝ)) := (prod_one_add _).symm
    _ ≤ (∏ p ∈ primesTo R \ U, (1 + 1 / (p : ℝ))) * ∏ p ∈ U, (1 + 1 / (p : ℝ)) :=
      le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
        (one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity))
    _ = ∏ p ∈ primesTo R, (1 + 1 / (p : ℝ)) := prod_sdiff hU
    _ ≤ scaleM R := atom_euler_truncated R

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem atomSmall_card {R : ℕ}
    (S : Finset (Finset ℕ)) (hs : S ⊆ (primesTo R).powerset)
    (T : ℝ) (ht : 1 ≤ T) (hsmall : ∀ U ∈ S, (∏ p ∈ U, (p : ℝ)) ≤ T) :
    (S.card : ℝ) ≤ T := by
  let F : Finset ℕ → ℕ := fun U => ∏ p ∈ U, p
  have hP (U : Finset ℕ) (hu : U ∈ S) (p : ℕ) (hp : p ∈ U) : p.Prime :=
    (mem_filter.mp (mem_powerset.mp (hs hu) hp)).2
  have hF (U : Finset ℕ) (hu : U ∈ S) : (F U).primeFactors = U :=
    Nat.primeFactors_prod (hP U hu)
  have hle : S.card ≤ (Icc 1 ⌊T⌋₊).card := by
    apply card_le_card_of_injOn F
    · intro U hu
      refine mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩
      · change 0 < ∏ p ∈ U, p
        exact prod_pos fun p hp => (hP U hu p hp).pos
      · simpa only [F, Nat.cast_prod] using hsmall U hu
    · intro U hu V hv he
      rw [← hF U hu, ← hF V hv, he]
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (zero_le_one.trans ht))

theorem atomTerm_expand {R : ℕ} (U : Finset ℕ) (hu : U ⊆ primesTo R) (n : ℕ) :
    atomTerm U n = ∑ V ∈ U.powerset, (∏ p ∈ U \ V, -(1 / (p : ℝ))) *
      (if (∏ p ∈ V, p) ∣ n then 1 else 0) := by
  simp only [atomTerm, atom, ZMod.natCast_eq_zero_iff, sub_eq_add_neg]
  rw [prod_add]
  refine sum_congr rfl fun V hv => ?_
  rw [mul_comm]
  by_cases hd : (∏ p ∈ V, p) ∣ n
  · have hdiv : (∏ p ∈ V, if p ∣ n then (1 : ℝ) else 0) = 1 :=
      prod_eq_one fun p hp => ite_eq_left (dvd_trans (dvd_prod_of_mem (fun p => p) hp) hd)
    rw [ite_eq_left hd, hdiv]
  · have hb : ¬ ∀ p ∈ V, p ∣ n := fun h => hd <|
      prod_primes_dvd n (fun p hp => (mem_filter.mp (hu (mem_powerset.mp hv hp))).2.prime) h
    push Not at hb
    obtain ⟨p, hp, hnd⟩ := hb
    rw [ite_eq_right hd, prod_eq_zero hp (by simp [hnd])]

theorem atomTerm_kernel_le {R H L : ℕ} [NeZero L]
    (U : Finset ℕ) (hu : U ⊆ primesTo R)
    (A : ℝ) (ha : 0 ≤ A)
    (hd : ∀ d : ℕ, 0 < d → kernelMass (onBand H L (fun v => if d ∣ v then 1 else 0)) ≤ A) :
    kernelMass (onBand H L (atomTerm U)) ≤ (∏ p ∈ U, (p : ℝ)) * A := by
  let a := fun V : Finset ℕ => ∏ p ∈ U \ V, -(1 / (p : ℝ))
  let f := fun V : Finset ℕ => onBand H L (fun v => if (∏ p ∈ V, p) ∣ v then 1 else 0)
  have he : onBand H L (atomTerm U) = fun z => ∑ V ∈ U.powerset, a V * f V z := by
    funext z
    simp only [onBand, atomTerm_expand U hu, a, f]
    split <;> simp
  rw [he]
  have hp (p : ℕ) (h : p ∈ U) : (2 : ℝ) ≤ p := by
    exact_mod_cast (mem_filter.mp (hu h)).2.two_le
  have hcard : (U.powerset.card : ℝ) ≤ ∏ p ∈ U, (p : ℝ) := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← prod_const]
    exact prod_le_prod₀ (by intros; norm_num) hp
  refine (kernel_combo U.powerset a f).trans ?_
  calc
    _ ≤ ∑ _V ∈ U.powerset, A := by
      refine sum_le_sum fun V hv => ?_
      have hpos : 0 < ∏ p ∈ V, p :=
        prod_pos fun p h => (mem_filter.mp (hu (mem_powerset.mp hv h))).2.pos
      have h1 : |a V| ≤ 1 := by
        unfold a
        rw [abs_prod]
        refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
        intro p h
        have h2 := hp p (mem_sdiff.mp h).1
        rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith
      exact (mul_le_of_le_one_left (kernelMass_nonneg (f V)) h1).trans (hd _ hpos)
    _ = U.powerset.card * A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard ha

theorem atomKernel_le {R H L : ℕ} [NeZero L]
    (S : Finset (Finset ℕ)) (hs : S ⊆ (primesTo R).powerset)
    (T : ℝ) (ht : 1 ≤ T) (hsmall : ∀ U ∈ S, (∏ p ∈ U, (p : ℝ)) ≤ T)
    (c : Finset ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B) (hc : ∀ U ∈ S, |c U| ≤ B)
    (A : ℝ) (ha : 0 ≤ A)
    (hd : ∀ d : ℕ, 0 < d → kernelMass (onBand H L (fun v => if d ∣ v then 1 else 0)) ≤ A) :
    kernelMass (onBand H L (fun n => ∑ U ∈ S, c U * atomTerm U n)) ≤ T^2 * B * A := by
  let f := fun U : Finset ℕ => onBand H L (atomTerm U)
  have he : onBand H L (fun n => ∑ U ∈ S, c U * atomTerm U n) =
      fun z => ∑ U ∈ S, c U * f U z := by
    funext z
    simp only [onBand, f]
    split <;> simp
  rw [he]
  refine (kernel_combo S c f).trans ?_
  calc
    _ ≤ ∑ _U ∈ S, B * (T * A) := by
      refine sum_le_sum fun U hu => ?_
      exact mul_le_mul (hc U hu)
        ((atomTerm_kernel_le U (mem_powerset.mp (hs hu)) A ha hd).trans
          (mul_le_mul_of_nonneg_right (hsmall U hu) ha))
        (kernelMass_nonneg _) hb
    _ = S.card * (B * (T * A)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T * (B * (T * A)) :=
      mul_le_mul_of_nonneg_right (atomSmall_card S hs T ht hsmall) (by positivity)
    _ = _ := by ring

theorem atomKernel_bound {R H L : ℕ} [Fact L.Prime] (hL : 25 * H < L)
    (S : Finset (Finset ℕ)) (hs : S ⊆ (primesTo R).powerset)
    (T : ℝ) (ht : 1 ≤ T) (hsmall : ∀ U ∈ S, (∏ p ∈ U, (p : ℝ)) ≤ T)
    (c : Finset ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B) (hc : ∀ U ∈ S, |c U| ≤ B) :
    kernelMass (onBand H L (fun n => ∑ U ∈ S, c U * atomTerm U n)) ≤
      T^2 * B * (6 * Real.log L) := by
  have h2 : (2 : ℝ) ≤ L := by exact_mod_cast (Fact.out : L.Prime).two_le
  have hlog := Real.log_le_log (by norm_num) h2
  refine atomKernel_le S hs T ht hsmall c B hb hc _ (by linarith [Real.log_two_gt_d9]) ?_
  intro d hd
  exact (kernel_divisor_sharp H L hL d hd).trans (by linarith [Real.log_two_gt_d9])

end BilateralAnchor

open Finset

namespace BilateralAnchor

private abbrev LocalSpace (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

private def evalV {p : ℕ} (i : Vertex) (z : LocalSpace p) : ZMod p :=
  quadForm i z.1 z.2.1 z.2.2.1 z.2.2.2

private lemma evalV_add {p : ℕ} (i : Vertex) (z w : LocalSpace p) :
    evalV i (z + w) = evalV i z + evalV i w := by
  simp only [evalV, quadForm, Prod.fst_add, Prod.snd_add]
  split_ifs <;> abel

private lemma pair_preimage {p : ℕ} (i j : Vertex) (hij : i ≠ j) (a b : ZMod p) :
    ∃ z : LocalSpace p, evalV i z = a ∧ evalV j z = b := by
  rcases i with ⟨i₁,i₂,i₃⟩
  rcases j with ⟨j₁,j₂,j₃⟩
  by_cases h₁ : i₁ = j₁
  · subst j₁
    by_cases h₂ : i₂ = j₂
    · subst j₂
      refine ⟨(if i₃ then b else a, if i₃ then b else a, 0, if i₃ then a-b else b-a), ?_⟩
      cases i₃ <;> cases j₃ <;> simp_all [evalV, quadForm]
    · refine ⟨(if i₂ then b else a, if i₂ then b else a, if i₂ then a-b else b-a, 0), ?_⟩
      cases i₂ <;> cases j₂ <;> simp_all [evalV, quadForm]
  · refine ⟨(if i₁ then b else a, if i₁ then a else b, 0, 0), ?_⟩
    cases i₁ <;> cases j₁ <;> simp_all [evalV, quadForm]

private lemma local_pair_average {p : ℕ} [NeZero p] (i j : Vertex) (hij : i ≠ j)
    (f g : ZMod p → ℝ) :
    ((p : ℝ)^4)⁻¹ * (∑ z : LocalSpace p, f (evalV i z) * g (evalV j z)) =
    ((∑ a, f a) * (∑ b, g b)) / (p : ℝ)^2 := by
  have shift (u : ZMod p × ZMod p) :
      (∑ z : LocalSpace p, f (evalV i z + u.1) * g (evalV j z + u.2)) =
      ∑ z : LocalSpace p, f (evalV i z) * g (evalV j z) := by
    obtain ⟨w, hw, hw'⟩ := pair_preimage i j hij u.1 u.2
    simpa only [Equiv.coe_addRight, evalV_add, hw, hw'] using
      (Equiv.sum_comp (Equiv.addRight w) (fun z : LocalSpace p => f (evalV i z) * g (evalV j z)))
  have inner (z : LocalSpace p) :
      (∑ u : ZMod p × ZMod p, f (evalV i z + u.1) * g (evalV j z + u.2)) =
      (∑ a, f a) * (∑ b, g b) := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul]
    exact congrArg₂ (· * ·) (Equiv.sum_comp (Equiv.addLeft (evalV i z)) f)
      (Equiv.sum_comp (Equiv.addLeft (evalV j z)) g)
  have htot : (p : ℝ)^2 * (∑ z : LocalSpace p, f (evalV i z) * g (evalV j z)) =
      (p : ℝ)^4 * ((∑ a, f a) * (∑ b, g b)) := by
    calc
      _ = ∑ u : ZMod p × ZMod p, ∑ z : LocalSpace p,
            f (evalV i z + u.1) * g (evalV j z + u.2) := by
        simp_rw [shift]
        simp [ZMod.card, nsmul_eq_mul, sq]
      _ = ∑ z : LocalSpace p, ∑ u : ZMod p × ZMod p,
            f (evalV i z + u.1) * g (evalV j z + u.2) := sum_comm
      _ = _ := by
        simp_rw [inner]
        rw [sum_const, card_univ, nsmul_eq_mul]
        congr 1
        simp [LocalSpace, ZMod.card]
        ring
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [← div_eq_inv_mul, div_eq_div_iff (by positivity) (by positivity)]
  simpa only [mul_comm] using htot

lemma atom_abs_le_one {p : ℕ} [NeZero p] (x : ZMod p) : |atom p x| ≤ 1 := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ p)
  have hi : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hp
  have hi' : 0 ≤ 1 / (p : ℝ) := by positivity
  unfold atom
  rw [abs_le]
  split <;> constructor <;> linarith

private lemma atom_l1 (p : ℕ) [NeZero p] : (∑ x : ZMod p, |atom p x|) ≤ 2 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  calc
    _ ≤ ∑ x : ZMod p, ((if x = 0 then (1 : ℝ) else 0) + 1 / p) := by
      refine sum_le_sum fun x _ => (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by split <;> norm_num), abs_of_nonneg (by positivity)]
    _ = 2 := by
      simp [sum_add_distrib, nsmul_eq_mul, ZMod.card, hp.ne']
      ring

private lemma localAtom_as_sum {p : ℕ} [NeZero p] (s : Finset Vertex) :
    localAtom p s = ((p : ℝ)^4)⁻¹ *
      ∑ z : LocalSpace p, ∏ i ∈ s, atom p (evalV i z) := by
  simp only [localAtom, LocalSpace, Fintype.sum_prod_type, evalV]

theorem localAtom_empty {p : ℕ} [NeZero p] : localAtom p ∅ = 1 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  simp [localAtom, ZMod.card, nsmul_eq_mul]
  field_simp

theorem localAtom_bound {p : ℕ} [NeZero p] {s : Finset Vertex} (hs : s.Nonempty) :
    |localAtom p s| ≤ 4 / (p : ℝ)^2 := by
  obtain ⟨i, hi⟩ := hs
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [localAtom_as_sum]
  by_cases hd : ∃ j ∈ s, i ≠ j
  · obtain ⟨j, hj, hij⟩ := hd
    have hsub : ({i,j} : Finset Vertex) ⊆ s := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hi
      · rw [mem_singleton.mp hl]
        exact hj
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((p : ℝ)^4)⁻¹)]
    calc
      _ ≤ ((p : ℝ)^4)⁻¹ * (∑ z : LocalSpace p, |atom p (evalV i z)| * |atom p (evalV j z)|) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        refine sum_le_sum fun z _ => ?_
        rw [abs_prod]
        simpa only [prod_insert (by simp [hij] : i ∉ ({j} : Finset Vertex)), prod_singleton]
          using (prod_le_prod_of_subset_of_le_one₀ (f := fun l => |atom p (evalV l z)|)
            hsub (fun _ _ => abs_nonneg _) (fun _ _ _ => atom_abs_le_one _))
      _ = ((∑ x : ZMod p, |atom p x|) * (∑ x : ZMod p, |atom p x|)) / (p : ℝ)^2 :=
        local_pair_average i j hij (fun x => |atom p x|) (fun x => |atom p x|)
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul (atom_l1 p) (atom_l1 p) (by positivity) (by positivity)).trans
          (by norm_num)
  · have he : s = {i} := by
      ext j
      simp only [mem_singleton]
      exact ⟨fun hj => (not_ne_iff.mp (fun hij => hd ⟨j,hj,hij⟩)).symm, fun h => h ▸ hi⟩
    let j : Vertex := (!i.1, i.2)
    have hij : i ≠ j := by
      intro h
      have hh : i.1 = !i.1 := congrArg Prod.fst h
      cases hi' : i.1 <;> simp [hi'] at hh
    have hz : (∑ x : ZMod p, atom p x) = 0 := by
      simp [atom, sum_sub_distrib, nsmul_eq_mul, ZMod.card, hp.ne']
    have hzero := local_pair_average i j hij (atom p) (fun _ => 1)
    simp only [hz, zero_mul, zero_div, mul_one] at hzero
    simp only [he, prod_singleton, hzero, abs_zero]
    positivity

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem atom_axis (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (hp : ∀ p ∈ P, p.Prime) (a : ℤ) (f : ∀ p : P, ZMod p.val → ℝ) :
    (∑ x ∈ range (∏ p ∈ P, p), ∏ p : P, f p ((a + x : ℤ) : ZMod p.val)) =
      ∏ p : P, ∑ z : ZMod p.val, f p z := by
  let m := fun p : P => p.val
  let D := ∏ p : P, m p
  have hD : D = ∏ p ∈ P, p := prod_attach P id
  let : NeZero D := ⟨by rw [hD]; exact prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero⟩
  have hcop : Pairwise fun p q : P => (m p).Coprime (m q) := by
    intro p q h
    exact (Nat.coprime_primes (hp p.val p.property) (hp q.val q.property)).mpr
      (fun he => h (Subtype.ext he))
  let e : ZMod D ≃ (∀ p : P, ZMod p.val) :=
    (Equiv.addLeft (a : ZMod D)).trans (ZMod.prodEquivPi m hcop).toEquiv
  rw [← hD, Fintype.prod_sum]
  refine sum_bij (fun x _ => e (x : ZMod D)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro x hx y hy h
    have hv := congrArg ZMod.val (e.injective h)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hx), ZMod.val_natCast_of_lt (mem_range.mp hy)] at hv
  · intro z _
    exact ⟨(e.symm z).val, mem_range.mpr (ZMod.val_lt _),
      by rw [ZMod.natCast_zmod_val, e.apply_symm_apply]⟩
  · intro x _
    refine prod_congr rfl fun p _ => congrArg (f p) ?_
    change _ = ZMod.prodEquivPi m hcop ((a : ZMod D) + x) p
    rw [ZMod.prodEquivPi_apply, map_add, map_intCast, map_natCast, Int.cast_add, Int.cast_natCast]

private theorem atom_four_axes (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (hp : ∀ p ∈ P, p.Prime) (a b c d : ℤ)
    (f : ∀ p : P, ZMod p.val → ZMod p.val → ZMod p.val → ZMod p.val → ℝ) :
    let D := ∏ p ∈ P, p
    (∑ x ∈ range D, ∑ y ∈ range D, ∑ h ∈ range D, ∑ k ∈ range D, ∏ p : P,
      f p (a + x : ℤ) (b + y : ℤ) (c + h : ℤ) (d + k : ℤ)) =
      ∏ p : P, ∑ x : ZMod p.val, ∑ y : ZMod p.val, ∑ h : ZMod p.val, ∑ k : ZMod p.val,
        f p x y h k := by
  let D := ∏ p ∈ P, p
  calc
    _ = ∑ x ∈ range D, ∑ y ∈ range D, ∑ h ∈ range D, ∏ p : P, ∑ k : ZMod p.val,
        f p (a + x : ℤ) (b + y : ℤ) (c + h : ℤ) k := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
      exact atom_axis P hp d (fun p k => f p (a + x : ℤ) (b + y : ℤ) (c + h : ℤ) k)
    _ = ∑ x ∈ range D, ∑ y ∈ range D, ∏ p : P, ∑ h : ZMod p.val, ∑ k : ZMod p.val,
        f p (a + x : ℤ) (b + y : ℤ) h k := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      exact atom_axis P hp c (fun p h => ∑ k, f p (a + x : ℤ) (b + y : ℤ) h k)
    _ = ∑ x ∈ range D, ∏ p : P, ∑ y : ZMod p.val, ∑ h : ZMod p.val, ∑ k : ZMod p.val,
        f p (a + x : ℤ) y h k := by
      refine sum_congr rfl fun x _ => ?_
      exact atom_axis P hp b (fun p y => ∑ h, ∑ k, f p (a + x : ℤ) y h k)
    _ = _ := atom_axis P hp a (fun p x => ∑ y, ∑ h, ∑ k, f p x y h k)

private theorem atom_regroup (A : Vertex → Finset ℕ) (f : Vertex → ℕ → ℝ) :
    (∏ i : Vertex, ∏ p ∈ A i, f i p) =
      ∏ p : used A, ∏ i ∈ factors A p.val, f i p.val := by
  change _ = ∏ p ∈ (used A).attach, ∏ i ∈ factors A p.val, f i p.val
  rw [prod_attach (used A) (fun p => ∏ i ∈ factors A p, f i p)]
  simp only [factors, prod_filter]
  rw [prod_comm (s := used A)]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  have he : (used A).filter (fun p => p ∈ A i) = A i := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, h⟩, h⟩⟩
  rw [he]

private theorem atom_cast (i : Vertex) (p : ℕ) (x y h k : ℤ) :
    ((quadForm i x y h k : ℤ) : ZMod p) = quadForm i (x : ZMod p) y h k := by
  unfold quadForm
  split_ifs <;> simp

/-- A translated complete period of four integer variables factors into
the normalized local moments at the distinct primes in the support. -/
theorem atom_crt (A : Vertex → Finset ℕ) (hp : ∀ p ∈ used A, p.Prime) (a b c d : ℤ) :
    let D := ∏ p ∈ used A, p
    (∑ x ∈ range D, ∑ y ∈ range D, ∑ h ∈ range D, ∑ k ∈ range D,
      ∏ i : Vertex, ∏ p ∈ A i, atom p
        ((quadForm i (a + x) (b + y) (c + h) (d + k) : ℤ) : ZMod p)) =
      (D : ℝ)^4 * ∏ p ∈ (used A).attach,
        @localAtom p.val ⟨(hp p.val p.property).ne_zero⟩ (factors A p.val) := by
  let : ∀ p : used A, NeZero p.val := fun p => ⟨(hp p.val p.property).ne_zero⟩
  let f := fun (p : used A) (x y h k : ZMod p.val) =>
    ∏ i ∈ factors A p.val, atom p.val (quadForm i x y h k)
  refine Eq.trans ?_ ((atom_four_axes (used A) hp a b c d f).trans ?_)
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    rw [atom_regroup]
    simp only [f, atom_cast]
  · have hnorm : ((∏ p ∈ used A, p : ℕ) : ℝ)^4 = ∏ p ∈ (used A).attach, (p.val : ℝ)^4 := by
      rw [Nat.cast_prod, ← Finset.prod_pow]
      exact (prod_attach (used A) (fun p => (p : ℝ)^4)).symm
    rw [hnorm, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    have hp' : (0 : ℝ) < p.val := Nat.cast_pos.mpr (hp p.val p.property).pos
    rw [localAtom, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end BilateralAnchor

namespace BilateralAnchor

open Finset

abbrev PairCube (L : ℕ) := (ZMod L × ZMod L) × (ZMod L × ZMod L)

variable {L : ℕ} [NeZero L]

def zAt (i : Vertex) (v : PairCube L) : ZMod L :=
  quadForm i v.1.1 v.1.2 v.2.1 v.2.2

omit [NeZero L] in
theorem zAt_add (i : Vertex) (u v : PairCube L) :
    zAt i (u + v) = zAt i u + zAt i v := by
  unfold zAt quadForm
  simp only [Prod.fst_add, Prod.snd_add]
  split_ifs <;> abel

def slab (H U L : ℕ) [NeZero L] : Finset (PairCube L) :=
  univ.filter fun v => ∀ i : Vertex, H < (zAt i v).val ∧ (zAt i v).val ≤ U

theorem slab_mem {H U : ℕ} {v : PairCube L} :
    v ∈ slab H U L ↔ ∀ i : Vertex, H < (zAt i v).val ∧ (zAt i v).val ≤ U := by
  simp [slab]

theorem pairCube_card (L : ℕ) [NeZero L] : Fintype.card (PairCube L) = L^4 := by
  simp only [PairCube, Fintype.card_prod, ZMod.card]; ring

private theorem sum_zAt (i : Vertex) (f : ZMod L → ℕ) :
    ∑ v : PairCube L, f (zAt i v) = L^3 * ∑ z, f z := by
  have h (x : ZMod L) : ∑ z : ZMod L, f (z + x) = ∑ z, f z :=
    Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
  rw [Fintype.sum_prod_type, sum_comm]
  have hh (v : ZMod L × ZMod L) :
      ∑ u : ZMod L × ZMod L, f (zAt i (u, v)) = L * ∑ z, f z := by
    rw [Fintype.sum_prod_type]
    simp only [zAt, quadForm, add_assoc]
    split_ifs <;> simp [h, ZMod.card, ← mul_sum]
  simp_rw [hh]
  rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
  ring

private theorem slab_edge (H D : ℕ) (i : Vertex) :
    (univ.filter fun v : PairCube L =>
      2*H - 3*D < (zAt i v).val ∧ (zAt i v).val ≤ 2*H).card ≤ L^3 * (3*D) := by
  let f : ZMod L → ℕ := fun z => if 2*H - 3*D < z.val ∧ z.val ≤ 2*H then 1 else 0
  rw [card_filter]
  change ∑ v, f (zAt i v) ≤ _
  rw [sum_zAt]
  apply Nat.mul_le_mul_left
  unfold f
  rw [← card_filter]
  apply le_trans (b := (Ioc (2*H - 3*D) (2*H)).card)
  · exact card_le_card_of_injOn ZMod.val
      (fun z hz => mem_Ioc.mpr (mem_filter.mp hz).2)
      (fun _ _ _ _ he => ZMod.val_injective L he)
  · rw [Nat.card_Ioc]
    omega

theorem slab_gap (H D L : ℕ) [NeZero L] :
    (slab H (2*H) L).card ≤ (slab H (2*H-3*D) L).card + 24*D*L^3 := by
  let E := fun i : Vertex => univ.filter fun v : PairCube L =>
    2*H - 3*D < (zAt i v).val ∧ (zAt i v).val ≤ 2*H
  have hsub : slab H (2*H) L ⊆ slab H (2*H-3*D) L ∪ univ.biUnion E := by
    intro v hv
    rw [mem_union, slab_mem]
    by_cases h : ∀ i, (zAt i v).val ≤ 2*H-3*D
    · exact Or.inl fun i => ⟨(slab_mem.mp hv i).1, h i⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, hi, (slab_mem.mp hv i).2⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => slab_edge H D i).trans ?_)
  rw [sum_const, card_univ, show Fintype.card Vertex = 8 by decide, smul_eq_mul]
  exact le_of_eq (by ring)

def shiftCube (L a b h k : ℕ) : PairCube L := ((a,b),(h,k))

omit [NeZero L] in
theorem zAt_shift (i : Vertex) (a b h k : ℕ) :
    zAt i (shiftCube L a b h k) = ((quadForm i a b h k : ℕ) : ZMod L) := by
  simp only [zAt, quadForm, shiftCube]
  split_ifs <;> push_cast <;> rfl

theorem shift_inside {H D a b h k : ℕ} (hl : 10 * H < L)
    (ha : a < D) (hb : b < D) (hh : h < D) (hk : k < D)
    {v : PairCube L} (hv : v ∈ slab H (2*H-3*D) L) (i : Vertex) :
    H < (zAt i (v + shiftCube L a b h k)).val ∧
    (zAt i (v + shiftCube L a b h k)).val ≤ 2*H ∧
    (zAt i (v + shiftCube L a b h k)).val = (zAt i v).val + quadForm i a b h k := by
  obtain ⟨hx, hy⟩ := slab_mem.mp hv i
  have ht : quadForm i a b h k ≤ 3 * D := by unfold quadForm; split_ifs <;> omega
  have he : (zAt i (v + shiftCube L a b h k)).val = (zAt i v).val + quadForm i a b h k := by
    rw [zAt_add, zAt_shift, ← ZMod.natCast_zmod_val (zAt i v), ← Nat.cast_add]
    simp only [ZMod.natCast_zmod_val]
    exact ZMod.val_natCast_of_lt (by omega)
  omega

/-- On a short interval the three-term relations lift from residues to integers. -/
theorem slab_lift {H U : ℕ} (hl : 10*H < L) (hu : U ≤ 2*H)
    {v : PairCube L} (hv : v ∈ slab H U L) :
    ∃ a b c d : ℤ, ∀ i : Vertex, ((zAt i v).val : ℤ) = quadForm i a b c d := by
  let r := fun x h k : Bool => (zAt (x,h,k) v).val
  have hr (x h k) : r x h k ≤ 2*H := (slab_mem.mp hv _).2.trans hu
  have eq (x h k) :
      r x h k + r false false false + r false false false =
      r x false false + r false h false + r false false k := by
    have h1 := hr x h k
    have h2 := hr false false false
    have h3 := hr x false false
    have h4 := hr false h false
    have h5 := hr false false k
    have hcast : ((r x h k + r false false false + r false false false : ℕ) : ZMod L) =
        ((r x false false + r false h false + r false false k : ℕ) : ZMod L) := by
      simp only [r, Nat.cast_add, ZMod.natCast_zmod_val, zAt, quadForm, Bool.false_eq_true, ite_false]
      abel
    exact (ZMod.val_natCast_of_lt (by omega :
      r x h k + r false false false + r false false false < L)).symm.trans
        ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt (by omega)))
  refine ⟨r false false false, r true false false,
    (r false true false : ℤ) - r false false false,
    (r false false true : ℤ) - r false false false, ?_⟩
  rintro ⟨x,h,k⟩
  have he := eq x h k
  change (r x h k : ℤ) = _
  cases x <;> cases h <;> cases k <;> simp only [quadForm, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem shift_lift {H D : ℕ} (hl : 10*H < L) {v : PairCube L}
    (hv : v ∈ slab H (2*H - 3*D) L) :
    ∃ a b c d : ℤ, ∀ x < D, ∀ y < D, ∀ h < D, ∀ k < D, ∀ i : Vertex,
      ((zAt i (v + shiftCube L x y h k)).val : ℤ) =
        quadForm i (a+x) (b+y) (c+h) (d+k) := by
  obtain ⟨a,b,c,d,he⟩ := slab_lift hl (Nat.sub_le ..) hv
  refine ⟨a,b,c,d, ?_⟩
  intro x hx y hy h hh k hk i
  rw [(shift_inside hl hx hy hh hk hv i).2.2, Nat.cast_add, he]
  unfold quadForm
  split_ifs <;> push_cast <;> abel

end BilateralAnchor

open Finset
namespace BilateralAnchor

private lemma shift_discrepancy {L H D : ℕ} [NeZero L] (hl : 10*H < L)
    (F : PairCube L → ℝ) (hF : ∀ v, |F v| ≤ 1)
    {a b h k : ℕ} (ha : a < D) (hb : b < D) (hh : h < D) (hk : k < D) :
    |(∑ v ∈ slab H (2*H) L, F v) -
      ∑ v ∈ slab H (2*H-3*D) L, F (v + shiftCube L a b h k)| ≤
        24 * (D : ℝ) * (L : ℝ)^3 := by
  let B := slab H (2*H) L
  let I := slab H (2*H-3*D) L
  let T := fun v => v + shiftCube L a b h k
  have hinj : Function.Injective T := fun _ _ he => add_right_cancel he
  have hsub : I.image T ⊆ B := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply slab_mem.mpr
    intro i
    obtain ⟨h1,h2,-⟩ := shift_inside hl ha hb hh hk hu i
    exact ⟨h1,h2⟩
  have hcard : (B \ I.image T).card ≤ 24*D*L^3 := by
    rw [card_sdiff_of_subset hsub, card_image_of_injective _ hinj]
    exact Nat.sub_le_iff_le_add'.mpr (slab_gap H D L)
  rw [← sum_image hinj.injOn, ← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ v ∈ B \ I.image T, |F v| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _v ∈ B \ I.image T, (1 : ℝ) := sum_le_sum (fun v _ => hF v)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard

theorem slab_average {L H D : ℕ} [NeZero L] (hl : 10*H < L) (hd : 0 < D)
    (F : PairCube L → ℝ) (hF : ∀ v, |F v| ≤ 1) (B : ℝ) (hb : 0 ≤ B)
    (hav : ∀ v ∈ slab H (2*H-3*D) L,
      |∑ a ∈ range D, ∑ b ∈ range D, ∑ h ∈ range D, ∑ k ∈ range D,
          F (v + shiftCube L a b h k)| ≤ (D : ℝ)^4 * B) :
    |∑ v ∈ slab H (2*H) L, F v| ≤ (L : ℝ)^4 * B + 24 * (D : ℝ) * (L : ℝ)^3 := by
  let I := slab H (2*H-3*D) L
  let J := ∑ v ∈ slab H (2*H) L, F v
  let E := 24 * (D : ℝ) * (L : ℝ)^3
  let G := fun a b h k => ∑ v ∈ I, F (v + shiftCube L a b h k)
  let R := range D
  let W := ∑ a ∈ R, ∑ b ∈ R, ∑ h ∈ R, ∑ k ∈ R, G a b h k
  have he : |(D : ℝ)^4 * J - W| ≤ (D : ℝ)^4 * E := by
    have heq (c : ℝ) : (D : ℝ)^4 * c = ∑ _a ∈ R, ∑ _b ∈ R, ∑ _h ∈ R, ∑ _k ∈ R, c := by
      simp only [sum_const, nsmul_eq_mul, R, card_range]; ring
    rw [heq J, heq E]
    unfold W
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b hb' => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun h hh => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk => ?_)
    exact shift_discrepancy hl F hF (mem_range.mp ha) (mem_range.mp hb') (mem_range.mp hh) (mem_range.mp hk)
  have hw : |W| ≤ (D : ℝ)^4 * ((L : ℝ)^4 * B) := by
    let G' := fun v => ∑ a ∈ R, ∑ b ∈ R, ∑ h ∈ R, ∑ k ∈ R, F (v + shiftCube L a b h k)
    have eq : W = ∑ v ∈ I, G' v := by
      unfold G' W G
      symm
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    have hi : (I.card : ℝ) ≤ (L : ℝ)^4 := by
      exact_mod_cast (card_le_univ I).trans_eq (pairCube_card L)
    rw [eq]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hav).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (D : ℝ)^4 * B)).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ (show 0 < (D : ℝ)^4 by positivity)
  rw [mul_add]
  change (D : ℝ)^4 * |J| ≤ _
  have h := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D : ℝ)^4)] at h
  unfold E at h
  linarith only [h,hw]

end BilateralAnchor

open Finset
namespace BilateralAnchor

theorem used_prime (A : Vertex → Finset ℕ) (hp : ∀ p ∈ used A, p.Prime)
    (i : Vertex) (p : ℕ) (h : p ∈ A i) : p.Prime :=
  hp p (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)

theorem used_bound (A : Vertex → Finset ℕ) (hp : ∀ p ∈ used A, p.Prime)
    (M : ℕ) (hm : ∀ i, ∏ p ∈ A i, p ≤ M) :
    ∏ p ∈ used A, p ≤ M ^ 8 := by
  have hdiv : ∏ p ∈ used A, p ∣ ∏ i : Vertex, ∏ p ∈ A i, p := by
    apply prod_primes_dvd _ (fun p h => (hp p h).prime)
    intro p h
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp h
    exact dvd_trans (dvd_prod_of_mem (fun q => q) hpi)
      (dvd_prod_of_mem (fun i => ∏ q ∈ A i, q) hi)
  have hpos : 0 < ∏ i : Vertex, ∏ p ∈ A i, p :=
    prod_pos fun i _ => prod_pos fun p h => (used_prime A hp i p h).pos
  refine (Nat.le_of_dvd hpos hdiv).trans ?_
  simpa only [card_univ, show Fintype.card Vertex = 8 by decide] using
    (prod_le_pow_card univ (fun i => ∏ p ∈ A i, p) M (fun i _ => hm i))

theorem atom_pattern_bound {H L : ℕ} [NeZero L] (hl : 10 * H < L)
    (A : Vertex → Finset ℕ) (hp : ∀ p ∈ used A, p.Prime) :
    |∑ v ∈ slab H (2*H) L, ∏ i : Vertex, atomTerm (A i) (zAt i v).val| ≤
      (L : ℝ)^4 * (∏ p ∈ used A, 4 / (p : ℝ)^2) +
        24 * (↑(∏ p ∈ used A, p) : ℝ) * (L : ℝ)^3 := by
  let D := ∏ p ∈ used A, p
  have hd : 0 < D := prod_pos fun p h => (hp p h).pos
  apply slab_average hl hd (fun v => ∏ i : Vertex, atomTerm (A i) (zAt i v).val)
  · intro v
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    rw [atomTerm, abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p h => ?_)
    have : NeZero p := ⟨(used_prime A hp i p h).ne_zero⟩
    exact atom_abs_le_one _
  · exact prod_nonneg fun _ _ => by positivity
  · intro v hv
    obtain ⟨a,b,c,d,hv'⟩ := shift_lift hl hv
    have eq := atom_crt A hp a b c d
    dsimp only at eq
    refine le_trans (le_of_eq (congrArg abs (Eq.trans ?_ eq))) ?_
    · refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
        sum_congr rfl fun h hh => sum_congr rfl fun k hk => ?_
      refine prod_congr rfl fun i _ => prod_congr rfl fun p _ => ?_
      rw [← hv' x (mem_range.mp hx) y (mem_range.mp hy) h (mem_range.mp hh) k (mem_range.mp hk) i,
          Int.cast_natCast]
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ (D : ℝ)^4 by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_prod, ← prod_attach (used A) (fun p => 4 / (p : ℝ)^2)]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ => ?_)
      have : NeZero p.val := ⟨(hp p.val p.property).ne_zero⟩
      apply localAtom_bound
      obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp p.property
      exact ⟨i, mem_filter.mpr ⟨hi,hpi⟩⟩

end BilateralAnchor
