import Mathlib
import Conjectures.Erdos.Ms19FormalGraph
import Conjectures.Erdos.Ms19SquareQuotient

namespace Ms19BranchChartsAux
open Polynomial

noncomputable section

private def F : ℕ → ℤ[X]
  | 0 => X
  | k + 1 => F k ^ 2 + X

private lemma size (k : ℕ) : (F k).Monic ∧ (F k).natDegree = 2 ^ k := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    have lt : (X : ℤ[X]).natDegree < (F k ^ 2).natDegree := by
      rw [natDegree_X, natDegree_pow, ih.2]
      have : 0 < 2 ^ k := by positivity
      omega
    rw [F]
    refine ⟨(ih.1.pow 2).add_of_left (degree_lt_degree lt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt lt, natDegree_pow, ih.2, pow_succ, mul_comm]

private lemma half : ¬ IsIntegral ℤ (1 / 2 : ℂ) := by
  intro h
  have hh : IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) := by push_cast; exact h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hh)
  have e : (z : ℚ) * 2 = 1 := by
    change (z : ℚ) = _ at hz
    rw [hz]
    norm_num
  have : z * 2 = 1 := by exact_mod_cast e
  omega

private lemma form (c : ℂ) (hc : IsIntegral ℤ c) (k : ℕ) :
    ∃ a u : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ u ∧
    aeval c (F k) = a ^ 2 + c ∧
    aeval c (derivative (F k)) = 1 + 2 * a * (1 + 2 * u) := by
  induction k with
  | zero => exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [F], by simp [F]⟩
  | succ k ih =>
    obtain ⟨a, u, ha, hu, hx, hy⟩ := ih
    have two : IsIntegral ℤ (2 : ℂ) := by
      simpa [one_add_one_eq_two] using (isIntegral_one (R := ℤ) (B := ℂ)).add isIntegral_one
    refine ⟨a ^ 2 + c, a * (1 + 2 * u), (ha.pow 2).add hc,
      ha.mul (isIntegral_one.add (two.mul hu)), ?_, ?_⟩
    · simp only [F, map_add, map_pow, aeval_X, hx]
    · have htwo : aeval c (2 : ℤ[X]) = (2 : ℂ) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [F, derivative_pow, hx, hy, htwo]
      ring

private lemma simple (k n : ℕ) (hn : 0 < n) (c : ℂ)
    (h : aeval c (F (k + n) + F k) = 0) :
    aeval c (derivative (F (k + n) + F k)) ≠ 0 := by
  have lt : (F k).natDegree < (F (k + n)).natDegree := by
    rw [(size k).2, (size (k + n)).2]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have hc : IsIntegral ℤ c := ⟨_, (size (k + n)).1.add_of_left (degree_lt_degree lt), h⟩
  obtain ⟨a, u, ha, hu, ax, ay⟩ := form c hc (k + n)
  obtain ⟨b, v, hb, hv, bx, by'⟩ := form c hc k
  intro d
  rw [map_add, ax, bx] at h
  rw [map_add, map_add, ay, by'] at d
  let w := a * u + b * v
  have hw : IsIntegral ℤ w := (ha.mul hu).add (hb.mul hv)
  have eq : 1 / 2 = a * b - c - (w + w) - (w ^ 2 + w ^ 2) := by
    dsimp [w]
    linear_combination h / 2 + (1 + 2 * (a * u + b * v) - a - b) * d / 4
  apply half
  rw [eq]
  exact (((ha.mul hb).sub hc).sub (hw.add hw)).sub ((hw.pow 2).add (hw.pow 2))

private lemma value (k : ℕ) (c : ℂ) :
    aeval c (F k) = (fun z : ℂ => z ^ 2 + c)^[k + 1] 0 := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [F, map_add, map_pow, aeval_X, ih, Function.iterate_succ_apply' _ (k + 1)]

private lemma degree_sum (k n : ℕ) (hn : 0 < n) :
    (F (k + n) + F k).natDegree = 2 ^ (k + n) := by
  have lt : (F k).natDegree < (F (k + n)).natDegree := by
    rw [(size k).2, (size (k + n)).2]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  rw [natDegree_add_eq_left_of_natDegree_lt lt, (size (k + n)).2]

open Function
open scoped Classical

private def fquad (c z : ℂ) := z ^ 2 + c
private def periodCrit (k : ℕ) (c : ℂ) := minimalPeriod (fquad c) (-aeval c (F k))
private def Hpoly (k n : ℕ) := (F (k + n) + F k).map (algebraMap ℤ ℂ)
private def parameters (k n : ℕ) := (Hpoly k n).roots.toFinset
private def exactSet (k n : ℕ) := (parameters k n).filter fun c => periodCrit k c = n

private lemma degreeH (k n : ℕ) (hn : 0 < n) : (Hpoly k n).natDegree = 2 ^ (k + n) := by
  rw [Hpoly, natDegree_map_eq_of_injective (by exact Int.cast_injective), degree_sum k n hn]

private lemma separableH (k n : ℕ) (hn : 0 < n) : (Hpoly k n).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro c
  simp only [Hpoly, coe_aeval_eq_eval, derivative_map, eval_map]
  exact or_iff_not_imp_left.mpr fun h => simple k n hn c (not_not.mp h)

private lemma cardParameters (k n : ℕ) (hn : 0 < n) :
    (parameters k n).card = 2 ^ (k + n) := by
  rw [parameters, Multiset.toFinset_card_of_nodup (nodup_roots (separableH k n hn)),
      IsAlgClosed.card_roots_eq_natDegree, degreeH k n hn]

private lemma memParameters (k n : ℕ) (hn : 0 < n) (c : ℂ) :
    c ∈ parameters k n ↔ periodCrit k c ∣ n := by
  have ne : Hpoly k n ≠ 0 := by
    intro h
    have hh := degreeH k n hn
    rw [h, natDegree_zero] at hh
    exact (by positivity : 0 < (2 : ℕ) ^ (k + n)).ne hh
  rw [parameters, Multiset.mem_toFinset, mem_roots ne, IsRoot.def, Hpoly, eval_map]
  change aeval c (F (k + n) + F k) = 0 ↔ _
  rw [map_add, periodCrit, ← isPeriodicPt_iff_minimalPeriod_dvd, value, value]
  change _ ↔ (fquad c)^[n] (-((fquad c)^[k + 1] 0)) = -((fquad c)^[k + 1] 0)
  rw [show k + n + 1 = n + (k + 1) by omega, iterate_add_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply, iterate_succ_apply (fquad c) m (-_)]
  simp [fquad]
  rfl

private lemma memExact (k n : ℕ) (hn : 0 < n) (c : ℂ) :
    c ∈ exactSet k n ↔ periodCrit k c = n := by
  rw [exactSet, Finset.mem_filter, memParameters k n hn]
  exact and_iff_right_of_imp fun h => h ▸ dvd_refl _

private lemma count (k n : ℕ) (hn : 0 < n) :
    ((exactSet k n).card : ℤ) =
      ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n / j) * (2 : ℤ) ^ (k + j) := by
  have total : ∀ m > 0, ∑ j ∈ Nat.divisors m, ((exactSet k j).card : ℤ) = 2 ^ (k + m) := by
    intro m hm
    have maps : Set.MapsTo (periodCrit k) (parameters k m : Set ℂ) (m.divisors : Set ℕ) :=
      fun c hc => Nat.mem_divisors.mpr ⟨(memParameters k m hm c).mp hc, hm.ne'⟩
    have eq : ∑ j ∈ m.divisors, (exactSet k j).card = 2 ^ (k + m) := by
      rw [← cardParameters k m hm, Finset.card_eq_sum_card_fiberwise maps]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ext c
      rw [memExact k j (Nat.pos_of_mem_divisors hj), Finset.mem_filter, memParameters k m hm]
      exact (and_iff_right_of_imp fun e => e.symm ▸ (Nat.mem_divisors.mp hj).1).symm
    exact_mod_cast eq
  have inv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp total n hn
  simp only [Int.cast_id] at inv
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i : ℤ) * 2 ^ (k + j))] at inv
  exact inv.symm

private lemma critical_count (k n : ℕ) (hn : 0 < n) :
    ∃ A : Finset ℂ, (∀ a : ℂ,
      (a ∈ A ↔ Function.minimalPeriod (fun z : ℂ => z ^ 2 + a)
        (-((fun z : ℂ => z ^ 2 + a)^[k + 1] 0)) = n)) ∧
      (A.card : ℤ) = ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n / j) * (2 : ℤ) ^ (k + j) ∧
      ∀ a ∈ A, aeval a (F (k + n) + F k) = 0 ∧
        aeval a (derivative (F (k + n) + F k)) ≠ 0 ∧
        ∀ j : ℕ, 0 < j → j < n → aeval a (F (k + j) + F k) ≠ 0 := by
  refine ⟨exactSet k n, ?_, count k n hn, ?_⟩
  · intro a
    rw [memExact k n hn, periodCrit, value]
    rfl
  intro a ha
  have aux (j : ℕ) (hj : 0 < j) :
      aeval a (F (k + j) + F k) = 0 ↔ n ∣ j := by
    have hne : Hpoly k j ≠ 0 := fun h => by
      have hd := degreeH k j hj
      rw [h, natDegree_zero] at hd
      exact (by positivity : 0 < (2 : ℕ) ^ (k + j)).ne hd
    have he := memParameters k j hj a
    rw [(memExact k n hn a).mp ha, parameters, Multiset.mem_toFinset, mem_roots hne,
        IsRoot.def, Hpoly, eval_map] at he
    exact he
  have hz := (aux n hn).mpr (dvd_refl _)
  exact ⟨hz, simple k n hn a hz, fun j hj lt h => (Nat.not_le_of_lt lt)
    (Nat.le_of_dvd hj ((aux j hj).mp h))⟩

private abbrev M := MvPowerSeries (Fin 2) ℂ
private abbrev S := PowerSeries ℂ
private abbrev e1 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 1

private lemma antidiagonal_e1 :
    Finset.HasAntidiagonal.antidiagonal e1 = {(0, e1), (e1, 0)} := by
  ext ⟨u, v⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro huv
    have h0 : u 0 + v 0 = 0 := by
      have := DFunLike.congr_fun huv 0
      simpa [e1] using this
    have h1 : u 1 + v 1 = 1 := by
      have := DFunLike.congr_fun huv 1
      simpa [e1] using this
    have hu0 : u 0 = 0 := by omega
    have hv0 : v 0 = 0 := by omega
    rcases (show (u 1 = 0 ∧ v 1 = 1) ∨ (u 1 = 1 ∧ v 1 = 0) by omega) with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · left
      constructor
      · ext i; fin_cases i <;> simp [hu0, hu1]
      · ext i; fin_cases i <;> simp [e1, hv0, hv1]
    · right
      constructor
      · ext i; fin_cases i <;> simp [e1, hu0, hu1]
      · ext i; fin_cases i <;> simp [hv0, hv1]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma coeff_e1_mul (f g : M) :
    MvPowerSeries.coeff e1 (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff e1 g +
      MvPowerSeries.coeff e1 f * MvPowerSeries.constantCoeff g := by
  rw [MvPowerSeries.coeff_mul, antidiagonal_e1]
  have hne : ((0 : Fin 2 →₀ ℕ), e1) ≠ (e1, (0 : Fin 2 →₀ ℕ)) := by
    intro h
    have := DFunLike.congr_fun (congrArg Prod.fst h) 1
    simp [e1] at this
  rw [Finset.sum_pair hne]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_e1_sq (f : M) :
    MvPowerSeries.coeff e1 (f ^ 2) =
      2 * MvPowerSeries.constantCoeff f * MvPowerSeries.coeff e1 f := by
  rw [sq, coeff_e1_mul]
  ring

private lemma coeff_e1_W : MvPowerSeries.coeff e1 (MvPowerSeries.X (0 : Fin 2) : M) = 0 := by
  rw [MvPowerSeries.coeff_X]
  have hne : e1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp [e1] at this
  simp [hne]

private lemma coeff_e1_C (a : ℂ) : MvPowerSeries.coeff e1 (MvPowerSeries.C a : M) = 0 := by
  rw [MvPowerSeries.coeff_C]
  have hne : e1 ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp [e1] at this
  simp [hne]

private lemma iter_coeffs (a : ℂ) (t : M)
    (ht0 : MvPowerSeries.constantCoeff t = 0)
    (ht1 : MvPowerSeries.coeff e1 t = 0) (k : ℕ) :
    let c : M := MvPowerSeries.C a + MvPowerSeries.X 1
    let g := fun z : M => z ^ 2 + c
    MvPowerSeries.constantCoeff (g^[k] (t + c)) = aeval a (F k) ∧
    MvPowerSeries.coeff e1 (g^[k] (t + c)) = aeval a (derivative (F k)) := by
  intro c g
  induction k with
  | zero =>
    constructor
    · simp [F, c, ht0]
    · simp [F, c, ht1, coeff_e1_C]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · simp only [g, map_add, map_pow, ih.1, c, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero, F, aeval_X]
    · rw [show g (g^[k] (t + c)) = (g^[k] (t + c)) ^ 2 + c from rfl, map_add, coeff_e1_sq,
        ih.1, ih.2]
      have htwo : aeval a (2 : ℤ[X]) = (2 : ℂ) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [c, coeff_e1_C, F, derivative_pow, htwo]

private lemma iter_neg_eq (c z : M) (j : ℕ) (hj : 0 < j) :
    (fun w : M => w ^ 2 + c)^[j] (-z) = (fun w : M => w ^ 2 + c)^[j] z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  simp

private lemma branch_params (k n : ℕ) (hn : 0 < n) :
    let W : M := MvPowerSeries.X 0
    let V : M := MvPowerSeries.X 1
    let f := fun (a z : ℂ) => z ^ 2 + a
    let period := fun (k : ℕ) (a : ℂ) =>
      Function.minimalPeriod (f a) (-((f a)^[k + 1] 0))
    let R := fun (k n : ℕ) (a : ℂ) (t : M) =>
      let c : M := MvPowerSeries.C a + V
      let g := fun z : M => z ^ 2 + c
      let y := g^[k] (t + c)
      g^[n] (-y) + y
    ∃ A : Finset ℂ, (∀ a : ℂ, (a ∈ A ↔ period k a = n)) ∧
      (A.card : ℤ) = ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n / j) * (2 : ℤ) ^ (k + j) ∧
      ∀ a ∈ A, ∀ t ∈ ({W, W ^ 2} : Set M),
        MvPowerSeries.constantCoeff (R k n a t) = 0 ∧
        MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (R k n a t) ≠ 0 ∧
        ∀ j : ℕ, 0 < j → j < n → IsUnit (R k j a t) := by
  intro W V f period R
  obtain ⟨A, hA_mem, hA_card, hA_prop⟩ := critical_count k n hn
  refine ⟨A, hA_mem, hA_card, ?_⟩
  intro a ha t ht
  obtain ⟨h0, h1, hshort⟩ := hA_prop a ha
  have ht0 : MvPowerSeries.constantCoeff t = 0 := by
    rcases ht with rfl | rfl <;> simp [W]
  have ht1 : MvPowerSeries.coeff e1 t = 0 := by
    rcases ht with rfl | rfl
    · exact coeff_e1_W
    · rw [coeff_e1_sq]
      simp [W]
  have hR_coeffs : ∀ j : ℕ, 0 < j →
      MvPowerSeries.constantCoeff (R k j a t) = aeval a (F (k + j) + F k) ∧
      MvPowerSeries.coeff e1 (R k j a t) = aeval a (derivative (F (k + j) + F k)) := by
    intro j hj
    let c : M := MvPowerSeries.C a + V
    let g := fun z : M => z ^ 2 + c
    have hR_eq : R k j a t = g^[k + j] (t + c) + g^[k] (t + c) := by
      dsimp only [R, c, g]
      rw [iter_neg_eq c _ j hj, ← Function.iterate_add_apply, Nat.add_comm]
    rw [hR_eq]
    have hkj := iter_coeffs a t ht0 ht1 (k + j)
    have hk := iter_coeffs a t ht0 ht1 k
    constructor
    · rw [map_add, hkj.1, hk.1, map_add]
    · rw [map_add, hkj.2, hk.2, derivative_add, map_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [(hR_coeffs n hn).1, h0]
  · rw [(hR_coeffs n hn).2]
    exact h1
  · intro j hj hjn
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, (hR_coeffs j hj).1]
    exact hshort j hj hjn

private lemma subst_iter_quad {a₁ a₂ : Fin 2 → S}
    (ha₁ : MvPowerSeries.HasSubst a₁) (ha₂ : MvPowerSeries.HasSubst a₂)
    (c₁ c₂ x₁ x₂ : M)
    (hc : MvPowerSeries.subst a₁ c₁ = MvPowerSeries.subst a₂ c₂)
    (hx : MvPowerSeries.subst a₁ x₁ = MvPowerSeries.subst a₂ x₂) :
    ∀ m : ℕ,
      MvPowerSeries.subst a₁ ((fun z => z ^ 2 + c₁)^[m] x₁) =
        MvPowerSeries.subst a₂ ((fun z => z ^ 2 + c₂)^[m] x₂)
  | 0 => hx
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [MvPowerSeries.subst_add ha₁, MvPowerSeries.subst_add ha₂,
      MvPowerSeries.subst_pow ha₁, MvPowerSeries.subst_pow ha₂,
      hc, subst_iter_quad ha₁ ha₂ c₁ c₂ x₁ x₂ hc hx m]

private lemma hasSubst_pair (a b : S)
    (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    MvPowerSeries.HasSubst (![a, b] : Fin 2 → S) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

private lemma pull_X_eq :
    PowerSeries.subst (PowerSeries.X ^ 2 : S) (PowerSeries.X : S) =
      (PowerSeries.X : S) ^ 2 := by
  have hsq : PowerSeries.HasSubst (PowerSeries.X ^ 2 : S) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    simp
  exact PowerSeries.subst_X hsq

private lemma constantCoeff_pull (b : S)
    (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.X ^ 2 : S) b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst_X_pow]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hb]
  · norm_num

private lemma ev_liftX0 {c : S} (hc : PowerSeries.constantCoeff c = 0) (h : S) :
    MvPowerSeries.subst (![PowerSeries.X, c] : Fin 2 → S)
      (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X (0 : Fin 2) : M)) h) = h := by
  have hX0 : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X (0 : Fin 2) : M)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X (0 : Fin 2)
  have hev : MvPowerSeries.HasSubst (![PowerSeries.X, c] : Fin 2 → S) :=
    hasSubst_pair PowerSeries.X c PowerSeries.constantCoeff_X hc
  rw [MvPowerSeries.subst_comp_subst_apply (R := ℂ) (S := ℂ) (T := ℂ) hX0 hev h]
  have hfun : (fun _ : Unit =>
      MvPowerSeries.subst (![PowerSeries.X, c] : Fin 2 → S) (MvPowerSeries.X (0 : Fin 2) : M)) =
      (MvPowerSeries.X : Unit → S) := by
    funext u
    have hX := MvPowerSeries.subst_X (R := ℂ) (S := ℂ) hev (0 : Fin 2)
    simpa [PowerSeries.X] using hX
  rw [hfun, MvPowerSeries.subst_self, id_eq]

private lemma subst_zero_eq {σ : Type*} {a : σ → S} :
    MvPowerSeries.subst a (0 : MvPowerSeries σ ℂ) = 0 := by
  simpa using (MvPowerSeries.subst_C (a := a) (0 : ℂ))

private lemma subst_neg_eq {σ : Type*} {a : σ → S} (ha : MvPowerSeries.HasSubst a)
    (g : MvPowerSeries σ ℂ) :
    MvPowerSeries.subst a (-g) = -MvPowerSeries.subst a g := by
  rw [← zero_sub, MvPowerSeries.subst_sub ha, subst_zero_eq, zero_sub]

end
end Ms19BranchChartsAux

theorem Conjectures.Erdos.Ms19BranchCharts : (by
  classical
  exact
    let M := MvPowerSeries (Fin 2) ℂ
    let S := PowerSeries ℂ
    let X : S := PowerSeries.X
    let ev := fun (b : S) (g : M) => MvPowerSeries.subst ![X,b] g
    let chart := fun (R : M) (b : S) => PowerSeries.constantCoeff b = 0 ∧
      Function.Surjective (ev b) ∧ ∀ g : M, (ev b g = 0 ↔ R ∣ g)
    let pull := fun h : S => PowerSeries.subst (X^2) h
    let sign := PowerSeries.rescale (-1 : ℂ)
    let W : M := MvPowerSeries.X 0
    let V : M := MvPowerSeries.X 1
    let f := fun (a z : ℂ) => z^2+a
    let period := fun (k : ℕ) (a : ℂ) =>
      Function.minimalPeriod (f a) (-((f a)^[k+1] 0))
    let R := fun (k n : ℕ) (a : ℂ) (t : M) =>
      let c : M := MvPowerSeries.C a + V
      let g := fun z : M => z^2+c
      let y := g^[k] (t+c)
      g^[n] (-y) + y
    ∀ k n : ℕ, 0 < n →
    ∃ A : Finset ℂ, (∀ a : ℂ, (a ∈ A ↔ period k a = n)) ∧
      (A.card : ℤ) = ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j) * (2 : ℤ)^(k+j) ∧
      ∀ a ∈ A, (∀ j : ℕ, 0 < j → j < n → IsUnit (R k j a W) ∧ IsUnit (R k j a (W^2))) ∧
        ∃ b : S, chart (R k n a W) b ∧ chart (R k n a (W^2)) (pull b) ∧
        PowerSeries.order (pull X) = 2 ∧
        (∀ h : S, (sign h = h ↔ ∃! u : S, pull u = h)) ∧
        ∀ g : M, MvPowerSeries.subst ![X^2,pull b] g = pull (ev b g)) := by
  classical
  intro M S X ev chart pull sign W V f period R k n hn
  obtain ⟨hpull_inj, hsign_ex, _, horder⟩ := Conjectures.Erdos.Ms19SquareQuotient
  obtain ⟨A, hA_mem, hA_card, hA_prop⟩ := Ms19BranchChartsAux.branch_params k n hn
  refine ⟨A, hA_mem, hA_card, ?_⟩
  intro a ha
  have hW := hA_prop a ha W (Or.inl rfl)
  have hW2 := hA_prop a ha (W ^ 2) (Or.inr rfl)
  refine ⟨fun j hj hjn => ⟨hW.2.2 j hj hjn, hW2.2.2 j hj hjn⟩, ?_⟩
  obtain ⟨b, ⟨hb0, hb_surj, hb_ker⟩, _⟩ :=
    Conjectures.Erdos.Ms19FormalGraph (R k n a W) hW.1 hW.2.1
  obtain ⟨b', ⟨hb'0, hb'_surj, hb'_ker⟩, _⟩ :=
    Conjectures.Erdos.Ms19FormalGraph (R k n a (W ^ 2)) hW2.1 hW2.2.1
  have hpb0 : PowerSeries.constantCoeff (pull b) = 0 :=
    Ms19BranchChartsAux.constantCoeff_pull b hb0
  have hX0 : PowerSeries.constantCoeff X = 0 := PowerSeries.constantCoeff_X
  have hX20 : PowerSeries.constantCoeff (X ^ 2) = 0 := by simp [X]
  have hs_pull : MvPowerSeries.HasSubst (fun _ : Unit => X ^ 2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hX20
  have hs_b : MvPowerSeries.HasSubst (![X, b] : Fin 2 → S) :=
    Ms19BranchChartsAux.hasSubst_pair X b hX0 hb0
  have hs_pb : MvPowerSeries.HasSubst (![X, pull b] : Fin 2 → S) :=
    Ms19BranchChartsAux.hasSubst_pair X (pull b) hX0 hpb0
  have hs_b' : MvPowerSeries.HasSubst (![X, b'] : Fin 2 → S) :=
    Ms19BranchChartsAux.hasSubst_pair X b' hX0 hb'0
  have hs_x2pb : MvPowerSeries.HasSubst (![X ^ 2, pull b] : Fin 2 → S) :=
    Ms19BranchChartsAux.hasSubst_pair (X ^ 2) (pull b) hX20 hpb0
  have hcompat : ∀ g : M, MvPowerSeries.subst ![X ^ 2, pull b] g = pull (ev b g) := by
    intro g
    have hcomp := MvPowerSeries.subst_comp_subst_apply
      (R := ℂ) (S := ℂ) (T := ℂ) hs_b hs_pull g
    have hfun : (fun i : Fin 2 =>
        MvPowerSeries.subst (fun _ : Unit => X ^ 2) (![X, b] i)) = ![X ^ 2, pull b] := by
      funext i
      fin_cases i
      · exact Ms19BranchChartsAux.pull_X_eq
      · rfl
    rw [hfun] at hcomp
    exact hcomp.symm
  have hev_upper : ev (pull b) (R k n a (W ^ 2)) = 0 := by
    have hc_eq :
        MvPowerSeries.subst (![X, pull b] : Fin 2 → S) (MvPowerSeries.C a + V) =
        MvPowerSeries.subst (![X ^ 2, pull b] : Fin 2 → S) (MvPowerSeries.C a + V) := by
      rw [MvPowerSeries.subst_add hs_pb, MvPowerSeries.subst_add hs_x2pb,
        MvPowerSeries.subst_C, MvPowerSeries.subst_C,
        MvPowerSeries.subst_X hs_pb, MvPowerSeries.subst_X hs_x2pb]
      rfl
    have ht_eq :
        MvPowerSeries.subst (![X, pull b] : Fin 2 → S) (W ^ 2) =
        MvPowerSeries.subst (![X ^ 2, pull b] : Fin 2 → S) W := by
      rw [MvPowerSeries.subst_pow hs_pb,
        MvPowerSeries.subst_X hs_pb, MvPowerSeries.subst_X hs_x2pb]
      rfl
    have hy_eq :
        MvPowerSeries.subst (![X, pull b] : Fin 2 → S)
          ((fun z : M => z ^ 2 + (MvPowerSeries.C a + V))^[k] (W ^ 2 + (MvPowerSeries.C a + V))) =
        MvPowerSeries.subst (![X ^ 2, pull b] : Fin 2 → S)
          ((fun z : M => z ^ 2 + (MvPowerSeries.C a + V))^[k] (W + (MvPowerSeries.C a + V))) :=
      Ms19BranchChartsAux.subst_iter_quad hs_pb hs_x2pb _ _ _ _ hc_eq
        (by rw [MvPowerSeries.subst_add hs_pb, MvPowerSeries.subst_add hs_x2pb, ht_eq, hc_eq]) k
    have hR_eq :
        ev (pull b) (R k n a (W ^ 2)) =
        MvPowerSeries.subst (![X ^ 2, pull b] : Fin 2 → S) (R k n a W) := by
      dsimp only [ev, R]
      rw [MvPowerSeries.subst_add hs_pb, MvPowerSeries.subst_add hs_x2pb, hy_eq]
      congr 1
      exact Ms19BranchChartsAux.subst_iter_quad hs_pb hs_x2pb _ _ _ _ hc_eq
        (by rw [Ms19BranchChartsAux.subst_neg_eq hs_pb, Ms19BranchChartsAux.subst_neg_eq hs_x2pb, hy_eq]) n
    rw [hR_eq, hcompat]
    have hzero : ev b (R k n a W) = 0 := (hb_ker (R k n a W)).mpr dvd_rfl
    rw [hzero]
    exact Ms19BranchChartsAux.subst_zero_eq
  have hpb_eq : pull b = b' := by
    let liftb' : M := MvPowerSeries.subst (fun _ : Unit => W) b'
    have hzero' : ev b' (V - liftb') = 0 := by
      dsimp only [ev]
      rw [MvPowerSeries.subst_sub hs_b', MvPowerSeries.subst_X hs_b',
        Ms19BranchChartsAux.ev_liftX0 hb'0 b']
      simp
    obtain ⟨q, hq⟩ := (hb'_ker (V - liftb')).mp hzero'
    have hsub : ev (pull b) (V - liftb') = pull b - b' := by
      dsimp only [ev]
      rw [MvPowerSeries.subst_sub hs_pb, MvPowerSeries.subst_X hs_pb,
        Ms19BranchChartsAux.ev_liftX0 hpb0 b']
      rfl
    have hmul : ev (pull b) (V - liftb') = 0 := by
      rw [hq]
      dsimp only [ev]
      rw [MvPowerSeries.subst_mul hs_pb]
      change ev (pull b) (R k n a (W ^ 2)) * ev (pull b) q = 0
      rw [hev_upper, zero_mul]
    exact sub_eq_zero.mp (hsub.symm.trans hmul)
  refine ⟨b, ⟨hb0, hb_surj, hb_ker⟩, hpb_eq ▸ ⟨hb'0, hb'_surj, hb'_ker⟩, horder, ?_, hcompat⟩
  intro h
  rw [hsign_ex h]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, hu, fun v hv => hpull_inj (hv.trans hu.symm)⟩
  · rintro ⟨u, hu, _⟩
    exact ⟨u, hu⟩
