import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRootCount
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Hecke
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.CubicCharacter
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.CellEstimates

/- PrimeTrace.PrimeTrace -/
section

open NumberField Finset Polynomial CMGold HeathBrown2001
open scoped Classical
noncomputable section
namespace CubicTrace

def traceWeight (p : ℕ) : ℝ :=
  if p.Prime ∧ 3 < p ∧ p % 3 = 1 then
    if ∃ u : ℕ, u < p ∧ (u ^ (3 : ℕ)) % p = 2 then
      -(2 / 3 : ℝ) * Real.log (p : ℝ)
    else (1 / 3 : ℝ) * Real.log (p : ℝ)
  else 0

def tracePhase (a : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)

theorem norm_tracePhase (a : ℝ) (n : ℕ) : ‖tracePhase a n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem cube_mod_iff {p : ℕ} (hp : 2 < p) :
    (∃ x : ZMod p, x ^ (3 : ℕ) = 2) ↔
      ∃ u : ℕ, u < p ∧ (u ^ (3 : ℕ)) % p = 2 := by
  have : NeZero p := ⟨by omega⟩
  have htwo : (2 : ZMod p).val = 2 := by
    simpa using (ZMod.val_natCast_of_lt hp)
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x.val, x.val_lt, ?_⟩
    rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, hx, htwo]
  · rintro ⟨u, _, hu⟩
    refine ⟨u, ZMod.val_injective p ?_⟩
    rw [← Nat.cast_pow, ZMod.val_natCast, hu, htwo]

theorem cubic_root_count_split {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : p % 3 = 1) :
    cubicRootCount p = if ∃ u : ℕ, u < p ∧ (u ^ (3 : ℕ)) % p = 2 then 3 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdiv
  have hprim : IsPrimitiveRoot (g : ZMod p) 3 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hg)
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) hd)
  have hf : (univ.filter (fun x : ZMod p => x ^ 3 = 2)) = nthRootsFinset 3 (2 : ZMod p) := by
    ext x
    rw [mem_nthRootsFinset (by decide : 0 < 3)]
    simp
  rw [cubicRootCount_eq_card, hf, nthRootsFinset,
    @Multiset.toFinset_card_of_nodup _ (Classical.decEq (ZMod p)) _ (hprim.nthRoots_nodup hne),
    hprim.card_nthRoots, cube_mod_iff (by omega : 2 < p)]
  split_ifs <;> rfl

theorem traceWeight_via_count {p : ℕ} (hp : p.Prime) :
    (traceWeight p : ℂ) =
      -(1 / 3 : ℂ) * (Real.log (p : ℝ) : ℂ) * ((cubicRootCount p : ℂ) - 1) := by
  by_cases he : p = 3
  · subst p
    simp [traceWeight, cubicRootCount_three]
  by_cases hm : p % 3 = 1
  · have h3 : 3 < p := by have := hp.two_le; omega
    rw [traceWeight, ite_eq_left ⟨hp, h3, hm⟩, cubic_root_count_split hp h3 hm]
    split_ifs <;> push_cast <;> ring
  · have h2 : p % 3 = 2 := by
      have hn : ¬ 3 ∣ p := by
        intro h
        rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
      omega
    rw [traceWeight, ite_eq_right (fun h => hm h.2.2), cubicRootCount_eq_one_of_mod_three_eq_two hp h2]
    simp

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem exists_eis_generator (I : Ideal (𝓞 K)) :
    ∃ z : EisInt, Ideal.span {eisIso K z} = I ∧ z.norm = (Ideal.absNorm I : ℤ) := by
  let := eisPID K
  obtain ⟨z, hz⟩ := (eisIso K).surjective (Submodule.IsPrincipal.generator I)
  have hi : Ideal.span {eisIso K z} = I := by
    rw [hz]
    exact Submodule.IsPrincipal.span_singleton_generator I
  refine ⟨z, hi, ?_⟩
  rw [← hi, eisIso_absNorm, Int.natCast_natAbs, abs_of_nonneg z.norm_nonneg]

theorem eis_primary_bij {n : ℕ} (hn : ¬3 ∣ n)
    (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ z : EisInt, z.IsPrimary → ξ (Ideal.span {eisIso K z}) = z.chi3) :
    qDirCoeff ξ n = chi3NormCoeff n := by
  have hn0 : n ≠ 0 := fun e => hn (e.symm ▸ dvd_zero 3)
  symm
  unfold qDirCoeff chi3NormCoeff
  refine sum_bij (fun z _ => Ideal.span {eisIso K z}) ?_ ?_ ?_ ?_
  · intro z hz
    have he : Ideal.absNorm (Ideal.span {eisIso K z}) = n := by
      rw [eisIso_absNorm, (mem_primaryNormSet_iff.mp hz).2, Int.natAbs_natCast]
    exact mem_idealLayer.mpr ⟨fun h => hn0 (he.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h)), he⟩
  · intro z hz w hw he
    obtain ⟨u, hu⟩ := (eisIso_span_eq_iff K z w).mp he
    exact (EisInt.eq_of_isPrimary_of_unit_mul (mem_primaryNormSet_iff.mp hw).1
      (mem_primaryNormSet_iff.mp hz).1 u.isUnit (hu.symm.trans (mul_comm _ _))).symm
  · intro I hI
    obtain ⟨z, hz, hzn⟩ := exists_eis_generator K I
    rw [(mem_idealLayer.mp hI).2] at hzn
    obtain ⟨u, hu, hp⟩ := exists_unit_mul_primary (z := z) (by omega)
    refine ⟨u * z, mem_primaryNormSet_iff.mpr ⟨hp, ?_⟩, ?_⟩
    · rw [EisInt.norm_mul, (EisInt.isUnit_iff_norm_eq_one _).mp hu, one_mul, hzn]
    · refine Eq.trans ((eisIso_span_eq_iff K _ _).mpr (show Associated (u * z) z from ?_)) hz
      obtain ⟨v, rfl⟩ := hu
      exact Associated.symm ⟨v, mul_comm _ _⟩
  · intro z hz
    exact (hξ z (mem_primaryNormSet_iff.mp hz).1).symm

theorem eis_dir_all (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ z : EisInt, z.IsPrimary → ξ (Ideal.span {eisIso K z}) = z.chi3)
    (hξ₀ : ∀ z : EisInt, 3 ∣ z.norm → ξ (Ideal.span {eisIso K z}) = 0)
    (n : ℕ) : qDirCoeff ξ n = chi3NormCoeff n := by
  by_cases hn : 3 ∣ n
  · have hs : primaryNormSet n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzp, hzn⟩ := mem_primaryNormSet_iff.mp hz
      have := norm_mod_three_of_primary hzp
      omega
    rw [chi3NormCoeff, hs, sum_empty, qDirCoeff]
    refine sum_eq_zero fun I hI => ?_
    obtain ⟨z, hz, hzn⟩ := exists_eis_generator K I
    rw [(mem_idealLayer.mp hI).2] at hzn
    rw [← hz]
    exact hξ₀ z (by omega)
  · exact eis_primary_bij K hn ξ hξ

omit [IsCyclotomicExtension {3} ℚ K] in
theorem qPrimeCoeff_of_prime (ξ : Ideal (𝓞 K) →*₀ ℂ) {p : ℕ} (hp : p.Prime) :
    qPrimeCoeff ξ p = (Real.log (p : ℝ) : ℂ) * qDirCoeff ξ p := by
  rw [qPrimeCoeff, qDirCoeff, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  have hn := (mem_idealLayer.mp hI).2
  have hprime : Prime I := by
    apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
    apply Ideal.irreducible_of_irreducible_absNorm
    rw [hn]
    exact (Nat.prime_iff.mp hp).irreducible
  rw [vm_prime hprime, hn]

theorem qDirCoeff_eq_chi3NormCoeff (n : ℕ) : qDirCoeff (ξ₃ K) n = chi3NormCoeff n :=
  eis_dir_all K (ξ₃ K) (fun _ h => ξ₃_primary K h) (fun _ h => ξ₃_ramified K h) n

theorem qDirCoeff_prime {p : ℕ} (_hp : p.Prime) (_hp5 : 5 ≤ p) :
    qDirCoeff (ξ₃ K) p = chi3NormCoeff p :=
  qDirCoeff_eq_chi3NormCoeff K p

theorem chi3NormCoeff_three : chi3NormCoeff 3 = 0 := by
  have hs : primaryNormSet 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzp, hzn⟩ := mem_primaryNormSet_iff.mp hz
    have := norm_mod_three_of_primary hzp
    omega
  rw [chi3NormCoeff, hs, sum_empty]

theorem qDirCoeff_via_roots {p : ℕ} (hp : p.Prime) :
    qDirCoeff (ξ₃ K) p = (cubicRootCount p : ℂ) - 1 := by
  rw [qDirCoeff_eq_chi3NormCoeff]
  by_cases hp5 : 5 ≤ p
  · rw [cubicRootCount_eq_one_add_chi3NormCoeff hp hp5, add_sub_cancel_left]
  have h2 := hp.two_le
  interval_cases p
  · rw [chi3NormCoeff_eq_zero_of_mod_three_eq_two (by decide), cubicRootCount_two]
    norm_num
  · rw [chi3NormCoeff_three, cubicRootCount_three]
    norm_num
  · exact absurd hp (by decide)

theorem traceWeight_eq (n : ℕ) :
    (traceWeight n : ℂ) = if n.Prime then -(1 / 3 : ℂ) * qPrimeCoeff (ξ₃ K) n else 0 := by
  by_cases hn : n.Prime
  · rw [ite_eq_left hn, qPrimeCoeff_of_prime K _ hn, qDirCoeff_via_roots K hn,
      traceWeight_via_count hn, mul_assoc]
  · simp [traceWeight, hn]

theorem trace_sum_eq (X : ℕ) (a : ℝ) :
    ∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n =
      -(1 / 3 : ℂ) * ∑ n ∈ (range (X + 1)).filter Nat.Prime,
        qPrimeCoeff (ξ₃ K) n * tracePhase a n := by
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [traceWeight_eq K]
  split_ifs <;> simp only [zero_mul, mul_assoc]

theorem trace_sum_eq_Icc (X : ℕ) (a : ℝ) :
    ∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n =
      -(1 / 3 : ℂ) * ∑ n ∈ (Icc 1 X).filter Nat.Prime,
        qPrimeCoeff (ξ₃ K) n * tracePhase a n := by
  have hs : (range (X + 1)).filter Nat.Prime = (Icc 1 X).filter Nat.Prime := by
    ext n
    rw [mem_filter, mem_filter, mem_range, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, by omega⟩, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  rw [trace_sum_eq K, hs]

def traceCharacterBound : ℝ := 1 + (((univ : Finset (DirichletCharacter ℂ 3)).erase 1).card : ℝ)

theorem traceCharacterBound_pos : 0 < traceCharacterBound := by
  unfold traceCharacterBound
  positivity

theorem qPrimeCoeff_vonMangoldt (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qPrimeCoeff ξ n‖ ≤ traceCharacterBound * ArithmeticFunction.vonMangoldt n := by
  let E := (univ : Finset (DirichletCharacter ℂ 3)).erase 1
  have hE : ‖1 + ∑ χ ∈ E, χ (n : ZMod 3)‖ ≤ traceCharacterBound := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ _χ ∈ E, (1 : ℝ) := sum_le_sum fun χ _ => χ.norm_le_one _
      _ = (E.card : ℝ) := by simp
  have h0 : 0 ≤ ∑ I ∈ idealLayer K n, vm I := sum_nonneg fun I _ => vm_nonneg I
  calc
    ‖qPrimeCoeff ξ n‖ ≤ ∑ I ∈ idealLayer K n, ‖(vm I : ℂ) * ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ I ∈ idealLayer K n, vm I := by
      refine sum_le_sum fun I _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg I)]
      exact mul_le_of_le_one_right (vm_nonneg I) (hξ I)
    _ = ‖∑ I ∈ idealLayer K n, (vm I : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    _ ≤ _ := by
      rw [sum_idealLayer_vm_eq K 3 n, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_right hE ArithmeticFunction.vonMangoldt_nonneg

theorem trace_sum_difference (X : ℕ) (a : ℝ) :
    (∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n) +
      (1 / 3 : ℂ) * (∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * tracePhase a n) =
    (1 / 3 : ℂ) * ∑ n ∈ Icc 1 X with ¬ n.Prime,
      qPrimeCoeff (ξ₃ K) n * tracePhase a n := by
  rw [trace_sum_eq_Icc K, ← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime
    (fun n => qPrimeCoeff (ξ₃ K) n * tracePhase a n)]
  ring

theorem trace_sum_error_sqrt :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, ∀ a : ℝ,
      ‖(∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n) +
        (1 / 3 : ℂ) * (∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * tracePhase a n)‖ ≤
        C * Real.sqrt (X : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max 1 (traceCharacterBound * C), le_max_left _ _, fun X a => ?_⟩
  rw [trace_sum_difference K X a, norm_mul]
  have hc : ‖(1 / 3 : ℂ)‖ ≤ 1 := by norm_num
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 X with ¬ n.Prime, traceCharacterBound * ArithmeticFunction.vonMangoldt n := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, norm_tracePhase, mul_one]
      exact qPrimeCoeff_vonMangoldt K (ξ₃ K) (norm_ξ₃_le K) n
    _ = traceCharacterBound * (Chebyshev.psi X - Chebyshev.theta X) := by
      rw [← mul_sum, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
        show Icc 1 X = Ioc 0 X from Icc_succ_left_eq_Ioc _ _]
    _ ≤ traceCharacterBound * (C * Real.sqrt X) :=
      mul_le_mul_of_nonneg_left (hC _) traceCharacterBound_pos.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

theorem trace_sum_error :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ a : ℝ,
      ‖(∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n) +
        (1 / 3 : ℂ) * (∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * tracePhase a n)‖ ≤
        C * (X : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := trace_sum_error_sqrt K
  refine ⟨C, hC, fun X hX a => (h X a).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)

end CubicTrace
end

end

/- DiskBridge.DiskBridge -/
section

open HeathBrown2001 Finset

noncomputable section
namespace CubicTrace

private lemma disk_coordinate_bounds {z : EisInt} {M : ℕ}
    (hz : z.norm ≤ (M : ℤ) ^ 16) :
    z.a ∈ Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8) ∧
    z.b ∈ Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8) := by
  have hb : 0 ≤ 2 * (M : ℤ) ^ 8 := by positivity
  have he : (2 * (M : ℤ) ^ 8) ^ 2 = 4 * (M : ℤ) ^ 16 := by ring
  have aux (x : ℤ) (hx : 3 * x ^ 2 ≤ 4 * (M : ℤ) ^ 16) :
      x ∈ Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8) := by
    rw [mem_Icc, ← abs_le, ← abs_of_nonneg hb, ← sq_le_sq]
    nlinarith [sq_nonneg x]
  unfold EisInt.norm at hz
  exact ⟨aux _ (by nlinarith [sq_nonneg (z.a - 2 * z.b)]),
    aux _ (by nlinarith [sq_nonneg (2 * z.a - z.b)])⟩

private lemma disk_nonzero_of_primary {z : EisInt} (hz : z.IsPrimary) :
    0 < z.norm := by
  refine lt_of_le_of_ne z.norm_nonneg ?_
  intro he
  have hzero := z.norm_eq_zero_iff.mp he.symm
  subst z
  exact (by decide : ¬ EisInt.IsPrimary 0) hz

theorem chi3_sum_eq_disk (M X : ℕ) (a : ℝ) (_hM : 1 ≤ M) (hX : X ≤ M ^ 16) :
    ∑ n ∈ Icc 1 X, chi3NormCoeff n *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      cubicDisk M X a := by
  let J := Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8)
  let e := fun p : ℤ × ℤ => (⟨p.2, p.1⟩ : EisInt)
  let S := (J ×ˢ J).image e
  let F := fun z : EisInt => cubicCell X a z.a z.b
  have hsub : (Icc 1 X).biUnion primaryNormSet ⊆ S := by
    intro z hz
    obtain ⟨n, hn, hzn⟩ := mem_biUnion.mp hz
    have hnM := (mem_Icc.mp hn).2.trans hX
    have hnorm : z.norm ≤ (M : ℤ) ^ 16 := by
      rw [(mem_primaryNormSet_iff.mp hzn).2]
      exact_mod_cast hnM
    obtain ⟨ha, hb⟩ := disk_coordinate_bounds hnorm
    exact mem_image.mpr ⟨(z.b, z.a), mem_product.mpr ⟨hb, ha⟩, rfl⟩
  have hinj : Function.Injective e := by
    intro u v huv
    exact Prod.ext (congrArg EisInt.b huv) (congrArg EisInt.a huv)
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ z ∈ primaryNormSet n, F z := by
      refine sum_congr rfl fun n hn => ?_
      rw [chi3NormCoeff, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      have he := (mem_primaryNormSet_iff.mp hz).2
      have hle : z.norm ≤ (X : ℤ) := by
        rw [he]
        exact_mod_cast (mem_Icc.mp hn).2
      have he' : (z.norm : ℝ) = (n : ℝ) := by rw [he]; norm_cast
      change _ = if z.norm ≤ (X : ℤ) then
        z.chi3 * Complex.exp (((2 * Real.pi * a * (z.norm : ℝ) : ℝ) : ℂ) * Complex.I) else 0
      rw [ite_eq_left hle, he']
    _ = ∑ z ∈ (Icc 1 X).biUnion primaryNormSet, F z := by
      symm
      apply sum_biUnion
      intro i _ j _ hij
      refine disjoint_left.mpr fun z hi hj => hij ?_
      exact Int.ofNat_inj.mp ((mem_primaryNormSet_iff.mp hi).2.symm.trans
        (mem_primaryNormSet_iff.mp hj).2)
    _ = ∑ z ∈ S, F z := by
      apply sum_subset hsub
      intro z _ hz
      change (if z.norm ≤ (X : ℤ) then z.chi3 *
        Complex.exp (((2 * Real.pi * a * (z.norm : ℝ) : ℝ) : ℂ) * Complex.I) else 0) = 0
      split_ifs with h
      · by_cases hp : z.IsPrimary
        · have hpos := disk_nonzero_of_primary hp
          exact (hz (mem_biUnion.mpr ⟨z.norm.toNat, mem_Icc.mpr (by omega),
            mem_primaryNormSet_iff.mpr ⟨hp, by omega⟩⟩)).elim
        · rw [EisInt.chi3, ite_eq_right hp, zero_mul]
      · rfl
    _ = cubicDisk M X a := by
      rw [show S = (J ×ˢ J).image e from rfl, sum_image hinj.injOn, sum_product]
      rfl

end CubicTrace
end

end

/- EisIso.Lattice -/
section

open NumberField Finset CMGold

noncomputable section
namespace CubicTrace
namespace Lattice

theorem disk_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ M X : ℕ, 1 ≤ M → X ≤ M ^ 16 → ∀ a : ℝ,
      ‖cubicDisk M X a‖ ≤ A * (M : ℝ)^15 := by
  obtain ⟨C, hC, hrow⟩ := weyl_row_bound
  refine ⟨max 16920 (5 * C), by positivity, ?_⟩
  intro M X hM hX a
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le a
    (by positivity : 0 < M ^ 12)
  have hq : 0 < r.den := r.den_pos
  have ha : |a - (r.num : ℝ) / r.den| ≤ 1 / ((r.den : ℝ) * (M : ℝ)^12) := by
    rw [Rat.cast_def] at hr
    refine hr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    push_cast
    nlinarith only [show 0 ≤ (r.den : ℝ) by positivity]
  rcases le_total r.den (M ^ 4) with hsmall | hlarge
  · exact (major_bound hM hq hsmall ha).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · unfold cubicDisk
    calc
      _ ≤ ∑ _y ∈ side M, C * (M : ℝ)^7 :=
        norm_sum_le_of_le _ (fun y _ => hrow M X r.den r.num y a hM hX hlarge hden r.reduced ha)
      _ = ((side M).card : ℝ) * (C * (M : ℝ)^7) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 5 * (M : ℝ)^8 * (C * (M : ℝ)^7) :=
        mul_le_mul_of_nonneg_right (side_count hM) (by positivity)
      _ = (5 * C) * (M : ℝ)^15 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma choose_scale (X : ℕ) (hX : 1 ≤ X) :
    ∃ M : ℕ, 1 ≤ M ∧ X ≤ M ^ 16 ∧
      (M : ℝ)^15 ≤ 2^15 * (X : ℝ) ^ (15 / 16 : ℝ) := by
  let t := (X : ℝ) ^ (1 / 16 : ℝ)
  let M := ⌈t⌉₊
  have h₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ht : 1 ≤ t := Real.one_le_rpow h₁ (by norm_num)
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hm : t ≤ (M : ℝ) := Nat.le_ceil _
  refine ⟨M, by exact_mod_cast ht.trans hm, ?_, ?_⟩
  · have h : (X : ℝ) ≤ (M : ℝ)^16 := by
      have hu := pow_le_pow_left₀ ht₀ hm 16
      unfold t at hu
      rw [← Real.rpow_mul_natCast (by positivity), show (1 / 16 : ℝ) * ((16 : ℕ) : ℝ) = 1 by
        norm_num, Real.rpow_one] at hu
      exact hu
    exact_mod_cast h
  · have hu : (M : ℝ) ≤ 2 * t := by
      have hs : (M : ℝ) < t + 1 := Nat.ceil_lt_add_one ht₀
      linarith only [hs, ht]
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ (M : ℝ)) hu 15).trans ?_
    rw [mul_pow, show t ^ 15 = (X : ℝ) ^ (15 / 16 : ℝ) by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num]

end Lattice

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem cubic_additive_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ a : ℝ,
      ‖∑ n ∈ Icc 1 X, qDirCoeff (ξ₃ K) n *
        Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (X : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨A, hA, hdisk⟩ := Lattice.disk_bound
  refine ⟨A * 2^15, by positivity, ?_⟩
  intro X hX a
  obtain ⟨M, hM, hm, hc⟩ := Lattice.choose_scale X hX
  simp only [qDirCoeff_eq_chi3NormCoeff]
  rw [chi3_sum_eq_disk M X a hM hm, mul_assoc A]
  exact (hdisk M X hM hm a).trans (mul_le_mul_of_nonneg_left hc hA.le)

end CubicTrace
end

end
