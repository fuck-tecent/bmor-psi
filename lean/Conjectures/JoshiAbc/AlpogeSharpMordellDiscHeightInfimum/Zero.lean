import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.F2a
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.F2b
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Sym
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Rel
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Cusp
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Norm

/-!
DL 块 F2b-(iii)：Ψ 的公共零点只有原点。路线见 scratch/DL/plan.md §8、§9。

设 val 是零点，L := F(val 的值) ⊆ F̄（有限、可分）。s := val none。
- s = 0：shiftSeries 在 s = 0 处是多项式 P = 1 + Σ d̃_n X^{p−n}、Q = 1 + Σ ẽ_n X^{q−n}。
  在 W = L[t⁻¹] 上用 DLRel.exists_plane_relation 得到关系，ps_relation + gamma_eq_rec ⇒ γ = Ψ(val) = 0，
  于是 Q^p = P^q。1 ∉ Nset ⇒ P 的 X^{p−1} 系数为 0；用 DLCusp.cusp_poly 得 P = 1、Q 为常数 ⇒ d̃ = ẽ = 0。
- s ≠ 0：shiftSeries(s, d̃) = rescale s (shiftSeries(1, d̃′))，其中 d̃′_n = d̃_n s^{n−p}。后者是
  a′ = b_p + Σ d̃′_n b_n（系数映到 L）的 powerSeriesPart。在 W = (L ⊗ U 的像) 上用 Rel 得到关系，缩放后
  gamma_eq_rec ⇒ γ = 0 ⇒ b′^p = a′^q ⇒ z = b′/a′ 满足 z^p = a′，在 W 上整 ⇒ z ∈ W（DLNorm.tensor_normal，
  κ = 逐系数 algebraMap）⇒ W 有阶 −1 的元素 ⇒（DLF2b 的保阶基）U 有阶 −1 的元素，与 h1 矛盾。
-/

namespace DNUZ

noncomputable section

open DLF2a DLSym DLF2b PowerSeries

theorem psp_eq {E : Type} [Field E] {x : LaurentSeries E} {k₀ : ℕ} (ho : x.order = -(k₀ : ℤ))
    {P : E⟦X⟧} (hP : ∀ k : ℕ, coeff k P = x.coeff ((k : ℤ) - k₀)) : x.powerSeriesPart = P := by
  ext k
  rw [LaurentSeries.powerSeriesPart_coeff, hP, ho]
  congr 1; ring

variable {F : Type} [Field F]

theorem shift_const {E : Type} [Field E] [Algebra F E] (k₀ : ℕ) (I : Finset ℕ)
    (hI : ∀ n ∈ I, n < k₀) (c : ℕ → ℤ → F) (hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hck : c k₀ (-(k₀ : ℤ)) = 1) (s : E) (coef : I → E) :
    constantCoeff (shiftSeries k₀ I c s coef) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [shiftSeries, coeff_mk, Nat.cast_zero, zero_sub, pow_zero, mul_one, hck, map_one]
  rw [Finset.sum_eq_zero]
  · simp
  · intro n _
    rw [hclt n.1 _ (by have := hI n.1 n.2; omega), map_zero, mul_zero, zero_mul]

theorem shift_rescale {E : Type} [Field E] [Algebra F E] (k₀ : ℕ) (I : Finset ℕ)
    (hI : ∀ n ∈ I, n < k₀) (c : ℕ → ℤ → F) (hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    {s : E} (hs : s ≠ 0) (coef : I → E) :
    rescale s (shiftSeries k₀ I c 1 (fun n => coef n / s ^ (k₀ - n.1))) =
      shiftSeries k₀ I c s coef := by
  ext k
  rw [coeff_rescale]
  simp only [shiftSeries, coeff_mk, one_pow, mul_one]
  rw [mul_add, Finset.mul_sum, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn := hI n.1 n.2
  by_cases hk : k₀ ≤ k + n.1
  · have : s ^ k = s ^ (k + n.1 - k₀) * s ^ (k₀ - n.1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp
  · rw [hclt n.1 _ (by omega), map_zero]
    ring

/-- s = 0 时的多项式。 -/
def poly0 {E : Type} [Field E] (k₀ : ℕ) (I : Finset ℕ) (coef : I → E) : Polynomial E :=
  1 + ∑ n ∈ I.attach, Polynomial.C (coef n) * Polynomial.X ^ (k₀ - n.1)

theorem poly0_coeff {E : Type} [Field E] (k₀ : ℕ) (I : Finset ℕ) (coef : I → E) (k : ℕ) :
    (poly0 k₀ I coef).coeff k =
      (if k = 0 then 1 else 0) + ∑ n ∈ I.attach, if k = k₀ - n.1 then coef n else 0 := by
  rw [poly0, Polynomial.coeff_add, Polynomial.coeff_one, ← Polynomial.lcoeff_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]

theorem shift_zero {E : Type} [Field E] [Algebra F E] (k₀ : ℕ) (I : Finset ℕ)
    (hI : ∀ n ∈ I, n < k₀) (c : ℕ → ℤ → F) (hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hck : c k₀ (-(k₀ : ℤ)) = 1) (hcn : ∀ n ∈ I, c n (-(n : ℤ)) = 1) (coef : I → E) :
    shiftSeries k₀ I c (0 : E) coef = (poly0 k₀ I coef : E⟦X⟧) := by
  ext k
  rw [Polynomial.coeff_coe, poly0_coeff]
  simp only [shiftSeries, coeff_mk, zero_pow_eq]
  congr 1
  · split_ifs with h
    · subst h; simp [hck]
    · simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    have hn := hI n.1 n.2
    by_cases h1 : k = k₀ - n.1
    · have h2 : k + n.1 - k₀ = 0 := by omega
      have h3 : ((k : ℤ) - k₀) = -(n.1 : ℤ) := by omega
      rw [if_pos h2, if_pos h1, h3, hcn n.1 n.2]; simp
    · rw [if_neg h1]
      by_cases h2 : k + n.1 - k₀ = 0
      · rw [if_pos h2, hclt n.1 _ (by omega)]; simp
      · rw [if_neg h2]; simp

/-- t⁻¹。 -/
def tinv (E : Type) [Field E] : LaurentSeries E := HahnSeries.single (-1 : ℤ) (1 : E)

theorem aeval_tinv_coeff {E : Type} [Field E] (f : Polynomial E) (m : ℤ) :
    (Polynomial.aeval (tinv E) f).coeff m = if m ≤ 0 then f.coeff (-m).toNat else 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, HahnSeries.coeff_add, hf, hg, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial k a =>
    rw [Polynomial.aeval_monomial, tinv, HahnSeries.single_pow, one_pow, DNUN.alg_eq_C,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single,
      Polynomial.coeff_monomial, smul_eq_mul]
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    by_cases h : m = -(k : ℤ)
    · subst h; simp
    · rw [if_neg h, mul_zero]
      by_cases h1 : m ≤ 0
      · rw [if_pos h1, Finsupp.single_apply, if_neg (by omega)]
      · rw [if_neg h1]

/-- 反转多项式 X^k₀ + Σ coef_n X^n。 -/
def revPoly {E : Type} [Field E] (k₀ : ℕ) (I : Finset ℕ) (coef : I → E) : Polynomial E :=
  Polynomial.X ^ k₀ + ∑ n ∈ I.attach, Polynomial.C (coef n) * Polynomial.X ^ n.1

theorem revPoly_coeff {E : Type} [Field E] (k₀ : ℕ) (I : Finset ℕ) (coef : I → E) (j : ℕ) :
    (revPoly k₀ I coef).coeff j =
      (if j = k₀ then 1 else 0) + ∑ n ∈ I.attach, if j = n.1 then coef n else 0 := by
  rw [revPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]

theorem rev_facts {E : Type} [Field E] (k₀ : ℕ) (I : Finset ℕ) (hI : ∀ n ∈ I, n < k₀)
    (coef : I → E) :
    (Polynomial.aeval (tinv E) (revPoly k₀ I coef)).order = -(k₀ : ℤ) ∧
    (Polynomial.aeval (tinv E) (revPoly k₀ I coef)).leadingCoeff = 1 ∧
    (Polynomial.aeval (tinv E) (revPoly k₀ I coef)).powerSeriesPart =
      (poly0 k₀ I coef : E⟦X⟧) := by
  set a := Polynomial.aeval (tinv E) (revPoly k₀ I coef) with ha
  have hc1 : a.coeff (-(k₀ : ℤ)) = 1 := by
    rw [ha, aeval_tinv_coeff, if_pos (by omega), neg_neg, Int.toNat_natCast, revPoly_coeff,
      if_pos rfl, Finset.sum_eq_zero]
    · simp
    · intro n _
      rw [if_neg (by have := hI n.1 n.2; omega)]
  have hlt : ∀ m < -(k₀ : ℤ), a.coeff m = 0 := by
    intro m hm
    rw [ha, aeval_tinv_coeff, if_pos (by omega), revPoly_coeff, if_neg (by omega),
      Finset.sum_eq_zero]
    · simp
    · intro n _
      rw [if_neg (by have := hI n.1 n.2; omega)]
  have ho : a.order = -(k₀ : ℤ) := DNUR.order_eq_of_coeff (by rw [hc1]; exact one_ne_zero) hlt
  refine ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hc1], ?_⟩
  refine psp_eq ho fun k => ?_
  rw [Polynomial.coeff_coe, poly0_coeff, ha, aeval_tinv_coeff]
  by_cases hk : k ≤ k₀
  · rw [if_pos (show (k : ℤ) - k₀ ≤ 0 by omega), revPoly_coeff]
    have e : (-((k : ℤ) - k₀)).toNat = k₀ - k := by omega
    rw [e]
    congr 1
    · split_ifs <;> first | rfl | omega
    · refine Finset.sum_congr rfl fun n _ => ?_
      have := hI n.1 n.2
      split_ifs <;> first | rfl | omega
  · rw [if_neg (show ¬ ((k : ℤ) - k₀ ≤ 0) by omega), if_neg (show k ≠ 0 by omega), zero_add,
      Finset.sum_eq_zero]
    intro n _
    rw [if_neg (by omega)]

theorem W0_order {E : Type} [Field E] :
    ∀ w ∈ (Polynomial.aeval (R := E) (tinv E)).range, w ≠ 0 → w.order ≤ 0 := by
  intro w hw hw0
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hw
  by_contra h
  push Not at h
  have := HahnSeries.coeff_order_eq_zero.not.2 hw0
  apply this
  rw [aeval_tinv_coeff, if_neg (by omega)]

theorem poly0_coeff_at {E : Type} [Field E] (k₀ : ℕ) (I : Finset ℕ) (hI : ∀ n ∈ I, n < k₀)
    (coef : I → E) (n : I) : (poly0 k₀ I coef).coeff (k₀ - n.1) = coef n := by
  have hn := hI n.1 n.2
  rw [poly0_coeff, if_neg (by omega), zero_add, Finset.sum_eq_single n]
  · rw [if_pos rfl]
  · intro m _ hm
    rw [if_neg]
    intro h
    have := hI m.1 m.2
    exact hm (Subtype.ext (by omega))
  · intro h; exact absurd (Finset.mem_attach _ n) h

theorem case_zero {E : Type} [Field E] [CharZero E] [Algebra F E] {p : ℕ} (hp2 : 2 ≤ p)
    (Ip Iq : Finset ℕ) (hIp : ∀ n ∈ Ip, n < p) (hIq : ∀ n ∈ Iq, n < p + 1) (h1p : 1 ∉ Ip)
    (c : ℕ → ℤ → F) (hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hcn : ∀ n ∈ Ip ∪ Iq ∪ {p, p + 1}, c n (-(n : ℤ)) = 1) (dd : Ip → E) (ee : Iq → E)
    (hΨ : ∀ ij ∈ S p (p + 1), gammaRec p (p + 1) (shiftSeries p Ip c (0 : E) dd)
      (shiftSeries (p + 1) Iq c (0 : E) ee) ij = 0) :
    (∀ n, dd n = 0) ∧ (∀ n, ee n = 0) := by
  have hcp : c p (-(p : ℤ)) = 1 := hcn p (by simp)
  have hcq : c (p + 1) (-((p + 1 : ℕ) : ℤ)) = 1 := hcn (p + 1) (by simp)
  rw [shift_zero p Ip hIp c hclt hcp (fun n hn => hcn n (by simp [hn])) dd,
    shift_zero (p + 1) Iq hIq c hclt hcq (fun n hn => hcn n (by simp [hn])) ee] at hΨ
  set P := poly0 p Ip dd with hP
  set Q := poly0 (p + 1) Iq ee with hQ
  obtain ⟨hao, hal, hap⟩ := rev_facts p Ip hIp dd
  obtain ⟨hbo, hbl, hbp⟩ := rev_facts (p + 1) Iq hIq ee
  have hcop : Nat.Coprime p (p + 1) := by
    rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right p
  obtain ⟨γ, hrel⟩ := DLRel.exists_plane_relation (Polynomial.aeval (R := E) (tinv E)).range
    W0_order (by omega) hcop (a := Polynomial.aeval (tinv E) (revPoly p Ip dd))
    (b := Polynomial.aeval (tinv E) (revPoly (p + 1) Iq ee))
    ((AlgHom.mem_range _).2 ⟨_, rfl⟩) ((AlgHom.mem_range _).2 ⟨_, rfl⟩)
    hao (by exact_mod_cast hbo) hal hbl
  have hrel2 := ps_relation hao (by exact_mod_cast hbo) γ hrel
  rw [hap, hbp] at hrel2
  have hP1 : constantCoeff (P : E⟦X⟧) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hP, poly0_coeff, if_pos rfl,
      Finset.sum_eq_zero]
    · simp
    · intro n _; rw [if_neg (by have := hIp n.1 n.2; omega)]
  have hQ1 : constantCoeff (Q : E⟦X⟧) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ, poly0_coeff, if_pos rfl,
      Finset.sum_eq_zero]
    · simp
    · intro n _; rw [if_neg (by have := hIq n.1 n.2; omega)]
  have hγ := gamma_eq_rec (by omega) hcop hP1 hQ1 γ hrel2
  have hγ0 : ∀ ij ∈ S p (p + 1), γ ij = 0 := fun ij hij => by rw [hγ ij hij, hΨ ij hij]
  rw [Finset.sum_eq_zero (fun ij hij => by rw [hγ0 ij hij, zero_smul]), add_zero,
    sub_eq_zero] at hrel2
  have hpoly : P ^ (p + 1) = Q ^ p := by
    apply Polynomial.coe_injective (R := E)
    simp only [Polynomial.coe_pow]
    exact hrel2.symm
  have hP0 : P.coeff 0 = 1 := by
    rw [← Polynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply, hP1]
  have hdeg : P.natDegree ≤ p := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : p < N := by exact_mod_cast hN
    rw [hP, poly0_coeff, if_neg (by omega), zero_add, Finset.sum_eq_zero]
    intro n _; rw [if_neg (by omega)]
  have hcoef : P.coeff (p - 1) = 0 := by
    rw [hP, poly0_coeff, if_neg (by omega), zero_add, Finset.sum_eq_zero]
    intro n _
    rw [if_neg]
    intro h
    have := hIp n.1 n.2
    have hn1 : n.1 = 1 := by omega
    exact h1p (hn1 ▸ n.2)
  obtain ⟨hP1', hQd⟩ := DLCusp.cusp_poly hp2 hP0 hdeg hcoef hpoly
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := poly0_coeff_at p Ip hIp dd n
    rw [← hP, hP1', Polynomial.coeff_one, if_neg (by have := hIp n.1 n.2; omega)] at h
    exact h.symm
  · have h := poly0_coeff_at (p + 1) Iq hIq ee n
    rw [← hQ, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQd]; have := hIq n.1 n.2; omega)]
      at h
    exact h.symm

theorem rescale_C' {E : Type} [Field E] (s γ : E) : rescale s (C γ) = C γ := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem ιm_order_lc {L : Type} [Field L] [Algebra F L] (x : LaurentSeries F) :
    (DNUN.ιm F L x).order = x.order ∧
      (DNUN.ιm F L x).leadingCoeff = algebraMap F L x.leadingCoeff := by
  by_cases hx : x = 0
  · subst hx; simp
  have hc : (DNUN.ιm F L x).coeff x.order ≠ 0 := by
    rw [DNUN.coeff_ιm, ← HahnSeries.leadingCoeff_eq]
    exact (map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hx)
  have ho : (DNUN.ιm F L x).order = x.order := DNUR.order_eq_of_coeff hc (fun n hn => by
    rw [DNUN.coeff_ιm, HahnSeries.coeff_eq_zero_of_lt_order hn, map_zero])
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, DNUN.coeff_ιm, ← HahnSeries.leadingCoeff_eq]⟩

theorem lift_elem {L : Type} [Field L] [Algebra F L] (k₀ : ℕ) (I : Finset ℕ)
    (hI : ∀ n ∈ I, n < k₀) (c : ℕ → ℤ → F) (hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hck : c k₀ (-(k₀ : ℤ)) = 1) (u0 : LaurentSeries F) (hu0 : ∀ m, u0.coeff m = c k₀ m)
    (u : I → LaurentSeries F) (hu : ∀ n m, (u n).coeff m = c n.1 m) (coef : I → L) :
    (DNUN.ιm F L u0 + ∑ n ∈ I.attach, HahnSeries.C (coef n) * DNUN.ιm F L (u n)).order =
        -(k₀ : ℤ) ∧
      (DNUN.ιm F L u0 + ∑ n ∈ I.attach, HahnSeries.C (coef n) * DNUN.ιm F L (u n)).leadingCoeff
        = 1 ∧
      (DNUN.ιm F L u0 + ∑ n ∈ I.attach, HahnSeries.C (coef n) * DNUN.ιm F L (u n)).powerSeriesPart
        = shiftSeries k₀ I c (1 : L) coef := by
  set x := DNUN.ιm F L u0 + ∑ n ∈ I.attach, HahnSeries.C (coef n) * DNUN.ιm F L (u n) with hxdef
  have hx : ∀ m, x.coeff m =
      algebraMap F L (c k₀ m) + ∑ n ∈ I.attach, coef n * algebraMap F L (c n.1 m) := by
    intro m
    simp only [hxdef, HahnSeries.coeff_add, HahnSeries.coeff_sum, DNUN.coeff_C_mul, DNUN.coeff_ιm,
      hu0, hu]
  have hc1 : x.coeff (-(k₀ : ℤ)) = 1 := by
    rw [hx, hck, map_one, Finset.sum_eq_zero]
    · simp
    · intro n _
      rw [hclt n.1 _ (by have := hI n.1 n.2; omega), map_zero, mul_zero]
  have hlt : ∀ m < -(k₀ : ℤ), x.coeff m = 0 := by
    intro m hm
    rw [hx, hclt k₀ m hm, map_zero, zero_add]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hclt n.1 m (by have := hI n.1 n.2; omega), map_zero, mul_zero]
  have ho := DNUR.order_eq_of_coeff (by rw [hc1]; exact one_ne_zero) hlt
  refine ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hc1], psp_eq ho fun k => ?_⟩
  rw [hx]
  simp only [shiftSeries, coeff_mk, one_pow, mul_one]

open scoped TensorProduct in
theorem case_nonzero {L : Type} [CharZero F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (U : Subalgebra F (LaurentSeries F))
    (hU1 : ∀ u ∈ U, u ≠ 0 → u.order ≤ 0)
    (hUn : ∀ z : LaurentSeries F, (∃ a ∈ U, ∃ b ∈ U, b ≠ 0 ∧ z * b = a) → IsIntegral U z → z ∈ U)
    {p : ℕ} (hp2 : 2 ≤ p) (hpN : p ∈ Nset U) (hqN : p + 1 ∈ Nset U) (h1 : 1 ∉ Nset U)
    (b : Module.Basis (Nset U) F U)
    (Ip Iq : Finset ℕ) (hIp : ∀ n ∈ Ip, n < p ∧ n ∈ Nset U)
    (hIq : ∀ n ∈ Iq, n < p + 1 ∧ n ∈ Nset U)
    (c : ℕ → ℤ → F) (hc : ∀ n (hn : n ∈ Nset U) (m : ℤ), c n m = (b ⟨n, hn⟩).1.coeff m)
    (hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hcn : ∀ n ∈ Nset U, c n (-(n : ℤ)) = 1)
    {s : L} (hs : s ≠ 0) (dd : Ip → L) (ee : Iq → L)
    (hΨ : ∀ ij ∈ S p (p + 1), gammaRec p (p + 1) (shiftSeries p Ip c s dd)
      (shiftSeries (p + 1) Iq c s ee) ij = 0) : False := by
  classical
  let κ : U →ₐ[F] LaurentSeries L :=
    { toRingHom := (DNUN.ιm F L).comp U.val.toRingHom
      commutes' := fun r => by
        show DNUN.ιm F L (algebraMap F (LaurentSeries F) r) = algebraMap F (LaurentSeries L) r
        rw [DNUN.alg_eq_C, DNUN.ιm_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C] }
  have hκ : ∀ (u : U) (m : ℤ), (κ u).coeff m = algebraMap F L (u.1.coeff m) := fun u m => rfl
  have hι : ∀ f : U, (κ f).order = f.1.order ∧
      (κ f).leadingCoeff = (1 : L) ^ f.1.order * algebraMap F L f.1.leadingCoeff := by
    intro f
    obtain ⟨h1', h2'⟩ := ιm_order_lc (L := L) f.1
    exact ⟨h1', by rw [one_zpow, one_mul]; exact h2'⟩
  have hLI := DLF2b.lift_injective U hU1 κ 1 one_ne_zero hι
  let κL : L ⊗[F] U →ₐ[L] LaurentSeries L :=
    Algebra.TensorProduct.lift (Algebra.ofId L (LaurentSeries L)) κ (fun _ _ => Commute.all _ _)
  let W : Subalgebra L (LaurentSeries L) := κL.range
  have hW : ∀ w ∈ W, w ≠ 0 → w.order ≤ 0 := by
    intro w hw hw0
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range κL).1 hw
    exact hLI.2 x hw0
  have hκL : ∀ (m : L) (u : U), κL (m ⊗ₜ u) = HahnSeries.C m * DNUN.ιm F L u.1 := by
    intro m u
    simp only [κL, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, DNUN.alg_eq_C]
    rfl
  have hWι : ∀ u ∈ U, DNUN.ιm F L u ∈ W := by
    intro u hu
    refine (AlgHom.mem_range κL).2 ⟨(1 : L) ⊗ₜ ⟨u, hu⟩, ?_⟩
    rw [hκL, map_one, one_mul]
  have hWC : ∀ m : L, HahnSeries.C m ∈ W := by
    intro m
    refine (AlgHom.mem_range κL).2 ⟨m ⊗ₜ (1 : U), ?_⟩
    rw [hκL]; simp
  -- a′、b′
  let a' := DNUN.ιm F L (b ⟨p, hpN⟩).1 + ∑ n ∈ Ip.attach,
    HahnSeries.C (dd n / s ^ (p - n.1)) * DNUN.ιm F L (b ⟨n.1, (hIp n.1 n.2).2⟩).1
  let b' := DNUN.ιm F L (b ⟨p + 1, hqN⟩).1 + ∑ n ∈ Iq.attach,
    HahnSeries.C (ee n / s ^ (p + 1 - n.1)) * DNUN.ιm F L (b ⟨n.1, (hIq n.1 n.2).2⟩).1
  have ha'W : a' ∈ W := W.add_mem (hWι _ (b _).2)
    (Subalgebra.sum_mem _ fun n _ => W.mul_mem (hWC _) (hWι _ (b _).2))
  have hb'W : b' ∈ W := W.add_mem (hWι _ (b _).2)
    (Subalgebra.sum_mem _ fun n _ => W.mul_mem (hWC _) (hWι _ (b _).2))
  obtain ⟨hao, hal, hap⟩ := lift_elem p Ip (fun n hn => (hIp n hn).1) c hclt (hcn p hpN)
    (b ⟨p, hpN⟩).1 (fun m => (hc p hpN m).symm)
    (fun n => (b ⟨n.1, (hIp n.1 n.2).2⟩).1) (fun n m => (hc n.1 _ m).symm)
    (fun n => dd n / s ^ (p - n.1))
  obtain ⟨hbo, hbl, hbp⟩ := lift_elem (p + 1) Iq (fun n hn => (hIq n hn).1) c hclt
    (hcn (p + 1) hqN) (b ⟨p + 1, hqN⟩).1 (fun m => (hc (p + 1) hqN m).symm)
    (fun n => (b ⟨n.1, (hIq n.1 n.2).2⟩).1) (fun n m => (hc n.1 _ m).symm)
    (fun n => ee n / s ^ (p + 1 - n.1))
  have hcop : Nat.Coprime p (p + 1) := by
    rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right p
  obtain ⟨γ, hrel⟩ := DLRel.exists_plane_relation W hW (by omega) hcop ha'W hb'W hao
    (by exact_mod_cast hbo) hal hbl
  have hrel2 := ps_relation hao (by exact_mod_cast hbo) γ hrel
  rw [hap, hbp] at hrel2
  set P := shiftSeries p Ip c s dd with hP
  set Q := shiftSeries (p + 1) Iq c s ee with hQ
  have hrel3 : Q ^ p - P ^ (p + 1) + ∑ ij ∈ S p (p + 1),
      (γ ij * s ^ nn p (p + 1) ij) • (X ^ nn p (p + 1) ij * (P ^ ij.1 * Q ^ ij.2)) = 0 := by
    have h := congrArg (rescale s) hrel2
    rw [map_zero] at h
    rw [← h]
    simp only [map_add, map_sub, map_pow, map_sum, map_mul,
      shift_rescale p Ip (fun n hn => (hIp n hn).1) c hclt hs dd,
      shift_rescale (p + 1) Iq (fun n hn => (hIq n hn).1) c hclt hs ee]
    congr 1
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, map_pow, rescale_C', rescale_X,
      shift_rescale p Ip (fun n hn => (hIp n hn).1) c hclt hs dd,
      shift_rescale (p + 1) Iq (fun n hn => (hIq n hn).1) c hclt hs ee]
    ring
  have hP1 : constantCoeff P = 1 :=
    shift_const p Ip (fun n hn => (hIp n hn).1) c hclt (hcn p hpN) s dd
  have hQ1 : constantCoeff Q = 1 :=
    shift_const (p + 1) Iq (fun n hn => (hIq n hn).1) c hclt (hcn (p + 1) hqN) s ee
  have hγ := gamma_eq_rec (by omega) hcop hP1 hQ1 _ hrel3
  have hγ0 : ∀ ij ∈ S p (p + 1), γ ij = 0 := by
    intro ij hij
    have := hγ ij hij
    rw [hΨ ij hij] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hs)
  have hsum0 : ∑ ij ∈ DLRel.S p (p + 1), γ ij • (a' ^ ij.1 * b' ^ ij.2) = 0 :=
    Finset.sum_eq_zero fun ij hij => by rw [hγ0 ij hij, zero_smul]
  rw [hsum0, add_zero, sub_eq_zero] at hrel
  -- z = b′/a′
  have ha'0 : a' ≠ 0 := by
    intro h; have h2 : a'.leadingCoeff = 1 := hal; rw [h] at h2; simp at h2
  have hb'0 : b' ≠ 0 := by
    intro h; have h2 : b'.leadingCoeff = 1 := hbl; rw [h] at h2; simp at h2
  set z := b' * a'⁻¹ with hz
  have hza : z * a' = b' := by rw [hz, mul_assoc, inv_mul_cancel₀ ha'0, mul_one]
  have hzp : z ^ p = a' := by
    have h2 : z ^ p * a' ^ p = a' * a' ^ p := by
      rw [← mul_pow, hza, hrel, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ ha'0) h2
  have hzint : IsIntegral W z := by
    refine ⟨Polynomial.X ^ p - Polynomial.C ⟨a', ha'W⟩,
      Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hzp]
    exact sub_self _
  have hzW : z ∈ W := DLNorm.tensor_normal U hUn κ hκ z ⟨b', hb'W, a', ha'W, ha'0, hza⟩ hzint
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_mul] at hza; exact hb'0 hza.symm
  have hzo : z.order = -1 := by
    have h := HahnSeries.order_mul_of_ne_zero (x := z) (y := a')
      (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hz0) (HahnSeries.leadingCoeff_ne_zero.2 ha'0))
    rw [hza, hbo, hao] at h
    push_cast at h
    linarith
  -- 坐标
  let ℓ : Module.Basis (Fin (Module.finrank F L)) F L := Module.finBasis F L
  have hWπ : ∀ w ∈ W, ∀ i, DNUN.π ℓ i w ∈ U := by
    intro w hw i
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range κL).1 hw
    clear hw
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      have : DNUN.π ℓ i 0 = 0 := by ext n; simp [DNUN.coeff_π]
      rw [this]; exact U.zero_mem
    | tmul m u =>
      rw [hκL, DNUN.π_C_mul_ιm]
      refine U.mul_mem ?_ u.2
      rw [← DNUN.alg_eq_C]; exact U.algebraMap_mem _
    | add x y hx hy =>
      rw [map_add, DNUN.π_add]; exact U.add_mem hx hy
  have hcz : z.coeff (-1) ≠ 0 := by
    rw [← hzo, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hz0
  obtain ⟨i, hi⟩ : ∃ i, ℓ.coord i (z.coeff (-1)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hcz
    rw [← ℓ.sum_repr (z.coeff (-1))]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := h i
    rw [Module.Basis.coord_apply] at this
    rw [this, zero_smul]
  have hu : DNUN.π ℓ i z ∈ U := hWπ z hzW i
  have huc : (DNUN.π ℓ i z).coeff (-1) ≠ 0 := by rw [DNUN.coeff_π]; exact hi
  have huo : (DNUN.π ℓ i z).order = -((1 : ℕ) : ℤ) := by
    refine DNUR.order_eq_of_coeff huc fun n hn => ?_
    rw [DNUN.coeff_π, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hzo]; exact hn), map_zero]
  exact h1 ⟨_, hu, HahnSeries.ne_zero_of_coeff_ne_zero huc, huo⟩

end

end DNUZ

namespace DLMu

noncomputable section

open DLF2a DLSym DLF2b

/-- 零点只有原点（F2b-(iii)）。Ip、Iq：小于 p、p+1 的极点阶；c n m：保阶基 b_n 的系数。 -/
theorem zero_set {F : Type} [Field F] [CharZero F] (U : Subalgebra F (LaurentSeries F))
    (hU1 : ∀ u ∈ U, u ≠ 0 → u.order ≤ 0)
    (hUn : ∀ z : LaurentSeries F, (∃ a ∈ U, ∃ b ∈ U, b ≠ 0 ∧ z * b = a) → IsIntegral U z → z ∈ U)
    {p : ℕ} (hp2 : 2 ≤ p) (hpN : p ∈ Nset U) (hqN : p + 1 ∈ Nset U) (h1 : 1 ∉ Nset U)
    (b : Module.Basis (Nset U) F U) (hb : ∀ n, (b n).1.order = -(n.1 : ℤ) ∧ (b n).1.leadingCoeff = 1)
    (Ip Iq : Finset ℕ) (hIp : ∀ n, n ∈ Ip ↔ n ∈ Nset U ∧ n < p)
    (hIq : ∀ n, n ∈ Iq ↔ n ∈ Nset U ∧ n < p + 1)
    (c : ℕ → ℤ → F) (hc : ∀ n (hn : n ∈ Nset U) (m : ℤ), c n m = (b ⟨n, hn⟩).1.coeff m)
    (hc0 : ∀ n, n ∉ Nset U → ∀ m, c n m = 0) :
    ∀ val : Var Ip Iq → AlgebraicClosure F,
      (∀ ij ∈ S p (p + 1), MvPolynomial.aeval val (Psi (p := p) (q := p + 1) c ij) = 0) → val = 0 := by
  classical
  intro val hΨ
  have hclt : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0 := by
    intro n m hm
    by_cases hn : n ∈ Nset U
    · rw [hc n hn m]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb _).1]; exact hm)
    · exact hc0 n hn m
  have hcn : ∀ n ∈ Nset U, c n (-(n : ℤ)) = 1 := by
    intro n hn
    have h2 := (hb ⟨n, hn⟩).2
    rw [HahnSeries.leadingCoeff_eq, (hb ⟨n, hn⟩).1] at h2
    rw [hc n hn]
    exact h2
  have hIp' : ∀ n ∈ Ip, n < p ∧ n ∈ Nset U := fun n hn => ⟨((hIp n).1 hn).2, ((hIp n).1 hn).1⟩
  have hIq' : ∀ n ∈ Iq, n < p + 1 ∧ n ∈ Nset U :=
    fun n hn => ⟨((hIq n).1 hn).2, ((hIq n).1 hn).1⟩
  have hΨ' : ∀ ij ∈ S p (p + 1), gammaRec p (p + 1)
      (shiftSeries p Ip c (val none) (fun n => val (some (Sum.inl n))))
      (shiftSeries (p + 1) Iq c (val none) (fun n => val (some (Sum.inr n)))) ij = 0 := by
    intro ij hij
    rw [← Psi_eval]
    exact hΨ ij hij
  by_cases hs : val none = 0
  · rw [hs] at hΨ'
    obtain ⟨hd, he⟩ := DNUZ.case_zero (F := F) (E := AlgebraicClosure F) hp2 Ip Iq
      (fun n hn => (hIp' n hn).1) (fun n hn => (hIq' n hn).1)
      (fun h => h1 ((hIp 1).1 h).1) c hclt
      (fun n hn => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with (hn | hn) | hn | hn
        · exact hcn n (hIp' n hn).2
        · exact hcn n (hIq' n hn).2
        · subst hn; exact hcn _ hpN
        · subst hn; exact hcn _ hqN) _ _ hΨ'
    funext x
    rcases x with _ | (n | n)
    · exact hs
    · exact hd n
    · exact he n
  · exfalso
    let L := IntermediateField.adjoin F (Set.range val)
    have : FiniteDimensional F L :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    have : Algebra.IsSeparable F L := inferInstance
    let val' : Var Ip Iq → L := fun x => ⟨val x, IntermediateField.subset_adjoin F _ ⟨x, rfl⟩⟩
    have hval : ∀ ij ∈ S p (p + 1), MvPolynomial.aeval val' (Psi (p := p) (q := p + 1) c ij) = 0 := by
      intro ij hij
      apply (IntermediateField.val L).injective
      rw [map_zero]
      refine (MvPolynomial.comp_aeval_apply (f := val') (IntermediateField.val L)
        (Psi (p := p) (q := p + 1) c ij)).trans ?_
      exact hΨ ij hij
    have hs' : val' none ≠ 0 := fun h => hs (congrArg Subtype.val h)
    exact DNUZ.case_nonzero U hU1 hUn hp2 hpN hqN h1 b Ip Iq hIp' hIq' c hc hclt hcn hs' _ _
      (fun ij hij => by rw [← Psi_eval]; exact hval ij hij)

end

end DLMu
