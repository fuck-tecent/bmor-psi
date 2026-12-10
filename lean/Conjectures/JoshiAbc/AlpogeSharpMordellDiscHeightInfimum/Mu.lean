import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.F2b
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Sym
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Zero
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Null
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Rel
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Glue

/-!
DL 块 F2：μ 的各位上界（纯代数）。

U ⊆ F((t)) 满足：非零元阶 ≤ 0；整闭；p ≥ 2，p、p+1 都是极点阶，1 不是。
结论：存在 a₀ ∈ 𝓞F（a₀ ≠ 0）、D > 0、C，使得对任意数域 E ⊇ F、绝对值 v，以及任意满足 IDD 前两条
（阶保持、lc 规则）并且在 k = p、p+1 处有「系数 |·|_v ≤ 1、首项 1、阶 −k」组合的 ι，都有
- v 非阿基米德：v(a₀)·v(μ)^D ≤ 1；
- v 阿基米德：v(μ) ≤ C。

-/

namespace DLMu

noncomputable section

open DLF2a DLSym DLF2b

open scoped TensorProduct

section Helpers

/-- 按等价改名保持加权齐次。 -/
theorem rename_homog {σ τ F : Type} [Field F] (e : σ ≃ τ) (w : τ → ℕ)
    {P : MvPolynomial σ F} {n : ℕ} (h : P.IsWeightedHomogeneous (w ∘ e) n) :
    (MvPolynomial.rename e P).IsWeightedHomogeneous w n := by
  intro d hd
  set d0 := Finsupp.mapDomain e.symm d with hd0
  have hdd : Finsupp.mapDomain e d0 = d := by
    rw [hd0, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  rw [← hdd, MvPolynomial.coeff_rename_mapDomain e e.injective] at hd
  have h1 := h hd
  rw [← hdd, ← h1, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  rfl

variable {E : Type} [Field E]

/-- 首项分析：阶两两不同的族的组合。 -/
theorem top_facts {ι : Type} (g : ι → LaurentSeries E) (deg : ι → ℕ)
    (hdeg : Function.Injective deg)
    (hgo : ∀ n, (g n).order = -(deg n : ℤ)) (hg0 : ∀ n, g n ≠ 0)
    (s : Finset ι) (δ : ι → E) (hδ : ∀ n ∈ s, δ n ≠ 0) {k : ℕ}
    (hXo : (∑ n ∈ s, HahnSeries.C (δ n) * g n).order = -(k : ℤ))
    (hXl : (∑ n ∈ s, HahnSeries.C (δ n) * g n).leadingCoeff = 1) :
    (∀ n ∈ s, deg n ≤ k) ∧ ∃ n ∈ s, deg n = k ∧ δ n * (g n).leadingCoeff = 1 := by
  classical
  set X := ∑ n ∈ s, HahnSeries.C (δ n) * g n with hX
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [hX, h, Finset.sum_empty] at hXl
    simp at hXl
  obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image s deg hs
  have hlt : ∀ n ∈ s, n ≠ n0 → deg n < deg n0 := fun n hn hne =>
    lt_of_le_of_ne (hmax n hn) (fun h => hne (hdeg h))
  have hcoef : ∀ m : ℤ, m ≤ -(deg n0 : ℤ) →
      X.coeff m = if m = -(deg n0 : ℤ) then δ n0 * (g n0).leadingCoeff else 0 := by
    intro m hm
    rw [hX, HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem n0 hn0]
    · rw [DNUB.coeff_C_mul]
      split_ifs with h
      · rw [h, ← hgo, HahnSeries.leadingCoeff_eq]
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hgo]; omega), mul_zero]
    · intro n hn hne
      rw [DNUB.coeff_C_mul, HahnSeries.coeff_eq_zero_of_lt_order
        (by rw [hgo]; have := hlt n hn hne; omega), mul_zero]
  have hlc0 : δ n0 * (g n0).leadingCoeff ≠ 0 :=
    mul_ne_zero (hδ n0 hn0) (HahnSeries.leadingCoeff_ne_zero.2 (hg0 n0))
  have hord : X.order = -(deg n0 : ℤ) := by
    refine DNUB.order_eq_of_coeff ?_ fun m hm => ?_
    · rw [hcoef _ le_rfl, if_pos rfl]; exact hlc0
    · rw [hcoef _ hm.le, if_neg hm.ne]
  have hk : deg n0 = k := by rw [hXo] at hord; omega
  refine ⟨fun n hn => hk ▸ hmax n hn, n0, hn0, hk, ?_⟩
  have hc := hcoef _ le_rfl
  rw [if_pos rfl] at hc
  rw [← hc, ← hord, ← HahnSeries.leadingCoeff_eq]
  exact hXl

end Helpers

section Shift

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem tens_expand (U : Subalgebra F (LaurentSeries F)) (b : Module.Basis (Nset U) F U)
    (Λ : E ⊗[F] U →ₐ[E] LaurentSeries E) (z : E ⊗[F] U) :
    Λ z = ∑ n ∈ ((Algebra.TensorProduct.basis E b).repr z).support,
      HahnSeries.C ((Algebra.TensorProduct.basis E b).repr z n) * Λ (1 ⊗ₜ b n) := by
  set bE := Algebra.TensorProduct.basis E b
  conv_lhs => rw [← bE.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : bE.repr z n • bE n = algebraMap E (E ⊗[F] U) (bE.repr z n) * (1 ⊗ₜ b n) := by
    simp only [bE, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, map_mul, AlgHom.commutes, DNUB.alg_eq_C]

open Classical in
/-- 规范化平移：Θ 侧的展开就是 shiftSeries。 -/
theorem shift_match (U : Subalgebra F (LaurentSeries F)) (b : Module.Basis (Nset U) F U)
    (hb : ∀ n, (b n).1.order = -(n.1 : ℤ) ∧ (b n).1.leadingCoeff = 1)
    (c : ℕ → ℤ → F) (hcb : ∀ n (h : n ∈ Nset U) m, c n m = (b ⟨n, h⟩).1.coeff m)
    (hc0 : ∀ n, n ∉ Nset U → ∀ m, c n m = 0)
    (μ : E) (hμ : μ ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ Nset U) (I : Finset ℕ)
    (hI : ∀ n, n ∈ I ↔ n ∈ Nset U ∧ n < k₀) (δ : Nset U →₀ E)
    (hsupp : ∀ n ∈ δ.support, n.1 ≤ k₀) (hδk : δ ⟨k₀, hk₀⟩ = μ ^ k₀) :
    let X : LaurentSeries E := ∑ n ∈ δ.support, HahnSeries.C (δ n) * DLGlue.rescF μ hμ (b n).1
    let δ' : ℕ → E := fun j => if h : j ∈ Nset U then δ ⟨j, h⟩ else 0
    X.order = -(k₀ : ℤ) ∧ X.leadingCoeff = 1 ∧
      X.powerSeriesPart = shiftSeries k₀ I c μ (fun n => δ' n.1 * (μ ^ n.1)⁻¹) := by
  classical
  intro X δ'
  have hcz : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0 := by
    intro n m hm
    by_cases h : n ∈ Nset U
    · rw [hcb n h]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb _).1]; exact hm)
    · exact hc0 n h m
  have hck : c k₀ (-(k₀ : ℤ)) = 1 := by
    rw [hcb k₀ hk₀]
    have := (hb ⟨k₀, hk₀⟩).2
    rwa [HahnSeries.leadingCoeff_eq, (hb _).1] at this
  have hδ'k : δ' k₀ = μ ^ k₀ := by simp only [δ', dif_pos hk₀]; exact hδk
  have hδ'0 : ∀ j, j ∉ Nset U → δ' j = 0 := fun j h => by simp only [δ', dif_neg h]
  set T : ℤ → ℕ → E := fun m j => δ' j * (μ ^ m * algebraMap F E (c j m)) with hT
  have hXc : ∀ m, X.coeff m = ∑ j ∈ Finset.range (k₀ + 1), T m j := by
    intro m
    have h1 : X.coeff m = ∑ n ∈ δ.support, T m n.1 := by
      simp only [X, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [DNUB.coeff_C_mul, DLGlue.rescF_coeff, hT]
      simp only [δ', dif_pos n.2, hcb n.1 n.2]
    have hmap : ∑ j ∈ δ.support.map (Function.Embedding.subtype _), T m j =
        ∑ n ∈ δ.support, T m n.1 := Finset.sum_map _ _ _
    rw [h1, ← hmap]
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp n hn))
    · intro j _ hj
      simp only [hT]
      by_cases h : j ∈ Nset U
      · have : δ ⟨j, h⟩ = 0 := by
          by_contra h0
          exact hj (Finset.mem_map.mpr ⟨⟨j, h⟩, Finsupp.mem_support_iff.mpr h0, rfl⟩)
        simp only [δ', dif_pos h, this, zero_mul]
      · rw [hδ'0 j h, zero_mul]
  have hlow : ∀ m : ℤ, m ≤ -(k₀ : ℤ) → X.coeff m = if m = -(k₀ : ℤ) then 1 else 0 := by
    intro m hm
    rw [hXc, Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · simp only [hT, hδ'k]
      split_ifs with h
      · subst h; rw [hck, map_one, mul_one, ← zpow_natCast, ← zpow_add₀ hμ, add_neg_cancel,
          zpow_zero]
      · rw [hcz k₀ m (lt_of_le_of_ne hm h), map_zero, mul_zero, mul_zero]
    · intro j hj hne
      have : j < k₀ := by have := Finset.mem_range.mp hj; omega
      simp only [hT]
      rw [hcz j m (by omega), map_zero, mul_zero, mul_zero]
  have hord : X.order = -(k₀ : ℤ) := by
    refine DNUB.order_eq_of_coeff ?_ fun m hm => ?_
    · rw [hlow _ le_rfl, if_pos rfl]; exact one_ne_zero
    · rw [hlow _ hm.le, if_neg hm.ne]
  refine ⟨hord, ?_, ?_⟩
  · rw [HahnSeries.leadingCoeff_eq, hord, hlow _ le_rfl, if_pos rfl]
  · ext k
    rw [LaurentSeries.powerSeriesPart_coeff, hord, hXc, Finset.sum_range_succ]
    simp only [shiftSeries, PowerSeries.coeff_mk]
    have e1 : -(k₀ : ℤ) + (k : ℤ) = (k : ℤ) - k₀ := by ring
    rw [e1, add_comm]
    congr 1
    · simp only [hT, hδ'k]
      rw [mul_comm (algebraMap F E _), ← mul_assoc, ← zpow_natCast μ k₀, ← zpow_add₀ hμ,
        show (k₀ : ℤ) + ((k : ℤ) - k₀) = (k : ℤ) by ring, zpow_natCast]
    · rw [Finset.sum_attach I (fun j => δ' j * (μ ^ j)⁻¹ * algebraMap F E (c j ((k : ℤ) - k₀)) *
        μ ^ (k + j - k₀))]
      symm
      refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr ((hI j).mp hj).2) ?_ |>.trans ?_
      · intro j _ hj
        have : j ∉ Nset U := fun h => hj ((hI j).mpr ⟨h, by
          have := Finset.mem_range.mp ‹j ∈ Finset.range k₀›; omega⟩)
        rw [hδ'0 j this]; simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hT]
        by_cases hj : k₀ ≤ k + j
        · have hpow : μ ^ (k + j - k₀) = μ ^ ((k : ℤ) - k₀) * μ ^ j := by
            rw [← zpow_natCast, ← zpow_natCast μ j, ← zpow_add₀ hμ]
            congr 1
            push_cast [Nat.cast_sub hj]
            ring
          have hμj : μ ^ j ≠ 0 := pow_ne_zero _ hμ
          rw [hpow]
          field_simp
        · rw [hcz j _ (by omega)]; simp

end Shift

/-- 开 d 次根的界。 -/
theorem rpow_inv_le_max {x B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) {d : ℕ} (hd : 1 ≤ d) :
    x ^ ((d : ℝ)⁻¹) ≤ max 1 B := by
  have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have h0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  rcases le_or_gt x 1 with h | h
  · exact (Real.rpow_le_one hx h h0).trans (le_max_left _ _)
  · calc x ^ ((d : ℝ)⁻¹) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le h1
      _ = x := Real.rpow_one x
      _ ≤ max 1 B := hxB.trans (le_max_right _ _)

open Classical in
/-- μ 的界。 -/
theorem mu_bound {F : Type} [Field F] [NumberField F] (U : Subalgebra F (LaurentSeries F))
    (hU1 : ∀ u ∈ U, u ≠ 0 → u.order ≤ 0)
    (hUn : ∀ z : LaurentSeries F, (∃ a ∈ U, ∃ b ∈ U, b ≠ 0 ∧ z * b = a) → IsIntegral U z → z ∈ U)
    {p : ℕ} (hp2 : 2 ≤ p) (hpN : p ∈ Nset U) (hqN : p + 1 ∈ Nset U) (h1 : 1 ∉ Nset U) :
    ∃ (a₀ : NumberField.RingOfIntegers F) (D : ℕ) (C : ℝ), a₀ ≠ 0 ∧ 0 < D ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : AbsoluteValue E ℝ)
        (ι : U →ₐ[F] LaurentSeries E) (μ : E), μ ≠ 0 →
        (∀ f : U, (ι f).order = f.1.order ∧
          (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) →
        (∀ k ∈ ({p, p + 1} : Finset ℕ), ∃ (c : U →₀ E) (f : LaurentSeries E),
          f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
          ∀ m, v (f.coeff m) ≤ 1) →
        (IsNonarchimedean v → v (algebraMap F E a₀) * v μ ^ D ≤ 1) ∧
        (¬ IsNonarchimedean v → v μ ≤ C) := by
  obtain ⟨b, hb⟩ := exists_order_basis U hU1
  set c : ℕ → ℤ → F := fun n m => if h : n ∈ Nset U then (b ⟨n, h⟩).1.coeff m else 0 with hcdef
  have hcb : ∀ n (h : n ∈ Nset U) m, c n m = (b ⟨n, h⟩).1.coeff m := fun n h m => by
    simp only [hcdef, dif_pos h]
  have hc0 : ∀ n, n ∉ Nset U → ∀ m, c n m = 0 := fun n h m => by simp only [hcdef, dif_neg h]
  have hcz : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0 := by
    intro n m hm
    by_cases h : n ∈ Nset U
    · rw [hcb n h]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb _).1]; exact hm)
    · exact hc0 n h m
  set Ip : Finset ℕ := (Finset.range p).filter (fun n => n ∈ Nset U) with hIpdef
  set Iq : Finset ℕ := (Finset.range (p + 1)).filter (fun n => n ∈ Nset U) with hIqdef
  have hIp : ∀ n, n ∈ Ip ↔ n ∈ Nset U ∧ n < p := fun n => by
    simp only [hIpdef, Finset.mem_filter, Finset.mem_range]; tauto
  have hIq : ∀ n, n ∈ Iq ↔ n ∈ Nset U ∧ n < p + 1 := fun n => by
    simp only [hIqdef, Finset.mem_filter, Finset.mem_range]; tauto
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime p (p + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  -- Null 的设定
  set N := Fintype.card (Var Ip Iq) with hN
  set e : Var Ip Iq ≃ Fin N := Fintype.equivFin _ with he
  set r := (S p (p + 1)).card with hr
  set eS : Fin r ≃ S p (p + 1) := (S p (p + 1)).equivFin.symm with heS
  set w : Fin N → ℕ := fun l => wt p (p + 1) Ip Iq (e.symm l) with hwdef
  set Φ : Fin r → MvPolynomial (Fin N) F :=
    fun i => MvPolynomial.rename e (Psi (p := p) (q := p + 1) c (eS i).1) with hΦdef
  set d : Fin r → ℕ := fun i => nn p (p + 1) (eS i).1 with hddef
  have hw : ∀ l, 0 < w l := by
    intro l
    simp only [hwdef]
    rcases e.symm l with _ | (n | n)
    · simp [wt]
    · have := ((hIp n.1).mp n.2).2; simp only [wt]; omega
    · have := ((hIq n.1).mp n.2).2; simp only [wt]; omega
  have hd : ∀ i, 0 < d i := fun i => nn_pos (eS i).2
  have hΦ : ∀ i, MvPolynomial.IsWeightedHomogeneous w (Φ i) (d i) := by
    intro i
    apply rename_homog
    have hwe : w ∘ e = wt p (p + 1) Ip Iq := by
      funext x; simp [hwdef]
    rw [hwe]
    exact gammaRec_homog (wt p (p + 1) Ip Iq)
      (symP_graded c hcz fun n hn => ((hIp n).mp hn).2)
      (symQ_graded c hcz fun n hn => ((hIq n).mp hn).2) _
  have hzero : ∀ z : Fin N → AlgebraicClosure F,
      (∀ i, MvPolynomial.eval z ((Φ i).map (algebraMap F (AlgebraicClosure F))) = 0) → z = 0 := by
    intro z hz
    have hz' : z ∘ e = 0 := by
      refine DLMu.zero_set U hU1 hUn hp2 hpN hqN h1 b hb Ip Iq hIp hIq c hcb hc0 (z ∘ e) ?_
      intro ij hij
      have := hz (eS.symm ⟨ij, hij⟩)
      simp only [hΦdef, Equiv.apply_symm_apply, MvPolynomial.eval_map,
        MvPolynomial.eval₂_rename] at this
      rw [MvPolynomial.aeval_def]
      exact this
    funext l
    have := congrFun hz' (e.symm l)
    simpa using this
  obtain ⟨a, D, C, ha, hD, hmain⟩ := DLNull.weighted_null_bound F w hw Φ d hd hΦ hzero
  obtain ⟨C1, hC1⟩ := gamma_bounds_laurent (p := p) (q := p + 1) hp0 hcop
  refine ⟨a, D, |C| * max 1 C1, ha, hD, ?_⟩
  intro E _ _ _ v ι μ hμ hι hk
  obtain ⟨cp, fp, hfp, hfpo, hfpl, hfpv⟩ := hk p (by simp)
  obtain ⟨cq, fq, hfq, hfqo, hfql, hfqv⟩ := hk (p + 1) (by simp)
  set ιE : E ⊗[F] U →ₐ[E] LaurentSeries E :=
    Algebra.TensorProduct.lift (Algebra.ofId E (LaurentSeries E)) ι (fun _ _ => Commute.all _ _)
    with hιE
  obtain ⟨hinj, hle⟩ := lift_injective U hU1 ι μ hμ hι
  have hιEt : ∀ (x : E) (u : U), ιE (x ⊗ₜ u) = x • ι u := by
    intro x u
    rw [hιE, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, DNUB.alg_eq_C,
      HahnSeries.C_mul_eq_smul]
  set zp : E ⊗[F] U := cp.sum fun a x => x ⊗ₜ a with hzpdef
  set zq : E ⊗[F] U := cq.sum fun a x => x ⊗ₜ a with hzqdef
  have hzp : ιE zp = fp := by
    rw [hfp, hzpdef, Finsupp.sum, map_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun a _ => hιEt _ _
  have hzq : ιE zq = fq := by
    rw [hfq, hzqdef, Finsupp.sum, map_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun a _ => hιEt _ _
  set W : Subalgebra E (LaurentSeries E) := ιE.range with hWdef
  have hW : ∀ x ∈ W, x ≠ 0 → x.order ≤ 0 := by
    rintro x ⟨z, rfl⟩ hx
    exact hle z hx
  obtain ⟨γ, hγ⟩ := DLRel.exists_plane_relation W hW hp0 hcop ⟨zp, hzp⟩ ⟨zq, hzq⟩
    hfpo (by rw [hfqo]) hfpl hfql
  have hγ' : fq ^ p - fp ^ (p + 1) +
      ∑ ij ∈ S p (p + 1), γ ij • (fp ^ ij.1 * fq ^ ij.2) = 0 := hγ
  have hbd := hC1 E v fp fq hfpo (by rw [hfqo]) hfpl hfql hfpv hfqv γ hγ'
  -- 关系搬到张量积，再用 Θ 搬到 j 侧
  have hR : zq ^ p - zp ^ (p + 1) + ∑ ij ∈ S p (p + 1),
      algebraMap E (E ⊗[F] U) (γ ij) * (zp ^ ij.1 * zq ^ ij.2) = 0 := by
    apply hinj
    rw [map_zero, map_add, map_sub, map_pow, map_pow, map_sum, hzp, hzq]
    simp only [map_mul, map_pow, AlgHom.commutes, DNUB.alg_eq_C, HahnSeries.C_mul_eq_smul]
    rw [← hιE, hzp, hzq]
    exact hγ'
  set Θ : E ⊗[F] U →ₐ[E] LaurentSeries E :=
    Algebra.TensorProduct.lift (Algebra.ofId E (LaurentSeries E)) (DLGlue.rescA U μ hμ)
      (fun _ _ => Commute.all _ _) with hΘ
  have hΘrel : (Θ zq) ^ p - (Θ zp) ^ (p + 1) +
      ∑ ij ∈ S p (p + 1), γ ij • ((Θ zp) ^ ij.1 * (Θ zq) ^ ij.2) = 0 := by
    have := congrArg Θ hR
    rw [map_zero, map_add, map_sub, map_pow, map_pow, map_sum] at this
    simpa only [map_mul, map_pow, AlgHom.commutes, DNUB.alg_eq_C, HahnSeries.C_mul_eq_smul]
      using this
  have hΘt : ∀ n, Θ (1 ⊗ₜ b n) = DLGlue.rescF μ hμ (b n).1 := by
    intro n; rw [hΘ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, DLGlue.rescA_apply]
  have hιt : ∀ n, ιE (1 ⊗ₜ b n) = ι (b n) := by
    intro n; rw [hιE, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  set bE := Algebra.TensorProduct.basis E b with hbE
  have hgo : ∀ n : Nset U, (ι (b n)).order = -(n.1 : ℤ) := fun n => by rw [(hι _).1, (hb n).1]
  have hgl : ∀ n : Nset U, (ι (b n)).leadingCoeff = μ ^ (-(n.1 : ℤ)) := fun n => by
    rw [(hι _).2, (hb n).1, (hb n).2, map_one, mul_one]
  have hg0 : ∀ n : Nset U, ι (b n) ≠ 0 := fun n h => by
    have := hgl n
    rw [h, HahnSeries.leadingCoeff_zero] at this
    exact zpow_ne_zero _ hμ this.symm
  have topz : ∀ (z : E ⊗[F] U) (k : ℕ) (hkN : k ∈ Nset U), (ιE z).order = -(k : ℤ) →
      (ιE z).leadingCoeff = 1 →
      (∀ n ∈ (bE.repr z).support, n.1 ≤ k) ∧ bE.repr z ⟨k, hkN⟩ = μ ^ k := by
    intro z k hkN ho hl
    have hexp := tens_expand U b ιE z
    simp only [hιt] at hexp
    rw [hexp] at ho hl
    obtain ⟨hle', n0, hn0, hdeg, hlc⟩ := top_facts (fun n : Nset U => ι (b n)) (fun n => n.1)
      Subtype.val_injective hgo hg0 _ _ (fun n hn => Finsupp.mem_support_iff.mp hn) ho hl
    refine ⟨hle', ?_⟩
    have hn0e : n0 = ⟨k, hkN⟩ := Subtype.ext hdeg
    rw [← hn0e]
    rw [hgl, hdeg, zpow_neg, zpow_natCast] at hlc
    have hμk : μ ^ k ≠ 0 := pow_ne_zero _ hμ
    field_simp at hlc
    exact hlc
  have shz : ∀ (z : E ⊗[F] U) (k : ℕ) (hkN : k ∈ Nset U) (I : Finset ℕ)
      (hI : ∀ n, n ∈ I ↔ n ∈ Nset U ∧ n < k),
      (ιE z).order = -(k : ℤ) → (ιE z).leadingCoeff = 1 →
      (Θ z).order = -(k : ℤ) ∧ (Θ z).leadingCoeff = 1 ∧
        (Θ z).powerSeriesPart = shiftSeries k I c μ (fun n =>
          (if h : n.1 ∈ Nset U then bE.repr z ⟨n.1, h⟩ else 0) * (μ ^ n.1)⁻¹) := by
    intro z k hkN I hI ho hl
    obtain ⟨hs, hδ⟩ := topz z k hkN ho hl
    have hexp := tens_expand U b Θ z
    simp only [hΘt] at hexp
    rw [hexp]
    exact shift_match U b hb c hcb hc0 μ hμ hkN I hI (bE.repr z) hs hδ
  obtain ⟨hpo, hpl, hpps⟩ := shz zp p hpN Ip hIp (by rw [hzp]; exact hfpo)
    (by rw [hzp]; exact hfpl)
  obtain ⟨hqo, hql, hqps⟩ := shz zq (p + 1) hqN Iq hIq (by rw [hzq]; exact hfqo)
    (by rw [hzq]; exact hfql)
  set val : Var Ip Iq → E := fun x => match x with
    | none => μ
    | some (Sum.inl n) => (if h : n.1 ∈ Nset U then bE.repr zp ⟨n.1, h⟩ else 0) * (μ ^ n.1)⁻¹
    | some (Sum.inr n) => (if h : n.1 ∈ Nset U then bE.repr zq ⟨n.1, h⟩ else 0) * (μ ^ n.1)⁻¹
    with hval
  have c1 : ∀ {f : LaurentSeries E}, f.leadingCoeff = 1 →
      PowerSeries.constantCoeff f.powerSeriesPart = 1 := by
    intro f hf
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero, ← HahnSeries.leadingCoeff_eq, hf]
  have hrelps := ps_relation hpo hqo γ hΘrel
  have hγeq := gamma_eq_rec hp0 hcop (c1 hpl) (c1 hql) γ hrelps
  have hPsi : ∀ ij ∈ S p (p + 1), MvPolynomial.aeval val (Psi (p := p) (q := p + 1) c ij) = γ ij := by
    intro ij hij
    rw [Psi_eval, hγeq ij hij, hpps, hqps]
  -- 代入 Null
  set z : Fin N → E := val ∘ e.symm with hz
  have hΨ : ∀ i, MvPolynomial.eval z ((Φ i).map (algebraMap F E)) = γ (eS i).1 := by
    intro i
    simp only [hΦdef, MvPolynomial.eval_map, MvPolynomial.eval₂_rename]
    have : z ∘ e = val := by funext x; simp [hz]
    rw [this, ← MvPolynomial.aeval_def]
    exact hPsi _ (eS i).2
  have hmz := hmain E v z
  dsimp only at hmz
  simp only [hΨ] at hmz
  obtain ⟨hna, har⟩ := hmz
  have hMμ : v μ ≤ ⨆ l, v (z l) ^ ((w l : ℝ)⁻¹) := by
    have := Finite.le_ciSup (fun l => v (z l) ^ ((w l : ℝ)⁻¹)) (e none)
    have hw1 : w (e none) = 1 := by simp [hwdef, wt]
    have hz1 : z (e none) = μ := by simp [hz, hval]
    simp only [hw1, hz1, Nat.cast_one, inv_one, Real.rpow_one] at this
    exact this
  have hM0 : 0 ≤ v μ := v.nonneg _
  have hP0 : 0 ≤ (⨆ i, v (γ (eS i).1) ^ ((d i : ℝ)⁻¹)) :=
    Real.iSup_nonneg fun i => Real.rpow_nonneg (v.nonneg _) _
  constructor
  · intro hv
    have hP : (⨆ i, v (γ (eS i).1) ^ ((d i : ℝ)⁻¹)) ≤ 1 :=
      Real.iSup_le (fun i => Real.rpow_le_one (v.nonneg _) ((hbd _ (eS i).2).2 hv)
        (by positivity)) zero_le_one
    calc v (algebraMap F E a) * v μ ^ D
        ≤ v (algebraMap F E a) * (⨆ l, v (z l) ^ ((w l : ℝ)⁻¹)) ^ D :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMμ D) (v.nonneg _)
      _ ≤ (⨆ i, v (γ (eS i).1) ^ ((d i : ℝ)⁻¹)) ^ D := hna hv
      _ ≤ 1 := pow_le_one₀ hP0 hP
  · intro hv
    have hP : (⨆ i, v (γ (eS i).1) ^ ((d i : ℝ)⁻¹)) ≤ max 1 C1 :=
      Real.iSup_le (fun i => rpow_inv_le_max (v.nonneg _) (hbd _ (eS i).2).1 (hd i))
        (le_max_of_le_left zero_le_one)
    calc v μ ≤ ⨆ l, v (z l) ^ ((w l : ℝ)⁻¹) := hMμ
      _ ≤ C * ⨆ i, v (γ (eS i).1) ^ ((d i : ℝ)⁻¹) := har hv
      _ ≤ |C| * ⨆ i, v (γ (eS i).1) ^ ((d i : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hP0
      _ ≤ |C| * max 1 C1 := mul_le_mul_of_nonneg_left hP (abs_nonneg C)

end

end DLMu
