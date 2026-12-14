import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Conjectures.QuadraticPrimes.FiE1Correlation.Circle
import Conjectures.QuadraticPrimes.FiE1MobiusTransfer
import Conjectures.QuadraticPrimes.FiE1QuarticExceptions
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight

namespace FiE1CorrelationProof

open Polynomial

private lemma exists_sqrt_neg_one {K : Type*} [Field K] [IsAlgClosed K] :
    ∃ i : K, i ^ 2 = -1 := by
  have hnd : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    rw [← C_1, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_C, natDegree_X_pow]; omega
  have hdeg : (X ^ 2 + 1 : K[X]).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]
    decide
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : K[X]) hdeg
  refine ⟨i, ?_⟩
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hi
  exact eq_neg_of_add_eq_zero_left hi

private lemma quadraticChar_abs_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |((quadraticChar (ZMod p) x : ℤ) : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

private lemma card_circle_le_two_mul_p {p : ℕ} [Fact p.Prime] (s : ZMod p) :
    (Finset.univ.filter (fun z : ZMod p × ZMod p => z.1 ^ 2 + z.2 ^ 2 = s)).card ≤ 2 * p := by
  classical
  have hfiber :
      (Finset.univ.filter (fun z : ZMod p × ZMod p => z.1 ^ 2 + z.2 ^ 2 = s)).card =
        ∑ a : ZMod p, (Finset.univ.filter (fun b : ZMod p => a ^ 2 + b ^ 2 = s)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hfiber]
  have hle : ∀ a : ZMod p,
      (Finset.univ.filter (fun b : ZMod p => a ^ 2 + b ^ 2 = s)).card ≤ 2 := by
    intro a
    let q : (ZMod p)[X] := X ^ 2 - C (s - a ^ 2)
    have hq_nd : q.natDegree = 2 := by
      dsimp only [q]
      rw [sub_eq_add_neg, ← map_neg, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_C, natDegree_X_pow]; omega
    have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hq_nd; simp at hq_nd
    have hsub : Finset.univ.filter (fun b : ZMod p => a ^ 2 + b ^ 2 = s) ⊆ q.roots.toFinset := by
      intro b hb
      have heq : a ^ 2 + b ^ 2 = s := (Finset.mem_filter.mp hb).2
      refine Multiset.mem_toFinset.mpr ((mem_roots hq_ne).mpr ?_)
      simp only [q, IsRoot, eval_sub, eval_pow, eval_X, eval_C]
      linear_combination heq
    calc (Finset.univ.filter (fun b : ZMod p => a ^ 2 + b ^ 2 = s)).card
        ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ = 2 := hq_nd
  calc ∑ a : ZMod p, (Finset.univ.filter (fun b : ZMod p => a ^ 2 + b ^ 2 = s)).card
      ≤ ∑ _a : ZMod p, 2 := Finset.sum_le_sum fun a _ => hle a
    _ = p * 2 := by simp [ZMod.card]
    _ = 2 * p := mul_comm p 2

end FiE1CorrelationProof

theorem Conjectures.QuadraticPrimes.FiE1Correlation : (∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime], 2 < p →
let V := ZMod p × ZMod p
let N := fun x : V => x.1^2 + x.2^2
∀ a : ZMod p, a ≠ 0 →
let b := fun x : V => a / N x
let D := fun (x z : V) => 4*b x*b z - (N (x-z)-b x-b z)^2
let χ := quadraticChar (ZMod p)
let U := Finset.univ.filter (fun z : V => N z ≠ 0)
∀ x ∈ U, ∃ bad : Finset V, (bad.card : ℝ) ≤ B*p ∧
  ∀ y ∈ U, y ∉ bad → |(((∑ z ∈ U, χ (D x z * D y z)) : ℤ) : ℝ)| ≤ A*p*Real.sqrt p) := by
  classical
  obtain ⟨M, hQuart⟩ := Conjectures.QuadraticPrimes.FiE1QuarticExceptions
  refine ⟨10 + 2 * (M : ℝ), 2, ?_, by norm_num, ?_⟩
  · have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  intro p hp hp2 V N a ha b D χ U x hxU
  have hNx : N x ≠ 0 := (Finset.mem_filter.mp hxU).2
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hι_ne : ∀ {z : ZMod p}, z ≠ 0 → ι z ≠ 0 :=
    fun hz h => hz (hι_inj (h.trans (map_zero ι).symm))
  obtain ⟨i, hi2⟩ := FiE1CorrelationProof.exists_sqrt_neg_one (K := K)
  have hi_ne : i ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hi2
    exact neg_ne_zero.mpr (one_ne_zero (α := K)) hi2.symm
  let u : V → K := fun z => ι z.1 + i * ι z.2
  let v : V → K := fun z => ι z.1 - i * ι z.2
  have huv_eq : ∀ z : V, u z * v z = ι (N z) := by
    intro z
    dsimp only [u, v, N]
    simp only [map_add, map_pow]
    linear_combination -ι z.2 ^ 2 * hi2
  let Su : Finset V := Finset.univ.filter (fun y : V => u y = u x)
  let Sv : Finset V := Finset.univ.filter (fun y : V => v y = v x)
  have hSu_card : Su.card ≤ p := by
    have hinj : Set.InjOn Prod.fst (Su : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hfst
      have hu₁ : u y₁ = u x := (Finset.mem_filter.mp hy₁).2
      have hu₂ : u y₂ = u x := (Finset.mem_filter.mp hy₂).2
      have heq : ι y₁.1 + i * ι y₁.2 = ι y₂.1 + i * ι y₂.2 := hu₁.trans hu₂.symm
      rw [hfst] at heq
      have h2 : i * ι y₁.2 = i * ι y₂.2 := add_left_cancel heq
      have hsnd : y₁.2 = y₂.2 := hι_inj (mul_left_cancel₀ hi_ne h2)
      exact Prod.ext hfst hsnd
    calc Su.card = (Su.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := ZMod.card p
  have hSv_card : Sv.card ≤ p := by
    have hinj : Set.InjOn Prod.fst (Sv : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hfst
      have hv₁ : v y₁ = v x := (Finset.mem_filter.mp hy₁).2
      have hv₂ : v y₂ = v x := (Finset.mem_filter.mp hy₂).2
      have heq : ι y₁.1 - i * ι y₁.2 = ι y₂.1 - i * ι y₂.2 := hv₁.trans hv₂.symm
      rw [hfst] at heq
      have h2 : i * ι y₁.2 = i * ι y₂.2 := by linear_combination -heq
      have hsnd : y₁.2 = y₂.2 := hι_inj (mul_left_cancel₀ hi_ne h2)
      exact Prod.ext hfst hsnd
    calc Sv.card = (Sv.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := ZMod.card p
  refine ⟨Su ∪ Sv, ?_, ?_⟩
  · have hcard : (Su ∪ Sv).card ≤ 2 * p :=
      (Finset.card_union_le Su Sv).trans (by omega)
    have hcardR : ((Su ∪ Sv).card : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa [Nat.cast_mul] using hcardR
  · intro y hyU hy_not
    have hNy : N y ≠ 0 := (Finset.mem_filter.mp hyU).2
    have hux_ne : u x ≠ u y := fun h =>
      hy_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩))
    have hvx_ne : v x ≠ v y := fun h =>
      hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩))
    have huxvx : u x * v x ≠ 0 := by rw [huv_eq]; exact hι_ne hNx
    have huyvy : u y * v y ≠ 0 := by rw [huv_eq]; exact hι_ne hNy
    obtain ⟨badS, hbadS_card, hbadS_sq⟩ :=
      hQuart p hp2 K (ι a) (u x) (v x) (u y) (v y) (hι_ne ha) huxvx huyvy hux_ne hvx_ne
    let S0 : Finset (ZMod p) := Finset.univ.erase 0
    have hmaps : ∀ z ∈ U, N z ∈ S0 := fun z hz =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_univ _⟩
    have hsum_fib : (∑ z ∈ U, χ (D x z * D y z)) =
        ∑ s ∈ S0, ∑ z ∈ Finset.univ.filter (fun z : V => N z = s), χ (D x z * D y z) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hs0, h⟩⟩
    have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
      simpa using Real.sqrt_le_sqrt hp_real
    have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg p
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
    let Fsum : ZMod p → ℤ := fun s =>
      ∑ z ∈ Finset.univ.filter (fun z : V => N z = s), χ (D x z * D y z)
    have hgood_bound : ∀ s ∈ S0 \ badS, |(Fsum s : ℝ)| ≤ 10 * Real.sqrt p := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs).1).1
      have hs_not : s ∉ badS := (Finset.mem_sdiff.mp hs).2
      obtain ⟨w, hNw, hparam⟩ :=
        FiE1CircleHelper.circleParam p hp2 a ha s hs0
      let T : Polynomial (ZMod p) := Polynomial.X
      let H := 1 + T ^ 2
      let R := fun (w : V) => Polynomial.C w.1 * (1 - T ^ 2) - Polynomial.C (2 * w.2) * T
      let S := fun (w : V) => Polynomial.C w.2 * (1 - T ^ 2) + Polynomial.C (2 * w.1) * T
      let G := fun (s : ZMod p) (w x : V) =>
        Polynomial.C (4 * b x * a / s) * H ^ 2 -
          (Polynomial.C (N x + s - b x - a / s) * H -
            Polynomial.C (2 * x.1) * R w - Polynomial.C (2 * x.2) * S w) ^ 2
      let P : Polynomial (ZMod p) := G s w x * G s w y
      let Psum : ℤ := ∑ t : ZMod p, χ (P.eval t)
      have hdiffZ : |Fsum s - Psum| ≤ (3 : ℤ) := hparam x y hNx hNy
      have hdiffR : |(Fsum s : ℝ) - (Psum : ℝ)| ≤ 3 := by
        have hcast : ((|Fsum s - Psum| : ℤ) : ℝ) ≤ ((3 : ℤ) : ℝ) := by exact_mod_cast hdiffZ
        simpa only [Int.cast_abs, Int.cast_sub, Int.cast_ofNat] using hcast
      have hmob : Squarefree P ∧ 7 ≤ P.natDegree ∧ P.natDegree ≤ 8 :=
        Conjectures.QuadraticPrimes.FiE1MobiusTransfer p hp2 a ha K i hi2
          x y w s hNx hNy hs0 hNw (hbadS_sq s hs0 hs_not)
      have hweil : |(Psum : ℝ)| ≤ ((P.natDegree : ℝ) - 1) * Real.sqrt p :=
        Conjectures.QuadraticPrimes.FiE1WeilDegreeEight p hp2 P
          hmob.1 (by omega) hmob.2.2
      have hdeg_le : (P.natDegree : ℝ) - 1 ≤ 7 := by
        have h8 : (P.natDegree : ℝ) ≤ 8 := by exact_mod_cast hmob.2.2
        linarith
      have hweil7 : |(Psum : ℝ)| ≤ 7 * Real.sqrt p :=
        hweil.trans (mul_le_mul_of_nonneg_right hdeg_le hsqrt_nn)
      have htri : |(Fsum s : ℝ)| ≤ |(Fsum s : ℝ) - (Psum : ℝ)| + |(Psum : ℝ)| := by
        simpa only [sub_add_cancel] using abs_add_le ((Fsum s : ℝ) - (Psum : ℝ)) (Psum : ℝ)
      linarith
    have hbad_bound : ∀ s ∈ S0 ∩ badS, |(Fsum s : ℝ)| ≤ 2 * (p : ℝ) * Real.sqrt p := by
      intro s _
      have habs : |(Fsum s : ℝ)| ≤
          ((Finset.univ.filter (fun z : V => N z = s)).card : ℝ) := by
        dsimp only [Fsum]
        rw [Int.cast_sum]
        calc |∑ z ∈ Finset.univ.filter (fun z : V => N z = s), ((χ (D x z * D y z) : ℤ) : ℝ)|
            ≤ ∑ z ∈ Finset.univ.filter (fun z : V => N z = s), |((χ (D x z * D y z) : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z ∈ Finset.univ.filter (fun z : V => N z = s), (1 : ℝ) :=
              Finset.sum_le_sum fun z _ => FiE1CorrelationProof.quadraticChar_abs_le_one _
          _ = ((Finset.univ.filter (fun z : V => N z = s)).card : ℝ) := by simp
      have hcard_le : ((Finset.univ.filter (fun z : V => N z = s)).card : ℝ) ≤ 2 * (p : ℝ) := by
        have hnat := FiE1CorrelationProof.card_circle_le_two_mul_p s
        have hR : ((Finset.univ.filter (fun z : V => N z = s)).card : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_mul] using hR
      calc |(Fsum s : ℝ)| ≤ 2 * (p : ℝ) := habs.trans hcard_le
        _ = 2 * (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ 2 * (p : ℝ) * Real.sqrt p := mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
    have hsplit : S0 = (S0 \ badS) ∪ (S0 ∩ badS) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj : Disjoint (S0 \ badS) (S0 ∩ badS) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hS0_card : ((S0 \ badS).card : ℝ) ≤ (p : ℝ) := by
      have hle : (S0 \ badS).card ≤ p := by
        calc (S0 \ badS).card ≤ S0.card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = p := ZMod.card p
      exact_mod_cast hle
    have hbad_inter_card : ((S0 ∩ badS).card : ℝ) ≤ (M : ℝ) := by
      have hle : (S0 ∩ badS).card ≤ M :=
        (Finset.card_le_card Finset.inter_subset_right).trans hbadS_card
      exact_mod_cast hle
    rw [hsum_fib]
    change |((∑ s ∈ S0, Fsum s : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sum, hsplit, Finset.sum_union hdisj]
    have h1 : |∑ s ∈ S0 \ badS, (Fsum s : ℝ)| ≤ 10 * (p : ℝ) * Real.sqrt p := by
      calc |∑ s ∈ S0 \ badS, (Fsum s : ℝ)|
          ≤ ∑ s ∈ S0 \ badS, |(Fsum s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ S0 \ badS, (10 * Real.sqrt p) := Finset.sum_le_sum hgood_bound
        _ = ((S0 \ badS).card : ℝ) * (10 * Real.sqrt p) := by simp
        _ ≤ (p : ℝ) * (10 * Real.sqrt p) :=
            mul_le_mul_of_nonneg_right hS0_card (by positivity)
        _ = 10 * (p : ℝ) * Real.sqrt p := by ring
    have h2 : |∑ s ∈ S0 ∩ badS, (Fsum s : ℝ)| ≤ 2 * (M : ℝ) * (p : ℝ) * Real.sqrt p := by
      calc |∑ s ∈ S0 ∩ badS, (Fsum s : ℝ)|
          ≤ ∑ s ∈ S0 ∩ badS, |(Fsum s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ S0 ∩ badS, (2 * (p : ℝ) * Real.sqrt p) := Finset.sum_le_sum hbad_bound
        _ = ((S0 ∩ badS).card : ℝ) * (2 * (p : ℝ) * Real.sqrt p) := by simp
        _ ≤ (M : ℝ) * (2 * (p : ℝ) * Real.sqrt p) :=
            mul_le_mul_of_nonneg_right hbad_inter_card (by positivity)
        _ = 2 * (M : ℝ) * (p : ℝ) * Real.sqrt p := by ring
    calc |(∑ s ∈ S0 \ badS, (Fsum s : ℝ)) + ∑ s ∈ S0 ∩ badS, (Fsum s : ℝ)|
        ≤ |∑ s ∈ S0 \ badS, (Fsum s : ℝ)| + |∑ s ∈ S0 ∩ badS, (Fsum s : ℝ)| := abs_add_le _ _
      _ ≤ 10 * (p : ℝ) * Real.sqrt p + 2 * (M : ℝ) * (p : ℝ) * Real.sqrt p := add_le_add h1 h2
      _ = (10 + 2 * (M : ℝ)) * (p : ℝ) * Real.sqrt p := by ring
