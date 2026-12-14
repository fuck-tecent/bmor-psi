import Mathlib
import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.RadicalFactors

/- Adapted from laoshucike, SquarefullRadicalSingleLog3 (8300ef3e), and
   Miyamoto-Renya/ABC-RESEARCH (799aa19f), Apache License 2.0.
   Split into modules and renamed the helper namespace. -/

namespace Mahler1933RadicalAux

open Nat Finset BigOperators Matrix

noncomputable def boxCoord130 (m : ℕ) (hm : 1 ≤ m) (p : ℝ) : Fin m :=
  ⟨min (m - 1) ⌊(m : ℝ) * (p + 1 / 2)⌋₊, by omega⟩

lemma boxCoord130_close {m : ℕ} (hm : 1 ≤ m) {p₁ p₂ : ℝ}
    (hp₁ : -(1 / 2 : ℝ) ≤ p₁ ∧ p₁ ≤ 1 / 2)
    (hp₂ : -(1 / 2 : ℝ) ≤ p₂ ∧ p₂ ≤ 1 / 2)
    (heq : boxCoord130 m hm p₁ = boxCoord130 m hm p₂) :
    |p₁ - p₂| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbound : ∀ p : ℝ, -(1 / 2 : ℝ) ≤ p ∧ p ≤ 1 / 2 →
      ((boxCoord130 m hm p).val : ℝ) ≤ (m : ℝ) * (p + 1 / 2) ∧
      (m : ℝ) * (p + 1 / 2) ≤ ((boxCoord130 m hm p).val : ℝ) + 1 := by
    intro p hp
    dsimp only [boxCoord130]
    have hu_nn : 0 ≤ (m : ℝ) * (p + 1 / 2) := mul_nonneg hm_pos.le (by linarith)
    have hu_hi : (m : ℝ) * (p + 1 / 2) ≤ (m : ℝ) := by nlinarith
    set fl := ⌊(m : ℝ) * (p + 1 / 2)⌋₊
    by_cases hle : fl ≤ m - 1
    · rw [min_eq_right hle]
      exact ⟨Nat.floor_le hu_nn, (Nat.lt_floor_add_one _).le⟩
    · push Not at hle
      rw [min_eq_left hle.le]
      have hfl_ge_m : m ≤ fl := by omega
      have hmu_ge_m : (m : ℝ) ≤ (m : ℝ) * (p + 1 / 2) :=
        le_trans (by exact_mod_cast hfl_ge_m) (Nat.floor_le hu_nn)
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm]; simp
      rw [hm1_cast]
      constructor <;> linarith
  rcases hbound p₁ hp₁ with ⟨h1_lo, h1_hi⟩
  rcases hbound p₂ hp₂ with ⟨h2_lo, h2_hi⟩
  rw [heq] at h1_lo h1_hi
  have hm_abs : |(m : ℝ) * (p₁ - p₂)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hm_pos] at hm_abs
  rw [le_div_iff₀ hm_pos, mul_comm]
  exact hm_abs

/-- 상자-잉여류 비둘기집 원리 (`exists_pigeonhole_Q_unit_fiber`):
    `1 ≤ j ≤ J`, `1 ≤ ρ ≤ M_ρ < Q₀` 쌍들을 `(ZMod Q₀) × (Fin s → Fin m)` (`Q₀ * m^s`개 클래스)로
    분류하여, 서로 다른 `j` 인덱스들로 이루어진 충돌 집합 `H_set ⊆ [1, J]`과 보정 인자 `ρ_of`를 추출한다. -/
lemma exists_pigeonhole_Q_unit_fiber
    {s m J M_ρ Q₀ A : ℕ}
    (hm : 1 ≤ m) (hJ : 1 ≤ J) (hMρ : 1 ≤ M_ρ) (hMρ_lt : M_ρ < Q₀)
    (α : Fin s → ℕ) (hα_cop : ∀ k : Fin s, Nat.Coprime (α k) Q₀)
    (e_vec : Fin s → ℤ) (hA : 1 ≤ A) :
    let f_vec : ℕ → Fin s → ℤ := fun j k => ⌊(j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2⌋
    let num_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (f_vec j k).toNat
    let den_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (-f_vec j k).toNat
    ∃ (H_set : Finset ℕ) (ρ_of : ℕ → ℕ),
      H_set.Nonempty ∧
      (∀ j ∈ H_set, 1 ≤ j ∧ j ≤ J) ∧
      (∀ j ∈ H_set, 1 ≤ ρ_of j ∧ ρ_of j ≤ M_ρ) ∧
      (J : ℝ) * (M_ρ : ℝ) ≤ (Q₀ : ℝ) * ((m : ℝ) ^ s) * (H_set.card : ℝ) ∧
      (∀ j₁ ∈ H_set, ∀ j₂ ∈ H_set, ∀ k : Fin s,
        |((f_vec j₁ k : ℝ) - (j₁ : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
          ((f_vec j₂ k : ℝ) - (j₂ : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (m : ℝ)) ∧
      (∀ j₁ ∈ H_set, ∀ j₂ ∈ H_set,
        (Q₀ : ℤ) ∣ ((ρ_of j₁ * num_j j₁ * den_j j₂ : ℕ) : ℤ) -
          ((ρ_of j₂ * num_j j₂ * den_j j₁ : ℕ) : ℤ)) := by
  classical
  intro f_vec num_j den_j
  have hQ0_ge2 : 2 ≤ Q₀ := by omega
  haveI : NeZero Q₀ := ⟨by omega⟩
  have hnum_cop : ∀ j : ℕ, Nat.Coprime (num_j j) Q₀ := fun j =>
    Nat.Coprime.prod_left fun k _ => (hα_cop k).pow_left _
  have hden_cop : ∀ j : ℕ, Nat.Coprime (den_j j) Q₀ := fun j =>
    Nat.Coprime.prod_left fun k _ => (hα_cop k).pow_left _
  let p_rem : ℕ → Fin s → ℝ := fun j k => (f_vec j k : ℝ) - (j : ℝ) * (e_vec k : ℝ) / (A : ℝ)
  have hp_rem_bd : ∀ j k, -(1 / 2 : ℝ) ≤ p_rem j k ∧ p_rem j k ≤ 1 / 2 := by
    intro j k
    dsimp only [p_rem, f_vec]
    have h1 := Int.floor_le ((j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2)
    constructor <;> linarith
  let resMod : ℕ → ℕ → ZMod Q₀ := fun j ρ =>
    (ρ : ZMod Q₀) * (num_j j : ZMod Q₀) * ((ZMod.unitOfCoprime (den_j j) (hden_cop j))⁻¹ : Units (ZMod Q₀))
  let classFn : ℕ × ℕ → ZMod Q₀ × (Fin s → Fin m) := fun jp =>
    (resMod jp.1 jp.2, fun k => boxCoord130 m hm (p_rem jp.1 k))
  let Pairs : Finset (ℕ × ℕ) := Finset.Icc 1 J ×ˢ Finset.Icc 1 M_ρ
  let Classes : Finset (ZMod Q₀ × (Fin s → Fin m)) := Finset.univ
  have hClasses_ne : Classes.Nonempty := by
    refine ⟨(0, fun _ => ⟨0, hm⟩), Finset.mem_univ _⟩
  have hClasses_card : Classes.card = Q₀ * m ^ s := by
    simp only [Classes, Finset.card_univ, Fintype.card_prod, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
  have hPairs_card : Pairs.card = J * M_ρ := by
    simp [Pairs, Nat.card_Icc]
  -- Partition `Pairs` into fibers of `classFn` and pick the largest fiber!
  obtain ⟨cl₀, _, hcl₀_max⟩ :=
    Classes.exists_max_image (fun cl => (Pairs.filter (fun jp => classFn jp = cl)).card) hClasses_ne
  set Fiber := Pairs.filter (fun jp => classFn jp = cl₀)
  have hsum_fibers : Pairs.card ≤ Classes.card * Fiber.card := by
    have hpart : Pairs.card = ∑ cl ∈ Classes, (Pairs.filter (fun jp => classFn jp = cl)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext jp; simp [Classes]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro jp h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ cl ∈ Classes, (Pairs.filter (fun jp => classFn jp = cl)).card
        ≤ ∑ _cl ∈ Classes, Fiber.card := Finset.sum_le_sum fun cl hcl => hcl₀_max cl hcl
      _ = Classes.card * Fiber.card := by rw [Finset.sum_const, smul_eq_mul]
  have hFiber_ne : Fiber.Nonempty := by
    have hpos : 0 < Classes.card * Fiber.card :=
      lt_of_lt_of_le (by rw [hPairs_card]; exact Nat.mul_pos hJ hMρ) hsum_fibers
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  -- Show `Prod.fst` is injective on `Fiber`!
  have hinj_fst : Set.InjOn Prod.fst (Fiber : Set (ℕ × ℕ)) := by
    intro jp₁ h₁ jp₂ h₂ hj_eq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hp₁_mem, hcl₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hp₂_mem, hcl₂⟩
    have hres_eq : resMod jp₁.1 jp₁.2 = resMod jp₂.1 jp₂.2 :=
      congrArg Prod.fst (hcl₁.trans hcl₂.symm)
    rw [← hj_eq] at hres_eq
    dsimp only [resMod] at hres_eq
    -- Multiply by units `unitOfCoprime (den_j jp₁.1)` and `(unitOfCoprime (num_j jp₁.1))⁻¹` in `ZMod Q₀`!
    let u_den := ZMod.unitOfCoprime (den_j jp₁.1) (hden_cop jp₁.1)
    let u_num := ZMod.unitOfCoprime (num_j jp₁.1) (hnum_cop jp₁.1)
    have hmul_den :
        (jp₁.2 : ZMod Q₀) * (num_j jp₁.1 : ZMod Q₀) * ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u_den : ZMod Q₀) =
        (jp₂.2 : ZMod Q₀) * (num_j jp₁.1 : ZMod Q₀) * ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u_den : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * (u_den : ZMod Q₀)) hres_eq
    have hu_den_inv : ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u_den : ZMod Q₀) = 1 :=
      Units.inv_mul u_den
    rw [mul_assoc _ ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) _, hu_den_inv, mul_one,
        mul_assoc _ ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) _, hu_den_inv, mul_one] at hmul_den
    have hnum_coe : (num_j jp₁.1 : ZMod Q₀) = (u_num : ZMod Q₀) := by simp [u_num]
    rw [hnum_coe] at hmul_den
    have hmul_num :
        (jp₁.2 : ZMod Q₀) * (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) =
        (jp₂.2 : ZMod Q₀) * (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀)) hmul_den
    have hu_num_inv : (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) = 1 :=
      Units.mul_inv u_num
    rw [mul_assoc, hu_num_inv, mul_one, mul_assoc, hu_num_inv, mul_one] at hmul_num
    -- Now `(jp₁.2 : ZMod Q₀) = (jp₂.2 : ZMod Q₀)` and `1 ≤ jp₁.2, jp₂.2 ≤ M_ρ < Q₀`!
    have hρ₁_lt : jp₁.2 < Q₀ := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁_mem).2).2; omega
    have hρ₂_lt : jp₂.2 < Q₀ := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂_mem).2).2; omega
    have hval := congrArg ZMod.val hmul_num
    rw [ZMod.val_natCast_of_lt hρ₁_lt, ZMod.val_natCast_of_lt hρ₂_lt] at hval
    exact Prod.ext hj_eq hval
  let H_set : Finset ℕ := Fiber.image Prod.fst
  have hH_card : H_set.card = Fiber.card := Finset.card_image_of_injOn hinj_fst
  have hH_ne : H_set.Nonempty := hFiber_ne.image Prod.fst
  have hchoose_ρ : ∀ j : ℕ, j ∈ H_set → ∃ ρ : ℕ, (j, ρ) ∈ Fiber := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨j', ρ⟩, hmem, rfl⟩
    exact ⟨ρ, hmem⟩
  let ρ_of : ℕ → ℕ := fun j => if hj : j ∈ H_set then (hchoose_ρ j hj).choose else 1
  have hρ_mem : ∀ j ∈ H_set, (j, ρ_of j) ∈ Fiber := by
    intro j hj; dsimp only [ρ_of]; rw [dif_pos hj]; exact (hchoose_ρ j hj).choose_spec
  refine ⟨H_set, ρ_of, hH_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := (Finset.mem_filter.mp (hρ_mem j hj)).1
    exact Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
  · intro j hj
    have hp := (Finset.mem_filter.mp (hρ_mem j hj)).1
    exact Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
  · rw [hH_card]
    have hnat_le : J * M_ρ ≤ (Q₀ * m ^ s) * Fiber.card := by
      rw [← hPairs_card, ← hClasses_card]
      exact hsum_fibers
    exact_mod_cast hnat_le
  · intro j₁ hj₁ j₂ hj₂ k
    have hcl₁ := (Finset.mem_filter.mp (hρ_mem j₁ hj₁)).2
    have hcl₂ := (Finset.mem_filter.mp (hρ_mem j₂ hj₂)).2
    have hbox_eq : boxCoord130 m hm (p_rem j₁ k) = boxCoord130 m hm (p_rem j₂ k) :=
      congrFun (congrArg Prod.snd (hcl₁.trans hcl₂.symm)) k
    exact boxCoord130_close hm (hp_rem_bd j₁ k) (hp_rem_bd j₂ k) hbox_eq
  · intro j₁ hj₁ j₂ hj₂
    have hcl₁ := (Finset.mem_filter.mp (hρ_mem j₁ hj₁)).2
    have hcl₂ := (Finset.mem_filter.mp (hρ_mem j₂ hj₂)).2
    have hres_eq : resMod j₁ (ρ_of j₁) = resMod j₂ (ρ_of j₂) :=
      congrArg Prod.fst (hcl₁.trans hcl₂.symm)
    dsimp only [resMod] at hres_eq
    let u₁ := ZMod.unitOfCoprime (den_j j₁) (hden_cop j₁)
    let u₂ := ZMod.unitOfCoprime (den_j j₂) (hden_cop j₂)
    have hmul : (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)) hres_eq
    have hu₁ : ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₁ : ZMod Q₀) = 1 := Units.inv_mul u₁
    have hu₂ : ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₂ : ZMod Q₀) = 1 := Units.inv_mul u₂
    have hlhs : (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * (den_j j₂ : ZMod Q₀) := by
      have hcoe₂ : (u₂ : ZMod Q₀) = (den_j j₂ : ZMod Q₀) := by simp [u₂]
      calc (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
            (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)
          = (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) *
              (((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₁ : ZMod Q₀)) * (u₂ : ZMod Q₀) := by ring
        _ = (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * (den_j j₂ : ZMod Q₀) := by
            rw [hu₁, mul_one, hcoe₂]
    have hrhs : (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * (den_j j₁ : ZMod Q₀) := by
      have hcoe₁ : (u₁ : ZMod Q₀) = (den_j j₁ : ZMod Q₀) := by simp [u₁]
      calc (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
            (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)
          = (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) *
              (((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₂ : ZMod Q₀)) * (u₁ : ZMod Q₀) := by ring
        _ = (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * (den_j j₁ : ZMod Q₀) := by
            rw [hu₂, mul_one, hcoe₁]
    rw [hlhs, hrhs] at hmul
    have hz_sub : ((((ρ_of j₁ * num_j j₁ * den_j j₂ : ℕ) : ℤ) -
        ((ρ_of j₂ * num_j j₂ * den_j j₁ : ℕ) : ℤ) : ℤ) : ZMod Q₀) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz_sub

/-! ### Sub-part 4E: 원주 버킷 → 슬래브 방향 벡터 $v_i \equiv i \pmod m$ 변환 및 분모 소거 높이 상계 -/

lemma natCast_natAbs_eq_abs_130 (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  have hcast : ((z.natAbs : ℕ) : ℝ) = ((z.natAbs : ℤ) : ℝ) := (Int.cast_natCast z.natAbs).symm
  rcases le_or_gt 0 z with hz | hz
  · have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    rw [hcast, h1, abs_of_nonneg (by exact_mod_cast hz)]
  · have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    rw [hcast, h1, Int.cast_neg, abs_of_neg (by exact_mod_cast hz)]

/-- `r = 8 * m`개의 원주 버킷을 모두 맞히는 소수 `q`로부터 기준점 `j_star`와 `m`개 방향점 `j_sel i`를 선택하여
    슬래브 방향 벡터 `v i ≡ i (mod m)`, `2 * |v i| ≤ m * q`, `|(j_sel i - j_star)/A - v i/(m q)| ≤ 1/(8 m q)`를 구성한다. -/
lemma arc_buckets_to_slab_vectors
    {m q A J : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hA : 1 ≤ A) (h16mJ : 16 * m * J ≤ A)
    (H_set : Finset ℕ) (hH_sub : ∀ j ∈ H_set, 1 ≤ j ∧ j ≤ J)
    (hhit : ∀ b : Fin (8 * m), ∃ j ∈ H_set,
      (b.val : ℝ) / ((8 * m : ℕ) : ℝ) ≤ Int.fract ((q : ℝ) * (j : ℝ) / (A : ℝ)) ∧
      Int.fract ((q : ℝ) * (j : ℝ) / (A : ℝ)) < ((b.val : ℝ) + 1) / ((8 * m : ℕ) : ℝ)) :
    ∃ (j_star : ℕ) (j_sel : Fin m → ℕ) (v : Fin m → ℤ),
      j_star ∈ H_set ∧
      (∀ i : Fin m, j_sel i ∈ H_set) ∧
      (∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ)) ∧
      (∀ i : Fin m, 2 * (v i).natAbs ≤ m * q) ∧
      (∀ i : Fin m,
        |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
          1 / (8 * ((m * q : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have h8m_pos : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * m)
  have hmq_pos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * q)
  obtain ⟨j_star, hj_star_mem, hjs_lo, hjs_hi⟩ := hhit ⟨0, by omega⟩
  let b_of : Fin m → Fin (8 * m) := fun i => ⟨8 * i.val, by omega⟩
  let j_sel : Fin m → ℕ := fun i => (hhit (b_of i)).choose
  have hj_sel_mem : ∀ i : Fin m, j_sel i ∈ H_set := fun i => (hhit (b_of i)).choose_spec.1
  have hj_sel_lo : ∀ i : Fin m,
      ((8 * i.val : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ) ≤ Int.fract ((q : ℝ) * (j_sel i : ℝ) / (A : ℝ)) :=
    fun i => (hhit (b_of i)).choose_spec.2.1
  have hj_sel_hi : ∀ i : Fin m,
      Int.fract ((q : ℝ) * (j_sel i : ℝ) / (A : ℝ)) <
        (((8 * i.val : ℕ) : ℝ) + 1) / ((8 * m : ℕ) : ℝ) :=
    fun i => (hhit (b_of i)).choose_spec.2.2
  let v : Fin m → ℤ := fun i =>
    (m : ℤ) * (⌊(q : ℝ) * (j_sel i : ℝ) / (A : ℝ)⌋ - ⌊(q : ℝ) * (j_star : ℝ) / (A : ℝ)⌋) +
      (i.val : ℤ)
  have hv_mod : ∀ i : Fin m, v i % (m : ℤ) = (i.val : ℤ) := by
    intro i
    dsimp only [v]
    rw [add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)
  -- Core approximation `|(m : ℝ) * (q : ℝ) * (j_sel i - j_star) / A - v i| ≤ 1 / 8`!
  have hv_approx_raw : ∀ i : Fin m,
      |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ)| ≤ 1 / 8 := by
    intro i
    set x_i : ℝ := (q : ℝ) * (j_sel i : ℝ) / (A : ℝ)
    set x_s : ℝ := (q : ℝ) * (j_star : ℝ) / (A : ℝ)
    have hx_i_eq : (⌊x_i⌋ : ℝ) + Int.fract x_i = x_i := Int.floor_add_fract x_i
    have hx_s_eq : (⌊x_s⌋ : ℝ) + Int.fract x_s = x_s := Int.floor_add_fract x_s
    have hdiff_x : (q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) = x_i - x_s := by
      dsimp only [x_i, x_s]; ring
    have hv_cast : (v i : ℝ) = (m : ℝ) * ((⌊x_i⌋ : ℝ) - (⌊x_s⌋ : ℝ)) + (i.val : ℝ) := by
      dsimp only [v, x_i, x_s]; push_cast; ring
    have hjs0 : 0 ≤ 8 * (m : ℝ) * Int.fract x_s := by
      have := Int.fract_nonneg x_s; positivity
    have hjs1 : 8 * (m : ℝ) * Int.fract x_s < 1 := by
      have h1 := (lt_div_iff₀ h8m_pos).mp hjs_hi
      push_cast at h1; linarith
    have hji0 : 8 * (i.val : ℝ) ≤ 8 * (m : ℝ) * Int.fract x_i := by
      have h1 := (div_le_iff₀ h8m_pos).mp (hj_sel_lo i)
      push_cast at h1; linarith
    have hji1 : 8 * (m : ℝ) * Int.fract x_i < 8 * (i.val : ℝ) + 1 := by
      have h1 := (lt_div_iff₀ h8m_pos).mp (hj_sel_hi i)
      push_cast at h1; linarith
    have hrew : (m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ) =
        (m : ℝ) * (Int.fract x_i - Int.fract x_s) - (i.val : ℝ) := by
      rw [hdiff_x, hv_cast]
      linarith [congrArg ((m : ℝ) * ·) hx_i_eq, congrArg ((m : ℝ) * ·) hx_s_eq]
    rw [hrew, abs_le]
    constructor <;> linarith
  have hv_approx : ∀ i : Fin m,
      |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
        1 / (8 * ((m * q : ℕ) : ℝ)) := by
    intro i
    have hmq_eq : ((m * q : ℕ) : ℝ) = (m : ℝ) * (q : ℝ) := Nat.cast_mul m q
    have hrew : ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ) =
        ((m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ)) /
          ((m * q : ℕ) : ℝ) := by
      rw [hmq_eq]
      field_simp [hm_pos.ne', hq_pos.ne', hA_pos.ne']
    rw [hrew, abs_div, abs_of_pos hmq_pos]
    have h1 := div_le_div_of_nonneg_right (hv_approx_raw i) hmq_pos.le
    have h2 : (1 / 8 : ℝ) / ((m * q : ℕ) : ℝ) = 1 / (8 * ((m * q : ℕ) : ℝ)) := by ring
    rwa [h2] at h1
  have hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q := by
    intro i
    rcases hH_sub j_star hj_star_mem with ⟨hjs_1, hjs_J⟩
    rcases hH_sub (j_sel i) (hj_sel_mem i) with ⟨hji_1, hji_J⟩
    have hj_abs : |(j_sel i : ℝ) - (j_star : ℝ)| ≤ (J : ℝ) := by
      rw [abs_le]
      have h1 : (1 : ℝ) ≤ (j_star : ℝ) := by exact_mod_cast hjs_1
      have h2 : (j_star : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjs_J
      have h3 : (1 : ℝ) ≤ (j_sel i : ℝ) := by exact_mod_cast hji_1
      have h4 : (j_sel i : ℝ) ≤ (J : ℝ) := by exact_mod_cast hji_J
      constructor <;> linarith
    have h16mJ_r : 16 * (m : ℝ) * (J : ℝ) ≤ (A : ℝ) := by exact_mod_cast h16mJ
    have hmain_abs : |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))| ≤
        (q : ℝ) / 16 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos hq_pos, abs_of_pos hA_pos,
          ← mul_div_assoc, div_le_div_iff₀ hA_pos (by norm_num)]
      have hmulJ : (m : ℝ) * ((q : ℝ) * |(j_sel i : ℝ) - (j_star : ℝ)|) ≤
          (m : ℝ) * ((q : ℝ) * (J : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hj_abs hq_pos.le) hm_pos.le
      nlinarith
    have hv_abs : |(v i : ℝ)| ≤ (q : ℝ) / 16 + 1 / 8 := by
      have htri : |(v i : ℝ)| ≤
          |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))| +
          |(m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v i : ℝ)| := by
        have hsub := abs_sub_le ((v i : ℝ))
          ((m : ℝ) * ((q : ℝ) * ((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at hsub
        linarith
      linarith [hv_approx_raw i]
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h2v_r : 2 * (((v i).natAbs : ℕ) : ℝ) ≤ ((m * q : ℕ) : ℝ) := by
      rw [natCast_natAbs_eq_abs_130, Nat.cast_mul]
      nlinarith
    exact_mod_cast h2v_r
  exact ⟨j_star, j_sel, v, hj_star_mem, hj_sel_mem, hv_mod, hv_bound, hv_approx⟩

lemma neg_one_pow_add_toNat_130 {x : ℤ} {K : ℕ} (hxK : 0 ≤ x + (K : ℤ)) :
    ((-1 : ℚ) ^ (x + (K : ℤ)).toNat) = (-1 : ℚ) ^ K * (-1 : ℚ) ^ x.natAbs := by
  rcases le_or_gt 0 x with hx | hx
  · have heq : (x + (K : ℤ)).toNat = K + x.natAbs := by omega
    rw [heq, pow_add]
  · have hadd : (x + (K : ℤ)).toNat + x.natAbs = K := by omega
    have h1 : ((-1 : ℚ) ^ (x + (K : ℤ)).toNat) * (-1 : ℚ) ^ x.natAbs = (-1 : ℚ) ^ K := by
      rw [← pow_add, hadd]
    have hsq : ((-1 : ℚ) ^ x.natAbs) * ((-1 : ℚ) ^ x.natAbs) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℚ) ^ (x + (K : ℤ)).toNat
        = ((-1 : ℚ) ^ (x + (K : ℤ)).toNat * (-1 : ℚ) ^ x.natAbs) * (-1 : ℚ) ^ x.natAbs := by
          rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ℚ) ^ K * (-1 : ℚ) ^ x.natAbs := by rw [h1]

lemma finset_prod_zpow_eq_zpow_sum_130 {ι : Type*} (S : Finset ι) {u : ℚ} (hu : u ≠ 0)
    (f : ι → ℤ) : (∏ i ∈ S, u ^ (f i)) = u ^ (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hu, ih]


set_option maxHeartbeats 800000 in
lemma slab_denominator_clearing_and_height
    {a b c s m q A J a_sf b_sf : ℕ} {W L_R : ℝ}
    (ha : 1 ≤ a) (hb : a ≤ b) (habc : a + b = c)
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hA : 1 ≤ A)
    (ha_sf_pos : 1 ≤ a_sf) (hb_sf_pos : 1 ≤ b_sf)
    (hab_sf_le : a_sf * b_sf ≤ rad130 (a * b * c))
    (hW_sq : Real.log (sqfullRad130 (a * b * c) : ℝ) ≤ W) (_hW_nn : 0 ≤ W)
    (hLR_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ L_R) (_hLR_nn : 0 ≤ L_R)
    (α : Fin s → ℕ) (hα_prime : ∀ k : Fin s, (α k).Prime)
    (e_vec : Fin s → ℤ)
    (hprod_sq : (∏ k : Fin s, α k) ≤ sqfullRad130 (a * b * c))
    (hprod_ab_le : (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ≤ a * b)
    (hz_rat : -(a : ℚ) / (b : ℚ) =
      -((a_sf : ℚ) / (b_sf : ℚ)) * ∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)))
    (j_star : ℕ) (j_sel : Fin m → ℕ) (v : Fin m → ℤ)
    (hj_star_le : 1 ≤ j_star ∧ j_star ≤ J)
    (hj_sel_le : ∀ i : Fin m, 1 ≤ j_sel i ∧ j_sel i ≤ J)
    (hJ_sqrt : (J : ℝ) ≤ Real.sqrt (A : ℝ))
    (hv_approx : ∀ i : Fin m,
      |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
        1 / (8 * ((m * q : ℕ) : ℝ)))
    (f_vec : ℕ → Fin s → ℤ)
    (hbox_close : ∀ i : Fin m, ∀ k : Fin s,
      |((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (m : ℝ)) :
    let K : ℕ := (m + 1) * q + q
    let X_max : ℕ := 4 + ⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊
    let g_vec : Fin m → Fin s → ℤ := fun i k => f_vec (j_sel i) k - f_vec j_star k
    let w : Fin m → ℚ := fun i => ∏ k : Fin s, ((α k : ℚ) ^ (g_vec i k))
    let B_max : ℝ := (c : ℝ) ^ 16 *
      Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W + 2 * (X_max : ℝ) * L_R)
    ∃ (b_val : ℤ × (Fin m → ℕ) → ℤ) (γ_num : ℤ),
      γ_num ≠ 0 ∧
      1 ≤ B_max ∧
      Real.log B_max ≤ 16 * Real.log (c : ℝ) +
        2 * ((K / m + 1 : ℕ) : ℝ) * W + 2 * (X_max : ℝ) * L_R ∧
      (∀ xy ∈ slabS m q v,
        (b_val xy : ℚ) = ((γ_num : ℚ) / ((a ^ K : ℕ) : ℚ)) *
          (-(a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ)).toNat * ∏ i : Fin m, (w i) ^ (xy.2 i)) ∧
      (∀ xy ∈ slabS m q v, |(b_val xy : ℝ)| ≤ B_max) := by
  classical
  intro K X_max g_vec w B_max
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc2 : 2 ≤ c := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmq_pos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * q)
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_rpos
  have hα_qne : ∀ k : Fin s, (α k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hα_prime k).ne_zero
  have hasf_qne : (a_sf : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbsf_qne : (b_sf : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let cap_k : Fin s → ℕ := fun k => 4 * (e_vec k).natAbs + (K / m + 1)
  let M_sq : ℕ := ∏ k : Fin s, (α k) ^ (cap_k k)
  have hM_sq_pos : 1 ≤ M_sq := Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _
  let M_den : ℕ := M_sq * (a_sf * b_sf) ^ X_max
  have hM_den_pos : 1 ≤ M_den := Nat.mul_pos hM_sq_pos (pow_pos (Nat.mul_pos ha_sf_pos hb_sf_pos) _)
  let n_exp : ℤ × (Fin m → ℕ) → Fin s → ℤ := fun xy k =>
    xy.1 * e_vec k + ∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k
  let b_val : ℤ × (Fin m → ℕ) → ℤ := fun xy =>
    (-1 : ℤ) ^ xy.1.natAbs *
      (a_sf : ℤ) ^ ((X_max : ℤ) + xy.1).toNat *
      (b_sf : ℤ) ^ ((X_max : ℤ) - xy.1).toNat *
      ∏ k : Fin s, ((α k : ℤ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat)
  let γ_num : ℤ := (-1 : ℤ) ^ K * (M_den : ℤ) * (b : ℤ) ^ K
  have hγ_ne : γ_num ≠ 0 := by
    dsimp only [γ_num]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))
      (pow_ne_zero _ (by omega))
  have hB_ge1 : 1 ≤ B_max := by
    dsimp only [B_max]
    have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ c))
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W + 2 * (X_max : ℝ) * L_R) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hlogB : Real.log B_max ≤ 16 * Real.log (c : ℝ) +
      2 * ((K / m + 1 : ℕ) : ℝ) * W + 2 * (X_max : ℝ) * L_R := by
    dsimp only [B_max]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    rw [Real.log_mul (pow_pos hc_pos 16).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    linarith
  have hx_abs_le : ∀ xy ∈ slabS m q v, xy.1.natAbs ≤ X_max := by
    intro xy hxy
    have hmem := hxy
    simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin] at hmem
    rcases hmem with ⟨⟨_, hy_lt⟩, hslab_lo, hslab_hi⟩
    have hy_sum_le : ∑ i : Fin m, xy.2 i ≤ K := by omega
    have hK_le_2mq : K ≤ 2 * (m * q) := by dsimp only [K]; nlinarith
    have hslab_lo_r : 0 ≤ ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) := by exact_mod_cast hslab_lo
    have hslab_hi_r : ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) ≤ 3 * ((m * q : ℕ) : ℝ) := by
      have h1 : ((m * q : ℕ) : ℤ) * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) ≤
          (K : ℤ) + ((m * q : ℕ) : ℤ) := le_of_lt hslab_hi
      have h1_r : ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
          ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) ≤ (K : ℝ) + ((m * q : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hK_r : (K : ℝ) ≤ 2 * ((m * q : ℕ) : ℝ) := by exact_mod_cast hK_le_2mq
      linarith
    have hS_main_abs : |(xy.1 : ℝ) + ∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)| ≤ 3 := by
      have hrew : (xy.1 : ℝ) + ∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ) =
          (((m * q : ℕ) : ℝ) * (xy.1 : ℝ) + ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ)) /
            ((m * q : ℕ) : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hmq_pos.ne', Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, abs_div, abs_of_pos hmq_pos, div_le_iff₀ hmq_pos, abs_le]
      constructor <;> linarith
    have hv_small : ∀ i : Fin m,
        |(v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤ 1 / Real.sqrt (A : ℝ) + 1 / (8 * ((m * q : ℕ) : ℝ)) := by
      intro i
      have hdiff_J : |(j_sel i : ℝ) - (j_star : ℝ)| ≤ (J : ℝ) := by
        rw [abs_le]
        have h1 : (1 : ℝ) ≤ (j_star : ℝ) := by exact_mod_cast hj_star_le.1
        have h2 : (j_star : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj_star_le.2
        have h3 : (1 : ℝ) ≤ (j_sel i : ℝ) := by exact_mod_cast (hj_sel_le i).1
        have h4 : (j_sel i : ℝ) ≤ (J : ℝ) := by exact_mod_cast (hj_sel_le i).2
        constructor <;> linarith
      have hj_div : |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)| ≤ 1 / Real.sqrt (A : ℝ) := by
        rw [abs_div, abs_of_pos hA_rpos]
        calc |(j_sel i : ℝ) - (j_star : ℝ)| / (A : ℝ)
            ≤ Real.sqrt (A : ℝ) / (A : ℝ) :=
              div_le_div_of_nonneg_right (le_trans hdiff_J hJ_sqrt) hA_rpos.le
          _ = 1 / Real.sqrt (A : ℝ) := by
              rw [div_eq_div_iff hA_rpos.ne' hsqrtA_pos.ne', one_mul, Real.mul_self_sqrt hA_rpos.le]
      have htri := abs_sub_abs_le_abs_sub ((v i : ℝ) / ((m * q : ℕ) : ℝ))
        (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))
      rw [abs_sub_comm] at htri
      linarith [hv_approx i]
    have hsum_vy : |∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)| ≤
        (K : ℝ) / Real.sqrt (A : ℝ) + 1 / 4 := by
      have hK_r : (K : ℝ) ≤ 2 * ((m * q : ℕ) : ℝ) := by exact_mod_cast hK_le_2mq
      have hK8 : (K : ℝ) / (8 * ((m * q : ℕ) : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc |∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)|
          ≤ ∑ i : Fin m, |((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (1 / Real.sqrt (A : ℝ) + 1 / (8 * ((m * q : ℕ) : ℝ))) * (xy.2 i : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (xy.2 i : ℝ) by positivity)]
            exact mul_le_mul_of_nonneg_right (hv_small i) (Nat.cast_nonneg _)
        _ = (1 / Real.sqrt (A : ℝ) + 1 / (8 * ((m * q : ℕ) : ℝ))) * (∑ i : Fin m, (xy.2 i : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / Real.sqrt (A : ℝ) + 1 / (8 * ((m * q : ℕ) : ℝ))) * (K : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Nat.cast_sum]; exact_mod_cast hy_sum_le
        _ = (K : ℝ) / Real.sqrt (A : ℝ) + (K : ℝ) / (8 * ((m * q : ℕ) : ℝ)) := by ring
        _ ≤ (K : ℝ) / Real.sqrt (A : ℝ) + 1 / 4 := by linarith
    have hx_real : |(xy.1 : ℝ)| ≤ (X_max : ℝ) := by
      have htri : |(xy.1 : ℝ)| ≤
          |(xy.1 : ℝ) + ∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)| +
          |∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)| := by
        have h := abs_add_le ((xy.1 : ℝ) + ∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ))
          (-(∑ i : Fin m, ((v i : ℝ) / ((m * q : ℕ) : ℝ)) * (xy.2 i : ℝ)))
        simp only [add_neg_cancel_right, abs_neg] at h
        exact h
      have hceil : (K : ℝ) / Real.sqrt (A : ℝ) ≤ (⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hX_cast : (X_max : ℝ) = 4 + (⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊ : ℝ) := by
        dsimp only [X_max]; push_cast; rfl
      linarith
    have hcast : ((xy.1.natAbs : ℕ) : ℝ) ≤ (X_max : ℝ) := by
      rwa [natCast_natAbs_eq_abs_130]
    exact_mod_cast hcast
  have hn_bound : ∀ xy ∈ slabS m q v, ∀ k : Fin s,
      (n_exp xy k).natAbs ≤ cap_k k := by
    intro xy hxy k
    have hmem := hxy
    simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin] at hmem
    rcases hmem with ⟨⟨_, hy_lt⟩, hslab_lo, hslab_hi⟩
    have hy_sum_le : ∑ i : Fin m, xy.2 i ≤ K := by omega
    have hK_le_2mq : K ≤ 2 * (m * q) := by dsimp only [K]; nlinarith
    have hslab_lo_r : 0 ≤ ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) := by exact_mod_cast hslab_lo
    have hslab_hi_r : ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) ≤ 3 * ((m * q : ℕ) : ℝ) := by
      have h1 : ((m * q : ℕ) : ℤ) * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) ≤
          (K : ℤ) + ((m * q : ℕ) : ℤ) := le_of_lt hslab_hi
      have h1_r : ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
          ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) ≤ (K : ℝ) + ((m * q : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hK_r : (K : ℝ) ≤ 2 * ((m * q : ℕ) : ℝ) := by exact_mod_cast hK_le_2mq
      linarith
    set S_main : ℝ := (xy.1 : ℝ) + ∑ i : Fin m, (xy.2 i : ℝ) * ((v i : ℝ) / ((m * q : ℕ) : ℝ))
    set S_err1 : ℝ := ∑ i : Fin m, (xy.2 i : ℝ) *
      (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ))
    set S_err2 : ℝ := ∑ i : Fin m, (xy.2 i : ℝ) *
      (((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ)))
    have hS_main_abs : |S_main| ≤ 3 := by
      have hrew : S_main =
          (((m * q : ℕ) : ℝ) * (xy.1 : ℝ) + ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ)) /
            ((m * q : ℕ) : ℝ) := by
        dsimp only [S_main]
        rw [add_div, mul_div_cancel_left₀ _ hmq_pos.ne', Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, abs_div, abs_of_pos hmq_pos, div_le_iff₀ hmq_pos, abs_le]
      constructor <;> linarith
    have hS_err1_abs : |S_err1| ≤ 1 := by
      have hK_r : (K : ℝ) ≤ 2 * ((m * q : ℕ) : ℝ) := by exact_mod_cast hK_le_2mq
      calc |S_err1| ≤ ∑ i : Fin m,
              |(xy.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (xy.2 i : ℝ) * (1 / (8 * ((m * q : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (xy.2 i : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (K : ℝ) * (1 / (8 * ((m * q : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Nat.cast_sum]; exact_mod_cast hy_sum_le
        _ ≤ (2 * ((m * q : ℕ) : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hK_r (by positivity)
        _ ≤ 1 := by
            have hsimp : (2 * ((m * q : ℕ) : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) = 1 / 4 := by
              field_simp [hmq_pos.ne']; ring
            linarith
    have hS_err2_abs : |S_err2| ≤ ((K / m + 1 : ℕ) : ℝ) := by
      have hKm_ge : (K : ℝ) / (m : ℝ) ≤ ((K / m + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hm_pos]
        have hnat : K ≤ (K / m + 1) * m := by
          have hdiv := Nat.div_add_mod K m
          have hmod : K % m < m := Nat.mod_lt K (by omega)
          nlinarith
        exact_mod_cast hnat
      calc |S_err2| ≤ ∑ i : Fin m,
              |(xy.2 i : ℝ) * (((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
                ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (xy.2 i : ℝ) * (1 / (m : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hbox_close i k) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (xy.2 i : ℝ)) * (1 / (m : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (K : ℝ) / (m : ℝ) := by
            rw [mul_one_div]
            refine div_le_div_of_nonneg_right ?_ hm_pos.le
            rw [← Nat.cast_sum]; exact_mod_cast hy_sum_le
        _ ≤ ((K / m + 1 : ℕ) : ℝ) := hKm_ge
    have hn_decomp : (n_exp xy k : ℝ) = S_main * (e_vec k : ℝ) + S_err1 * (e_vec k : ℝ) + S_err2 := by
      dsimp only [n_exp, g_vec, S_main, S_err1, S_err2]
      push_cast
      rw [add_mul, Finset.sum_mul, Finset.sum_mul, add_assoc, add_assoc,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have habs_n : |(n_exp xy k : ℝ)| ≤ ((cap_k k : ℕ) : ℝ) := by
      have he_abs : |(e_vec k : ℝ)| = ((e_vec k).natAbs : ℝ) :=
        (natCast_natAbs_eq_abs_130 (e_vec k)).symm
      have h1 : |S_main * (e_vec k : ℝ)| ≤ 3 * |(e_vec k : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hS_main_abs (abs_nonneg _)
      have h2 : |S_err1 * (e_vec k : ℝ)| ≤ 1 * |(e_vec k : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hS_err1_abs (abs_nonneg _)
      have htri : |(n_exp xy k : ℝ)| ≤
          |S_main * (e_vec k : ℝ)| + |S_err1 * (e_vec k : ℝ)| + |S_err2| := by
        rw [hn_decomp]
        have ha1 := abs_add_le (S_main * (e_vec k : ℝ) + S_err1 * (e_vec k : ℝ)) S_err2
        have ha2 := abs_add_le (S_main * (e_vec k : ℝ)) (S_err1 * (e_vec k : ℝ))
        linarith only [ha1, ha2]
      have hcap_r : ((cap_k k : ℕ) : ℝ) = 4 * |(e_vec k : ℝ)| + ((K / m + 1 : ℕ) : ℝ) := by
        dsimp only [cap_k]; push_cast; rw [he_abs]
      rw [hcap_r]
      linarith only [htri, h1, h2, hS_err2_abs]
    have hcast_abs : (((n_exp xy k).natAbs : ℕ) : ℝ) ≤ ((cap_k k : ℕ) : ℝ) := by
      rwa [natCast_natAbs_eq_abs_130]
    exact_mod_cast hcast_abs
  refine ⟨b_val, γ_num, hγ_ne, hB_ge1, hlogB, ?_, ?_⟩
  · intro xy hxy
    rcases slabS_coord_bounds hxy with ⟨hxK_nn, _, _⟩
    have hx_le := hx_abs_le xy hxy
    have ha_qne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_qne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase : ((a_sf : ℚ) / (b_sf : ℚ)) * ∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)) = (a : ℚ) / (b : ℚ) := by
      calc ((a_sf : ℚ) / (b_sf : ℚ)) * ∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))
          = -(-((a_sf : ℚ) / (b_sf : ℚ)) * ∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))) := by ring
        _ = -(-(a : ℚ) / (b : ℚ)) := by rw [← hz_rat]
        _ = (a : ℚ) / (b : ℚ) := by ring
    have hz_pow : (-(a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ)).toNat =
        (-1 : ℚ) ^ K * (-1 : ℚ) ^ xy.1.natAbs * (((a ^ K : ℕ) : ℚ) / ((b : ℚ) ^ K)) *
          ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1)) *
          ∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k)) := by
      have htoNat : (((xy.1 + (K : ℤ)).toNat : ℕ) : ℤ) = xy.1 + (K : ℤ) :=
        Int.toNat_of_nonneg hxK_nn
      have h1 : (-(a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ)).toNat =
          (-1 : ℚ) ^ K * (-1 : ℚ) ^ xy.1.natAbs * (((a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ))) := by
        rw [show -(a : ℚ) / (b : ℚ) = (-1 : ℚ) * ((a : ℚ) / (b : ℚ)) by ring, mul_pow,
            neg_one_pow_add_toNat_130 hxK_nn, ← zpow_natCast ((a : ℚ) / (b : ℚ)), htoNat]
      have hab_div_ne : (a : ℚ) / (b : ℚ) ≠ 0 := div_ne_zero ha_qne hb_qne
      have h2 : ((a : ℚ) / (b : ℚ)) ^ (xy.1 + (K : ℤ)) =
          (((a ^ K : ℕ) : ℚ) / ((b : ℚ) ^ K)) * (((a : ℚ) / (b : ℚ)) ^ xy.1) := by
        rw [zpow_add₀ hab_div_ne, zpow_natCast, div_pow, Nat.cast_pow, mul_comm]
      have h3 : ((a : ℚ) / (b : ℚ)) ^ xy.1 =
          ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1)) * ∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k)) := by
        rw [← hbase, mul_zpow, div_zpow, div_eq_mul_inv, ← m_zpow_neg, ← Finset.prod_zpow]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← m_zpow_mul, mul_comm]
      rw [h1, h2, h3]; ring
    have hw_pow : (∏ i : Fin m, (w i) ^ (xy.2 i)) =
        ∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k)) := by
      have hstep1 : ∀ i : Fin m, (w i) ^ (xy.2 i) =
          ∏ k : Fin s, ((α k : ℚ) ^ ((xy.2 i : ℤ) * g_vec i k)) := by
        intro i
        dsimp only [w]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, ← m_zpow_mul, mul_comm]
      simp_rw [hstep1]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ =>
        finset_prod_zpow_eq_zpow_sum_130 Finset.univ (hα_qne k) _
    have hsf_comb : ((a_sf * b_sf) ^ X_max : ℚ) * ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1)) =
        (a_sf : ℚ) ^ ((X_max : ℤ) + xy.1).toNat * (b_sf : ℚ) ^ ((X_max : ℤ) - xy.1).toNat := by
      have hx_add_nn : 0 ≤ (X_max : ℤ) + xy.1 := by omega
      have hx_sub_nn : 0 ≤ (X_max : ℤ) - xy.1 := by omega
      rw [mul_pow, ← zpow_natCast (a_sf : ℚ) X_max, ← zpow_natCast (b_sf : ℚ) X_max,
          ← zpow_natCast (a_sf : ℚ), ← zpow_natCast (b_sf : ℚ),
          Int.toNat_of_nonneg hx_add_nn, Int.toNat_of_nonneg hx_sub_nn]
      calc (a_sf : ℚ) ^ (X_max : ℤ) * (b_sf : ℚ) ^ (X_max : ℤ) * ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1))
          = ((a_sf : ℚ) ^ (X_max : ℤ) * (a_sf : ℚ) ^ xy.1) *
              ((b_sf : ℚ) ^ (X_max : ℤ) * (b_sf : ℚ) ^ (-xy.1)) := by ring
        _ = (a_sf : ℚ) ^ ((X_max : ℤ) + xy.1) * (b_sf : ℚ) ^ ((X_max : ℤ) + (-xy.1)) := by
            rw [← zpow_add₀ hasf_qne, ← zpow_add₀ hbsf_qne]
        _ = (a_sf : ℚ) ^ ((X_max : ℤ) + xy.1) * (b_sf : ℚ) ^ ((X_max : ℤ) - xy.1) := by
            rw [sub_eq_add_neg]
    have hM_comb : (M_sq : ℚ) *
          (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
          (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k))) =
        ∏ k : Fin s, ((α k : ℚ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat) := by
      dsimp only [M_sq]
      push_cast
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hcap_nn : 0 ≤ (cap_k k : ℤ) + n_exp xy k := by
        have := hn_bound xy hxy k; omega
      rw [← zpow_natCast ((α k : ℚ)) (cap_k k), ← zpow_add₀ (hα_qne k), ← zpow_add₀ (hα_qne k),
          ← zpow_natCast]
      congr 1
      have htoNat : ((((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℤ) = (cap_k k : ℤ) + n_exp xy k :=
        Int.toNat_of_nonneg hcap_nn
      rw [htoNat]; dsimp only [n_exp]; ring
    have hsign_K : ((-1 : ℚ) ^ K) * ((-1 : ℚ) ^ K) = 1 := by
      rw [← mul_pow]; norm_num
    dsimp only [b_val, γ_num, M_den]
    push_cast
    rw [hz_pow, hw_pow]
    calc (-1 : ℚ) ^ xy.1.natAbs * (a_sf : ℚ) ^ ((X_max : ℤ) + xy.1).toNat *
            (b_sf : ℚ) ^ ((X_max : ℤ) - xy.1).toNat *
            ∏ k : Fin s, ((α k : ℚ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat)
        = (-1 : ℚ) ^ xy.1.natAbs *
            (((a_sf * b_sf) ^ X_max : ℚ) * ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1))) *
            ((M_sq : ℚ) *
              (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
              (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k)))) := by
          rw [hsf_comb, hM_comb]; ring
      _ = ((-1 : ℚ) ^ K * (-1 : ℚ) ^ K) * (-1 : ℚ) ^ xy.1.natAbs *
            ((M_sq : ℚ) * ((a_sf : ℚ) * (b_sf : ℚ)) ^ X_max) *
            (((b : ℚ) ^ K * ((a : ℚ) ^ K)) / ((a : ℚ) ^ K * (b : ℚ) ^ K)) *
            ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1)) *
            (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
            (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k))) := by
          have hab_one : ((b : ℚ) ^ K * (a : ℚ) ^ K) / ((a : ℚ) ^ K * (b : ℚ) ^ K) = 1 := by
            rw [mul_comm ((b : ℚ) ^ K)]
            exact div_self (mul_ne_zero (pow_ne_zero K ha_qne) (pow_ne_zero K hb_qne))
          rw [hsign_K, hab_one]; ring
      _ = (-1 : ℚ) ^ K * ((M_sq : ℚ) * ((a_sf : ℚ) * (b_sf : ℚ)) ^ X_max) * (b : ℚ) ^ K / (a : ℚ) ^ K *
            ((-1 : ℚ) ^ K * (-1 : ℚ) ^ xy.1.natAbs * (((a ^ K : ℕ) : ℚ) / (b : ℚ) ^ K) *
              ((a_sf : ℚ) ^ xy.1 * (b_sf : ℚ) ^ (-xy.1)) *
              ∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
            ∏ k : Fin s, ((α k : ℚ) ^ ∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k) := by
          push_cast; field_simp [pow_ne_zero K ha_qne, pow_ne_zero K hb_qne]
  · intro xy hxy
    have hx_le := hx_abs_le xy hxy
    have hsf_nat_le : a_sf ^ ((X_max : ℤ) + xy.1).toNat * b_sf ^ ((X_max : ℤ) - xy.1).toNat ≤
        (rad130 (a * b * c)) ^ (2 * X_max) := by
      have he1 : ((X_max : ℤ) + xy.1).toNat ≤ 2 * X_max := by omega
      have he2 : ((X_max : ℤ) - xy.1).toNat ≤ 2 * X_max := by omega
      calc a_sf ^ ((X_max : ℤ) + xy.1).toNat * b_sf ^ ((X_max : ℤ) - xy.1).toNat
          ≤ a_sf ^ (2 * X_max) * b_sf ^ (2 * X_max) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right ha_sf_pos he1) (Nat.pow_le_pow_right hb_sf_pos he2)
        _ = (a_sf * b_sf) ^ (2 * X_max) := (Nat.mul_pow a_sf b_sf (2 * X_max)).symm
        _ ≤ (rad130 (a * b * c)) ^ (2 * X_max) := Nat.pow_le_pow_left hab_sf_le (2 * X_max)
    have hprod_nat_le : (∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat) ≤
        c ^ 16 * (sqfullRad130 (a * b * c)) ^ (2 * (K / m + 1)) := by
      calc ∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat
          ≤ ∏ k : Fin s, (α k) ^ (8 * (e_vec k).natAbs + 2 * (K / m + 1)) := by
            refine Finset.prod_le_prod fun k _ =>
              Nat.pow_le_pow_right (hα_prime k).pos ?_
            have := hn_bound xy hxy k
            dsimp only [cap_k] at *; omega
        _ = (∏ k : Fin s, (α k) ^ (8 * (e_vec k).natAbs)) *
              (∏ k : Fin s, (α k) ^ (2 * (K / m + 1))) := by
            simp_rw [Nat.pow_add]
            exact Finset.prod_mul_distrib
        _ = (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ^ 8 *
              (∏ k : Fin s, α k) ^ (2 * (K / m + 1)) := by
            have h1 : (∏ k : Fin s, (α k) ^ (8 * (e_vec k).natAbs)) =
                (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ^ 8 := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
            rw [h1, Finset.prod_pow]
        _ ≤ c ^ 16 * (sqfullRad130 (a * b * c)) ^ (2 * (K / m + 1)) := by
            have hab_le_c2 : a * b ≤ c ^ 2 := by nlinarith [habc]
            have h1 : (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ^ 8 ≤ c ^ 16 := by
              calc (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ^ 8
                  ≤ (a * b) ^ 8 := Nat.pow_le_pow_left hprod_ab_le 8
                _ ≤ (c ^ 2) ^ 8 := Nat.pow_le_pow_left hab_le_c2 8
                _ = c ^ 16 := by ring
            exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left hprod_sq _)
    have habs_eq : |(b_val xy : ℝ)| =
        ((a_sf ^ ((X_max : ℤ) + xy.1).toNat * b_sf ^ ((X_max : ℤ) - xy.1).toNat : ℕ) : ℝ) *
        ((∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℝ) := by
      dsimp only [b_val]
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
    rw [habs_eq]
    have hsf_exp : ((rad130 (a * b * c) : ℝ) ^ (2 * X_max)) ≤ Real.exp (2 * (X_max : ℝ) * L_R) := by
      have hr_pos : (0 : ℝ) < (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
      have hr_le : (rad130 (a * b * c) : ℝ) ≤ Real.exp L_R := by
        rw [← Real.exp_log hr_pos]; exact Real.exp_le_exp.mpr hLR_rad
      calc (rad130 (a * b * c) : ℝ) ^ (2 * X_max)
          ≤ (Real.exp L_R) ^ (2 * X_max) := pow_le_pow_left₀ hr_pos.le hr_le _
        _ = Real.exp (((2 * X_max : ℕ) : ℝ) * L_R) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (2 * (X_max : ℝ) * L_R) := by push_cast; ring
    have hsq_exp : ((sqfullRad130 (a * b * c) : ℝ) ^ (2 * (K / m + 1))) ≤
        Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) := by
      have hs_pos : (0 : ℝ) < (sqfullRad130 (a * b * c) : ℝ) := by exact_mod_cast sqfullRad130_pos _
      have hs_le : (sqfullRad130 (a * b * c) : ℝ) ≤ Real.exp W := by
        rw [← Real.exp_log hs_pos]; exact Real.exp_le_exp.mpr hW_sq
      calc (sqfullRad130 (a * b * c) : ℝ) ^ (2 * (K / m + 1))
          ≤ (Real.exp W) ^ (2 * (K / m + 1)) := pow_le_pow_left₀ hs_pos.le hs_le _
        _ = Real.exp (((2 * (K / m + 1) : ℕ) : ℝ) * W) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) := by push_cast; ring
    have h1 : ((a_sf ^ ((X_max : ℤ) + xy.1).toNat * b_sf ^ ((X_max : ℤ) - xy.1).toNat : ℕ) : ℝ) ≤
        Real.exp (2 * (X_max : ℝ) * L_R) :=
      le_trans (by exact_mod_cast hsf_nat_le) hsf_exp
    have h2 : ((∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℝ) ≤
        (c : ℝ) ^ 16 * Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) :=
      le_trans (by exact_mod_cast hprod_nat_le) (mul_le_mul_of_nonneg_left hsq_exp (by positivity))
    dsimp only [B_max]
    calc ((a_sf ^ ((X_max : ℤ) + xy.1).toNat * b_sf ^ ((X_max : ℤ) - xy.1).toNat : ℕ) : ℝ) *
          ((∏ k : Fin s, (α k) ^ ((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℝ)
        ≤ Real.exp (2 * (X_max : ℝ) * L_R) *
          ((c : ℝ) ^ 16 * Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (c : ℝ) ^ 16 * (Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W) * Real.exp (2 * (X_max : ℝ) * L_R)) := by ring
      _ = (c : ℝ) ^ 16 * Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W + 2 * (X_max : ℝ) * L_R) := by
          rw [← Real.exp_add]

/-! ### Sub-part 4F: Scale estimates and final squarefull-radical single-log3 bound -/

lemma w_growth_estimates_130 {W : ℝ} {m : ℕ}
    (hW : Real.exp 40000 ≤ W) (hm_eq : m = ⌊Real.log W / 2⌋₊) :
    0 < W ∧ 100 ≤ W ∧ 40000 ≤ Real.log W ∧ 10 ≤ Real.log (Real.log W) ∧
    20000 ≤ m ∧ (m : ℝ) ≤ Real.log W / 2 ∧ Real.log W / 3 ≤ (m : ℝ) ∧
    12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ W / (m : ℝ) ∧
    4096 * (m : ℝ) ^ 2 ≤ W ∧
    64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 ≤ W ^ 2 := by
  have hW_100 : 100 ≤ W := by linarith [Real.add_one_le_exp 40000]
  have hW_pos : 0 < W := by linarith
  have hlogW : 40000 ≤ Real.log W := by
    have h1 := Real.log_le_log (Real.exp_pos 40000) hW
    rwa [Real.log_exp] at h1
  have hlog2W : 10 ≤ Real.log (Real.log W) := by
    have he10 : Real.exp 10 ≤ 40000 := by
      have h27 : Real.exp 1 ≤ 2.8 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h10' : Real.exp 10 ≤ (2.8 : ℝ) ^ (10 : ℕ) := by
        calc Real.exp 10 = Real.exp ((10 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ (10 : ℕ) := Real.exp_nat_mul 1 10
          _ ≤ (2.8 : ℝ) ^ (10 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le h27 10
      linarith [show (2.8 : ℝ) ^ (10 : ℕ) ≤ 40000 by norm_num]
    have h1 := Real.log_le_log (Real.exp_pos 10) (le_trans he10 hlogW)
    rwa [Real.log_exp] at h1
  have hm_20000 : 20000 ≤ m := by
    rw [hm_eq]; exact Nat.le_floor (by norm_num; linarith)
  have hm_hi : (m : ℝ) ≤ Real.log W / 2 := by
    rw [hm_eq]; exact Nat.floor_le (by linarith)
  have hm_lo : Real.log W / 3 ≤ (m : ℝ) := by
    have hlt : Real.log W / 2 < (m : ℝ) + 1 := by
      rw [hm_eq]; exact Nat.lt_floor_add_one _
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let w1 := Real.sqrt W
  let w2 := Real.sqrt w1
  let u := Real.sqrt w2
  have hw1_pos : 0 < w1 := Real.sqrt_pos.mpr hW_pos
  have hw2_pos : 0 < w2 := Real.sqrt_pos.mpr hw1_pos
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hw2_pos
  have hu4 : u ^ 4 = w1 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = w1 := by rw [Real.sq_sqrt hw2_pos.le, Real.sq_sqrt hw1_pos.le]
  have hu8 : u ^ 8 = W := by
    calc u ^ 8 = (u ^ 4) ^ 2 := by ring
      _ = W := by rw [hu4, Real.sq_sqrt hW_pos.le]
  have hlog_u : Real.log u = Real.log W / 8 := by
    dsimp only [u, w2, w1]
    rw [Real.log_sqrt hw2_pos.le, Real.log_sqrt hw1_pos.le, Real.log_sqrt hW_pos.le]
    ring
  have hu_ge : 5000 ≤ u := by
    have h1 : 5000 ≤ Real.log u := by linarith
    have h2 : Real.exp 5000 ≤ u := by
      rw [← Real.exp_log hu_pos]; exact Real.exp_le_exp.mpr h1
    linarith [Real.add_one_le_exp 5000]
  have hlogW_le_4u : Real.log W ≤ 4 * u := by
    have h1 := log_le_half_self_130 hu_pos
    linarith
  have hm_le_2u : (m : ℝ) ≤ 2 * u := by linarith
  have h2m_bd : 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ W / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2m_le_w1 : (2 : ℝ) ^ m ≤ w1 := by
      calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
        _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (Real.log W / 2) := Real.exp_le_exp.mpr hm_hi
        _ = w1 := by rw [← Real.log_sqrt hW_pos.le, Real.exp_log hw1_pos]
    have hcoeff_le_w1 : 12 * ((m : ℝ) + 2) * (m : ℝ) ≤ w1 := by
      have hm_2 : (m : ℝ) + 2 ≤ 3 * u := by linarith
      have hprod : 12 * ((m : ℝ) + 2) * (m : ℝ) ≤ 72 * u ^ 2 := by nlinarith
      have h72 : 72 * u ^ 2 ≤ u ^ 4 := by
        have h1 : 72 ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      linarith [hu4]
    have hw1_sq : w1 * w1 = W := Real.mul_self_sqrt hW_pos.le
    calc 12 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (m : ℝ)
        = (12 * ((m : ℝ) + 2) * (m : ℝ)) * (2 : ℝ) ^ m := by ring
      _ ≤ w1 * w1 := mul_le_mul hcoeff_le_w1 h2m_le_w1 (by positivity) hw1_pos.le
      _ = W := hw1_sq
  have h4096_bd : 4096 * (m : ℝ) ^ 2 ≤ W := by
    have hm2 : (m : ℝ) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
    have h1 : 4096 * (m : ℝ) ^ 2 ≤ 16384 * u ^ 2 := by linarith
    have h2 : 16384 * u ^ 2 ≤ u ^ 4 := by
      have : 16384 ≤ u ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    have hw1_le_W : w1 ≤ W := by
      have hw1_sq : w1 * w1 = W := Real.mul_self_sqrt hW_pos.le
      have hw1_ge1 : 1 ≤ w1 := by nlinarith [hu4, hu_ge]
      nlinarith
    linarith [hu4]
  have h64M_bd : 64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 ≤ W ^ 2 := by
    have hrew : 64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 = 64 * (2048 * (m : ℝ) ^ 2) ^ 2 := by
      push_cast; ring
    rw [hrew]
    have hM_le_u4 : 2048 * (m : ℝ) ^ 2 ≤ u ^ 4 := by
      have hm2 : (m : ℝ) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
      have h1 : 8192 * u ^ 2 ≤ u ^ 4 := by
        have : 8192 ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      linarith
    have hsq_le_W : (2048 * (m : ℝ) ^ 2) ^ 2 ≤ W := by
      calc (2048 * (m : ℝ) ^ 2) ^ 2 ≤ (u ^ 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hM_le_u4 2
        _ = W := by rw [← hu8]; ring
    nlinarith [hW_100]
  exact ⟨hW_pos, hW_100, hlogW, hlog2W, hm_20000, hm_hi, hm_lo, h2m_bd, h4096_bd, h64M_bd⟩

lemma d_and_X_scale_130 {W H : ℝ} {d X : ℕ}
    (hW_100 : 100 ≤ W) (hlogW : 40000 ≤ Real.log W) (hlog2W : 10 ≤ Real.log (Real.log W))
    (hH_gt : Real.exp (40000 * (W * Real.log (Real.log W) / Real.log W)) < H)
    (hd_eq : d = ⌊H / (3 * W)⌋₊) (hX_eq : X = d / 2) :
    10 ≤ H ∧ 10 ^ 8 ≤ d ∧ 10 ^ 6 ≤ X ∧
    3 * (d : ℝ) * W ≤ H ∧ H ≤ 3 * ((d : ℝ) + 1) * W ∧
    H / (12 * W) ≤ (X : ℝ) ∧ (X : ℝ) ≤ H ∧
    36000 * (W * Real.log (Real.log W) / Real.log W) ≤ Real.log (H / (2 * W)) ∧
    Real.log H ≤ 2 * Real.log (H / (2 * W)) := by
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := by linarith
  have hH_pos : 0 < H := lt_trans (Real.exp_pos _) hH_gt
  set S_sc : ℝ := W * Real.log (Real.log W) / Real.log W
  have hW_div_logW : Real.log W ≤ W / Real.log W := by
    have hs := log_le_sqrt_self_130 hW_pos
    rw [le_div_iff₀ hlogW_pos]
    have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
    nlinarith [Real.sqrt_nonneg W]
  have hS_ge_10logW : 10 * Real.log W ≤ S_sc := by
    dsimp only [S_sc]
    have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlogW_pos]
      nlinarith only [hW_pos, hlog2W]
    nlinarith only [h1, hW_div_logW]
  have hlogH_gt : 40000 * S_sc < Real.log H := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hH_gt
    rwa [Real.log_exp] at h1
  have hlog3W_ub : Real.log (3 * W) ≤ S_sc := by
    rw [Real.log_mul (by norm_num) hW_pos.ne']
    have hlog3_lt2 : Real.log 3 < 2 := by
      have h1 := log_le_half_self_130 (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  have hlog2W_ub : Real.log (2 * W) ≤ S_sc := by
    have h1 : Real.log (2 * W) ≤ Real.log (3 * W) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hH2W_pos : 0 < H / (2 * W) := div_pos hH_pos (by positivity)
  have hH3W_pos : 0 < H / (3 * W) := div_pos hH_pos (by positivity)
  have hlog_div_eq : Real.log (H / (2 * W)) = Real.log H - Real.log (2 * W) :=
    Real.log_div hH_pos.ne' (by positivity)
  have hlog_div3_eq : Real.log (H / (3 * W)) = Real.log H - Real.log (3 * W) :=
    Real.log_div hH_pos.ne' (by positivity)
  have hlog_div_ge : 36000 * S_sc ≤ Real.log (H / (2 * W)) := by linarith
  have hlogH_le_2 : Real.log H ≤ 2 * Real.log (H / (2 * W)) := by linarith
  have hH3W_big : (2 : ℝ) * 10 ^ 8 ≤ H / (3 * W) := by
    have hlog_35 : 35 ≤ Real.log (H / (3 * W)) := by linarith
    have hexp35 : Real.exp 35 ≤ H / (3 * W) := by
      rw [← Real.exp_log hH3W_pos]; exact Real.exp_le_exp.mpr hlog_35
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2_35 : (2 : ℝ) ^ (35 : ℕ) ≤ Real.exp 35 := by
      calc (2 : ℝ) ^ (35 : ℕ) ≤ (Real.exp 1) ^ (35 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 35
        _ = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (2 : ℝ) * 10 ^ 8 ≤ (2 : ℝ) ^ (35 : ℕ) by norm_num]
  have hH_ge10 : 10 ≤ H := by
    have hmul := (le_div_iff₀ (show (0 : ℝ) < 3 * W by positivity)).mp hH3W_big
    nlinarith only [hmul, hW_100]
  have hd_ge : 10 ^ 8 ≤ d := by
    rw [hd_eq]; exact Nat.le_floor (by linarith)
  have hX_ge : 10 ^ 6 ≤ X := by omega
  have hd_lo : 3 * (d : ℝ) * W ≤ H := by
    have h1 : (d : ℝ) ≤ H / (3 * W) := by rw [hd_eq]; exact Nat.floor_le hH3W_pos.le
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 3 * W by positivity)).mp h1
    linarith
  have hd_hi : H ≤ 3 * ((d : ℝ) + 1) * W := by
    have h1 : H / (3 * W) < (d : ℝ) + 1 := by rw [hd_eq]; exact Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ (show (0 : ℝ) < 3 * W by positivity)).mp h1
    linarith
  have hX_lo : H / (12 * W) ≤ (X : ℝ) := by
    have h2X : d ≤ 2 * X + 1 := by omega
    have h2X_r : (d : ℝ) ≤ 2 * (X : ℝ) + 1 := by exact_mod_cast h2X
    have hd_r : (10 ^ 8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hX_hi : (X : ℝ) ≤ H := by
    have hXd : (X : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : X ≤ d)
    nlinarith
  exact ⟨hH_ge10, hd_ge, hX_ge, hd_lo, hd_hi, hX_lo, hX_hi, hlog_div_ge, hlogH_le_2⟩

lemma pigeonhole_and_fejer_bounds_130 {W H G : ℝ} {m X Q₀ A s M_ρ J : ℕ}
    (hW_100 : 100 ≤ W) (hlogW : 40000 ≤ Real.log W) (hlog2W : 10 ≤ Real.log (Real.log W))
    (hm_20000 : 20000 ≤ m) (hm_hi : (m : ℝ) ≤ Real.log W / 2) (hm_lo : Real.log W / 3 ≤ (m : ℝ))
    (h4096_bd : 4096 * (m : ℝ) ^ 2 ≤ W)
    (h64M_bd : 64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 ≤ W ^ 2)
    (hX_ge : 10 ^ 6 ≤ X) (hX_lo : H / (12 * W) ≤ (X : ℝ)) (hX_hi : (X : ℝ) ≤ H)
    (hlog_div_ge : 36000 * (W * Real.log (Real.log W) / Real.log W) ≤ Real.log (H / (2 * W)))
    (hlogH_le_2 : Real.log H ≤ 2 * Real.log (H / (2 * W)))
    (hH_pos : 10 ≤ H) (hQ0_pos : 1 ≤ Q₀) (hQ0_lo : W ≤ Real.log (Q₀ : ℝ))
    (hA_pos : 1 ≤ A) (hA_lo : H / (2 * W) ≤ (A : ℝ)) (hA_hi : (A : ℝ) ≤ 3 * H)
    (hs_ub : (s : ℝ) ≤ 4 * W / Real.log W)
    (hG_eq : G = min (Real.log (A : ℝ) / 4) (Real.log (Q₀ : ℝ) / 2))
    (hMρ_eq : M_ρ = ⌊(Q₀ : ℝ) * Real.exp (-G)⌋₊)
    (hJ_eq : J = ⌊Real.sqrt (A : ℝ) / (2 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ))⌋₊) :
    6000 * (W / (m : ℝ)) ≤ G ∧
    1 ≤ M_ρ ∧ M_ρ < Q₀ ∧ (M_ρ : ℝ) ≤ (Q₀ : ℝ) * Real.exp (-G) ∧
    1 ≤ J ∧ (J : ℝ) ≤ Real.sqrt (A : ℝ) ∧
    2 * (32 * (8 * m) ^ 2) * J < A ∧ 16 * m * J ≤ A ∧
    (∀ N : ℕ, 1 ≤ N → N ≤ J →
      (J : ℝ) * (M_ρ : ℝ) ≤ (Q₀ : ℝ) * ((m : ℝ) ^ s) * (N : ℝ) →
      64 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ) ^ 2 *
        ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) <
        (N : ℝ) * (X : ℝ)) := by
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hQ0_rpos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
  set S_sc : ℝ := W * Real.log (Real.log W) / Real.log W
  set E : ℝ := W / (m : ℝ)
  have hW_div_logW : Real.log W ≤ W / Real.log W := by
    have hs := log_le_sqrt_self_130 hW_pos
    rw [le_div_iff₀ hlogW_pos]
    have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
    nlinarith [Real.sqrt_nonneg W]
  have hS_ge_10logW : 10 * Real.log W ≤ S_sc := by
    dsimp only [S_sc]
    have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlogW_pos]
      nlinarith only [hW_pos, hlog2W]
    nlinarith only [h1, hW_div_logW]
  have hE_le : E ≤ 3 * (W / Real.log W) := by
    dsimp only [E]
    rw [div_le_iff₀ hm_pos]
    have h1 : 3 * (W / Real.log W) * (Real.log W / 3) = W := by field_simp [hlogW_pos.ne']
    have h2 : 3 * (W / Real.log W) * (Real.log W / 3) ≤ 3 * (W / Real.log W) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_lo (by positivity)
    linarith only [h1, h2]
  have h3E_le_S : 3 * E ≤ S_sc := by
    dsimp only [S_sc]
    have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlogW_pos]
      nlinarith only [hW_pos, hlog2W]
    linarith only [hE_le, h1, hW_pos, hlogW_pos, hW_div_logW]
  have hlogA_ge_div : Real.log (H / (2 * W)) ≤ Real.log (A : ℝ) :=
    Real.log_le_log (div_pos (by linarith) (by positivity)) hA_lo
  have hlogA_ge_S : 36000 * S_sc ≤ Real.log (A : ℝ) := le_trans hlog_div_ge hlogA_ge_div
  have hlogH_le_2logA : Real.log H ≤ 2 * Real.log (A : ℝ) := by linarith
  have hG_ge : 6000 * E ≤ G := by
    have hE_nn : 0 ≤ E := by positivity
    rw [hG_eq, le_min_iff]
    constructor
    · linarith only [h3E_le_S, hlogA_ge_S, hE_nn]
    · have hm_20000_r : (20000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_20000
      have hmE : (m : ℝ) * E = W := mul_div_cancel₀ W hm_pos.ne'
      nlinarith only [hm_20000_r, hmE, hE_nn, hQ0_lo]
  have hG_pos : 0 < G := by
    have hE_pos : 0 < E := by positivity
    linarith only [hE_pos, hG_ge]
  have hQ0_exp_ge : 4 ≤ (Q₀ : ℝ) * Real.exp (-G) := by
    have hG_le_Q : G ≤ Real.log (Q₀ : ℝ) / 2 := by rw [hG_eq]; exact min_le_right _ _
    have h1 : Real.exp (W / 2) ≤ (Q₀ : ℝ) * Real.exp (-G) := by
      rw [← Real.exp_log hQ0_rpos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hG_le_Q, hQ0_lo])
    linarith [Real.add_one_le_exp (W / 2)]
  have hMρ_pos : 1 ≤ M_ρ := by
    rw [hMρ_eq]; exact Nat.le_floor (by norm_num; linarith only [hQ0_exp_ge])
  have hMρ_ub : (M_ρ : ℝ) ≤ (Q₀ : ℝ) * Real.exp (-G) := by
    rw [hMρ_eq]; exact Nat.floor_le (by positivity)
  have hMρ_lb : (Q₀ : ℝ) * Real.exp (-G) / 2 ≤ (M_ρ : ℝ) := by
    have hlt : (Q₀ : ℝ) * Real.exp (-G) < (M_ρ : ℝ) + 1 := by
      rw [hMρ_eq]; exact Nat.lt_floor_add_one _
    linarith
  have hMρ_lt : M_ρ < Q₀ := by
    have hexp_lt1 : Real.exp (-G) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlt_r : (M_ρ : ℝ) < (Q₀ : ℝ) :=
      lt_of_le_of_lt hMρ_ub (mul_lt_of_lt_one_right hQ0_rpos hexp_lt1)
    exact_mod_cast hlt_r
  let a1 := Real.sqrt (A : ℝ)
  let a2 := Real.sqrt a1
  let a3 := Real.sqrt a2
  let a4 := Real.sqrt a3
  let a5 := Real.sqrt a4
  let v := Real.sqrt a5
  have ha1_pos : 0 < a1 := Real.sqrt_pos.mpr hA_rpos
  have ha2_pos : 0 < a2 := Real.sqrt_pos.mpr ha1_pos
  have ha3_pos : 0 < a3 := Real.sqrt_pos.mpr ha2_pos
  have ha4_pos : 0 < a4 := Real.sqrt_pos.mpr ha3_pos
  have ha5_pos : 0 < a5 := Real.sqrt_pos.mpr ha4_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr ha5_pos
  have hv16 : v ^ 16 = a2 := by
    calc v ^ 16 = ((((v ^ 2) ^ 2) ^ 2) ^ 2) := by ring
      _ = a2 := by
        rw [Real.sq_sqrt ha5_pos.le, Real.sq_sqrt ha4_pos.le,
            Real.sq_sqrt ha3_pos.le, Real.sq_sqrt ha2_pos.le]
  have hv32 : v ^ 32 = a1 := by
    calc v ^ 32 = (v ^ 16) ^ 2 := by ring
      _ = a1 := by rw [hv16, Real.sq_sqrt ha1_pos.le]
  have hlog_v : Real.log v = Real.log (A : ℝ) / 64 := by
    dsimp only [v, a5, a4, a3, a2, a1]
    rw [Real.log_sqrt ha5_pos.le, Real.log_sqrt ha4_pos.le, Real.log_sqrt ha3_pos.le,
        Real.log_sqrt ha2_pos.le, Real.log_sqrt ha1_pos.le, Real.log_sqrt hA_rpos.le]
    ring
  have hlog_v_ge : 5000 * Real.log W ≤ Real.log v := by linarith
  have hv_ge : 1000 ≤ v := by
    have h1 : 1000 ≤ Real.log v := by linarith
    have h2 : Real.exp 1000 ≤ v := by
      rw [← Real.exp_log hv_pos]; exact Real.exp_le_exp.mpr h1
    linarith [Real.add_one_le_exp 1000]
  have hW4_le_v : W ^ 4 ≤ v := by
    have h1 : Real.log (W ^ 4) ≤ Real.log v := by rw [Real.log_pow]; push_cast; linarith
    rw [← Real.exp_log (pow_pos hW_pos 4), ← Real.exp_log hv_pos]
    exact Real.exp_le_exp.mpr h1
  have hW_le_v : W ≤ v :=
    le_trans (le_self_pow₀ (by linarith only [hW_100] : 1 ≤ W) (by omega : 4 ≠ 0)) hW4_le_v
  have hlogA_le_32v : Real.log (A : ℝ) ≤ 32 * v := by
    have h1 := log_le_half_self_130 hv_pos
    linarith only [h1, hlog_v]
  set M_f : ℕ := 32 * (8 * m) ^ 2
  have h2Mf_le_W : 2 * (M_f : ℝ) ≤ W := by
    have hMf_eq : 2 * (M_f : ℝ) = 4096 * (m : ℝ) ^ 2 := by dsimp only [M_f]; push_cast; ring
    linarith only [hMf_eq, h4096_bd]
  have h2Mf_pos : (0 : ℝ) < 2 * (M_f : ℝ) := by
    dsimp only [M_f]; exact_mod_cast (by positivity : 0 < 2 * (32 * (8 * m) ^ 2))
  have h2Mf_ge1 : (1 : ℝ) ≤ 2 * (M_f : ℝ) := by
    dsimp only [M_f]; exact_mod_cast (by nlinarith : 1 ≤ 2 * (32 * (8 * m) ^ 2))
  have hJ_quot_ge : v ^ 31 ≤ a1 / (2 * (M_f : ℝ)) := by
    rw [le_div_iff₀ h2Mf_pos, ← hv32]
    have h2Mf_le_v : 2 * (M_f : ℝ) ≤ v := le_trans h2Mf_le_W hW_le_v
    calc v ^ 31 * (2 * (M_f : ℝ)) ≤ v ^ 31 * v :=
          mul_le_mul_of_nonneg_left h2Mf_le_v (by positivity)
      _ = v ^ 32 := by ring
  have hv31_ge4 : 4 ≤ v ^ 31 := by
    have hv1 : 1 ≤ v := by linarith only [hv_ge]
    have hv_le31 : v ≤ v ^ 31 := le_self_pow₀ hv1 (by omega)
    linarith only [hv_ge, hv_le31]
  have hJ_pos : 1 ≤ J := by
    rw [hJ_eq]; exact Nat.le_floor (by norm_num; linarith only [hv31_ge4, hJ_quot_ge])
  have hJ_ub : (J : ℝ) ≤ a1 / (2 * (M_f : ℝ)) := by
    rw [hJ_eq]; exact Nat.floor_le (by positivity)
  have hJ_sqrt : (J : ℝ) ≤ Real.sqrt (A : ℝ) :=
    le_trans hJ_ub (div_le_self ha1_pos.le h2Mf_ge1)
  have hJ_lb : v ^ 31 / 2 ≤ (J : ℝ) := by
    have hlt : a1 / (2 * (M_f : ℝ)) < (J : ℝ) + 1 := by
      rw [hJ_eq]; exact Nat.lt_floor_add_one _
    linarith only [hv31_ge4, hJ_quot_ge, hlt]
  have h2MfJ_lt_A : 2 * M_f * J < A := by
    have h1 : 2 * (M_f : ℝ) * (J : ℝ) ≤ a1 := by
      have hmul := (le_div_iff₀ h2Mf_pos).mp hJ_ub
      linarith only [hmul]
    have ha1_lt_A : a1 < (A : ℝ) := by
      have ha1_ge2 : 2 ≤ a1 := by
        rw [← hv32]
        have hv1 : 1 ≤ v := by linarith only [hv_ge]
        have hv_le32 : v ≤ v ^ 32 := le_self_pow₀ hv1 (by omega : 32 ≠ 0)
        linarith only [hv_ge, hv_le32]
      have hsq : a1 * a1 = (A : ℝ) := Real.mul_self_sqrt hA_rpos.le
      have h2a1 : a1 < a1 * a1 := lt_mul_of_one_lt_left ha1_pos (by linarith only [ha1_ge2])
      linarith only [h2a1, hsq]
    have hlt_r : ((2 * M_f * J : ℕ) : ℝ) < (A : ℝ) := by
      push_cast; linarith only [h1, ha1_lt_A]
    exact_mod_cast hlt_r
  have h16mJ_le_A : 16 * m * J ≤ A := by
    have h16_le : 16 * m ≤ 2 * M_f := by
      dsimp only [M_f]; nlinarith only [hm_20000]
    exact le_trans (Nat.mul_le_mul_right J h16_le) h2MfJ_lt_A.le
  refine ⟨hG_ge, hMρ_pos, hMρ_lt, hMρ_ub, hJ_pos, hJ_sqrt, h2MfJ_lt_A, h16mJ_le_A, ?_⟩
  intro N hN_1 hN_J hN_pig
  have hms_le_v : (m : ℝ) ^ s ≤ v := by
    have hlog_ms : Real.log ((m : ℝ) ^ s) ≤ Real.log v := by
      rw [Real.log_pow]
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.log W) :=
        Real.log_le_log hm_pos (by linarith only [hm_hi, hlogW])
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have h1 : (s : ℝ) * Real.log (m : ℝ) ≤ (4 * W / Real.log W) * Real.log (Real.log W) :=
        mul_le_mul hs_ub hlogm_le hlogm_nn (by positivity)
      have h2 : (4 * W / Real.log W) * Real.log (Real.log W) = 4 * S_sc := by
        dsimp only [S_sc]; ring
      linarith only [h1, h2, hlogA_ge_S, hlog_v, hlogW_pos, hS_ge_10logW]
    rw [← Real.exp_log (pow_pos hm_pos s), ← Real.exp_log hv_pos]
    exact Real.exp_le_exp.mpr hlog_ms
  have hexp_negG_lb : (v ^ 16)⁻¹ ≤ Real.exp (-G) := by
    have hG_le_A : G ≤ 16 * Real.log v := by
      have h1 : G ≤ Real.log (A : ℝ) / 4 := by rw [hG_eq]; exact min_le_left _ _
      linarith only [h1, hlog_v]
    have h1 : Real.exp (-(16 * Real.log v)) ≤ Real.exp (-G) :=
      Real.exp_le_exp.mpr (by linarith only [hG_le_A])
    have h2 : Real.exp (-(16 * Real.log v)) = (v ^ 16)⁻¹ := by
      have hv16_log : 16 * Real.log v = Real.log (v ^ 16) := by rw [Real.log_pow]; norm_num
      rw [Real.exp_neg, hv16_log, Real.exp_log (pow_pos hv_pos 16)]
    rwa [h2] at h1
  have hN_lb : v ^ 14 / 4 ≤ (N : ℝ) := by
    have hMρ_v : (Q₀ : ℝ) / (2 * v ^ 16) ≤ (M_ρ : ℝ) := by
      have h1 : (Q₀ : ℝ) * (v ^ 16)⁻¹ / 2 ≤ (Q₀ : ℝ) * Real.exp (-G) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hexp_negG_lb hQ0_rpos.le
        linarith only [hmul]
      have h2 : (Q₀ : ℝ) / (2 * v ^ 16) = (Q₀ : ℝ) * (v ^ 16)⁻¹ / 2 := by ring
      linarith only [h1, h2, hMρ_lb]
    have hJM_lb : (v ^ 31 / 2) * ((Q₀ : ℝ) / (2 * v ^ 16)) ≤ (J : ℝ) * (M_ρ : ℝ) :=
      mul_le_mul hJ_lb hMρ_v (by positivity) (by positivity)
    have hpig_ub : (Q₀ : ℝ) * ((m : ℝ) ^ s) * (N : ℝ) ≤ (Q₀ : ℝ) * v * (N : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hms_le_v hQ0_rpos.le) (Nat.cast_nonneg N)
    have hcomb : (v ^ 31 / 2) * ((Q₀ : ℝ) / (2 * v ^ 16)) ≤ (Q₀ : ℝ) * v * (N : ℝ) :=
      le_trans hJM_lb (le_trans hN_pig hpig_ub)
    have hlhs_eq : (v ^ 31 / 2) * ((Q₀ : ℝ) / (2 * v ^ 16)) = (Q₀ : ℝ) * v * (v ^ 14 / 4) := by
      field_simp [hv_pos.ne']; ring
    rw [hlhs_eq] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have h64M_v : 64 * ((M_f : ℕ) : ℝ) ^ 2 ≤ v := by
    have hW2_le_W4 : W ^ 2 ≤ W ^ 4 := by
      have hW2_ge1 : 1 ≤ W ^ 2 := one_le_pow₀ (by linarith only [hW_100])
      have : W ^ 4 = W ^ 2 * W ^ 2 := by ring
      nlinarith only [hW2_ge1, this]
    exact le_trans h64M_bd (le_trans hW2_le_W4 hW4_le_v)
  have h4A_X : 4 * (A : ℝ) ≤ v * (X : ℝ) := by
    have hHX : H ≤ 12 * W * (X : ℝ) := by
      have hmul := (div_le_iff₀ (show (0 : ℝ) < 12 * W by positivity)).mp hX_lo
      linarith only [hmul]
    have h4A_144 : 4 * (A : ℝ) ≤ 144 * W * (X : ℝ) := by linarith only [hA_hi, hHX]
    have h144W_v : 144 * W ≤ v := by
      have h144_W3 : 144 ≤ W ^ 3 := by
        have : (100 : ℝ) ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (by norm_num) hW_100 3
        linarith only [this]
      have hW4_eq : W ^ 4 = W ^ 3 * W := by ring
      have h144_W4 : 144 * W ≤ W ^ 4 := by nlinarith only [h144_W3, hW4_eq, hW_pos]
      linarith only [h144_W4, hW4_le_v]
    have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    exact le_trans h4A_144 (mul_le_mul_of_nonneg_right h144W_v hX_nn)
  have hlogN_v2 : 2 + Real.log (N : ℝ) ≤ v ^ 2 := by
    have hN_le_A : (N : ℝ) ≤ (A : ℝ) := by
      have hJA : J ≤ A := le_trans (Nat.le_mul_of_pos_left J (by positivity : 0 < 16 * m)) h16mJ_le_A
      exact_mod_cast le_trans hN_J hJA
    have hlogN_A : Real.log (N : ℝ) ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN_1) hN_le_A
    have hv2_bd : 2 + 32 * v ≤ v ^ 2 := by nlinarith only [hv_ge]
    linarith only [hlogN_A, hlogA_le_32v, hv2_bd]
  have hlogX_v2 : Real.log (X : ℝ) ≤ v ^ 2 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_H : Real.log (X : ℝ) ≤ Real.log H := Real.log_le_log hX_pos hX_hi
    have hv2_bd : 64 * v ≤ v ^ 2 := by nlinarith only [hv_ge]
    linarith only [hlogX_H, hlogH_le_2logA, hlogA_le_32v, hv2_bd]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlogN_nn : 0 ≤ 2 + Real.log (N : ℝ) := by
    have h0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_1)
    linarith only [h0]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hmid_le : (X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ)) ≤ (1 + v ^ 3) * (X : ℝ) := by
    have h1 : 4 * (A : ℝ) * (2 + Real.log (N : ℝ)) ≤ (v * (X : ℝ)) * v ^ 2 :=
      mul_le_mul h4A_X hlogN_v2 hlogN_nn (by positivity)
    have h2 : (v * (X : ℝ)) * v ^ 2 = v ^ 3 * (X : ℝ) := by ring
    linarith only [h1, h2]
  have hlhs_le : 64 * ((M_f : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) ≤
      (v * (1 + v ^ 3) * v ^ 2) * (X : ℝ) := by
    have hp1 : 64 * ((M_f : ℕ) : ℝ) ^ 2 * ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) ≤
        v * ((1 + v ^ 3) * (X : ℝ)) :=
      mul_le_mul h64M_v hmid_le (by positivity) hv_pos.le
    have hp2 : (64 * ((M_f : ℕ) : ℝ) ^ 2 * ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ)))) *
        Real.log (X : ℝ) ≤ (v * ((1 + v ^ 3) * (X : ℝ))) * v ^ 2 :=
      mul_le_mul hp1 hlogX_v2 hlogX_nn (by positivity)
    have hrew : (v * ((1 + v ^ 3) * (X : ℝ))) * v ^ 2 = (v * (1 + v ^ 3) * v ^ 2) * (X : ℝ) := by ring
    linarith only [hp2, hrew]
  have hv6_lt_v14 : v * (1 + v ^ 3) * v ^ 2 < v ^ 14 / 4 := by
    have hv6_ub : v * (1 + v ^ 3) * v ^ 2 ≤ 2 * v ^ 6 := by
      have hv1 : 1 ≤ v ^ 3 := one_le_pow₀ (by linarith only [hv_ge])
      have hv3_pos : 0 < v ^ 3 := pow_pos hv_pos 3
      have hrew1 : v * (1 + v ^ 3) * v ^ 2 = v ^ 3 + v ^ 6 := by ring
      have hrew2 : v ^ 6 = v ^ 3 * v ^ 3 := by ring
      nlinarith only [hv1, hv3_pos, hrew1, hrew2]
    have hv7_lb : 8 * v ^ 6 < v ^ 7 := by
      have hv6_pos : 0 < v ^ 6 := pow_pos hv_pos 6
      have hvv : v ^ 7 = v * v ^ 6 := by ring
      nlinarith only [hv_ge, hv6_pos, hvv]
    have hv7_14 : v ^ 7 ≤ v ^ 14 :=
      le_trans (by norm_num) (show 1 * v ^ 7 ≤ v ^ 14 by
        have hv7_ge1 : 1 ≤ v ^ 7 := one_le_pow₀ (by linarith only [hv_ge])
        have hv7_nn : 0 ≤ v ^ 7 := (pow_pos hv_pos 7).le
        have h14 : v ^ 14 = v ^ 7 * v ^ 7 := by ring
        rw [h14]; exact mul_le_mul_of_nonneg_right hv7_ge1 hv7_nn)
    linarith only [hv6_ub, hv7_lb, hv7_14]
  calc 64 * ((M_f : ℕ) : ℝ) ^ 2 *
        ((X : ℝ) + 4 * (A : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ)
      ≤ (v * (1 + v ^ 3) * v ^ 2) * (X : ℝ) := hlhs_le
    _ < (v ^ 14 / 4) * (X : ℝ) := mul_lt_mul_of_pos_right hv6_lt_v14 hX_pos
    _ ≤ (N : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hN_lb hX_pos.le

lemma squarefree_slab_term_le {m q X A K X_max : ℕ} {W H L_R S_sc E : ℝ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hA_pos : 1 ≤ A) (hX_16q : X ≤ 16 * q)
    (hW_pos : 0 < W) (hLR_ge1 : 1 ≤ L_R) (hE_ge1 : 1 ≤ E)
    (hK_eq : K = (m + 1) * q + q) (hXmax_eq : X_max = 4 + ⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊)
    (hexp_ge : 10000 * W ≤ Real.exp (40000 * S_sc))
    (hgt : Real.exp (40000 * S_sc) * L_R ^ (3 : ℕ) < H)
    (hX_lo : H / (12 * W) ≤ (X : ℝ))
    (hA_lo : H / (2 * W) ≤ (A : ℝ)) :
    2 * (X_max : ℝ) * L_R / (((m + 1) * q : ℕ) : ℝ) ≤ 2 * E := by
  have hD_rpos : (0 : ℝ) < (((m + 1) * q : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.mul_pos (by omega : 0 < m + 1) (by omega : 0 < q))
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_rpos
  have hXmax_le : (X_max : ℝ) ≤ 5 + (K : ℝ) / Real.sqrt (A : ℝ) := by
    have hceil : (⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊ : ℝ) < (K : ℝ) / Real.sqrt (A : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcast : (X_max : ℝ) = 4 + (⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊ : ℝ) := by
      rw [hXmax_eq]; push_cast; rfl
    linarith
  have hK_le_2D : (K : ℝ) ≤ 2 * (((m + 1) * q : ℕ) : ℝ) := by
    have hnat : K ≤ 2 * ((m + 1) * q) := by rw [hK_eq]; nlinarith
    exact_mod_cast hnat
  have hLR_le_3 : L_R ≤ L_R ^ (3 : ℕ) := by
    have hsq : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
    nlinarith only [hLR_ge1, hsq]
  have hLR2_le_3 : L_R ^ (2 : ℕ) ≤ L_R ^ (3 : ℕ) := by
    nlinarith only [hLR_ge1, sq_nonneg L_R]
  have h10LR_le_D : 10 * L_R ≤ (((m + 1) * q : ℕ) : ℝ) := by
    have hX_le_16q : (X : ℝ) ≤ 16 * (q : ℝ) := by exact_mod_cast hX_16q
    have hH_le_192qW : H ≤ 192 * (q : ℝ) * W := by
      have h1 : H ≤ (X : ℝ) * (12 * W) := (div_le_iff₀ (show (0 : ℝ) < 12 * W by positivity)).mp hX_lo
      nlinarith only [h1, hX_le_16q, hW_pos]
    have h1920 : 1920 * W * L_R ≤ Real.exp (40000 * S_sc) * L_R ^ (3 : ℕ) :=
      mul_le_mul (by linarith only [hexp_ge, hW_pos]) hLR_le_3 (by linarith) (Real.exp_pos _).le
    have hq_ge : 10 * L_R ≤ (q : ℝ) := by
      have h1 : 192 * W * (10 * L_R) ≤ 192 * W * (q : ℝ) := by linarith only [h1920, hgt, hH_le_192qW]
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hq_le_D : (q : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left q (by omega : 0 < m + 1))
    linarith
  have h4LR_le_sqrtA : 4 * L_R ≤ Real.sqrt (A : ℝ) := by
    have h32 : 32 * W * L_R ^ (2 : ℕ) ≤ Real.exp (40000 * S_sc) * L_R ^ (3 : ℕ) :=
      mul_le_mul (by linarith only [hexp_ge, hW_pos]) hLR2_le_3 (by positivity) (Real.exp_pos _).le
    have h16_le_A : (4 * L_R) ^ (2 : ℕ) ≤ (A : ℝ) := by
      have h2WA : H ≤ (A : ℝ) * (2 * W) := (div_le_iff₀ (show (0 : ℝ) < 2 * W by positivity)).mp hA_lo
      have h1 : 2 * W * (16 * L_R ^ (2 : ℕ)) ≤ 2 * W * (A : ℝ) := by linarith only [h32, hgt, h2WA]
      have h2 := le_of_mul_le_mul_left h1 (show (0 : ℝ) < 2 * W by positivity)
      linarith [show (4 * L_R) ^ (2 : ℕ) = 16 * L_R ^ (2 : ℕ) by ring]
    have hsq := Real.sqrt_le_sqrt h16_le_A
    rwa [Real.sqrt_sq (by linarith : 0 ≤ 4 * L_R)] at hsq
  rw [div_le_iff₀ hD_rpos]
  have hterm2 : 2 * ((K : ℝ) / Real.sqrt (A : ℝ)) * L_R ≤ (((m + 1) * q : ℕ) : ℝ) := by
    have h1 : 4 * L_R / Real.sqrt (A : ℝ) ≤ 1 := (div_le_one hsqrtA_pos).mpr h4LR_le_sqrtA
    calc 2 * ((K : ℝ) / Real.sqrt (A : ℝ)) * L_R
        = (K : ℝ) / 2 * (4 * L_R / Real.sqrt (A : ℝ)) := by ring
      _ ≤ (K : ℝ) / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (((m + 1) * q : ℕ) : ℝ) := by linarith only [hK_le_2D]
  have hmul : 2 * (X_max : ℝ) * L_R ≤ 10 * L_R + 2 * ((K : ℝ) / Real.sqrt (A : ℝ)) * L_R := by
    calc 2 * (X_max : ℝ) * L_R
        ≤ 2 * (5 + (K : ℝ) / Real.sqrt (A : ℝ)) * L_R :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hXmax_le (by norm_num : (0 : ℝ) ≤ 2))
            (by linarith only [hLR_ge1])
      _ = 10 * L_R + 2 * ((K : ℝ) / Real.sqrt (A : ℝ)) * L_R := by ring
  have h2D_le : 2 * (((m + 1) * q : ℕ) : ℝ) ≤ 2 * E * (((m + 1) * q : ℕ) : ℝ) := by
    nlinarith only [hE_ge1, hD_rpos]
  linarith only [hmul, h10LR_le_D, hterm2, h2D_le]


end Mahler1933RadicalAux
