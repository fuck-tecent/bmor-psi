import Conjectures.TriangleLogSaving.K061V2
import Conjectures.TriangleLogSaving.K062
import Conjectures.TriangleLogSaving.K071V2
import Conjectures.TriangleLogSaving.K072
import Conjectures.TriangleLogSaving.K073
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators

namespace K073V2Proof

private lemma diag_and_row_norm_sq {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (ρ : Fin M → ℝ)
    (hKherm : ∀ i j, K i j = star (K j i))
    (hKbound : ∀ x : Fin M → ℂ,
      let q := (∑ i, ∑ j, star (x i) * K i j * x j).re
      0 ≤ q ∧ q ≤ ∑ i, ‖x i‖ ^ 2)
    (hKdiag : ∀ i, K i i = (ρ i : ℂ)) :
    (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧ (∀ i, (∑ j : Fin M, ‖K i j‖ ^ 2) ≤ ρ i) := by
  have hdiag : ∀ i : Fin M, 0 ≤ ρ i ∧ ρ i ≤ 1 := by
    intro i
    let e : Fin M → ℂ := fun j => if j = i then 1 else 0
    have hq := hKbound e
    have hsum_q : (∑ a : Fin M, ∑ b : Fin M, star (e a) * K a b * e b) = (ρ i : ℂ) := by
      have hinner : ∀ a : Fin M,
          (∑ b : Fin M, star (e a) * K a b * e b) = if a = i then K a i else 0 := by
        intro a
        have : (∑ b : Fin M, star (e a) * K a b * e b) =
            ∑ b : Fin M, if b = i then star (e a) * K a b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [e]
          split_ifs <;> simp
        rw [this, Finset.sum_ite_eq' Finset.univ i]
        simp only [Finset.mem_univ, ↓reduceIte, e]
        split_ifs <;> simp
      simp_rw [hinner]
      rw [Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte, hKdiag i]
    have hsum_norm : (∑ j : Fin M, ‖e j‖ ^ 2) = 1 := by
      have : (∑ j : Fin M, ‖e j‖ ^ 2) = ∑ j : Fin M, if j = i then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [e]
        split_ifs <;> simp
      rw [this, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only at hq
    rw [hsum_q, Complex.ofReal_re, hsum_norm] at hq
    exact hq
  refine ⟨hdiag, fun i => ?_⟩
  let e : Fin M → ℂ := fun j => if j = i then 1 else 0
  let v : Fin M → ℂ := fun j => K j i
  let x : Fin M → ℂ := fun j => e j - v j
  let S : ℝ := ∑ j : Fin M, ‖K i j‖ ^ 2
  have hv_norm : (∑ j : Fin M, ‖v j‖ ^ 2) = S := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v]
    rw [hKherm i j, norm_star]
  have hqv : (∑ a : Fin M, ∑ b : Fin M, star (v a) * K a b * v b).re ≤ S := by
    have h := (hKbound v).2
    rw [hv_norm] at h
    exact h
  have hqx_nn : 0 ≤ (∑ a : Fin M, ∑ b : Fin M, star (x a) * K a b * x b).re := (hKbound x).1
  have hterm : ∀ a b : Fin M,
      star (x a) * K a b * x b =
        star (e a) * K a b * e b
        - star (e a) * K a b * v b
        - star (v a) * K a b * e b
        + star (v a) * K a b * v b := by
    intro a b
    dsimp only [x]
    rw [star_sub]
    ring
  have hqx_expand :
      (∑ a : Fin M, ∑ b : Fin M, star (x a) * K a b * x b) =
        (∑ a : Fin M, ∑ b : Fin M, star (e a) * K a b * e b)
        - (∑ a : Fin M, ∑ b : Fin M, star (e a) * K a b * v b)
        - (∑ a : Fin M, ∑ b : Fin M, star (v a) * K a b * e b)
        + (∑ a : Fin M, ∑ b : Fin M, star (v a) * K a b * v b) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin M, ∑ b : Fin M, star (e a) * K a b * e b) = (ρ i : ℂ) := by
    have hinner : ∀ a : Fin M,
        (∑ b : Fin M, star (e a) * K a b * e b) = if a = i then K a i else 0 := by
      intro a
      have : (∑ b : Fin M, star (e a) * K a b * e b) =
          ∑ b : Fin M, if b = i then star (e a) * K a b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [e]
        split_ifs <;> simp
      rw [this, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte, e]
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte, hKdiag i]
  have h2 : (∑ a : Fin M, ∑ b : Fin M, star (e a) * K a b * v b) = (S : ℂ) := by
    have houter : ∀ a : Fin M,
        (∑ b : Fin M, star (e a) * K a b * v b) =
          if a = i then ∑ b : Fin M, K a b * v b else 0 := by
      intro a
      dsimp only [e]
      split_ifs with ha
      · refine Finset.sum_congr rfl fun b _ => by simp
      · simp
    simp_rw [houter]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte, S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [v]
    rw [hKherm b i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h3 : (∑ a : Fin M, ∑ b : Fin M, star (v a) * K a b * e b) = (S : ℂ) := by
    have hinner : ∀ a : Fin M,
        (∑ b : Fin M, star (v a) * K a b * e b) = star (v a) * K a i := by
      intro a
      have : (∑ b : Fin M, star (v a) * K a b * e b) =
          ∑ b : Fin M, if b = i then star (v a) * K a b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [e]
        split_ifs <;> simp
      rw [this, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    simp only [S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [v]
    rw [hKherm a i, star_star, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hqx_expand, h1, h2, h3] at hqx_nn
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hqx_nn
  linarith

private lemma marg1_from_det {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (p : Finset (Fin M) → ℝ)
    (ρ : Fin M → ℝ) (hKdiag : ∀ i, K i i = (ρ i : ℂ))
    (hdet : ∀ A : Finset (Fin M),
      (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S) : ℝ) : ℂ) =
        Matrix.det (fun i j : A => K i.val j.val)) :
    ∀ i : Fin M, (∑ S : Finset (Fin M), if i ∈ S then p S else 0) = ρ i := by
  intro i
  have h := hdet {i}
  have hsub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => ({i} : Finset (Fin M)) ⊆ S), p S) =
      ∑ S : Finset (Fin M), if i ∈ S then p S else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.singleton_subset_iff]
  have hdet1 : Matrix.det (fun a b : ({i} : Finset (Fin M)) => K a.val b.val) = (ρ i : ℂ) := by
    let e : Fin 1 ≃ ({i} : Finset (Fin M)) :=
      { toFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
        invFun := fun _ => 0
        left_inv := fun x => (Fin.eq_zero x).symm
        right_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm }
    have hre := Matrix.det_reindex_self e.symm (fun a b : ({i} : Finset (Fin M)) => K a.val b.val)
    rw [← hre, Matrix.det_fin_one]
    exact hKdiag i
  rw [hsub, hdet1] at h
  exact Complex.ofReal_injective h

private lemma marg2_from_det {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (p : Finset (Fin M) → ℝ)
    (ρ : Fin M → ℝ) (hKherm : ∀ i j, K i j = star (K j i)) (hKdiag : ∀ i, K i i = (ρ i : ℂ))
    (hdet : ∀ A : Finset (Fin M),
      (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S) : ℝ) : ℂ) =
        Matrix.det (fun i j : A => K i.val j.val)) :
    ∀ i j : Fin M, i ≠ j →
      (∑ S : Finset (Fin M), if i ∈ S ∧ j ∈ S then p S else 0) = ρ i * ρ j - ‖K i j‖ ^ 2 := by
  intro i j hij
  have h := hdet {i, j}
  have hsub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => ({i, j} : Finset (Fin M)) ⊆ S), p S) =
      ∑ S : Finset (Fin M), if i ∈ S ∧ j ∈ S then p S else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hdet2 : Matrix.det (fun a b : ({i, j} : Finset (Fin M)) => K a.val b.val) =
      ((ρ i * ρ j - ‖K i j‖ ^ 2 : ℝ) : ℂ) := by
    let e : Fin 2 ≃ ({i, j} : Finset (Fin M)) :=
      { toFun := fun k =>
          if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
        invFun := fun x => if x.val = i then 0 else 1
        left_inv := fun k => by
          fin_cases k
          · simp
          · simp [hij.symm]
        right_inv := fun x => by
          rcases Finset.mem_insert.mp x.2 with hxi | hxj
          · exact Subtype.ext (by simp [hxi])
          · have hxj' : x.val = j := Finset.mem_singleton.mp hxj
            exact Subtype.ext (by simp [hxj', hij.symm]) }
    have hre := Matrix.det_reindex_self e.symm (fun a b : ({i, j} : Finset (Fin M)) => K a.val b.val)
    rw [← hre, Matrix.det_fin_two]
    have he0 : (e 0).val = i := by simp [e]
    have he1 : (e 1).val = j := by simp [e]
    change K (e 0).val (e 0).val * K (e 1).val (e 1).val -
      K (e 0).val (e 1).val * K (e 1).val (e 0).val = _
    rw [he0, he1, hKdiag i, hKdiag j, hKherm j i, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hsub, hdet2] at h
  exact Complex.ofReal_injective h

private lemma S_eq_Icc {N : ℕ} (hN : Real.exp 20 ≤ (N : ℝ)) :
    let X := (N : ℝ) / 2
    let L := Real.log X
    let b := Real.sqrt X / L
    let first := ⌈10 * L / (2 * Real.pi) - 1 / 8⌉₊
    let last := ⌊Real.sqrt X / (2 * Real.pi) - 1 / 8⌋₊
    let γ_nat : ℕ → ℝ := fun k => 2 * Real.pi * ((k : ℝ) + 1 / 8) / L
    (Finset.range (⌊b * L / (2 * Real.pi)⌋₊ + 2)).filter (fun k => 10 ≤ γ_nat k ∧ γ_nat k ≤ b) =
      Finset.Icc first last := by
  intro X L b first last γ_nat
  have hXpos : 0 < X := by
    have := Real.exp_pos 20
    dsimp only [X]
    linarith
  have hL19 : 19 ≤ L := by
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hN
    dsimp only [L, X]
    rw [Real.log_div hNpos.ne' (by norm_num)]
    linarith [(Real.le_log_iff_exp_le hNpos).mpr hN,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLpos : 0 < L := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hbL : b * L = Real.sqrt X := by
    dsimp only [b]
    field_simp [hLpos.ne']
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  have hlow : 10 ≤ γ_nat k ↔ first ≤ k := by
    dsimp only [γ_nat, first]
    rw [Nat.ceil_le, le_div_iff₀ hLpos]
    constructor
    · intro h
      have h1 : 10 * L / (2 * Real.pi) ≤ (k : ℝ) + 1 / 8 := by
        rw [div_le_iff₀ h2pi]
        linarith
      linarith
    · intro h
      have h1 : 10 * L / (2 * Real.pi) ≤ (k : ℝ) + 1 / 8 := by linarith
      have h2 := (div_le_iff₀ h2pi).mp h1
      linarith
  have hhigh : γ_nat k ≤ b ↔ k ≤ last := by
    dsimp only [γ_nat, last]
    have hsq_ge : 1 ≤ Real.sqrt X / (2 * Real.pi) := by
      have hX_ge : (100 : ℝ) ≤ X := by
        have he : (21 : ℝ) ≤ Real.exp 20 := by
          have := Real.add_one_le_exp (20 : ℝ)
          linarith
        have he2 : (200 : ℝ) ≤ Real.exp 20 := by
          have hpow := Real.pow_div_factorial_le_exp (20 : ℝ) (by norm_num) 2
          norm_num [Nat.factorial] at hpow
          linarith
        dsimp only [X]
        linarith
      have hsq10 : (10 : ℝ) ≤ Real.sqrt X := by
        rw [Real.le_sqrt (by norm_num) hXpos.le]
        linarith
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rw [le_div_iff₀ h2pi]
      linarith
    have hnn : 0 ≤ Real.sqrt X / (2 * Real.pi) - 1 / 8 := by linarith
    rw [Nat.le_floor_iff hnn, div_le_iff₀ hLpos, hbL]
    constructor
    · intro h
      have h1 : (k : ℝ) + 1 / 8 ≤ Real.sqrt X / (2 * Real.pi) := by
        rw [le_div_iff₀ h2pi]
        linarith
      linarith
    · intro h
      have h1 : (k : ℝ) + 1 / 8 ≤ Real.sqrt X / (2 * Real.pi) := by linarith
      have h2 := (le_div_iff₀ h2pi).mp h1
      linarith
  rw [hlow, hhigh]
  constructor
  · exact fun h => h.2
  · intro hk
    refine ⟨?_, hk⟩
    have hlast_le : last ≤ ⌊b * L / (2 * Real.pi)⌋₊ := by
      dsimp only [last]
      rw [hbL]
      exact Nat.floor_mono (by linarith)
    omega

end K073V2Proof

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.K073V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let first := ⌈10*L/(2*Real.pi)-1/8⌉₊
let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
let M := last+1-first
let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
let ρ : Fin M → ℝ := fun i => Real.log (γ i/(2*Real.pi))/L
∀ (K : Matrix (Fin M) (Fin M) ℂ) (p : Finset (Fin M) → ℝ),
 (∀ i j, K i j = star (K j i)) →
 (∀ x : Fin M → ℂ,
   let q := (∑ i, ∑ j, star (x i)*K i j*x j).re
   0 ≤ q ∧ q ≤ ∑ i, ‖x i‖^2) → (∀ i, K i i = (ρ i:ℂ)) →
 (∀ S, 0 ≤ p S) → (∑ S, p S) = 1 →
 (∀ A : Finset (Fin M),
  (((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => A ⊆ S), p S):ℝ):ℂ) =
  Matrix.det (fun i j : A => K i.val j.val)) →
let H : Fin M → Fin M → ℂ := fun i j =>
 let u := γ i+γ j
 Complex.Gamma (1/2+Complex.I*(γ i:ℂ))*Complex.Gamma (1/2+Complex.I*(γ j:ℂ))*
 e (u*Real.log N)/Complex.Gamma (2+Complex.I*(u:ℂ))
|(∑ S, p S * (2*(∑ i ∈ S, ∑ j ∈ S, H i j).re))/L^3 - 1/(48*Real.pi)| ≤ ε) := by
  intro e ε hε
  obtain ⟨C, hCpos, hK071⟩ := Conjectures.TriangleLogSaving.K071V2
  obtain ⟨N1, hN1_20, hK072⟩ := Conjectures.TriangleLogSaving.K072 (ε / 3) (by linarith)
  obtain ⟨N2, hN2_20, hK073⟩ := Conjectures.TriangleLogSaving.K073.2 (ε / 3) (by linarith)
  let CH : ℝ := Real.sqrt (2 * Real.pi) + C / 5
  have hCH_pos : 0 < CH := by positivity
  let Lreq : ℝ := Real.sqrt (6 * CH / ε) + 20
  let Nreq : ℝ := max (max N1 N2) (2 * Real.exp Lreq)
  refine ⟨max 16 ⌈Nreq⌉₊, le_max_left _ _, ?_⟩
  intro N hN X L first last M γ ρ K p hKherm hKbound hKdiag hp_nn hp_sum hdet H
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN_ge_Nreq : Nreq ≤ (N : ℝ) := (Nat.le_ceil Nreq).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hN_ge_N1 : N1 ≤ (N : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN_ge_Nreq
  have hN_ge_N2 : N2 ≤ (N : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN_ge_Nreq
  have hN_ge_exp20 : Real.exp 20 ≤ (N : ℝ) := hN1_20.trans hN_ge_N1
  have hN_ge_expLreq : 2 * Real.exp Lreq ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge_Nreq
  have hL_ge_Lreq : Lreq ≤ L := by
    dsimp only [L, X]
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos Lreq])]
    linarith
  have hL2 : 2 ≤ L := by
    have : (0 : ℝ) ≤ Real.sqrt (6 * CH / ε) := Real.sqrt_nonneg _
    dsimp only [Lreq] at hL_ge_Lreq
    linarith
  have hLpos : 0 < L := by linarith
  have hL3pos : 0 < L ^ 3 := by positivity
  have h2CH_le : 2 * CH * L ≤ (ε / 3) * L ^ 3 := by
    have hLsq : 6 * CH / ε ≤ L ^ 2 := by
      have h1 : Real.sqrt (6 * CH / ε) ≤ L := by
        dsimp only [Lreq] at hL_ge_Lreq
        linarith
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by positivity)] at h2
      nlinarith
    have h3 : 6 * CH ≤ ε * L ^ 2 := by
      have := (div_le_iff₀ hε).mp hLsq
      linarith
    nlinarith
  -- Step 1: K properties and marginals
  obtain ⟨hρ_bd, hK_row⟩ := K073V2Proof.diag_and_row_norm_sq K ρ hKherm hKbound hKdiag
  have hmarg1 := K073V2Proof.marg1_from_det K p ρ hKdiag hdet
  have hmarg2 := K073V2Proof.marg2_from_det K p ρ hKherm hKdiag hdet
  -- Step 2: K061V2 identity
  have hK061 := (Conjectures.TriangleLogSaving.K061V2 M p K H ρ hp_nn hp_sum hKdiag
    hKherm hmarg1 hmarg2).1
  -- Step 3: Bound on ‖H i j‖ via K071V2
  have h71 := (hK071 N hN16).1
  let γ0 : Fin M → ℝ := fun i => 10 + 2 * Real.pi * (i.val : ℝ) / L
  have hγ_ge_γ0 : ∀ i : Fin M, γ0 i ≤ γ i := by
    intro i
    dsimp only [γ0, γ, first]
    have hceil : 10 * L / (2 * Real.pi) - 1 / 8 ≤ (⌈10 * L / (2 * Real.pi) - 1 / 8⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : 10 * L / (2 * Real.pi) + (i.val : ℝ) ≤
        ((⌈10 * L / (2 * Real.pi) - 1 / 8⌉₊ + i.val : ℕ) : ℝ) + 1 / 8 := by
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h2pi.le
    have h3 := div_le_div_of_nonneg_right h2 hLpos.le
    have h4 : 2 * Real.pi * (10 * L / (2 * Real.pi) + (i.val : ℝ)) / L =
        10 + 2 * Real.pi * (i.val : ℝ) / L := by
      field_simp [h2pi.ne', hLpos.ne']
    linarith
  have hγ0_ge10 : ∀ i : Fin M, 10 ≤ γ0 i := by
    intro i
    dsimp only [γ0]
    have : 0 ≤ 2 * Real.pi * (i.val : ℝ) / L := by positivity
    linarith
  have hH_bd : ∀ i j : Fin M, ‖H i j‖ ≤ CH * Real.rpow (γ0 i + γ0 j) (-(3 / 2 : ℝ)) := by
    intro i j
    have h71ij := h71 i j
    have hγi10 : 10 ≤ γ i := (hγ0_ge10 i).trans (hγ_ge_γ0 i)
    have hγj10 : 10 ≤ γ j := (hγ0_ge10 j).trans (hγ_ge_γ0 j)
    have hγi_pos : 0 < γ i := by linarith
    have hγj_pos : 0 < γ j := by linarith
    have hinv_sum : 1 / γ i + 1 / γ j ≤ 1 / 5 := by
      have hi : 1 / γ i ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hγi10
      have hj : 1 / γ j ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hγj10
      linarith
    let u := γ i + γ j
    let H0 : ℂ := ((Real.sqrt (2 * Real.pi) * u ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
      e (γ i * Real.log (2 * γ i / u) + γ j * Real.log (2 * γ j / u) - Real.pi / 4)
    have hH_eq : Complex.Gamma (1 / 2 + (γ i : ℂ) * Complex.I) *
        Complex.Gamma (1 / 2 + (γ j : ℂ) * Complex.I) * e (u * Real.log N) /
        Complex.Gamma (1 + (1 / 2 + (γ i : ℂ) * Complex.I) + (1 / 2 + (γ j : ℂ) * Complex.I)) =
        H i j := by
      dsimp only [H, u]
      congr 1
      · congr 1
        · congr 1
          · congr 1; ring
          · congr 1; ring
      · congr 1; push_cast; ring
    have h71ij' : ‖H i j - H0‖ ≤ C * u ^ (-3 / 2 : ℝ) * (1 / γ i + 1 / γ j) := by
      change ‖Complex.Gamma (1 / 2 + (γ i : ℂ) * Complex.I) *
        Complex.Gamma (1 / 2 + (γ j : ℂ) * Complex.I) * e (u * Real.log N) /
        Complex.Gamma (1 + (1 / 2 + (γ i : ℂ) * Complex.I) + (1 / 2 + (γ j : ℂ) * Complex.I)) - H0‖ ≤
        C * u ^ (-3 / 2 : ℝ) * (1 / γ i + 1 / γ j) at h71ij
      rw [hH_eq] at h71ij
      exact h71ij
    have hH0_norm : ‖H0‖ = Real.sqrt (2 * Real.pi) * u ^ (-3 / 2 : ℝ) := by
      dsimp only [H0, e]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      positivity
    have htri : ‖H i j‖ ≤ ‖H0‖ + ‖H i j - H0‖ := by
      have := norm_add_le H0 (H i j - H0)
      simpa only [add_sub_cancel] using this
    have hpow_le : u ^ (-3 / 2 : ℝ) ≤ Real.rpow (γ0 i + γ0 j) (-(3 / 2 : ℝ)) := by
      have harg : (-3 / 2 : ℝ) = -(3 / 2 : ℝ) := by ring
      rw [harg]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hγ0_ge10 i, hγ0_ge10 j])
        (by linarith [hγ_ge_γ0 i, hγ_ge_γ0 j]) (by norm_num)
    have h1 : ‖H i j‖ ≤ CH * u ^ (-3 / 2 : ℝ) := by
      have hC_term : C * u ^ (-3 / 2 : ℝ) * (1 / γ i + 1 / γ j) ≤ (C / 5) * u ^ (-3 / 2 : ℝ) := by
        have hup : 0 ≤ C * u ^ (-3 / 2 : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hinv_sum hup]
      dsimp only [CH]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hCH_pos.le)
  -- Step 4: Apply K062
  have hK062 := Conjectures.TriangleLogSaving.K062 M L CH K H ρ hL2 hCH_pos.le hρ_bd hK_row hH_bd
  -- Step 5: Relate expectation to K061V2 LHS
  have hexp_eq :
      (∑ S : Finset (Fin M), p S * (2 * (∑ i ∈ S, ∑ j ∈ S, H i j).re)) =
        2 * (∑ S : Finset (Fin M), ((p S : ℝ) : ℂ) *
          (∑ i : Fin M, ∑ j : Fin M, if i ∈ S ∧ j ∈ S then H i j else 0)).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Complex.re_ofReal_mul]
    have hsum_S : (∑ i ∈ S, ∑ j ∈ S, H i j) =
        ∑ i : Fin M, ∑ j : Fin M, if i ∈ S ∧ j ∈ S then H i j else 0 := by
      calc
        (∑ i ∈ S, ∑ j ∈ S, H i j)
            = ∑ i : Fin M, if i ∈ S then ∑ j ∈ S, H i j else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext i; simp
        _ = ∑ i : Fin M, ∑ j : Fin M, if i ∈ S ∧ j ∈ S then H i j else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceIte, true_and]
                rw [← Finset.sum_filter]
                congr 1; ext j; simp
              · simp [hi]
    rw [hsum_S]
    ring
  have hdiff_dpp :
      |(∑ S : Finset (Fin M), p S * (2 * (∑ i ∈ S, ∑ j ∈ S, H i j).re)) -
        2 * (∑ i : Fin M, ∑ j : Fin M, H i j * ((ρ i * ρ j : ℝ) : ℂ)).re| ≤ (ε / 3) * L ^ 3 := by
    rw [hexp_eq]
    have hre_sub :
        2 * (∑ S : Finset (Fin M), ((p S : ℝ) : ℂ) *
            (∑ i : Fin M, ∑ j : Fin M, if i ∈ S ∧ j ∈ S then H i j else 0)).re -
          2 * (∑ i : Fin M, ∑ j : Fin M, H i j * ((ρ i * ρ j : ℝ) : ℂ)).re =
        2 * ((∑ S : Finset (Fin M), ((p S : ℝ) : ℂ) *
            (∑ i : Fin M, ∑ j : Fin M, if i ∈ S ∧ j ∈ S then H i j else 0)) -
          (∑ i : Fin M, ∑ j : Fin M, H i j * ((ρ i * ρ j : ℝ) : ℂ))).re := by
      rw [Complex.sub_re]; ring
    rw [hre_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hK061]
    have hre_le := Complex.abs_re_le_norm
      ((∑ i : Fin M, H i i * ((ρ i : ℝ) : ℂ)) -
        (∑ i : Fin M, ∑ j : Fin M, H i j * ((‖K i j‖ ^ 2 : ℝ) : ℂ)))
    linarith
  -- Step 6: Reindex main double sum to K072
  have h72 := hK072 (N : ℝ) hN_ge_N1
  have h73 := hK073 (N : ℝ) hN_ge_N2
  dsimp only at h72 h73
  let b : ℝ := Real.sqrt X / L
  let γ_nat : ℕ → ℝ := fun k => 2 * Real.pi * ((k : ℝ) + 1 / 8) / L
  let ρ_fun : ℝ → ℝ := fun u => Real.log (u / (2 * Real.pi)) / L
  let S72 : Finset ℕ := (Finset.range (⌊b * L / (2 * Real.pi)⌋₊ + 2)).filter
    (fun k => 10 ≤ γ_nat k ∧ γ_nat k ≤ b)
  let H72 : ℕ → ℕ → ℂ := fun i j =>
    (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ_nat i : ℂ)) *
      Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ_nat j : ℂ)) /
      Complex.Gamma ((2 : ℂ) + Complex.I * ((γ_nat i + γ_nat j : ℝ) : ℂ))) *
    Complex.exp (Complex.I * (((γ_nat i + γ_nat j) * Real.log (N : ℝ) : ℝ) : ℂ))
  have hS72_eq : S72 = Finset.Icc first last := K073V2Proof.S_eq_Icc hN_ge_exp20
  have hsum_eq :
      (∑ i : Fin M, ∑ j : Fin M, H i j * ((ρ i * ρ j : ℝ) : ℂ)) =
        ∑ i ∈ S72, ∑ j ∈ S72, H72 i j * ((ρ_fun (γ_nat i) * ρ_fun (γ_nat j) : ℝ) : ℂ) := by
    rw [hS72_eq]
    have hbij : ∀ (f : ℕ → ℂ),
        (∑ i : Fin M, f (first + i.val)) = ∑ k ∈ Finset.Icc first last, f k := by
      intro f
      refine Finset.sum_bij (fun (i : Fin M) _ => first + i.val) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_Icc]
        have hi := i.isLt
        dsimp only [M] at hi
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨k - first, by dsimp only [M]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        rfl
    have hterm_eq : ∀ i j : Fin M,
        H i j * ((ρ i * ρ j : ℝ) : ℂ) =
          H72 (first + i.val) (first + j.val) *
            ((ρ_fun (γ_nat (first + i.val)) * ρ_fun (γ_nat (first + j.val)) : ℝ) : ℂ) := by
      intro i j
      dsimp only [H, H72, ρ, ρ_fun, γ, γ_nat, e]
      push_cast
      ring
    simp_rw [hterm_eq]
    calc
      (∑ i : Fin M, ∑ j : Fin M,
          H72 (first + i.val) (first + j.val) *
            ((ρ_fun (γ_nat (first + i.val)) * ρ_fun (γ_nat (first + j.val)) : ℝ) : ℂ))
          = ∑ i : Fin M, ∑ k ∈ Finset.Icc first last,
              H72 (first + i.val) k *
                ((ρ_fun (γ_nat (first + i.val)) * ρ_fun (γ_nat k) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ =>
              hbij (fun k => H72 (first + i.val) k *
                ((ρ_fun (γ_nat (first + i.val)) * ρ_fun (γ_nat k) : ℝ) : ℂ))
      _ = ∑ k₁ ∈ Finset.Icc first last, ∑ k₂ ∈ Finset.Icc first last,
            H72 k₁ k₂ * ((ρ_fun (γ_nat k₁) * ρ_fun (γ_nat k₂) : ℝ) : ℂ) :=
          hbij (fun k₁ => ∑ k₂ ∈ Finset.Icc first last,
            H72 k₁ k₂ * ((ρ_fun (γ_nat k₁) * ρ_fun (γ_nat k₂) : ℝ) : ℂ))
  -- Step 7: Combine all three bounds
  let I_N : ℝ := (L ^ 2 / (2 * Real.pi)) * (∫ u in Set.Icc (10 : ℝ) b, (ρ_fun u) ^ 2 / u)
  have h72' : |2 * (∑ i : Fin M, ∑ j : Fin M, H i j * ((ρ i * ρ j : ℝ) : ℂ)).re - I_N| ≤
      (ε / 3) * L ^ 3 := by
    rw [hsum_eq]
    exact h72
  have hcomb :
      |(∑ S : Finset (Fin M), p S * (2 * (∑ i ∈ S, ∑ j ∈ S, H i j).re)) - I_N| ≤
        (2 * ε / 3) * L ^ 3 := by
    have htri := abs_sub_le
      (∑ S : Finset (Fin M), p S * (2 * (∑ i ∈ S, ∑ j ∈ S, H i j).re))
      (2 * (∑ i : Fin M, ∑ j : Fin M, H i j * ((ρ i * ρ j : ℝ) : ℂ)).re)
      I_N
    linarith
  have hdiv :
      |(∑ S : Finset (Fin M), p S * (2 * (∑ i ∈ S, ∑ j ∈ S, H i j).re)) / L ^ 3 - I_N / L ^ 3| ≤
        2 * ε / 3 := by
    rw [← sub_div, abs_div, abs_of_pos hL3pos, div_le_iff₀ hL3pos]
    exact hcomb
  have htri_final := abs_sub_le
    ((∑ S : Finset (Fin M), p S * (2 * (∑ i ∈ S, ∑ j ∈ S, H i j).re)) / L ^ 3)
    (I_N / L ^ 3)
    (1 / (48 * Real.pi))
  linarith
