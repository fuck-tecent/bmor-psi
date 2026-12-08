import Mathlib
import Conjectures.Goldbach.KcDeviationAdditiveStructure
import Conjectures.Goldbach.KcDeviationSquaresPrimeShift.Sieve4

namespace KCSqShift

open Real Finset
open scoped BigOperators Classical

private noncomputable def wDef (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

private noncomputable def twinDef (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private noncomputable def C2Def : ℝ :=
  ∏' p : ℕ, twinDef p

private noncomputable def RDef (n : ℤ) : ℝ :=
  ∑ p ∈ Finset.range (n.toNat + 1), wDef p * wDef (n.toNat - p)

private noncomputable def SDef (n : ℤ) : ℝ :=
  2 * C2Def * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private lemma energy2_affine_sq_le (prs P : Finset ℕ) (hsub : prs ⊆ P)
    (c0 sgn : ℤ) (hsgn : sgn ≠ 0) :
    let φ : ℕ → ℤ := fun r => c0 + sgn * (r : ℤ) ^ 2
    let S0 : Finset ℤ := prs.image φ
    (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
      ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
        if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ≤
    (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
      if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) := by
  intro φ S0
  have hφ_inj : Function.Injective φ := by
    intro r1 r2 h12
    dsimp [φ] at h12
    have hsqZ : (r1 : ℤ) ^ 2 = (r2 : ℤ) ^ 2 := mul_left_cancel₀ hsgn (add_left_cancel h12)
    have hsqN : r1 ^ 2 = r2 ^ 2 := by exact_mod_cast hsqZ
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsqN
  let Φ : ℕ × ℕ → (Fin 2 → ℤ) := fun p => ![φ p.1, φ p.2]
  have hΦ_inj : Function.Injective Φ := by
    intro p q hpq
    have h0 : φ p.1 = φ q.1 := by simpa [Φ] using congrFun hpq 0
    have h1 : φ p.2 = φ q.2 := by simpa [Φ] using congrFun hpq 1
    exact Prod.ext (hφ_inj h0) (hφ_inj h1)
  have hΦ_img : (prs ×ˢ prs).image Φ = Fintype.piFinset (fun _ : Fin 2 => S0) := by
    ext f
    rw [Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩ i
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      fin_cases i
      · simpa [Φ, S0] using Finset.mem_image_of_mem φ hp1
      · simpa [Φ, S0] using Finset.mem_image_of_mem φ hp2
    · intro hf
      rcases Finset.mem_image.mp (hf 0) with ⟨r1, hr1, hfr1⟩
      rcases Finset.mem_image.mp (hf 1) with ⟨r2, hr2, hfr2⟩
      refine ⟨(r1, r2), Finset.mem_product.mpr ⟨hr1, hr2⟩, ?_⟩
      funext i
      fin_cases i
      · simpa [Φ] using hfr1
      · simpa [Φ] using hfr2
  have hsum_iff : ∀ p q : ℕ × ℕ,
      ((∑ i : Fin 2, Φ p i) = (∑ i : Fin 2, Φ q i)) ↔
        (p.1 ^ 2 + p.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2) := by
    intro p q
    simp only [Fin.sum_univ_two, Φ, Matrix.cons_val_zero, Matrix.cons_val_one, φ]
    constructor
    · intro heq
      have h1 : sgn * ((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2) =
          sgn * ((q.1 : ℤ) ^ 2 + (q.2 : ℤ) ^ 2) := by linarith
      have h2 : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = (q.1 : ℤ) ^ 2 + (q.2 : ℤ) ^ 2 :=
        mul_left_cancel₀ hsgn h1
      exact_mod_cast h2
    · intro heq
      have h2 : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = (q.1 : ℤ) ^ 2 + (q.2 : ℤ) ^ 2 := by
        exact_mod_cast heq
      calc
        c0 + sgn * (p.1 : ℤ) ^ 2 + (c0 + sgn * (p.2 : ℤ) ^ 2)
            = 2 * c0 + sgn * ((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2) := by ring
        _ = 2 * c0 + sgn * ((q.1 : ℤ) ^ 2 + (q.2 : ℤ) ^ 2) := by rw [h2]
        _ = c0 + sgn * (q.1 : ℤ) ^ 2 + (c0 + sgn * (q.2 : ℤ) ^ 2) := by ring
  have heq_prs :
      (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
        ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
          if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) =
      (∑ p1 ∈ prs, ∑ p2 ∈ prs, ∑ p3 ∈ prs, ∑ p4 ∈ prs,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) := by
    rw [← hΦ_img, Finset.sum_image (fun p _ q _ h => hΦ_inj h)]
    have hinner : ∀ p ∈ prs ×ˢ prs,
        (∑ g ∈ (prs ×ˢ prs).image Φ,
          if (∑ i : Fin 2, Φ p i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) =
        ∑ q ∈ prs ×ˢ prs, if p.1 ^ 2 + p.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 then (1 : ℝ) else 0 := by
      intro p _
      rw [Finset.sum_image (fun q1 _ q2 _ h => hΦ_inj h)]
      apply Finset.sum_congr rfl
      intro q _
      simp only [hsum_iff p q]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_product]
  rw [heq_prs]
  have hnn : ∀ p1 p2 p3 p4 : ℕ,
      (0 : ℝ) ≤ if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 := fun _ _ _ _ => by
    split_ifs <;> norm_num
  have hs1 : ∀ p1 p2 p3 : ℕ,
      (∑ p4 ∈ prs, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤
      (∑ p4 ∈ P, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) := fun p1 p2 p3 =>
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p4 _ _ => hnn p1 p2 p3 p4
  have hs2 : ∀ p1 p2 : ℕ,
      (∑ p3 ∈ prs, ∑ p4 ∈ prs, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤
      (∑ p3 ∈ P, ∑ p4 ∈ P, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) := by
    intro p1 p2
    calc
      (∑ p3 ∈ prs, ∑ p4 ∈ prs, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0)
          ≤ ∑ p3 ∈ prs, ∑ p4 ∈ P, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun p3 _ => hs1 p1 p2 p3
      _ ≤ ∑ p3 ∈ P, ∑ p4 ∈ P, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p3 _ _ =>
              Finset.sum_nonneg fun p4 _ => hnn p1 p2 p3 p4
  have hs3 : ∀ p1 : ℕ,
      (∑ p2 ∈ prs, ∑ p3 ∈ prs, ∑ p4 ∈ prs,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤
      (∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) := by
    intro p1
    calc
      _ ≤ ∑ p2 ∈ prs, ∑ p3 ∈ P, ∑ p4 ∈ P,
            if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun p2 _ => hs2 p1 p2
      _ ≤ ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
            if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p2 _ _ =>
              Finset.sum_nonneg fun p3 _ => Finset.sum_nonneg fun p4 _ => hnn p1 p2 p3 p4
  calc
    _ ≤ ∑ p1 ∈ prs, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
          if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun p1 _ => hs3 p1
    _ ≤ ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
          if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p1 _ _ =>
            Finset.sum_nonneg fun p2 _ => Finset.sum_nonneg fun p3 _ =>
              Finset.sum_nonneg fun p4 _ => hnn p1 p2 p3 p4

private lemma single_seq_bad_le
    {C6 C_sq τ Y ell N : ℝ} {a d c0 sgn : ℤ} {m : ℕ} {prs P : Finset ℕ}
    (hC6 : 1 ≤ C6) (hCsq : 1 ≤ C_sq)
    (hAdd : ∀ (N0 ϑ : ℝ), 3 ≤ N0 → 0 < ϑ → ϑ ≤ 1 → ∀ (a0 d0 : ℤ) (m0 : ℕ),
      d0 ≠ 0 → 2 ≤ m0 →
      (∀ k : ℕ, k ∈ Finset.range m0 →
        N0 ≤ ((a0 + d0 * (k : ℤ) : ℤ) : ℝ) ∧ ((a0 + d0 * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N0) →
      ∀ S0 : Finset ℤ, S0.Nonempty →
      (∀ n ∈ S0, ∃ k : ℕ, k ∈ Finset.range m0 ∧ n = a0 + d0 * (k : ℤ)) →
      ((S0.filter (fun n : ℤ => Even n ∧ |RDef n - (n : ℝ) * SDef n| > ϑ * (n : ℝ))).card : ℝ) ≤
        2 * C6 * (1 / ϑ) *
          (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
              if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ^ (1 / (2 * (2 : ℝ))) *
          (m0 : ℝ) ^ (1 / (4 * (2 : ℝ))) *
          (Real.log (3 * N0)) ^ (1 + 1 / (2 * (2 : ℝ))))
    (hE_P : (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤
        2 * C_sq * Y ^ 2 / (Real.log Y) ^ 2)
    (hsub : prs ⊆ P) (hτ : 0 ≤ τ) (hY : 18 ≤ Y) (hell : 1 < ell)
    (hN3 : 3 ≤ N) (hlogN : Real.log (3 * N) ≤ 2 * ell)
    (hd : d ≠ 0) (hm2 : 2 ≤ m) (hm_le : (m : ℝ) ≤ 2 * Y ^ 2)
    (hAP : ∀ k ∈ Finset.range m,
      N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N)
    (hsgn : sgn ≠ 0)
    (hmem_AP : ∀ r ∈ prs, ∃ k ∈ Finset.range m, c0 + sgn * (r : ℤ) ^ 2 = a + d * (k : ℤ))
    (heven : ∀ r ∈ prs, Even (c0 + sgn * (r : ℤ) ^ 2)) :
    let K1 : ℝ := 2 * C6 * (2 * C_sq) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ)
    ((prs.filter (fun r : ℕ =>
        let n : ℤ := c0 + sgn * (r : ℤ) ^ 2
        |RDef n - (n : ℝ) * SDef n| > (n : ℝ) * ell ^ (-τ))).card : ℝ) ≤
      K1 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
  intro K1
  have hYpos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hell_pos : 0 < ell := by linarith
  have hK1_nn : 0 ≤ K1 := by dsimp [K1]; positivity
  by_cases hne : prs.Nonempty
  · let φ : ℕ → ℤ := fun r => c0 + sgn * (r : ℤ) ^ 2
    let S0 : Finset ℤ := prs.image φ
    have hφ_inj : Function.Injective φ := by
      intro r1 r2 h12
      dsimp [φ] at h12
      have hsqZ : (r1 : ℤ) ^ 2 = (r2 : ℤ) ^ 2 := mul_left_cancel₀ hsgn (add_left_cancel h12)
      have hsqN : r1 ^ 2 = r2 ^ 2 := by exact_mod_cast hsqZ
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsqN
    have hS0_ne : S0.Nonempty := hne.image φ
    have hS0_AP : ∀ n ∈ S0, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
      exact hmem_AP r hr
    let ϑ : ℝ := ell ^ (-τ)
    have hϑ_pos : 0 < ϑ := Real.rpow_pos_of_pos hell_pos (-τ)
    have hϑ_le1 : ϑ ≤ 1 := by
      calc
        ϑ = ell ^ (-τ) := rfl
        _ ≤ ell ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hell.le (by linarith)
        _ = 1 := Real.rpow_zero ell
    have hinv_ϑ : 1 / ϑ = ell ^ τ := by
      dsimp [ϑ]
      rw [Real.rpow_neg hell_pos.le, one_div, inv_inv]
    have hcard_eq :
        (prs.filter (fun r : ℕ => |RDef (φ r) - (φ r : ℝ) * SDef (φ r)| > (φ r : ℝ) * ell ^ (-τ))).card =
        (S0.filter (fun n : ℤ => Even n ∧ |RDef n - (n : ℝ) * SDef n| > ϑ * (n : ℝ))).card := by
      have himg :
          (prs.filter (fun r : ℕ =>
              |RDef (φ r) - (φ r : ℝ) * SDef (φ r)| > (φ r : ℝ) * ell ^ (-τ))).image φ =
          S0.filter (fun n : ℤ => Even n ∧ |RDef n - (n : ℝ) * SDef n| > ϑ * (n : ℝ)) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, S0]
        constructor
        · rintro ⟨r, ⟨hr, hdev⟩, rfl⟩
          refine ⟨⟨r, hr, rfl⟩, heven r hr, ?_⟩
          simpa [ϑ, mul_comm] using hdev
        · rintro ⟨⟨r, hr, rfl⟩, _, hdev⟩
          refine ⟨r, ⟨hr, ?_⟩, rfl⟩
          simpa [ϑ, mul_comm] using hdev
      rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    have hbound := hAdd N ϑ hN3 hϑ_pos hϑ_le1 a d m hd hm2 hAP S0 hS0_ne hS0_AP
    rw [← hcard_eq, hinv_ϑ] at hbound
    have hE_le :
        (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
            if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ≤
        2 * C_sq * Y ^ 2 / (Real.log Y) ^ 2 :=
      (energy2_affine_sq_le prs P hsub c0 sgn hsgn).trans hE_P
    have hE_nn :
        (0 : ℝ) ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
            if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hexp1 : (1 : ℝ) / (2 * (2 : ℝ)) = 1 / 4 := by norm_num
    have hexp2 : (1 : ℝ) / (4 * (2 : ℝ)) = 1 / 8 := by norm_num
    have hexp3 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    rw [hexp1, hexp2, hexp3] at hbound
    have hE_rpow :
        (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
            if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ^ (1 / 4 : ℝ) ≤
        (2 * C_sq) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) / Real.sqrt (Real.log Y) := by
      have h1 := Real.rpow_le_rpow hE_nn hE_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      refine h1.trans_eq ?_
      rw [Real.div_rpow (by positivity) (sq_nonneg _),
        Real.mul_rpow (by positivity) (sq_nonneg _)]
      have hYsq : (Y ^ 2) ^ (1 / 4 : ℝ) = Y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
      have hLsq : ((Real.log Y) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (Real.log Y) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogY_pos.le, Real.sqrt_eq_rpow]; norm_num
      rw [hYsq, hLsq]
    have hm_rpow : (m : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by norm_num : (0 : ℝ) ≤ 1 / 8)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast Y 2, ← Real.rpow_mul hYpos.le]
      norm_num
    have hlogN_nn : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
    have hlog_rpow : (Real.log (3 * N)) ^ (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * ell ^ (5 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlogN_nn hlogN (by norm_num : (0 : ℝ) ≤ 5 / 4)
      refine h1.trans_eq ?_
      exact Real.mul_rpow (by norm_num) hell_pos.le
    have hstep :
        2 * C6 * ell ^ τ *
          ((2 * C_sq) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) / Real.sqrt (Real.log Y)) *
          ((2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 4 : ℝ)) *
          ((2 : ℝ) ^ (5 / 4 : ℝ) * ell ^ (5 / 4 : ℝ)) =
        K1 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
      have hYadd : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ) = Y ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      have helladd : ell ^ τ * ell ^ (5 / 4 : ℝ) = ell ^ (τ + 5 / 4) := by
        rw [← Real.rpow_add hell_pos]
      dsimp [K1]
      calc
        2 * C6 * ell ^ τ *
            ((2 * C_sq) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) / Real.sqrt (Real.log Y)) *
            ((2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (5 / 4 : ℝ) * ell ^ (5 / 4 : ℝ))
            = (2 * C6 * (2 * C_sq) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ)) *
                (ell ^ τ * ell ^ (5 / 4 : ℝ)) * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ)) /
                Real.sqrt (Real.log Y) := by ring
        _ = _ := by rw [helladd, hYadd]
    have hmon :
        2 * C6 * ell ^ τ *
          (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
              if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ^ (1 / 4 : ℝ) *
          (m : ℝ) ^ (1 / 8 : ℝ) *
          (Real.log (3 * N)) ^ (5 / 4 : ℝ) ≤
        2 * C6 * ell ^ τ *
          ((2 * C_sq) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) / Real.sqrt (Real.log Y)) *
          ((2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 4 : ℝ)) *
          ((2 : ℝ) ^ (5 / 4 : ℝ) * ell ^ (5 / 4 : ℝ)) := by
      gcongr
    exact (hbound.trans hmon).trans_eq hstep
  · have hemp : prs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity

theorem main_theorem : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C7 : ℝ, 1 ≤ C7 ∧ ∀ τ : ℝ, 0 ≤ τ → ∀ M : ℕ, 2 ≤ M → Even M → ∀ Y : ℝ, 18 ≤ Y → Y ≤ Real.sqrt ((M : ℝ) / 8) → let ell := Real.log (3 * (M : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (Real.sqrt 2 * Y))).filter (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |R n1 - (n1 : ℝ) * S n1| > (n1 : ℝ) * ell ^ (-τ)) ∨ (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |R n2 - (n2 : ℝ) * S n2| > (n2 : ℝ) * ell ^ (-τ)) ∨ (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |R n3 - (n3 : ℝ) * S n3| > (n3 : ℝ) * ell ^ (-τ)))).card : ℝ) ≤ C7 * ell ^ (τ + 5/4) * Y ^ (3/4 : ℝ) / Real.sqrt (Real.log Y)) := by
  classical
  dsimp only
  obtain ⟨C6, hC6, hAddRaw⟩ := Conjectures.Goldbach.KcDeviationAdditiveStructure
  obtain ⟨C_sq, hCsq, hEnergy⟩ := PrimeSquareEnergy.prime_square_energy_bound
  have hAdd2 : ∀ (N0 ϑ : ℝ), 3 ≤ N0 → 0 < ϑ → ϑ ≤ 1 → ∀ (a0 d0 : ℤ) (m0 : ℕ),
      d0 ≠ 0 → 2 ≤ m0 →
      (∀ k : ℕ, k ∈ Finset.range m0 →
        N0 ≤ ((a0 + d0 * (k : ℤ) : ℤ) : ℝ) ∧ ((a0 + d0 * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N0) →
      ∀ S0 : Finset ℤ, S0.Nonempty →
      (∀ n ∈ S0, ∃ k : ℕ, k ∈ Finset.range m0 ∧ n = a0 + d0 * (k : ℤ)) →
      ((S0.filter (fun n : ℤ => Even n ∧ |RDef n - (n : ℝ) * SDef n| > ϑ * (n : ℝ))).card : ℝ) ≤
        2 * C6 * (1 / ϑ) *
          (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => S0),
              if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ^ (1 / (2 * (2 : ℝ))) *
          (m0 : ℝ) ^ (1 / (4 * (2 : ℝ))) *
          (Real.log (3 * N0)) ^ (1 + 1 / (2 * (2 : ℝ))) := by
    intro N0 ϑ hN0 hϑ0 hϑ1 a0 d0 m0 hd0 hm0 hAP S0 hS0_ne hS0_AP
    exact (hAddRaw N0 ϑ hN0 hϑ0 hϑ1 a0 d0 m0 hd0 hm0 hAP S0 hS0_ne hS0_AP).2 2 le_rfl
  let K1 : ℝ := 2 * C6 * (2 * C_sq) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ)
  let C7 : ℝ := 3 * K1
  have hC7_ge1 : 1 ≤ C7 := by
    have h1 : (1 : ℝ) ≤ (2 * C_sq) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ≤ 2 * C6 := by linarith
    have hK1_ge2 : (2 : ℝ) ≤ K1 := by
      dsimp [K1]
      have ha : (2 : ℝ) ≤ 2 * C6 * (2 * C_sq) ^ (1 / 4 : ℝ) := by nlinarith
      have hb : (2 : ℝ) ≤ 2 * C6 * (2 * C_sq) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) := by nlinarith
      nlinarith
    dsimp [C7]; linarith
  refine ⟨C7, hC7_ge1, ?_⟩
  intro τ hτ M hM2 hMeven Y hY18 hY_le_sqrt
  let ell : ℝ := Real.log (3 * (M : ℝ))
  let prs : Finset ℕ := (Finset.Icc 1 (Nat.floor (Real.sqrt 2 * Y))).filter
    (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt 2 * Y ∧ Nat.Prime r)
  have hYpos : 0 < Y := by linarith only [hY18]
  have hYsq_le : Y ^ 2 ≤ (M : ℝ) / 8 := by
    have h1 : Y ^ 2 ≤ (Real.sqrt ((M : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hYpos.le hY_le_sqrt 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have h8Ysq_le_M : 8 * Y ^ 2 ≤ (M : ℝ) := by linarith only [hYsq_le]
  have hM_ge_2592 : (2592 : ℝ) ≤ (M : ℝ) := by nlinarith only [hY18, h8Ysq_le_M]
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge_2592]
    exact_mod_cast this
  have hell_gt1 : 1 < ell := by
    dsimp [ell]
    have hexp1 : Real.exp 1 < 3 * (M : ℝ) := by linarith only [hM_ge_2592, Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  let Z : ℝ := Real.sqrt 2 * Y
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hZ_ge18 : 18 ≤ Z := by dsimp [Z]; nlinarith only [hY18, hsq2_ge1]
  have hZ_geY : Y ≤ Z := by dsimp [Z]; nlinarith only [hYpos, hsq2_ge1]
  have hZ_sq : Z ^ 2 = 2 * Y ^ 2 := by
    dsimp [Z]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith only [hY18])
  have hlogY_le_logZ : Real.log Y ≤ Real.log Z := Real.log_le_log hYpos hZ_geY
  let P : Finset ℕ := (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime
  have hprs_sub_P : prs ⊆ P := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrI, _, _, hrP⟩
    exact Finset.mem_filter.mpr ⟨hrI, hrP⟩
  have hE_P :
      (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤
      2 * C_sq * Y ^ 2 / (Real.log Y) ^ 2 := by
    have h1 := hEnergy Z hZ_ge18
    dsimp only at h1
    change (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤ _
    refine h1.trans ?_
    rw [hZ_sq]
    have hlogsq : (Real.log Y) ^ 2 ≤ (Real.log Z) ^ 2 :=
      pow_le_pow_left₀ hlogY_pos.le hlogY_le_logZ 2
    have hnum_eq : C_sq * (2 * Y ^ 2) = 2 * C_sq * Y ^ 2 := by ring
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogY_pos) hlogsq
  clear hAddRaw hEnergy
  let k0 : ℕ := Nat.ceil (Y ^ 2)
  let k1 : ℕ := Nat.floor (2 * Y ^ 2)
  have hk0_lo : Y ^ 2 ≤ (k0 : ℝ) := Nat.le_ceil (Y ^ 2)
  have hk0_hi : (k0 : ℝ) < Y ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg Y)
  have hk1_lo : 2 * Y ^ 2 - 1 < (k1 : ℝ) := Nat.sub_one_lt_floor (2 * Y ^ 2)
  have hk1_hi : (k1 : ℝ) ≤ 2 * Y ^ 2 := Nat.floor_le (by positivity)
  have hk0_add2_le_k1 : k0 + 2 ≤ k1 := by
    have hR : ((k0 + 2 : ℕ) : ℝ) ≤ (k1 : ℝ) := by push_cast; nlinarith only [hY18, hk0_hi, hk1_lo]
    exact_mod_cast hR
  let m : ℕ := k1 - k0 + 1
  have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
  have hm_le : (m : ℝ) ≤ 2 * Y ^ 2 := by
    have hcast : (m : ℝ) = (k1 : ℝ) - (k0 : ℝ) + 1 := by
      dsimp [m]
      rw [Nat.cast_add, Nat.cast_sub (by omega : k0 ≤ k1), Nat.cast_one]
    rw [hcast]
    nlinarith only [hY18, hk0_lo, hk1_hi]
  have hk_range_bounds : ∀ k ∈ Finset.range m,
      Y ^ 2 ≤ ((k0 + k : ℕ) : ℝ) ∧ ((k0 + k : ℕ) : ℝ) ≤ 2 * Y ^ 2 := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk_le : k0 + k ≤ k1 := by dsimp [m] at hk_lt; omega
    have h1 : (k0 : ℝ) ≤ ((k0 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k0 k
    have h2 : ((k0 + k : ℕ) : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hk_le
    exact ⟨hk0_lo.trans h1, h2.trans hk1_hi⟩
  have hr_sq_in_range : ∀ r ∈ prs,
      r ^ 2 - k0 ∈ Finset.range m ∧ (k0 : ℤ) + ((r ^ 2 - k0 : ℕ) : ℤ) = (r : ℤ) ^ 2 := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hr_lo, hr_hi, _⟩
    have hr_sq_lo : Y ^ 2 ≤ ((r ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ hYpos.le hr_lo 2
    have hr_sq_hi : ((r ^ 2 : ℕ) : ℝ) ≤ 2 * Y ^ 2 := by
      rw [Nat.cast_pow]
      have h1 : (r : ℝ) ^ 2 ≤ (Real.sqrt 2 * Y) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_hi 2
      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
    have hk0_le_r2 : k0 ≤ r ^ 2 := Nat.ceil_le.mpr hr_sq_lo
    have hr2_le_k1 : r ^ 2 ≤ k1 := Nat.le_floor hr_sq_hi
    refine ⟨Finset.mem_range.mpr (by dsimp [m]; omega), ?_⟩
    have hnat : k0 + (r ^ 2 - k0) = r ^ 2 := Nat.add_sub_of_le hk0_le_r2
    exact_mod_cast hnat
  -- Sequence 1: n1(r) = M * r^2
  have hB1 :
      ((prs.filter (fun r : ℕ =>
          let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2
          |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ))).card : ℝ) ≤
        K1 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
    have hstep := single_seq_bad_le
      (N := (M : ℝ) * Y ^ 2) (a := (M : ℤ) * (k0 : ℤ)) (d := (M : ℤ))
      (c0 := 0) (sgn := (M : ℤ)) (m := m) (prs := prs) (P := P)
      hC6 hCsq hAdd2 hE_P hprs_sub_P hτ hY18 hell_gt1
      (by nlinarith only [hM_ge_2592, hY18])
      (by
        have h1 : 3 * ((M : ℝ) * Y ^ 2) ≤ (3 * (M : ℝ)) ^ 2 := by nlinarith only [h8Ysq_le_M, hM_ge_2592]
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2)
      (by exact_mod_cast hM_pos.ne') hm_ge2 hm_le
      (fun k hk => by
        obtain ⟨hlo, hhi⟩ := hk_range_bounds k hk
        have heq : (((M : ℤ) * (k0 : ℤ) + (M : ℤ) * (k : ℤ) : ℤ) : ℝ) =
            (M : ℝ) * ((k0 + k : ℕ) : ℝ) := by push_cast; ring
        rw [heq]
        exact ⟨by nlinarith only [hlo, hM_ge_2592], by nlinarith only [hhi, hM_ge_2592]⟩)
      (by exact_mod_cast hM_pos.ne')
      (fun r hr => by
        obtain ⟨hk, heq⟩ := hr_sq_in_range r hr
        refine ⟨r ^ 2 - k0, hk, ?_⟩
        rw [zero_add, ← heq]; ring)
      (fun r _ => by
        rcases hMeven with ⟨t, ht⟩
        refine ⟨(t : ℤ) * (r : ℤ) ^ 2, ?_⟩
        have hMt : (M : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
        rw [zero_add, hMt]; ring)
    simpa only [zero_add] using hstep
  -- Sequence 2: n2(r) = M - 2 * r^2
  have hB2 :
      ((prs.filter (fun r : ℕ =>
          let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2
          |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ))).card : ℝ) ≤
        K1 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
    have hstep := single_seq_bad_le
      (N := (M : ℝ) / 2) (a := (M : ℤ) - 2 * (k0 : ℤ)) (d := (-2 : ℤ))
      (c0 := (M : ℤ)) (sgn := (-2 : ℤ)) (m := m) (prs := prs) (P := P)
      hC6 hCsq hAdd2 hE_P hprs_sub_P hτ hY18 hell_gt1
      (by linarith only [hM_ge_2592])
      (by
        have h1 : 3 * ((M : ℝ) / 2) ≤ 3 * (M : ℝ) := by linarith only [hM_ge_2592]
        have h2 : Real.log (3 * ((M : ℝ) / 2)) ≤ ell := Real.log_le_log (by positivity) h1
        linarith only [h2, hell_gt1])
      (by norm_num) hm_ge2 hm_le
      (fun k hk => by
        obtain ⟨hlo, hhi⟩ := hk_range_bounds k hk
        have heq : (((M : ℤ) - 2 * (k0 : ℤ) + (-2 : ℤ) * (k : ℤ) : ℤ) : ℝ) =
            (M : ℝ) - 2 * ((k0 + k : ℕ) : ℝ) := by push_cast; ring
        rw [heq]
        exact ⟨by linarith only [hhi, h8Ysq_le_M], by linarith only [hlo, sq_nonneg Y]⟩)
      (by norm_num)
      (fun r hr => by
        obtain ⟨hk, heq⟩ := hr_sq_in_range r hr
        refine ⟨r ^ 2 - k0, hk, ?_⟩
        rw [← heq]; ring)
      (fun r _ => by
        rcases hMeven with ⟨t, ht⟩
        refine ⟨(t : ℤ) - (r : ℤ) ^ 2, ?_⟩
        have hMt : (M : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
        rw [hMt]; ring)
    have hfilt :
        prs.filter (fun r : ℕ =>
          let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2
          |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ)) =
        prs.filter (fun r : ℕ =>
          let n : ℤ := (M : ℤ) + (-2 : ℤ) * (r : ℤ) ^ 2
          |RDef n - (n : ℝ) * SDef n| > (n : ℝ) * ell ^ (-τ)) := by
      apply Finset.filter_congr
      intro r _
      have heq : (M : ℤ) - 2 * (r : ℤ) ^ 2 = (M : ℤ) + (-2 : ℤ) * (r : ℤ) ^ 2 := by ring
      simp only [heq]
    rw [hfilt]
    exact hstep
  -- Sequence 3: n3(r) = M + 2 * r^2
  have hB3 :
      ((prs.filter (fun r : ℕ =>
          let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2
          |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ))).card : ℝ) ≤
        K1 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
    exact single_seq_bad_le
      (N := (M : ℝ)) (a := (M : ℤ) + 2 * (k0 : ℤ)) (d := (2 : ℤ))
      (c0 := (M : ℤ)) (sgn := (2 : ℤ)) (m := m) (prs := prs) (P := P)
      hC6 hCsq hAdd2 hE_P hprs_sub_P hτ hY18 hell_gt1
      (by linarith only [hM_ge_2592])
      (by change ell ≤ 2 * ell; linarith only [hell_gt1])
      (by norm_num) hm_ge2 hm_le
      (fun k hk => by
        obtain ⟨hlo, hhi⟩ := hk_range_bounds k hk
        have heq : (((M : ℤ) + 2 * (k0 : ℤ) + (2 : ℤ) * (k : ℤ) : ℤ) : ℝ) =
            (M : ℝ) + 2 * ((k0 + k : ℕ) : ℝ) := by push_cast; ring
        rw [heq]
        exact ⟨by linarith only [hlo, sq_nonneg Y], by linarith only [hhi, h8Ysq_le_M]⟩)
      (by norm_num)
      (fun r hr => by
        obtain ⟨hk, heq⟩ := hr_sq_in_range r hr
        refine ⟨r ^ 2 - k0, hk, ?_⟩
        rw [← heq]; ring)
      (fun r _ => by
        rcases hMeven with ⟨t, ht⟩
        refine ⟨(t : ℤ) + (r : ℤ) ^ 2, ?_⟩
        have hMt : (M : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
        rw [hMt]; ring)
  -- Union bound over the 3 sequences
  have hunion :
      (prs.filter (fun r : ℕ =>
        (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ)) ∨
        (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ)) ∨
        (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ)))).card ≤
      (prs.filter (fun r : ℕ =>
        let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ))).card +
      (prs.filter (fun r : ℕ =>
        let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ))).card +
      (prs.filter (fun r : ℕ =>
        let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ))).card := by
    have hsubU :
        prs.filter (fun r : ℕ =>
          (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ)) ∨
          (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ)) ∨
          (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ))) ⊆
        (prs.filter (fun r : ℕ =>
          let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ)) ∪
         prs.filter (fun r : ℕ =>
          let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ))) ∪
         prs.filter (fun r : ℕ =>
          let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ)) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrp, h1 | h2 | h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrp, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrp, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrp, h3⟩)
    calc
      _ ≤ _ := Finset.card_le_card hsubU
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hunionR :
      ((prs.filter (fun r : ℕ =>
        (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ)) ∨
        (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ)) ∨
        (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ)))).card : ℝ) ≤
      ((prs.filter (fun r : ℕ =>
        let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ))).card : ℝ) +
      ((prs.filter (fun r : ℕ =>
        let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ))).card : ℝ) +
      ((prs.filter (fun r : ℕ =>
        let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ))).card : ℝ) := by
    exact_mod_cast hunion
  change ((prs.filter (fun r : ℕ =>
        (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |RDef n1 - (n1 : ℝ) * SDef n1| > (n1 : ℝ) * ell ^ (-τ)) ∨
        (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |RDef n2 - (n2 : ℝ) * SDef n2| > (n2 : ℝ) * ell ^ (-τ)) ∨
        (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |RDef n3 - (n3 : ℝ) * SDef n3| > (n3 : ℝ) * ell ^ (-τ)))).card : ℝ) ≤
      C7 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y)
  have hC7_eq :
      C7 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) =
      3 * (K1 * ell ^ (τ + 5 / 4) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y)) := by
    dsimp [C7]; ring
  linarith only [hunionR, hB1, hB2, hB3, hC7_eq]

end KCSqShift

theorem Conjectures.Goldbach.KcDeviationSquaresPrimeShift : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C7 : ℝ, 1 ≤ C7 ∧ ∀ τ : ℝ, 0 ≤ τ → ∀ M : ℕ, 2 ≤ M → Even M → ∀ Y : ℝ, 18 ≤ Y → Y ≤ Real.sqrt ((M : ℝ) / 8) → let ell := Real.log (3 * (M : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (Real.sqrt 2 * Y))).filter (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |R n1 - (n1 : ℝ) * S n1| > (n1 : ℝ) * ell ^ (-τ)) ∨ (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |R n2 - (n2 : ℝ) * S n2| > (n2 : ℝ) * ell ^ (-τ)) ∨ (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |R n3 - (n3 : ℝ) * S n3| > (n3 : ℝ) * ell ^ (-τ)))).card : ℝ) ≤ C7 * ell ^ (τ + 5/4) * Y ^ (3/4 : ℝ) / Real.sqrt (Real.log Y)) := by
  exact KCSqShift.main_theorem
