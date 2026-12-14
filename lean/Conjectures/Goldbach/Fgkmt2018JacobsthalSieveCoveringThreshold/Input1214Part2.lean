import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1214Part1

namespace FgkmtInput1214
noncomputable section
namespace OMA_FGKMT_H4
open Finset Real MeasureTheory
open Filter (Tendsto atTop eventually_ge_atTop)
open scoped BigOperators Classical
open Nat (Coprime totient_mul totient_prime totient_pos totient_one totient_le coprime_prod_left_iff coprime_prod_right_iff coprime_primes mul_div_cancel' div_pos div_dvd_of_dvd div_dvd_div floor_le le_floor mem_divisors mem_primesLE mem_primeFactors cast_prod cast_sub cast_one cast_zero cast_mul sub_le lcm_pos prime_two zero_le mod_lt)
open Fintype (card_coe card_prod mem_piFinset)
open Real (log_two_lt_d9 log_two_gt_d9 volume_Ioo norm_eq_abs)
lemma Ἆ {ι : Type*} [Fintype ι] [ć ι]
    {K R : ℕ} (M : Ŏ K) (a : (ι → ℕ) → ℝ) :
    let S := Ŀ ι K R
    let y : (ι → ℕ) → ℝ := λ v ↦
      (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ S.filter (λ d ↦ ∀ i, v i ∣ d i), a d / M.f (∏ i, d i)
    let rowP : (ι × ι → ℕ) → (ι → ℕ) := λ t i ↦ ∏ j, t (i, j)
    let colP : (ι × ι → ℕ) → (ι → ℕ) := λ t j ↦ ∏ i, t (i, j)
    let offDiag : Ξ (ι × ι) := univ.filter (λ p : ι × ι ↦ p.1 ≠ p.2)
    (∑ d ∈ S, ∑ e ∈ S, if (∀ i j : ι, i ≠ j → Coprime (d i) (e j)) then
        a d * a e / M.f (∏ i, Nat.lcm (d i) (e i)) else 0) =
      ∑ t ∈ (Ŀ (ι × ι) K R).filter (λ t ↦ rowP t ∈ S ∧ colP t ∈ S),
        (1 / ∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2) *
          y (rowP t) * y (colP t) := by
  intro S y rowP colP offDiag
  set h := Ŀ (ι × ι) K R
  have l : ∀ t : ι × ι → ℕ, ∏ p : ι × ι, t p = ∏ i, rowP t i := λ t ↦ Fintype.prod_prod_type t
  have δ : ∀ t : ι × ι → ℕ, ∏ p : ι × ι, t p = ∏ j, colP t j := λ t ↦ Fintype.prod_prod_type_right t
  have J : ∀ d ∈ S, ∀ e ∈ S,
      (if (∀ i j : ι, i ≠ j → Coprime (d i) (e j)) then a d * a e / M.f (∏ i, Nat.lcm (d i) (e i)) else 0) =
      ∑ t ∈ h.filter (λ t ↦ (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)),
        (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) * (a d / M.f (∏ i, d i)) * (a e / M.f (∏ i, e i)) := λ d T e P ↦ by
    obtain ⟨q, m, c, G⟩ := ļ T; obtain ⟨B, β, z, _⟩ := ļ P
    let ψ := Æ (λ p : ι × ι ↦ (Nat.gcd (d p.1) (e p.2)).divisors)
    have h5 : ψ = h.filter (λ t ↦ (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)) := by
      ext t; simp only [ψ, h, Ŀ, ě, đ, ġ, mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · intro ρ
        have ω := (Ľ univ e (λ j _ ↦ B j)).mp β
        have A := (Ľ univ d (λ i _ ↦ q i)).mp m
        have θ : ∀ i, rowP t i ∣ d i := λ i ↦ œ univ _ _
          (λ j₁ _ j₂ _ o ↦ ((ω.2 j₁ (ß _) j₂ (ß _) o).coprime_dvd_left (ρ (i, j₁)).1.2).coprime_dvd_right (ρ (i, j₂)).1.2) λ j _ ↦ (ρ (i, j)).1.1
        have χ : ∀ j, colP t j ∣ e j := λ j ↦ œ univ _ _
          (λ i₁ _ i₂ _ o ↦ ((A.2 i₁ (ß _) i₂ (ß _) o).coprime_dvd_left (ρ (i₁, j)).1.1).coprime_dvd_right (ρ (i₂, j)).1.1) λ i _ ↦ (ρ (i, j)).1.2
        have w : (∏ p, t p) ∣ (∏ i, d i) := (l t).symm ▸ ù _ _ λ i _ ↦ θ i
        have F : 0 < ∏ i, d i := prod_pos λ i _ ↦ q i
        exact ⟨⟨λ p ↦ ⟨Nat.pos_of_dvd_of_pos (ρ p).1.1 (q p.1), (Â (q p.1) (ρ p).1.1).trans ((Â F (à d (ß p.1))).trans G)⟩,
          m.squarefree_of_dvd w, c.coprime_dvd_left w, (Â F w).trans G⟩, θ, χ⟩
      · rintro ⟨_, θ, χ⟩ p
        exact ⟨⟨(à (λ j ↦ t (p.1, j)) (ß p.2)).trans (θ p.1),
          (à (λ i ↦ t (i, p.2)) (ß p.1)).trans (χ p.2)⟩, (Nat.gcd_pos_of_pos_left _ (q p.1)).ne'⟩
    have U : ∑ t ∈ ψ, (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) =
        if ∀ i j : ι, i ≠ j → Coprime (d i) (e j) then ∏ i, M.f (Nat.gcd (d i) (e i)) else 0 := by
      rw [á rfl λ t _ ↦ show (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) =
        ∏ p : ι × ι, if p.1 = p.2 then M.g (t p) else (Θ (t p) : ℝ) by
          rw [ū]; congr 1
          · exact â rfl λ _ _ ↦ by simp
          · exact â rfl λ p W ↦ by simp [(Ë W).2],
        ← prod_univ_sum (t := λ p : ι × ι ↦ (Nat.gcd (d p.1) (e p.2)).divisors) (f := λ p u ↦ if p.1 = p.2 then M.g u else (Θ u : ℝ)),
        ū]
      rw [prod_congr (s₁ := univ) rfl λ i _ ↦ show (∑ u ∈ (Nat.gcd (d i) (e i)).divisors, if (i, i).1 = (i, i).2 then M.g u else (Θ u : ℝ)) = M.f (Nat.gcd (d i) (e i)) by
          simp only [↓reduceIte]; have w := (Ä (d i) (e i)).trans (à d (ß i))
          exact (M.fg _ (m.squarefree_of_dvd w) (c.coprime_dvd_left w)).symm]
      rw [prod_congr (s₁ := offDiag) rfl λ p W ↦ show (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then M.g u else (Θ u : ℝ)) =
          if Coprime (d p.1) (e p.2) then 1 else 0 by simp only [(Ë W).2, ↓reduceIte]; exact Œ _]
      by_cases hcr : ∀ i j : ι, i ≠ j → Coprime (d i) (e j)
      · rw [ite_eq_left hcr, prod_eq_one λ p W ↦ ite_eq_left (hcr p.1 p.2 (Ë W).2), Ğ]
      · rw [ite_eq_right hcr]; push Not at hcr; obtain ⟨i, j, o, h8⟩ := hcr
        rw [prod_eq_zero (Ì ⟨ß (i, j), o⟩) (ite_eq_right h8), ğ]
    rw [← h5, ← ē, ← ē, U]; split_ifs with hcr
    · have b : (∏ i, M.f (Nat.gcd (d i) (e i))) * M.f (∏ i, Nat.lcm (d i) (e i)) = M.f (∏ i, d i) * M.f (∏ i, e i) := by
        have A := (Ľ univ d λ k _ ↦ q k).mp m
        have ω := (Ľ univ e λ k _ ↦ B k).mp β
        have σ : Squarefree (∏ i, Nat.lcm (d i) (e i)) :=
          (Ľ univ (λ i ↦ Nat.lcm (d i) (e i)) λ i _ ↦ lcm_pos (q i) (B i)).mpr
            ⟨λ i _ ↦ by
              rw [Ĺ]; intro s H k6
              have Q : d i ≠ 0 := by have := q i; omega
              have O : e i ≠ 0 := by have := B i; omega
              have D := (H.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero Q O)).mp (by rwa [sq])
              rw [Nat.factorization_lcm Q O] at D
              have hl : ∀ {n : ℕ}, n ≠ 0 → Squarefree n → n.factorization s ≤ 1 := λ hn h7 ↦ by
                by_contra X; exact H.not_isUnit (h7 s (by rw [← sq]; exact (H.pow_dvd_iff_le_factorization hn).mpr (by omega)))
              have := hl Q (A.1 i (ß _)); have := hl O (ω.1 i (ß _))
              change max ((d i).factorization s) ((e i).factorization s) ≥ 2 at D; omega,
            λ i _ j _ o ↦ ((((A.2 i (ß _) j (ß _) o).mul_right (hcr i j o)).coprime_dvd_right (Ã _ _)).mul_left
              (((hcr j i o.symm).symm.mul_right (ω.2 i (ß _) j (ß _) o)).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)⟩
        have κ : (∏ i, Nat.lcm (d i) (e i)).Coprime K := û λ i _ ↦
          ((c.coprime_dvd_left (à d (ß i))).mul_left (z.coprime_dvd_left (à e (ß i)))).coprime_dvd_left (Ã _ _)
        rw [M.ἣ univ _ σ κ, M.ἣ univ d m c, M.ἣ univ e β z, ← ī, ← ī]
        refine â rfl λ i _ ↦ ?_
        have C := m.squarefree_of_dvd (à d (ß i)); have N := β.squarefree_of_dvd (à e (ß i))
        have φ := c.coprime_dvd_left (à d (ß i)); have E := z.coprime_dvd_left (à e (ß i))
        set r := Nat.gcd (d i) (e i); set ξ := d i / r; set ν := e i / r
        have α : r * ξ = d i := ë (Ä _ _)
        have ε : r * ν = e i := ë (Å _ _)
        have υ : Nat.lcm (d i) (e i) = r * (ξ * ν) :=
          Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (e i) (q i)) (by
            have hm : r * Nat.lcm (d i) (e i) = d i * e i := Nat.gcd_mul_lcm (d i) (e i)
            change r * Nat.lcm (d i) (e i) = r * (r * (ξ * ν)); rw [hm, ← α, ← ε]; ring)
        have η : Squarefree (ξ * ν) := Nat.squarefree_mul_iff.mpr
          ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (q i)), C.squarefree_of_dvd (α ▸ Ą _ _), N.squarefree_of_dvd (ε ▸ Ą _ _)⟩
        have x : (ξ * ν).Coprime K := (φ.coprime_dvd_left (α ▸ Ą _ _)).mul_left (E.coprime_dvd_left (ε ▸ Ą _ _))
        have τ : Squarefree (r * (ξ * ν)) := Nat.squarefree_mul_iff.mpr
          ⟨(ϕ (α.symm ▸ C)).1.mul_right (ϕ (ε.symm ▸ N)).1, C.squarefree_of_dvd (α ▸ ą _ _), η⟩
        rw [υ, M.fmul _ _ τ ((φ.coprime_dvd_left (α ▸ ą _ _)).mul_left x), M.fmul _ _ η x,
          ← α, ← ε, M.fmul _ _ (α.symm ▸ C) (α.symm ▸ φ), M.fmul _ _ (ε.symm ▸ N) (ε.symm ▸ E)]; ring
      have h4 := (M.fpos _ m c).ne'; have h3 := (M.fpos _ β z).ne'
      have L : M.f (∏ i, Nat.lcm (d i) (e i)) ≠ 0 := λ h0 ↦ mul_ne_zero h4 h3 (by rw [h0, ğ] at b; exact b.symm)
      field_simp [h4, h3, L]; linear_combination a d * a e * b.symm
    · simp
  rw [á rfl λ d T ↦ á rfl λ e P ↦ J d T e P]
  trans ∑ t ∈ h, ∑ d ∈ S, ∑ e ∈ S,
      if (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j) then
        (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) * (a d / M.f (∏ i, d i)) * (a e / M.f (∏ i, e i)) else 0
  · simp_rw [Ĕ]; simp_rw [sum_comm (s := S) (t := h)]
  trans ∑ t ∈ h.filter (λ t ↦ rowP t ∈ S ∧ colP t ∈ S),
      (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) *
        (∑ d ∈ S.filter (λ d ↦ ∀ i, rowP t i ∣ d i), a d / M.f (∏ i, d i)) *
        (∑ e ∈ S.filter (λ e ↦ ∀ j, colP t j ∣ e j), a e / M.f (∏ i, e i))
  · rw [Ĕ]; refine á rfl λ t ρ ↦ ?_
    obtain ⟨V, _, _, _⟩ := ļ ρ
    by_cases hrc : rowP t ∈ S ∧ colP t ∈ S
    · rw [ite_eq_left hrc, Ĕ, Ĕ, Ĩ, ē, Ē]
      refine á rfl λ d _ ↦ by rw [← Ĩ, Ē]; exact á rfl λ e _ ↦ by by_cases T : ∀ i, rowP t i ∣ d i <;> by_cases P : ∀ j, colP t j ∣ e j <;> simp [T, P]
    · rw [ite_eq_right hrc]; refine sum_eq_zero λ d T ↦ sum_eq_zero λ e P ↦ ite_eq_right λ ⟨h1, h2⟩ ↦ hrc
        ⟨Ŕ T λ i ↦ ⟨ϰ (prod_ne_zero_iff.mpr λ j _ ↦ by have := V (i, j); omega), h1 i⟩,
         Ŕ P λ j ↦ ⟨ϰ (prod_ne_zero_iff.mpr λ i _ ↦ by have := V (i, j); omega), h2 j⟩⟩
  refine á rfl λ t ρ ↦ ?_
  obtain ⟨_, ζ, γ, _⟩ := ļ (Ë ρ).1
  have X : M.g (∏ p, t p) = (∏ i, M.g (t (i, i))) * ∏ p ∈ offDiag, M.g (t p) := by rw [M.Ἕ univ t ζ γ, ū]
  have Z : ∏ i, M.g (t (i, i)) ≠ 0 := prod_ne_zero_iff.mpr λ i _ ↦ (M.gpos _ (ζ.squarefree_of_dvd (à t (ß (i, i)))) (γ.coprime_dvd_left (à t (ß (i, i))))).ne'
  have Y : ∏ p ∈ offDiag, M.g (t p) ≠ 0 := prod_ne_zero_iff.mpr λ p _ ↦ (M.gpos _ (ζ.squarefree_of_dvd (à t (ß p))) (γ.coprime_dvd_left (à t (ß p)))).ne'
  dsimp only [y]; rw [← l t, ← δ t, X, Ĭ, ĭ]
  set S1 := ∑ d ∈ S.filter (λ d ↦ ∀ i, rowP t i ∣ d i), a d / M.f (∏ i, d i)
  set S2 := ∑ e ∈ S.filter (λ e ↦ ∀ j, colP t j ∣ e j), a e / M.f (∏ i, e i)
  have h1 : (Θ (∏ p, t p) : ℝ) * ((∏ i, M.g (t (i, i))) * ∏ p ∈ offDiag, M.g (t p)) * S1 *
      ((Θ (∏ p, t p) : ℝ) * ((∏ i, M.g (t (i, i))) * ∏ p ∈ offDiag, M.g (t p)) * S2) =
      (∏ i, M.g (t (i, i))) ^ 2 * (∏ p ∈ offDiag, M.g (t p)) ^ 2 * S1 * S2 := by
    linear_combination (∏ i, M.g (t (i, i))) ^ 2 * (∏ p ∈ offDiag, M.g (t p)) ^ 2 * S1 * S2 * Ŝ ζ
  rw [mul_assoc _ ((Θ (∏ p, t p) : ℝ) * _ * S1), h1]; field_simp [Z, Y]
lemma Š {ι : Type*} [Fintype ι] [ć ι]
    {K R : ℕ} (r : 1 ≤ R) (M : Ŏ K) (c Y : (ι → ℕ) → ℝ)
    (b : ℝ) (o : 0 ≤ b)
    (m : ∀ u ∈ Ŀ ι K R, 0 ≤ Y u)
    (a : ∀ u ∈ Ŀ ι K R, ∀ v ∈ Ŀ ι K R, (∀ i, u i ∣ v i) → Y v ≤ Y u)
    (l : ∀ v ∈ Ŀ ι K R,
      |(Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ (Ŀ ι K R).filter (λ d ↦ ∀ i, v i ∣ d i), c d / M.f (∏ i, d i)| ≤ b * Y v) :
    let S := Ŀ ι K R
    let y : (ι → ℕ) → ℝ := λ v ↦
      (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ S.filter (λ d ↦ ∀ i, v i ∣ d i), c d / M.f (∏ i, d i)
    |(∑ d ∈ S, ∑ e ∈ S, if (∀ i j : ι, i ≠ j → Coprime (d i) (e j)) then
        c d * c e / M.f (∏ i, Nat.lcm (d i) (e i)) else 0) -
      ∑ u ∈ S, (y u) ^ 2 / M.g (∏ i, u i)| ≤
      b ^ 2 * ((∑ n ∈ ŀ K R, (1 : ℝ) / (M.g n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1) *
        ∑ u ∈ S, (Y u) ^ 2 / M.g (∏ i, u i) := by
  intro S y
  set ψ := Ŀ (ι × ι) K R
  set z : (ι × ι → ℕ) → (ι → ℕ) := λ t i ↦ ∏ j, t (i, j)
  set δ : (ι × ι → ℕ) → (ι → ℕ) := λ t j ↦ ∏ i, t (i, j)
  set w : Ξ (ι × ι) := univ.filter (λ p : ι × ι ↦ p.1 ≠ p.2)
  rw [Ἆ M c]
  set κ := ψ.filter (λ t ↦ z t ∈ S ∧ δ t ∈ S)
  set θ := κ.filter (λ t ↦ ¬ ∀ p ∈ w, t p = 1)
  have Q : ∑ t ∈ κ.filter (λ t ↦ ∀ p ∈ w, t p = 1), (1 / ∏ i, M.g (t (i, i))) *
        (∏ p ∈ w, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2) * y (z t) * y (δ t) =
      ∑ u ∈ S, (y u) ^ 2 / M.g (∏ i, u i) := by
    symm; refine sum_nbij (λ u p ↦ if p.1 = p.2 then u p.1 else 1) ?_ ?_ ?_ ?_
    · intro u W; obtain ⟨V, α, x, D⟩ := ļ W
      have P : ∏ p : ι × ι, (if p.1 = p.2 then u p.1 else 1) = ∏ i, u i := by rw [ū, prod_eq_one λ p A ↦ ite_eq_right (Ë A).2]; simp
      refine Ì ⟨Ì ⟨?_, by simpa [z] using W, by simpa [δ] using W⟩, λ p A ↦ ite_eq_right (Ë A).2⟩
      simp only [ψ, Ŀ, đ, ě]
      refine ⟨λ p ↦ ?_, P.symm ▸ α, P.symm ▸ x, P.symm ▸ D⟩
      split_ifs; exact Î ⟨V _, (Â (prod_pos λ k _ ↦ V k) (à u (ß _))).trans D⟩; exact Î ⟨le_rfl, r⟩
    · intro _ _ _ _ C; funext i; simpa using congrFun C (i, i)
    · intro t G; obtain ⟨O, τ⟩ := Ë G; obtain ⟨_, β, _⟩ := Ë O
      have ρ : z t = λ i ↦ t (i, i) := funext λ i ↦ by
        dsimp only [z]; rw [← mul_prod_erase univ _ (ß i), prod_eq_one λ j hj ↦ τ (i, j) (Ì ⟨ß _, (Ñ hj).1.symm⟩), Ğ]
      refine ⟨λ i ↦ t (i, i), mem_coe.mpr (ρ ▸ β), funext λ p ↦ ?_⟩
      dsimp only; by_cases h : p.1 = p.2
      · rw [ite_eq_left h, ← Prod.eta p, h]
      · rw [ite_eq_right h, τ p (Ì ⟨ß _, h⟩)]
    · intro u W; obtain ⟨_, α, x, _⟩ := ļ W
      have ho : ∏ p ∈ w, (Θ (if p.1 = p.2 then u p.1 else 1) : ℝ) / (M.g (if p.1 = p.2 then u p.1 else 1)) ^ 2 = 1 :=
        prod_eq_one λ p A ↦ by simp [(Ë A).2, M.g1]
      dsimp only [z, δ]; simp only [prod_ite_eq, prod_ite_eq', ß, ↓reduceIte, ho, M.Ἕ univ u α x]; ring
  rw [← ý κ (λ t ↦ ∀ p ∈ w, t p = 1), Q, add_sub_cancel_left]
  let diagU (t : ι × ι → ℕ) (i : ι) := t (i, i); let offV (t : ι × ι → ℕ) (p : w) := t p.1
  let ω := (Æ (λ _ : w ↦ ŀ K R)).erase (λ _ ↦ 1)
  have υ : ∀ t ∈ θ, (diagU t, offV t) ∈ S ×ˢ ω := λ t G ↦ by
    obtain ⟨O, Z⟩ := Ë G; obtain ⟨N, β, _⟩ := Ë O; obtain ⟨J, ξ, L, X⟩ := ļ N
    exact Ð ⟨Ŕ β λ i ↦ ⟨J (i, i), à (λ j ↦ t (i, j)) (ß i)⟩,
      Ò ⟨λ h1 ↦ Z λ p A ↦ congrFun h1 ⟨p, A⟩, Ê λ p ↦ Ì
        ⟨Î ⟨J p.1, (Â (prod_pos λ q _ ↦ J q) (à t (ß p.1))).trans X⟩,
          ξ.squarefree_of_dvd (à t (ß p.1)), L.coprime_dvd_left (à t (ß p.1))⟩⟩⟩
  have h0 : ĉ (λ t ↦ (diagU t, offV t)) (θ : Set _) := λ _ _ _ _ C ↦ funext λ p ↦ by
    by_cases h : p.1 = p.2
    · rw [← Prod.eta p, h]; exact congrFun (Ć Prod.fst C) p.2
    · exact congrFun (Ć Prod.snd C) ⟨p, Ì ⟨ß _, h⟩⟩
  let F : (ι → ℕ) × (w → ℕ) → ℝ := λ U ↦ (b ^ 2 * (Y U.1) ^ 2 / M.g (∏ i, U.1 i)) * ∏ p : w, (1 : ℝ) / (M.g (U.2 p)) ^ 2
  have ν : ∀ t ∈ θ, |(1 / ∏ i, M.g (t (i, i))) * (∏ p ∈ w, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2) * y (z t) * y (δ t)| ≤ F (diagU t, offV t) := λ t G ↦ by
    obtain ⟨N, β, χ⟩ := Ë (Ë G).1; obtain ⟨_, ξ, _, _⟩ := ļ N
    have B : diagU t ∈ S := (Ï (υ t G)).1; obtain ⟨_, α, x, _⟩ := ļ B
    have ε : |∏ p ∈ w, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2| ≤ ∏ p : w, (1 : ℝ) / (M.g (offV t p)) ^ 2 := by
      rw [abs_prod, univ_eq_attach, ← prod_attach w]
      refine è (λ _ _ ↦ ï _) λ p _ ↦ ?_
      rw [ħ, ÿ (í (M.g (t p.1))), Γ (ξ.squarefree_of_dvd (à t (ß p.1)))]
      push_cast; simp [offV]
    have γ : 0 < ∏ i, M.g (t (i, i)) := by rw [← M.Ἕ univ (diagU t) α x]; exact M.gpos _ α x
    have h2 := (l _ β).trans (Ü (a _ B _ β λ i ↦ à (λ j ↦ t (i, j)) (ß i)) o)
    have h3 := (l _ χ).trans (Ü (a _ B _ χ λ j ↦ à (λ i ↦ t (i, j)) (ß j)) o)
    have σ : |y (z t) * y (δ t)| ≤ b ^ 2 * (Y (diagU t)) ^ 2 := by
      rw [Ħ]; exact (é h2 h3 (ï _) (ä o (m _ B))).trans_eq (by ring)
    rw [mul_assoc _ (y (z t)), Ħ, Ħ, abs_of_pos (one_div_pos.mpr γ)]
    refine (é (Ü ε (one_div_pos.mpr γ).le) σ (ï _)
      (ä (one_div_pos.mpr γ).le (æ λ _ _ ↦ by positivity))).trans_eq ?_
    dsimp only [F]; rw [← M.Ἕ univ (diagU t) α x]; ring
  have η : ∑ v ∈ ω, ∏ p : w, (1 : ℝ) / (M.g (v p)) ^ 2 =
      (∑ n ∈ ŀ K R, (1 : ℝ) / (M.g n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1 := by
    have ζ : Fintype.card w = Fintype.card ι * (Fintype.card ι - 1) := by
      rw [card_coe]
      have E := card_filter_add_card_filter_not (s := (univ : Ξ (ι × ι))) (λ p : ι × ι ↦ p.1 = p.2)
      have φ : (univ.filter (λ p : ι × ι ↦ p.1 = p.2)).card = Fintype.card ι := by
        symm; exact card_bij (λ i _ ↦ (i, i)) (λ _ _ ↦ by simp) (λ _ _ _ _ h ↦ (Prod.mk.inj h).1)
          (λ p A ↦ by simp only [đ, ß, ĵ] at A; exact ⟨p.1, ß _, Prod.ext rfl A⟩)
      rw [Ě, card_prod, φ] at E; change Fintype.card ι + w.card = Fintype.card ι * Fintype.card ι at E
      have := Nat.mul_sub_left_distrib (Fintype.card ι) (Fintype.card ι) 1; rw [Ğ] at this; omega
    have T : (λ _ : w ↦ 1) ∈ Æ (λ _ : w ↦ ŀ K R) :=
      Ê λ _ ↦ Ì ⟨Î ⟨le_rfl, r⟩, squarefree_one, Nat.coprime_one_left _⟩
    rw [sum_erase_eq_sub T, ← prod_univ_sum (t := λ _ : w ↦ ŀ K R) (f := λ _ n ↦ (1 : ℝ) / (M.g n) ^ 2), ģ, Ě, ζ]; simp [M.g1]
  refine (ì _ _).trans ((ç ν).trans ((sum_image (f := F) h0).symm.trans_le ?_))
  refine (Ú (λ U H ↦ by obtain ⟨t, G, rfl⟩ := mem_image.mp H; exact υ t G) λ U H _ ↦ by
    obtain ⟨_, α, x, _⟩ := ļ (Ï H).1
    exact ä (ã (ä (í _) (í _)) (M.gpos _ α x).le) (æ λ _ _ ↦ by positivity)).trans_eq ?_
  dsimp only [F]; simp_rw [sum_product, ← Ē]; rw [← ē, η,
    show ∑ u ∈ S, b ^ 2 * (Y u) ^ 2 / M.g (∏ i, u i) = b ^ 2 * ∑ u ∈ S, (Y u) ^ 2 / M.g (∏ i, u i) by rw [mul_sum]; exact á rfl λ _ _ ↦ by ring]
  exact mul_right_comm _ _ _
lemma Ů {ι : Type*} [Fintype ι] [ć ι] {K R : ℕ}
    (M : Ŏ K) (y : (ι → ℕ) → ℝ) :
    let S := Ŀ ι K R
    let lam : (ι → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * M.f (∏ i, d i) *
      ∑ w ∈ S.filter (λ w ↦ ∀ i, d i ∣ w i), y w / M.g (∏ i, w i)
    ∀ v ∈ S, (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ S.filter (λ d ↦ ∀ i, v i ∣ d i), lam d / M.f (∏ i, d i) = y v := by
  intro S lam v δ
  obtain ⟨γ, e, n, _⟩ := ļ δ
  set s := S.filter (λ w ↦ ∀ i, v i ∣ w i)
  have x : ∑ d ∈ s, lam d / M.f (∏ i, d i) =
      ∑ w ∈ s, (y w / M.g (∏ i, w i)) * ∑ d ∈ S.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)), (Θ (∏ i, d i) : ℝ) := by
    rw [á rfl λ d η ↦ show lam d / M.f (∏ i, d i) = ∑ w ∈ s, if ∀ i, d i ∣ w i then (y w / M.g (∏ i, w i)) * (Θ (∏ i, d i) : ℝ) else 0 by
      obtain ⟨ζ, b⟩ := Ë η; obtain ⟨_, α, o, _⟩ := ļ ζ
      dsimp only [lam]; rw [mul_div_right_comm, mul_div_cancel_right₀ _ (M.fpos _ α o).ne', Ē, ← sum_filter]
      exact á (by ext w; simp only [s, mem_filter]; exact ⟨λ ⟨l, a⟩ ↦ ⟨⟨l, λ i ↦ (b i).trans (a i)⟩, a⟩, λ ⟨⟨l, _⟩, a⟩ ↦ ⟨l, a⟩⟩) λ _ _ ↦ by ring,
      Ĳ]
    exact á rfl λ w _ ↦ by rw [← Ĕ, Ē]; exact á (by ext d; simp [s, mem_filter, and_assoc]) λ _ _ ↦ rfl
  have c : ∀ w ∈ s, (∑ d ∈ S.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)), (Θ (∏ i, d i) : ℝ)) =
      if w = v then (Θ (∏ i, v i) : ℝ) else 0 := λ w l ↦ by
    obtain ⟨u, m⟩ := Ë l; obtain ⟨_, t, _, _⟩ := ļ u
    have r : (∏ i, v i) * (∏ i, w i / v i) = ∏ i, w i := by rw [← ī]; exact â rfl λ i _ ↦ ë (m i)
    have q := ϕ (r.symm ▸ t)
    have β : ∑ d ∈ S.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)), (Θ (∏ i, d i) : ℝ) =
        (Θ (∏ i, v i) : ℝ) * ∑ k ∈ (∏ i, w i / v i).divisors, (Θ k : ℝ) := by
      rw [← ŕ δ u m (λ k ↦ (Θ k : ℝ)), Ē]
      refine á rfl λ d η ↦ ?_; obtain ⟨_, b, a⟩ := Ë η
      have p : ∏ i, d i = (∏ i, v i) * ∏ i, (d i / v i) := by rw [← ī]; exact â rfl λ i _ ↦ (ë (b i)).symm
      rw [p, Δ (q.1.coprime_dvd_right (ù _ _ λ i _ ↦ div_dvd_div (b i) (a i)))]; push_cast; rfl
    rw [β, Œ]
    by_cases hwe : w = v
    · subst hwe; rw [ite_eq_left (prod_eq_one λ i _ ↦ Nat.div_self (γ i)), ite_eq_left rfl, Ğ]
    · have z : ∏ i, w i / v i ≠ 1 := λ κ ↦ hwe (funext λ i ↦ by
        have θ : w i / v i = 1 := Nat.eq_one_of_dvd_one (κ ▸ à (λ j ↦ w j / v j) (ß i))
        rw [← ë (m i), θ, Ğ])
      rw [ite_eq_right z, ite_eq_right hwe, ğ]
  rw [x, á rfl λ w l ↦ by rw [c w l], sum_eq_single v (λ _ _ ε ↦ by rw [ite_eq_right ε, mul_zero]) λ h ↦ (h (Ì ⟨δ, λ _ ↦ dvd_rfl⟩)).elim, ite_eq_left rfl]
  rw [show (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) * (y v / M.g (∏ i, v i) * (Θ (∏ i, v i) : ℝ)) =
    (Θ (∏ i, v i) : ℝ) ^ 2 * (M.g (∏ i, v i) * (y v / M.g (∏ i, v i))) by ring, Ŝ e, ĝ, mul_div_cancel₀ _ (M.gpos _ e n).ne']
lemma Ἑ {r K R : ℕ} (c : Ψ r) (y : (Ψ r → ℕ) → ℝ)
    (a : ∀ w ∈ Ŀ (Ψ r) K R, 0 ≤ y w)
    (b : ∀ u ∈ Ŀ (Ψ r) K R, ∀ w ∈ Ŀ (Ψ r) K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := Ŀ (Ψ r) K R
    let D0 := Ŀ {i : Ψ r // i ≠ c} K R
    let Z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ c v w0 ∈ D), y (Ļ c v w0) / w0.totient
    (∀ u ∈ D0, 0 ≤ Z u) ∧ (∀ u ∈ D0, ∀ v ∈ D0, (∀ i, u i ∣ v i) → Z v ≤ Z u) := by
  intro D D0 Z
  refine ⟨λ _ _ ↦ å λ w0 d ↦ ã (a _ (Ë d).2) (Á _), λ u k v _ f ↦ ?_⟩
  have e : (Icc 1 R).filter (λ w0 ↦ Ļ c v w0 ∈ D) ⊆ (Icc 1 R).filter (λ w0 ↦ Ļ c u w0 ∈ D) := λ w0 d ↦ by
    obtain ⟨j, g⟩ := Ë d
    refine Ì ⟨j, Ŕ g λ i ↦ ?_⟩
    dsimp only [Ļ]; split_ifs with h; exact ⟨(Í j).1, dvd_rfl⟩; exact ⟨(ļ k).1 ⟨i, h⟩, f ⟨i, h⟩⟩
  exact (ç λ w0 d ↦ Ý
    (b _ (Ë (e d)).2 _ (Ë d).2 λ i ↦ by dsimp only [Ļ]; split_ifs with h; exact dvd_rfl; exact f ⟨i, h⟩) (Á _)).trans
    (Ú e λ w0 d _ ↦ ã (a _ (Ë d).2) (Á _))
lemma Ἂ {r K j R : ℕ} (x : 4 ≤ j) (o : 1 ≤ R)
    (e : ∀ p : ℕ, p.Prime → p ≤ j → p ∣ K)
    (c : Ψ r) (y : (Ψ r → ℕ) → ℝ)
    (l : ∀ w ∈ Ŀ (Ψ r) K R, 0 ≤ y w)
    (g : ∀ u ∈ Ŀ (Ψ r) K R, ∀ w ∈ Ŀ (Ψ r) K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := Ŀ (Ψ r) K R
    let D0 := Ŀ {i : Ψ r // i ≠ c} K R
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦
      (Θ (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ := λ v ↦
      (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) *
        ∑ d ∈ D0.filter (λ d ↦ ∀ i, v i ∣ d i), lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ)
    let Z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ c v w0 ∈ D), y (Ļ c v w0) / (w0.totient : ℝ)
    ∀ v ∈ D0, |z v - Z v| ≤ (2 / (j : ℝ) + (exp (2 * ((r - 1 : ℕ) : ℝ) / j) - 1)) * Z v := by
  intro D D0 lam z Z v Y
  let G := {i : Ψ r // i ≠ c}
  obtain ⟨k0, S, X, _⟩ := ļ Y
  have φ : ∀ m : ℕ, Squarefree m → ∑ k ∈ m.divisors, (Θ k : ℝ) * ((k : ℝ) / k.totient) =
      (Θ m : ℝ) / m.totient := λ m ψ ↦ by
    have ω : ∀ p ∈ m.primeFactors, p.Prime := λ p ε ↦ ϱ ε
    rw [ņ ψ, sum_image (Ŋ ω)]
    have k4 : ∑ s ∈ m.primeFactors.powerset, (Θ (∏ p ∈ s, p) : ℝ) * (((∏ p ∈ s, p : ℕ) : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) =
        ∏ p ∈ m.primeFactors, (1 + (-(p : ℝ) / ((p : ℝ) - 1))) := by
      rw [ĳ]; refine á rfl λ s hs ↦ ?_
      have ν := λ p ε ↦ ω p (Ó hs ε)
      have χ : Squarefree (∏ p ∈ s, p) := (Ľ s id λ p ε ↦ (ν p ε).one_le).mpr
        ⟨λ p ε ↦ (ν p ε).squarefree, λ p ε q hq h4 ↦ (coprime_primes (ν p ε) (ν q hq)).mpr h4⟩
      have k6 : (Θ (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card := by
        rw [show ∏ p ∈ s, p = ∏ p ∈ s, id p from rfl, ń (λ k ↦ (Θ k : ℝ)) (by simp) (λ a b hc ↦ by rw [Δ hc, Int.cast_mul]) s id χ,
          show (∏ p ∈ s, (Θ (id p) : ℝ)) = ∏ _p ∈ s, (-1 : ℝ) from â rfl λ p ε ↦ by rw [id, ArithmeticFunction.moebius_apply_prime (ν p ε)]; norm_num, ģ]
      rw [← mul_div_assoc, k6, Ń χ, ň ν]
      push_cast; rw [Ĭ, prod_neg, show (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ s, ((p : ℝ) - 1) from â rfl λ p ε ↦ by rw [cast_sub (ν p ε).one_le, cast_one]]
    have k7 : (Θ m : ℝ) = (-1 : ℝ) ^ m.primeFactors.card := by
      have h3 : Squarefree (∏ p ∈ m.primeFactors, id p) := by simpa [ϵ ψ] using ψ
      conv_lhs => rw [← ϵ ψ]
      rw [show ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, id p from rfl, ń (λ k ↦ (Θ k : ℝ)) (by simp) (λ a b hc ↦ by rw [Δ hc, Int.cast_mul]) m.primeFactors id h3,
        show (∏ p ∈ m.primeFactors, (Θ (id p) : ℝ)) = ∏ _p ∈ m.primeFactors, (-1 : ℝ) from â rfl λ p ε ↦ by rw [id, ArithmeticFunction.moebius_apply_prime (ω p ε)]; norm_num, ģ]
    rw [k4, k7, Ń ψ]; push_cast
    rw [show ((-1 : ℝ) ^ m.primeFactors.card) / ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ m.primeFactors, (-1 / ((p : ℝ) - 1)) by
      rw [prod_div_distrib, ģ, show (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) from â rfl λ p ε ↦ by rw [cast_sub (ω p ε).one_le, cast_one]]]
    refine â rfl λ p ε ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (ω p ε).two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  set σ := D0.filter (λ u ↦ ∀ i, v i ∣ u i)
  have k8 : z v = ((ľ (∏ i, v i) : ℝ) * (∏ i, v i : ℕ) / ((∏ i, v i).totient : ℝ) ^ 2) *
      ∑ u ∈ σ, ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ) ^ 2) * Z u := by
    have L : ∑ d ∈ σ, lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ) =
        ∑ u ∈ σ, (Z u / ((∏ i, u i).totient : ℝ)) * ∑ d ∈ D0.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
          (Θ (∏ i, d i) : ℝ) * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) := by
      rw [á rfl λ d hd ↦ show lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ) =
        ∑ u ∈ σ, if ∀ i, d i ∣ u i then (Z u / ((∏ i, u i).totient : ℝ)) * ((Θ (∏ i, d i) : ℝ) * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ))) else 0 by
        obtain ⟨_, H⟩ := Ë hd; dsimp only [lam]; rw [Ł, one_mul]
        have a2 : ∑ w ∈ D.filter (λ w ↦ ∀ i, Ļ c d 1 i ∣ w i), y w / ((∏ i, w i).totient : ℝ) = ∑ u ∈ D0.filter (λ u ↦ ∀ i, d i ∣ u i), Z u / ((∏ i, u i).totient : ℝ) := by
          symm
          rw [show ∑ u ∈ D0.filter (λ u ↦ ∀ i, d i ∣ u i), Z u / ((∏ i, u i).totient : ℝ) =
            ∑ Q ∈ (D0.filter (λ u ↦ ∀ i, d i ∣ u i)).sigma (λ u ↦ (Icc 1 R).filter (λ w0 ↦ Ļ c u w0 ∈ D)),
              y (Ļ c Q.1 Q.2) / ((∏ i, Ļ c Q.1 Q.2 i).totient : ℝ) by
            rw [sum_sigma]; refine á rfl λ u _ ↦ by
              dsimp only [Z]; rw [sum_div]; exact á rfl λ w0 W ↦ by
                have T := (ļ (Ë W).2).2.1; rw [Ł] at T ⊢
                rw [totient_mul (ϕ T).1]; push_cast; ring]
          refine sum_nbij (λ Q ↦ Ļ c Q.1 Q.2) ?_ ?_ ?_ (λ _ _ ↦ rfl)
          · intro Q a0; obtain ⟨κ, W⟩ := mem_sigma.mp a0
            exact Ì ⟨(Ë W).2, λ i ↦ by dsimp only [Ļ]; split_ifs with h; exact one_dvd _; exact (Ë κ).2 ⟨i, h⟩⟩
          · intro a _ b _ A
            exact Sigma.ext (funext λ i ↦ by simpa [Ļ, i.2] using congrFun A i.1) (heq_of_eq (by simpa [Ļ] using congrFun A c))
          · intro w hw; obtain ⟨h9, a4⟩ := Ë hw; obtain ⟨τ, h8, V, υ⟩ := ļ h9
            let u : G → ℕ := λ i ↦ w i.1
            have ι : Ļ c u (w c) = w := funext λ i ↦ by dsimp only [Ļ, u]; split_ifs with h; rw [h]; rfl
            have γ : w c * ∏ i, u i = ∏ i, w i := by rw [← Ł, ι]
            have k3 : u ∈ D0 := by
              simp only [D0, Ŀ, đ, mem_piFinset]
              exact ⟨λ i ↦ Î ⟨τ i.1, (Â (prod_pos λ k _ ↦ τ k) (à w (ß i.1))).trans υ⟩,
                h8.squarefree_of_dvd (γ ▸ Ą _ _), V.coprime_dvd_left (γ ▸ Ą _ _),
                (Â (prod_pos λ k _ ↦ τ k) (γ ▸ Ą _ _)).trans υ⟩
            exact ⟨⟨u, w c⟩, mem_coe.mpr (mem_sigma.mpr ⟨Ì ⟨k3, λ i ↦ by simpa [Ļ, i.2] using a4 i.1⟩,
              Ì ⟨Î ⟨τ c, (Â (prod_pos λ k _ ↦ τ k) (à w (ß c))).trans υ⟩, ι.symm ▸ h9⟩⟩), ι⟩
        rw [a2, Ē, sum_div, ← sum_filter]
        exact á (by ext u; simp only [σ, mem_filter]; exact ⟨λ ⟨κ, ρ⟩ ↦ ⟨⟨κ, λ i ↦ (H i).trans (ρ i)⟩, ρ⟩, λ ⟨⟨κ, _⟩, ρ⟩ ↦ ⟨κ, ρ⟩⟩) λ _ _ ↦ by ring,
        Ĳ]
      exact á rfl λ u _ ↦ by rw [← Ĕ, Ē]; exact á (by ext d; simp [σ, mem_filter, and_assoc]) λ _ _ ↦ rfl
    have N : ∀ u ∈ σ, ∑ d ∈ D0.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
        (Θ (∏ i, d i) : ℝ) * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) =
        (Θ (∏ i, v i) : ℝ) * (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
          ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ)) := λ u κ ↦ by
      obtain ⟨δ, α⟩ := Ë κ; obtain ⟨_, β, _, _⟩ := ļ δ
      have η : (∏ i, v i) * (∏ i, u i / v i) = ∏ i, u i := by rw [← ī]; exact â rfl λ i _ ↦ ë (α i)
      have E := ϕ (η.symm ▸ β)
      rw [← φ (∏ i, u i / v i) E.2.2, ← ŕ Y δ α (λ k ↦ (Θ k : ℝ) * ((k : ℝ) / k.totient)), Ē]
      refine á rfl λ d hd ↦ ?_; obtain ⟨_, H, ρ⟩ := Ë hd
      have h6 : ∏ i, d i = (∏ i, v i) * ∏ i, (d i / v i) := by rw [← ī]; exact â rfl λ i _ ↦ (ë (H i)).symm
      have θ := E.1.coprime_dvd_right (ù _ _ λ i _ ↦ div_dvd_div (H i) (ρ i))
      rw [h6, Δ θ, totient_mul θ]; push_cast; ring
    change (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) * ∑ d ∈ σ, lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ) = _
    rw [L, á rfl λ u κ ↦ by rw [N u κ], Ē, Ē]
    refine á rfl λ u κ ↦ ?_
    obtain ⟨δ, α⟩ := Ë κ; obtain ⟨_, β, _, _⟩ := ļ δ
    have η : (∏ i, v i) * (∏ i, u i / v i) = ∏ i, u i := by rw [← ī]; exact â rfl λ i _ ↦ ë (α i)
    rw [← η, totient_mul (ϕ (η.symm ▸ β)).1, ė]
    rw [show (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) *
      (Z u / (((∏ i, v i).totient : ℝ) * ((∏ i, u i / v i).totient : ℝ)) *
        ((Θ (∏ i, v i) : ℝ) * (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
          ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ)))) =
      (Θ (∏ i, v i) : ℝ) ^ 2 *
        (((ľ (∏ i, v i) : ℝ) * (∏ i, v i : ℕ) / ((∏ i, v i).totient : ℝ) ^ 2) *
          ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ) ^ 2 * Z u)) by ring,
      Ŝ S, ĝ]
  obtain ⟨ζ, C⟩ := Ἑ c y l g
  set P := (ľ (∏ i, v i) : ℝ) * (∏ i, v i : ℕ) / ((∏ i, v i).totient : ℝ) ^ 2
  have ξ := š x e S X
  set F := ∑ u ∈ σ.erase v, ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ) ^ 2) * Z u
  have M : z v - Z v = (P - 1) * Z v + P * F := by
    have k9 : ∏ i, v i / v i = 1 := prod_eq_one λ i _ ↦ Nat.div_self (k0 i)
    rw [k8, ← add_sum_erase _ _ (Ì ⟨Y, λ _ ↦ dvd_rfl⟩), k9]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, totient_one, Ę, one_pow, div_one, ĝ]; ring
  have h2 : |F| ≤ (exp (2 * ((r - 1 : ℕ) : ℝ) / j) - 1) * Z v := by
    let B := (Æ (λ _ : G ↦ ŀ K R)).erase (λ _ ↦ 1)
    have h5 : (σ.erase v).image (λ u i ↦ u i / v i) ⊆ B := λ q hq ↦ by
      obtain ⟨u, κ, rfl⟩ := mem_image.mp hq; obtain ⟨h4, a1⟩ := Ñ κ
      obtain ⟨δ, α⟩ := Ë a1; obtain ⟨k1, β, h0, k2⟩ := ļ δ
      exact Ò ⟨λ h1 ↦ h4 (funext λ i ↦ by rw [← ë (α i), congrFun h1 i, Ğ]),
        Ê λ i ↦ Ì ⟨Î ⟨div_pos (Â (k1 i) (α i)) (k0 i),
          (À _ _).trans ((Â (prod_pos λ k _ ↦ k1 k) (à u (ß i))).trans k2)⟩,
          β.squarefree_of_dvd ((Ă (α i)).trans (à u (ß i))),
          h0.coprime_dvd_left ((Ă (α i)).trans (à u (ß i)))⟩⟩
    have k5 : ĉ (λ (u : G → ℕ) i ↦ u i / v i) ((σ.erase v) : Set _) := λ u₁ h₁ u₂ h₂ A ↦ funext λ i ↦ by
      dsimp only at A; rw [← ë ((Ë (Ñ (mem_coe.mp h₁)).2).2 i),
        ← ë ((Ë (Ñ (mem_coe.mp h₂)).2).2 i), congrFun A i]
    have J : ∑ q ∈ B, ∏ i : G, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 ≤ exp (2 * ((r - 1 : ℕ) : ℝ) / j) - 1 := by
      have h7 : (λ _ : G ↦ 1) ∈ Æ (λ _ : G ↦ ŀ K R) :=
        Ê λ _ ↦ Ì ⟨Î ⟨le_rfl, o⟩, squarefree_one, Nat.coprime_one_left _⟩
      rw [sum_erase_eq_sub h7, ← prod_univ_sum (t := λ _ : G ↦ ŀ K R) (f := λ _ n ↦ (1 : ℝ) / (n.totient : ℝ) ^ 2),
        ģ, Ě, ŋ c]
      simp only [totient_one, Ę, one_pow, div_one, Ĥ]
      have a7 := (ê (å λ _ _ ↦ by positivity) (ŧ (R := R) x e) (r - 1)).trans_eq (by rw [← İ, show ((r - 1 : ℕ) : ℝ) * (2 / (j : ℝ)) = 2 * ((r - 1 : ℕ) : ℝ) / j by ring])
      linarith
    refine (ì _ _).trans ?_
    trans ∑ u ∈ σ.erase v, (∏ i : G, (1 : ℝ) / ((u i / v i).totient : ℝ) ^ 2) * Z v
    · refine ç λ u κ ↦ ?_
      obtain ⟨δ, α⟩ := Ë (Ñ κ).2; obtain ⟨_, β, _, _⟩ := ļ δ
      have U := β.squarefree_of_dvd (ù _ _ λ i _ ↦ Ă (α i))
      rw [Ħ, ħ, ÿ (í ((∏ i, u i / v i).totient : ℝ)), ÿ (ζ u δ), ἁ U, Ė, ← ĭ,
        Γ U, Ĭ, Ĥ]
      push_cast; simp only [abs_pow, abs_neg, abs_one, one_pow]
      exact Ü (C v Y u δ α) (ã þ (æ λ _ _ ↦ í _))
    · rw [← ē, ← sum_image (f := λ q : G → ℕ ↦ ∏ i : G, (1 : ℝ) / ((q i).totient : ℝ) ^ 2) k5]
      exact Û ((Ú h5 λ _ _ _ ↦ æ λ _ _ ↦ by positivity).trans J) (ζ v Y)
  have O : |P - 1| ≤ 2 / (j : ℝ) := abs_le.mpr ⟨by linarith [ξ.1], by linarith [ξ.2, show (0 : ℝ) ≤ 2 / j by positivity]⟩
  refine (M ▸ Ā _ _).trans ?_
  rw [Ħ, Ħ, ÿ (ζ v Y), ÿ (by positivity : 0 ≤ P)]
  linarith [Û O (ζ v Y), é ξ.2 h2 (ï _) þ]
lemma Ż {r K g R : ℕ} (h : 6 ≤ g)
    (a : ∀ p : ℕ, p.Prime → p ≤ g → p ∣ K) (c : Ψ r)
    (Z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ)
    (e : ∀ u ∈ Ŀ {i : Ψ r // i ≠ c} K R, 0 ≤ Z u)
    (b : ∀ u ∈ Ŀ {i : Ψ r // i ≠ c} K R, ∀ v ∈ Ŀ {i : Ψ r // i ≠ c} K R, (∀ i, u i ∣ v i) → Z v ≤ Z u) :
    let D0 := Ŀ {i : Ψ r // i ≠ c} K R
    let S_phi := ∑ u ∈ D0, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    let S_phi2 := ∑ u ∈ D0, (Z u) ^ 2 / (ľ (∏ i, u i) : ℝ)
    S_phi ≤ S_phi2 ∧ S_phi2 ≤ exp (4 * ((r - 1 : ℕ) : ℝ) / g) * S_phi := by
  intro D0 S_phi S_phi2
  let ν := {i : Ψ r // i ≠ c}
  have z : ∀ u ∈ D0, ¬ 2 ∣ ∏ i, u i := λ u o τ ↦
    prime_two.not_dvd_one ((ļ o).2.2.1.gcd_eq_one ▸ ς τ (a 2 prime_two (by omega)))
  have l : ∀ {n : ℕ}, Squarefree n → ľ n ≤ n.totient := λ ξ ↦ by rw [Ń ξ]; dsimp only [ľ]; exact prod_le_prod λ _ _ ↦ by omega
  constructor
  · exact ç λ u o ↦ Þ (í _) (by exact_mod_cast ἂ (z u o)) (by exact_mod_cast l (ļ o).2.1)
  · rcases D0.eq_empty_or_nonempty with hemp | ⟨u0, m⟩
    · simp [S_phi2, S_phi, hemp]
    have ρ : (λ _ : ν ↦ 1) ∈ D0 := Ŕ m λ _ ↦ ⟨le_rfl, one_dvd _⟩
    have η : S_phi2 = ∑ d ∈ D0, (1 / (((∏ i, d i).totient : ℝ) * ľ (∏ i, d i))) *
        ∑ w ∈ D0.filter (λ w ↦ (λ i ↦ d i * w i) ∈ D0), (Z (λ i ↦ d i * w i)) ^ 2 / ((∏ i, w i).totient : ℝ) := by
      have υ : S_phi2 = ∑ u ∈ D0, ∑ d ∈ D0, if ∀ i, d i ∣ u i then (Z u) ^ 2 / (((∏ i, u i).totient : ℝ) * ľ (∏ i, d i)) else 0 := by
        refine á rfl λ u o ↦ ?_
        rw [div_eq_mul_one_div, Ŭ (ļ o).2.1 (z u o), ← Ĩ, Ē, ← Ĕ]
        have β := ŕ ρ o (λ _ ↦ one_dvd _) (λ k ↦ (Z u) ^ 2 * (1 / ((∏ i, u i).totient : ℝ)) * ((1 : ℝ) / ľ k))
        simp only [Nat.div_one, one_dvd, implies_true, ĵ] at β
        rw [← β]; exact á rfl λ _ _ ↦ by ring
      rw [υ, Ĳ]; refine á rfl λ d ε ↦ ?_
      rw [← Ĕ, Ē]
      refine sum_nbij' (λ u i ↦ u i / d i) (λ w i ↦ d i * w i) ?_ (λ w ζ ↦ Ì ⟨(Ë ζ).2, λ _ ↦ ą _ _⟩)
        (λ u o ↦ funext λ i ↦ ë ((Ë o).2 i))
        (λ _ _ ↦ funext λ i ↦ Đ _ ((ļ ε).1 i)) ?_
      · intro u o; obtain ⟨m, x⟩ := Ë o
        exact Ì ⟨Ŕ m λ i ↦ ⟨div_pos (Â ((ļ m).1 i) (x i)) ((ļ ε).1 i), Ă (x i)⟩,
          (funext λ i ↦ ë (x i) : (λ i ↦ d i * (u i / d i)) = u).symm ▸ m⟩
      · intro u o; obtain ⟨m, x⟩ := Ë o
        have θ : (λ i ↦ d i * (u i / d i)) = u := funext λ i ↦ ë (x i)
        have s : (∏ i, d i) * (∏ i, u i / d i) = ∏ i, u i := by rw [← ī]; exact Ć (Finset.prod univ) θ
        rw [θ, ← s, totient_mul (ϕ (s.symm ▸ (ļ m).2.1)).1, ė]; ring
    have y : D0 ⊆ Æ (λ _ : ν ↦ ŀ K R) := λ d ε ↦ by
      obtain ⟨ι, q, δ, κ⟩ := ļ ε
      exact Ê λ i ↦ Ì ⟨Î ⟨ι i,
        (Â (prod_pos λ k _ ↦ ι k) (à d (ß i))).trans κ⟩,
        q.squarefree_of_dvd (à d (ß i)), δ.coprime_dvd_left (à d (ß i))⟩
    have α : ∑ d ∈ D0, (1 : ℝ) / (((∏ i, d i).totient : ℝ) * ľ (∏ i, d i)) ≤ exp (4 * ((r - 1 : ℕ) : ℝ) / g) := by
      trans ∑ d ∈ D0, ∏ i, (1 : ℝ) / (ľ (d i) : ℝ) ^ 2
      · refine ç λ d ε ↦ ?_
        obtain ⟨_, q, _, _⟩ := ļ ε
        have j : 0 < (ľ (∏ i, d i) : ℝ) := by exact_mod_cast ἂ (z d ε)
        have γ : (ľ (∏ i, d i) : ℝ) = ∏ i, (ľ (d i) : ℝ) := by
          rw [← Ė]; exact_mod_cast ń ľ (by simp [ľ]) (λ _ _ σ ↦ Ἄ σ) univ d q
        refine (Þ þ (mul_pos j j) (Û (by exact_mod_cast l q) j.le)).trans_eq ?_
        rw [← sq, γ, Ĭ, Ĥ, ĭ]
      · refine (Ú y λ _ _ _ ↦ æ λ _ _ ↦ by positivity).trans ?_
        rw [← prod_univ_sum (t := λ _ : ν ↦ ŀ K R) (f := λ _ n ↦ (1 : ℝ) / (ľ n : ℝ) ^ 2), ģ, Ě, ŋ c]
        exact (ê (å λ _ _ ↦ by positivity) (ş h a) _).trans_eq (by rw [← İ]; congr 1; ring)
    rw [η]
    refine (ç λ d _ ↦ Ü
      ((ç λ w ζ ↦ Ý (ê (e _ (Ë ζ).2)
        (b w (Ë ζ).1 _ (Ë ζ).2 λ _ ↦ Ą _ _) 2) (Á _)).trans
        (Ú (filter_subset _ _) λ _ _ _ ↦ by positivity)) (by positivity)).trans ?_
    rw [← ē]; exact Û α (å λ _ _ ↦ by positivity)
lemma ἇ {r : ℕ} (a : 16 ≤ r) : (r : ℝ) ^ (1 / 4 : ℝ) ≤ (r : ℝ) / 4 := by
  have b : (16 : ℝ) ≤ r := by exact_mod_cast a
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by linarith) ?_
  rw [← ķ, ← rpow_mul (by linarith)]; norm_num
  have : (256 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  rw [show ((r : ℝ) / 4) ^ 4 = (r : ℝ) * (r : ℝ) * (r : ℝ) ^ 2 / 256 by ring]; nlinarith
lemma Ś {g : ℝ → ℝ} {α_s : ℝ} (hα : 0 < α_s) (hg_anti : Ĉ g (Č 0)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    g (log (b : ℝ) / α_s) ≤ g (log (a : ℝ) / α_s) :=
  hg_anti (ã (ò (by exact_mod_cast ha)) hα.le) (ã (ò (by exact_mod_cast (ha.trans hab))) hα.le)
    (Ý (ñ (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)) hα.le)
lemma ż {ι : Type*} [Fintype ι] {r K R N : ℕ} {a B : ℝ} (g : 0 < a) (b : R = ⌊exp ((r : ℝ) * a)⌋₊) (f : B ≤ r)
    {u : ι → ℕ} (d : ∀ i, u i ∈ ŀ K N) (c : Squarefree (∏ i, u i)) (e : ∑ i, log (u i : ℝ) / a ≤ B) : u ∈ Ŀ ι K R := by
  have j : ∀ i, 1 ≤ u i := λ i ↦ (Í (Ë (d i)).1).1
  have h : ∏ i, u i ≤ R := by
    rw [b]; refine le_floor ?_
    have l : log ((∏ i, u i : ℕ) : ℝ) ≤ (r : ℝ) * a := by
      rw [Ė, log_prod λ i _ ↦ by exact_mod_cast (ϰ (by have := j i; omega)).ne']
      have := Û (e.trans f) g.le
      rwa [ē, á rfl λ i _ ↦ div_mul_cancel₀ _ g.ne'] at this
    rw [← exp_log (show (0 : ℝ) < (∏ i, u i : ℕ) by exact_mod_cast prod_pos λ i _ ↦ j i)]
    exact ð l
  simp only [Ŀ, đ, ě]
  exact ⟨λ i ↦ Î ⟨j i, (Â (prod_pos λ k _ ↦ j k) (à u (ß i))).trans h⟩,
    c, û λ i _ ↦ (Ë (d i)).2.2, h⟩
lemma Ũ {r K o m : ℕ} (j : 16 ≤ r) (k : m ≤ r) (t : 4 ≤ o)
    (d : ∀ p : ℕ, p.Prime → p ≤ o → p ∣ K)
    {c : ℝ} (q : 0 < c) {g : ℝ → ℝ} (l : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (e : Ĉ g (Č 0)) (B : ℝ) :
    let U := ŀ K ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / c) * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / c) ^ 2 * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → (m : ℝ) * μ + (r : ℝ) / 3 ≤ B → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    ∑ u ∈ (Æ (λ _ : Ψ m ↦ U)).filter (λ u ↦ ¬ (Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / c ≤ B)),
        ∏ i, ((g (log (u i : ℝ) / c)) ^ 2 / ((u i).totient : ℝ)) ≤
      (2 * (r : ℝ) ^ 2 / (o : ℝ) + 18 / √(r : ℝ)) * S2 ^ m := by
  intro U S2 μ σ2 α τ ι
  set Ω := Æ (λ _ : Ψ m ↦ U)
  set w : ℕ → ℝ := λ n ↦ (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
  have v : ∀ n, 0 ≤ w n := λ n ↦ ã (í _) (Á _)
  set A := Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)); set C := Ω.filter (λ u ↦ B < ∑ i, log (u i : ℝ) / c)
  have η : Ω.filter (λ u ↦ ¬ (Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / c ≤ B)) ⊆ A ∪ C := λ u κ ↦ by
    obtain ⟨ζ, β⟩ := Ë κ; rw [not_and_or, not_le] at β
    exact mem_union.mpr (β.imp (λ h ↦ Ì ⟨ζ, h⟩) (λ h ↦ Ì ⟨ζ, h⟩))
  have υ : ∑ u ∈ A, ∏ i, w (u i) ≤ (2 * (r : ℝ) ^ 2 / (o : ℝ)) * S2 ^ m := by
    have ξ := Ἅ (N := ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊) (m := m) t d
      (λ n ↦ (g (log (n : ℝ) / c)) ^ 2) (λ _ ↦ í _) λ a b ν θ ↦ ê (l _).1 (Ś q e ν θ) 2
    have : (m : ℝ) ≤ r := by exact_mod_cast k
    exact ξ.trans (Û (Ý (by nlinarith) (Á _)) (î α.le _))
  have σ : ∑ u ∈ C, ∏ i, w (u i) ≤ (18 / √(r : ℝ)) * S2 ^ m := by
    have ρ : (16 : ℝ) ≤ r := by exact_mod_cast j
    have z : (∑ a ∈ U, w a * (log (a : ℝ) / c)) / ∑ a ∈ U, w a = μ := by dsimp only [μ, S2, w]; congr 1; exact á rfl λ _ _ ↦ by ring
    have γ : (∑ a ∈ U, w a * (log (a : ℝ) / c) ^ 2) / ∑ a ∈ U, w a = σ2 := by dsimp only [σ2, S2, w]; congr 1; exact á rfl λ _ _ ↦ by ring
    have x := ἃ U w (λ n ↦ log (n : ℝ) / c) (λ _ _ ↦ v _) m B α (by rw [z]; linarith)
    dsimp only at x; rw [z, γ] at x
    have ε : (m : ℝ) * σ2 / (B - (m : ℝ) * μ) ^ 2 ≤ 18 / √(r : ℝ) := by
      have δ : (m : ℝ) ≤ r := by exact_mod_cast k
      have y : σ2 ≤ 2 * √(r : ℝ) := by rwa [sqrt_eq_rpow]
      refine (div_le_div₀ (by positivity) (é δ y (ã (å λ _ _ ↦ by positivity) α.le) (by linarith))
        (by positivity) (ê (by linarith) (by linarith : (r : ℝ) / 3 ≤ B - m * μ) 2)).trans_eq ?_
      rw [div_eq_div_iff (by positivity) (sqrt_pos.mpr (by linarith)).ne']
      nlinarith [mul_self_sqrt (by linarith : (0 : ℝ) ≤ r)]
    exact x.trans (Û ε (î α.le _))
  have := sum_union_inter (s₁ := A) (s₂ := C) (f := λ u ↦ ∏ i, w (u i))
  have := Ú η (f := λ u ↦ ∏ i, w (u i)) λ _ _ _ ↦ æ λ _ _ ↦ v _
  have := sum_nonneg (s := A ∩ C) (f := λ u ↦ ∏ i, w (u i)) λ _ _ ↦ æ λ _ _ ↦ v _
  linarith
lemma Ἇ {r K c R : ℕ} (m : 16 ≤ r) (z : 6 ≤ c) (x : 4 * r ^ 2 ≤ c)
    (s : 1 ≤ R) (b : ∀ p : ℕ, p.Prime → p ≤ c → p ∣ K)
    {a : ℝ} (q : 0 < a) (o : R = ⌊exp ((r : ℝ) * a)⌋₊)
    {g : ℝ → ℝ} (l : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (h : Ĉ g (Č 0))
    (k : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let U := ŀ K ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * a)⌋₊
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / a) * (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / a) ^ 2 * (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i : Ψ r, g (log (d i : ℝ) / a)
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
      ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤
      (20 * (r : ℝ) ^ 2 / (c : ℝ) + 20 / √(r : ℝ)) * S2 ^ r := by
  intro U S2 μ σ2 E S G D y lam
  have V : (16 : ℝ) ≤ r := by exact_mod_cast m
  have O : 4 * (r : ℝ) ^ 2 ≤ c := by exact_mod_cast x
  have τ : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  let δ : Ŏ K := {
    f := λ n ↦ (n : ℝ), g := λ n ↦ (n.totient : ℝ), f1 := by simp, g1 := by simp
    fpos := λ n ν _ ↦ by exact_mod_cast ϰ ν.ne_zero
    gpos := λ n ν _ ↦ by exact_mod_cast ă (ϰ ν.ne_zero)
    fmul := λ _ _ _ _ ↦ by push_cast; rfl
    gmul := λ _ _ ν _ ↦ by rw [totient_mul (ϕ ν).1, ė]
    fg := λ n _ _ ↦ by exact_mod_cast (Nat.sum_totient n).symm }
  have ι : ∀ u ∈ D, 0 ≤ y u := λ _ _ ↦ æ λ _ _ ↦ (l _).1
  have κ : ∀ u ∈ D, ∀ v ∈ D, (∀ i, u i ∣ v i) → y v ≤ y u := λ u θ v F H ↦
    è (λ _ _ ↦ (l _).1) λ i _ ↦ Ś q h ((ļ θ).1 i) (Â ((ļ F).1 i) (H i))
  have ρ := Ů (R := R) δ y; dsimp only at ρ
  let γ : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * δ.f (∏ i, d i) *
    ∑ w ∈ @Finset.filter _ (λ w ↦ ∀ i, d i ∣ w i) (λ _ ↦ Fintype.decidableForallFintype) (Ŀ (Ψ r) K R), y w / δ.g (∏ i, w i)
  have ξ : γ = lam := funext λ d ↦ by dsimp only [γ, lam, δ, D]; congr 1; exact á (filter_congr_decidable ..) λ _ _ ↦ rfl
  have β := Š s δ γ y 1 þ ι κ λ v F ↦ by rw [ρ v F, ĝ, ÿ (ι v F)]
  dsimp only at β
  set α := ∑ u ∈ D, (y u) ^ 2 / ((∏ i, u i).totient : ℝ)
  rw [show ∑ u ∈ Ŀ (Ψ r) K R, ((Θ (∏ i, u i) : ℝ) * δ.g (∏ i, u i) *
      ∑ d ∈ @Finset.filter _ (λ d ↦ ∀ i, u i ∣ d i) (λ _ ↦ Fintype.decidableForallFintype) (Ŀ (Ψ r) K R), γ d / δ.f (∏ i, d i)) ^ 2 / δ.g (∏ i, u i) = α from
    á rfl λ u θ ↦ by rw [ρ u θ], ξ] at β
  dsimp only [δ] at β
  have ζ : ∀ u ∈ D, (y u) ^ 2 / ((∏ i, u i).totient : ℝ) = ∏ i : Ψ r, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) := λ u θ ↦ by
    dsimp only [y]; rw [ἁ (ļ θ).2.1, Ė, ← ĭ, Ĭ]
  set Ω := Æ (λ _ : Ψ r ↦ U)
  have η : ∑ u ∈ Ω, ∏ i : Ψ r, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) = S2 ^ r := by
    dsimp only [Ω]; rw [← prod_univ_sum (t := λ _ : Ψ r ↦ U) (f := λ _ n ↦ (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)), ģ, Ě, Ç]
  have σ : α ≤ S2 ^ r := by
    rw [← η, show α = ∑ u ∈ D.filter (λ u ↦ u ∈ Ω), ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) by
      rw [sum_filter]; refine á rfl λ u θ ↦ ?_
      by_cases hΩ : u ∈ Ω; · rw [ite_eq_left hΩ, ζ u θ]
      · rw [ite_eq_right hΩ]; simp only [Ω, ě, not_forall] at hΩ; obtain ⟨i, T⟩ := hΩ; obtain ⟨A, ω, φ, _⟩ := ļ θ
        have M : (r : ℝ) ^ (1 / 4 : ℝ) ≤ log (u i : ℝ) / a := by
          by_contra hlt; push Not at hlt
          exact T (Ì ⟨Î ⟨A i, le_floor (by rw [← exp_log (show (0 : ℝ) < u i by exact_mod_cast A i)]; exact (exp_lt_exp.mpr ((div_lt_iff₀ q).mp hlt)).le)⟩,
            ω.squarefree_of_dvd (à u (ß i)), φ.coprime_dvd_left (à u (ß i))⟩)
        dsimp only [y]; rw [prod_eq_zero (ß i) (k _ (Or.inr M))]; simp]
    exact Ú (λ _ θ ↦ (Ë θ).2) λ _ _ _ ↦ æ λ _ _ ↦ ã (í _) (Á _)
  have C : S2 ^ r - (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r ≤ α := by
    have J := Ũ m le_rfl (by omega) b q l h (r : ℝ) E (by have := Ü S (Á r); linarith) G
    have υ := ý Ω (λ u ↦ Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / a ≤ (r : ℝ))
      (λ u ↦ ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)))
    rw [η] at υ
    have N : ∑ u ∈ Ω.filter (λ u ↦ Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / a ≤ (r : ℝ)), ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) ≤ α := by
      rw [show α = ∑ u ∈ D, ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) from á rfl ζ]
      exact Ú (λ u θ ↦ ż q o le_rfl (É (Ë θ).1) (Ë θ).2.1 (Ë θ).2.2) λ _ _ _ ↦ æ λ _ _ ↦ ã (í _) (Á _)
    linarith
  have ε : (∑ n ∈ ŀ K R, (1 : ℝ) / (n.totient : ℝ) ^ 2) ^ (Fintype.card (Ψ r) * (Fintype.card (Ψ r) - 1)) - 1 ≤ 4 * (r : ℝ) ^ 2 / (c : ℝ) := by
    rw [Ç]
    have L : ((r * (r - 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [sub_le r 1] : r * (r - 1) ≤ r ^ 2)
    have P : (∑ n ∈ ŀ K R, (1 : ℝ) / (n.totient : ℝ) ^ 2) ^ (r * (r - 1)) ≤ exp (2 * (r : ℝ) ^ 2 / (c : ℝ)) :=
      (ê (å λ _ _ ↦ by positivity) (ŧ (by omega) b) _).trans
        ((exp_nat_mul _ _).symm.trans_le (ð ((Û L (by positivity)).trans_eq (by ring))))
    have W := Ņ (t := 2 * (r : ℝ) ^ 2 / (c : ℝ)) (by positivity) (by rw [ø τ]; nlinarith)
    linarith [show 2 * (2 * (r : ℝ) ^ 2 / (c : ℝ)) = 4 * (r : ℝ) ^ 2 / (c : ℝ) by ring]
  have ψ : |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - α| ≤
      (4 * (r : ℝ) ^ 2 / (c : ℝ)) * S2 ^ r := by
    rw [one_pow, ĝ] at β
    exact (by congr 2; exact á rfl λ _ _ ↦ á rfl λ _ _ ↦ by split_ifs <;> rfl : _ = _).trans_le
      (β.trans (é ε σ (å λ _ _ ↦ by positivity) (by positivity)))
  have χ : |α - S2 ^ r| ≤ (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r :=
    abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r by positivity]⟩
  have B := Ā ((∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - α) (α - S2 ^ r)
  rw [Ĵ] at B
  have Q := Û (add_le_add (Ý (by nlinarith : 6 * (r : ℝ) ^ 2 ≤ 20 * (r : ℝ) ^ 2) τ.le)
    (Ý (by norm_num : (18 : ℝ) ≤ 20) (sqrt_nonneg (r : ℝ)))) (î E.le r)
  linarith [show (4 * (r : ℝ) ^ 2 / (c : ℝ)) * S2 ^ r + (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r = (6 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r by ring]
lemma ů {r K b R : ℕ} (s : 16 ≤ r) (α : 6 ≤ b) (x : 4 * r ^ 2 ≤ b)
    (q : 1 ≤ R) (c : ∀ p : ℕ, p.Prime → p ≤ b → p ∣ K) (l : Ψ r) (y : (Ψ r → ℕ) → ℝ)
    (o : ∀ d ∈ Ŀ (Ψ r) K R, 0 ≤ y d)
    (m : ∀ u ∈ Ŀ (Ψ r) K R, ∀ w ∈ Ŀ (Ψ r) K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := Ŀ (Ψ r) K R
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
      ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let Z : ({i : Ψ r // i ≠ l} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ l v w0 ∈ D), y (Ļ l v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ Ŀ {i : Ψ r // i ≠ l} K R, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    |(∑ d ∈ D.filter (λ d ↦ d l = 1), ∑ e ∈ D.filter (λ e ↦ e l = 1),
        if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S_Z2| ≤
      (108 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
  intro D lam Z S_Z2
  let ξ := {i : Ψ r // i ≠ l}; set ψ := Ŀ ξ K R
  have hr : (16 : ℝ) ≤ r := by exact_mod_cast s
  have k0 : 4 * (r : ℝ) ^ 2 ≤ b := by exact_mod_cast x
  have γ : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have O : ∀ n : ℕ, n.Coprime K → ¬ 2 ∣ n := λ n J X ↦
    prime_two.not_dvd_one (J.gcd_eq_one ▸ ς X (c 2 prime_two (by omega)))
  let h5 : Ŏ K := {
    f := λ n ↦ (n.totient : ℝ), g := λ n ↦ (ľ n : ℝ), f1 := by simp, g1 := by simp [ľ]
    fpos := λ n ρ _ ↦ by exact_mod_cast ă (ϰ ρ.ne_zero)
    gpos := λ n ρ J ↦ by exact_mod_cast ἂ (O n J)
    fmul := λ _ _ ρ _ ↦ by rw [totient_mul (ϕ ρ).1, ė]
    gmul := λ _ _ ρ _ ↦ by rw [Ἄ (ϕ ρ).1, ė]
    fg := λ n ρ J ↦ by exact_mod_cast (ἆ ρ (O n J)).symm }
  have ω : (∑ d ∈ D.filter (λ d ↦ d l = 1), ∑ e ∈ D.filter (λ e ↦ e l = 1),
        if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) =
      ∑ d ∈ ψ, ∑ e ∈ ψ, if (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) then
        lam (Ļ l d 1) * lam (Ļ l e 1) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0 := by
    have N : ∀ (F : (Ψ r → ℕ) → ℝ), ∑ d ∈ D.filter (λ d ↦ d l = 1), F d = ∑ d ∈ ψ, F (Ļ l d 1) := λ F ↦ by
      symm; refine sum_nbij (λ d ↦ Ļ l d 1) ?_ (λ _ _ _ _ M ↦ funext λ i ↦ by simpa [Ļ, i.2] using congrFun M i.1) ?_ (λ _ _ ↦ rfl)
      · intro d hd; obtain ⟨G, E, χ, σ⟩ := ļ hd
        have φ : ∏ i, Ļ l d 1 i = ∏ i, d i := by rw [Ł, ĝ]
        simp only [D, Ŀ, đ, ě]
        refine ⟨⟨λ i ↦ ?_, φ.symm ▸ E, φ.symm ▸ χ, φ.symm ▸ σ⟩, by simp [Ļ]⟩
        dsimp only [Ļ]; split_ifs with h; exact Î ⟨le_rfl, q⟩
        exact Î ⟨G ⟨i, h⟩, (Â (prod_pos λ k _ ↦ G k) (à d (ß ⟨i, h⟩))).trans σ⟩
      · intro d hd; obtain ⟨h8, h1⟩ := Ë hd; obtain ⟨G, E, χ, σ⟩ := ļ h8
        let u : ξ → ℕ := λ i ↦ d i.1
        have M : Ļ l u 1 = d := funext λ i ↦ by dsimp only [Ļ, u]; split_ifs with h; rw [h, h1]; rfl
        have φ : ∏ i, u i = ∏ i, d i := by have := Ł l u 1; rw [ĝ, M] at this; exact this.symm
        exact ⟨u, mem_coe.mpr (by simp only [ψ, Ŀ, đ, ě]; exact ⟨λ i ↦ Î ⟨G i.1, (Â (prod_pos λ k _ ↦ G k) (à d (ß i.1))).trans σ⟩, φ.symm ▸ E, φ.symm ▸ χ, φ.symm ▸ σ⟩), M⟩
    rw [N]; refine á rfl λ d _ ↦ by
      rw [N]; refine á rfl λ e _ ↦ ?_
      have κ : (∀ i j : Ψ r, i ≠ j → Coprime (Ļ l d 1 i) (Ļ l e 1 j)) ↔ (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) :=
        ⟨λ h i j U ↦ by simpa [Ļ, i.2, j.2] using h i.1 j.1 λ eq ↦ U (Subtype.ext eq),
         λ h i j U ↦ by dsimp only [Ļ]; by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi, hj]; exact h ⟨i, hi⟩ ⟨j, hj⟩ λ eq ↦ U (Ć Subtype.val eq)⟩
      have C : (∏ i, Nat.lcm (Ļ l d 1 i) (Ļ l e 1 i)) = ∏ i, Nat.lcm (d i) (e i) := by
        rw [show (λ i ↦ Nat.lcm (Ļ l d 1 i) (Ļ l e 1 i)) = Ļ l (λ i ↦ Nat.lcm (d i) (e i)) 1 from funext λ i ↦ by dsimp only [Ļ]; split_ifs <;> simp, Ł, ĝ]
      rw [C]; by_cases J : ∀ i j : ξ, i ≠ j → Coprime (d i) (e j)
      · rw [ite_eq_left (κ.mpr J), ite_eq_left J]
      · rw [ite_eq_right λ h ↦ J (κ.mp h), ite_eq_right J]
  rw [ω]
  obtain ⟨η, τ⟩ := Ἑ l y o m
  set δ := 2 / (b : ℝ) + (exp (2 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) - 1)
  have k3 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast sub_le r 1
  have Q : δ ≤ 6 * (r : ℝ) / (b : ℝ) := by
    have k2 := Ņ (t := 2 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) (by positivity) (by rw [ø γ]; nlinarith)
    have X : 2 / (b : ℝ) ≤ 2 * (r : ℝ) / (b : ℝ) := Ý (by linarith) γ.le
    have h3 : 4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) ≤ 4 * (r : ℝ) / (b : ℝ) := Ý (by linarith) γ.le
    dsimp only [δ]; linarith [show 2 * (2 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) = 4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) by ring, show 2 * (r : ℝ) / (b : ℝ) + 4 * (r : ℝ) / (b : ℝ) = 6 * (r : ℝ) / (b : ℝ) by ring]
  have P : 0 ≤ δ := by dsimp only [δ]; linarith [one_le_exp (by positivity : (0 : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) / b), show (0 : ℝ) ≤ 2 / b by positivity]
  have h6 : δ ≤ 1 := Q.trans (by rw [ø γ]; nlinarith)
  have υ := Ἂ (by omega) q c l y o m; dsimp only at υ
  set z : (ξ → ℕ) → ℝ := λ v ↦ (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) *
    ∑ d ∈ ψ.filter (λ d ↦ ∀ i, v i ∣ d i), lam (Ļ l d 1) / ((∏ i, d i).totient : ℝ)
  have A : ∀ v ∈ ψ, |z v| ≤ (1 + δ) * Z v := λ v hv ↦ by
    have X := abs_sub_abs_le_abs_sub (z v) (Z v); rw [ÿ (η v hv)] at X; linarith [υ v hv]
  have H := Š q h5 (λ d ↦ lam (Ļ l d 1)) Z (1 + δ) (by linarith) η τ A; dsimp only [h5] at H
  set ν := ∑ u ∈ ψ, (z u) ^ 2 / (ľ (∏ i, u i) : ℝ); set β := ∑ u ∈ ψ, (Z u) ^ 2 / (ľ (∏ i, u i) : ℝ)
  have ι : 0 ≤ S_Z2 := å λ _ _ ↦ by positivity
  have θ : 0 ≤ β := å λ _ _ ↦ ã (í _) (Á _)
  have ε := Ż α c l Z η τ; dsimp only at ε
  have L : exp (4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) - 1 ≤ 8 * (r : ℝ) / (b : ℝ) := by
    have X := Ņ (t := 4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) (by positivity) (by rw [ø γ]; nlinarith)
    have h3 : 8 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) ≤ 8 * (r : ℝ) / (b : ℝ) := Ý (by linarith) γ.le
    linarith [show 2 * (4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) = 8 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) by ring]
  have ζ : β ≤ 2 * S_Z2 := ε.2.trans (Û (by linarith [show 8 * (r : ℝ) / (b : ℝ) ≤ 1 by rw [ø γ]; nlinarith]) ι)
  have k7 : |(∑ d ∈ ψ, ∑ e ∈ ψ, if (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) then lam (Ļ l d 1) * lam (Ļ l e 1) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - ν| ≤
      (64 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
    have V : ((Fintype.card ξ * (Fintype.card ξ - 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
      rw [ŋ l]; exact_mod_cast (by nlinarith [sub_le r 1, sub_le (r - 1) 1] : (r - 1) * (r - 1 - 1) ≤ r ^ 2)
    have Y : (∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2) ^ (Fintype.card ξ * (Fintype.card ξ - 1)) - 1 ≤ 8 * (r : ℝ) ^ 2 / (b : ℝ) := by
      have k4 : (∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2) ^ (Fintype.card ξ * (Fintype.card ξ - 1)) ≤ exp (4 * (r : ℝ) ^ 2 / (b : ℝ)) :=
        (ê (å λ _ _ ↦ by positivity) (ş α c) _).trans
          ((exp_nat_mul _ _).symm.trans_le (ð ((Û V (by positivity)).trans_eq (by ring))))
      have X := Ņ (t := 4 * (r : ℝ) ^ 2 / (b : ℝ)) (by positivity) (by rw [ø γ]; linarith)
      linarith [show 2 * (4 * (r : ℝ) ^ 2 / (b : ℝ)) = 8 * (r : ℝ) ^ 2 / (b : ℝ) by ring]
    have B : 0 ≤ (∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2) ^ (Fintype.card ξ * (Fintype.card ξ - 1)) - 1 := by
      have W : 1 ∈ ŀ K R := Ì ⟨Î ⟨le_rfl, q⟩, squarefree_one, Nat.coprime_one_left _⟩
      have h0 : 1 ≤ ∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2 :=
        (by simp [ľ] : (1 : ℝ) = (1 : ℝ) / (ľ 1 : ℝ) ^ 2).trans_le (single_le_sum (f := λ n ↦ (1 : ℝ) / (ľ n : ℝ) ^ 2) (λ _ _ ↦ by positivity) W)
      linarith [one_le_pow₀ h0 (n := Fintype.card ξ * (Fintype.card ξ - 1))]
    exact H.trans ((é (é (by nlinarith : (1 + δ) ^ 2 ≤ 4) Y B (by norm_num)) ζ θ (by positivity)).trans_eq (by ring))
  have k6 : |ν - β| ≤ (36 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
    rw [show ν - β = ∑ u ∈ ψ, ((z u) ^ 2 - (Z u) ^ 2) / (ľ (∏ i, u i) : ℝ) by rw [← sum_sub_distrib]; exact á rfl λ _ _ ↦ by ring]
    refine (ì _ _).trans ?_
    trans ∑ u ∈ ψ, (3 * δ) * ((Z u) ^ 2 / (ľ (∏ i, u i) : ℝ))
    · refine ç λ u hu ↦ ?_
      rw [ħ, abs_of_nonneg (a := (ľ (∏ i, u i) : ℝ)) (Á _), show (z u) ^ 2 - (Z u) ^ 2 = (z u - Z u) * (z u + Z u) by ring, Ħ, ← mul_div_assoc]
      have h4 : |z u + Z u| ≤ (2 + δ) * Z u := by have := Ā (z u) (Z u); rw [ÿ (η u hu)] at this; linarith [A u hu]
      exact Ý (((é (υ u hu) h4 (ï _) (ä P (η u hu))).trans_eq (by ring)).trans
        (Û (by nlinarith : δ * (2 + δ) ≤ 3 * δ) (í _))) (Á _)
    · rw [← Ē]
      refine (é (by linarith : 3 * δ ≤ 3 * (6 * (r : ℝ) / (b : ℝ))) ζ θ (by positivity)).trans ?_
      rw [show 3 * (6 * (r : ℝ) / (b : ℝ)) * (2 * S_Z2) = (36 * (r : ℝ) / (b : ℝ)) * S_Z2 by ring]
      exact Û (Ý (by nlinarith) γ.le) ι
  have k5 : |β - S_Z2| ≤ (8 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
    rw [ÿ (by linarith [ε.1])]
    exact (by linarith [ε.2] : β - S_Z2 ≤ _).trans (Û (L.trans (Ý (by nlinarith) γ.le)) ι)
  have T := Ā ((∑ d ∈ ψ, ∑ e ∈ ψ, if (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) then lam (Ļ l d 1) * lam (Ļ l e 1) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - ν) (ν - S_Z2)
  have S := Ā (ν - β) (β - S_Z2); rw [Ĵ] at T S
  linarith [show (64 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 + (36 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 + (8 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 = (108 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 by ring]
lemma Ž {r K q R : ℕ} (z : 16 ≤ r) (δ : 6 ≤ q)
    (m : ∀ p : ℕ, p.Prime → p ≤ q → p ∣ K)
    {c : ℝ} (γ : 0 < c) (β : R = ⌊exp ((r : ℝ) * c)⌋₊)
    {g : ℝ → ℝ} (j : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (l : Ĉ g (Č 0))
    (α : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) (o : Ψ r) :
    let U := ŀ K ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (log (n : ℝ) / c) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / c) * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / c) ^ 2 * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i : Ψ r, g (log (d i : ℝ) / c)
    let Z : ({i : Ψ r // i ≠ o} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), y (Ļ o v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ Ŀ {i : Ψ r // i ≠ o} K R, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    S_Z2 ≤ S2 ^ (r - 1) * S1 ^ 2 ∧ S2 ^ (r - 1) * S1 ^ 2 - S_Z2 ≤ (6 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro U S2 S1 μ σ2 h8 c6 hμ a7 D y Z S_Z2
  let ζ := {i : Ψ r // i ≠ o}; set D0 := Ŀ ζ K R; set ν := Æ (λ _ : ζ ↦ U)
  set w : ℕ → ℝ := λ n ↦ (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
  set κ : ℕ → ℝ := λ n ↦ g (log (n : ℝ) / c) / (n.totient : ℝ)
  set M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
  have hr : (16 : ℝ) ≤ r := by exact_mod_cast z
  have h9 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have b9 : M ≤ (r : ℝ) / 4 := ἇ z
  have ξ : ∑ v ∈ ν, ∏ i : ζ, w (v i) = S2 ^ (r - 1) := by
    dsimp only [ν]; rw [← prod_univ_sum (t := λ _ : ζ ↦ U) (f := λ _ n ↦ w n), ģ, Ě, ŋ o]
  have B : ∀ v, Z v = (∏ i : ζ, g (log (v i : ℝ) / c)) * ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 := λ v ↦ by
    dsimp only [Z, κ]; rw [Ē]; refine á rfl λ w0 _ ↦ ?_
    have W : y (Ļ o v w0) = g (log (w0 : ℝ) / c) * ∏ i : ζ, g (log (v i : ℝ) / c) := by
      dsimp only [y]; rw [← mul_prod_erase univ _ (ß o)]; congr 1; · simp [Ļ]
      · exact prod_bij (λ i hi ↦ (⟨i, (Ñ hi).1⟩ : ζ)) (λ _ _ ↦ ß _) (λ _ _ _ _ h ↦ Ć Subtype.val h)
          (λ i _ ↦ ⟨i.1, Ò ⟨i.2, ß _⟩, rfl⟩) λ i hi ↦ by simp [Ļ, (Ñ hi).1]
    rw [W]; ring
  have A : ∀ n : ℕ, 1 ≤ n → Squarefree n → n.Coprime K → g (log (n : ℝ) / c) ≠ 0 → n ∈ U := λ n hn b2 hc P ↦ by
    have b4 : log (n : ℝ) / c < M := by by_contra h; exact P (α _ (Or.inr (not_lt.mp h)))
    refine Ì ⟨Î ⟨hn, le_floor ?_⟩, b2, hc⟩
    rw [← exp_log (show (0 : ℝ) < n by exact_mod_cast hn)]; exact (exp_lt_exp.mpr ((div_lt_iff₀ γ).mp b4)).le
  constructor
  · have h4 : ∀ v ∈ D0, (Z v) ^ 2 / ((∏ i, v i).totient : ℝ) ≤ if v ∈ ν then (∏ i : ζ, w (v i)) * S1 ^ 2 else 0 := λ v hv ↦ by
      rw [B v]
      have h7 : ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 ≤ S1 := by
        rw [show ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 =
            ∑ w0 ∈ ((Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D)).filter (λ w0 ↦ w0 ∈ U), κ w0 by
          symm; rw [sum_filter]; refine á rfl λ w0 σ ↦ ?_
          by_cases hU : w0 ∈ U; · rw [ite_eq_left hU]
          · rw [ite_eq_right hU]; have k4 := ļ (Ë σ).2
            have ρ : w0 ∣ ∏ i, Ļ o v w0 i := by rw [Ł]; exact ą _ _
            have P : g (log (w0 : ℝ) / c) = 0 := by by_contra hne; exact hU (A w0 (Í (Ë σ).1).1 (k4.2.1.squarefree_of_dvd ρ) (k4.2.2.1.coprime_dvd_left ρ) hne)
            dsimp only [κ]; rw [P, zero_div]]
        exact Ú (λ _ h ↦ (Ë h).2) λ _ _ _ ↦ ã (j _).1 (Á _)
      by_cases hΩ : v ∈ ν
      · rw [ite_eq_left hΩ, mul_pow, mul_div_right_comm, ἁ (ļ hv).2.1, Ė, ← ĭ, ← Ĭ]
        exact Ü (ê (å λ _ _ ↦ ã (j _).1 (Á _)) h7 2)
          (æ λ _ _ ↦ ã (í _) (Á _))
      · rw [ite_eq_right hΩ]; simp only [ν, ě, not_forall] at hΩ; obtain ⟨i, hi⟩ := hΩ; obtain ⟨ι, ψ, h2, _⟩ := ļ hv
        have P : g (log (v i : ℝ) / c) = 0 := by by_contra hne; exact hi (A (v i) (ι i) (ψ.squarefree_of_dvd (à v (ß i))) (h2.coprime_dvd_left (à v (ß i))) hne)
        rw [prod_eq_zero (ß i) P]; simp
    trans ∑ v ∈ ν, (∏ i : ζ, w (v i)) * S1 ^ 2
    · refine (ç h4).trans ?_
      rw [← Ĕ]; exact Ú (λ _ h ↦ (Ë h).2) λ _ _ _ ↦ ä (æ λ _ _ ↦ ã (í _) (Á _)) (í _)
    · rw [← ē, ξ]
  · set ε := ν.filter (λ v ↦ Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)
    set η : (ζ → ℕ) → ℝ := λ v ↦ ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (∏ i, v i)), κ w0
    have φ : ε ⊆ D0 := λ u hu ↦ ż γ β (by linarith [rpow_nonneg (by linarith : (0 : ℝ) ≤ r) (1 / 4 : ℝ)]) (É (Ë hu).1) (Ë hu).2.1 (Ë hu).2.2
    have τ : ∑ v ∈ ν.filter (λ v ↦ ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : ζ, w (v i) ≤
        (2 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * S2 ^ (r - 1) := by
      let e : Ψ (r - 1) ≃ ζ := (Fintype.equivFinOfCardEq (ŋ o)).symm
      rw [show ∑ v ∈ ν.filter (λ v ↦ ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : ζ, w (v i) =
          ∑ u ∈ (Æ (λ _ : Ψ (r - 1) ↦ U)).filter (λ u ↦ ¬ (Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : Ψ (r - 1), w (u i) by
        symm; refine sum_nbij (λ u i ↦ u (e.symm i)) ?_ (λ _ _ _ _ b7 ↦ funext λ k ↦ by simpa using congrFun b7 (e k)) ?_ λ u _ ↦ (e.symm.prod_comp (λ k ↦ w (u k))).symm
        · intro u hu; obtain ⟨b1, k7⟩ := Ë hu
          refine Ì ⟨Ê λ i ↦ É b1 _, ?_⟩
          rwa [e.symm.prod_comp u, e.symm.sum_comp (λ k ↦ log (u k : ℝ) / c)]
        · intro v hv; obtain ⟨C, k7⟩ := Ë hv
          refine ⟨λ k ↦ v (e k), mem_coe.mpr (Ì ⟨Ê λ k ↦ É C _, ?_⟩), funext λ i ↦ by simp⟩
          rwa [e.prod_comp v, e.sum_comp (λ i ↦ log (v i : ℝ) / c)]]
      have c3 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast sub_le r 1
      have a8 : 0 ≤ μ := ã (å λ n hn ↦ ã (ä (ã (ò (by exact_mod_cast (Í (Ë hn).1).1)) γ.le) (í _)) (Á _)) h8.le
      exact Ũ z (sub_le r 1) (by omega) m γ j l ((r : ℝ) - M) h8 (by nlinarith) a7
    have h0 : ∀ v ∈ ε, (∏ i : ζ, w (v i)) * (S1 ^ 2 - 2 * S1 * η v) ≤ (Z v) ^ 2 / ((∏ i, v i).totient : ℝ) := λ v hv ↦ by
      obtain ⟨C, ψ, k8⟩ := Ë hv; have k5 := É C
      have L : U.filter (λ w0 ↦ Coprime w0 (∏ i, v i)) ⊆ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D) := λ w0 σ ↦ by
        obtain ⟨G, a1⟩ := Ë σ; obtain ⟨k3, k2, a9⟩ := Ë G
        have ι : ∀ i, 1 ≤ v i := λ i ↦ (Í (Ë (k5 i)).1).1; have H : 1 ≤ w0 := (Í k3).1
        have ω : w0 * ∏ i, v i ≤ R := by
          rw [β]; refine le_floor ?_
          have b5 : log (w0 : ℝ) ≤ M * c := (ñ (by exact_mod_cast H) ((Nat.le_floor_iff (ā _).le).mp (Í k3).2)).trans_eq (log_exp _)
          have b6 : log ((∏ i, v i : ℕ) : ℝ) ≤ ((r : ℝ) - M) * c := by
            rw [Ė, log_prod λ i _ ↦ by exact_mod_cast (ϰ (by have := ι i; omega)).ne']
            have := Û k8 γ.le; rwa [ē, á rfl λ i _ ↦ div_mul_cancel₀ _ γ.ne'] at this
          rw [← exp_log (show (0 : ℝ) < (w0 * ∏ i, v i : ℕ) by exact_mod_cast Nat.mul_pos H (prod_pos λ i _ ↦ ι i)),
            ė, log_mul (by exact_mod_cast (by omega : w0 ≠ 0)) (by exact_mod_cast (prod_pos λ i _ ↦ ι i).ne')]
          exact ð (by linarith)
        have O : ∏ i, Ļ o v w0 i = w0 * ∏ i, v i := Ł o v w0
        refine Ì ⟨Î ⟨H, (Nat.le_mul_of_pos_right w0 (prod_pos λ i _ ↦ ι i)).trans ω⟩, ?_⟩
        simp only [D, Ŀ, đ, ě]
        refine ⟨λ i ↦ ?_, O.symm ▸ Nat.squarefree_mul_iff.mpr ⟨a1, k2, ψ⟩,
          O.symm ▸ a9.mul_left (û λ k _ ↦ (Ë (k5 k)).2.2), O.symm ▸ ω⟩
        dsimp only [Ļ]; split_ifs with h
        · exact Î ⟨H, (Nat.le_mul_of_pos_right w0 (prod_pos λ k _ ↦ ι k)).trans ω⟩
        · exact Î ⟨ι ⟨i, h⟩, ((Â (prod_pos λ k _ ↦ ι k) (à v (ß ⟨i, h⟩))).trans (Nat.le_mul_of_pos_left _ H)).trans ω⟩
      have c2 := ý U (λ w0 ↦ Coprime w0 (∏ i, v i)) κ
      have J : S1 - η v ≤ ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 := by
        linarith [Ú L (f := κ) λ _ _ _ ↦ ã (j _).1 (Á _)]
      have T : 0 ≤ S1 - η v := by linarith [sum_nonneg (s := U.filter (λ w0 ↦ Coprime w0 (∏ i, v i))) (f := κ) λ _ _ ↦ ã (j _).1 (Á _)]
      rw [B v, mul_pow, mul_div_right_comm, ἁ ψ, Ė, ← ĭ, ← Ĭ]
      exact Ü (by nlinarith [ê T J 2, í (η v)]) (æ λ _ _ ↦ ã (í _) (Á _))
    have E : ∑ v ∈ ν, (∏ i : ζ, w (v i)) * η v ≤ (2 * (r : ℝ) / (q : ℝ)) * S2 ^ (r - 1) * S1 := by
      have Q : ∀ v : ζ → ℕ, η v ≤ ∑ i : ζ, ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 := λ v ↦
        (Ú (λ w0 σ ↦ by
          obtain ⟨G, υ⟩ := Ë σ; rw [coprime_prod_right_iff] at υ; push Not at υ; obtain ⟨i, _, hi⟩ := υ
          exact mem_biUnion.mpr ⟨i, ß _, Ì ⟨G, hi⟩⟩) λ _ _ _ ↦ ã (j _).1 (Á _)).trans
        (Ň univ _ κ λ _ ↦ ã (j _).1 (Á _))
      have h1 : ∑ v ∈ ν, (∏ i : ζ, w (v i)) * η v ≤ ∑ i : ζ, ∑ v ∈ ν, (∏ k : ζ, w (v k)) * ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 := by
        refine (ç λ v _ ↦ Ü (Q v) (æ λ _ _ ↦ ã (í _) (Á _))).trans_eq ?_
        simp_rw [Ē]; exact sum_comm
      have X : ∀ i : ζ, ∑ v ∈ ν, (∏ k : ζ, w (v k)) * ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 ≤ (2 / (q : ℝ)) * S2 ^ (r - 1) * S1 := λ i ↦ by
        let V := {k : ζ // k ≠ i}; let Ω' := Æ (λ _ : V ↦ U)
        have Y : Fintype.card V = r - 2 := by
          have : Fintype.card V = Fintype.card ζ - 1 := by simp [V, Fintype.card_subtype_compl]
          rw [this, ŋ o]; omega
        have k9 : ∑ v ∈ ν, (∏ k : ζ, w (v k)) * ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 =
            (∑ ab ∈ (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2), w ab.1 * κ ab.2) * ∑ u ∈ Ω', ∏ k : V, w (u k) := by
          rw [ē]; simp_rw [Ē]
          trans ∑ F ∈ ν.sigma (λ v ↦ U.filter (λ w0 ↦ ¬ Coprime w0 (v i))), (∏ k : ζ, w (F.1 k)) * κ F.2
          · rw [sum_sigma]
          · simp_rw [← sum_product']
            refine sum_nbij' (λ F ↦ ((F.1 i, F.2), λ k : V ↦ F.1 k.1)) (λ x ↦ ⟨λ k ↦ if h : k = i then x.1.1 else x.2 ⟨k, h⟩, x.1.2⟩) ?_ ?_ ?_ ?_ ?_
            · intro F b0; obtain ⟨C, σ⟩ := mem_sigma.mp b0; obtain ⟨G, υ⟩ := Ë σ
              exact Ð ⟨Ì ⟨Ð ⟨É C _, G⟩, λ hc ↦ υ hc.symm⟩, Ê λ k ↦ É C k.1⟩
            · intro x hx; obtain ⟨S, hu⟩ := Ï hx; obtain ⟨O, υ⟩ := Ë S; obtain ⟨ha, hb⟩ := Ï O
              refine mem_sigma.mpr ⟨Ê λ k ↦ ?_, Ì ⟨hb, by simp [Nat.coprime_comm, υ]⟩⟩
              dsimp only; split_ifs <;> [exact ha; exact É hu _]
            · intro F _; exact Sigma.ext (funext λ k ↦ by dsimp only; split_ifs with h; rw [h]; rfl) (heq_of_eq rfl)
            · intro x _; exact Prod.ext (Prod.ext (by simp) rfl) (funext λ k ↦ by dsimp only; simp [k.2])
            · intro F _; rw [← mul_prod_erase univ (λ k ↦ w (F.1 k)) (ß i),
                show ∏ k ∈ univ.erase i, w (F.1 k) = ∏ k : V, w (F.1 k.1) from prod_bij (λ k hk ↦ (⟨k, (Ñ hk).1⟩ : V)) (λ _ _ ↦ ß _)
                  (λ _ _ _ _ h ↦ Ć Subtype.val h) (λ k _ ↦ ⟨k.1, Ò ⟨k.2, ß _⟩, rfl⟩) (λ _ _ ↦ rfl)]; ring
        rw [k9, show ∑ u ∈ Ω', ∏ k : V, w (u k) = S2 ^ (r - 2) by dsimp only [Ω']; rw [← prod_univ_sum (t := λ _ : V ↦ U) (f := λ _ n ↦ w n), ģ, Ě, Y]]
        have b3 := ř (N := ⌊exp (M * c)⌋₊) (by omega) m (λ n ↦ (g (log (n : ℝ) / c)) ^ 2) (λ n ↦ g (log (n : ℝ) / c))
          (λ _ ↦ í _) (λ _ ↦ (j _).1) (λ a b ha S ↦ ê (j _).1 (Ś γ l ha S) 2) (λ _ _ ha S ↦ Ś γ l ha S)
        refine (Û b3 (î h8.le _)).trans_eq ?_
        rw [show (2 / (q : ℝ)) * S2 * S1 * S2 ^ (r - 2) = (2 / (q : ℝ)) * (S2 * S2 ^ (r - 2)) * S1 by ring, ← pow_succ', show r - 2 + 1 = r - 1 by omega]
      exact ((h1.trans (ç λ i _ ↦ X i)).trans_eq (by rw [ĥ, Ě, ŋ o, Ĝ])).trans
        ((Û (show ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) by exact_mod_cast sub_le r 1) (by positivity)).trans_eq (by ring))
    have a3 : ∑ v ∈ ε, (∏ i : ζ, w (v i)) * (S1 ^ 2 - 2 * S1 * η v) ≤ S_Z2 :=
      (ç h0).trans (Ú φ λ _ _ _ ↦ by positivity)
    have a0 : ∑ v ∈ ε, (∏ i : ζ, w (v i)) * (S1 ^ 2 - 2 * S1 * η v) =
        (∑ v ∈ ε, ∏ i : ζ, w (v i)) * S1 ^ 2 - 2 * S1 * ∑ v ∈ ε, (∏ i : ζ, w (v i)) * η v := by
      simp_rw [mul_sub]; rw [ĕ, ← ē, mul_sum (s := ε)]; congr 1; exact á rfl λ _ _ ↦ by ring
    have χ : ∑ v ∈ ε, (∏ i : ζ, w (v i)) * η v ≤ (2 * (r : ℝ) / (q : ℝ)) * S2 ^ (r - 1) * S1 :=
      (Ú (filter_subset _ _) λ _ _ _ ↦ ä (æ λ _ _ ↦ ã (í _) (Á _))
        (å λ _ _ ↦ ã (j _).1 (Á _))).trans E
    have θ := ý ν (λ v ↦ Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M) (λ v ↦ ∏ i : ζ, w (v i))
    rw [ξ] at θ
    have k1 : 2 * S1 * ∑ v ∈ ε, (∏ i : ζ, w (v i)) * η v ≤ (4 * (r : ℝ) ^ 2 / (q : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) :=
      ((Ü χ (by linarith)).trans_eq (by ring : 2 * S1 * ((2 * (r : ℝ) / (q : ℝ)) * S2 ^ (r - 1) * S1) = (4 * (r : ℝ) / (q : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2))).trans
        (Û (Ý (by nlinarith) h9.le) (by positivity))
    have h5 := Û τ (í S1)
    have k6 : (∑ v ∈ ε, ∏ i : ζ, w (v i)) * S1 ^ 2 +
        (∑ v ∈ ν.filter (λ v ↦ ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : ζ, w (v i)) * S1 ^ 2 = S2 ^ (r - 1) * S1 ^ 2 := by rw [← add_mul, θ]
    linarith [show (4 * (r : ℝ) ^ 2 / (q : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) + (2 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * S2 ^ (r - 1) * S1 ^ 2 =
      (6 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) by ring]
lemma ἄ {r K h R : ℕ} (l : 16 ≤ r) (t : 6 ≤ h) (q : 4 * r ^ 2 ≤ h)
    (o : 1 ≤ R) (a : ∀ p : ℕ, p.Prime → p ≤ h → p ∣ K)
    {c : ℝ} (s : 0 < c) (m : R = ⌊exp ((r : ℝ) * c)⌋₊)
    {g : ℝ → ℝ} (k : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (b : Ĉ g (Č 0))
    (f : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (Icc 1 ⌊exp (M * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (log (n : ℝ) / c) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / c) * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / c) ^ 2 * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i : Ψ r, g (log (d i : ℝ) / c)
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
      ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤
      (20 * (r : ℝ) ^ 2 / (h : ℝ) + 20 / √(r : ℝ)) * S2 ^ r ∧
    ∀ i₀ : Ψ r,
      |(∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
          if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S2 ^ (r - 1) * S1 ^ 2| ≤
        (200 * (r : ℝ) ^ 2 / (h : ℝ) + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro M U S2 S1 μ σ2 ε ι ξ γ D y lam
  refine ⟨Ἇ l t q o a s m k b f ε ξ γ, λ i₀ ↦ ?_⟩
  have α : ∀ d ∈ D, 0 ≤ y d := λ _ _ ↦ æ λ _ _ ↦ (k _).1
  have z : ∀ u ∈ D, ∀ w ∈ D, (∀ i, u i ∣ w i) → y w ≤ y u := λ u υ w τ θ ↦
    è (λ _ _ ↦ (k _).1) λ i _ ↦ Ś s b ((ļ υ).1 i) (Â ((ļ τ).1 i) (θ i))
  have σ := ů l t q o a i₀ y α z
  have η := Ž l t a s m k b f i₀ ε ι ξ γ
  dsimp only at σ η
  set Z : ({i : Ψ r // i ≠ i₀} → ℕ) → ℝ := λ v ↦ ∑ ζ ∈ (Icc 1 R).filter (λ ζ ↦ Ļ i₀ v ζ ∈ D), y (Ļ i₀ v ζ) / (ζ.totient : ℝ)
  set x := ∑ u ∈ Ŀ {i : Ψ r // i ≠ i₀} K R, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
  have β : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have ν : |(∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
        if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - x| ≤
      (108 * (r : ℝ) ^ 2 / (h : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := σ.trans (Ü η.1 (by positivity))
  have κ : |x - S2 ^ (r - 1) * S1 ^ 2| ≤ (6 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) :=
    abs_le.mpr ⟨by linarith [η.2], by linarith [η.1, show (0 : ℝ) ≤ (6 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) by positivity]⟩
  have δ := Ā ((∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
      if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - x) (x - S2 ^ (r - 1) * S1 ^ 2)
  rw [Ĵ] at δ
  have ρ : (114 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) ≤ (200 * (r : ℝ) ^ 2 / (h : ℝ) + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) :=
    Û (add_le_add (Ý (by nlinarith) β.le)
      (Ý (by norm_num) (sqrt_nonneg _))) (by positivity)
  linarith [show (108 * (r : ℝ) ^ 2 / (h : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) + (6 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) =
    (114 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) by ring]
lemma ũ {a b : ℤ} (d : a ≤ b) {m : ℕ} (e : 1 ≤ m) (c : Φ m) :
    |(((Icc a b).filter (λ n : ℤ ↦ (n : Φ m) = c)).card : ℝ) - ((b - a + 1 : ℤ) : ℝ) / m| ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  have s : 0 < m := by omega
  let h := (c - (a : Φ m)).val
  have w : h < m := ZMod.val_lt _
  let L := (b - a + 1).toNat
  have ε : (L : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
  let q := L / m; let f := L % m
  have u : L = q * m + f := by rw [ĩ]; exact (Nat.div_add_mod L m).symm
  have o : f < m := mod_lt L s
  let K := if h < f then q + 1 else q
  have j : ((Icc a b).filter (λ n : ℤ ↦ (n : Φ m) = c)).card = K := by
    rw [← card_range K]; symm
    refine card_bij (λ k _ ↦ a + ((k * m + h : ℕ) : ℤ)) (λ k v ↦ ?_)
      (λ θ _ η _ δ ↦ Nat.eq_of_mul_eq_mul_right s (by omega)) (λ n y ↦ ?_)
    · rw [mem_range] at v
      have γ : k * m + h < L := by
        dsimp only [K] at v; split_ifs at v
        · rcases eq_or_lt_of_le (by omega : k ≤ q) with rfl | hlt
          · omega
          · have := Nat.mul_le_mul_right m hlt; nlinarith
        · have := Nat.mul_le_mul_right m v; nlinarith
      refine Ì ⟨Î ⟨by omega, by omega⟩, ?_⟩
      push_cast; rw [ZMod.natCast_self, ğ, Ġ, ZMod.natCast_zmod_val, add_sub_cancel]
    · rw [đ, ġ] at y
      let t := (n - a).toNat
      have z : (t : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
      have g : (t : Φ m) = (h : Φ m) := by
        have ζ : ((t : ℤ) : Φ m) = (n : Φ m) - (a : Φ m) := by rw [z]; push_cast; rfl
        rw [ZMod.natCast_zmod_val, ← y.2]; simpa using ζ
      have p : t % m = h := by
        have := Ć ZMod.val g
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt w] at this
      have l : (t / m) * m + h = t := by rw [ĩ, ← p]; exact Nat.div_add_mod t m
      refine ⟨t / m, mem_range.mpr ?_, by omega⟩
      have β : t / m ≤ q := Nat.div_le_div_right (by omega)
      dsimp only [K]; split_ifs with hlt
      · omega
      · by_contra hge; rw [show t / m = q by omega] at l; omega
  rw [j, ← ε]
  have r : (0 : ℝ) < m := by positivity
  have x : ((L : ℤ) : ℝ) / m = (q : ℝ) + (f : ℝ) / m := by
    have : ((L : ℤ) : ℝ) = (q : ℝ) * m + f := by exact_mod_cast u
    rw [this, add_div, mul_div_cancel_right₀ _ r.ne']
  have α : (f : ℝ) / m ≤ 1 := (ø r).mpr (by exact_mod_cast o.le)
  rw [x]; dsimp only [K]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (f : ℝ) / m by positivity])
lemma ŗ {ι : Type*} [ć ι] (s : Ξ ι) (m : ι → ℕ)
    (c : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (m i) (m j)) :
    Nonempty (Φ (∏ i ∈ s, m i) ≃+* (∀ i : s, Φ (m i.1))) := by
  induction s using È with
  | empty =>
    rw [prod_empty]
    exact ⟨RingEquiv.ofBijective (RingHom.pi λ i ↦ (Finset.notMem_empty i.1 i.2).elim)
      ⟨λ a b _ ↦ Subsingleton.elim a b, λ _ ↦ ⟨0, funext λ i ↦ (Finset.notMem_empty i.1 i.2).elim⟩⟩⟩
  | @insert i s hi ih =>
    obtain ⟨es⟩ := ih λ j d k n g ↦ c j (Ø d) k (Ø n) g
    have l : Coprime (m i) (∏ j ∈ s, m j) := ü λ j d ↦
      c i (Ù _ _) j (Ø d) (λ e ↦ hi (e ▸ d))
    let o : Φ (m i) × (∀ j : ↥s, Φ (m j.1)) ≃+* (∀ j : ↥(insert i s), Φ (m j.1)) :=
      { toFun := λ x j ↦ if h : j.1 = i then cast (Ć (λ k ↦ Φ (m k)) h.symm) x.1 else x.2 ⟨j.1, (mem_insert.mp j.2).resolve_left h⟩
        invFun := λ f ↦ (f ⟨i, Ù _ _⟩, λ j ↦ f ⟨j.1, Ø j.2⟩)
        left_inv := λ ⟨a, b⟩ ↦ Prod.ext (by simp) (funext λ j ↦ by dsimp only; rw [dif_neg (show j.1 ≠ i from λ h ↦ hi (h ▸ j.2))])
        right_inv := λ f ↦ funext λ ⟨j, d⟩ ↦ by dsimp only; split_ifs with h; subst h; rfl; rfl
        map_mul' := λ x y ↦ funext λ ⟨j, d⟩ ↦ by dsimp only; split_ifs with h; subst h; simp; simp [h]
        map_add' := λ x y ↦ funext λ ⟨j, d⟩ ↦ by dsimp only; split_ifs with h; subst h; simp; simp [h] }
    exact ⟨((ZMod.ringEquivCongr (prod_insert hi)).trans (ZMod.chineseRemainder l)).trans
      ((RingEquiv.prodCongr (RingEquiv.refl _) es).trans o)⟩
end OMA_FGKMT_H4
end
end FgkmtInput1214
