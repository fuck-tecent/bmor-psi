import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCompletionPart2
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset
open scoped BigOperators Classical
noncomputable section
theorem triple_K2_common_factors (a : ℤ) (d Q₀ Q' H₁ H₂ H₃ : ℕ)
    (hd : 1 ≤ d) (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q') (hH₁ : 1 ≤ H₁) (_hH₂ : 1 ≤ H₂) (_hH₃ : 1 ≤ H₃)
    {σ₁ σ₂ σ₃ : ℤ} (hσ₁ : σ₁ = -1 ∨ σ₁ = 1) (hσ₂ : σ₂ = -1 ∨ σ₂ = 1) (hσ₃ : σ₃ = -1 ∨ σ₃ = 1)
    (b₁ b₂ b₃ : ZMod d) (M_fin : Finset ℕ) (c α : ℕ → ℂ) {B_K2 : ℝ} (hB_K2 : 0 ≤ B_K2)
    (hK2 : ∀ (d₀ d₁ e₁ e₂ e₃ : ℕ) (b₁' b₂' b₃' : ZMod d),
      1 ≤ d₀ → d₀ ≤ min Q' H₁ → 1 ≤ d₁ → d₀ * d₁ ≤ Q' →
      Squarefree (d₀ * d₁) → Nat.Coprime (d₀ * d₁) (a.natAbs * d) →
      e₁ ∣ d₁ → e₂ ∣ d₁ → e₃ ∣ d₁ → d₁ ∣ e₁ * e₂ * e₃ →
      Nat.gcd (Nat.gcd e₁ e₂) e₃ = 1 →
      ‖K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c α‖ ≤
        B_K2 * (d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) :
    ‖FsumBoxSqfree a d Q₀ Q' H₁ H₂ H₃ σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin c α‖ ≤
      (Q' : ℝ) * B_K2 * (Real.log (H₁ : ℝ) + 1) * (Real.log (Q' : ℝ) + 1) ^ 8 := by
  have : NeZero d := ⟨by omega⟩
  have hQ'1 : 1 ≤ Q' := by omega
  have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'1
  let Qsq := (Finset.Icc Q₀ Q').filter (fun q => Squarefree q ∧ Nat.Coprime q (a.natAbs * d))
  let K₁ := (Finset.Icc 1 H₁).filter (fun k : ℕ => ((σ₁ * (k : ℤ) : ℤ) : ZMod d) = b₁)
  let K₂ := (Finset.Icc 1 H₂).filter (fun k : ℕ => ((σ₂ * (k : ℤ) : ℤ) : ZMod d) = b₂)
  let K₃ := (Finset.Icc 1 H₃).filter (fun k : ℕ => ((σ₃ * (k : ℤ) : ℤ) : ZMod d) = b₃)
  let Full := Qsq ×ˢ (K₁ ×ˢ (K₂ ×ˢ K₃))
  let termFull (x : ℕ × (ℕ × (ℕ × ℕ))) : ℂ :=
    c x.1 * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m x.1), α m *
      Fsum0 x.1 ((σ₁ * (x.2.1 : ℤ) : ℤ) : ZMod x.1) ((σ₂ * (x.2.2.1 : ℤ) : ℤ) : ZMod x.1)
           ((σ₃ * (x.2.2.2 : ℤ) : ℤ) : ZMod x.1)
           ((a : ZMod x.1) * ((m : ZMod x.1) * (d : ZMod x.1) ^ 3)⁻¹)

  have hflat' : FsumBoxSqfree a d Q₀ Q' H₁ H₂ H₃ σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin c α =
      ∑ x ∈ Full, termFull x := by
    unfold FsumBoxSqfree
    dsimp only [Full, termFull]
    rw [Finset.sum_product]
    refine sum_congr rfl fun q _ => ?_
    have hprod2 :
        (∑ y ∈ K₁ ×ˢ (K₂ ×ˢ K₃),
          c q * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
            Fsum0 q ((σ₁ * (y.1 : ℤ) : ℤ) : ZMod q) ((σ₂ * (y.2.1 : ℤ) : ℤ) : ZMod q)
                 ((σ₃ * (y.2.2 : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) =
        c q * ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, ∑ k₃ ∈ K₃, ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
          Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
               ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹) := by
      simp only [Finset.sum_product, ← mul_sum]
    rw [hprod2]
    refine congrArg (c q * ·) ?_
    have hpull :
        (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
          ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, ∑ k₃ ∈ K₃,
            Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) =
        ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, ∑ k₃ ∈ K₃,
          α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
               ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹) := by
      refine sum_congr rfl fun m _ => ?_
      simp only [mul_sum]
    rw [hpull, sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_comm

  let π (x : ℕ × (ℕ × (ℕ × ℕ))) : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) :=
    let q := x.1; let k₁ := x.2.1; let k₂ := x.2.2.1; let k₃ := x.2.2.2
    let d₀ := Nat.gcd (Nat.gcd (Nat.gcd k₁ k₂) k₃) q
    let d₁ := Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) (q / d₀)
    ((d₀, d₁), (Nat.gcd (k₁ / d₀) d₁, (Nat.gcd (k₂ / d₀) d₁, Nat.gcd (k₃ / d₀) d₁)))
  let D01 := (Finset.Icc 1 (min Q' H₁) ×ˢ Finset.Icc 1 Q').filter
    (fun p => p.1 * p.2 ≤ Q' ∧ Squarefree (p.1 * p.2) ∧ Nat.Coprime (p.1 * p.2) (a.natAbs * d))
  let Eset (d₁ : ℕ) := (d₁.divisors ×ˢ (d₁.divisors ×ˢ d₁.divisors)).filter
    (fun e => d₁ ∣ e.1 * e.2.1 * e.2.2 ∧ Nat.gcd (Nat.gcd e.1 e.2.1) e.2.2 = 1)
  let Params := (D01 ×ˢ (Finset.Icc 1 Q' ×ˢ (Finset.Icc 1 Q' ×ˢ Finset.Icc 1 Q'))).filter
    (fun pe => pe.2 ∈ Eset pe.1.2)
  have hmaps : ∀ x ∈ Full, π x ∈ Params := by
    rintro ⟨q, ⟨k₁, ⟨k₂, k₃⟩⟩⟩ hx
    obtain ⟨hq, hk⟩ := mem_product.mp hx
    obtain ⟨hk1, hk23⟩ := mem_product.mp hk
    obtain ⟨hk2, hk3⟩ := mem_product.mp hk23
    obtain ⟨hqI, hqsq, hqcop⟩ := mem_filter.mp hq
    obtain ⟨hqlo, hqhi⟩ := mem_Icc.mp hqI
    obtain ⟨hk1lo, hk1hi⟩ := mem_Icc.mp (mem_filter.mp hk1).1
    obtain ⟨hk2lo, _⟩ := mem_Icc.mp (mem_filter.mp hk2).1
    obtain ⟨hk3lo, _⟩ := mem_Icc.mp (mem_filter.mp hk3).1
    dsimp only at hqlo hqhi hk1lo hk1hi hk2lo hk3lo
    have hq_pos : 0 < q := by omega
    have hk1_pos : 0 < k₁ := by omega
    let d₀ := Nat.gcd (Nat.gcd (Nat.gcd k₁ k₂) k₃) q
    have hd₀_q : d₀ ∣ q := Nat.gcd_dvd_right _ _
    have hd₀_k1 : d₀ ∣ k₁ := ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
    have hd₀_k2 : d₀ ∣ k₂ := ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
    have hd₀_k3 : d₀ ∣ k₃ := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_q hq_pos
    have hd₀_le_q : d₀ ≤ Q' := (Nat.le_of_dvd hq_pos hd₀_q).trans hqhi
    have hd₀_le_H1 : d₀ ≤ H₁ := (Nat.le_of_dvd hk1_pos hd₀_k1).trans hk1hi
    let q' := q / d₀
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq_pos hd₀_q) hd₀_pos
    let d₁ := Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'
    have hd₁_q' : d₁ ∣ q' := Nat.gcd_dvd_right _ _
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_q' hq'_pos
    have hd01_q : d₀ * d₁ ∣ q := by
      have := Nat.mul_dvd_mul_left d₀ hd₁_q'; rwa [Nat.mul_div_cancel' hd₀_q] at this
    have hd01_le : d₀ * d₁ ≤ Q' := (Nat.le_of_dvd hq_pos hd01_q).trans hqhi
    have hd₁_le : d₁ ≤ Q' := (Nat.le_mul_of_pos_left d₁ hd₀_pos).trans hd01_le
    have hsq01 : Squarefree (d₀ * d₁) := hqsq.squarefree_of_dvd hd01_q
    have hcop01 : Nat.Coprime (d₀ * d₁) (a.natAbs * d) := hqcop.coprime_dvd_left hd01_q
    let e₁ := Nat.gcd (k₁ / d₀) d₁
    let e₂ := Nat.gcd (k₂ / d₀) d₁
    let e₃ := Nat.gcd (k₃ / d₀) d₁
    have he1_d1 : e₁ ∣ d₁ := Nat.gcd_dvd_right _ _
    have he2_d1 : e₂ ∣ d₁ := Nat.gcd_dvd_right _ _
    have he3_d1 : e₃ ∣ d₁ := Nat.gcd_dvd_right _ _
    have he1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he1_d1 hd₁_pos
    have he2_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos he2_d1 hd₁_pos
    have he3_pos : 0 < e₃ := Nat.pos_of_dvd_of_pos he3_d1 hd₁_pos
    have hd1_sq : Squarefree d₁ := hsq01.of_mul_right
    have hd1_dvd_e' : d₁ ∣ e₁ * e₂ * e₃ := by
      have hcop_prod : ∀ p : ℕ, p.Prime → p ∣ d₁ → p ∣ e₁ * e₂ * e₃ := by
        intro p hpp hpd1
        have hp_prod : p ∣ (k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀) := hpd1.trans (Nat.gcd_dvd_left _ _)
        rcases hpp.dvd_mul.mp hp_prod with h12 | h3
        · rcases hpp.dvd_mul.mp h12 with h1 | h2
          · exact ((Nat.dvd_gcd h1 hpd1).trans (dvd_mul_right e₁ e₂)).trans (dvd_mul_right _ e₃)
          · exact ((Nat.dvd_gcd h2 hpd1).trans (dvd_mul_left e₂ e₁)).trans (dvd_mul_right _ e₃)
        · exact (Nat.dvd_gcd h3 hpd1).trans (dvd_mul_left e₃ _)
      have haux : ∀ m : ℕ, Squarefree m → m ≠ 0 → (∀ p, p.Prime → p ∣ m → p ∣ e₁ * e₂ * e₃) → m ∣ e₁ * e₂ * e₃ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hsqm hm0 hdivp
          by_cases hm1 : m = 1
          · subst hm1; exact one_dvd _
          · let p := m.minFac
            have hp := Nat.minFac_prime hm1
            have hpm := Nat.minFac_dvd m
            have hcop_pm : Nat.Coprime p (m / p) := by
              have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
              rw [← hm_eq] at hsqm; exact (Nat.squarefree_mul_iff.mp hsqm).1
            have hdiv_mp : m / p ∣ e₁ * e₂ * e₃ :=
              ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt)
                (hsqm.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm))
                (by have := Nat.mul_div_cancel' hpm; intro hz; rw [hz, mul_zero] at this; exact hm0 this.symm)
                (fun r hr hrm => hdivp r hr (hrm.trans (Nat.div_dvd_of_dvd hpm)))
            have hmul := hcop_pm.mul_dvd_of_dvd_of_dvd (hdivp p hp hpm) hdiv_mp
            rwa [Nat.mul_div_cancel' hpm] at hmul
      exact haux d₁ hd1_sq hd₁_pos.ne' hcop_prod
    have hgcd_e : Nat.gcd (Nat.gcd e₁ e₂) e₃ = 1 := by
      have hg_d1 : Nat.gcd (Nat.gcd e₁ e₂) e₃ ∣ d₁ := (Nat.gcd_dvd_right _ _).trans he3_d1
      have hg_q' : Nat.gcd (Nat.gcd e₁ e₂) e₃ ∣ q' := hg_d1.trans hd₁_q'
      have hg_k1 : Nat.gcd (Nat.gcd e₁ e₂) e₃ ∣ k₁ / d₀ :=
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
      have hg_k2 : Nat.gcd (Nat.gcd e₁ e₂) e₃ ∣ k₂ / d₀ :=
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
      have hg_k3 : Nat.gcd (Nat.gcd e₁ e₂) e₃ ∣ k₃ / d₀ :=
        (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
      have hg_all : Nat.gcd (Nat.gcd e₁ e₂) e₃ ∣ Nat.gcd (Nat.gcd (Nat.gcd (k₁ / d₀) (k₂ / d₀)) (k₃ / d₀)) q' :=
        Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hg_k1 hg_k2) hg_k3) hg_q'
      have hcop_all : Nat.gcd (Nat.gcd (Nat.gcd (k₁ / d₀) (k₂ / d₀)) (k₃ / d₀)) q' = 1 := by
        have h1 : d₀ * Nat.gcd (Nat.gcd (Nat.gcd (k₁ / d₀) (k₂ / d₀)) (k₃ / d₀)) q' = d₀ := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left,
            Nat.mul_div_cancel' hd₀_k1, Nat.mul_div_cancel' hd₀_k2,
            Nat.mul_div_cancel' hd₀_k3, Nat.mul_div_cancel' hd₀_q]
        exact Nat.eq_of_mul_eq_mul_left hd₀_pos (h1.trans (mul_one d₀).symm)
      rw [hcop_all] at hg_all; exact Nat.dvd_one.mp hg_all
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hd₀_pos, le_min hd₀_le_q hd₀_le_H1⟩, mem_Icc.mpr ⟨hd₁_pos, hd₁_le⟩⟩,
        ⟨hd01_le, hsq01, hcop01⟩⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨he1_pos, (Nat.le_of_dvd hd₁_pos he1_d1).trans hd₁_le⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨he2_pos, (Nat.le_of_dvd hd₁_pos he2_d1).trans hd₁_le⟩,
          mem_Icc.mpr ⟨he3_pos, (Nat.le_of_dvd hd₁_pos he3_d1).trans hd₁_le⟩⟩⟩⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he1_d1, hd₁_pos.ne'⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he2_d1, hd₁_pos.ne'⟩,
        Nat.mem_divisors.mpr ⟨he3_d1, hd₁_pos.ne'⟩⟩⟩, hd1_dvd_e', hgcd_e⟩


  have hfiber_bd : ∀ pe ∈ Params,
      ‖∑ x ∈ Full.filter (fun x => π x = pe), termFull x‖ ≤
        (Q' : ℝ) * B_K2 / ((pe.1.1 : ℝ) * (pe.1.2 : ℝ)) := by
    rintro ⟨⟨d₀, d₁⟩, ⟨e₁, ⟨e₂, e₃⟩⟩⟩ hpe
    obtain ⟨hpe_prod, he_mem⟩ := mem_filter.mp hpe
    obtain ⟨hd01_mem, _⟩ := mem_product.mp hpe_prod
    obtain ⟨hd01_I, hd01_le, hsq01, hcop01⟩ := mem_filter.mp hd01_mem
    obtain ⟨hd0_I, hd1_I⟩ := mem_product.mp hd01_I
    obtain ⟨hd0_1, hd0_min⟩ := mem_Icc.mp hd0_I
    obtain ⟨hd1_1, _⟩ := mem_Icc.mp hd1_I
    dsimp only at hd0_1 hd0_min hd1_1 hd01_le hsq01 hcop01
    have hd0_pos : 0 < d₀ := by omega
    have hd1_pos : 0 < d₁ := by omega
    obtain ⟨he_div, hd1_dvd_e, hgcd_e⟩ := mem_filter.mp he_mem
    obtain ⟨he1_div, he23_div⟩ := mem_product.mp he_div
    obtain ⟨he2_div, he3_div⟩ := mem_product.mp he23_div
    have he1 : e₁ ∣ d₁ := (Nat.mem_divisors.mp he1_div).1
    have he2 : e₂ ∣ d₁ := (Nat.mem_divisors.mp he2_div).1
    have he3 : e₃ ∣ d₁ := (Nat.mem_divisors.mp he3_div).1
    have he1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he1 hd1_pos
    have he2_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos he2 hd1_pos
    have he3_pos : 0 < e₃ := Nat.pos_of_dvd_of_pos he3 hd1_pos
    have : NeZero d₀ := ⟨hd0_pos.ne'⟩
    have : NeZero d₁ := ⟨hd1_pos.ne'⟩
    have hd01_pos : 0 < d₀ * d₁ := Nat.mul_pos hd0_pos hd1_pos
    have hsq1 : Squarefree d₁ := hsq01.of_mul_right

    have hcop_d0e_d (e : ℕ) (he : e ∣ d₁) : Nat.Coprime (d₀ * e) d :=
      (hcop01.coprime_dvd_right (dvd_mul_left d a.natAbs)).coprime_dvd_left (Nat.mul_dvd_mul_left d₀ he)
    let b₁' : ZMod d := b₁ * ((σ₁ * ((d₀ * e₁ : ℕ) : ℤ) : ℤ) : ZMod d)⁻¹
    let b₂' : ZMod d := b₂ * ((σ₂ * ((d₀ * e₂ : ℕ) : ℤ) : ℤ) : ZMod d)⁻¹
    let b₃' : ZMod d := b₃ * ((σ₃ * ((d₀ * e₃ : ℕ) : ℤ) : ℤ) : ZMod d)⁻¹
    have hmod_iff (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) (e : ℕ) (he : e ∣ d₁) (b : ZMod d) (k : ℕ) :
        (((σ * ((d₀ * e * k : ℕ) : ℤ) : ℤ) : ZMod d) = b) ↔
          (k : ZMod d) = b * ((σ * ((d₀ * e : ℕ) : ℤ) : ℤ) : ZMod d)⁻¹ := by
      have hσ_u : IsUnit (σ : ZMod d) := by
        rcases hσ with rfl | rfl
        · simp only [Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
        · simp only [Int.cast_one]; exact isUnit_one
      have hde_u : IsUnit ((d₀ * e : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop_d0e_d e he)
      have hu : IsUnit ((σ * ((d₀ * e : ℕ) : ℤ) : ℤ) : ZMod d) := by
        rw [Int.cast_mul, Int.cast_natCast]; exact hσ_u.mul hde_u
      obtain ⟨u, hu_eq⟩ := hu
      have hcast : ((σ * ((d₀ * e * k : ℕ) : ℤ) : ℤ) : ZMod d) = (u : ZMod d) * (k : ZMod d) := by
        rw [hu_eq]; push_cast; ring
      rw [hcast, ← hu_eq, ZMod.inv_coe_unit]
      constructor
      · intro h
        have h1 := congrArg (· * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) h
        have hcan : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (k : ZMod d) = ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) * (k : ZMod d) := by rw [hcan, one_mul]
          _ = ((u : ZMod d) * (k : ZMod d)) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) := by ring
          _ = b * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) := h1
      · intro h; rw [h]
        have hcan : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (u : ZMod d) * (b * ((u⁻¹ : (ZMod d)ˣ) : ZMod d))
            = b * ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ring
          _ = b := by rw [hcan, mul_one]
    let Q''_set := (Finset.Icc ((Q₀ + d₀ * d₁ - 1) / (d₀ * d₁)) (Q' / (d₀ * d₁))).filter
      (fun q'' => Squarefree q'' ∧ Nat.Coprime q'' (a.natAbs * d * (d₀ * d₁)))
    let K₁''_set (q'' : ℕ) := (Finset.Icc 1 (H₁ / (d₀ * e₁))).filter
      (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (q'' * (d₁ / e₁)))
    let K₂''_set (q'' : ℕ) := (Finset.Icc 1 (H₂ / (d₀ * e₂))).filter
      (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (q'' * (d₁ / e₂)))
    let K₃''_set (q'' : ℕ) := (Finset.Icc 1 (H₃ / (d₀ * e₃))).filter
      (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (q'' * (d₁ / e₃)))
    let Target := Q''_set.sigma (fun q'' => K₁''_set q'' ×ˢ (K₂''_set q'' ×ˢ K₃''_set q''))
    have hbij :
        (∑ x ∈ Full.filter (fun x => π x = ((d₀, d₁), (e₁, (e₂, e₃)))), termFull x) =
        ((d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (((Q' : ℝ) / ((d₀ * d₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
          K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c α := by

      have hrhs_target :
          ((d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (((Q' : ℝ) / ((d₀ * d₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
            K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c α =
          ∑ y ∈ Target,
            (d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (y.1 : ℂ) * c (d₀ * d₁ * y.1) *
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * y.1)), α m *
                Kl30 y.1 (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod y.1) *
                     ((y.2.1 * y.2.2.1 * y.2.2.2 : ℕ) : ZMod y.1) *
                     ((m : ZMod y.1) * ((d * d₁ : ℕ) : ZMod y.1) ^ 3)⁻¹) := by
        unfold K2Sum
        dsimp only [Target]
        rw [Finset.sum_sigma, mul_sum]
        refine sum_congr rfl fun q'' _ => ?_
        simp only [Finset.sum_product]
        have hpull_m :
            (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
              ∑ k₁'' ∈ K₁''_set q'', ∑ k₂'' ∈ K₂''_set q'', ∑ k₃'' ∈ K₃''_set q'',
                Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                     ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                     ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹)) =
            ∑ k₁'' ∈ K₁''_set q'', ∑ k₂'' ∈ K₂''_set q'', ∑ k₃'' ∈ K₃''_set q'',
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
                Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                     ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                     ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹) := by
          have h1 : ∀ m, α m * (∑ k₁'' ∈ K₁''_set q'', ∑ k₂'' ∈ K₂''_set q'', ∑ k₃'' ∈ K₃''_set q'',
              Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                   ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                   ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹)) =
              ∑ k₁'' ∈ K₁''_set q'', ∑ k₂'' ∈ K₂''_set q'', ∑ k₃'' ∈ K₃''_set q'',
                α m * Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                     ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                     ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹) := fun m => by simp only [mul_sum]
          simp_rw [h1]
          rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
        change ((d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (((Q' : ℝ) / ((d₀ * d₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
            (((((d₀ * d₁ * q'' : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) * c (d₀ * d₁ * q'') *
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
                ∑ k₁'' ∈ K₁''_set q'', ∑ k₂'' ∈ K₂''_set q'', ∑ k₃'' ∈ K₃''_set q'',
                  Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                       ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                       ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹)) = _
        rw [hpull_m]
        have hcoeff :
            ((d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (((Q' : ℝ) / ((d₀ * d₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
              (((((d₀ * d₁ * q'' : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) * c (d₀ * d₁ * q'')) =
            (d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (q'' : ℂ) * c (d₀ * d₁ * q'') := by
          have hd0c : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
          have hd1c : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
          have hQ'c : (Q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hd0c, hd1c, hQ'c]
        rw [← mul_assoc, hcoeff, mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [mul_sum]
      rw [hrhs_target]

      refine Finset.sum_bij
        (fun x _ => ⟨x.1 / (d₀ * d₁), (x.2.1 / (d₀ * e₁), (x.2.2.1 / (d₀ * e₂), x.2.2.2 / (d₀ * e₃)))⟩)
        ?_ ?_ ?_ ?_
      · rintro ⟨q, ⟨k₁, ⟨k₂, k₃⟩⟩⟩ hx
        obtain ⟨hxF, hpi⟩ := mem_filter.mp hx
        obtain ⟨hq, hk⟩ := mem_product.mp hxF
        obtain ⟨hk1, hk23⟩ := mem_product.mp hk
        obtain ⟨hk2, hk3⟩ := mem_product.mp hk23
        obtain ⟨hqI, hqsq, hqcop⟩ := mem_filter.mp hq
        obtain ⟨hqlo, hqhi⟩ := mem_Icc.mp hqI
        obtain ⟨hk1I, hk1m⟩ := mem_filter.mp hk1
        obtain ⟨hk2I, hk2m⟩ := mem_filter.mp hk2
        obtain ⟨hk3I, hk3m⟩ := mem_filter.mp hk3
        have hd0_eq : Nat.gcd (Nat.gcd (Nat.gcd k₁ k₂) k₃) q = d₀ := by
          simpa [π] using congrArg (fun t => t.1.1) hpi
        have hd1_eq : Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) (q / d₀) = d₁ := by
          have := congrArg (fun t => t.1.2) hpi; simpa [π, hd0_eq] using this
        have he1_eq : Nat.gcd (k₁ / d₀) d₁ = e₁ := by
          have := congrArg (fun t => t.2.1) hpi; simpa [π, hd0_eq, hd1_eq] using this
        have he2_eq : Nat.gcd (k₂ / d₀) d₁ = e₂ := by
          have := congrArg (fun t => t.2.2.1) hpi; simpa [π, hd0_eq, hd1_eq] using this
        have he3_eq : Nat.gcd (k₃ / d₀) d₁ = e₃ := by
          have := congrArg (fun t => t.2.2.2) hpi; simpa [π, hd0_eq, hd1_eq] using this
        have hd0_q : d₀ ∣ q := hd0_eq ▸ Nat.gcd_dvd_right _ _
        have hd1_q' : d₁ ∣ q / d₀ := hd1_eq ▸ Nat.gcd_dvd_right _ _
        have hd01_q : d₀ * d₁ ∣ q := by
          have := Nat.mul_dvd_mul_left d₀ hd1_q'; rwa [Nat.mul_div_cancel' hd0_q] at this
        let q'' := q / (d₀ * d₁)
        have hq_eq : d₀ * d₁ * q'' = q := Nat.mul_div_cancel' hd01_q
        have hq''_pos : 0 < q'' := Nat.div_pos (Nat.le_of_dvd (by omega) hd01_q) hd01_pos
        have hq''_sq : Squarefree q'' := hqsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd01_q)
        have hq''_cop01 : Nat.Coprime (d₀ * d₁) q'' := by
          rw [← hq_eq] at hqsq; exact (Nat.squarefree_mul_iff.mp hqsq).1
        have hq''_cop_ad : Nat.Coprime q'' (a.natAbs * d) :=
          hqcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd01_q)
        have hq''_lo : (Q₀ + d₀ * d₁ - 1) / (d₀ * d₁) ≤ q'' := by
          rw [Nat.div_le_iff_le_mul_add_pred hd01_pos]; omega
        have hq''_hi : q'' ≤ Q' / (d₀ * d₁) := Nat.div_le_div_right hqhi
        have hq''_mem : q'' ∈ Q''_set := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hq''_lo, hq''_hi⟩, hq''_sq, hq''_cop_ad.mul_right hq''_cop01.symm⟩
        have hcop_prod_q'' : Nat.Coprime ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' := by
          have hq'_eq : d₁ * q'' = q / d₀ := by
            have := congrArg (· / d₀) hq_eq
            rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd0_pos] at this; exact this
          have h1 : d₁ * Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' ∣
              Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) (q / d₀) := by
            have hcop_l : Nat.Coprime d₁ (Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'') :=
              (hq''_cop01.coprime_dvd_left (dvd_mul_left d₁ d₀)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
            exact hcop_l.mul_dvd_of_dvd_of_dvd (dvd_of_eq hd1_eq.symm)
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (hq'_eq ▸ dvd_mul_left q'' d₁)))
          rw [hd1_eq] at h1
          have h2 : Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' ∣ 1 := by
            obtain ⟨t, ht⟩ := h1
            have : Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' * t = 1 :=
              Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [← mul_assoc, ← ht, mul_one])
            exact ⟨t, this.symm⟩
          exact Nat.dvd_one.mp h2
        have hk_ok (k H e : ℕ) (hkI : k ∈ Finset.Icc 1 H) (hd0_k : d₀ ∣ k) (he_eq : Nat.gcd (k / d₀) d₁ = e)
            (he_d1 : e ∣ d₁) (hcop_k_q'' : Nat.Coprime (k / d₀) q'')
            (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) (b : ZMod d) (hkm : ((σ * (k : ℤ) : ℤ) : ZMod d) = b) :
            k / (d₀ * e) ∈ (Finset.Icc 1 (H / (d₀ * e))).filter
              (fun k'' : ℕ => (k'' : ZMod d) = b * ((σ * ((d₀ * e : ℕ) : ℤ) : ℤ) : ZMod d)⁻¹ ∧
                Nat.Coprime k'' (q'' * (d₁ / e))) := by
          have he_kd0 : e ∣ k / d₀ := he_eq ▸ Nat.gcd_dvd_left _ _
          have hd0e_k : d₀ * e ∣ k := by
            have := Nat.mul_dvd_mul_left d₀ he_kd0; rwa [Nat.mul_div_cancel' hd0_k] at this
          have hk_pos : 0 < k := by have := (mem_Icc.mp hkI).1; omega
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_d1 hd1_pos
          have hd0e_pos : 0 < d₀ * e := Nat.mul_pos hd0_pos he_pos
          have hk''_eq : d₀ * e * (k / (d₀ * e)) = k := Nat.mul_div_cancel' hd0e_k
          have hkd0_eq : e * (k / (d₀ * e)) = k / d₀ := by
            have := congrArg (· / d₀) hk''_eq
            rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd0_pos] at this; exact this
          have hcop_d1e : Nat.Coprime (k / (d₀ * e)) (d₁ / e) := by
            have h1 : e * Nat.gcd (k / (d₀ * e)) (d₁ / e) = e := by
              rw [← Nat.gcd_mul_left, hkd0_eq, Nat.mul_div_cancel' he_d1, he_eq]
            exact Nat.eq_of_mul_eq_mul_left he_pos (h1.trans (mul_one e).symm)
          have hcop_q''_k : Nat.Coprime (k / (d₀ * e)) q'' :=
            hcop_k_q''.coprime_dvd_left ⟨e, by linarith [hkd0_eq]⟩
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk_pos hd0e_k) hd0e_pos,
            Nat.div_le_div_right (mem_Icc.mp hkI).2⟩, ?_, hcop_q''_k.mul_right hcop_d1e⟩
          exact (hmod_iff σ hσ e he_d1 b (k / (d₀ * e))).mp (by rw [hk''_eq]; exact hkm)
        refine mem_sigma.mpr ⟨hq''_mem, mem_product.mpr ⟨?_, mem_product.mpr ⟨?_, ?_⟩⟩⟩
        · exact hk_ok k₁ H₁ e₁ hk1I
            (hd0_eq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _))
            he1_eq he1 ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hcop_prod_q'').1).1) σ₁ hσ₁ b₁ hk1m
        · exact hk_ok k₂ H₂ e₂ hk2I
            (hd0_eq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _))
            he2_eq he2 ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hcop_prod_q'').1).2) σ₂ hσ₂ b₂ hk2m
        · exact hk_ok k₃ H₃ e₃ hk3I
            (hd0_eq ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
            he3_eq he3 (Nat.coprime_mul_iff_left.mp hcop_prod_q'').2 σ₃ hσ₃ b₃ hk3m
      ·
        rintro ⟨q₁, ⟨a₁, ⟨a₂, a₃⟩⟩⟩ h₁ ⟨q₂, ⟨c₁, ⟨c₂, c₃⟩⟩⟩ h₂ heq
        have hdvd_all : ∀ x ∈ Full.filter (fun x => π x = ((d₀, d₁), (e₁, (e₂, e₃)))),
            d₀ * d₁ ∣ x.1 ∧ d₀ * e₁ ∣ x.2.1 ∧ d₀ * e₂ ∣ x.2.2.1 ∧ d₀ * e₃ ∣ x.2.2.2 := by
          rintro ⟨q, ⟨k₁, ⟨k₂, k₃⟩⟩⟩ hx
          have hpi := (mem_filter.mp hx).2
          have hd0_eq : Nat.gcd (Nat.gcd (Nat.gcd k₁ k₂) k₃) q = d₀ := by
            simpa [π] using congrArg (fun t => t.1.1) hpi
          have hd1_eq : Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) (q / d₀) = d₁ := by
            have := congrArg (fun t => t.1.2) hpi; simpa [π, hd0_eq] using this
          have he1_eq : Nat.gcd (k₁ / d₀) d₁ = e₁ := by
            have := congrArg (fun t => t.2.1) hpi; simpa [π, hd0_eq, hd1_eq] using this
          have he2_eq : Nat.gcd (k₂ / d₀) d₁ = e₂ := by
            have := congrArg (fun t => t.2.2.1) hpi; simpa [π, hd0_eq, hd1_eq] using this
          have he3_eq : Nat.gcd (k₃ / d₀) d₁ = e₃ := by
            have := congrArg (fun t => t.2.2.2) hpi; simpa [π, hd0_eq, hd1_eq] using this
          have hd0_q : d₀ ∣ q := hd0_eq ▸ Nat.gcd_dvd_right _ _
          have hd0_k1 : d₀ ∣ k₁ := hd0_eq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
          have hd0_k2 : d₀ ∣ k₂ := hd0_eq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
          have hd0_k3 : d₀ ∣ k₃ := hd0_eq ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
          refine ⟨?_, ?_, ?_, ?_⟩
          · have := Nat.mul_dvd_mul_left d₀ (hd1_eq ▸ Nat.gcd_dvd_right _ _); rwa [Nat.mul_div_cancel' hd0_q] at this
          · have := Nat.mul_dvd_mul_left d₀ (he1_eq ▸ Nat.gcd_dvd_left _ _); rwa [Nat.mul_div_cancel' hd0_k1] at this
          · have := Nat.mul_dvd_mul_left d₀ (he2_eq ▸ Nat.gcd_dvd_left _ _); rwa [Nat.mul_div_cancel' hd0_k2] at this
          · have := Nat.mul_dvd_mul_left d₀ (he3_eq ▸ Nat.gcd_dvd_left _ _); rwa [Nat.mul_div_cancel' hd0_k3] at this
        obtain ⟨hq1d, ha1d, ha2d, ha3d⟩ := hdvd_all _ h₁
        obtain ⟨hq2d, hc1d, hc2d, hc3d⟩ := hdvd_all _ h₂
        dsimp only at hq1d ha1d ha2d ha3d hq2d hc1d hc2d hc3d
        have eq_q : q₁ / (d₀ * d₁) = q₂ / (d₀ * d₁) := by simpa using congrArg Sigma.fst heq
        have eq_k : (a₁ / (d₀ * e₁), (a₂ / (d₀ * e₂), a₃ / (d₀ * e₃))) =
            (c₁ / (d₀ * e₁), (c₂ / (d₀ * e₂), c₃ / (d₀ * e₃))) := by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; exact this
        have hq_eq : q₁ = q₂ := by rw [← Nat.mul_div_cancel' hq1d, ← Nat.mul_div_cancel' hq2d, eq_q]
        have h1_eq : a₁ = c₁ := by
          rw [← Nat.mul_div_cancel' ha1d, ← Nat.mul_div_cancel' hc1d]; exact congrArg (d₀ * e₁ * ·) (congrArg Prod.fst eq_k)
        have h2_eq : a₂ = c₂ := by
          rw [← Nat.mul_div_cancel' ha2d, ← Nat.mul_div_cancel' hc2d]; exact congrArg (d₀ * e₂ * ·) (congrArg (fun t => t.2.1) eq_k)
        have h3_eq : a₃ = c₃ := by
          rw [← Nat.mul_div_cancel' ha3d, ← Nat.mul_div_cancel' hc3d]; exact congrArg (d₀ * e₃ * ·) (congrArg (fun t => t.2.2) eq_k)
        subst hq_eq; subst h1_eq; subst h2_eq; subst h3_eq; rfl
      ·
        rintro ⟨q'', ⟨k₁'', ⟨k₂'', k₃''⟩⟩⟩ hy
        obtain ⟨hq''_mem, hk''_mem⟩ := mem_sigma.mp hy
        obtain ⟨hq''_I, hq''_sq, hq''_cop⟩ := mem_filter.mp hq''_mem
        obtain ⟨hq''_lo, hq''_hi⟩ := mem_Icc.mp hq''_I
        obtain ⟨hk1'', hk23''⟩ := mem_product.mp hk''_mem
        obtain ⟨hk2'', hk3''⟩ := mem_product.mp hk23''
        obtain ⟨hk1''_I, hk1''_mod, hk1''_cop⟩ := mem_filter.mp hk1''
        obtain ⟨hk2''_I, hk2''_mod, hk2''_cop⟩ := mem_filter.mp hk2''
        obtain ⟨hk3''_I, hk3''_mod, hk3''_cop⟩ := mem_filter.mp hk3''
        have hq''_cop_ad : Nat.Coprime q'' (a.natAbs * d) := hq''_cop.coprime_dvd_right (dvd_mul_right _ _)
        have hq''_cop_01 : Nat.Coprime q'' (d₀ * d₁) := hq''_cop.coprime_dvd_right (dvd_mul_left _ _)
        have hq_lo : Q₀ ≤ d₀ * d₁ * q'' := by
          have h1 : Q₀ ≤ (Q₀ + d₀ * d₁ - 1) / (d₀ * d₁) * (d₀ * d₁) := by
            have hdm := Nat.div_add_mod (Q₀ + d₀ * d₁ - 1) (d₀ * d₁)
            have hmod := Nat.mod_lt (Q₀ + d₀ * d₁ - 1) hd01_pos
            have hmul_comm : (Q₀ + d₀ * d₁ - 1) / (d₀ * d₁) * (d₀ * d₁) =
                (d₀ * d₁) * ((Q₀ + d₀ * d₁ - 1) / (d₀ * d₁)) := Nat.mul_comm _ _
            omega
          exact h1.trans ((Nat.mul_le_mul_right (d₀ * d₁) hq''_lo).trans_eq (Nat.mul_comm _ _))
        have hq_hi : d₀ * d₁ * q'' ≤ Q' := (Nat.mul_le_mul_left (d₀ * d₁) hq''_hi).trans (Nat.mul_div_le Q' (d₀ * d₁))
        have hq_sq : Squarefree (d₀ * d₁ * q'') := (Nat.squarefree_mul hq''_cop_01.symm).mpr ⟨hsq01, hq''_sq⟩
        have hq_cop_ad : Nat.Coprime (d₀ * d₁ * q'') (a.natAbs * d) := hcop01.mul_left hq''_cop_ad
        have hk_bound (e k'' H : ℕ) (he : 0 < e) (hk''_I : k'' ∈ Finset.Icc 1 (H / (d₀ * e))) :
            d₀ * e * k'' ∈ Finset.Icc 1 H := by
          obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk''_I
          refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hd0_pos he) hlo,
            (Nat.mul_le_mul_left (d₀ * e) hhi).trans (Nat.mul_div_le H (d₀ * e))⟩
        refine ⟨(d₀ * d₁ * q'', (d₀ * e₁ * k₁'', (d₀ * e₂ * k₂'', d₀ * e₃ * k₃''))),
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq_lo, hq_hi⟩, hq_sq, hq_cop_ad⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨hk_bound e₁ k₁'' H₁ he1_pos hk1''_I,
                (hmod_iff σ₁ hσ₁ e₁ he1 b₁ k₁'').mpr hk1''_mod⟩,
              mem_product.mpr ⟨mem_filter.mpr ⟨hk_bound e₂ k₂'' H₂ he2_pos hk2''_I,
                  (hmod_iff σ₂ hσ₂ e₂ he2 b₂ k₂'').mpr hk2''_mod⟩,
                mem_filter.mpr ⟨hk_bound e₃ k₃'' H₃ he3_pos hk3''_I,
                  (hmod_iff σ₃ hσ₃ e₃ he3 b₃ k₃'').mpr hk3''_mod⟩⟩⟩⟩, ?_⟩, ?_⟩
        ·
          have hcop_all : Nat.gcd (Nat.gcd (Nat.gcd (e₁ * k₁'') (e₂ * k₂'')) (e₃ * k₃'')) (d₁ * q'') = 1 := by
            by_contra hne1
            let p := (Nat.gcd (Nat.gcd (Nat.gcd (e₁ * k₁'') (e₂ * k₂'')) (e₃ * k₃'')) (d₁ * q'')).minFac
            have hp : p.Prime := Nat.minFac_prime hne1
            have hpg : p ∣ Nat.gcd (Nat.gcd (Nat.gcd (e₁ * k₁'') (e₂ * k₂'')) (e₃ * k₃'')) (d₁ * q'') := Nat.minFac_dvd _
            have hp_dq : p ∣ d₁ * q'' := hpg.trans (Nat.gcd_dvd_right _ _)
            have hp_1 : p ∣ e₁ * k₁'' := hpg.trans (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _))
            have hp_2 : p ∣ e₂ * k₂'' := hpg.trans (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _))
            have hp_3 : p ∣ e₃ * k₃'' := hpg.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
            rcases hp.dvd_mul.mp hp_dq with hpd1 | hpq''
            · have hndvd_all : ¬ (p ∣ e₁ ∧ p ∣ e₂ ∧ p ∣ e₃) := by
                rintro ⟨h1, h2, h3⟩
                have := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
                rw [hgcd_e] at this; exact hp.ne_one (Nat.dvd_one.mp this)
              have hbad (e k'' : ℕ) (he : e ∣ d₁) (hkc : Nat.Coprime k'' (q'' * (d₁ / e)))
                  (hpek : p ∣ e * k'') (hpe : ¬ p ∣ e) : False := by
                have hpk : p ∣ k'' := (hp.dvd_mul.mp hpek).resolve_left hpe
                have hpd1e : p ∣ d₁ / e := by
                  have h1 : p ∣ e * (d₁ / e) := by rwa [Nat.mul_div_cancel' he]
                  exact (hp.dvd_mul.mp h1).resolve_left hpe
                have hpg2 : p ∣ Nat.gcd k'' (q'' * (d₁ / e)) := Nat.dvd_gcd hpk (hpd1e.trans (dvd_mul_left _ q''))
                rw [hkc.gcd_eq_one] at hpg2; exact hp.ne_one (Nat.dvd_one.mp hpg2)
              by_cases h1 : p ∣ e₁
              · by_cases h2 : p ∣ e₂
                · exact hbad e₃ k₃'' he3 hk3''_cop hp_3 (fun h3 => hndvd_all ⟨h1, h2, h3⟩)
                · exact hbad e₂ k₂'' he2 hk2''_cop hp_2 h2
              · exact hbad e₁ k₁'' he1 hk1''_cop hp_1 h1
            · have hpe1 : ¬ p ∣ e₁ := fun h => by
                have := Nat.dvd_gcd hpq'' ((h.trans he1).trans (dvd_mul_left d₁ d₀))
                rw [hq''_cop_01.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
              have hpk1 : p ∣ k₁'' := (hp.dvd_mul.mp hp_1).resolve_left hpe1
              have hpg2 := Nat.dvd_gcd hpk1 (hpq''.trans (dvd_mul_right q'' (d₁ / e₁)))
              rw [hk1''_cop.gcd_eq_one] at hpg2; exact hp.ne_one (Nat.dvd_one.mp hpg2)
          have hd0_res : Nat.gcd (Nat.gcd (Nat.gcd (d₀ * e₁ * k₁'') (d₀ * e₂ * k₂'')) (d₀ * e₃ * k₃''))
              (d₀ * d₁ * q'') = d₀ := by
            rw [Nat.mul_assoc d₀ e₁ k₁'', Nat.mul_assoc d₀ e₂ k₂'', Nat.mul_assoc d₀ e₃ k₃'',
              Nat.mul_assoc d₀ d₁ q'', Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, hcop_all, mul_one]
          have hdiv0 (x : ℕ) : d₀ * x / d₀ = x := Nat.mul_div_cancel_left x hd0_pos
          have hcop_prod : Nat.Coprime ((e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'')) q'' := by
            have h1 : Nat.Coprime (e₁ * k₁'') q'' :=
              ((hq''_cop_01.symm.coprime_dvd_left (he1.trans (dvd_mul_left d₁ d₀))).mul_left
                (hk1''_cop.coprime_dvd_right (dvd_mul_right q'' _)))
            have h2 : Nat.Coprime (e₂ * k₂'') q'' :=
              ((hq''_cop_01.symm.coprime_dvd_left (he2.trans (dvd_mul_left d₁ d₀))).mul_left
                (hk2''_cop.coprime_dvd_right (dvd_mul_right q'' _)))
            have h3 : Nat.Coprime (e₃ * k₃'') q'' :=
              ((hq''_cop_01.symm.coprime_dvd_left (he3.trans (dvd_mul_left d₁ d₀))).mul_left
                (hk3''_cop.coprime_dvd_right (dvd_mul_right q'' _)))
            exact (h1.mul_left h2).mul_left h3
          have hd1_res : Nat.gcd ((e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'')) (d₁ * q'') = d₁ := by
            have hd1_dvd : d₁ ∣ (e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'') :=
              hd1_dvd_e.trans ⟨k₁'' * k₂'' * k₃'', by ring⟩
            refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hd1_dvd (dvd_mul_right d₁ q''))
            exact (hcop_prod.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
          have he_res (e k'' : ℕ) (he : e ∣ d₁) (hkc : Nat.Coprime k'' (q'' * (d₁ / e))) :
              Nat.gcd (e * k'') d₁ = e := by
            conv_lhs => rw [← Nat.mul_div_cancel' he]
            rw [Nat.gcd_mul_left, (hkc.coprime_dvd_right (dvd_mul_left (d₁ / e) q'')).gcd_eq_one, mul_one]
          dsimp only [π]
          rw [hd0_res, Nat.mul_assoc d₀ e₁ k₁'', Nat.mul_assoc d₀ e₂ k₂'', Nat.mul_assoc d₀ e₃ k₃'',
            Nat.mul_assoc d₀ d₁ q'', hdiv0, hdiv0, hdiv0, hdiv0, hd1_res,
            he_res e₁ k₁'' he1 hk1''_cop, he_res e₂ k₂'' he2 hk2''_cop, he_res e₃ k₃'' he3 hk3''_cop]
        ·
          have h1 : d₀ * d₁ * q'' / (d₀ * d₁) = q'' := Nat.mul_div_cancel_left q'' hd01_pos
          have h2 : d₀ * e₁ * k₁'' / (d₀ * e₁) = k₁'' := Nat.mul_div_cancel_left k₁'' (Nat.mul_pos hd0_pos he1_pos)
          have h3 : d₀ * e₂ * k₂'' / (d₀ * e₂) = k₂'' := Nat.mul_div_cancel_left k₂'' (Nat.mul_pos hd0_pos he2_pos)
          have h4 : d₀ * e₃ * k₃'' / (d₀ * e₃) = k₃'' := Nat.mul_div_cancel_left k₃'' (Nat.mul_pos hd0_pos he3_pos)
          simp only [h1, h2, h3, h4]
      ·
        rintro ⟨q, ⟨k₁, ⟨k₂, k₃⟩⟩⟩ hx
        obtain ⟨hxF, hpi⟩ := mem_filter.mp hx
        obtain ⟨hq, hk⟩ := mem_product.mp hxF
        obtain ⟨hqI, hqsq, hqcop⟩ := mem_filter.mp hq
        have hd0_eq : Nat.gcd (Nat.gcd (Nat.gcd k₁ k₂) k₃) q = d₀ := by
          simpa [π] using congrArg (fun t => t.1.1) hpi
        have hd1_eq : Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) (q / d₀) = d₁ := by
          have := congrArg (fun t => t.1.2) hpi; simpa [π, hd0_eq] using this
        have he1_eq : Nat.gcd (k₁ / d₀) d₁ = e₁ := by
          have := congrArg (fun t => t.2.1) hpi; simpa [π, hd0_eq, hd1_eq] using this
        have he2_eq : Nat.gcd (k₂ / d₀) d₁ = e₂ := by
          have := congrArg (fun t => t.2.2.1) hpi; simpa [π, hd0_eq, hd1_eq] using this
        have he3_eq : Nat.gcd (k₃ / d₀) d₁ = e₃ := by
          have := congrArg (fun t => t.2.2.2) hpi; simpa [π, hd0_eq, hd1_eq] using this
        have hd0_q : d₀ ∣ q := hd0_eq ▸ Nat.gcd_dvd_right _ _
        have hd0_k1 : d₀ ∣ k₁ := hd0_eq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
        have hd0_k2 : d₀ ∣ k₂ := hd0_eq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
        have hd0_k3 : d₀ ∣ k₃ := hd0_eq ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        have hd01_q : d₀ * d₁ ∣ q := by
          have := Nat.mul_dvd_mul_left d₀ (hd1_eq ▸ Nat.gcd_dvd_right _ _); rwa [Nat.mul_div_cancel' hd0_q] at this
        have hd0e1_k1 : d₀ * e₁ ∣ k₁ := by
          have := Nat.mul_dvd_mul_left d₀ (he1_eq ▸ Nat.gcd_dvd_left _ _); rwa [Nat.mul_div_cancel' hd0_k1] at this
        have hd0e2_k2 : d₀ * e₂ ∣ k₂ := by
          have := Nat.mul_dvd_mul_left d₀ (he2_eq ▸ Nat.gcd_dvd_left _ _); rwa [Nat.mul_div_cancel' hd0_k2] at this
        have hd0e3_k3 : d₀ * e₃ ∣ k₃ := by
          have := Nat.mul_dvd_mul_left d₀ (he3_eq ▸ Nat.gcd_dvd_left _ _); rwa [Nat.mul_div_cancel' hd0_k3] at this
        let q'' := q / (d₀ * d₁)
        let k₁'' := k₁ / (d₀ * e₁)
        let k₂'' := k₂ / (d₀ * e₂)
        let k₃'' := k₃ / (d₀ * e₃)
        have hq_eq : d₀ * d₁ * q'' = q := Nat.mul_div_cancel' hd01_q
        have hk1_eq : d₀ * e₁ * k₁'' = k₁ := Nat.mul_div_cancel' hd0e1_k1
        have hk2_eq : d₀ * e₂ * k₂'' = k₂ := Nat.mul_div_cancel' hd0e2_k2
        have hk3_eq : d₀ * e₃ * k₃'' = k₃ := Nat.mul_div_cancel' hd0e3_k3
        have hq_pos : 0 < q := by have := (mem_Icc.mp hqI).1; omega
        have hq''_pos : 0 < q'' := Nat.div_pos (Nat.le_of_dvd hq_pos hd01_q) hd01_pos
        have : NeZero q'' := ⟨by omega⟩
        have : NeZero (d₀ * d₁ * q'') := ⟨Nat.mul_ne_zero hd01_pos.ne' hq''_pos.ne'⟩
        have hq''_sq : Squarefree q'' := hqsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd01_q)
        have hcop_01_q'' : Nat.Coprime (d₀ * d₁) q'' := by
          rw [← hq_eq] at hqsq; exact (Nat.squarefree_mul_iff.mp hqsq).1
        have hcop_prod_q'' : Nat.Coprime ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' := by
          have hq'_eq : d₁ * q'' = q / d₀ := by
            have := congrArg (· / d₀) hq_eq
            rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd0_pos] at this; exact this
          have h1 : d₁ * Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' ∣
              Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) (q / d₀) := by
            have hcop_l : Nat.Coprime d₁ (Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'') :=
              (hcop_01_q''.coprime_dvd_left (dvd_mul_left d₁ d₀)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
            exact hcop_l.mul_dvd_of_dvd_of_dvd (dvd_of_eq hd1_eq.symm)
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (hq'_eq ▸ dvd_mul_left q'' d₁)))
          rw [hd1_eq] at h1
          obtain ⟨t, ht⟩ := h1
          have : Nat.gcd ((k₁ / d₀) * (k₂ / d₀) * (k₃ / d₀)) q'' * t = 1 :=
            Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [← mul_assoc, ← ht, mul_one])
          exact Nat.dvd_one.mp ⟨t, this.symm⟩
        have hk_cop (k e : ℕ) (he : e ∣ d₁) (he_pos : 0 < e) (he_eq : Nat.gcd (k / d₀) d₁ = e)
            (hk_eq : d₀ * e * (k / (d₀ * e)) = k) (hcop_q : Nat.Coprime (k / d₀) q'') :
            Nat.Coprime (k / (d₀ * e)) (q'' * (d₁ / e)) := by
          have hkd0_eq : e * (k / (d₀ * e)) = k / d₀ := by
            have := congrArg (· / d₀) hk_eq
            rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd0_pos] at this; exact this
          have hcop_d1e : Nat.Coprime (k / (d₀ * e)) (d₁ / e) := by
            have h1 : e * Nat.gcd (k / (d₀ * e)) (d₁ / e) = e := by
              rw [← Nat.gcd_mul_left, hkd0_eq, Nat.mul_div_cancel' he, he_eq]
            exact Nat.eq_of_mul_eq_mul_left he_pos (h1.trans (mul_one e).symm)
          exact (hcop_q.coprime_dvd_left ⟨e, by linarith [hkd0_eq]⟩).mul_right hcop_d1e
        have hk1_c := hk_cop k₁ e₁ he1 he1_pos he1_eq hk1_eq
          ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hcop_prod_q'').1).1)
        have hk2_c := hk_cop k₂ e₂ he2 he2_pos he2_eq hk2_eq
          ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hcop_prod_q'').1).2)
        have hk3_c := hk_cop k₃ e₃ he3 he3_pos he3_eq hk3_eq
          (Nat.coprime_mul_iff_left.mp hcop_prod_q'').2
        dsimp only [termFull]
        change c q * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
            Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹) =
          (d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (q'' : ℂ) * c (d₀ * d₁ * q'') *
            ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
              Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                   ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                   ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹)
        have hsubst :
            c q * (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
              Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                   ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) =
            c (d₀ * d₁ * q'') * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
              Fsum0 (d₀ * d₁ * q'') ((σ₁ * ((d₀ * e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
                   ((σ₂ * ((d₀ * e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
                   ((σ₃ * ((d₀ * e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
                   ((a : ZMod (d₀ * d₁ * q'')) * ((m : ZMod (d₀ * d₁ * q'')) * (d : ZMod (d₀ * d₁ * q'')) ^ 3)⁻¹) := by
          generalize hq_g : d₀ * d₁ * q'' = q_g at hq_eq ⊢
          subst hq_eq; rw [hk1_eq, hk2_eq, hk3_eq]
        rw [hsubst, mul_sum, mul_sum]
        refine sum_congr rfl fun m hm => ?_
        have hmq := (mem_filter.mp hm).2
        rw [Fsum0_eq, Kl30_eq, h5TripleDivisorCompletion_Fsum_sqfree_decompose hsq01 hq''_sq hcop_01_q'' (hq_eq.symm ▸ hqcop) hmq
          he1 he2 he3 hd1_dvd_e hk1_c hk2_c hk3_c hσ₁ hσ₂ hσ₃]
        ring
    rw [hbij, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hphi_le : (d₀.totient : ℝ) ^ 2 ≤ (d₀ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.totient_le d₀) 2
    have hH_le : ‖Hsqfree e₁ e₂ e₃ d₁‖ ≤ ((e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ)) / (d₁ : ℝ) :=
      norm_Hsqfree_le hsq1 (by omega) he1 he2 he3
    have hK2_bd := hK2 d₀ d₁ e₁ e₂ e₃ b₁' b₂' b₃' hd0_1 hd0_min hd1_1 hd01_le hsq01 hcop01
      he1 he2 he3 hd1_dvd_e hgcd_e
    have hd0_posR : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd0_1
    have hd1_posR : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd1_1
    have he_posR : (0 : ℝ) < ((e₁ * e₂ * e₃ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos he1_pos he2_pos) he3_pos
    calc
      (d₀.totient : ℝ) ^ 2 * ‖Hsqfree e₁ e₂ e₃ d₁‖ * ((Q' : ℝ) / ((d₀ * d₁ : ℕ) : ℝ)) *
          ‖K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c α‖
        ≤ ((d₀ : ℝ) ^ 2 * (((e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ)) / (d₁ : ℝ)) * ((Q' : ℝ) / ((d₀ * d₁ : ℕ) : ℝ))) *
            (B_K2 * (d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) := by
          refine mul_le_mul ?_ hK2_bd (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hphi_le hH_le (norm_nonneg _) (by positivity)) (by positivity)
      _ = (Q' : ℝ) * B_K2 / ((d₀ : ℝ) * (d₁ : ℝ)) := by
          push_cast at he_posR ⊢
          field_simp [hd0_posR.ne', hd1_posR.ne', he_posR.ne']

  rw [hflat', ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum_params :
      (∑ pe ∈ Params, (Q' : ℝ) * B_K2 / ((pe.1.1 : ℝ) * (pe.1.2 : ℝ))) ≤
      (Q' : ℝ) * B_K2 * ((∑ d₀ ∈ Finset.Icc 1 H₁, (1 : ℝ) / (d₀ : ℝ)) *
        (∑ d₁ ∈ Finset.Icc 1 Q', ((d₁.divisors.card : ℝ) ^ 3) / (d₁ : ℝ))) := by
    have hsub_P : Params ⊆ ((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 Q').sigma
        (fun p => p.2.divisors ×ˢ (p.2.divisors ×ˢ p.2.divisors))).image (fun z => (z.1, z.2)) := by
      intro pe hpe
      obtain ⟨hpe_prod, he_mem⟩ := mem_filter.mp hpe
      obtain ⟨hd01_mem, _⟩ := mem_product.mp hpe_prod
      obtain ⟨hd01_I, _⟩ := mem_filter.mp hd01_mem
      obtain ⟨hd0_I, hd1_I⟩ := mem_product.mp hd01_I
      obtain ⟨hd0_1, hd0_min⟩ := mem_Icc.mp hd0_I
      have he_div := (mem_filter.mp he_mem).1
      exact mem_image.mpr ⟨⟨pe.1, pe.2⟩, mem_sigma.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hd0_1, hd0_min.trans (min_le_right Q' H₁)⟩, hd1_I⟩, he_div⟩, rfl⟩
    calc
      (∑ pe ∈ Params, (Q' : ℝ) * B_K2 / ((pe.1.1 : ℝ) * (pe.1.2 : ℝ)))
        ≤ ∑ pe ∈ ((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 Q').sigma
            (fun p => p.2.divisors ×ˢ (p.2.divisors ×ˢ p.2.divisors))).image (fun z => (z.1, z.2)),
            (Q' : ℝ) * B_K2 / ((pe.1.1 : ℝ) * (pe.1.2 : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub_P fun _ _ _ => by positivity
      _ ≤ ∑ z ∈ (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 Q').sigma
            (fun p => p.2.divisors ×ˢ (p.2.divisors ×ˢ p.2.divisors)),
            (Q' : ℝ) * B_K2 / ((z.1.1 : ℝ) * (z.1.2 : ℝ)) :=
          sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ d₀ ∈ Finset.Icc 1 H₁, ∑ d₁ ∈ Finset.Icc 1 Q',
            ((d₁.divisors.card : ℝ) ^ 3) * ((Q' : ℝ) * B_K2 / ((d₀ : ℝ) * (d₁ : ℝ))) := by
          rw [Finset.sum_sigma, Finset.sum_product]
          refine sum_congr rfl fun d₀ _ => sum_congr rfl fun d₁ _ => ?_
          simp only [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]; ring
      _ = (Q' : ℝ) * B_K2 * ((∑ d₀ ∈ Finset.Icc 1 H₁, (1 : ℝ) / (d₀ : ℝ)) *
            (∑ d₁ ∈ Finset.Icc 1 Q', ((d₁.divisors.card : ℝ) ^ 3) / (d₁ : ℝ))) := by
          symm
          rw [sum_mul, mul_sum]
          refine sum_congr rfl fun d₀ _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun d₁ _ => by ring
  have hharm_H1 := harmonic_le_log_add_one hH₁
  have hharm_Q' := harmonic_le_log_add_one hQ'1
  have hdiv3 := sum_divisors_pow_div_le 3 Q' hQ'1
  have hdiv3_le : (∑ d₁ ∈ Finset.Icc 1 Q', ((d₁.divisors.card : ℝ) ^ 3) / (d₁ : ℝ)) ≤
      (Real.log (Q' : ℝ) + 1) ^ 8 :=
    hdiv3.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hharm_Q' 8)
  have hlogH1_nn : 0 ≤ Real.log (H₁ : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hH₁ : (1 : ℝ) ≤ (H₁ : ℝ))]
  calc
    ‖∑ pe ∈ Params, ∑ x ∈ Full.filter (fun x => π x = pe), termFull x‖
      ≤ ∑ pe ∈ Params, (Q' : ℝ) * B_K2 / ((pe.1.1 : ℝ) * (pe.1.2 : ℝ)) :=
        (norm_sum_le _ _).trans (sum_le_sum hfiber_bd)
    _ ≤ (Q' : ℝ) * B_K2 * ((∑ d₀ ∈ Finset.Icc 1 H₁, (1 : ℝ) / (d₀ : ℝ)) *
          (∑ d₁ ∈ Finset.Icc 1 Q', ((d₁.divisors.card : ℝ) ^ 3) / (d₁ : ℝ))) := hsum_params
    _ ≤ (Q' : ℝ) * B_K2 * ((Real.log (H₁ : ℝ) + 1) * (Real.log (Q' : ℝ) + 1) ^ 8) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hharm_H1 hdiv3_le (sum_nonneg fun _ _ => by positivity) hlogH1_nn)
          (mul_nonneg hQ'pos.le hB_K2)
    _ = (Q' : ℝ) * B_K2 * (Real.log (H₁ : ℝ) + 1) * (Real.log (Q' : ℝ) + 1) ^ 8 := by ring

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor
