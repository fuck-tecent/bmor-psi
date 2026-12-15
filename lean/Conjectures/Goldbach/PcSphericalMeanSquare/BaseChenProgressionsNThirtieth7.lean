import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth6
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth3
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth4
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth5
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace SphMS
/-!
# Two-Prime Inclusion-Exclusion Identity for `ξ < z³`

Proves the exact 0-, 1-, and 2-prime decomposition `selbergJ_two_prime_inclusion_exclusion`
and its companion lower bound `selbergJ_lt_two_prime_inclusion_exclusion_le`.
-/

namespace BuchstabSwitching

/-! ### Two-Prime Inclusion-Exclusion Identity for `ξ < z³` -/

/-- Exact 0-, 1-, and 2-prime decomposition of `selbergJ g P xi` when `xi < z ^ 3`. -/
theorem selbergJ_two_prime_inclusion_exclusion (P : Finset ℕ) (g : ℕ → ℝ) (z xi : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hxi : xi < z ^ 3) :
    let P_lt := P.filter (· < z)
    let Q_z := P.filter (z ≤ ·)
    selbergJ g P xi =
      selbergJ g P_lt xi +
        ∑ q ∈ Q_z, selbergH g q * selbergJ g P_lt (xi / q) +
        ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
          selbergH g q₁ * selbergH g q₂ * selbergJ g P_lt (xi / (q₁ * q₂)) := by
  dsimp only
  set P_lt := P.filter (· < z)
  set Q_z := P.filter (z ≤ ·)
  have hP_lt_pr : ∀ p ∈ P_lt, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have hQ_pr : ∀ p ∈ Q_z, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  by_cases hxi0 : xi = 0
  · subst hxi0
    simp [selbergJ_zero hP, selbergJ_zero hP_lt_pr]
  have hdisj : Disjoint P_lt Q_z := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : P_lt ∪ Q_z = P := by
    ext p
    simp only [P_lt, Q_z, Finset.mem_union, Finset.mem_filter]
    by_cases hp : p ∈ P <;> simp [hp]; omega
  have hz_gt1 : 1 < z := by
    by_contra hle
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl
    · simp at hxi
    · simp at hxi
      omega
  let D0 := (D_xi P xi).filter (fun d => (d.primeFactors ∩ Q_z).card = 0)
  let D1 := (D_xi P xi).filter (fun d => (d.primeFactors ∩ Q_z).card = 1)
  let D2 := (D_xi P xi).filter (fun d => (d.primeFactors ∩ Q_z).card = 2)
  have hcard_lt3 : ∀ d ∈ D_xi P xi, (d.primeFactors ∩ Q_z).card < 3 := by
    intro d hd
    by_contra hge
    have h3 : 3 ≤ (d.primeFactors ∩ Q_z).card := by omega
    have hle_d : z ^ (d.primeFactors ∩ Q_z).card ≤ d := by
      calc z ^ (d.primeFactors ∩ Q_z).card
          = ∏ _p ∈ d.primeFactors ∩ Q_z, z := by simp [Finset.prod_const]
        _ ≤ ∏ p ∈ d.primeFactors ∩ Q_z, p := by
            refine Finset.prod_le_prod fun p hp => ?_
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
        _ ≤ ∏ p ∈ d.primeFactors, p := by
            refine Nat.le_of_dvd (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) ?_
            exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left
        _ = d := Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_D_xi hP hd)
    have hd_le : d ≤ xi := ((mem_D_xi_iff P xi d).mp hd).2
    have hpow : z ^ 3 ≤ z ^ (d.primeFactors ∩ Q_z).card :=
      Nat.pow_le_pow_right (by omega) h3
    omega
  have hpart : D_xi P xi = D0 ∪ D1 ∪ D2 := by
    ext d
    simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      have hlt := hcard_lt3 d hd
      interval_cases h : (d.primeFactors ∩ Q_z).card
      · exact Or.inl (Or.inl ⟨hd, rfl⟩)
      · exact Or.inl (Or.inr ⟨hd, rfl⟩)
      · exact Or.inr ⟨hd, rfl⟩
    · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
  have hdisj01 : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro d h0 h1
    have c0 := (Finset.mem_filter.mp h0).2
    have c1 := (Finset.mem_filter.mp h1).2
    omega
  have hdisj012 : Disjoint (D0 ∪ D1) D2 := by
    rw [Finset.disjoint_left]
    intro d h01 h2
    have c2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have c0 := (Finset.mem_filter.mp h0).2; omega
    · have c1 := (Finset.mem_filter.mp h1).2; omega
  have hJ_split : selbergJ g P xi =
      (∑ d ∈ D0, selbergH g d) + (∑ d ∈ D1, selbergH g d) + (∑ d ∈ D2, selbergH g d) := by
    unfold selbergJ
    rw [hpart, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hD0_eq : D0 = D_xi P_lt xi := by
    ext d
    simp only [D0, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hc⟩
      rcases (mem_D_xi_iff_squarefree hP).mp hd with ⟨hd_sq, hd_sub, hd_le⟩
      refine (mem_D_xi_iff_squarefree hP_lt_pr).mpr ⟨hd_sq, ?_, hd_le⟩
      intro p hp
      have hpP := hd_sub hp
      have hp_notQ : p ∉ Q_z := by
        intro hpQ
        have hne : (d.primeFactors ∩ Q_z).Nonempty := ⟨p, Finset.mem_inter.mpr ⟨hp, hpQ⟩⟩
        have hpos := Finset.card_pos.mpr hne
        omega
      rw [← hunion, Finset.mem_union] at hpP
      exact hpP.resolve_right hp_notQ
    · intro hd
      rcases (mem_D_xi_iff_squarefree hP_lt_pr).mp hd with ⟨hd_sq, hd_sub, hd_le⟩
      have hdP : d ∈ D_xi P xi := D_xi_mono_P (Finset.filter_subset _ P) xi hd
      refine ⟨hdP, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_)⟩
      rcases Finset.mem_inter.mp hp with ⟨hpd, hpQ⟩
      exact Finset.disjoint_left.mp hdisj (hd_sub hpd) hpQ
  have hS0 : ∑ d ∈ D0, selbergH g d = selbergJ g P_lt xi := by
    rw [hD0_eq]; rfl
  have hS1 : ∑ d ∈ D1, selbergH g d = ∑ q ∈ Q_z, selbergH g q * selbergJ g P_lt (xi / q) := by
    have hsum_sigma : ∑ q ∈ Q_z, selbergH g q * selbergJ g P_lt (xi / q) =
        ∑ p ∈ Q_z.sigma (fun q => D_xi P_lt (xi / q)), selbergH g (p.1 * p.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q hq => ?_
      unfold selbergJ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
      have hq_pr := hQ_pr q hq
      have hd₀_ne := ne_zero_of_mem_D_xi hP_lt_pr hd₀
      have hd₀_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hd₀
      have hcop : Nat.Coprime q d₀ := by
        rw [Nat.Prime.coprime_iff_not_dvd hq_pr]
        intro hqd₀
        have hqpf : q ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hqd₀, hd₀_ne⟩
        exact Finset.disjoint_left.mp hdisj (hd₀_sub hqpf) hq
      rw [selbergH_mul_of_coprime g hcop hq_pr.ne_zero hd₀_ne]
    rw [hsum_sigma]
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨q, d₀⟩ hp
      simp only [Finset.mem_sigma] at hp
      rcases hp with ⟨hq, hd₀⟩
      have hq_pr := hQ_pr q hq
      have hq_mem : q ∈ D_xi P xi := by
        have hq_le : q ≤ xi := by
          have hd₀_pos := pos_of_mem_D_xi hP_lt_pr hd₀
          have hd₀_le : d₀ ≤ xi / q := ((mem_D_xi_iff P_lt (xi / q) d₀).mp hd₀).2
          have : 1 ≤ xi / q := hd₀_pos.trans_le hd₀_le
          exact (Nat.le_div_iff_mul_le hq_pr.pos).mp this |>.trans' (by omega)
        exact (mem_D_xi_iff P xi q).mpr ⟨⟨{q}, Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mp hq).1, by simp⟩, hq_le⟩
      have hd₀_mem : d₀ ∈ D_xi P xi :=
        D_xi_mono_P (Finset.filter_subset _ P) xi (D_xi_mono_xi P_lt (Nat.div_le_self xi q) hd₀)
      have hd₀_ne := ne_zero_of_mem_D_xi hP_lt_pr hd₀
      have hd₀_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hd₀
      have hcop : Nat.Coprime q d₀ := by
        rw [Nat.Prime.coprime_iff_not_dvd hq_pr]
        intro hqd₀
        exact Finset.disjoint_left.mp hdisj
          (hd₀_sub (Nat.mem_primeFactors.mpr ⟨hq_pr, hqd₀, hd₀_ne⟩)) hq
      have hle : q * d₀ ≤ xi := by
        have hd₀_le : d₀ ≤ xi / q := ((mem_D_xi_iff P_lt (xi / q) d₀).mp hd₀).2
        exact (Nat.mul_le_mul_left q hd₀_le).trans (Nat.mul_div_le xi q)
      have hmem : q * d₀ ∈ D_xi P xi := mul_mem_D_xi hP hq_mem hd₀_mem hcop hle
      have hinter : (q * d₀).primeFactors ∩ Q_z = {q} := by
        rw [Nat.primeFactors_mul hq_pr.ne_zero hd₀_ne, hq_pr.primeFactors]
        ext r
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hr, hrQ⟩
          · rfl
          · exact absurd hrQ (Finset.disjoint_left.mp hdisj (hd₀_sub hr))
        · rintro rfl
          exact ⟨Or.inl rfl, hq⟩
      exact Finset.mem_filter.mpr ⟨hmem, by rw [hinter, Finset.card_singleton]⟩
    · rintro ⟨q₁, d₁⟩ hp₁ ⟨q₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma] at hp₁ hp₂
      have hq₁_pr := hQ_pr q₁ hp₁.1
      have hq₂_pr := hQ_pr q₂ hp₂.1
      have hd₁_ne := ne_zero_of_mem_D_xi hP_lt_pr hp₁.2
      have hd₂_ne := ne_zero_of_mem_D_xi hP_lt_pr hp₂.2
      have hd₁_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hp₁.2
      have hd₂_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hp₂.2
      have hpf := congrArg (fun n => n.primeFactors ∩ Q_z) heq
      dsimp only at hpf heq
      have hi1 : (q₁ * d₁).primeFactors ∩ Q_z = {q₁} := by
        rw [Nat.primeFactors_mul hq₁_pr.ne_zero hd₁_ne, hq₁_pr.primeFactors]
        ext r
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hr, _⟩
          · rfl
          · exact absurd hr (fun h => Finset.disjoint_left.mp hdisj (hd₁_sub h) ‹r ∈ Q_z›)
        · rintro rfl; exact ⟨Or.inl rfl, hp₁.1⟩
      have hi2 : (q₂ * d₂).primeFactors ∩ Q_z = {q₂} := by
        rw [Nat.primeFactors_mul hq₂_pr.ne_zero hd₂_ne, hq₂_pr.primeFactors]
        ext r
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hr, _⟩
          · rfl
          · exact absurd hr (fun h => Finset.disjoint_left.mp hdisj (hd₂_sub h) ‹r ∈ Q_z›)
        · rintro rfl; exact ⟨Or.inl rfl, hp₂.1⟩
      rw [hi1, hi2] at hpf
      have hq_eq : q₁ = q₂ := Finset.singleton_injective hpf
      subst hq_eq
      have hd_eq : d₁ = d₂ := Nat.mul_left_cancel hq₁_pr.pos heq
      subst hd_eq
      rfl
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hcard⟩
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard
      have hq_mem : q ∈ d.primeFactors ∩ Q_z := hq_eq ▸ Finset.mem_singleton_self q
      rcases Finset.mem_inter.mp hq_mem with ⟨hq_pf, hqQ⟩
      have hq_pr := hQ_pr q hqQ
      have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq_pf
      let d₀ := d / q
      have hd_eq : q * d₀ = d := Nat.mul_div_cancel' hqd
      have hd₀D_full : d₀ ∈ D_xi P xi := mem_D_xi_of_dvd hP hdD ⟨q, by rw [mul_comm, hd_eq]⟩
      have hd_le : d ≤ xi := ((mem_D_xi_iff P xi d).mp hdD).2
      have hd₀_le : d₀ ≤ xi / q := (Nat.le_div_iff_mul_le hq_pr.pos).mpr (by rw [mul_comm, hd_eq]; exact hd_le)
      have hd₀_sq := squarefree_of_mem_D_xi hP hd₀D_full
      have hd₀_sub_P := primeFactors_subset_of_mem_D_xi hP hd₀D_full
      have hd₀_ne := ne_zero_of_mem_D_xi hP hd₀D_full
      have hcop : Nat.Coprime q d₀ := by
        have hsq : Squarefree (q * d₀) := by rw [hd_eq]; exact squarefree_of_mem_D_xi hP hdD
        exact Nat.coprime_of_squarefree_mul hsq
      have hd₀_sub : d₀.primeFactors ⊆ P_lt := by
        intro r hr
        have hrP := hd₀_sub_P hr
        have hrd : r ∈ d.primeFactors := by
          rw [← hd_eq, Nat.primeFactors_mul hq_pr.ne_zero hd₀_ne]
          exact Finset.mem_union_right _ hr
        have hr_ne_q : r ≠ q := by
          rintro rfl
          exact (Nat.Prime.coprime_iff_not_dvd hq_pr).mp hcop (Nat.dvd_of_mem_primeFactors hr)
        have hr_notQ : r ∉ Q_z := by
          intro hrQ
          have hmem : r ∈ d.primeFactors ∩ Q_z := Finset.mem_inter.mpr ⟨hrd, hrQ⟩
          rw [hq_eq, Finset.mem_singleton] at hmem
          exact hr_ne_q hmem
        rw [← hunion, Finset.mem_union] at hrP
        exact hrP.resolve_right hr_notQ
      have hd₀_mem : d₀ ∈ D_xi P_lt (xi / q) :=
        (mem_D_xi_iff_squarefree hP_lt_pr).mpr ⟨hd₀_sq, hd₀_sub, hd₀_le⟩
      exact ⟨⟨q, d₀⟩, Finset.mem_sigma.mpr ⟨hqQ, hd₀_mem⟩, hd_eq⟩
    · intro p _; rfl
  have hS2 : ∑ d ∈ D2, selbergH g d =
      ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
        selbergH g q₁ * selbergH g q₂ * selbergJ g P_lt (xi / (q₁ * q₂)) := by
    let T2 : Finset (Σ q₁ : ℕ, Σ q₂ : ℕ, ℕ) :=
      Q_z.sigma (fun q₁ => (Q_z.filter (q₁ < ·)).sigma (fun q₂ => D_xi P_lt (xi / (q₁ * q₂))))
    have hsum_T2 : ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
          selbergH g q₁ * selbergH g q₂ * selbergJ g P_lt (xi / (q₁ * q₂)) =
        ∑ p ∈ T2, selbergH g (p.1 * p.2.1 * p.2.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
      have hq₁_pr := hQ_pr q₁ hq₁
      have hq₂Q := (Finset.mem_filter.mp hq₂).1
      have hq₂_pr := hQ_pr q₂ hq₂Q
      have hlt : q₁ < q₂ := (Finset.mem_filter.mp hq₂).2
      have hcop₁₂ : Nat.Coprime q₁ q₂ :=
        ((hq₂_pr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hq₁_pr.pos hlt)).symm
      unfold selbergJ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
      have hd₀_ne := ne_zero_of_mem_D_xi hP_lt_pr hd₀
      have hd₀_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hd₀
      have hcop₁ : Nat.Coprime q₁ d₀ := (hq₁_pr.coprime_iff_not_dvd).mpr fun h =>
        Finset.disjoint_left.mp hdisj (hd₀_sub (Nat.mem_primeFactors.mpr ⟨hq₁_pr, h, hd₀_ne⟩)) hq₁
      have hcop₂ : Nat.Coprime q₂ d₀ := (hq₂_pr.coprime_iff_not_dvd).mpr fun h =>
        Finset.disjoint_left.mp hdisj (hd₀_sub (Nat.mem_primeFactors.mpr ⟨hq₂_pr, h, hd₀_ne⟩)) hq₂Q
      have hcop12_d : Nat.Coprime (q₁ * q₂) d₀ := hcop₁.mul_left hcop₂
      rw [selbergH_mul_of_coprime g hcop12_d (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos).ne' hd₀_ne,
        selbergH_mul_of_coprime g hcop₁₂ hq₁_pr.ne_zero hq₂_pr.ne_zero]
    rw [hsum_T2]
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2.1 * p.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨q₁, q₂, d₀⟩ hp
      simp only [T2, Finset.mem_sigma, Finset.mem_filter] at hp
      rcases hp with ⟨hq₁, ⟨hq₂Q, hlt⟩, hd₀⟩
      have hq₁_pr := hQ_pr q₁ hq₁
      have hq₂_pr := hQ_pr q₂ hq₂Q
      have hd₀_ne := ne_zero_of_mem_D_xi hP_lt_pr hd₀
      have hd₀_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hd₀
      have hcop₁₂ : Nat.Coprime q₁ q₂ :=
        ((hq₂_pr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hq₁_pr.pos hlt)).symm
      have hcop₁ : Nat.Coprime q₁ d₀ := (hq₁_pr.coprime_iff_not_dvd).mpr fun h =>
        Finset.disjoint_left.mp hdisj (hd₀_sub (Nat.mem_primeFactors.mpr ⟨hq₁_pr, h, hd₀_ne⟩)) hq₁
      have hcop₂ : Nat.Coprime q₂ d₀ := (hq₂_pr.coprime_iff_not_dvd).mpr fun h =>
        Finset.disjoint_left.mp hdisj (hd₀_sub (Nat.mem_primeFactors.mpr ⟨hq₂_pr, h, hd₀_ne⟩)) hq₂Q
      have hcop12_d : Nat.Coprime (q₁ * q₂) d₀ := hcop₁.mul_left hcop₂
      have hd₀_le : d₀ ≤ xi / (q₁ * q₂) := ((mem_D_xi_iff P_lt (xi / (q₁ * q₂)) d₀).mp hd₀).2
      have hmul_le : q₁ * q₂ * d₀ ≤ xi :=
        (Nat.mul_le_mul_left (q₁ * q₂) hd₀_le).trans (Nat.mul_div_le xi (q₁ * q₂))
      have hd₀_pos := pos_of_mem_D_xi hP_lt_pr hd₀
      have hq₁_mem : q₁ ∈ D_xi P xi := (mem_D_xi_iff P xi q₁).mpr ⟨⟨{q₁},
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hq₁).1, by simp⟩,
        by calc q₁ ≤ q₁ * q₂ := Nat.le_mul_of_pos_right q₁ hq₂_pr.pos
          _ ≤ q₁ * q₂ * d₀ := Nat.le_mul_of_pos_right _ hd₀_pos
          _ ≤ xi := hmul_le⟩
      have hq₂_mem : q₂ ∈ D_xi P xi := (mem_D_xi_iff P xi q₂).mpr ⟨⟨{q₂},
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hq₂Q).1, by simp⟩,
        by calc q₂ ≤ q₁ * q₂ := Nat.le_mul_of_pos_left q₂ hq₁_pr.pos
          _ ≤ q₁ * q₂ * d₀ := Nat.le_mul_of_pos_right _ hd₀_pos
          _ ≤ xi := hmul_le⟩
      have hq₁₂_mem : q₁ * q₂ ∈ D_xi P xi :=
        mul_mem_D_xi hP hq₁_mem hq₂_mem hcop₁₂
          ((Nat.le_mul_of_pos_right (q₁ * q₂) hd₀_pos).trans hmul_le)
      have hd₀_mem : d₀ ∈ D_xi P xi :=
        D_xi_mono_P (Finset.filter_subset _ P) xi (D_xi_mono_xi P_lt (Nat.div_le_self xi (q₁ * q₂)) hd₀)
      have hmem : q₁ * q₂ * d₀ ∈ D_xi P xi := mul_mem_D_xi hP hq₁₂_mem hd₀_mem hcop12_d hmul_le
      have hinter : (q₁ * q₂ * d₀).primeFactors ∩ Q_z = {q₁, q₂} := by
        rw [Nat.primeFactors_mul (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos).ne' hd₀_ne,
          Nat.primeFactors_mul hq₁_pr.ne_zero hq₂_pr.ne_zero, hq₁_pr.primeFactors, hq₂_pr.primeFactors]
        ext r
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl) | hr, hrQ⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hrQ (Finset.disjoint_left.mp hdisj (hd₀_sub hr))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hq₁⟩
          · exact ⟨Or.inl (Or.inr rfl), hq₂Q⟩
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      rw [hinter, Finset.card_pair hlt.ne]
    · rintro ⟨q₁, q₂, d₀⟩ hp₁ ⟨q₃, q₄, d₁⟩ hp₂ heq
      simp only [T2, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨hq₁, ⟨hq₂Q, hlt₁₂⟩, hd₀⟩
      rcases hp₂ with ⟨hq₃, ⟨hq₄Q, hlt₃₄⟩, hd₁⟩
      have hq₁_pr := hQ_pr q₁ hq₁
      have hq₂_pr := hQ_pr q₂ hq₂Q
      have hq₃_pr := hQ_pr q₃ hq₃
      have hq₄_pr := hQ_pr q₄ hq₄Q
      have hd₀_ne := ne_zero_of_mem_D_xi hP_lt_pr hd₀
      have hd₁_ne := ne_zero_of_mem_D_xi hP_lt_pr hd₁
      have hd₀_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hd₀
      have hd₁_sub := primeFactors_subset_of_mem_D_xi hP_lt_pr hd₁
      dsimp only at heq
      have hi1 : (q₁ * q₂ * d₀).primeFactors ∩ Q_z = {q₁, q₂} := by
        rw [Nat.primeFactors_mul (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos).ne' hd₀_ne,
          Nat.primeFactors_mul hq₁_pr.ne_zero hq₂_pr.ne_zero, hq₁_pr.primeFactors, hq₂_pr.primeFactors]
        ext r
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl) | hr, hrQ⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hrQ (Finset.disjoint_left.mp hdisj (hd₀_sub hr))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hq₁⟩
          · exact ⟨Or.inl (Or.inr rfl), hq₂Q⟩
      have hi2 : (q₃ * q₄ * d₁).primeFactors ∩ Q_z = {q₃, q₄} := by
        rw [Nat.primeFactors_mul (Nat.mul_pos hq₃_pr.pos hq₄_pr.pos).ne' hd₁_ne,
          Nat.primeFactors_mul hq₃_pr.ne_zero hq₄_pr.ne_zero, hq₃_pr.primeFactors, hq₄_pr.primeFactors]
        ext r
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl) | hr, hrQ⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hrQ (Finset.disjoint_left.mp hdisj (hd₁_sub hr))
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hq₃⟩
          · exact ⟨Or.inl (Or.inr rfl), hq₄Q⟩
      have hset : ({q₁, q₂} : Finset ℕ) = {q₃, q₄} := by
        rw [← hi1, ← hi2, heq]
      have hq₁_mem : q₁ ∈ ({q₃, q₄} : Finset ℕ) := hset ▸ Finset.mem_insert_self q₁ {q₂}
      have hq₂_mem : q₂ ∈ ({q₃, q₄} : Finset ℕ) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
      have hq₃_mem : q₃ ∈ ({q₁, q₂} : Finset ℕ) := hset.symm ▸ Finset.mem_insert_self q₃ {q₄}
      have hq₄_mem : q₄ ∈ ({q₁, q₂} : Finset ℕ) := hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₄)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_mem hq₂_mem hq₃_mem hq₄_mem
      have hq₁₃ : q₁ = q₃ := by omega
      have hq₂₄ : q₂ = q₄ := by omega
      subst hq₁₃; subst hq₂₄
      have hd_eq : d₀ = d₁ := Nat.mul_left_cancel (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos) heq
      subst hd_eq
      rfl
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hcard⟩
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hcard
      let q₁ := min a b
      let q₂ := max a b
      have hlt : q₁ < q₂ := by
        rcases lt_or_gt_of_ne hab_ne with h | h
        · simp [q₁, q₂, min_eq_left h.le, max_eq_right h.le, h]
        · simp [q₁, q₂, min_eq_right h.le, max_eq_left h.le, h]
      have hpair_eq : d.primeFactors ∩ Q_z = {q₁, q₂} := by
        rw [hab_eq]
        rcases le_total a b with h | h
        · simp [q₁, q₂, min_eq_left h, max_eq_right h]
        · simp [q₁, q₂, min_eq_right h, max_eq_left h, Finset.pair_comm]
      have hq₁_mem : q₁ ∈ d.primeFactors ∩ Q_z := hpair_eq ▸ Finset.mem_insert_self q₁ {q₂}
      have hq₂_mem : q₂ ∈ d.primeFactors ∩ Q_z := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
      rcases Finset.mem_inter.mp hq₁_mem with ⟨hq₁_pf, hq₁Q⟩
      rcases Finset.mem_inter.mp hq₂_mem with ⟨hq₂_pf, hq₂Q⟩
      have hq₁_pr := hQ_pr q₁ hq₁Q
      have hq₂_pr := hQ_pr q₂ hq₂Q
      have hq₁₂_dvd : q₁ * q₂ ∣ d := by
        have hcop : Nat.Coprime q₁ q₂ :=
          ((hq₂_pr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hq₁_pr.pos hlt)).symm
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq₁_pf)
          (Nat.dvd_of_mem_primeFactors hq₂_pf)
      let d₀ := d / (q₁ * q₂)
      have hd_eq : q₁ * q₂ * d₀ = d := Nat.mul_div_cancel' hq₁₂_dvd
      have hd₀D_full : d₀ ∈ D_xi P xi := mem_D_xi_of_dvd hP hdD ⟨q₁ * q₂, by rw [mul_comm, hd_eq]⟩
      have hd_le : d ≤ xi := ((mem_D_xi_iff P xi d).mp hdD).2
      have hd₀_le : d₀ ≤ xi / (q₁ * q₂) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)).mpr
          (by rw [mul_comm, hd_eq]; exact hd_le)
      have hd₀_sq := squarefree_of_mem_D_xi hP hd₀D_full
      have hd₀_sub_P := primeFactors_subset_of_mem_D_xi hP hd₀D_full
      have hd₀_ne := ne_zero_of_mem_D_xi hP hd₀D_full
      have hcop : Nat.Coprime (q₁ * q₂) d₀ := by
        have hsq : Squarefree (q₁ * q₂ * d₀) := by rw [hd_eq]; exact squarefree_of_mem_D_xi hP hdD
        exact Nat.coprime_of_squarefree_mul hsq
      have hd₀_sub : d₀.primeFactors ⊆ P_lt := by
        intro r hr
        have hrP := hd₀_sub_P hr
        have hrd : r ∈ d.primeFactors := by
          rw [← hd_eq, Nat.primeFactors_mul (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos).ne' hd₀_ne]
          exact Finset.mem_union_right _ hr
        have hr_not_q₁₂ : r ≠ q₁ ∧ r ≠ q₂ := by
          have hr_dvd : r ∣ d₀ := Nat.dvd_of_mem_primeFactors hr
          constructor
          · rintro rfl
            exact (Nat.Prime.coprime_iff_not_dvd hq₁_pr).mp
              (hcop.coprime_dvd_left (dvd_mul_right q₁ q₂)) hr_dvd
          · rintro rfl
            exact (Nat.Prime.coprime_iff_not_dvd hq₂_pr).mp
              (hcop.coprime_dvd_left (dvd_mul_left q₂ q₁)) hr_dvd
        have hr_notQ : r ∉ Q_z := by
          intro hrQ
          have hmem : r ∈ d.primeFactors ∩ Q_z := Finset.mem_inter.mpr ⟨hrd, hrQ⟩
          rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> simp at hr_not_q₁₂
        rw [← hunion, Finset.mem_union] at hrP
        exact hrP.resolve_right hr_notQ
      have hd₀_mem : d₀ ∈ D_xi P_lt (xi / (q₁ * q₂)) :=
        (mem_D_xi_iff_squarefree hP_lt_pr).mpr ⟨hd₀_sq, hd₀_sub, hd₀_le⟩
      refine ⟨⟨q₁, q₂, d₀⟩, ?_, hd_eq⟩
      simp only [T2, Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hq₁Q, ⟨hq₂Q, hlt⟩, hd₀_mem⟩
    · intro p _; rfl
  rw [hJ_split, hS0, hS1, hS2]

/-- Companion 2-prime inclusion-exclusion lower bound on `selbergJ g (P.filter (· < z)) xi`
when `xi < z ^ 3`. -/
theorem selbergJ_lt_two_prime_inclusion_exclusion_le
    (P : Finset ℕ) (g : ℕ → ℝ) (z xi : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (hxi : xi < z ^ 3) :
    let P_lt := P.filter (· < z)
    let Q_z := P.filter (z ≤ ·)
    selbergJ g P xi -
      ∑ q ∈ Q_z, selbergH g q * selbergJ g P (xi / q) +
      ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
        selbergH g q₁ * selbergH g q₂ * selbergJ g P (xi / (q₁ * q₂)) ≤
      selbergJ g P_lt xi := by
  dsimp only
  set P_lt := P.filter (· < z)
  set Q_z := P.filter (z ≤ ·)
  have hP_lt_pr : ∀ p ∈ P_lt, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have hg_lt : ∀ p ∈ P_lt, 0 < g p ∧ g p < 1 := fun p hp => hg p (Finset.mem_filter.mp hp).1
  have hQ_pr : ∀ p ∈ Q_z, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have hmain := selbergJ_two_prime_inclusion_exclusion P g z xi hP hxi
  dsimp only at hmain
  have h1 : ∀ q ∈ Q_z, selbergJ g P (xi / q) =
      selbergJ g P_lt (xi / q) + ∑ r ∈ Q_z, selbergH g r * selbergJ g P_lt ((xi / q) / r) := by
    intro q hq
    have hq_z : z ≤ q := (Finset.mem_filter.mp hq).2
    have hxq_lt : xi / q < z ^ 3 := lt_of_le_of_lt (Nat.div_le_self xi q) hxi
    have hxq := selbergJ_two_prime_inclusion_exclusion P g z (xi / q) hP hxq_lt
    dsimp only at hxq
    have hzero : ∑ r₁ ∈ Q_z, ∑ r₂ ∈ Q_z.filter (r₁ < ·),
        selbergH g r₁ * selbergH g r₂ * selbergJ g P_lt ((xi / q) / (r₁ * r₂)) = 0 := by
      refine Finset.sum_eq_zero fun r₁ hr₁ => Finset.sum_eq_zero fun r₂ hr₂ => ?_
      have hr₁_z : z ≤ r₁ := (Finset.mem_filter.mp hr₁).2
      have hr₂_z : z ≤ r₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
      have hprod_ge : z ^ 3 ≤ q * (r₁ * r₂) := by
        calc z ^ 3 = z * (z * z) := by ring
          _ ≤ q * (r₁ * r₂) := Nat.mul_le_mul hq_z (Nat.mul_le_mul hr₁_z hr₂_z)
      have hdiv0 : (xi / q) / (r₁ * r₂) = 0 := by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_eq_of_lt (lt_of_lt_of_le hxi hprod_ge)
      rw [hdiv0, selbergJ_zero hP_lt_pr, mul_zero]
    rw [hxq, hzero, add_zero]
  have h1_sum :
      ∑ q ∈ Q_z, selbergH g q * selbergJ g P (xi / q) =
        (∑ q ∈ Q_z, selbergH g q * selbergJ g P_lt (xi / q)) +
        ∑ q ∈ Q_z, ∑ r ∈ Q_z, selbergH g q * selbergH g r * selbergJ g P_lt (xi / (q * r)) := by
    trans ∑ q ∈ Q_z, (selbergH g q * selbergJ g P_lt (xi / q) +
        ∑ r ∈ Q_z, selbergH g q * selbergH g r * selbergJ g P_lt (xi / (q * r)))
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [h1 q hq, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.div_div_eq_div_mul]
      ring
    · rw [Finset.sum_add_distrib]
  have h2_pairs :
      2 * ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
          selbergH g q₁ * selbergH g q₂ * selbergJ g P_lt (xi / (q₁ * q₂)) ≤
        ∑ q ∈ Q_z, ∑ r ∈ Q_z, selbergH g q * selbergH g r * selbergJ g P_lt (xi / (q * r)) := by
    let F : ℕ → ℕ → ℝ := fun q r => selbergH g q * selbergH g r * selbergJ g P_lt (xi / (q * r))
    have hF_symm : ∀ q r, F q r = F r q := fun q r => by
      simp only [F, mul_comm q r]
      ring
    have hF_nonneg : ∀ q ∈ Q_z, ∀ r ∈ Q_z, 0 ≤ F q r := fun q hq r hr => by
      have hq_sub : q.primeFactors ⊆ P := by
        rw [(hQ_pr q hq).primeFactors]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hq).1
      have hr_sub : r.primeFactors ⊆ P := by
        rw [(hQ_pr r hr).primeFactors]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hr).1
      exact mul_nonneg (mul_nonneg (selbergH_nonneg hg hq_sub) (selbergH_nonneg hg hr_sub))
        (selbergJ_nonneg hP_lt_pr hg_lt _)
    have hsplit : ∑ q ∈ Q_z, ∑ r ∈ Q_z, F q r =
        (∑ q ∈ Q_z, ∑ r ∈ Q_z.filter (q < ·), F q r) +
        (∑ q ∈ Q_z, ∑ r ∈ Q_z.filter (· < q), F q r) +
        ∑ q ∈ Q_z, F q q := by
      have hrow : ∀ q ∈ Q_z, ∑ r ∈ Q_z, F q r =
          (∑ r ∈ Q_z.filter (q < ·), F q r) + (∑ r ∈ Q_z.filter (· < q), F q r) + F q q := by
        intro q hq
        have hlt_le : Q_z.filter (q < ·) ∪ Q_z.filter (· < q) ∪ {q} = Q_z := by
          ext r
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | rfl) <;> assumption
          · intro hr
            rcases lt_trichotomy q r with h | rfl | h
            · exact Or.inl (Or.inl ⟨hr, h⟩)
            · exact Or.inr rfl
            · exact Or.inl (Or.inr ⟨hr, h⟩)
        have hd1 : Disjoint (Q_z.filter (q < ·)) (Q_z.filter (· < q)) := by
          rw [Finset.disjoint_left]
          intro r h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hd2 : Disjoint (Q_z.filter (q < ·) ∪ Q_z.filter (· < q)) {q} := by
          rw [Finset.disjoint_left]
          intro r h12 h3
          rw [Finset.mem_singleton] at h3
          subst h3
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact lt_irrefl _ (Finset.mem_filter.mp h1).2
          · exact lt_irrefl _ (Finset.mem_filter.mp h2).2
        conv_lhs => rw [← hlt_le]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym_sum : ∑ q ∈ Q_z, ∑ r ∈ Q_z.filter (· < q), F q r =
        ∑ q ∈ Q_z, ∑ r ∈ Q_z.filter (q < ·), F q r := by
      have hs1 : ∑ q ∈ Q_z, ∑ r ∈ Q_z.filter (· < q), F q r =
          ∑ p ∈ Q_z.sigma (fun q => Q_z.filter (· < q)), F p.1 p.2 := by
        rw [Finset.sum_sigma]
      have hs2 : ∑ q ∈ Q_z, ∑ r ∈ Q_z.filter (q < ·), F q r =
          ∑ p ∈ Q_z.sigma (fun q => Q_z.filter (q < ·)), F p.1 p.2 := by
        rw [Finset.sum_sigma]
      have hbij : ∑ p ∈ Q_z.sigma (fun q => Q_z.filter (· < q)), F p.1 p.2 =
          ∑ p ∈ Q_z.sigma (fun q => Q_z.filter (q < ·)), F p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨q, r⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
          exact ⟨hp.2.1, hp.1, hp.2.2⟩
        · rintro ⟨q₁, r₁⟩ _ ⟨q₂, r₂⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hr⟩
          have : q₁ = q₂ := by simpa using hr
          subst this; rfl
        · rintro ⟨r, q⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter] at hp
          exact ⟨⟨q, r⟩, Finset.mem_sigma.mpr ⟨hp.2.1, Finset.mem_filter.mpr ⟨hp.1, hp.2.2⟩⟩, rfl⟩
        · rintro ⟨q, r⟩ _
          exact hF_symm q r
      rw [hs1, hs2, hbij]
    have hdiag_nn : 0 ≤ ∑ q ∈ Q_z, F q q :=
      Finset.sum_nonneg fun q hq => hF_nonneg q hq q hq
    rw [hsplit, hsym_sum]
    linarith
  have h2_eq :
      ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
          selbergH g q₁ * selbergH g q₂ * selbergJ g P (xi / (q₁ * q₂)) =
        ∑ q₁ ∈ Q_z, ∑ q₂ ∈ Q_z.filter (q₁ < ·),
          selbergH g q₁ * selbergH g q₂ * selbergJ g P_lt (xi / (q₁ * q₂)) := by
    refine Finset.sum_congr rfl fun q₁ hq₁ => Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq₁_z : z ≤ q₁ := (Finset.mem_filter.mp hq₁).2
    have hq₂_z : z ≤ q₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
    have hdiv_lt : xi / (q₁ * q₂) < z := by
      have hz_pos : 0 < z := by
        by_contra h0
        have hz0 : z = 0 := by omega
        subst hz0; simp at hxi
      have hq₁₂_ge : z ^ 2 ≤ q₁ * q₂ := by
        calc z ^ 2 = z * z := by ring
          _ ≤ q₁ * q₂ := Nat.mul_le_mul hq₁_z hq₂_z
      have hmul : (xi / (q₁ * q₂)) * z ^ 2 < z * z ^ 2 := by
        calc (xi / (q₁ * q₂)) * z ^ 2 ≤ (xi / (q₁ * q₂)) * (q₁ * q₂) :=
              Nat.mul_le_mul_left _ hq₁₂_ge
          _ ≤ xi := Nat.div_mul_le_self xi (q₁ * q₂)
          _ < z ^ 3 := hxi
          _ = z * z ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hD_eq : D_xi P (xi / (q₁ * q₂)) = D_xi P_lt (xi / (q₁ * q₂)) := by
      ext d
      constructor
      · intro hd
        rcases (mem_D_xi_iff_squarefree hP).mp hd with ⟨hd_sq, hd_sub, hd_le⟩
        refine (mem_D_xi_iff_squarefree hP_lt_pr).mpr ⟨hd_sq, ?_, hd_le⟩
        intro p hp
        have hp_le : p ≤ d := Nat.le_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨hd_sub hp, hp_le.trans_lt (hd_le.trans_lt hdiv_lt)⟩
      · exact fun hd => D_xi_mono_P (Finset.filter_subset _ P) _ hd
    have hJ_eq : selbergJ g P (xi / (q₁ * q₂)) = selbergJ g P_lt (xi / (q₁ * q₂)) := by
      unfold selbergJ; rw [hD_eq]
    rw [hJ_eq]
  rw [hmain, h1_sum, h2_eq]
  linarith

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Optimal Selberg Upper Bound and Prime-Omission Monotonicity

Proves the `3^ω(L)` lcm-pair counting identity `card_lcm_pairs_eq_three_pow`, the optimal
Selberg upper bound `selberg_optimal_upper_bound`, and prime-omission monotonicity
`eulerProd_mul_selbergJ_omission_mono`.
-/

namespace BuchstabSwitching

/-! ### LCM Pair Counting and Optimal Selberg Upper Bound -/

private lemma card_union_eq_powerset_pairs (S : Finset ℕ) :
    ((S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = S)).card = 3 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => decide
  | @insert a s ha ih =>
    let P := (s.powerset ×ˢ s.powerset).filter (fun p => p.1 ∪ p.2 = s)
    let f₁ : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (insert a p.1, insert a p.2)
    let f₂ : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (insert a p.1, p.2)
    let f₃ : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (p.1, insert a p.2)
    have hset : ((insert a s).powerset ×ˢ (insert a s).powerset).filter
          (fun p => p.1 ∪ p.2 = insert a s) =
        P.image f₁ ∪ P.image f₂ ∪ P.image f₃ := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_union, Finset.mem_image, P, f₁, f₂, f₃]
      constructor
      · rintro ⟨⟨hA, hB⟩, hAB⟩
        have ha_mem : a ∈ A ∪ B := by rw [hAB]; exact Finset.mem_insert_self a s
        have ha_or : a ∈ A ∨ a ∈ B := Finset.mem_union.mp ha_mem
        have hA_erase : A.erase a ⊆ s := fun x hx =>
          Finset.mem_of_mem_insert_of_ne (hA (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
        have hB_erase : B.erase a ⊆ s := fun x hx =>
          Finset.mem_of_mem_insert_of_ne (hB (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
        have herase_union : A.erase a ∪ B.erase a = s := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (⟨hx, hxA⟩ | ⟨hx, hxB⟩)
            · exact Finset.mem_of_mem_insert_of_ne (hA hxA) hx
            · exact Finset.mem_of_mem_insert_of_ne (hB hxB) hx
          · intro hxs
            have hxne : x ≠ a := fun h => ha (h ▸ hxs)
            have hxAB : x ∈ A ∪ B := hAB ▸ Finset.mem_insert_of_mem hxs
            rcases Finset.mem_union.mp hxAB with hxA | hxB
            · exact Or.inl ⟨hxne, hxA⟩
            · exact Or.inr ⟨hxne, hxB⟩
        by_cases haA : a ∈ A <;> by_cases haB : a ∈ B
        · exact Or.inl (Or.inl ⟨(A.erase a, B.erase a),
            ⟨⟨hA_erase, hB_erase⟩, herase_union⟩,
            Prod.ext (Finset.insert_erase haA) (Finset.insert_erase haB)⟩)
        · have hB' : B ⊆ s := fun x hx =>
            Finset.mem_of_mem_insert_of_ne (hB hx) (fun h => haB (h ▸ hx))
          have hB_eq : B.erase a = B := Finset.erase_eq_of_notMem haB
          exact Or.inl (Or.inr ⟨(A.erase a, B),
            ⟨⟨hA_erase, hB'⟩, by rwa [hB_eq] at herase_union⟩,
            Prod.ext (Finset.insert_erase haA) rfl⟩)
        · have hA' : A ⊆ s := fun x hx =>
            Finset.mem_of_mem_insert_of_ne (hA hx) (fun h => haA (h ▸ hx))
          have hA_eq : A.erase a = A := Finset.erase_eq_of_notMem haA
          exact Or.inr ⟨(A, B.erase a),
            ⟨⟨hA', hB_erase⟩, by rwa [hA_eq] at herase_union⟩,
            Prod.ext rfl (Finset.insert_erase haB)⟩
        · exact absurd ha_or (by simp [haA, haB])
      · rintro ((⟨⟨A', B'⟩, ⟨⟨hA', hB'⟩, hAB'⟩, heq⟩ | ⟨⟨A', B'⟩, ⟨⟨hA', hB'⟩, hAB'⟩, heq⟩) |
          ⟨⟨A', B'⟩, ⟨⟨hA', hB'⟩, hAB'⟩, heq⟩)
        · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact ⟨⟨Finset.insert_subset_insert a hA', Finset.insert_subset_insert a hB'⟩,
            by rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem, hAB']⟩
        · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact ⟨⟨Finset.insert_subset_insert a hA',
              hB'.trans (Finset.subset_insert a s)⟩,
            by rw [Finset.insert_union, hAB']⟩
        · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact ⟨⟨hA'.trans (Finset.subset_insert a s),
              Finset.insert_subset_insert a hB'⟩,
            by rw [Finset.union_insert, hAB']⟩
    have hf₁_inj : Set.InjOn f₁ P := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
      rcases Finset.mem_filter.mp h₁ with ⟨h₁p, _⟩
      rcases Finset.mem_filter.mp h₂ with ⟨h₂p, _⟩
      rcases Finset.mem_product.mp h₁p with ⟨hA₁p, hB₁p⟩
      rcases Finset.mem_product.mp h₂p with ⟨hA₂p, hB₂p⟩
      have haA₁ : a ∉ A₁ := fun h => ha (Finset.mem_powerset.mp hA₁p h)
      have haB₁ : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁p h)
      have haA₂ : a ∉ A₂ := fun h => ha (Finset.mem_powerset.mp hA₂p h)
      have haB₂ : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂p h)
      rcases Prod.ext_iff.mp heq with ⟨hA, hB⟩
      dsimp only [f₁] at hA hB
      have hA' : A₁ = A₂ := by
        have := congrArg (fun t => Finset.erase t a) hA
        simpa [Finset.erase_insert haA₁, Finset.erase_insert haA₂] using this
      have hB' : B₁ = B₂ := by
        have := congrArg (fun t => Finset.erase t a) hB
        simpa [Finset.erase_insert haB₁, Finset.erase_insert haB₂] using this
      exact Prod.ext hA' hB'
    have hf₂_inj : Set.InjOn f₂ P := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
      rcases Finset.mem_filter.mp h₁ with ⟨h₁p, _⟩
      rcases Finset.mem_filter.mp h₂ with ⟨h₂p, _⟩
      rcases Finset.mem_product.mp h₁p with ⟨hA₁p, _⟩
      rcases Finset.mem_product.mp h₂p with ⟨hA₂p, _⟩
      have haA₁ : a ∉ A₁ := fun h => ha (Finset.mem_powerset.mp hA₁p h)
      have haA₂ : a ∉ A₂ := fun h => ha (Finset.mem_powerset.mp hA₂p h)
      rcases Prod.ext_iff.mp heq with ⟨hA, hB⟩
      dsimp only [f₂] at hA hB
      have hA' : A₁ = A₂ := by
        have := congrArg (fun t => Finset.erase t a) hA
        simpa [Finset.erase_insert haA₁, Finset.erase_insert haA₂] using this
      exact Prod.ext hA' hB
    have hf₃_inj : Set.InjOn f₃ P := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
      rcases Finset.mem_filter.mp h₁ with ⟨h₁p, _⟩
      rcases Finset.mem_filter.mp h₂ with ⟨h₂p, _⟩
      rcases Finset.mem_product.mp h₁p with ⟨_, hB₁p⟩
      rcases Finset.mem_product.mp h₂p with ⟨_, hB₂p⟩
      have haB₁ : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁p h)
      have haB₂ : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂p h)
      rcases Prod.ext_iff.mp heq with ⟨hA, hB⟩
      dsimp only [f₃] at hA hB
      have hB' : B₁ = B₂ := by
        have := congrArg (fun t => Finset.erase t a) hB
        simpa [Finset.erase_insert haB₁, Finset.erase_insert haB₂] using this
      exact Prod.ext hA hB'
    have hdisj₁₂ : Disjoint (P.image f₁) (P.image f₂) := by
      rw [Finset.disjoint_left]
      intro ⟨A, B⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨A₁, B₁⟩, _, h1eq⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨A₂, B₂⟩, h2p, h2eq⟩
      rcases Finset.mem_filter.mp h2p with ⟨h2prod, _⟩
      rcases Finset.mem_product.mp h2prod with ⟨_, hB₂p⟩
      have haB₁ : a ∈ B := by
        have h : insert a B₁ = B := (Prod.ext_iff.mp h1eq).2
        rw [← h]; exact Finset.mem_insert_self a B₁
      have haB₂ : a ∉ B := by
        have h : B₂ = B := (Prod.ext_iff.mp h2eq).2
        rw [← h]; exact fun hm => ha (Finset.mem_powerset.mp hB₂p hm)
      exact haB₂ haB₁
    have hdisj₁₃ : Disjoint (P.image f₁) (P.image f₃) := by
      rw [Finset.disjoint_left]
      intro ⟨A, B⟩ h1 h3
      rcases Finset.mem_image.mp h1 with ⟨⟨A₁, B₁⟩, _, h1eq⟩
      rcases Finset.mem_image.mp h3 with ⟨⟨A₂, B₂⟩, h3p, h3eq⟩
      rcases Finset.mem_filter.mp h3p with ⟨h3prod, _⟩
      rcases Finset.mem_product.mp h3prod with ⟨hA₂p, _⟩
      have haA₁ : a ∈ A := by
        have h : insert a A₁ = A := (Prod.ext_iff.mp h1eq).1
        rw [← h]; exact Finset.mem_insert_self a A₁
      have haA₃ : a ∉ A := by
        have h : A₂ = A := (Prod.ext_iff.mp h3eq).1
        rw [← h]; exact fun hm => ha (Finset.mem_powerset.mp hA₂p hm)
      exact haA₃ haA₁
    have hdisj₂₃ : Disjoint (P.image f₂) (P.image f₃) := by
      rw [Finset.disjoint_left]
      intro ⟨A, B⟩ h2 h3
      rcases Finset.mem_image.mp h2 with ⟨⟨A₁, B₁⟩, _, h2eq⟩
      rcases Finset.mem_image.mp h3 with ⟨⟨A₂, B₂⟩, h3p, h3eq⟩
      rcases Finset.mem_filter.mp h3p with ⟨h3prod, _⟩
      rcases Finset.mem_product.mp h3prod with ⟨hA₂p, _⟩
      have haA₂ : a ∈ A := by
        have h : insert a A₁ = A := (Prod.ext_iff.mp h2eq).1
        rw [← h]; exact Finset.mem_insert_self a A₁
      have haA₃ : a ∉ A := by
        have h : A₂ = A := (Prod.ext_iff.mp h3eq).1
        rw [← h]; exact fun hm => ha (Finset.mem_powerset.mp hA₂p hm)
      exact haA₃ haA₂
    rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj₁₃, hdisj₂₃⟩),
      Finset.card_union_of_disjoint hdisj₁₂,
      Finset.card_image_of_injOn hf₁_inj,
      Finset.card_image_of_injOn hf₂_inj,
      Finset.card_image_of_injOn hf₃_inj,
      ih, Finset.card_insert_of_notMem ha, pow_succ]
    ring

/-- Number of divisor pairs `(d₁, d₂)` with `lcm d₁ d₂ = L` for squarefree `L` is `3 ^ ω(L)`. -/
theorem card_lcm_pairs_eq_three_pow {L : ℕ} (hL : Squarefree L) :
    ((L.divisors ×ˢ L.divisors).filter (fun p => Nat.lcm p.1 p.2 = L)).card =
      3 ^ L.primeFactors.card := by
  rw [← card_union_eq_powerset_pairs L.primeFactors]
  refine Finset.card_bij (fun p _ => (p.1.primeFactors, p.2.primeFactors)) ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_powerset] at hp ⊢
    rcases hp with ⟨⟨⟨hd₁, _⟩, ⟨hd₂, _⟩⟩, hlcm⟩
    have hd₁_ne : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero hL.ne_zero hd₁
    have hd₂_ne : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero hL.ne_zero hd₂
    refine ⟨⟨Nat.primeFactors_mono hd₁ hL.ne_zero, Nat.primeFactors_mono hd₂ hL.ne_zero⟩, ?_⟩
    rw [← primeFactors_lcm hd₁_ne hd₂_ne, hlcm]
  · rintro ⟨d₁, d₂⟩ hp₁ ⟨d₃, d₄⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hd₁_sq : Squarefree d₁ := hL.squarefree_of_dvd hp₁.1.1.1
    have hd₂_sq : Squarefree d₂ := hL.squarefree_of_dvd hp₁.1.2.1
    have hd₃_sq : Squarefree d₃ := hL.squarefree_of_dvd hp₂.1.1.1
    have hd₄_sq : Squarefree d₄ := hL.squarefree_of_dvd hp₂.1.2.1
    rcases Prod.ext_iff.mp heq with ⟨h13, h24⟩
    dsimp only at h13 h24
    have hd₁₃ : d₁ = d₃ := by
      rw [← Nat.prod_primeFactors_of_squarefree hd₁_sq,
        ← Nat.prod_primeFactors_of_squarefree hd₃_sq, h13]
    have hd₂₄ : d₂ = d₄ := by
      rw [← Nat.prod_primeFactors_of_squarefree hd₂_sq,
        ← Nat.prod_primeFactors_of_squarefree hd₄_sq, h24]
    exact Prod.ext hd₁₃ hd₂₄
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hAB
    rcases hAB with ⟨⟨hA, hB⟩, hU⟩
    let d₁ := ∏ p ∈ A, p
    let d₂ := ∏ p ∈ B, p
    have hA_pr : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hA hp)
    have hB_pr : ∀ p ∈ B, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hB hp)
    have hd₁_ne : d₁ ≠ 0 := (Finset.prod_pos fun p hp => (hA_pr p hp).pos).ne'
    have hd₂_ne : d₂ ≠ 0 := (Finset.prod_pos fun p hp => (hB_pr p hp).pos).ne'
    have hd₁_dvd : d₁ ∣ L := by
      rw [← Nat.prod_primeFactors_of_squarefree hL]
      exact Finset.prod_dvd_prod_of_subset A L.primeFactors _ hA
    have hd₂_dvd : d₂ ∣ L := by
      rw [← Nat.prod_primeFactors_of_squarefree hL]
      exact Finset.prod_dvd_prod_of_subset B L.primeFactors _ hB
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
      have hsub : Nat.lcm d₁ d₂ ∣ L := Nat.lcm_dvd hd₁_dvd hd₂_dvd
      exact hL.squarefree_of_dvd hsub
    have hlcm_eq : Nat.lcm d₁ d₂ = L := by
      rw [← Nat.prod_primeFactors_of_squarefree hlcm_sq,
        ← Nat.prod_primeFactors_of_squarefree hL,
        primeFactors_lcm hd₁_ne hd₂_ne,
        Nat.primeFactors_prod hA_pr, Nat.primeFactors_prod hB_pr, hU]
    refine ⟨(d₁, d₂), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨hd₁_dvd, hL.ne_zero⟩, ⟨hd₂_dvd, hL.ne_zero⟩⟩, hlcm_eq⟩
    · exact Prod.ext (Nat.primeFactors_prod hA_pr) (Nat.primeFactors_prod hB_pr)

/-- Optimal Selberg `Λ²` upper bound with `3^ω(L)` remainder weight over `D_xi P (ξ²)`. -/
theorem selberg_optimal_upper_bound (I P : Finset ℕ) (a : ℕ → ℝ) (g : ℕ → ℝ) (xi : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    (ha : ∀ n ∈ I, 0 ≤ a n) (hxi : 1 ≤ xi) :
    sieveCount I a P ≤
      sieveMass I a / selbergJ g P xi +
        ∑ L ∈ D_xi P (xi ^ 2), (3 : ℝ) ^ L.primeFactors.card * |sieveRem I a (gProd g) L| := by
  set D := D_xi P xi
  set lam := selbergLam g P xi
  have h1D : 1 ∈ D := one_mem_D_xi P hxi
  have hlam1 : lam 1 = 1 := selbergLam_one hP hg hxi
  have hsub_unsieved :
      I.filter (fun n => ∀ p ∈ P, ¬ p ∣ n) ⊆ I.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop⟩
    refine Finset.mem_filter.mpr ⟨hnI, fun d hdD hdn => ?_⟩
    rcases (mem_D_xi_iff P xi d).mp hdD with ⟨⟨S, hSP, rfl⟩, _⟩
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hpd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hpS
      exact absurd (hpd.trans hdn) (hncop p (hSP hpS))
  have hcount_le : sieveCount I a P ≤
      ∑ n ∈ I.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1), a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_unsieved
      (fun n hn _ => ha n (Finset.mem_filter.mp hn).1)
  have hsieve := selberg_lambda_sq_upper_sieve_real I D lam a h1D hlam1 ha
  have hsplit : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n =
      (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * gProd g (Nat.lcm d₁ d₂)) * sieveMass I a +
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂) := by
    have hterm : ∀ d₁ d₂ : ℕ,
        lam d₁ * lam d₂ * ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n =
          lam d₁ * lam d₂ * gProd g (Nat.lcm d₁ d₂) * sieveMass I a +
            lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂) := by
      intro d₁ d₂
      unfold sieveRem sieveDivMass
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hmain : (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * gProd g (Nat.lcm d₁ d₂)) * sieveMass I a =
      sieveMass I a / selbergJ g P xi := by
    rw [selberg_quad_form_eq_inv_J hP hg hxi]
    ring
  have hrem_abs :
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂) ≤
        ∑ L ∈ D_xi P (xi ^ 2), (3 : ℝ) ^ L.primeFactors.card * |sieveRem I a (gProd g) L| := by
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂)
        ≤ |∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂)| :=
          le_abs_self _
      _ ≤ ∑ d₁ ∈ D, |∑ d₂ ∈ D, lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂)| :=
          Finset.sum_le_sum fun d₁ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |sieveRem I a (gProd g) (Nat.lcm d₁ d₂)| := by
          refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |lam d₁| ≤ 1 := abs_selbergLam_le_one hP hg xi d₁
          have h2 : |lam d₂| ≤ 1 := abs_selbergLam_le_one hP hg xi d₂
          calc |lam d₁| * |lam d₂| * |sieveRem I a (gProd g) (Nat.lcm d₁ d₂)|
              ≤ 1 * 1 * |sieveRem I a (gProd g) (Nat.lcm d₁ d₂)| := by gcongr
            _ = |sieveRem I a (gProd g) (Nat.lcm d₁ d₂)| := by ring
      _ = ∑ p ∈ D ×ˢ D, |sieveRem I a (gProd g) (Nat.lcm p.1 p.2)| := by
          rw [← Finset.sum_product']
      _ = ∑ L ∈ D_xi P (xi ^ 2),
            ∑ p ∈ (D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L),
              |sieveRem I a (gProd g) (Nat.lcm p.1 p.2)| := by
          symm
          refine Finset.sum_fiberwise_of_maps_to ?_ _
          rintro ⟨d₁, d₂⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
          exact lcm_mem_D_xi_sq hP hd₁ hd₂
      _ ≤ ∑ L ∈ D_xi P (xi ^ 2), (3 : ℝ) ^ L.primeFactors.card * |sieveRem I a (gProd g) L| := by
          refine Finset.sum_le_sum fun L hL => ?_
          have hconst : ∑ p ∈ (D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L),
                |sieveRem I a (gProd g) (Nat.lcm p.1 p.2)| =
              (((D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L)).card : ℝ) *
                |sieveRem I a (gProd g) L| := by
            trans ∑ _p ∈ (D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L), |sieveRem I a (gProd g) L|
            · refine Finset.sum_congr rfl fun p hp => ?_
              rw [(Finset.mem_filter.mp hp).2]
            · rw [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hL_sq : Squarefree L := squarefree_of_mem_D_xi hP hL
          have hL_ne : L ≠ 0 := hL_sq.ne_zero
          have hsub_fib : (D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L) ⊆
              (L.divisors ×ˢ L.divisors).filter (fun p => Nat.lcm p.1 p.2 = L) := by
            rintro ⟨d₁, d₂⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp ⊢
            exact ⟨⟨⟨hp.2 ▸ Nat.dvd_lcm_left d₁ d₂, hL_ne⟩,
              ⟨hp.2 ▸ Nat.dvd_lcm_right d₁ d₂, hL_ne⟩⟩, hp.2⟩
          have hcard : ((D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L)).card ≤
              3 ^ L.primeFactors.card :=
            (Finset.card_le_card hsub_fib).trans_eq (card_lcm_pairs_eq_three_pow hL_sq)
          have hcardR : (((D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = L)).card : ℝ) ≤
              (3 : ℝ) ^ L.primeFactors.card := by
            exact_mod_cast hcard
          gcongr
  calc sieveCount I a P
      ≤ ∑ n ∈ I.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1), a n := hcount_le
    _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n := hsieve
    _ = sieveMass I a / selbergJ g P xi +
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * sieveRem I a (gProd g) (Nat.lcm d₁ d₂) := by
        rw [hsplit, hmain]
    _ ≤ sieveMass I a / selbergJ g P xi +
          ∑ L ∈ D_xi P (xi ^ 2), (3 : ℝ) ^ L.primeFactors.card * |sieveRem I a (gProd g) L| := by
        gcongr

/-! ### Prime-Omission Monotonicity for `V(P) * J(P, ξ)` -/

/-- Omitting primes from `P` does not decrease `eulerProd g P * selbergJ g P xi`. -/
theorem eulerProd_mul_selbergJ_omission_mono (P' P : Finset ℕ) (g : ℕ → ℝ) (xi : ℕ)
    (hsub : P' ⊆ P) (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) :
    eulerProd g P * selbergJ g P xi ≤ eulerProd g P' * selbergJ g P' xi := by
  set Q := P \ P'
  have hdisj : Disjoint Q P' := disjoint_sdiff_self_left
  have hunion : Q ∪ P' = P := Finset.sdiff_union_of_subset hsub
  have hQ_sub : Q ⊆ P := Finset.sdiff_subset
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hP p (hsub hp)
  have hQ_pr : ∀ p ∈ Q, p.Prime := fun p hp => hP p (hQ_sub hp)
  have hV_split : eulerProd g P = eulerProd g Q * eulerProd g P' := by
    unfold eulerProd
    rw [← hunion, Finset.prod_union hdisj]
  have hVQ_pos : 0 < eulerProd g Q :=
    Finset.prod_pos fun p hp => sub_pos.mpr (hg p (hQ_sub hp)).2
  have hVP'_pos : 0 < eulerProd g P' :=
    Finset.prod_pos fun p hp => sub_pos.mpr (hg p (hsub hp)).2
  have hJ_le : selbergJ g P xi ≤
      (∏ p ∈ Q, (1 / (1 - g p))) * selbergJ g P' xi := by
    have hprod_Q : ∏ p ∈ Q, (1 / (1 - g p)) = ∑ S ∈ Q.powerset, selbergH g (∏ p ∈ S, p) := by
      have h1 : ∀ p ∈ Q, 1 / (1 - g p) = 1 + g p / (1 - g p) := by
        intro p hp
        have hne : 1 - g p ≠ 0 := (sub_pos.mpr (hg p (hQ_sub hp)).2).ne'
        field_simp [hne]
        ring
      rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hQ_pr p (Finset.mem_powerset.mp hS hp)
      simp [selbergH, Nat.primeFactors_prod hS_pr]
    rw [hprod_Q, Finset.sum_mul]
    have hprod_sum :
        ∑ S ∈ Q.powerset, selbergH g (∏ p ∈ S, p) * selbergJ g P' xi =
          ∑ p ∈ Q.powerset ×ˢ D_xi P' xi, selbergH g ((∏ q ∈ p.1, q) * p.2) := by
      unfold selbergJ
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun ⟨S, d'⟩ hp => ?_
      rcases Finset.mem_product.mp hp with ⟨hS, hd'⟩
      have hS_sub : S ⊆ Q := Finset.mem_powerset.mp hS
      have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hQ_pr q (hS_sub hq)
      have hS_ne : (∏ q ∈ S, q) ≠ 0 := (Finset.prod_pos fun q hq => (hS_pr q hq).pos).ne'
      have hd'_ne : d' ≠ 0 := ne_zero_of_mem_D_xi hP'_pr hd'
      have hd'_sub : d'.primeFactors ⊆ P' := primeFactors_subset_of_mem_D_xi hP'_pr hd'
      have hcop : Nat.Coprime (∏ q ∈ S, q) d' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hpos : 0 < Nat.gcd (∏ q ∈ S, q) d' := Nat.gcd_pos_of_pos_left d' (Nat.pos_of_ne_zero hS_ne)
        have hlt1 : 1 < Nat.gcd (∏ q ∈ S, q) d' := by omega
        obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd hlt1.ne'
        have hpS : p ∈ (∏ q ∈ S, q).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, hpg.trans (Nat.gcd_dvd_left _ _), hS_ne⟩
        have hpd' : p ∈ d'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, hpg.trans (Nat.gcd_dvd_right _ _), hd'_ne⟩
        rw [Nat.primeFactors_prod hS_pr] at hpS
        exact Finset.disjoint_left.mp hdisj (hS_sub hpS) (hd'_sub hpd')
      exact (selbergH_mul_of_coprime g hcop hS_ne hd'_ne).symm
    rw [hprod_sum]
    set f : Finset ℕ × ℕ → ℕ := fun p => (∏ q ∈ p.1, q) * p.2
    have hD_sub : D_xi P xi ⊆ (Q.powerset ×ˢ D_xi P' xi).image f := by
      intro d hd
      rcases (mem_D_xi_iff P xi d).mp hd with ⟨⟨S, hSP, rfl⟩, hle⟩
      let S₁ := S ∩ Q
      let S₂ := S ∩ P'
      have hS_split : S = S₁ ∪ S₂ := by
        ext p
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hp
          have hpP := hSP hp
          rw [← hunion, Finset.mem_union] at hpP
          rcases hpP with hpQ | hpP'
          · exact Or.inl ⟨hp, hpQ⟩
          · exact Or.inr ⟨hp, hpP'⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hS₁₂_disj : Disjoint S₁ S₂ := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hp1).2 (Finset.mem_inter.mp hp2).2
      have hprod_eq : (∏ p ∈ S, p) = (∏ p ∈ S₁, p) * (∏ p ∈ S₂, p) := by
        conv_lhs => rw [hS_split]
        exact Finset.prod_union hS₁₂_disj
      have hS₁_sub : S₁ ⊆ Q := Finset.inter_subset_right
      have hS₂_sub : S₂ ⊆ P' := Finset.inter_subset_right
      have hS₁_pos : 1 ≤ ∏ p ∈ S₁, p :=
        Finset.prod_pos fun p hp => (hQ_pr p (hS₁_sub hp)).pos
      have hS₂_le : ∏ p ∈ S₂, p ≤ xi := by
        calc ∏ p ∈ S₂, p = 1 * ∏ p ∈ S₂, p := (one_mul _).symm
          _ ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := Nat.mul_le_mul_right _ hS₁_pos
          _ = ∏ p ∈ S, p := hprod_eq.symm
          _ ≤ xi := hle
      have hd'_mem : (∏ p ∈ S₂, p) ∈ D_xi P' xi :=
        (mem_D_xi_iff P' xi _).mpr ⟨⟨S₂, hS₂_sub, rfl⟩, hS₂_le⟩
      exact Finset.mem_image.mpr ⟨(S₁, ∏ p ∈ S₂, p),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS₁_sub, hd'_mem⟩, hprod_eq.symm⟩
    have himg_nn : ∀ d ∈ (Q.powerset ×ˢ D_xi P' xi).image f, 0 ≤ selbergH g d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨⟨S, d'⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hS, hd'⟩
      have hS_sub := (Finset.mem_powerset.mp hS).trans hQ_sub
      have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS_sub hp)
      have hS_ne : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos fun p hp => (hS_pr p hp).pos).ne'
      have hd'_ne : d' ≠ 0 := ne_zero_of_mem_D_xi hP'_pr hd'
      have hd'_sub := (primeFactors_subset_of_mem_D_xi hP'_pr hd').trans hsub
      have hpf : ((∏ p ∈ S, p) * d').primeFactors ⊆ P := by
        rw [Nat.primeFactors_mul hS_ne hd'_ne, Nat.primeFactors_prod hS_pr]
        exact Finset.union_subset hS_sub hd'_sub
      exact selbergH_nonneg hg hpf
    calc selbergJ g P xi
        = ∑ d ∈ D_xi P xi, selbergH g d := rfl
      _ ≤ ∑ d ∈ (Q.powerset ×ˢ D_xi P' xi).image f, selbergH g d :=
          Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun d hd _ => himg_nn d hd)
      _ ≤ ∑ p ∈ Q.powerset ×ˢ D_xi P' xi, selbergH g (f p) :=
          Finset.sum_image_le_of_nonneg himg_nn
  calc eulerProd g P * selbergJ g P xi
      = eulerProd g Q * eulerProd g P' * selbergJ g P xi := by rw [hV_split]
    _ ≤ eulerProd g Q * eulerProd g P' * ((∏ p ∈ Q, (1 / (1 - g p))) * selbergJ g P' xi) := by
        gcongr
    _ = (eulerProd g Q * ∏ p ∈ Q, (1 / (1 - g p))) * (eulerProd g P' * selbergJ g P' xi) := by
        ring
    _ = 1 * (eulerProd g P' * selbergJ g P' xi) := by
        congr 1
        unfold eulerProd
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun p hp => ?_
        have hne : 1 - g p ≠ 0 := (sub_pos.mpr (hg p (hQ_sub hp)).2).ne'
        field_simp [hne]
    _ = eulerProd g P' * selbergJ g P' xi := one_mul _

end BuchstabSwitching
end SphMS

namespace SphMS
namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 5. Full All-Levels BJS Explicit Linear Sieve Theorem (Theorem 6) -/

section Theorem6

theorem fHat_summable {s : ℝ} (hs : 1 ≤ s) : Summable (fun n : ℕ => fHat n s) := by
  have hgeom : Summable (fun n : ℕ => (9607 / 10000 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : Summable (fun n : ℕ => 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (n - 1) * h_bjs s) := by
    have hshift : Summable (fun n : ℕ => (9607 / 10000 : ℝ) ^ (n - 1)) := by
      rw [← summable_nat_add_iff 1]
      simpa using hgeom
    simpa [mul_assoc] using (hshift.mul_left (2 * Real.exp 2)).mul_right (h_bjs s)
  refine Summable.of_nonneg_of_le (fun n => fHat_nonneg n s) (fun n => ?_) hdom
  rcases n with _ | m
  · simp [fHat_zero]; have := h_bjs_nonneg s; positivity
  · exact fHat_le_bjs_universal (m + 1) s (by omega) hs

theorem fHat_odd_summable {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun k : ℕ => fHat (2 * k + 1) s) := by
  have hgeom : Summable (fun k : ℕ => ((9607 / 10000 : ℝ) ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : Summable (fun k : ℕ => 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (2 * k) * h_bjs s) := by
    have hpow : Summable (fun k : ℕ => (9607 / 10000 : ℝ) ^ (2 * k)) :=
      hgeom.congr fun k => by rw [pow_mul]
    simpa [mul_assoc] using (hpow.mul_left (2 * Real.exp 2)).mul_right (h_bjs s)
  refine Summable.of_nonneg_of_le (fun k => fHat_nonneg _ s) (fun k => ?_) hdom
  simpa [Nat.add_sub_cancel] using fHat_le_bjs_universal (2 * k + 1) s (by omega) hs

theorem fHat_even_summable {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun k : ℕ => fHat (2 * (k + 1)) s) := by
  have hgeom : Summable (fun k : ℕ => ((9607 / 10000 : ℝ) ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : Summable (fun k : ℕ => 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (2 * k + 1) * h_bjs s) := by
    have hpow : Summable (fun k : ℕ => (9607 / 10000 : ℝ) ^ (2 * k + 1)) :=
      (hgeom.mul_right (9607 / 10000 : ℝ)).congr fun k => by rw [pow_add, pow_one, pow_mul]
    simpa [mul_assoc] using (hpow.mul_left (2 * Real.exp 2)).mul_right (h_bjs s)
  refine Summable.of_nonneg_of_le (fun k => fHat_nonneg _ s) (fun k => ?_) hdom
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
    fHat_le_bjs_universal (2 * (k + 1)) s (by omega) hs

private lemma hdvd_of_prime {Q P' : Finset ℕ} (hprime : ∀ p ∈ Q ∪ P', p.Prime) :
    ∀ n : ℕ, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n := by
  intro n S hS T hT
  refine forall_dvd_iff_prod_dvd_of_prime ?_ n
  intro p hp
  exact hprime p (Finset.union_subset_union hS hT hp)

private lemma primeFactors_prod_of_prime {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).primeFactors = R := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs_ne,
      hp.primeFactors, ih hs, Finset.insert_eq]

private lemma gProd_eq_self_of_prime (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    gProd g p = g p := by
  unfold gProd
  rw [hp.primeFactors, Finset.prod_singleton]

private lemma gProd_mul_cond {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (g : ℕ → ℝ) :
    ∀ S ⊆ Q, ∀ T ⊆ P',
      gProd g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, gProd g q) * (∏ p ∈ T, gProd g p) := by
  intro S hS T hT
  have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hprime q (Finset.mem_union_left P' (hS hq))
  have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hprime p (Finset.mem_union_right Q (hT hp))
  have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp => hprime p (Finset.union_subset_union hS hT hp)
  have hST_disj : Disjoint S T :=
    Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hT hdisj)
  unfold gProd
  rw [primeFactors_prod_of_prime hST_pr, Finset.prod_union hST_disj]
  congr 1
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [(hS_pr q hq).primeFactors, Finset.prod_singleton]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hT_pr p hp).primeFactors, Finset.prod_singleton]

private lemma sieveV_gProd_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) :
    sieveV (gProd g) P = eulerProd g P := by
  unfold sieveV eulerProd
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [gProd_eq_self_of_prime g (hP p hp)]

private lemma allLevelsMertensCond_gProd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} {K : ℝ} (h : AllLevelsMertensCond g P K) :
    AllLevelsMertensCond (gProd g) P K := by
  intro w z₁ hw hwz
  have h1 := h hw hwz
  have hVw : sieveV (gProd g) (P.filter (fun p : ℕ => (p : ℝ) < w)) =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w)) := by
    unfold sieveV
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [gProd_eq_self_of_prime g (hP p (Finset.filter_subset _ P hp))]
  have hVz : sieveV (gProd g) (P.filter (fun p : ℕ => (p : ℝ) < z₁)) =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁)) := by
    unfold sieveV
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [gProd_eq_self_of_prime g (hP p (Finset.filter_subset _ P hp))]
  rwa [hVw, hVz]

/-- **All-Levels BJS Explicit Linear Sieve Upper Bound (in terms of `fHat` series, unconditional)**:
For `D ≥ z > 1`, `0 < ε ≤ 1 / 74`, `ValidDecaySeq c_seq`, and `AllLevelsMertensCond g P' (1 + ε)`,
`sieveCount I a (Q ∪ P') ≤ (1 + ∑' k, fHat (2k+1) s + ε * C1_bjs c_seq ε * e^2 * h_bjs s) * sieveMass I a * eulerProd g (Q ∪ P') + riRemPlus I a (gProd g) Q P' D`. -/
theorem bjs_linear_sieve_upper_fHat {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ} {c_seq : ℕ → ℝ}
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    sieveCount I a (Q ∪ P') ≤
      ((1 + ∑' k : ℕ, fHat (2 * k + 1) s) + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') +
        riRemPlus I a (gProd g) Q P' D := by
  intro s
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hprime p (Finset.mem_union_right Q hp)
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq => hprime q (Finset.mem_union_left P' hq)
  have hQP'_pr : ∀ p ∈ Q ∪ P', p.Prime := hprime
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hP'_pr p hp).two_le, hP'_lt p hp⟩
  have hg_prod : ∀ p ∈ P', 0 ≤ gProd g p ∧ gProd g p ≤ 1 := fun p hp => by
    rw [gProd_eq_self_of_prime g (hP'_pr p hp)]
    exact hg p hp
  have hQ_V' : 0 ≤ sieveV (gProd g) Q := by
    rw [sieveV_gProd_eq hQ_pr]; exact hQ_V
  have hCond' : AllLevelsMertensCond (gProd g) P' (1 + ε) :=
    allLevelsMertensCond_gProd hP'_pr hCond
  have hTerm : ∀ k, P'.card ≤ k → T_sum (gProd g) (2 * k + 1) D P' = 0 := fun k hk =>
    T_sum_eq_zero_of_card_lt (by omega)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hu : ∀ k ∈ Finset.range P'.card,
      1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ u_bjs (2 * k + 1) D z := by
    intro k _
    refine ⟨le_rfl, ?_⟩
    simp only [u_bjs, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    exact (Real.one_lt_rpow (lt_of_lt_of_le hz hDz) (by positivity)).le
  have hfin := finite_fHat_upper_bound hdisj a (gProd g) hz hDz ha hQ_V' hP' hg_prod
    (fun n _ => hdvd_of_prime hprime n) (gProd_mul_cond hdisj hprime g)
    P'.card hTerm (fun _ => 1 + ε) (fun _ => 1)
    (fun _ _ => hK1) hu (fun _ _ => hCond'.to_from 1)
  have hs_ge1 : 1 ≤ s :=
    (one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (by linarith) hDz)
  have hf_sum : ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s ≤ ∑' k : ℕ, fHat (2 * k + 1) s :=
    (fHat_odd_summable hs_ge1).sum_le_tsum _ (fun k _ => fHat_nonneg _ _)
  have hE_sum : ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s ≤
      ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
    calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s
        ≤ ∑ k ∈ Finset.range P'.card, ε * tauBJS c_seq ε (2 * k + 1) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * k + 1) s (by omega) hs_ge1
      _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1)) * Real.exp 2 * h_bjs s := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
          have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1) ≤ C1_bjs c_seq ε :=
            (tauBJS_odd_summable hε0 hε hc).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le (fun m hm => (hc.1 m hm).1.le) _)
          have hh_nn : 0 ≤ h_bjs s := h_bjs_nonneg s
          have hexp_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) hexp_nn) hh_nn
  have hV_eq : sieveV (gProd g) (Q ∪ P') = eulerProd g (Q ∪ P') :=
    sieveV_gProd_eq hQP'_pr g
  have hV_nn : 0 ≤ eulerProd g (Q ∪ P') := by
    rw [eulerProd_union_disjoint g Q P' hdisj]
    exact mul_nonneg hQ_V (Finset.prod_nonneg fun p hp => by linarith [(hg p hp).2])
  have hmass_nn : 0 ≤ sieveMass I a := Finset.sum_nonneg ha
  have hmain_le : sieveV (gProd g) (Q ∪ P') * sieveMass I a *
        ((1 + ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s) +
          ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s) ≤
      ((1 + ∑' k : ℕ, fHat (2 * k + 1) s) + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) *
        sieveMass I a * eulerProd g (Q ∪ P') := by
    rw [hV_eq]
    have h1 : (1 + ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s) +
          ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s ≤
        (1 + ∑' k : ℕ, fHat (2 * k + 1) s) + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV_nn hmass_nn)
    linarith
  linarith

/-- **All-Levels BJS Explicit Linear Sieve Lower Bound (in terms of `fHat` series, unconditional)**:
For `D ≥ z^2`, `z > 1`, `0 < ε ≤ 1 / 74`, `ValidDecaySeq c_seq`, and `AllLevelsMertensCond g P' (1 + ε)`,
`sieveCount I a (Q ∪ P') ≥ (1 - ∑' k, fHat (2(k+1)) s - ε * C2_bjs c_seq ε * e^2 * h_bjs s) * sieveMass I a * eulerProd g (Q ∪ P') - riRemMinus I a (gProd g) Q P' D`. -/
theorem bjs_linear_sieve_lower_fHat {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ} {c_seq : ℕ → ℝ}
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    ((1 - ∑' k : ℕ, fHat (2 * (k + 1)) s) - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') -
        riRemMinus I a (gProd g) Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  intro s
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hprime p (Finset.mem_union_right Q hp)
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq => hprime q (Finset.mem_union_left P' hq)
  have hQP'_pr : ∀ p ∈ Q ∪ P', p.Prime := hprime
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hP'_pr p hp).two_le, hP'_lt p hp⟩
  have hg_prod : ∀ p ∈ P', 0 ≤ gProd g p ∧ gProd g p ≤ 1 := fun p hp => by
    rw [gProd_eq_self_of_prime g (hP'_pr p hp)]
    exact hg p hp
  have hQ_V' : 0 ≤ sieveV (gProd g) Q := by
    rw [sieveV_gProd_eq hQ_pr]; exact hQ_V
  have hCond' : AllLevelsMertensCond (gProd g) P' (1 + ε) :=
    allLevelsMertensCond_gProd hP'_pr hCond
  have hTerm : ∀ k, P'.card < k → T_sum (gProd g) (2 * k) D P' = 0 := fun k hk =>
    T_sum_eq_zero_of_card_lt (by omega)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hu : ∀ k ∈ Finset.Icc 1 P'.card,
      1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ u_bjs (2 * k) D z := by
    intro k _
    refine ⟨le_rfl, ?_⟩
    simp only [u_bjs, show (2 * k) % 2 = 0 by omega, ↓reduceIte]
    have hDz1 : 1 < D / z := (one_lt_div (by linarith)).mpr (by nlinarith)
    exact (Real.one_lt_rpow hDz1 (by positivity)).le
  have hfin := finite_fHat_lower_bound hdisj a (gProd g) hz hDz ha hQ_V' hP' hg_prod
    (fun n _ => hdvd_of_prime hprime n) (gProd_mul_cond hdisj hprime g)
    P'.card hTerm (fun _ => 1 + ε) (fun _ => 1)
    (fun _ _ => hK1) hu (fun _ _ => hCond'.to_from 1)
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D / Real.log z from rfl, le_div_iff₀ (Real.log_pos hz)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hIcc_eq : ∀ φ : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 P'.card, φ (2 * k) = ∑ k ∈ Finset.range P'.card, φ (2 * (k + 1)) := by
    intro φ
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  have hf_sum : ∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s ≤ ∑' k : ℕ, fHat (2 * (k + 1)) s := by
    rw [hIcc_eq (fun m => fHat m s)]
    exact (fHat_even_summable hs_ge1).sum_le_tsum _ (fun k _ => fHat_nonneg _ _)
  have hE_sum : ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s ≤
      ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
    rw [hIcc_eq (fun m => E_bjs (1 + ε) m s)]
    calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s
        ≤ ∑ k ∈ Finset.range P'.card, ε * tauBJS c_seq ε (2 * (k + 1)) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * (k + 1)) s (by omega) hs_ge1
      _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1))) * Real.exp 2 * h_bjs s := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
          have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1)) ≤ C2_bjs c_seq ε :=
            (tauBJS_even_summable hε0 hε hc).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le (fun m hm => (hc.1 m hm).1.le) _)
          have hh_nn : 0 ≤ h_bjs s := h_bjs_nonneg s
          have hexp_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hε0.le) hexp_nn) hh_nn
  have hV_eq : sieveV (gProd g) (Q ∪ P') = eulerProd g (Q ∪ P') :=
    sieveV_gProd_eq hQP'_pr g
  have hV_nn : 0 ≤ eulerProd g (Q ∪ P') := by
    rw [eulerProd_union_disjoint g Q P' hdisj]
    exact mul_nonneg hQ_V (Finset.prod_nonneg fun p hp => by linarith [(hg p hp).2])
  have hmass_nn : 0 ≤ sieveMass I a := Finset.sum_nonneg ha
  have hmain_le : ((1 - ∑' k : ℕ, fHat (2 * (k + 1)) s) - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) *
        sieveMass I a * eulerProd g (Q ∪ P') ≤
      sieveV (gProd g) (Q ∪ P') * sieveMass I a *
        ((1 - ∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s) -
          ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s) := by
    rw [hV_eq]
    have h1 : (1 - ∑' k : ℕ, fHat (2 * (k + 1)) s) - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s ≤
        (1 - ∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s) -
          ∑ k ∈ Finset.Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV_nn hmass_nn)
    linarith
  linarith

/-- **Full Corrected All-Levels BJS Explicit Linear Sieve Upper Bound (BJS v6 Theorem 6)**:
Bridges `bjs_linear_sieve_upper_fHat` with `buchstabF cBuchstab s` given the Buchstab series
`HasSum (fun k => fHat (2 * k + 1) s) (buchstabF cBuchstab s - 1)`. -/
theorem bjs_linear_sieve_upper {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ} {c_seq : ℕ → ℝ}
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε))
    (hF_sum : HasSum (fun k : ℕ => fHat (2 * k + 1) (Real.log D / Real.log z))
      (buchstabF cBuchstab (Real.log D / Real.log z) - 1)) :
    let s := Real.log D / Real.log z
    sieveCount I a (Q ∪ P') ≤
      (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') +
        riRemPlus I a (gProd g) Q P' D := by
  intro s
  have hbase := bjs_linear_sieve_upper_fHat hdisj a g hz hDz hε0 hε hc ha hprime hQ_V hP'_lt hg hCond
  have hF_eq : 1 + ∑' k : ℕ, fHat (2 * k + 1) s = buchstabF cBuchstab s := by
    rw [hF_sum.tsum_eq]; ring
  dsimp only at hbase
  rwa [hF_eq] at hbase

/-- **Full Corrected All-Levels BJS Explicit Linear Sieve Lower Bound (BJS v6 Theorem 6)**:
Bridges `bjs_linear_sieve_lower_fHat` with `buchstabf cBuchstab s` given the Buchstab series
`HasSum (fun k => fHat (2 * (k + 1)) s) (1 - buchstabf cBuchstab s)`. -/
theorem bjs_linear_sieve_lower {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ} {c_seq : ℕ → ℝ}
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε))
    (hf_sum : HasSum (fun k : ℕ => fHat (2 * (k + 1)) (Real.log D / Real.log z))
      (1 - buchstabf cBuchstab (Real.log D / Real.log z))) :
    let s := Real.log D / Real.log z
    (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') -
        riRemMinus I a (gProd g) Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  intro s
  have hbase := bjs_linear_sieve_lower_fHat hdisj a g hz hDz hε0 hε hc ha hprime hQ_V hP'_lt hg hCond
  have hf_eq : 1 - ∑' k : ℕ, fHat (2 * (k + 1)) s = buchstabf cBuchstab s := by
    rw [hf_sum.tsum_eq]; ring
  dsimp only at hbase
  rwa [hf_eq] at hbase

end Theorem6

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Buchstab Series Identities for `F(s)` and `f(s)` (`DelayDiffEqIdentity`)

Defines `BuchstabSeriesPremise`, the outer analytic premise asserting the infinite series
representations of the Buchstab upper and lower functions `buchstabF cBuchstab s` (`F(s)`) and
`buchstabf cBuchstab s` (`f(s)`) in terms of the Jurkat–Richert iterated error integrals
`BuchstabSwitching.fHat n s`:

- `F(s) = 1 + ∑_{k = 0}^∞ fHat (2k + 1) s` for `s ≥ 1`
- `f(s) = 1 - ∑_{k = 0}^∞ fHat (2(k + 1)) s` for `s ≥ 2`

Literature references:
- M. B. Nathanson, *Additive Number Theory: The Classical Bases*, Graduate Texts in Mathematics
  164, Springer, 1996, Chapter 9, Theorem 9.4.
- M. Bordignon, D. R. Johnston, V. Starichkova, *An explicit version of Chen's theorem and the
  linear sieve*, Int. J. Number Theory 21 (2025), no. 10, 2497–2572 (`arXiv:2207.09452v6`), §2.1,
  formulas `bigFdeffn` and `lilFdeffn` (noting that the printed `n odd` in `lilFdeffn` line 461
  of `arXiv:2207.09452v6` is a TeX typo for `n even`, as used in Proposition 13 `theo:G`).

Also provides finite-truncation corollaries bridging `BuchstabSeriesPremise` directly to the
hypotheses of `LinearSieveInduction.finite_buchstab_lower_bound` and
`LinearSieveInduction.finite_buchstab_upper_bound`.
-/

namespace BuchstabSwitching.External

/-- External analytic premise for the Buchstab delay-differential series identities
(Nathanson Ch. 9 Theorem 9.4; Bordignon–Johnston–Starichkova `arXiv:2207.09452v6` §2.1,
`bigFdeffn` and `lilFdeffn`):
- For `1 ≤ s`, `∑_{k=0}^∞ fHat (2 * k + 1) s = buchstabF cBuchstab s - 1`;
- For `2 ≤ s`, `∑_{k=0}^∞ fHat (2 * (k + 1)) s = 1 - buchstabf cBuchstab s`. -/
def BuchstabSeriesPremise : Prop :=
  (∀ s : ℝ, 1 ≤ s →
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * k + 1) s)
      (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s - 1)) ∧
  (∀ s : ℝ, 2 ≤ s →
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * (k + 1)) s)
      (1 - BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s))

/-- Odd-index `HasSum` identity for `buchstabF cBuchstab s - 1` when `1 ≤ s`. -/
theorem BuchstabSeriesPremise.hasSum_odd (h : BuchstabSeriesPremise) {s : ℝ} (hs : 1 ≤ s) :
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * k + 1) s)
      (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s - 1) :=
  h.1 s hs

/-- Even-index `HasSum` identity for `1 - buchstabf cBuchstab s` when `2 ≤ s`. -/
theorem BuchstabSeriesPremise.hasSum_even (h : BuchstabSeriesPremise) {s : ℝ} (hs : 2 ≤ s) :
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * (k + 1)) s)
      (1 - BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s) :=
  h.2 s hs

/-- Finite-truncation lower bridge: for `2 ≤ s` and any `K_even : ℕ`,
`buchstabf cBuchstab s ≤ 1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s`. -/
theorem BuchstabSeriesPremise.buchstabf_le_one_sub_sum (h : BuchstabSeriesPremise)
    {s : ℝ} (hs : 2 ≤ s) (K_even : ℕ) :
    BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s ≤
      1 - ∑ k ∈ Finset.Icc 1 K_even, BuchstabSwitching.fHat (2 * k) s :=
  BuchstabSwitching.buchstabf_le_one_sub_sum_fHat_of_hasSum (h.hasSum_even hs)

/-- Finite-truncation upper bridge: for `1 ≤ s` and any `K_odd : ℕ`,
`1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s ≤ buchstabF cBuchstab s`. -/
theorem BuchstabSeriesPremise.one_add_sum_le_buchstabF (h : BuchstabSeriesPremise)
    {s : ℝ} (hs : 1 ≤ s) (K_odd : ℕ) :
    1 + ∑ k ∈ Finset.range K_odd, BuchstabSwitching.fHat (2 * k + 1) s ≤
      BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s :=
  BuchstabSwitching.one_add_sum_fHat_le_buchstabF_of_hasSum (h.hasSum_odd hs)

end BuchstabSwitching.External
end SphMS

namespace SphMS
/-!
# Exponential Integral `expIntE` and Euler–Mascheroni Asymptotic

Formalizes the exponential integral kernel `expIntKernel u = (1 - exp (-u)) / u`,
`expIntE t = ∫_0^t expIntKernel u du`, and the asymptotic limit
`tendsto_expIntE_sub_log : expIntE T - log T → γ` via integration by parts from
`Real.eulerMascheroniConstant_eq_neg_integral_log`.
-/

namespace BuchstabSwitching.External

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

noncomputable section

section ExpInt

/-- Continuous kernel `(1 - exp(-u)) / u` extended by `1` at `u = 0`. -/
def expIntKernel (u : ℝ) : ℝ :=
  if u = 0 then 1 else (1 - Real.exp (-u)) / u

/-- Exponential integral `E(t) = ∫_0^t (1 - e^{-u}) / u du`. -/
def expIntE (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, expIntKernel u

lemma expIntKernel_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    expIntKernel u = (1 - Real.exp (-u)) / u := by
  simp [expIntKernel, hu]

lemma expIntKernel_zero : expIntKernel 0 = 1 := by
  simp [expIntKernel]

lemma continuous_expIntKernel : Continuous expIntKernel := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).neg).exp.const_sub 1
      simpa using h1
    have hlim : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
      have hsl := hderiv.tendsto_slope_zero
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [div_eq_inv_mul]
    have hlim' : Tendsto expIntKernel (𝓝[≠] 0) (𝓝 (expIntKernel 0)) := by
      rw [expIntKernel_zero]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (expIntKernel_of_ne_zero hx).symm
    exact continuousAt_iff_punctured_nhds.mpr hlim'
  · have hcont : ContinuousAt (fun x : ℝ => (1 - Real.exp (-x)) / x) u :=
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt).div
        continuousAt_id hu
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hu] with x hx
    exact (expIntKernel_of_ne_zero hx).symm

lemma expIntKernel_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ expIntKernel u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [expIntKernel]
  · rw [expIntKernel_of_ne_zero hpos.ne']
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (by linarith) hpos.le

lemma expIntKernel_le_one {u : ℝ} (hu : 0 ≤ u) : expIntKernel u ≤ 1 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [expIntKernel]
  · rw [expIntKernel_of_ne_zero hpos.ne', div_le_one hpos]
    have := Real.add_one_le_exp (-u)
    linarith

lemma expIntE_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expIntE t :=
  intervalIntegral.integral_nonneg ht fun _ hu => expIntKernel_nonneg hu.1

lemma expIntE_le {t : ℝ} (ht : 0 ≤ t) : expIntE t ≤ t := by
  have hint : IntervalIntegrable expIntKernel volume 0 t :=
    continuous_expIntKernel.intervalIntegrable 0 t
  calc expIntE t = ∫ u in (0 : ℝ)..t, expIntKernel u := rfl
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun _ hu =>
        expIntKernel_le_one hu.1
    _ = t := by simp

lemma hasDerivAt_expIntE (t : ℝ) : HasDerivAt expIntE (expIntKernel t) t := by
  have hi : IntervalIntegrable expIntKernel volume 0 t :=
    continuous_expIntKernel.intervalIntegrable 0 t
  exact intervalIntegral.integral_hasDerivAt_right hi
    continuous_expIntKernel.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_expIntKernel.continuousAt

lemma continuous_expIntE : Continuous expIntE :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_expIntE t).continuousAt

lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => 2 * (Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1))) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  refine (h1.add h2).mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono fun _ hx => ne_of_gt hx).aestronglyMeasurable
      measurableSet_Ioi).mul (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    by_cases ht1 : t ≤ 1
    · have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
      have hsub : |Real.log t| = 2 * Real.log (t ^ (-(1 / 2 : ℝ))) := by
        rw [abs_of_nonpos hlog_neg, Real.log_rpow ht0]
        ring
      have hlog_le : Real.log (t ^ (-(1 / 2 : ℝ))) ≤ t ^ (-(1 / 2 : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-(1 / 2 : ℝ)))
        linarith
      have hpow_eq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      have hnn : 0 ≤ Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by positivity
      have hexp_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
      rw [hpow_eq]
      calc |Real.log t| * Real.exp (-t)
          = (2 * Real.log (t ^ (-(1 / 2 : ℝ)))) * Real.exp (-t) := by rw [hsub]
        _ ≤ (2 * t ^ (-(1 / 2 : ℝ))) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith) hexp_pos
        _ = 2 * (Real.exp (-t) * t ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 2 * (Real.exp (-t) * t ^ (-(1 / 2 : ℝ))) + Real.exp (-t) * t ^ ((2 : ℝ) - 1) :=
            le_add_of_nonneg_right hnn
    · have ht1' : 1 ≤ t := le_of_not_ge ht1
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1'
      have hlog_le : |Real.log t| ≤ t ^ ((2 : ℝ) - 1) := by
        rw [abs_of_nonneg hlog_nn, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        linarith [Real.log_le_sub_one_of_pos ht0]
      have hnn : 0 ≤ 2 * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) := by positivity
      have hexp_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
      calc |Real.log t| * Real.exp (-t)
          ≤ t ^ ((2 : ℝ) - 1) * Real.exp (-t) := mul_le_mul_of_nonneg_right hlog_le hexp_pos
        _ = Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by ring
        _ ≤ 2 * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) + Real.exp (-t) * t ^ ((2 : ℝ) - 1) :=
            le_add_of_nonneg_left hnn

private lemma expIntE_one_eq :
    expIntE 1 = - ∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u) := by
  have hIoc_int : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioc 0 1) :=
    integrableOn_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self
  have hIBP : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ u in ε..1, expIntKernel u =
        -(Real.log ε * (1 - Real.exp (-ε))) - ∫ u in ε..1, Real.log u * Real.exp (-u) := by
    intro ε hε0 hε1
    have hderiv : ∀ u ∈ uIcc ε 1,
        HasDerivAt (fun x => Real.log x * (1 - Real.exp (-x)))
          (expIntKernel u + Real.log u * Real.exp (-u)) u := by
      intro u hu
      rw [uIcc_of_le hε1.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
      have hlog := Real.hasDerivAt_log hu0.ne'
      have hexp : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
        simpa using ((hasDerivAt_id u).neg.exp).const_sub 1
      have hmul := hlog.mul hexp
      convert hmul using 1
      rw [expIntKernel_of_ne_zero hu0.ne']
      field_simp [hu0.ne']
    have hint1 : IntervalIntegrable expIntKernel volume ε 1 :=
      continuous_expIntKernel.intervalIntegrable ε 1
    have hint2 : IntervalIntegrable (fun u => Real.log u * Real.exp (-u)) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hε1.le]
      exact (Real.continuousOn_log.mono fun u hu => by show u ≠ 0; linarith [hu.1]).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hFTC
    simp only [Real.log_one, zero_mul, zero_sub] at hFTC
    linarith
  have hL : Tendsto (fun ε : ℝ => ∫ u in ε..1, expIntKernel u) (𝓝[>] 0) (𝓝 (expIntE 1)) := by
    have hcont : Continuous (fun ε : ℝ => ∫ u in ε..1, expIntKernel u) := by
      have : (fun ε : ℝ => ∫ u in ε..1, expIntKernel u) =
          fun ε => expIntE 1 - expIntE ε := by
        ext ε
        have h1 := continuous_expIntKernel.intervalIntegrable (μ := volume) 0 ε
        have h2 := continuous_expIntKernel.intervalIntegrable (μ := volume) ε 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
        unfold expIntE
        linarith
      rw [this]
      exact continuous_const.sub continuous_expIntE
    have h0 : (∫ u in (0 : ℝ)..1, expIntKernel u) = expIntE 1 := rfl
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun ε : ℝ => -(Real.log ε * (1 - Real.exp (-ε)))) (𝓝[>] 0) (𝓝 0) := by
    have hmul_log : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) * Real.log 0 = 0 := by simp
      have hc : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 0) := by
        simpa [h0] using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    have hquot : Tendsto (fun ε : ℝ => (1 - Real.exp (-ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
      have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
      have hsl := hderiv.tendsto_slope_zero
      refine (hsl.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [div_eq_inv_mul]
    have hprod := (hmul_log.mul hquot).neg
    simp only [mul_one, neg_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  have hI : Tendsto (fun ε : ℝ => ∫ u in ε..1, Real.log u * Real.exp (-u))
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u))) := by
    have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ u in ε..1, Real.log u * Real.exp (-u) =
          ∫ u in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioi ε)
            (fun u => Real.log u * Real.exp (-u)) u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      rw [intervalIntegral.integral_of_le hε.2.le]
      symm
      rw [setIntegral_indicator measurableSet_Ioi, Set.Ioc_inter_Ioi, max_eq_right hε.1.le]
    rw [tendsto_congr' hrew]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖Real.log u * Real.exp (-u)‖) ?_ ?_ hIoc_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (hIoc_int.aestronglyMeasurable.indicator measurableSet_Ioi)
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards with u
      exact norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ∈ Set.Ioi ε := by
        filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
        exact hε.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with ε hε
      simp [Set.indicator_of_mem hε]
  have hR := hB.sub hI
  simp only [zero_sub] at hR
  have hR' : Tendsto (fun ε : ℝ => ∫ u in ε..1, expIntKernel u)
      (𝓝[>] 0) (𝓝 (- ∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u))) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact (hIBP ε hε.1 hε.2).symm
  exact tendsto_nhds_unique hL hR'

theorem tendsto_expIntE_sub_log :
    Tendsto (fun T : ℝ => expIntE T - Real.log T) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hIoi1 : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 1) :=
    integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi zero_le_one)
  have hEq : ∀ T : ℝ, 1 ≤ T →
      expIntE T - Real.log T =
        expIntE 1 - Real.log T * Real.exp (-T) - ∫ u in (1 : ℝ)..T, Real.log u * Real.exp (-u) := by
    intro T hT
    have hsplit : expIntE T = expIntE 1 + ∫ u in (1 : ℝ)..T, expIntKernel u := by
      have h1 := continuous_expIntKernel.intervalIntegrable (μ := volume) 0 1
      have h2 := continuous_expIntKernel.intervalIntegrable (μ := volume) 1 T
      unfold expIntE
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hker : ∫ u in (1 : ℝ)..T, expIntKernel u =
        Real.log T - ∫ u in (1 : ℝ)..T, Real.exp (-u) / u := by
      have hcongr : EqOn expIntKernel (fun u => 1 / u - Real.exp (-u) / u) (uIcc 1 T) := by
        intro u hu
        rw [uIcc_of_le hT] at hu
        rw [expIntKernel_of_ne_zero (by linarith [hu.1])]
        ring
      have hi1 : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT]
        exact continuousOn_const.div continuousOn_id fun u hu => by linarith [hu.1]
      have hi2 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume 1 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT]
        exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          fun u hu => by linarith [hu.1]
      have hlogT : ∫ u in (1 : ℝ)..T, (1 / u : ℝ) = Real.log T := by
        have hd : ∀ u ∈ uIcc 1 T, HasDerivAt Real.log (1 / u) u := fun u hu => by
          rw [uIcc_of_le hT] at hu
          simpa [one_div] using Real.hasDerivAt_log (by linarith [hu.1])
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2, hlogT]
    have hIBP : ∫ u in (1 : ℝ)..T, Real.exp (-u) / u =
        Real.log T * Real.exp (-T) + ∫ u in (1 : ℝ)..T, Real.log u * Real.exp (-u) := by
      have hderiv : ∀ u ∈ uIcc 1 T,
          HasDerivAt (fun x => Real.log x * Real.exp (-x))
            (Real.exp (-u) / u - Real.log u * Real.exp (-u)) u := by
        intro u hu
        rw [uIcc_of_le hT] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        have hlog := Real.hasDerivAt_log hu0.ne'
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_id u).neg.exp
        convert hlog.mul hexp using 1
        field_simp [hu0.ne']
        ring
      have hi1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume 1 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT]
        exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          fun u hu => by linarith [hu.1]
      have hi2 : IntervalIntegrable (fun u : ℝ => Real.log u * Real.exp (-u)) volume 1 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT]
        exact (Real.continuousOn_log.mono fun u hu => by show u ≠ 0; linarith [hu.1]).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2] at hFTC
      simp only [Real.log_one, zero_mul, sub_zero] at hFTC
      linarith
    linarith
  have h_prod_zero : Tendsto (fun T : ℝ => Real.log T * Real.exp (-T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => T * Real.exp (-T)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact mul_nonneg (Real.log_nonneg hT) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hlog : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]
      exact mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
  have h_tail : Tendsto (fun T : ℝ => ∫ u in (1 : ℝ)..T, Real.log u * Real.exp (-u))
      atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hIoi1 tendsto_id
  have h_lim : Tendsto (fun T : ℝ =>
      expIntE 1 - Real.log T * Real.exp (-T) - ∫ u in (1 : ℝ)..T, Real.log u * Real.exp (-u))
      atTop (𝓝 (expIntE 1 - 0 - ∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u))) :=
    (tendsto_const_nhds.sub h_prod_zero).sub h_tail
  have h_val : expIntE 1 - 0 - ∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u) =
      Real.eulerMascheroniConstant := by
    rw [expIntE_one_eq, Real.eulerMascheroniConstant_eq_neg_integral_log]
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    have hadd := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self) hIoi1
    rw [hunion] at hadd
    linarith
  rw [h_val] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (hEq T hT).symm

end ExpInt

end

end BuchstabSwitching.External
end SphMS

namespace SphMS
/-!
# Jurkat–Richert Series `F_ser` and `f_ser` Convergence Bounds

Defines the Jurkat–Richert upper and lower Buchstab series `F_ser` and `f_ser`, proves uniform
geometric convergence via `fHat_le_bjs_universal`, continuity on `[1, ∞)`, and asymptotic decay
`s^2 * (F_ser s - f_ser s) → 0`, `F_ser s → 1`, `f_ser s → 1`.
-/

namespace BuchstabSwitching.External

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

noncomputable section

section SeriesBounds

/-- Upper Buchstab series `F_ser s = 1 + ∑_{k=0}^∞ fHat (2k + 1) s`. -/
def F_ser (s : ℝ) : ℝ :=
  1 + ∑' k : ℕ, fHat (2 * k + 1) s

/-- Lower Buchstab series `f_ser s = 1 - ∑_{k=0}^∞ fHat (2(k + 1)) s`. -/
def f_ser (s : ℝ) : ℝ :=
  1 - ∑' k : ℕ, fHat (2 * (k + 1)) s

/-- Geometric ratio `(9607 / 10000)^2 < 1` governing two-step decay of `fHat`. -/
def qBJS : ℝ := (9607 / 10000 : ℝ) ^ 2

lemma qBJS_nonneg : 0 ≤ qBJS := by unfold qBJS; positivity

lemma qBJS_lt_one : qBJS < 1 := by unfold qBJS; norm_num

lemma summable_qBJS : Summable (fun k : ℕ => qBJS ^ k) :=
  summable_geometric_of_lt_one qBJS_nonneg qBJS_lt_one

lemma fHat_odd_le_bjs (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    fHat (2 * k + 1) s ≤ 2 * Real.exp 2 * qBJS ^ k * h_bjs s := by
  have h := fHat_le_bjs_universal (2 * k + 1) s (by omega) hs
  have hpow : (9607 / 10000 : ℝ) ^ (2 * k + 1 - 1) = qBJS ^ k := by
    rw [Nat.add_sub_cancel]
    unfold qBJS
    rw [pow_mul]
  rwa [hpow] at h

lemma fHat_even_le_bjs (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    fHat (2 * (k + 1)) s ≤ 2 * Real.exp 2 * qBJS ^ k * h_bjs s := by
  have h := fHat_le_bjs_universal (2 * (k + 1)) s (by omega) hs
  have hle : (9607 / 10000 : ℝ) ^ (2 * (k + 1) - 1) ≤ qBJS ^ k := by
    have hpow : (9607 / 10000 : ℝ) ^ (2 * k + 1) = (9607 / 10000 : ℝ) * qBJS ^ k := by
      unfold qBJS
      rw [pow_succ', pow_mul]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hpow]
    nlinarith [pow_nonneg qBJS_nonneg k]
  calc fHat (2 * (k + 1)) s
      ≤ 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (2 * (k + 1) - 1) * h_bjs s := h
    _ ≤ 2 * Real.exp 2 * qBJS ^ k * h_bjs s := by
      gcongr
      exact h_bjs_nonneg s

lemma h_bjs_le_exp_neg_two (s : ℝ) : h_bjs s ≤ Real.exp (-2) := by
  by_cases hs : s ≤ 2
  · rw [h_bjs_of_le_two hs]
  · have := h_bjs_antitone (le_of_not_ge hs)
    rwa [h_bjs_of_le_two (le_refl 2)] at this

private lemma bjs_geom_norm_le {x s : ℝ} {k : ℕ} (hx0 : 0 ≤ x)
    (hx : x ≤ 2 * Real.exp 2 * qBJS ^ k * h_bjs s) : ‖x‖ ≤ 2 * qBJS ^ k := by
  rw [Real.norm_of_nonneg hx0]
  have h2 := h_bjs_le_exp_neg_two s
  have h3 : 2 * Real.exp 2 * qBJS ^ k * h_bjs s ≤ 2 * Real.exp 2 * qBJS ^ k * Real.exp (-2) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (pow_nonneg qBJS_nonneg k))
  have h4 : 2 * Real.exp 2 * qBJS ^ k * Real.exp (-2) = 2 * qBJS ^ k := by
    calc 2 * Real.exp 2 * qBJS ^ k * Real.exp (-2)
        = 2 * qBJS ^ k * (Real.exp 2 * Real.exp (-2)) := by ring
      _ = 2 * qBJS ^ k := by rw [← Real.exp_add]; norm_num
  exact hx.trans (h3.trans_eq h4)

lemma fHat_odd_norm_le (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ‖fHat (2 * k + 1) s‖ ≤ 2 * qBJS ^ k :=
  bjs_geom_norm_le (fHat_nonneg _ _) (fHat_odd_le_bjs k hs)

lemma fHat_even_norm_le (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ‖fHat (2 * (k + 1)) s‖ ≤ 2 * qBJS ^ k :=
  bjs_geom_norm_le (fHat_nonneg _ _) (fHat_even_le_bjs k hs)

lemma summable_fHat_odd {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun k : ℕ => fHat (2 * k + 1) s) :=
  Summable.of_norm_bounded (summable_qBJS.mul_left 2) fun k => fHat_odd_norm_le k hs

lemma summable_fHat_even {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun k : ℕ => fHat (2 * (k + 1)) s) :=
  Summable.of_norm_bounded (summable_qBJS.mul_left 2) fun k => fHat_even_norm_le k hs

lemma F_ser_continuousOn : ContinuousOn F_ser (Set.Ici 1) := by
  refine continuousOn_const.add ?_
  refine continuousOn_tsum (u := fun k : ℕ => 2 * qBJS ^ k) ?_ (summable_qBJS.mul_left 2) ?_
  · intro k
    exact fHat_continuousOn (2 * k + 1) (by omega)
  · intro k s hs
    exact fHat_odd_norm_le k (Set.mem_Ici.mp hs)

lemma f_ser_continuousOn : ContinuousOn f_ser (Set.Ici 1) := by
  refine continuousOn_const.sub ?_
  refine continuousOn_tsum (u := fun k : ℕ => 2 * qBJS ^ k) ?_ (summable_qBJS.mul_left 2) ?_
  · intro k
    exact fHat_continuousOn (2 * (k + 1)) (by omega)
  · intro k s hs
    exact fHat_even_norm_le k (Set.mem_Ici.mp hs)

private lemma tsum_bjs_bounds {a : ℕ → ℝ} {s : ℝ} (hsum : Summable a)
    (hnn : ∀ k, 0 ≤ a k) (hle : ∀ k, a k ≤ 2 * Real.exp 2 * qBJS ^ k * h_bjs s) :
    0 ≤ ∑' k : ℕ, a k ∧ ∑' k : ℕ, a k ≤ (2 * Real.exp 2 / (1 - qBJS)) * h_bjs s := by
  have h0 : 0 ≤ ∑' k : ℕ, a k := tsum_nonneg hnn
  have h1 : ∑' k : ℕ, a k ≤ ∑' k : ℕ, (2 * Real.exp 2 * h_bjs s) * qBJS ^ k := by
    refine hsum.tsum_le_tsum (fun k => ?_) (summable_qBJS.mul_left _)
    linarith [hle k]
  rw [tsum_mul_left, tsum_geometric_of_lt_one qBJS_nonneg qBJS_lt_one] at h1
  exact ⟨h0, by linarith [show (2 * Real.exp 2 * h_bjs s) * (1 - qBJS)⁻¹ =
    (2 * Real.exp 2 / (1 - qBJS)) * h_bjs s by ring]⟩

lemma F_ser_sub_one_bounds {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ F_ser s - 1 ∧ F_ser s - 1 ≤ (2 * Real.exp 2 / (1 - qBJS)) * h_bjs s := by
  simpa [F_ser] using tsum_bjs_bounds (summable_fHat_odd hs)
    (fun k => fHat_nonneg (2 * k + 1) s) (fun k => fHat_odd_le_bjs k hs)

lemma one_sub_f_ser_bounds {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ 1 - f_ser s ∧ 1 - f_ser s ≤ (2 * Real.exp 2 / (1 - qBJS)) * h_bjs s := by
  simpa [f_ser] using tsum_bjs_bounds (summable_fHat_even hs)
    (fun k => fHat_nonneg (2 * (k + 1)) s) (fun k => fHat_even_le_bjs k hs)

lemma tendsto_sq_mul_h_bjs_atTop :
    Tendsto (fun s : ℝ => s ^ 2 * h_bjs s) atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => 3 * (s * Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 3
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
  rw [h_bjs_of_three_le hs]
  have hs0 : s ≠ 0 := by linarith
  field_simp

lemma tendsto_h_bjs_atTop : Tendsto h_bjs atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (s ^ 2 * h_bjs s) * (s ^ 2)⁻¹) atTop (𝓝 (0 * 0)) :=
    tendsto_sq_mul_h_bjs_atTop.mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  simp only [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs0 : s ≠ 0 := by linarith
  field_simp

lemma tendsto_sq_mul_F_ser_sub_f_ser :
    Tendsto (fun s : ℝ => s ^ 2 * (F_ser s - f_ser s)) atTop (𝓝 0) := by
  set C₀ : ℝ := 2 * (2 * Real.exp 2 / (1 - qBJS))
  have hC₀ : Tendsto (fun s : ℝ => C₀ * (s ^ 2 * h_bjs s)) atTop (𝓝 0) := by
    simpa using tendsto_sq_mul_h_bjs_atTop.const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC₀ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hF := (F_ser_sub_one_bounds hs).1
    have hf := (one_sub_f_ser_bounds hs).1
    exact mul_nonneg (sq_nonneg s) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hF := (F_ser_sub_one_bounds hs).2
    have hf := (one_sub_f_ser_bounds hs).2
    have hsum : F_ser s - f_ser s ≤ C₀ * h_bjs s := by
      dsimp [C₀]; linarith
    calc s ^ 2 * (F_ser s - f_ser s)
        ≤ s ^ 2 * (C₀ * h_bjs s) := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
      _ = C₀ * (s ^ 2 * h_bjs s) := by ring

lemma tendsto_F_ser_atTop : Tendsto F_ser atTop (𝓝 1) := by
  have h_h : Tendsto (fun s : ℝ => (2 * Real.exp 2 / (1 - qBJS)) * h_bjs s) atTop (𝓝 0) := by
    simpa using tendsto_h_bjs_atTop.const_mul (2 * Real.exp 2 / (1 - qBJS))
  have hsub : Tendsto (fun s : ℝ => F_ser s - 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_h
      (eventually_ge_atTop (1 : ℝ) |>.mono fun s hs => (F_ser_sub_one_bounds hs).1)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun s hs => (F_ser_sub_one_bounds hs).2)
  simpa using hsub.add_const 1

lemma tendsto_f_ser_atTop : Tendsto f_ser atTop (𝓝 1) := by
  have h_h : Tendsto (fun s : ℝ => (2 * Real.exp 2 / (1 - qBJS)) * h_bjs s) atTop (𝓝 0) := by
    simpa using tendsto_h_bjs_atTop.const_mul (2 * Real.exp 2 / (1 - qBJS))
  have hsub : Tendsto (fun s : ℝ => 1 - f_ser s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_h
      (eventually_ge_atTop (1 : ℝ) |>.mono fun s hs => (one_sub_f_ser_bounds hs).1)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun s hs => (one_sub_f_ser_bounds hs).2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub

end SeriesBounds

end

end BuchstabSwitching.External
end SphMS
