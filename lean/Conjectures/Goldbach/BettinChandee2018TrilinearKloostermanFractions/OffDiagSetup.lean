import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs

open Finset BigOperators

namespace BettinChandee

private lemma modEq_coprime_iff {a b n : ℕ} (h : a ≡ b [MOD n]) :
    Nat.Coprime a n ↔ Nat.Coprime b n := by
  simp only [Nat.Coprime, h.gcd_eq]

private lemma gcd_mul_left_of_coprime_nat {a b n : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [(Nat.coprime_zero_left b).mp hab]
    simp
  have hcp : Nat.Coprime (Nat.gcd a n) (Nat.gcd b n) :=
    (hab.coprime_dvd_left (Nat.gcd_dvd_left a n)).coprime_dvd_right (Nat.gcd_dvd_left b n)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (hcp.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  set d := Nat.gcd (a * b) n
  set g₁ := Nat.gcd d a
  have hdg1 : g₁ ∣ d := Nat.gcd_dvd_left d a
  have hg1a : g₁ ∣ a := Nat.gcd_dvd_right d a
  have hg1_an : g₁ ∣ Nat.gcd a n := Nat.dvd_gcd hg1a (hdg1.trans (Nat.gcd_dvd_right _ _))
  have hg0 : g₁ ≠ 0 := fun h => ha0 (Nat.eq_zero_of_gcd_eq_zero_right h)
  have hq_bn : d / g₁ ∣ Nat.gcd b n := by
    refine Nat.dvd_gcd ?_ ((Nat.div_dvd_of_dvd hdg1).trans (Nat.gcd_dvd_right _ _))
    have hcop_q : Nat.Coprime (d / g₁) (a / g₁) := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)
    have hdvd_mul : g₁ * (d / g₁) ∣ g₁ * ((a / g₁) * b) := by
      rw [Nat.mul_div_cancel' hdg1, ← mul_assoc, Nat.mul_div_cancel' hg1a]
      exact Nat.gcd_dvd_left (a * b) n
    have h1 : d / g₁ ∣ (a / g₁) * b := (mul_dvd_mul_iff_left hg0).mp hdvd_mul
    exact hcop_q.dvd_of_dvd_mul_left h1
  have hd_eq : d = g₁ * (d / g₁) := (Nat.mul_div_cancel' hdg1).symm
  rw [hd_eq]
  exact mul_dvd_mul hg1_an hq_bn

private lemma int_coprime_dvd_of_dvd_mul_left {m a : ℕ} {d : ℤ}
    (hcop : Nat.Coprime m a) (hdvd : (m : ℤ) ∣ (a : ℤ) * d) : (m : ℤ) ∣ d := by
  rw [Int.natCast_dvd] at hdvd ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma int_modEq_cancel_left {a m : ℕ} {x y : ℤ}
    (hcop : Nat.Coprime a m) (h : (a : ℤ) * x ≡ (a : ℤ) * y [ZMOD (m : ℤ)]) :
    x ≡ y [ZMOD (m : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have h1 : (m : ℤ) ∣ (a : ℤ) * (y - x) := by
    convert h using 1; ring
  exact int_coprime_dvd_of_dvd_mul_left hcop.symm h1

private lemma coprime_of_mul_eq_sub {X Y m : ℕ} {d : ℤ}
    (hcop : Nat.Coprime X Y) (heq : (m : ℤ) * d = (X : ℤ) - (Y : ℤ)) :
    Nat.Coprime m (X * Y) ∧ Nat.Coprime d.natAbs (X * Y) := by
  have haux : ∀ k : ℕ, (k : ℤ) ∣ (X : ℤ) - (Y : ℤ) → Nat.Coprime k (X * Y) := by
    intro k hk
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpk : p ∣ k := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpXY : p ∣ X * Y := hpg.trans (Nat.gcd_dvd_right _ _)
    have hpdiff : (p : ℤ) ∣ (X : ℤ) - (Y : ℤ) := (Int.natCast_dvd_natCast.mpr hpk).trans hk
    rcases hp.dvd_mul.mp hpXY with hpX | hpY
    · have hpY : (p : ℤ) ∣ (Y : ℤ) := by
        have h1 : (p : ℤ) ∣ (X : ℤ) := Int.natCast_dvd_natCast.mpr hpX
        have h2 : (Y : ℤ) = (X : ℤ) - ((X : ℤ) - (Y : ℤ)) := by ring
        rw [h2]; exact dvd_sub h1 hpdiff
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpX (Int.natCast_dvd_natCast.mp hpY))
    · have hpX : (p : ℤ) ∣ (X : ℤ) := by
        have h1 : (p : ℤ) ∣ (Y : ℤ) := Int.natCast_dvd_natCast.mpr hpY
        have h2 : (X : ℤ) = ((X : ℤ) - (Y : ℤ)) + (Y : ℤ) := by ring
        rw [h2]; exact dvd_add hpdiff h1
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpX) hpY)
  refine ⟨haux m ⟨d, heq.symm⟩, haux d.natAbs ?_⟩
  have hd : (d.natAbs : ℤ) ∣ d := Int.natAbs_dvd.mpr dvd_rfl
  exact hd.trans ⟨(m : ℤ), by linarith only [heq]⟩

private lemma gcd_amp_eq_of_dvd {ℓ p : ℕ} (hℓ : ℓ = 1 ∨ ℓ.Prime) (hp : p ∣ ℓ) :
    p = 1 ∨ p = ℓ := by
  rcases hℓ with rfl | hpr
  · exact Or.inl (Nat.eq_one_of_dvd_one hp)
  · exact (Nat.dvd_prime hpr).mp hp

lemma sumSb_eq_outer_inner (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hb : 1 ≤ b) (hM : 0 < M) (hN : 0 ≤ N)
    (hA : IsAmpSet L Lset) (hsupp : IsSquarefreeSupport b ϑ β) :
    sumSb b η M N A Lset ϑ lam β ν =
      ∑ pq ∈ quadSet b Lset ϑ,
        ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1,
        ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
        ∑ c ∈ cSet b pq.2.2.1 pq.2.1,
        ∑ a₂ ∈ dyadic A,
          β (pq.1 * pq.2.1 * n₁') * starRingEnd ℂ (β (pq.2.2.1 * pq.2.2.2 * n₂') * ν a₂) *
            innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂ := by
  classical
  -- Flatten LHS to 5-tuples (m, ℓ₁, ℓ₂, n₁, n₂) with Squarefree n₁, n₂ and Coprime n₁, n₂ to ϑ.
  let F : ℕ → ℕ → ℕ → ℂ := fun m n₁ n₂ =>
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
  have hF_zero : ∀ m n₁ n₂,
      (¬ Squarefree n₁ ∨ ¬ Squarefree n₂ ∨ ¬ Nat.Coprime n₂ ϑ.natAbs) → F m n₁ n₂ = 0 := by
    intro m n₁ n₂ hbad
    dsimp only [F]
    refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    rcases hbad with h1 | h2 | h3
    · have : β n₁ = 0 := by by_contra hne; exact h1 (hsupp n₁ hne).1
      simp [this]
    · have : β n₂ = 0 := by by_contra hne; exact h2 (hsupp n₂ hne).1
      simp [this]
    · have : β n₂ = 0 := by by_contra hne; exact h3 (hsupp n₂ hne).2.2
      simp [this]
  -- Define LHS finset S1 and RHS finset S2 of active (m, ℓ₁, ℓ₂, n₁, n₂) vs (pq, n₁', n₂', c, u)
  let S1 := ((dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m) ×ˢ
      Lset ×ˢ Lset ×ˢ dyadic N ×ˢ dyadic N).filter (fun t =>
        let m := t.1; let ℓ₁ := t.2.1; let ℓ₂ := t.2.2.1
        let n₁ := t.2.2.2.1; let n₂ := t.2.2.2.2
        Nat.Coprime ℓ₁ (m * b * ϑ.natAbs) ∧
        Nat.Coprime ℓ₂ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ₂ ∧
        Nat.Coprime n₁ (m * b * ϑ.natAbs) ∧ Squarefree n₁ ∧
        Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧ Squarefree n₂ ∧
        ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂ ∧
        Nat.Coprime (n₁ / Nat.gcd (ℓ₁ * ℓ₂) n₁) (n₂ / Nat.gcd (ℓ₁ * ℓ₂) n₂))
  let S2 := (quadSet b Lset ϑ).sigma fun pq =>
      (n1Set b N ϑ pq.1 pq.2.1).sigma fun n₁' =>
      (n2Set b N pq.2.2.1 pq.2.2.2 n₁').sigma fun n₂' =>
      (cSet b pq.2.2.1 pq.2.1).sigma fun c =>
      (innerSet b η L M N Lset ϑ pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c).filter fun _ =>
        Squarefree (pq.2.2.1 * pq.2.2.2 * n₂') ∧ Nat.Coprime (pq.2.2.1 * pq.2.2.2 * n₂') ϑ.natAbs
  have hlhs : sumSb b η M N A Lset ϑ lam β ν = ∑ t ∈ S1, F t.1 t.2.2.2.1 t.2.2.2.2 := by
    unfold sumSb
    dsimp only [S1]
    symm
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_product]
    symm
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    split_ifs with h1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
      split_ifs with h2
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        split_ifs with h3
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          split_ifs with h4 h5 h5
          · rfl
          · exact hF_zero m n₁ n₂ (by tauto)
          · exfalso; exact h4 ⟨h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2⟩
          · rfl
        · exact (Finset.sum_eq_zero fun n₂ _ => by
            split_ifs with h5
            · exact absurd h5.2.2.2.1 h3
            · rfl).symm
      · exact (Finset.sum_eq_zero fun n₁ _ => Finset.sum_eq_zero fun n₂ _ => by
          split_ifs with h5
          · exact absurd ⟨h5.2.1, h5.2.2.1⟩ h2
          · rfl).symm
    · exact (Finset.sum_eq_zero fun ℓ₂ _ => Finset.sum_eq_zero fun n₁ _ => Finset.sum_eq_zero fun n₂ _ => by
        split_ifs with h5
        · exact absurd h5.1 h1
        · rfl).symm
  have hrhs :
      ∑ pq ∈ quadSet b Lset ϑ,
        ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1,
        ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
        ∑ c ∈ cSet b pq.2.2.1 pq.2.1,
        ∑ a₂ ∈ dyadic A,
          β (pq.1 * pq.2.1 * n₁') * starRingEnd ℂ (β (pq.2.2.1 * pq.2.2.2 * n₂') * ν a₂) *
            innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂ =
      ∑ x ∈ S2,
        F (mNat x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
            x.2.2.2.2.2.2)
          (x.1.1 * x.1.2.1 * x.2.1) (x.1.2.2.1 * x.1.2.2.2 * x.2.2.1) := by
    dsimp only [S2]
    simp_rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun n₁' _ =>
      Finset.sum_congr rfl fun n₂' _ => Finset.sum_congr rfl fun c _ => ?_
    have hinner :
        ∑ a₂ ∈ dyadic A,
          β (pq.1 * pq.2.1 * n₁') * starRingEnd ℂ (β (pq.2.2.1 * pq.2.2.2 * n₂') * ν a₂) *
            innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂ =
        ∑ u ∈ innerSet b η L M N Lset ϑ pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c,
          F (mNat pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' u.1 u.2.1 u.2.2)
            (pq.1 * pq.2.1 * n₁') (pq.2.2.1 * pq.2.2.2 * n₂') := by
      unfold innerSum
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [F]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
    rw [hinner, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hgood
    · rfl
    · exact hF_zero _ _ _ (by tauto)
  rw [hlhs, hrhs]
  -- Bijection S2 → S1 (easier direction: S2 → S1 has explicit formula!)
  symm
  refine Finset.sum_bij (fun x _ =>
      let pq := x.1; let n₁' := x.2.1; let n₂' := x.2.2.1; let u := x.2.2.2.2
      (mNat pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' u.1 u.2.1 u.2.2,
        u.1, u.2.1, pq.1 * pq.2.1 * n₁', pq.2.2.1 * pq.2.2.2 * n₂')) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hpq, hx1⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hn1', hx2⟩ := Finset.mem_sigma.mp hx1
    obtain ⟨hn2', hx3⟩ := Finset.mem_sigma.mp hx2
    obtain ⟨hc, hu_filt⟩ := Finset.mem_sigma.mp hx3
    obtain ⟨hu, hsq2, hcop2_ϑ⟩ := Finset.mem_filter.mp hu_filt
    obtain ⟨pq_prod, hcop_pq, hcop_bϑ_pq, hpq1, hpq2⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hn1'_dy, hsq1', hcop_n1'⟩ := Finset.mem_filter.mp hn1'
    obtain ⟨hn2'_dy, hcop_n2'⟩ := Finset.mem_filter.mp hn2'
    obtain ⟨hc_lt, hc_cop⟩ := Finset.mem_filter.mp hc
    obtain ⟨hu_prod, hp1_l1, hq1_l1, hp2_l2, hq2_l2, hcop_ll, hcop_l1l2, hvalM⟩ := Finset.mem_filter.mp hu
    obtain ⟨hℓ1_L, hℓ2d⟩ := Finset.mem_product.mp hu_prod
    obtain ⟨hℓ2_L, _⟩ := Finset.mem_product.mp hℓ2d
    set pq := x.1; set p₁ := pq.1; set p₂ := pq.2.1; set q₁ := pq.2.2.1; set q₂ := pq.2.2.2
    set n₁' := x.2.1; set n₂' := x.2.2.1; set c := x.2.2.2.1; set u := x.2.2.2.2
    set ℓ₁ := u.1; set ℓ₂ := u.2.1; set d := u.2.2
    set m := mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d
    have hpq_pos := quadSet_pos hA hpq
    have hm_dy : m ∈ dyadic M := hvalM.2.2.2.1
    have hη_m : η ∣ m := hvalM.2.2.2.2.1
    have hm_c : m ≡ c [MOD b * q₁ * p₂] := hvalM.2.2.2.2.2
    have hm_cop_bqp : Nat.Coprime m (b * q₁ * p₂) :=
      (modEq_coprime_iff hm_c).mpr hc_cop
    have hmd_eq : (m : ℤ) * d = mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := validM_mul_eq hvalM
    have hcop_X_Y : Nat.Coprime ((ℓ₁ / q₁) * p₁ * n₁') ((ℓ₂ / p₂) * q₂ * n₂') := by
      have h1 : Nat.Coprime (ℓ₁ / q₁) (ℓ₂ / p₂) :=
        (hcop_l1l2.coprime_dvd_left (Nat.div_dvd_of_dvd hq1_l1)).coprime_dvd_right (Nat.div_dvd_of_dvd hp2_l2)
      have h2 : Nat.Coprime (ℓ₁ / q₁) q₂ :=
        (hcop_l1l2.coprime_dvd_left (Nat.div_dvd_of_dvd hq1_l1)).coprime_dvd_right hq2_l2
      have h3 : Nat.Coprime (ℓ₁ / q₁) n₂' :=
        (hcop_ll.coprime_mul_left_right).coprime_dvd_left
          ((Nat.div_dvd_of_dvd hq1_l1).trans (dvd_mul_right ℓ₁ ℓ₂))
      have h4 : Nat.Coprime p₁ (ℓ₂ / p₂) :=
        (hcop_l1l2.coprime_dvd_left hp1_l1).coprime_dvd_right (Nat.div_dvd_of_dvd hp2_l2)
      have h5 : Nat.Coprime p₁ q₂ := (hcop_l1l2.coprime_dvd_left hp1_l1).coprime_dvd_right hq2_l2
      have h6 : Nat.Coprime p₁ n₂' :=
        (hcop_ll.coprime_mul_left_right).coprime_dvd_left (hp1_l1.trans (dvd_mul_right ℓ₁ ℓ₂))
      have h7 : Nat.Coprime n₁' (ℓ₂ / p₂) :=
        ((hcop_ll.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left
          ((Nat.div_dvd_of_dvd hp2_l2).trans (dvd_mul_left ℓ₂ ℓ₁))).symm
      have h8 : Nat.Coprime n₁' q₂ := hcop_n1'.coprime_mul_right_right.coprime_mul_left_right |> fun _ =>
        ((hcop_ll.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left
          (hq2_l2.trans (dvd_mul_left ℓ₂ ℓ₁))).symm
      have h9 : Nat.Coprime n₁' n₂' := hcop_n2'.coprime_mul_left_right.symm
      exact (((h1.mul_right h2).mul_right h3).mul_left ((h4.mul_right h5).mul_right h6)).mul_left
        ((h7.mul_right h8).mul_right h9)
    have hm_cop_XY : Nat.Coprime m (((ℓ₁ / q₁) * p₁ * n₁') * ((ℓ₂ / p₂) * q₂ * n₂')) :=
      (coprime_of_mul_eq_sub hcop_X_Y hmd_eq).1
    have hm_cop_b : Nat.Coprime m b :=
      hm_cop_bqp.coprime_mul_right_right.coprime_mul_right_right
    have hm_cop_q1 : Nat.Coprime m q₁ :=
      hm_cop_bqp.coprime_mul_right_right.coprime_mul_left_right
    have hm_cop_p2 : Nat.Coprime m p₂ := hm_cop_bqp.coprime_mul_left_right
    have hm_cop_l1t : Nat.Coprime m (ℓ₁ / q₁) :=
      hm_cop_XY.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
    have hm_cop_p1 : Nat.Coprime m p₁ :=
      hm_cop_XY.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right
    have hm_cop_n1' : Nat.Coprime m n₁' := hm_cop_XY.coprime_mul_right_right.coprime_mul_left_right
    have hm_cop_l2t : Nat.Coprime m (ℓ₂ / p₂) :=
      hm_cop_XY.coprime_mul_left_right.coprime_mul_right_right.coprime_mul_right_right
    have hm_cop_q2 : Nat.Coprime m q₂ :=
      hm_cop_XY.coprime_mul_left_right.coprime_mul_right_right.coprime_mul_left_right
    have hm_cop_n2' : Nat.Coprime m n₂' := hm_cop_XY.coprime_mul_left_right.coprime_mul_left_right
    have hm_cop_l1 : Nat.Coprime m ℓ₁ := by
      rw [← Nat.mul_div_cancel' hq1_l1]; exact hm_cop_q1.mul_right hm_cop_l1t
    have hm_cop_l2 : Nat.Coprime m ℓ₂ := by
      rw [← Nat.mul_div_cancel' hp2_l2]; exact hm_cop_p2.mul_right hm_cop_l2t
    have hcop_l1_all : Nat.Coprime ℓ₁ (m * b * ϑ.natAbs) :=
      (hm_cop_l1.symm.mul_right
        ((hcop_ll.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left
          (dvd_mul_right ℓ₁ ℓ₂))).mul_right
        ((hcop_ll.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left
          (dvd_mul_right ℓ₁ ℓ₂))
    have hcop_l2_all : Nat.Coprime ℓ₂ (m * b * ϑ.natAbs) :=
      (hm_cop_l2.symm.mul_right
        ((hcop_ll.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left
          (dvd_mul_left ℓ₂ ℓ₁))).mul_right
        ((hcop_ll.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left
          (dvd_mul_left ℓ₂ ℓ₁))
    have hn1_dy : p₁ * p₂ * n₁' ∈ dyadic N :=
      (mul_mem_dyadic_iff hN (Nat.mul_pos hpq_pos.1 hpq_pos.2.1)).mpr hn1'_dy
    have hn2_dy : q₁ * q₂ * n₂' ∈ dyadic N :=
      (mul_mem_dyadic_iff hN (Nat.mul_pos hpq_pos.2.2.1 hpq_pos.2.2.2)).mpr hn2'_dy
    have hcop_n1_all : Nat.Coprime (p₁ * p₂ * n₁') (m * b * ϑ.natAbs) := by
      have hm1 : Nat.Coprime (p₁ * p₂ * n₁') m := (hm_cop_p1.symm.mul_left hm_cop_p2.symm).mul_left hm_cop_n1'.symm
      have hb1 : Nat.Coprime (p₁ * p₂ * n₁') b := by
        have hp1b : Nat.Coprime p₁ b :=
          (hcop_bϑ_pq.symm.coprime_mul_right_right).coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) q₁) q₂)
        have hp2b : Nat.Coprime p₂ b :=
          (hcop_bϑ_pq.symm.coprime_mul_right_right).coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) q₁) q₂)
        have hn1b : Nat.Coprime n₁' b := hcop_n1'.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
        exact (hp1b.mul_left hp2b).mul_left hn1b
      have hϑ1 : Nat.Coprime (p₁ * p₂ * n₁') ϑ.natAbs := by
        have hp1t : Nat.Coprime p₁ ϑ.natAbs :=
          (hcop_bϑ_pq.symm.coprime_mul_left_right).coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) q₁) q₂)
        have hp2t : Nat.Coprime p₂ ϑ.natAbs :=
          (hcop_bϑ_pq.symm.coprime_mul_left_right).coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) q₁) q₂)
        have hn1t : Nat.Coprime n₁' ϑ.natAbs := hcop_n1'.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right
        exact (hp1t.mul_left hp2t).mul_left hn1t
      exact (hm1.mul_right hb1).mul_right hϑ1
    have hcop_n2_all : Nat.Coprime (q₁ * q₂ * n₂') (m * b * ϑ.natAbs) := by
      have hm2 : Nat.Coprime (q₁ * q₂ * n₂') m := (hm_cop_q1.symm.mul_left hm_cop_q2.symm).mul_left hm_cop_n2'.symm
      have hb2 : Nat.Coprime (q₁ * q₂ * n₂') b := by
        have hq1b : Nat.Coprime q₁ b :=
          (hcop_bϑ_pq.symm.coprime_mul_right_right).coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left q₁ _) q₂)
        have hq2b : Nat.Coprime q₂ b :=
          (hcop_bϑ_pq.symm.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left q₂ _)
        have hn2b : Nat.Coprime n₂' b := hcop_n2'.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
        exact (hq1b.mul_left hq2b).mul_left hn2b
      exact (hm2.mul_right hb2).mul_right hcop2_ϑ
    have hsq1 : Squarefree (p₁ * p₂ * n₁') := by
      have hsq_p1 : Squarefree p₁ := by
        rcases gcd_amp_eq_of_dvd (hA.2 ℓ₁ hℓ1_L).2.2 hp1_l1 with h1 | h1
        · rw [h1]; exact squarefree_one
        · rcases (hA.2 ℓ₁ hℓ1_L).2.2 with h2 | hpr
          · rw [h1, h2]; exact squarefree_one
          · rw [h1]; exact hpr.squarefree
      have hsq_p2 : Squarefree p₂ := by
        rcases gcd_amp_eq_of_dvd (hA.2 ℓ₂ hℓ2_L).2.2 hp2_l2 with h1 | h1
        · rw [h1]; exact squarefree_one
        · rcases (hA.2 ℓ₂ hℓ2_L).2.2 with h2 | hpr
          · rw [h1, h2]; exact squarefree_one
          · rw [h1]; exact hpr.squarefree
      have hc_p1p2 : Nat.Coprime p₁ p₂ :=
        (hcop_l1l2.coprime_dvd_left hp1_l1).coprime_dvd_right hp2_l2
      have hsq_p1p2 : Squarefree (p₁ * p₂) := (Nat.squarefree_mul hc_p1p2).mpr ⟨hsq_p1, hsq_p2⟩
      have hc_p12_n1' : Nat.Coprime (p₁ * p₂) n₁' :=
        ((hcop_n1'.coprime_mul_right_right.coprime_mul_left_right).symm).mul_left
          (hcop_n1'.coprime_mul_left_right.symm)
      exact (Nat.squarefree_mul hc_p12_n1').mpr ⟨hsq_p1p2, hsq1'⟩
    have hdiff_eq : ((ℓ₁ * (p₁ * p₂ * n₁') : ℕ) : ℤ) - ((ℓ₂ * (q₁ * q₂ * n₂') : ℕ) : ℤ) =
        ((q₁ * p₂ : ℕ) : ℤ) * ((m : ℤ) * d) := by
      rw [hmd_eq]
      unfold mNum
      have e1 : ℓ₁ * (p₁ * p₂ * n₁') = q₁ * p₂ * ((ℓ₁ / q₁) * p₁ * n₁') := by
        calc ℓ₁ * (p₁ * p₂ * n₁') = (q₁ * (ℓ₁ / q₁)) * (p₁ * p₂ * n₁') := by rw [Nat.mul_div_cancel' hq1_l1]
          _ = q₁ * p₂ * ((ℓ₁ / q₁) * p₁ * n₁') := by ring
      have e2 : ℓ₂ * (q₁ * q₂ * n₂') = q₁ * p₂ * ((ℓ₂ / p₂) * q₂ * n₂') := by
        calc ℓ₂ * (q₁ * q₂ * n₂') = (p₂ * (ℓ₂ / p₂)) * (q₁ * q₂ * n₂') := by rw [Nat.mul_div_cancel' hp2_l2]
          _ = q₁ * p₂ * ((ℓ₂ / p₂) * q₂ * n₂') := by ring
      rw [e1, e2]; push_cast; ring
    have hmod_m : ℓ₁ * (p₁ * p₂ * n₁') ≡ ℓ₂ * (q₁ * q₂ * n₂') [MOD m] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      refine ⟨-((q₁ * p₂ : ℕ) : ℤ) * d, ?_⟩
      linarith only [hdiff_eq]
    have hne_m : ℓ₁ * (p₁ * p₂ * n₁') ≠ ℓ₂ * (q₁ * q₂ * n₂') := by
      intro heq
      have h0 : ((q₁ * p₂ : ℕ) : ℤ) * ((m : ℤ) * d) = 0 := by
        rw [← hdiff_eq, heq, sub_self]
      have hqp0 : ((q₁ * p₂ : ℕ) : ℤ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos hpq_pos.2.2.1 hpq_pos.2.1).ne'
      have hm0 : (m : ℤ) ≠ 0 := by
        have h1 : 1 ≤ m := dyadic_pos hm_dy
        exact_mod_cast (by omega : m ≠ 0)
      have hd0 : d ≠ 0 := hvalM.1
      rcases mul_eq_zero.mp h0 with h | h
      · exact hqp0 h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact hm0 h'
        · exact hd0 h'
    have hgcd1 : Nat.gcd (ℓ₁ * ℓ₂) (p₁ * p₂ * n₁') = p₁ * p₂ := by
      have hdvd : p₁ * p₂ ∣ ℓ₁ * ℓ₂ := mul_dvd_mul hp1_l1 hp2_l2
      have hcop_ll_n1' : Nat.Coprime (ℓ₁ * ℓ₂) n₁' :=
        hcop_ll.coprime_mul_right_right.coprime_mul_left_right
      rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel (p₁ * p₂) hcop_ll_n1'.symm, Nat.gcd_comm]
      exact Nat.gcd_eq_right hdvd
    have hgcd2 : Nat.gcd (ℓ₁ * ℓ₂) (q₁ * q₂ * n₂') = q₁ * q₂ := by
      have hdvd : q₁ * q₂ ∣ ℓ₁ * ℓ₂ := mul_dvd_mul hq1_l1 hq2_l2
      have hcop_ll_n2' : Nat.Coprime (ℓ₁ * ℓ₂) n₂' := hcop_ll.coprime_mul_left_right
      rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel (q₁ * q₂) hcop_ll_n2'.symm, Nat.gcd_comm]
      exact Nat.gcd_eq_right hdvd
    have hcop_n1'n2' : Nat.Coprime ((p₁ * p₂ * n₁') / Nat.gcd (ℓ₁ * ℓ₂) (p₁ * p₂ * n₁'))
        ((q₁ * q₂ * n₂') / Nat.gcd (ℓ₁ * ℓ₂) (q₁ * q₂ * n₂')) := by
      rw [hgcd1, hgcd2, Nat.mul_div_cancel_left _ (Nat.mul_pos hpq_pos.1 hpq_pos.2.1),
        Nat.mul_div_cancel_left _ (Nat.mul_pos hpq_pos.2.2.1 hpq_pos.2.2.2)]
      exact hcop_n2'.coprime_mul_left_right.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨hm_dy, hm_cop_b, hη_m⟩,
      Finset.mem_product.mpr ⟨hℓ1_L, Finset.mem_product.mpr ⟨hℓ2_L,
        Finset.mem_product.mpr ⟨hn1_dy, hn2_dy⟩⟩⟩⟩,
      hcop_l1_all, hcop_l2_all, hcop_l1l2, hcop_n1_all, hsq1, hcop_n2_all, hsq2,
      hmod_m, hne_m, hcop_n1'n2'⟩
  · -- Injectivity of S2 → S1
    intro x1 hx1 x2 hx2 heq
    have hm_eq : mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1 x1.2.2.2.2.1
        x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 =
      mNat x2.1.1 x2.1.2.1 x2.1.2.2.1 x2.1.2.2.2 x2.2.1 x2.2.2.1 x2.2.2.2.2.1
        x2.2.2.2.2.2.1 x2.2.2.2.2.2.2 := congrArg Prod.fst heq
    have hℓ1_eq : x1.2.2.2.2.1 = x2.2.2.2.2.1 := congrArg (fun t => t.2.1) heq
    have hℓ2_eq : x1.2.2.2.2.2.1 = x2.2.2.2.2.2.1 := congrArg (fun t => t.2.2.1) heq
    have hn1_eq : x1.1.1 * x1.1.2.1 * x1.2.1 = x2.1.1 * x2.1.2.1 * x2.2.1 :=
      congrArg (fun t => t.2.2.2.1) heq
    have hn2_eq : x1.1.2.2.1 * x1.1.2.2.2 * x1.2.2.1 = x2.1.2.2.1 * x2.1.2.2.2 * x2.2.2.1 :=
      congrArg (fun t => t.2.2.2.2) heq
    -- Recover p₁, p₂, q₁, q₂ as gcds with ℓ₁, ℓ₂!
    have hrec : ∀ x ∈ S2,
        x.1.1 = Nat.gcd x.2.2.2.2.1 (x.1.1 * x.1.2.1 * x.2.1) ∧
        x.1.2.1 = Nat.gcd x.2.2.2.2.2.1 (x.1.1 * x.1.2.1 * x.2.1) ∧
        x.1.2.2.1 = Nat.gcd x.2.2.2.2.1 (x.1.2.2.1 * x.1.2.2.2 * x.2.2.1) ∧
        x.1.2.2.2 = Nat.gcd x.2.2.2.2.2.1 (x.1.2.2.1 * x.1.2.2.2 * x.2.2.1) := by
      intro x hx
      obtain ⟨_, hx1'⟩ := Finset.mem_sigma.mp hx
      obtain ⟨_, hx2'⟩ := Finset.mem_sigma.mp hx1'
      obtain ⟨_, hx3'⟩ := Finset.mem_sigma.mp hx2'
      obtain ⟨_, hu_f⟩ := Finset.mem_sigma.mp hx3'
      obtain ⟨_, hp1, hq1, hp2, hq2, hcop_ll, hcop_12, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu_f).1
      have h1 : Nat.Coprime x.2.2.2.2.1 (x.1.2.1 * x.2.1) :=
        (hcop_12.coprime_dvd_right hp2).mul_right
          ((hcop_ll.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left (dvd_mul_right _ _))
      have h2 : Nat.Coprime x.2.2.2.2.2.1 (x.1.1 * x.2.1) :=
        (hcop_12.symm.coprime_dvd_right hp1).mul_right
          ((hcop_ll.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left (dvd_mul_left _ _))
      have h3 : Nat.Coprime x.2.2.2.2.1 (x.1.2.2.2 * x.2.2.1) :=
        (hcop_12.coprime_dvd_right hq2).mul_right
          ((hcop_ll.coprime_mul_left_right).coprime_dvd_left (dvd_mul_right _ _))
      have h4 : Nat.Coprime x.2.2.2.2.2.1 (x.1.2.2.1 * x.2.2.1) :=
        (hcop_12.symm.coprime_dvd_right hq1).mul_right
          ((hcop_ll.coprime_mul_left_right).coprime_dvd_left (dvd_mul_left _ _))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mul_assoc, Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel x.1.1 h1.symm, Nat.gcd_comm,
          Nat.gcd_eq_right hp1]
      · rw [mul_comm x.1.1 x.1.2.1, mul_assoc, Nat.gcd_comm,
          Nat.Coprime.gcd_mul_right_cancel x.1.2.1 h2.symm, Nat.gcd_comm, Nat.gcd_eq_right hp2]
      · rw [mul_assoc, Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel x.1.2.2.1 h3.symm, Nat.gcd_comm,
          Nat.gcd_eq_right hq1]
      · rw [mul_comm x.1.2.2.1 x.1.2.2.2, mul_assoc, Nat.gcd_comm,
          Nat.Coprime.gcd_mul_right_cancel x.1.2.2.2 h4.symm, Nat.gcd_comm, Nat.gcd_eq_right hq2]
    have hr1 := hrec x1 hx1
    have hr2 := hrec x2 hx2
    have hp1_eq : x1.1.1 = x2.1.1 := by rw [hr1.1, hr2.1, hℓ1_eq, hn1_eq]
    have hp2_eq : x1.1.2.1 = x2.1.2.1 := by rw [hr1.2.1, hr2.2.1, hℓ2_eq, hn1_eq]
    have hq1_eq : x1.1.2.2.1 = x2.1.2.2.1 := by rw [hr1.2.2.1, hr2.2.2.1, hℓ1_eq, hn2_eq]
    have hq2_eq : x1.1.2.2.2 = x2.1.2.2.2 := by rw [hr1.2.2.2, hr2.2.2.2, hℓ2_eq, hn2_eq]
    have hpq_eq : x1.1 = x2.1 := Prod.ext hp1_eq (Prod.ext hp2_eq (Prod.ext hq1_eq hq2_eq))
    have hpq1_pos := quadSet_pos hA (Finset.mem_sigma.mp hx1).1
    have hn1'_eq : x1.2.1 = x2.2.1 := by
      have hpos : 0 < x1.1.1 * x1.1.2.1 := Nat.mul_pos hpq1_pos.1 hpq1_pos.2.1
      rw [← hp1_eq, ← hp2_eq] at hn1_eq
      exact Nat.eq_of_mul_eq_mul_left hpos hn1_eq
    have hn2'_eq : x1.2.2.1 = x2.2.2.1 := by
      have hpos : 0 < x1.1.2.2.1 * x1.1.2.2.2 := Nat.mul_pos hpq1_pos.2.2.1 hpq1_pos.2.2.2
      rw [← hq1_eq, ← hq2_eq] at hn2_eq
      exact Nat.eq_of_mul_eq_mul_left hpos hn2_eq
    have hv1 : validM b η M x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
        x1.2.2.2.1 x1.2.2.2.2.1 x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp
          (Finset.mem_sigma.mp hx1).2).2).2).2).1).2.2.2.2.2.2.2
    have hv2 : validM b η M x2.1.1 x2.1.2.1 x2.1.2.2.1 x2.1.2.2.2 x2.2.1 x2.2.2.1
        x2.2.2.2.1 x2.2.2.2.2.1 x2.2.2.2.2.2.1 x2.2.2.2.2.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp
          (Finset.mem_sigma.mp hx2).2).2).2).2).1).2.2.2.2.2.2.2
    have hc1_lt : x1.2.2.2.1 < b * x1.1.2.2.1 * x1.1.2.1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp
          (Finset.mem_sigma.mp hx1).2).2).2).1).1
    have hc2_lt : x2.2.2.2.1 < b * x2.1.2.2.1 * x2.1.2.1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp
          (Finset.mem_sigma.mp hx2).2).2).2).1).1
    have hc_eq : x1.2.2.2.1 = x2.2.2.2.1 := by
      have hm1 : mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1 x1.2.2.2.2.1
          x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 ≡ x1.2.2.2.1 [MOD b * x1.1.2.2.1 * x1.1.2.1] := hv1.2.2.2.2.2
      have hm2 : mNat x2.1.1 x2.1.2.1 x2.1.2.2.1 x2.1.2.2.2 x2.2.1 x2.2.2.1 x2.2.2.2.2.1
          x2.2.2.2.2.2.1 x2.2.2.2.2.2.2 ≡ x2.2.2.2.1 [MOD b * x2.1.2.2.1 * x2.1.2.1] := hv2.2.2.2.2.2
      rw [← hm_eq] at hm2
      rw [← hq1_eq, ← hp2_eq] at hm2 hc2_lt
      have hcc : x1.2.2.2.1 ≡ x2.2.2.2.1 [MOD b * x1.1.2.2.1 * x1.1.2.1] := hm1.symm.trans hm2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hc1_lt, Nat.mod_eq_of_lt hc2_lt] at hcc
    have hd_eq : x1.2.2.2.2.2.2 = x2.2.2.2.2.2.2 := by
      have he1 := validM_mul_eq hv1
      have he2 := validM_mul_eq hv2
      have hnum_eq : mNum x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
            x1.2.2.2.2.1 x1.2.2.2.2.2.1 =
          mNum x2.1.1 x2.1.2.1 x2.1.2.2.1 x2.1.2.2.2 x2.2.1 x2.2.2.1
            x2.2.2.2.2.1 x2.2.2.2.2.2.1 := by
        rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq, hn1'_eq, hn2'_eq, hℓ1_eq, hℓ2_eq]
      have hm_pos : (mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
          x1.2.2.2.2.1 x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 : ℤ) ≠ 0 := by
        have h1 : 1 ≤ mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
            x1.2.2.2.2.1 x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 := dyadic_pos hv1.2.2.2.1
        exact_mod_cast (by omega : mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
            x1.2.2.2.2.1 x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 ≠ 0)
      have hmul : (mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
            x1.2.2.2.2.1 x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 : ℤ) * x1.2.2.2.2.2.2 =
          (mNat x1.1.1 x1.1.2.1 x1.1.2.2.1 x1.1.2.2.2 x1.2.1 x1.2.2.1
            x1.2.2.2.2.1 x1.2.2.2.2.2.1 x1.2.2.2.2.2.2 : ℤ) * x2.2.2.2.2.2.2 := by
        rw [he1, hnum_eq, ← he2, hm_eq]
      exact mul_left_cancel₀ hm_pos hmul
    have hu_eq : x1.2.2.2.2 = x2.2.2.2.2 := Prod.ext hℓ1_eq (Prod.ext hℓ2_eq hd_eq)
    rcases x1 with ⟨a1, b1, c1, d1, e1⟩
    rcases x2 with ⟨a2, b2, c2, d2, e2⟩
    dsimp only at hpq_eq hn1'_eq hn2'_eq hc_eq hu_eq
    subst hpq_eq; subst hn1'_eq; subst hn2'_eq; subst hc_eq; subst hu_eq
    rfl
  · -- Surjectivity S2 → S1
    intro t ht
    obtain ⟨t_prod, hcop_l1, hcop_l2, hcop_12, hcop_n1, hsq1, hcop_n2, hsq2, hmod_m, hne_m, hcop_q⟩ :=
      Finset.mem_filter.mp ht
    obtain ⟨hm_f, t2⟩ := Finset.mem_product.mp t_prod
    obtain ⟨hℓ1_L, t3⟩ := Finset.mem_product.mp t2
    obtain ⟨hℓ2_L, t4⟩ := Finset.mem_product.mp t3
    obtain ⟨hn1_dy, hn2_dy⟩ := Finset.mem_product.mp t4
    obtain ⟨hm_dy, hm_cop_b, hη_m⟩ := Finset.mem_filter.mp hm_f
    set m := t.1; set ℓ₁ := t.2.1; set ℓ₂ := t.2.2.1; set n₁ := t.2.2.2.1; set n₂ := t.2.2.2.2
    set p₁ := Nat.gcd ℓ₁ n₁; set p₂ := Nat.gcd ℓ₂ n₁
    set q₁ := Nat.gcd ℓ₁ n₂; set q₂ := Nat.gcd ℓ₂ n₂
    have hp1_l1 : p₁ ∣ ℓ₁ := Nat.gcd_dvd_left _ _
    have hq1_l1 : q₁ ∣ ℓ₁ := Nat.gcd_dvd_left _ _
    have hp2_l2 : p₂ ∣ ℓ₂ := Nat.gcd_dvd_left _ _
    have hq2_l2 : q₂ ∣ ℓ₂ := Nat.gcd_dvd_left _ _
    have hp1_pos : 1 ≤ p₁ := Nat.pos_of_dvd_of_pos hp1_l1 (isAmpSet_pos hA hℓ1_L)
    have hq1_pos : 1 ≤ q₁ := Nat.pos_of_dvd_of_pos hq1_l1 (isAmpSet_pos hA hℓ1_L)
    have hp2_pos : 1 ≤ p₂ := Nat.pos_of_dvd_of_pos hp2_l2 (isAmpSet_pos hA hℓ2_L)
    have hq2_pos : 1 ≤ q₂ := Nat.pos_of_dvd_of_pos hq2_l2 (isAmpSet_pos hA hℓ2_L)
    have hmem_u : ∀ x ℓ, ℓ ∈ Lset → x ∣ ℓ → x ∈ Lset ∪ {1} := by
      intro x ℓ hℓ hx
      rcases gcd_amp_eq_of_dvd (hA.2 ℓ hℓ).2.2 hx with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self 1)
      · exact Finset.mem_union_left _ hℓ
    have hp1q1_cond : p₁ ≠ q₁ → p₁ = 1 ∨ q₁ = 1 := by
      intro hne
      rcases gcd_amp_eq_of_dvd (hA.2 ℓ₁ hℓ1_L).2.2 hp1_l1 with h1 | h1
      · exact Or.inl h1
      · rcases gcd_amp_eq_of_dvd (hA.2 ℓ₁ hℓ1_L).2.2 hq1_l1 with h2 | h2
        · exact Or.inr h2
        · exfalso; exact hne (h1.trans h2.symm)
    have hp2q2_cond : p₂ ≠ q₂ → p₂ = 1 ∨ q₂ = 1 := by
      intro hne
      rcases gcd_amp_eq_of_dvd (hA.2 ℓ₂ hℓ2_L).2.2 hp2_l2 with h1 | h1
      · exact Or.inl h1
      · rcases gcd_amp_eq_of_dvd (hA.2 ℓ₂ hℓ2_L).2.2 hq2_l2 with h2 | h2
        · exact Or.inr h2
        · exfalso; exact hne (h1.trans h2.symm)
    have hgcd_n1_eq : Nat.gcd (ℓ₁ * ℓ₂) n₁ = p₁ * p₂ :=
      gcd_mul_left_of_coprime_nat hcop_12
    have hgcd_n2_eq : Nat.gcd (ℓ₁ * ℓ₂) n₂ = q₁ * q₂ :=
      gcd_mul_left_of_coprime_nat hcop_12
    set n₁' := n₁ / (p₁ * p₂)
    set n₂' := n₂ / (q₁ * q₂)
    have hn1_eq : p₁ * p₂ * n₁' = n₁ := by
      dsimp only [n₁']; rw [← hgcd_n1_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hn2_eq : q₁ * q₂ * n₂' = n₂ := by
      dsimp only [n₂']; rw [← hgcd_n2_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    set c := m % (b * q₁ * p₂)
    have hm_pos : 1 ≤ m := dyadic_pos hm_dy
    have hqp_pos : 1 ≤ q₁ * p₂ := Nat.mul_pos hq1_pos hp2_pos
    have hm_dvd_num : (m : ℤ) ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := by
      have hm_dvd_full : (m : ℤ) ∣ ((ℓ₁ * n₁ : ℕ) : ℤ) - ((ℓ₂ * n₂ : ℕ) : ℤ) := by
        have := (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_m))
        exact dvd_neg.mp (by convert this using 1; ring)
      have hfact : ((ℓ₁ * n₁ : ℕ) : ℤ) - ((ℓ₂ * n₂ : ℕ) : ℤ) =
          ((q₁ * p₂ : ℕ) : ℤ) * mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := by
        unfold mNum
        have e1 : ℓ₁ * n₁ = q₁ * p₂ * ((ℓ₁ / q₁) * p₁ * n₁') := by
          conv_lhs => rw [← hn1_eq, ← Nat.mul_div_cancel' hq1_l1]
          ring
        have e2 : ℓ₂ * n₂ = q₁ * p₂ * ((ℓ₂ / p₂) * q₂ * n₂') := by
          conv_lhs => rw [← hn2_eq, ← Nat.mul_div_cancel' hp2_l2]
          ring
        rw [e1, e2]; push_cast; ring
      rw [hfact] at hm_dvd_full
      have hm_cop_qp : Nat.Coprime m (q₁ * p₂) :=
        ((hcop_l1.coprime_mul_right_right.coprime_mul_right_right).symm.coprime_dvd_right hq1_l1).mul_right
          ((hcop_l2.coprime_mul_right_right.coprime_mul_right_right).symm.coprime_dvd_right hp2_l2)
      exact int_coprime_dvd_of_dvd_mul_left hm_cop_qp hm_dvd_full
    set d : ℤ := mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ / (m : ℤ)
    have hmd_eq : (m : ℤ) * d = mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ :=
      Int.mul_ediv_cancel' hm_dvd_num
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hnum0 : mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ = 0 := by rw [← hmd_eq, hd0, mul_zero]
      apply hne_m
      have hfact : ((ℓ₁ * n₁ : ℕ) : ℤ) - ((ℓ₂ * n₂ : ℕ) : ℤ) =
          ((q₁ * p₂ : ℕ) : ℤ) * mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := by
        unfold mNum
        have e1 : ℓ₁ * n₁ = q₁ * p₂ * ((ℓ₁ / q₁) * p₁ * n₁') := by
          conv_lhs => rw [← hn1_eq, ← Nat.mul_div_cancel' hq1_l1]
          ring
        have e2 : ℓ₂ * n₂ = q₁ * p₂ * ((ℓ₂ / p₂) * q₂ * n₂') := by
          conv_lhs => rw [← hn2_eq, ← Nat.mul_div_cancel' hp2_l2]
          ring
        rw [e1, e2]; push_cast; ring
      rw [hnum0, mul_zero] at hfact
      exact_mod_cast sub_eq_zero.mp hfact
    have hd_bound : d.natAbs ≤ dMax L M N / (q₁ * p₂) := by
      rw [Nat.le_div_iff_mul_le hqp_pos]
      unfold dMax
      rw [Nat.le_floor_iff (by positivity)]
      have hdiff_lt : |(mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℝ)| * ((q₁ * p₂ : ℕ) : ℝ) <
          (3 / 2 : ℝ) * (L : ℝ) * N := by
        have h1 : ((q₁ * p₂ : ℕ) : ℝ) * (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℝ) =
            ((ℓ₁ * n₁ : ℕ) : ℝ) - ((ℓ₂ * n₂ : ℕ) : ℝ) := by
          have h1Z : ((q₁ * p₂ : ℕ) : ℤ) * mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ =
              ((ℓ₁ * n₁ : ℕ) : ℤ) - ((ℓ₂ * n₂ : ℕ) : ℤ) := by
            unfold mNum
            have e1 : ℓ₁ * n₁ = q₁ * p₂ * ((ℓ₁ / q₁) * p₁ * n₁') := by
              conv_lhs => rw [← hn1_eq, ← Nat.mul_div_cancel' hq1_l1]
              ring
            have e2 : ℓ₂ * n₂ = q₁ * p₂ * ((ℓ₂ / p₂) * q₂ * n₂') := by
              conv_lhs => rw [← hn2_eq, ← Nat.mul_div_cancel' hp2_l2]
              ring
            rw [e1, e2]; push_cast; ring
          exact_mod_cast h1Z
        have hℓ1_lo : (L : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast (hA.2 ℓ₁ hℓ1_L).1
        have hℓ1_hi : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₁ hℓ1_L).2.1
        have hℓ2_lo : (L : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast (hA.2 ℓ₂ hℓ2_L).1
        have hℓ2_hi : (ℓ₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₂ hℓ2_L).2.1
        have hn1_lo : N / 2 < (n₁ : ℝ) := dyadic_gt_half hn1_dy
        have hn1_hi : (n₁ : ℝ) ≤ N := dyadic_le hN hn1_dy
        have hn2_lo : N / 2 < (n₂ : ℝ) := dyadic_gt_half hn2_dy
        have hn2_hi : (n₂ : ℝ) ≤ N := dyadic_le hN hn2_dy
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hA.1
        have hp1_lo : (L : ℝ) * (N / 2) < ((ℓ₁ * n₁ : ℕ) : ℝ) := by
          push_cast; nlinarith only [hℓ1_lo, hn1_lo, hL_pos, hN]
        have hp1_hi : ((ℓ₁ * n₁ : ℕ) : ℝ) ≤ 2 * (L : ℝ) * N := by
          push_cast; nlinarith only [hℓ1_hi, hn1_hi, hL_pos, hN]
        have hp2_lo : (L : ℝ) * (N / 2) < ((ℓ₂ * n₂ : ℕ) : ℝ) := by
          push_cast; nlinarith only [hℓ2_lo, hn2_lo, hL_pos, hN]
        have hp2_hi : ((ℓ₂ * n₂ : ℕ) : ℝ) ≤ 2 * (L : ℝ) * N := by
          push_cast; nlinarith only [hℓ2_hi, hn2_hi, hL_pos, hN]
        have habs : |((ℓ₁ * n₁ : ℕ) : ℝ) - ((ℓ₂ * n₂ : ℕ) : ℝ)| < (3 / 2 : ℝ) * (L : ℝ) * N := by
          rw [abs_lt]; constructor <;> linarith only [hp1_lo, hp1_hi, hp2_lo, hp2_hi]
        have h2 : |(mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℝ)| * ((q₁ * p₂ : ℕ) : ℝ) =
            |((ℓ₁ * n₁ : ℕ) : ℝ) - ((ℓ₂ * n₂ : ℕ) : ℝ)| := by
          symm
          rw [← h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg (q₁ * p₂)), mul_comm]
        linarith only [h2, habs]
      have hm_lo : M / 2 < (m : ℝ) := dyadic_gt_half hm_dy
      have hmd_abs : ((m : ℝ) * (d.natAbs : ℝ)) = |(mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℝ)| := by
        have h1 : (m : ℝ) * (d : ℝ) = (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℝ) := by exact_mod_cast hmd_eq
        rw [← h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h2 : |(d : ℝ)| = (d.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h2]
      have hprod : (M / 2) * ((d.natAbs * (q₁ * p₂) : ℕ) : ℝ) ≤
          |(mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℝ)| * ((q₁ * p₂ : ℕ) : ℝ) := by
        push_cast
        have hqp_nn : (0 : ℝ) ≤ (q₁ : ℝ) * (p₂ : ℝ) := by positivity
        have hd_nn : (0 : ℝ) ≤ (d.natAbs : ℝ) := Nat.cast_nonneg _
        have : (M / 2) * (d.natAbs : ℝ) ≤ (m : ℝ) * (d.natAbs : ℝ) :=
          mul_le_mul_of_nonneg_right hm_lo.le hd_nn
        rw [← hmd_abs]
        nlinarith only [this, hqp_nn]
      rw [le_div_iff₀ hM]
      linarith only [hprod, hdiff_lt]
    have hnum_div_d : mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ / d = (m : ℤ) := by
      rw [← hmd_eq, Int.mul_ediv_cancel _ hd_ne]
    have hmNat_eq : mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d = m := by
      unfold mNat; rw [hnum_div_d]; exact Int.toNat_natCast m
    have hvalM : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d := by
      refine ⟨hd_ne, ⟨(m : ℤ), by linarith only [hmd_eq]⟩, ?_, ?_, ?_, ?_⟩
      · rw [hnum_div_d]; exact_mod_cast hm_pos
      · rw [hnum_div_d, Int.toNat_natCast]; exact hm_dy
      · rw [hnum_div_d, Int.toNat_natCast]; exact hη_m
      · rw [hnum_div_d, Int.toNat_natCast]; exact (Nat.mod_modEq m (b * q₁ * p₂)).symm
    refine ⟨⟨(p₁, p₂, q₁, q₂), n₁', n₂', c, (ℓ₁, ℓ₂, d)⟩, ?_, ?_⟩
    · have hpq_mem : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_u p₁ ℓ₁ hℓ1_L hp1_l1,
          Finset.mem_product.mpr ⟨hmem_u p₂ ℓ₂ hℓ2_L hp2_l2,
          Finset.mem_product.mpr ⟨hmem_u q₁ ℓ₁ hℓ1_L hq1_l1, hmem_u q₂ ℓ₂ hℓ2_L hq2_l2⟩⟩⟩,
          ?_, ?_, hp1q1_cond, hp2q2_cond⟩
        · exact ((hcop_12.coprime_dvd_left hp1_l1).coprime_dvd_right hp2_l2).mul_right
            ((hcop_12.coprime_dvd_left hp1_l1).coprime_dvd_right hq2_l2) |>.mul_left
            (((hcop_12.coprime_dvd_left hq1_l1).coprime_dvd_right hp2_l2).mul_right
              ((hcop_12.coprime_dvd_left hq1_l1).coprime_dvd_right hq2_l2))
        · have hb_l1 : Nat.Coprime b ℓ₁ := (hcop_l1.coprime_mul_right_right.coprime_mul_left_right).symm
          have hb_l2 : Nat.Coprime b ℓ₂ := (hcop_l2.coprime_mul_right_right.coprime_mul_left_right).symm
          have hϑ_l1 : Nat.Coprime ϑ.natAbs ℓ₁ := (hcop_l1.coprime_mul_left_right).symm
          have hϑ_l2 : Nat.Coprime ϑ.natAbs ℓ₂ := (hcop_l2.coprime_mul_left_right).symm
          have h1 : Nat.Coprime (b * ϑ.natAbs) ℓ₁ := hb_l1.mul_left hϑ_l1
          have h2 : Nat.Coprime (b * ϑ.natAbs) ℓ₂ := hb_l2.mul_left hϑ_l2
          exact (((h1.coprime_dvd_right hp1_l1).mul_right (h2.coprime_dvd_right hp2_l2)).mul_right
            (h1.coprime_dvd_right hq1_l1)).mul_right (h2.coprime_dvd_right hq2_l2)
      have hn1'_mem : n₁' ∈ n1Set b N ϑ p₁ p₂ := by
        refine Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN (Nat.mul_pos hp1_pos hp2_pos)).mp (by rwa [hn1_eq]),
          hsq1.squarefree_of_dvd ⟨p₁ * p₂, by rw [mul_comm, hn1_eq]⟩, ?_⟩
        have hc_b : Nat.Coprime n₁' b :=
          (hcop_n1.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left ⟨p₁ * p₂, by rw [mul_comm, hn1_eq]⟩
        have hc_t : Nat.Coprime n₁' ϑ.natAbs :=
          (hcop_n1.coprime_mul_left_right).coprime_dvd_left ⟨p₁ * p₂, by rw [mul_comm, hn1_eq]⟩
        have hc_p12 : Nat.Coprime (p₁ * p₂) n₁' := squarefree_coprime_of_mul (hn1_eq.symm ▸ hsq1)
        exact ((hc_b.mul_right hc_t).mul_right hc_p12.symm.coprime_mul_right_right).mul_right
          hc_p12.symm.coprime_mul_left_right
      have hn2'_mem : n₂' ∈ n2Set b N q₁ q₂ n₁' := by
        refine Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN (Nat.mul_pos hq1_pos hq2_pos)).mp (by rwa [hn2_eq]), ?_⟩
        have hc_b : Nat.Coprime n₂' b :=
          (hcop_n2.coprime_mul_right_right.coprime_mul_left_right).coprime_dvd_left ⟨q₁ * q₂, by rw [mul_comm, hn2_eq]⟩
        have hc_q12 : Nat.Coprime (q₁ * q₂) n₂' := squarefree_coprime_of_mul (hn2_eq.symm ▸ hsq2)
        have hc_n1' : Nat.Coprime n₂' n₁' := by
          rw [hgcd_n1_eq, hgcd_n2_eq] at hcop_q; exact hcop_q.symm
        exact ((hc_b.mul_right hc_q12.symm.coprime_mul_right_right).mul_right
          hc_q12.symm.coprime_mul_left_right).mul_right hc_n1'
      have hc_mem : c ∈ cSet b q₁ p₂ := by
        have hmod_pos : 0 < b * q₁ * p₂ := Nat.mul_pos (Nat.mul_pos hb hq1_pos) hp2_pos
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hmod_pos), ?_⟩
        have hm_cop_bqp : Nat.Coprime m (b * q₁ * p₂) :=
          (hm_cop_b.mul_right ((hcop_l1.coprime_mul_right_right.coprime_mul_right_right).symm.coprime_dvd_right hq1_l1)).mul_right
            ((hcop_l2.coprime_mul_right_right.coprime_mul_right_right).symm.coprime_dvd_right hp2_l2)
        exact (modEq_coprime_iff (Nat.mod_modEq m (b * q₁ * p₂))).mpr hm_cop_bqp
      have hu_mem : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c := by
        unfold innerSet
        have hd_icc : -((dMax L M N / (q₁ * p₂) : ℕ) : ℤ) ≤ d ∧ d ≤ ((dMax L M N / (q₁ * p₂) : ℕ) : ℤ) := by
          have h1 : (d.natAbs : ℤ) ≤ ((dMax L M N / (q₁ * p₂) : ℕ) : ℤ) := by exact_mod_cast hd_bound
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hℓ1_L, Finset.mem_product.mpr ⟨hℓ2_L,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hd_icc, hd_ne⟩⟩⟩,
          hp1_l1, hq1_l1, hp2_l2, hq2_l2, ?_, hcop_12, hvalM⟩
        have hc_b : Nat.Coprime (ℓ₁ * ℓ₂) b :=
          (hcop_l1.coprime_mul_right_right.coprime_mul_left_right).mul_left
            (hcop_l2.coprime_mul_right_right.coprime_mul_left_right)
        have hc_t : Nat.Coprime (ℓ₁ * ℓ₂) ϑ.natAbs :=
          (hcop_l1.coprime_mul_left_right).mul_left (hcop_l2.coprime_mul_left_right)
        have hc_n1' : Nat.Coprime (ℓ₁ * ℓ₂) n₁' := by
          have := squarefree_div_gcd_coprime (k := ℓ₁ * ℓ₂) hsq1
          rwa [hgcd_n1_eq] at this
        have hc_n2' : Nat.Coprime (ℓ₁ * ℓ₂) n₂' := by
          have := squarefree_div_gcd_coprime (k := ℓ₁ * ℓ₂) hsq2
          rwa [hgcd_n2_eq] at this
        exact ((hc_b.mul_right hc_t).mul_right hc_n1').mul_right hc_n2'
      refine Finset.mem_sigma.mpr ⟨hpq_mem, Finset.mem_sigma.mpr ⟨hn1'_mem,
        Finset.mem_sigma.mpr ⟨hn2'_mem, Finset.mem_sigma.mpr ⟨hc_mem,
          Finset.mem_filter.mpr ⟨hu_mem, hn2_eq.symm ▸ hsq2,
            hn2_eq.symm ▸ hcop_n2.coprime_mul_left_right⟩⟩⟩⟩⟩
    · simp only [hmNat_eq, hn1_eq, hn2_eq, m, ℓ₁, ℓ₂, n₁, n₂]
  · intro x _; rfl

private lemma sum_beta_sq_quad_le (b L : ℕ) (N : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (β : ℕ → ℂ)
    (hN : 0 ≤ N) (hA : IsAmpSet L Lset)
    (D_max : ℝ) (hD_max : ∀ n ∈ dyadic N, ((Nat.divisors n).card : ℝ) ≤ D_max) :
    ∑ pq ∈ quadSet b Lset ϑ,
        (∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2) *
        (∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)), ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2) ≤
      D_max ^ 4 * (l2Norm (dyadic N) β) ^ 4 := by
  have hsingle : ∑ p1 ∈ Lset ∪ {1}, ∑ p2 ∈ Lset ∪ {1},
        ∑ k ∈ dyadic (N / ((p1 * p2 : ℕ) : ℝ)), ‖β (p1 * p2 * k)‖ ^ 2 ≤
      D_max ^ 2 * (l2Norm (dyadic N) β) ^ 2 := by
    have hpos_u : ∀ p ∈ Lset ∪ {1}, 1 ≤ p := by
      intro p hp
      rcases Finset.mem_union.mp hp with hL | h1
      · exact isAmpSet_pos hA hL
      · rw [Finset.mem_singleton.mp h1]
    have hrew : ∀ p1 ∈ Lset ∪ {1}, ∀ p2 ∈ Lset ∪ {1},
        ∑ k ∈ dyadic (N / ((p1 * p2 : ℕ) : ℝ)), ‖β (p1 * p2 * k)‖ ^ 2 =
        ∑ n ∈ dyadic N, if p1 * p2 ∣ n then ‖β n‖ ^ 2 else 0 := by
      intro p1 hp1 p2 hp2
      rw [← Finset.sum_filter]
      have hpp : 1 ≤ p1 * p2 := Nat.mul_pos (hpos_u p1 hp1) (hpos_u p2 hp2)
      refine Finset.sum_bij (fun k _ => p1 * p2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN hpp).mpr hk, dvd_mul_right _ _⟩
      · intro k1 _ k2 _ h; exact Nat.eq_of_mul_eq_mul_left hpp h
      · intro n hn
        obtain ⟨hndy, hdvd⟩ := Finset.mem_filter.mp hn
        refine ⟨n / (p1 * p2), (mul_mem_dyadic_iff hN hpp).mp (by rwa [Nat.mul_div_cancel' hdvd]),
          Nat.mul_div_cancel' hdvd⟩
      · intro _ _; rfl
    have h1 : ∑ p1 ∈ Lset ∪ {1}, ∑ p2 ∈ Lset ∪ {1},
          ∑ k ∈ dyadic (N / ((p1 * p2 : ℕ) : ℝ)), ‖β (p1 * p2 * k)‖ ^ 2 =
        ∑ n ∈ dyadic N, ‖β n‖ ^ 2 *
          (((Lset ∪ {1}) ×ˢ (Lset ∪ {1})).filter (fun p => p.1 * p.2 ∣ n)).card := by
      calc
        _ = ∑ p1 ∈ Lset ∪ {1}, ∑ p2 ∈ Lset ∪ {1}, ∑ n ∈ dyadic N,
              if p1 * p2 ∣ n then ‖β n‖ ^ 2 else 0 :=
            Finset.sum_congr rfl fun p1 hp1 => Finset.sum_congr rfl fun p2 hp2 => hrew p1 hp1 p2 hp2
        _ = ∑ p ∈ (Lset ∪ {1}) ×ˢ (Lset ∪ {1}), ∑ n ∈ dyadic N,
              if p.1 * p.2 ∣ n then ‖β n‖ ^ 2 else 0 := by rw [Finset.sum_product]
        _ = ∑ n ∈ dyadic N, ∑ p ∈ (Lset ∪ {1}) ×ˢ (Lset ∪ {1}),
              if p.1 * p.2 ∣ n then ‖β n‖ ^ 2 else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, l2Norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : 1 ≤ n := dyadic_pos hn
    have hsub : ((Lset ∪ {1}) ×ˢ (Lset ∪ {1})).filter (fun p => p.1 * p.2 ∣ n) ⊆
        n.divisors ×ˢ n.divisors := by
      intro p hp
      have hd := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right p.1 p.2).trans hd, by omega⟩,
         Nat.mem_divisors.mpr ⟨(dvd_mul_left p.2 p.1).trans hd, by omega⟩⟩
    have hcard_le : ((((Lset ∪ {1}) ×ˢ (Lset ∪ {1})).filter (fun p => p.1 * p.2 ∣ n)).card : ℝ) ≤
        D_max ^ 2 := by
      have hc1 : (((Lset ∪ {1}) ×ˢ (Lset ∪ {1})).filter (fun p => p.1 * p.2 ∣ n)).card ≤
          (n.divisors.card) ^ 2 := by
        have := Finset.card_le_card hsub
        rw [Finset.card_product, ← sq] at this
        exact this
      have hc2 : ((n.divisors.card : ℝ)) ^ 2 ≤ D_max ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hD_max n hn) 2
      exact (by exact_mod_cast hc1 : _ ≤ ((n.divisors.card : ℝ)) ^ 2).trans hc2
    rw [mul_comm (D_max ^ 2)]
    exact mul_le_mul_of_nonneg_left hcard_le (sq_nonneg _)
  let U := Lset ∪ {1}
  have hquad_sub : quadSet b Lset ϑ ⊆ U ×ˢ U ×ˢ U ×ˢ U := Finset.filter_subset _ _
  calc
    ∑ pq ∈ quadSet b Lset ϑ,
        (∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2) *
        (∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)), ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2)
      ≤ ∑ pq ∈ quadSet b Lset ϑ,
          (∑ n₁' ∈ dyadic (N / ((pq.1 * pq.2.1 : ℕ) : ℝ)), ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2) *
          (∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)), ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2) := by
        refine Finset.sum_le_sum fun pq _ => mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ pq ∈ U ×ˢ U ×ˢ U ×ˢ U,
          (∑ n₁' ∈ dyadic (N / ((pq.1 * pq.2.1 : ℕ) : ℝ)), ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2) *
          (∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)), ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hquad_sub fun _ _ _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ p1 ∈ U, ∑ p2 ∈ U, ∑ k ∈ dyadic (N / ((p1 * p2 : ℕ) : ℝ)), ‖β (p1 * p2 * k)‖ ^ 2) ^ 2 := by
        simp_rw [Finset.sum_product]
        rw [sq]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (D_max ^ 2 * (l2Norm (dyadic N) β) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) hsingle 2
    _ = D_max ^ 4 * (l2Norm (dyadic N) β) ^ 4 := by ring

lemma sumSb_sq_le_sum_sumTb (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hb : 1 ≤ b) (hM : 0 < M) (hN : 0 ≤ N)
    (hA : IsAmpSet L Lset) (hsupp : IsSquarefreeSupport b ϑ β)
    (D_max : ℝ) (hD_max : ∀ n ∈ dyadic N, ((Nat.divisors n).card : ℝ) ≤ D_max)
    (_hD_nn : 0 ≤ D_max) :
    ‖sumSb b η M N A Lset ϑ lam β ν‖ ^ 2 ≤
      D_max ^ 4 * (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 2 *
        ∑ pq ∈ quadSet b Lset ϑ,
          ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
            ‖sumTb b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2‖ := by
  classical
  rw [sumSb_eq_outer_inner b η L M N A Lset ϑ lam β ν hb hM hN hA hsupp]
  let S_out := (quadSet b Lset ϑ).sigma fun pq =>
    (n1Set b N ϑ pq.1 pq.2.1).sigma fun n₁' =>
    (n2Set b N pq.2.2.1 pq.2.2.2 n₁').sigma fun n₂' =>
    (cSet b pq.2.2.1 pq.2.1).sigma fun _ => dyadic A
  let f : (Σ pq : ℕ × ℕ × ℕ × ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun x =>
    let pq := x.1; let n₁' := x.2.1; let n₂' := x.2.2.1; let a₂ := x.2.2.2.2
    (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ)) *
      ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖
  let g : (Σ pq : ℕ × ℕ × ℕ × ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun x =>
    let pq := x.1; let n₁' := x.2.1; let n₂' := x.2.2.1; let c := x.2.2.2.1; let a₂ := x.2.2.2.2
    Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
      ‖innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖
  have hnorm_le : ‖∑ pq ∈ quadSet b Lset ϑ,
        ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1,
        ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
        ∑ c ∈ cSet b pq.2.2.1 pq.2.1,
        ∑ a₂ ∈ dyadic A,
          β (pq.1 * pq.2.1 * n₁') * starRingEnd ℂ (β (pq.2.2.1 * pq.2.2.2 * n₂') * ν a₂) *
            innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖ ≤
      ∑ x ∈ S_out, f x * g x := by
    dsimp only [S_out]
    simp_rw [Finset.sum_sigma]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pq hpq => ?_)
    have hpq_pos := quadSet_pos hA hpq
    have hbqp_pos : (0 : ℝ) < ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hb hpq_pos.2.2.1) hpq_pos.2.1
    have hsq_ne : Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr hbqp_pos).ne'
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
    dsimp only [f, g]
    rw [norm_mul, norm_mul, map_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have hcancel : Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
        (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ)) = 1 := by field_simp [hsq_ne]
    have hprod_eq : (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
          ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) *
        (Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
          ‖innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖) =
        (Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
          (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ))) *
        (‖β (pq.1 * pq.2.1 * n₁')‖ * (‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) *
          ‖innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖) := by ring
    rw [hprod_eq, hcancel, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_out f g
  have hsum_f : ∑ x ∈ S_out, (f x) ^ 2 ≤ D_max ^ 4 * (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 2 := by
    dsimp only [S_out, f]
    simp_rw [Finset.sum_sigma]
    have hstep1 : ∑ pq ∈ quadSet b Lset ϑ,
        ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1,
        ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
        ∑ _c ∈ cSet b pq.2.2.1 pq.2.1,
        ∑ a₂ ∈ dyadic A,
          (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
            ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) ^ 2 ≤
      (l2Norm (dyadic A) ν) ^ 2 *
        (∑ pq ∈ quadSet b Lset ϑ,
          (∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2) *
          (∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)), ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun pq hpq => ?_
      have hpq_pos := quadSet_pos hA hpq
      have hbqp_pos : (0 : ℝ) < ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hb hpq_pos.2.2.1) hpq_pos.2.1
      have hc_le : ((cSet b pq.2.2.1 pq.2.1).card : ℝ) ≤ ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) := by
        have : (cSet b pq.2.2.1 pq.2.1).card ≤ b * pq.2.2.1 * pq.2.1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have hpull : ∀ n₁' n₂',
          ∑ _c ∈ cSet b pq.2.2.1 pq.2.1, ∑ a₂ ∈ dyadic A,
            (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
              ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) ^ 2 ≤
          (l2Norm (dyadic A) ν) ^ 2 * ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2 := by
        intro n₁' n₂'
        have heq : ∑ _c ∈ cSet b pq.2.2.1 pq.2.1, ∑ a₂ ∈ dyadic A,
              (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
                ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) ^ 2 =
            (((cSet b pq.2.2.1 pq.2.1).card : ℝ) / ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ)) *
              ((l2Norm (dyadic A) ν) ^ 2 * ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, l2Norm_sq]
          have hinner : ∑ a₂ ∈ dyadic A,
                (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
                  ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) ^ 2 =
              ((1 / ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ)) *
                ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2) *
                ∑ a₂ ∈ dyadic A, ‖ν a₂‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            have hsq : (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ)) ^ 2 =
                1 / ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) := by
              rw [div_pow, one_pow, Real.sq_sqrt hbqp_pos.le]
            calc
              (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
                ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) ^ 2
                = (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ)) ^ 2 *
                  ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2 * ‖ν a₂‖ ^ 2 := by ring
              _ = _ := by rw [hsq]
          rw [hinner]; ring
        rw [heq]
        have hdiv : ((cSet b pq.2.2.1 pq.2.1).card : ℝ) / ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hbqp_pos).mpr hc_le
        have hnn : 0 ≤ (l2Norm (dyadic A) ν) ^ 2 * ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 *
            ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2 := by positivity
        nlinarith only [hdiv, hnn]
      calc
        ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
            ∑ _c ∈ cSet b pq.2.2.1 pq.2.1, ∑ a₂ ∈ dyadic A,
              (1 / Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
                ‖β (pq.1 * pq.2.1 * n₁')‖ * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ * ‖ν a₂‖) ^ 2
          ≤ ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
              (l2Norm (dyadic A) ν) ^ 2 * ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2 :=
            Finset.sum_le_sum fun n₁' _ => Finset.sum_le_sum fun n₂' _ => hpull n₁' n₂'
        _ ≤ ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)),
              (l2Norm (dyadic A) ν) ^ 2 * ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2 * ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2 :=
            Finset.sum_le_sum fun n₁' _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
        _ = (l2Norm (dyadic A) ν) ^ 2 *
            ((∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ‖β (pq.1 * pq.2.1 * n₁')‖ ^ 2) *
             (∑ n₂' ∈ dyadic (N / ((pq.2.2.1 * pq.2.2.2 : ℕ) : ℝ)), ‖β (pq.2.2.1 * pq.2.2.2 * n₂')‖ ^ 2)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₁' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₂' _ => by ring
    have hstep2 := sum_beta_sq_quad_le b L N Lset ϑ β hN hA D_max hD_max
    calc
      _ ≤ (l2Norm (dyadic A) ν) ^ 2 * (D_max ^ 4 * (l2Norm (dyadic N) β) ^ 4) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _))
      _ = D_max ^ 4 * (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 2 := by ring
  have hsum_g : ∑ x ∈ S_out, (g x) ^ 2 ≤
      ∑ pq ∈ quadSet b Lset ϑ,
        ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
          ‖sumTb b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2‖ := by
    dsimp only [S_out, g]
    simp_rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun pq _ => ?_
    have heq : ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
          ∑ c ∈ cSet b pq.2.2.1 pq.2.1, ∑ a₂ ∈ dyadic A,
            (Real.sqrt ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
              ‖innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖) ^ 2 =
        ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
          ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
            ∑ c ∈ cSet b pq.2.2.1 pq.2.1, ∑ a₂ ∈ dyadic A,
              ‖innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖ ^ 2 := by
      simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have htb := sum_norm_innerSum_sq_eq_sumTb b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2
    have hnn : 0 ≤ ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1, ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
        ∑ c ∈ cSet b pq.2.2.1 pq.2.1, ∑ a₂ ∈ dyadic A,
          ‖innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← htb, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hnorm_sq : ‖∑ pq ∈ quadSet b Lset ϑ,
        ∑ n₁' ∈ n1Set b N ϑ pq.1 pq.2.1,
        ∑ n₂' ∈ n2Set b N pq.2.2.1 pq.2.2.2 n₁',
        ∑ c ∈ cSet b pq.2.2.1 pq.2.1,
        ∑ a₂ ∈ dyadic A,
          β (pq.1 * pq.2.1 * n₁') * starRingEnd ℂ (β (pq.2.2.1 * pq.2.2.2 * n₂') * ν a₂) *
            innerSum b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 n₁' n₂' c a₂‖ ^ 2 ≤
      (∑ x ∈ S_out, f x * g x) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact hnorm_sq.trans (hcs.trans (mul_le_mul hsum_f hsum_g
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))

private lemma eC_phaseBC_split_left {b p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ a₁ : ℕ} {d ϑ : ℤ} {M : ℝ} {η : ℕ}
    (hb : 1 ≤ b) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hn₁' : 1 ≤ n₁')
    (hcop_bp2_p1n1 : Nat.Coprime (b * p₂) (p₁ * n₁'))
    (hc_cop : Nat.Coprime c (b * q₁ * p₂))
    (hcop_X_Y : Nat.Coprime ((ℓ₁ / q₁) * p₁ * n₁') ((ℓ₂ / p₂) * q₂ * n₂'))
    (hvalM : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d) :
    let m := mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d
    let lt2 := ℓ₂ / p₂
    eC (((ϑ * (a₁ : ℤ) * (invVal m (b * (p₁ * p₂ * n₁')) : ℤ) : ℤ) : ℝ) /
        ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)) =
      eC ((((ϑ * (a₁ : ℤ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℤ) : ℤ) : ℝ) / ((b * p₂ : ℕ) : ℝ)) -
          (((ϑ * d * (a₁ : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) : ℤ) : ℝ) / ((p₁ * n₁' : ℕ) : ℝ))) := by
  intro m lt2
  set lt1 := ℓ₁ / q₁
  have hm_pos : 1 ≤ m := dyadic_pos hvalM.2.2.2.1
  have hm_c : m ≡ c [MOD b * q₁ * p₂] := hvalM.2.2.2.2.2
  have hmd_eq : (m : ℤ) * d = ((lt1 * p₁ * n₁' : ℕ) : ℤ) - ((lt2 * q₂ * n₂' : ℕ) : ℤ) :=
    validM_mul_eq hvalM
  have hm_cop_bqp : Nat.Coprime m (b * q₁ * p₂) := (modEq_coprime_iff hm_c).mpr hc_cop
  have hm_cop_XY := (coprime_of_mul_eq_sub hcop_X_Y hmd_eq).1
  have hm_cop_bp2 : Nat.Coprime m (b * p₂) :=
    hm_cop_bqp.coprime_mul_right_right.coprime_mul_right_right.mul_right hm_cop_bqp.coprime_mul_left_right
  have hm_cop_p1n1 : Nat.Coprime m (p₁ * n₁') :=
    (hm_cop_XY.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right).mul_right
      (hm_cop_XY.coprime_mul_right_right.coprime_mul_left_right)
  have hbp2_pos : 1 ≤ b * p₂ := Nat.mul_pos hb hp₂
  have hp1n1_pos : 1 ≤ p₁ * n₁' := Nat.mul_pos hp₁ hn₁'
  have hmul_eq : b * (p₁ * p₂ * n₁') = (b * p₂) * (p₁ * n₁') := by ring
  rw [hmul_eq]
  obtain ⟨k₁, hk₁⟩ := crt_inv_split hm_pos hbp2_pos hp1n1_pos hcop_bp2_p1n1 (hm_cop_bp2.mul_right hm_cop_p1n1)
  have hm_c_bp2 : m ≡ c [MOD b * p₂] := hm_c.of_dvd (⟨q₁, by ring⟩)
  have hinv_bp2 : invVal (m * (p₁ * n₁')) (b * p₂) = invVal (c * (p₁ * n₁')) (b * p₂) :=
    invVal_eq_of_modEq (hm_c_bp2.mul_right (p₁ * n₁'))
  have hcop_l2q2n2_p1n1 : Nat.Coprime (lt2 * q₂ * n₂') (p₁ * n₁') :=
    ((hcop_X_Y.symm.coprime_mul_right_right).coprime_mul_left_right).mul_right
      (hcop_X_Y.symm.coprime_mul_left_right)
  have hcop_bp2l2_p1n1 : Nat.Coprime (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') := by
    have : b * p₂ * lt2 * q₂ * n₂' = (b * p₂) * (lt2 * q₂ * n₂') := by ring
    rw [this]; exact hcop_bp2_p1n1.mul_left hcop_l2q2n2_p1n1
  have hinv_p1n1 : (invVal (m * (b * p₂)) (p₁ * n₁') : ℤ) ≡
      -d * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
    have hcop_mbp2 : Nat.Coprime (m * (b * p₂)) (p₁ * n₁') := hm_cop_p1n1.mul_left hcop_bp2_p1n1
    have hmul_cong : ((m * (b * p₂) : ℕ) : ℤ) * (invVal (m * (b * p₂)) (p₁ * n₁') : ℤ) ≡
        ((m * (b * p₂) : ℕ) : ℤ) * (-d * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ))
          [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
      have hL : ((m * (b * p₂) : ℕ) : ℤ) * (invVal (m * (b * p₂)) (p₁ * n₁') : ℤ) ≡
          1 [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
        exact_mod_cast invVal_mul_modEq hp1n1_pos hcop_mbp2
      have hmd_cong : (m : ℤ) * d ≡ -((lt2 * q₂ * n₂' : ℕ) : ℤ) [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
        rw [hmd_eq, Int.modEq_iff_dvd]
        refine ⟨-(lt1 : ℤ), ?_⟩; push_cast; ring
      have hR1 : ((m * (b * p₂) : ℕ) : ℤ) * (-d * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ)) =
          (-((m : ℤ) * d)) * ((b * p₂ : ℕ) : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) := by
        push_cast; ring
      have hR2 : (-((m : ℤ) * d)) * ((b * p₂ : ℕ) : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) ≡
          ((b * p₂ * lt2 * q₂ * n₂' : ℕ) : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ)
            [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
        have hneg : -((m : ℤ) * d) ≡ ((lt2 * q₂ * n₂' : ℕ) : ℤ) [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
          simpa using hmd_cong.neg
        have := (hneg.mul_right ((b * p₂ : ℕ) : ℤ)).mul_right
          (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ)
        convert this using 1; push_cast; ring
      have hR3 : ((b * p₂ * lt2 * q₂ * n₂' : ℕ) : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) ≡
          1 [ZMOD ((p₁ * n₁' : ℕ) : ℤ)] := by
        exact_mod_cast invVal_mul_modEq hp1n1_pos hcop_bp2l2_p1n1
      exact hL.trans (hR3.symm.trans (hR2.symm.trans (by rw [hR1])))
    exact int_modEq_cancel_left hcop_mbp2 hmul_cong
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hinv_p1n1.symm
  apply eC_eq_of_int_sub (k := ϑ * (a₁ : ℤ) * (k₁ + z))
  have hzR : (invVal (m * (b * p₂)) (p₁ * n₁') : ℝ) -
      (-(d : ℝ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℝ)) =
      ((p₁ * n₁' : ℕ) : ℝ) * (z : ℝ) := by exact_mod_cast hz
  have hp1n1_0 : ((p₁ * n₁' : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiv_z : (invVal (m * (b * p₂)) (p₁ * n₁') : ℝ) / ((p₁ * n₁' : ℕ) : ℝ) =
      (-(d : ℝ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℝ)) / ((p₁ * n₁' : ℕ) : ℝ) + (z : ℝ) := by
    field_simp [hp1n1_0]; linarith only [hzR]
  rw [hinv_bp2] at hk₁
  have hk₁' : (invVal m ((b * p₂) * (p₁ * n₁')) : ℝ) / (((b * p₂) * (p₁ * n₁') : ℕ) : ℝ) =
      (invVal (c * (p₁ * n₁')) (b * p₂) : ℝ) / ((b * p₂ : ℕ) : ℝ) +
      (invVal (m * (b * p₂)) (p₁ * n₁') : ℝ) / ((p₁ * n₁' : ℕ) : ℝ) + (k₁ : ℝ) := by
    linarith only [hk₁]
  push_cast
  have hgoal : (ϑ : ℝ) * (a₁ : ℝ) *
      ((invVal m ((b * p₂) * (p₁ * n₁')) : ℝ) / (((b * p₂) * (p₁ * n₁') : ℕ) : ℝ)) =
    (ϑ : ℝ) * (a₁ : ℝ) * ((invVal (c * (p₁ * n₁')) (b * p₂) : ℝ) / ((b * p₂ : ℕ) : ℝ)) -
    (ϑ : ℝ) * (d : ℝ) * (a₁ : ℝ) * ((invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℝ) / ((p₁ * n₁' : ℕ) : ℝ)) +
    (ϑ : ℝ) * (a₁ : ℝ) * ((k₁ : ℝ) + (z : ℝ)) := by
    rw [hk₁', hdiv_z]; ring
  have hcast1 : ((b * p₂ * (p₁ * n₁') : ℕ) : ℝ) = (b : ℝ) * (p₂ : ℝ) * ((p₁ : ℝ) * (n₁' : ℝ)) := by
    push_cast; ring
  have hcast2 : ((b * p₂ : ℕ) : ℝ) = (b : ℝ) * (p₂ : ℝ) := by push_cast; ring
  have hcast3 : ((p₁ * n₁' : ℕ) : ℝ) = (p₁ : ℝ) * (n₁' : ℝ) := by push_cast; ring
  rw [hcast1, hcast2, hcast3] at hgoal
  have hmul_div1 : (ϑ : ℝ) * (a₁ : ℝ) * (invVal m (b * p₂ * (p₁ * n₁')) : ℝ) /
      ((b : ℝ) * (p₂ : ℝ) * ((p₁ : ℝ) * (n₁' : ℝ))) =
    (ϑ : ℝ) * (a₁ : ℝ) * ((invVal m (b * p₂ * (p₁ * n₁')) : ℝ) /
      ((b : ℝ) * (p₂ : ℝ) * ((p₁ : ℝ) * (n₁' : ℝ)))) := by ring
  have hmul_div2 : (ϑ : ℝ) * (a₁ : ℝ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℝ) / ((b : ℝ) * (p₂ : ℝ)) =
    (ϑ : ℝ) * (a₁ : ℝ) * ((invVal (c * (p₁ * n₁')) (b * p₂) : ℝ) / ((b : ℝ) * (p₂ : ℝ))) := by ring
  have hmul_div3 : (ϑ : ℝ) * (d : ℝ) * (a₁ : ℝ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℝ) /
      ((p₁ : ℝ) * (n₁' : ℝ)) =
    (ϑ : ℝ) * (d : ℝ) * (a₁ : ℝ) * ((invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℝ) /
      ((p₁ : ℝ) * (n₁' : ℝ))) := by ring
  linarith only [hgoal, hmul_div1, hmul_div2, hmul_div3]

private lemma eC_phaseBC_split_right {b p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ a₂ : ℕ} {d ϑ : ℤ} {M : ℝ} {η : ℕ}
    (hb : 1 ≤ b) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hn₂' : 1 ≤ n₂')
    (hcop_bq1_q2n2 : Nat.Coprime (b * q₁) (q₂ * n₂'))
    (hc_cop : Nat.Coprime c (b * q₁ * p₂))
    (hcop_X_Y : Nat.Coprime ((ℓ₁ / q₁) * p₁ * n₁') ((ℓ₂ / p₂) * q₂ * n₂'))
    (hvalM : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d) :
    let m := mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d
    let lt1 := ℓ₁ / q₁
    eC (((ϑ * (a₂ : ℤ) * (invVal m (b * (q₁ * q₂ * n₂')) : ℤ) : ℤ) : ℝ) /
        ((b * (q₁ * q₂ * n₂') : ℕ) : ℝ)) =
      eC ((((ϑ * (a₂ : ℤ) * (invVal (c * (q₂ * n₂')) (b * q₁) : ℤ) : ℤ) : ℝ) / ((b * q₁ : ℕ) : ℝ)) +
          (((ϑ * d * (a₂ : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ))) := by
  intro m lt1
  set lt2 := ℓ₂ / p₂
  have hm_pos : 1 ≤ m := dyadic_pos hvalM.2.2.2.1
  have hm_c : m ≡ c [MOD b * q₁ * p₂] := hvalM.2.2.2.2.2
  have hmd_eq : (m : ℤ) * d = ((lt1 * p₁ * n₁' : ℕ) : ℤ) - ((lt2 * q₂ * n₂' : ℕ) : ℤ) :=
    validM_mul_eq hvalM
  have hm_cop_bqp : Nat.Coprime m (b * q₁ * p₂) := (modEq_coprime_iff hm_c).mpr hc_cop
  have hm_cop_XY := (coprime_of_mul_eq_sub hcop_X_Y hmd_eq).1
  have hm_cop_bq1 : Nat.Coprime m (b * q₁) := hm_cop_bqp.coprime_mul_right_right
  have hm_cop_q2n2 : Nat.Coprime m (q₂ * n₂') :=
    (hm_cop_XY.coprime_mul_left_right.coprime_mul_right_right.coprime_mul_left_right).mul_right
      (hm_cop_XY.coprime_mul_left_right.coprime_mul_left_right)
  have hbq1_pos : 1 ≤ b * q₁ := Nat.mul_pos hb hq₁
  have hq2n2_pos : 1 ≤ q₂ * n₂' := Nat.mul_pos hq₂ hn₂'
  have hmul_eq : b * (q₁ * q₂ * n₂') = (b * q₁) * (q₂ * n₂') := by ring
  rw [hmul_eq]
  obtain ⟨k₂, hk₂⟩ := crt_inv_split hm_pos hbq1_pos hq2n2_pos hcop_bq1_q2n2 (hm_cop_bq1.mul_right hm_cop_q2n2)
  have hm_c_bq1 : m ≡ c [MOD b * q₁] := hm_c.of_dvd (dvd_mul_right (b * q₁) p₂)
  have hinv_bq1 : invVal (m * (q₂ * n₂')) (b * q₁) = invVal (c * (q₂ * n₂')) (b * q₁) :=
    invVal_eq_of_modEq (hm_c_bq1.mul_right (q₂ * n₂'))
  have hcop_l1p1n1_q2n2 : Nat.Coprime (lt1 * p₁ * n₁') (q₂ * n₂') :=
    (hcop_X_Y.coprime_mul_right_right.coprime_mul_left_right).mul_right
      (hcop_X_Y.coprime_mul_left_right)
  have hcop_bq1l1_q2n2 : Nat.Coprime (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') := by
    have : b * q₁ * lt1 * p₁ * n₁' = (b * q₁) * (lt1 * p₁ * n₁') := by ring
    rw [this]; exact hcop_bq1_q2n2.mul_left hcop_l1p1n1_q2n2
  have hinv_q2n2 : (invVal (m * (b * q₁)) (q₂ * n₂') : ℤ) ≡
      d * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) [ZMOD ((q₂ * n₂' : ℕ) : ℤ)] := by
    have hcop_mbq1 : Nat.Coprime (m * (b * q₁)) (q₂ * n₂') := hm_cop_q2n2.mul_left hcop_bq1_q2n2
    have hmul_cong : ((m * (b * q₁) : ℕ) : ℤ) * (invVal (m * (b * q₁)) (q₂ * n₂') : ℤ) ≡
        ((m * (b * q₁) : ℕ) : ℤ) * (d * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ))
          [ZMOD ((q₂ * n₂' : ℕ) : ℤ)] := by
      have hL : ((m * (b * q₁) : ℕ) : ℤ) * (invVal (m * (b * q₁)) (q₂ * n₂') : ℤ) ≡
          1 [ZMOD ((q₂ * n₂' : ℕ) : ℤ)] := by
        exact_mod_cast invVal_mul_modEq hq2n2_pos hcop_mbq1
      have hmd_cong : (m : ℤ) * d ≡ ((lt1 * p₁ * n₁' : ℕ) : ℤ) [ZMOD ((q₂ * n₂' : ℕ) : ℤ)] := by
        rw [hmd_eq, Int.modEq_iff_dvd]
        refine ⟨(lt2 : ℤ), ?_⟩; push_cast; ring
      have hR1 : ((m * (b * q₁) : ℕ) : ℤ) * (d * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ)) =
          ((m : ℤ) * d) * ((b * q₁ : ℕ) : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) := by
        push_cast; ring
      have hR2 : ((m : ℤ) * d) * ((b * q₁ : ℕ) : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) ≡
          ((b * q₁ * lt1 * p₁ * n₁' : ℕ) : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ)
            [ZMOD ((q₂ * n₂' : ℕ) : ℤ)] := by
        have := (hmd_cong.mul_right ((b * q₁ : ℕ) : ℤ)).mul_right
          (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ)
        convert this using 1; push_cast; ring
      have hR3 : ((b * q₁ * lt1 * p₁ * n₁' : ℕ) : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) ≡
          1 [ZMOD ((q₂ * n₂' : ℕ) : ℤ)] := by
        exact_mod_cast invVal_mul_modEq hq2n2_pos hcop_bq1l1_q2n2
      exact hL.trans (hR3.symm.trans (hR2.symm.trans (by rw [hR1])))
    exact int_modEq_cancel_left hcop_mbq1 hmul_cong
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hinv_q2n2.symm
  apply eC_eq_of_int_sub (k := ϑ * (a₂ : ℤ) * (k₂ + z))
  have hzR : (invVal (m * (b * q₁)) (q₂ * n₂') : ℝ) -
      ((d : ℝ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℝ)) =
      ((q₂ * n₂' : ℕ) : ℝ) * (z : ℝ) := by exact_mod_cast hz
  have hq2n2_0 : ((q₂ * n₂' : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiv_z : (invVal (m * (b * q₁)) (q₂ * n₂') : ℝ) / ((q₂ * n₂' : ℕ) : ℝ) =
      ((d : ℝ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℝ)) / ((q₂ * n₂' : ℕ) : ℝ) + (z : ℝ) := by
    field_simp [hq2n2_0]; linarith only [hzR]
  rw [hinv_bq1] at hk₂
  have hk₂' : (invVal m ((b * q₁) * (q₂ * n₂')) : ℝ) / (((b * q₁) * (q₂ * n₂') : ℕ) : ℝ) =
      (invVal (c * (q₂ * n₂')) (b * q₁) : ℝ) / ((b * q₁ : ℕ) : ℝ) +
      (invVal (m * (b * q₁)) (q₂ * n₂') : ℝ) / ((q₂ * n₂' : ℕ) : ℝ) + (k₂ : ℝ) := by
    linarith only [hk₂]
  push_cast
  have hgoal : (ϑ : ℝ) * (a₂ : ℝ) *
      ((invVal m ((b * q₁) * (q₂ * n₂')) : ℝ) / (((b * q₁) * (q₂ * n₂') : ℕ) : ℝ)) =
    (ϑ : ℝ) * (a₂ : ℝ) * ((invVal (c * (q₂ * n₂')) (b * q₁) : ℝ) / ((b * q₁ : ℕ) : ℝ)) +
    (ϑ : ℝ) * (d : ℝ) * (a₂ : ℝ) * ((invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) +
    (ϑ : ℝ) * (a₂ : ℝ) * ((k₂ : ℝ) + (z : ℝ)) := by
    rw [hk₂', hdiv_z]; ring
  have hcast1 : ((b * q₁ * (q₂ * n₂') : ℕ) : ℝ) = (b : ℝ) * (q₁ : ℝ) * ((q₂ : ℝ) * (n₂' : ℝ)) := by
    push_cast; ring
  have hcast2 : ((b * q₁ : ℕ) : ℝ) = (b : ℝ) * (q₁ : ℝ) := by push_cast; ring
  have hcast3 : ((q₂ * n₂' : ℕ) : ℝ) = (q₂ : ℝ) * (n₂' : ℝ) := by push_cast; ring
  rw [hcast1, hcast2, hcast3] at hgoal
  have hmul_div1 : (ϑ : ℝ) * (a₂ : ℝ) * (invVal m (b * q₁ * (q₂ * n₂')) : ℝ) /
      ((b : ℝ) * (q₁ : ℝ) * ((q₂ : ℝ) * (n₂' : ℝ))) =
    (ϑ : ℝ) * (a₂ : ℝ) * ((invVal m (b * q₁ * (q₂ * n₂')) : ℝ) /
      ((b : ℝ) * (q₁ : ℝ) * ((q₂ : ℝ) * (n₂' : ℝ)))) := by ring
  have hmul_div2 : (ϑ : ℝ) * (a₂ : ℝ) * (invVal (c * (q₂ * n₂')) (b * q₁) : ℝ) / ((b : ℝ) * (q₁ : ℝ)) =
    (ϑ : ℝ) * (a₂ : ℝ) * ((invVal (c * (q₂ * n₂')) (b * q₁) : ℝ) / ((b : ℝ) * (q₁ : ℝ))) := by ring
  have hmul_div3 : (ϑ : ℝ) * (d : ℝ) * (a₂ : ℝ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℝ) /
      ((q₂ : ℝ) * (n₂' : ℝ)) =
    (ϑ : ℝ) * (d : ℝ) * (a₂ : ℝ) * ((invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℝ) /
      ((q₂ : ℝ) * (n₂' : ℝ))) := by ring
  linarith only [hgoal, hmul_div1, hmul_div2, hmul_div3]

private lemma eC_phase_alg {X₁ X₂ Y₁ Y₂ A₁ B₁ A₂ B₂ : ℝ}
    (h1 : eC X₁ = eC (A₁ - B₁)) (h2 : eC X₂ = eC (A₂ + B₂)) :
    eC ((X₁ + Y₁) - (X₂ + Y₂)) = eC (A₁ - A₂ - B₁ - B₂) * eC (Y₁ - Y₂) := by
  have hre : (X₁ + Y₁) - (X₂ + Y₂) = (X₁ - X₂) + (Y₁ - Y₂) := by ring
  rw [hre, eC_add, eC_sub, h1, eC_neg, h2, ← eC_neg, ← eC_add]
  congr 1; apply congrArg eC; ring

lemma eC_phaseBC_split {b p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ a₁ a₂ : ℕ} {d ϑ : ℤ} {M lam : ℝ} {η : ℕ}
    (hb : 1 ≤ b) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hn₁' : 1 ≤ n₁') (hn₂' : 1 ≤ n₂')
    (hcop_bp2_p1n1 : Nat.Coprime (b * p₂) (p₁ * n₁'))
    (hcop_bq1_q2n2 : Nat.Coprime (b * q₁) (q₂ * n₂'))
    (hc_cop : Nat.Coprime c (b * q₁ * p₂))
    (hcop_X_Y : Nat.Coprime ((ℓ₁ / q₁) * p₁ * n₁') ((ℓ₂ / p₂) * q₂ * n₂'))
    (hvalM : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d) :
    let m := mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d
    let lt1 := ℓ₁ / q₁
    let lt2 := ℓ₂ / p₂
    eC (phaseDiff b m (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam) =
      eC ((((ϑ * (a₁ : ℤ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℤ) : ℤ) : ℝ) / ((b * p₂ : ℕ) : ℝ)) -
          (((ϑ * (a₂ : ℤ) * (invVal (c * (q₂ * n₂')) (b * q₁) : ℤ) : ℤ) : ℝ) / ((b * q₁ : ℕ) : ℝ)) -
          (((ϑ * d * (a₁ : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) : ℤ) : ℝ) / ((p₁ * n₁' : ℕ) : ℝ)) -
          (((ϑ * d * (a₂ : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ))) *
      eC (lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * (q₁ * q₂ * n₂') : ℕ) : ℝ))) := by
  intro m lt1 lt2
  have hsplit1 := eC_phaseBC_split_left (a₁ := a₁) (ϑ := ϑ) hb hp₁ hp₂ hn₁' hcop_bp2_p1n1 hc_cop hcop_X_Y hvalM
  have hsplit2 := eC_phaseBC_split_right (a₂ := a₂) (ϑ := ϑ) hb hq₁ hq₂ hn₂' hcop_bq1_q2n2 hc_cop hcop_X_Y hvalM
  exact eC_phase_alg hsplit1 hsplit2

end BettinChandee
