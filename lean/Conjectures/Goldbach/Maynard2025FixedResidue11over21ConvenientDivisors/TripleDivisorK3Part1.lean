import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorFSum
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCorrelation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCompletion




















namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset
open scoped BigOperators ComplexConjugate Classical

noncomputable section



lemma sum_gcd_Icc_le (Q D : ℕ) (hD : 1 ≤ D) :
    (∑ q ∈ Finset.Icc 1 Q, (Nat.gcd D q : ℝ)) ≤ (Q : ℝ) * (D.divisors.card : ℝ) := by
  have hmaps : ∀ q ∈ Finset.Icc 1 Q, Nat.gcd D q ∈ D.divisors := fun q _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left D q, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    (∑ d ∈ D.divisors, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd D q = d), (Nat.gcd D q : ℝ))
      ≤ ∑ d ∈ D.divisors, (Q : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        have hconst : (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd D q = d), (Nat.gcd D q : ℝ)) =
            (((Finset.Icc 1 Q).filter (fun q => Nat.gcd D q = d)).card : ℝ) * (d : ℝ) := by
          rw [sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2], sum_const, nsmul_eq_mul]
        rw [hconst]
        have hsub : (Finset.Icc 1 Q).filter (fun q => Nat.gcd D q = d) ⊆
            (Finset.Icc 1 (Q / d)).image (fun m => d * m) := by
          intro q hq
          obtain ⟨hqI, hgcd⟩ := mem_filter.mp hq
          obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqI
          have hdq : d ∣ q := hgcd ▸ Nat.gcd_dvd_right D q
          refine mem_image.mpr ⟨q / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd_pos,
            Nat.div_le_div_right hqQ⟩, Nat.mul_div_cancel' hdq⟩
        have hcard : ((Finset.Icc 1 Q).filter (fun q => Nat.gcd D q = d)).card ≤ Q / d :=
          (card_le_card hsub).trans (card_image_le.trans (by simp))
        have hmul_le : (((Finset.Icc 1 Q).filter (fun q => Nat.gcd D q = d)).card : ℝ) * (d : ℝ) ≤
            ((Q / d : ℕ) : ℝ) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg d)
        exact hmul_le.trans (by exact_mod_cast Nat.div_mul_le_self Q d)
    _ = (Q : ℝ) * (D.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

lemma sum_pair_gcd_Icc_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R, (Nat.gcd r₁ r₂ : ℝ)) ≤
      (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 1) := by
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R, Nat.gcd p.1 p.2 ∈ Finset.Icc 1 R := by
    rintro ⟨r₁, r₂⟩ hp
    obtain ⟨h1, _⟩ := mem_product.mp hp
    obtain ⟨h1lo, h1hi⟩ := mem_Icc.mp h1
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r₂ (by omega), (Nat.gcd_le_left r₂ (by omega)).trans h1hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    (∑ g ∈ Finset.Icc 1 R, ∑ p ∈ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => Nat.gcd p.1 p.2 = g),
        (Nat.gcd p.1 p.2 : ℝ))
      ≤ ∑ g ∈ Finset.Icc 1 R, (R : ℝ) ^ 2 / (g : ℝ) := by
        refine sum_le_sum fun g hg => ?_
        have hg_pos : 0 < g := (mem_Icc.mp hg).1
        have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        have hconst : (∑ p ∈ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => Nat.gcd p.1 p.2 = g),
              (Nat.gcd p.1 p.2 : ℝ)) =
            (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℝ) * (g : ℝ) := by
          rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], sum_const, nsmul_eq_mul]
        rw [hconst]
        have hsub : (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => Nat.gcd p.1 p.2 = g) ⊆
            (Finset.Icc 1 (R / g) ×ˢ Finset.Icc 1 (R / g)).image (fun m => (g * m.1, g * m.2)) := by
          rintro ⟨r₁, r₂⟩ hp
          obtain ⟨hprod, hgcd⟩ := mem_filter.mp hp
          obtain ⟨h1, h2⟩ := mem_product.mp hprod
          obtain ⟨h1lo, h1hi⟩ := mem_Icc.mp h1
          obtain ⟨h2lo, h2hi⟩ := mem_Icc.mp h2
          have hg1 : g ∣ r₁ := hgcd ▸ Nat.gcd_dvd_left r₁ r₂
          have hg2 : g ∣ r₂ := hgcd ▸ Nat.gcd_dvd_right r₁ r₂
          exact mem_image.mpr ⟨(r₁ / g, r₂ / g), mem_product.mpr
            ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg1) hg_pos, Nat.div_le_div_right h1hi⟩,
             mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg2) hg_pos, Nat.div_le_div_right h2hi⟩⟩,
            Prod.ext (Nat.mul_div_cancel' hg1) (Nat.mul_div_cancel' hg2)⟩
        have hcard : ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => Nat.gcd p.1 p.2 = g)).card ≤
            (R / g) * (R / g) :=
          (card_le_card hsub).trans (card_image_le.trans (by simp [card_product]))
        have hdiv_le : ((R / g : ℕ) : ℝ) ≤ (R : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ hgR]; exact_mod_cast Nat.div_mul_le_self R g
        calc
          (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℝ) * (g : ℝ)
            ≤ (((R / g : ℕ) : ℝ) * ((R / g : ℕ) : ℝ)) * (g : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg g)
          _ ≤ (((R : ℝ) / (g : ℝ)) * ((R : ℝ) / (g : ℝ))) * (g : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hdiv_le hdiv_le (Nat.cast_nonneg _) (by positivity))
                (Nat.cast_nonneg g)
          _ = (R : ℝ) ^ 2 / (g : ℝ) := by field_simp [hgR.ne']
    _ = (R : ℝ) ^ 2 * ∑ g ∈ Finset.Icc 1 R, (1 : ℝ) / (g : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ (R : ℝ) ^ 2 * (Real.log (R : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log_add_one hR) (by positivity)

lemma card_cube_triple_eq_le {R H₃ M_max V : ℕ} (hV : 1 ≤ V) :
    (((Finset.Icc 1 R ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 M_max)).filter
        (fun p => p.1 ^ 3 * p.2.1 * p.2.2 = V)).card : ℝ) ≤ (V.divisors.card : ℝ) ^ 2 := by
  have hcard : ((Finset.Icc 1 R ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 M_max)).filter
      (fun p => p.1 ^ 3 * p.2.1 * p.2.2 = V)).card ≤ (V.divisors ×ˢ V.divisors).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1)) ?_ ?_
    · rintro ⟨r₂, ⟨k₃, m₂⟩⟩ hp
      have heq : r₂ ^ 3 * k₃ * m₂ = V := (mem_filter.mp hp).2
      have hr2 : r₂ ∣ V := ⟨r₂ ^ 2 * k₃ * m₂, by linarith [heq]⟩
      have hk3 : k₃ ∣ V := ⟨r₂ ^ 3 * m₂, by linarith [heq]⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hr2, by omega⟩, Nat.mem_divisors.mpr ⟨hk3, by omega⟩⟩
    · rintro ⟨r₁, ⟨k₁, m₁⟩⟩ hp₁ ⟨r₂, ⟨k₂, m₂⟩⟩ hp₂ hpair
      have hr : r₁ = r₂ := congrArg Prod.fst hpair
      have hk : k₁ = k₂ := congrArg Prod.snd hpair
      subst hr; subst hk
      have hr_pos : 0 < r₁ := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp₁).1).1).1
      have hk_pos : 0 < k₁ := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp₁).1).2).1).1
      have hprod_pos : 0 < r₁ ^ 3 * k₁ := Nat.mul_pos (pow_pos hr_pos 3) hk_pos
      have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hprod_pos
        ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)
      subst hm; rfl
  rw [card_product] at hcard
  have hR : (((Finset.Icc 1 R ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 M_max)).filter
      (fun p => p.1 ^ 3 * p.2.1 * p.2.2 = V)).card : ℝ) ≤
      (V.divisors.card : ℝ) * (V.divisors.card : ℝ) := by exact_mod_cast hcard
  linarith [sq (V.divisors.card : ℝ)]

lemma card_pair_mul_eq_le_divisors (H₁ H₂ h : ℕ) (hh : 1 ≤ h) :
    (((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => p.1 * p.2 = h)).card : ℝ) ≤
      (h.divisors.card : ℝ) := by
  have hcard : ((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => p.1 * p.2 = h)).card ≤
      h.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · rintro ⟨k₁, k₂⟩ hp
      exact Nat.mem_divisors.mpr ⟨⟨k₂, (mem_filter.mp hp).2.symm⟩, by omega⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ ha
      dsimp only at ha; subst ha
      have ha_pos : 0 < a₁ := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp₁).1).1).1
      have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha_pos
        ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)
      subst hb; rfl
  exact_mod_cast hcard

private lemma isUnit_intCast_cop {q : ℕ} [NeZero q] {a : ℤ} (ha : Nat.Coprime a.natAbs q) :
    IsUnit (a : ZMod q) := by
  have hu : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr ha
  rcases Int.natAbs_eq a with h | h
  · have hcast : (a : ZMod q) = (a.natAbs : ZMod q) := by conv_lhs => rw [h]; exact Int.cast_natCast _
    exact hcast ▸ hu
  · have hcast : (a : ZMod q) = -(a.natAbs : ZMod q) := by
      conv_lhs => rw [h]; simp only [Int.cast_neg, Int.cast_natCast]
    exact hcast ▸ hu.neg

private lemma int_gcd_eq_of_zmod_eq {q : ℕ} [NeZero q] {x y : ℤ}
    (hxy : (x : ZMod q) = (y : ZMod q)) : Int.gcd x q = Int.gcd y q := by
  have hdvd : (q : ℤ) ∣ x - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hxy, sub_self]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd]
    have hx : ((Int.gcd x q : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left x (q : ℤ)
    have hq : ((Int.gcd x q : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hsub : y = x - (x - y) := by ring
    rw [hsub]; exact dvd_sub hx (hq.trans hdvd)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd]
    have hy : ((Int.gcd y q : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y (q : ℤ)
    have hq : ((Int.gcd y q : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hadd : x = y + (x - y) := by ring
    rw [hadd]; exact dvd_add hy (hq.trans hdvd)




lemma gcd_delta_le_mul {q r₁ r₂ m₁ m₂ k₃ k₃' f₂ : ℕ} {f₁ : ℤ}
    [NeZero q] [NeZero r₁] [NeZero r₂] [NeZero (r₁ * q)] [NeZero (r₂ * q)]
    (hqr₁ : Nat.Coprime q r₁)
    (hqf : Nat.Coprime q (f₁.natAbs * f₂)) (hr₁f : Nat.Coprime r₁ (f₁.natAbs * f₂))
    (hr₂f : Nat.Coprime r₂ (f₁.natAbs * f₂))
    (hm₁ : Nat.Coprime m₁ (q * r₁)) (hm₂ : Nat.Coprime m₂ (q * r₂))
    (hk₃ : Nat.Coprime k₃ (q * r₁)) (hk₃' : Nat.Coprime k₃' (q * r₂)) :
    let A₁ : ZMod (r₁ * q) :=
      (f₁ : ZMod (r₁ * q)) * (k₃ : ZMod (r₁ * q)) * ((m₁ : ZMod (r₁ * q)) * (f₂ : ZMod (r₁ * q)))⁻¹
    let A₂ : ZMod (r₂ * q) :=
      (f₁ : ZMod (r₂ * q)) * (k₃' : ZMod (r₂ * q)) * ((m₂ : ZMod (r₂ * q)) * (f₂ : ZMod (r₂ * q)))⁻¹
    let a₁ : ℤ := (A₁.val : ℤ)
    let a₂ : ℤ := (A₂.val : ℤ)
    let g := Nat.gcd r₁ r₂
    let Δ : ℤ := a₂ * ((r₁ / g : ℕ) : ℤ) ^ 3 - a₁ * ((r₂ / g : ℕ) : ℤ) ^ 3
    let D : ℤ := ((r₁ ^ 3 * k₃' * m₁ : ℕ) : ℤ) - ((r₂ ^ 3 * k₃ * m₂ : ℕ) : ℤ)
    Nat.Coprime a₁.natAbs (r₁ * q) ∧ Nat.Coprime a₂.natAbs (r₂ * q) ∧
      Int.gcd Δ (q * g) ≤ Int.gcd D q * g := by
  intro A₁ A₂ a₁ a₂ g Δ D
  have hcop_f1_q : Nat.Coprime f₁.natAbs q := (hqf.coprime_dvd_right (dvd_mul_right _ _)).symm
  have hcop_f2_q : Nat.Coprime f₂ q := (hqf.coprime_dvd_right (dvd_mul_left _ _)).symm
  have hcop_f1_r1 : Nat.Coprime f₁.natAbs r₁ := (hr₁f.coprime_dvd_right (dvd_mul_right _ _)).symm
  have hcop_f2_r1 : Nat.Coprime f₂ r₁ := (hr₁f.coprime_dvd_right (dvd_mul_left _ _)).symm
  have hcop_f1_r2 : Nat.Coprime f₁.natAbs r₂ := (hr₂f.coprime_dvd_right (dvd_mul_right _ _)).symm
  have hcop_f2_r2 : Nat.Coprime f₂ r₂ := (hr₂f.coprime_dvd_right (dvd_mul_left _ _)).symm
  have hm1_rq : Nat.Coprime m₁ (r₁ * q) := Nat.mul_comm q r₁ ▸ hm₁
  have hm2_rq : Nat.Coprime m₂ (r₂ * q) := Nat.mul_comm q r₂ ▸ hm₂
  have hk3_rq : Nat.Coprime k₃ (r₁ * q) := Nat.mul_comm q r₁ ▸ hk₃
  have hk3'_rq : Nat.Coprime k₃' (r₂ * q) := Nat.mul_comm q r₂ ▸ hk₃'
  have hmf1_cop : Nat.Coprime (m₁ * f₂) (r₁ * q) := hm1_rq.mul_left (hcop_f2_r1.mul_right hcop_f2_q)
  have hmf2_cop : Nat.Coprime (m₂ * f₂) (r₂ * q) := hm2_rq.mul_left (hcop_f2_r2.mul_right hcop_f2_q)
  have hA1_u : IsUnit A₁ := by
    have h1 : IsUnit (f₁ : ZMod (r₁ * q)) := isUnit_intCast_cop (hcop_f1_r1.mul_right hcop_f1_q)
    have h2 : IsUnit (k₃ : ZMod (r₁ * q)) := (ZMod.isUnit_iff_coprime _ _).mpr hk3_rq
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (m₁ * f₂) (r₁ * q)).mpr hmf1_cop
    dsimp only [A₁]; rw [← Nat.cast_mul, ← hu, ZMod.inv_coe_unit]
    exact (h1.mul h2).mul u⁻¹.isUnit
  have hA2_u : IsUnit A₂ := by
    have h1 : IsUnit (f₁ : ZMod (r₂ * q)) := isUnit_intCast_cop (hcop_f1_r2.mul_right hcop_f1_q)
    have h2 : IsUnit (k₃' : ZMod (r₂ * q)) := (ZMod.isUnit_iff_coprime _ _).mpr hk3'_rq
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (m₂ * f₂) (r₂ * q)).mpr hmf2_cop
    dsimp only [A₂]; rw [← Nat.cast_mul, ← hu, ZMod.inv_coe_unit]
    exact (h1.mul h2).mul u⁻¹.isUnit
  have ha1_cop : Nat.Coprime a₁.natAbs (r₁ * q) := by
    have : IsUnit (a₁.natAbs : ZMod (r₁ * q)) := by
      simpa only [a₁, Int.natAbs_natCast, ZMod.natCast_zmod_val] using hA1_u
    exact (ZMod.isUnit_iff_coprime _ _).mp this
  have ha2_cop : Nat.Coprime a₂.natAbs (r₂ * q) := by
    have : IsUnit (a₂.natAbs : ZMod (r₂ * q)) := by
      simpa only [a₂, Int.natAbs_natCast, ZMod.natCast_zmod_val] using hA2_u
    exact (ZMod.isUnit_iff_coprime _ _).mp this
  refine ⟨ha1_cop, ha2_cop, ?_⟩

  have hqg : Nat.Coprime q g := hqr₁.coprime_dvd_right (Nat.gcd_dvd_left r₁ r₂)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r₂ (NeZero.pos r₁)
  have hfac : Int.gcd Δ (q * g) = Int.gcd Δ q * Int.gcd Δ g := by
    change Nat.gcd Δ.natAbs (q * g) = Nat.gcd Δ.natAbs q * Nat.gcd Δ.natAbs g
    refine Nat.dvd_antisymm ?_ ?_
    · have h1 : Nat.gcd Δ.natAbs (q * g) ∣ Nat.gcd Δ.natAbs q * g := by
        have hq1 : Nat.gcd Δ.natAbs (q * g) ∣ Δ.natAbs * g := (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
        have hq2 : Nat.gcd Δ.natAbs (q * g) ∣ q * g := Nat.gcd_dvd_right _ _
        simpa only [Nat.gcd_mul_right] using Nat.dvd_gcd hq1 hq2
      have h2 : Nat.gcd Δ.natAbs (q * g) ∣ Nat.gcd Δ.natAbs q * Δ.natAbs :=
        (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
      simpa only [Nat.gcd_mul_left, Nat.gcd_comm g Δ.natAbs] using Nat.dvd_gcd h2 h1
    · have hcop : Nat.Coprime (Nat.gcd Δ.natAbs q) (Nat.gcd Δ.natAbs g) :=
        (hqg.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd (hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hdg_le : Int.gcd Δ g ≤ g := Nat.gcd_le_right Δ.natAbs hg_pos

  have hgcd_eq : Int.gcd Δ q = Int.gcd D q := by
    have hmul_a1 : ((m₁ * f₂ : ℕ) : ZMod q) * (a₁ : ZMod q) = (f₁ : ZMod q) * (k₃ : ZMod q) := by
      have hbig : ((m₁ * f₂ : ℕ) : ZMod (r₁ * q)) * (a₁ : ZMod (r₁ * q)) =
          (f₁ : ZMod (r₁ * q)) * (k₃ : ZMod (r₁ * q)) := by
        have ha1_eq : (a₁ : ZMod (r₁ * q)) = A₁ := by simp [a₁]
        rw [ha1_eq]
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (m₁ * f₂) (r₁ * q)).mpr hmf1_cop
        dsimp only [A₁]; rw [← Nat.cast_mul, ← hu, ZMod.inv_coe_unit]
        have hcan : (u : ZMod (r₁ * q)) * ((u⁻¹ : (ZMod (r₁ * q))ˣ) : ZMod (r₁ * q)) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc
          (u : ZMod (r₁ * q)) * ((f₁ : ZMod (r₁ * q)) * (k₃ : ZMod (r₁ * q)) *
              ((u⁻¹ : (ZMod (r₁ * q))ˣ) : ZMod (r₁ * q)))
            = (f₁ : ZMod (r₁ * q)) * (k₃ : ZMod (r₁ * q)) *
                ((u : ZMod (r₁ * q)) * ((u⁻¹ : (ZMod (r₁ * q))ˣ) : ZMod (r₁ * q))) := by ring
          _ = _ := by rw [hcan, mul_one]
      have hcast := congrArg (ZMod.castHom (dvd_mul_left q r₁) (ZMod q)) hbig
      simpa only [map_mul, map_natCast, map_intCast] using hcast
    have hmul_a2 : ((m₂ * f₂ : ℕ) : ZMod q) * (a₂ : ZMod q) = (f₁ : ZMod q) * (k₃' : ZMod q) := by
      have hbig : ((m₂ * f₂ : ℕ) : ZMod (r₂ * q)) * (a₂ : ZMod (r₂ * q)) =
          (f₁ : ZMod (r₂ * q)) * (k₃' : ZMod (r₂ * q)) := by
        have ha2_eq : (a₂ : ZMod (r₂ * q)) = A₂ := by simp [a₂]
        rw [ha2_eq]
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (m₂ * f₂) (r₂ * q)).mpr hmf2_cop
        dsimp only [A₂]; rw [← Nat.cast_mul, ← hu, ZMod.inv_coe_unit]
        have hcan : (u : ZMod (r₂ * q)) * ((u⁻¹ : (ZMod (r₂ * q))ˣ) : ZMod (r₂ * q)) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc
          (u : ZMod (r₂ * q)) * ((f₁ : ZMod (r₂ * q)) * (k₃' : ZMod (r₂ * q)) *
              ((u⁻¹ : (ZMod (r₂ * q))ˣ) : ZMod (r₂ * q)))
            = (f₁ : ZMod (r₂ * q)) * (k₃' : ZMod (r₂ * q)) *
                ((u : ZMod (r₂ * q)) * ((u⁻¹ : (ZMod (r₂ * q))ˣ) : ZMod (r₂ * q))) := by ring
          _ = _ := by rw [hcan, mul_one]
      have hcast := congrArg (ZMod.castHom (dvd_mul_left q r₂) (ZMod q)) hbig
      simpa only [map_mul, map_natCast, map_intCast] using hcast
    let U : ℕ := g ^ 3 * m₁ * m₂ * f₂
    have hU_cop : Nat.Coprime U q := by
      have hm1_q : Nat.Coprime m₁ q := hm₁.coprime_dvd_right (dvd_mul_right q r₁)
      have hm2_q : Nat.Coprime m₂ q := hm₂.coprime_dvd_right (dvd_mul_right q r₂)
      exact (((hqg.symm.pow_left 3).mul_left hm1_q).mul_left hm2_q).mul_left hcop_f2_q
    have hz_eq : (((U : ℤ) * Δ : ℤ) : ZMod q) = ((f₁ * D : ℤ) : ZMod q) := by
      have hgr1 : (g : ZMod q) * ((r₁ / g : ℕ) : ZMod q) = (r₁ : ZMod q) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)]
      have hgr2 : (g : ZMod q) * ((r₂ / g : ℕ) : ZMod q) = (r₂ : ZMod q) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)]
      dsimp only [U, Δ, D]
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow] at hmul_a1 hmul_a2 ⊢
      calc
        ((g : ZMod q) ^ 3 * (m₁ : ZMod q) * (m₂ : ZMod q) * (f₂ : ZMod q)) *
            ((a₂ : ZMod q) * ((r₁ / g : ℕ) : ZMod q) ^ 3 - (a₁ : ZMod q) * ((r₂ / g : ℕ) : ZMod q) ^ 3)
          = (m₁ : ZMod q) * (((m₂ : ZMod q) * (f₂ : ZMod q)) * (a₂ : ZMod q)) *
              ((g : ZMod q) * ((r₁ / g : ℕ) : ZMod q)) ^ 3 -
            (m₂ : ZMod q) * (((m₁ : ZMod q) * (f₂ : ZMod q)) * (a₁ : ZMod q)) *
              ((g : ZMod q) * ((r₂ / g : ℕ) : ZMod q)) ^ 3 := by ring
        _ = (m₁ : ZMod q) * ((f₁ : ZMod q) * (k₃' : ZMod q)) * (r₁ : ZMod q) ^ 3 -
            (m₂ : ZMod q) * ((f₁ : ZMod q) * (k₃ : ZMod q)) * (r₂ : ZMod q) ^ 3 := by
              rw [hmul_a1, hmul_a2, hgr1, hgr2]
        _ = (f₁ : ZMod q) * ((r₁ : ZMod q) ^ 3 * (k₃' : ZMod q) * (m₁ : ZMod q) -
            (r₂ : ZMod q) ^ 3 * (k₃ : ZMod q) * (m₂ : ZMod q)) := by ring
    have h1 : Int.gcd ((U : ℤ) * Δ) q = Int.gcd Δ q := by
      change Nat.gcd ((U : ℤ) * Δ).natAbs q = Nat.gcd Δ.natAbs q
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hU_cop.gcd_mul_left_cancel Δ.natAbs
    have h2 : Int.gcd (f₁ * D) q = Int.gcd D q := by
      change Nat.gcd (f₁ * D).natAbs q = Nat.gcd D.natAbs q
      rw [Int.natAbs_mul]
      exact hcop_f1_q.gcd_mul_left_cancel D.natAbs
    rw [← h1, int_gcd_eq_of_zmod_eq hz_eq, h2]
  rw [hfac, hgcd_eq]
  exact Nat.mul_le_mul_left _ hdg_le




def K3Sum (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ : ℕ)
    (P₁ P₂ P₃ : ℕ → Prop) (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc Q₀ Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂)),
    ∑ r ∈ (Finset.Icc R₀ R).filter (fun r => Squarefree (q * r) ∧ Nat.Coprime r (f₁.natAbs * f₂)),
      c q r *
        ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)), α m *
          ∑ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k => P₁ k ∧ Nat.Coprime k (q * r)),
            ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)),
              ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
                Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((k₁ * k₂ * k₃ : ℕ) : ZMod (q * r)) *
                     ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)


def K3InnerS (f₁ : ℤ) (f₂ R₀ R H₃ : ℕ) (P₃ : ℕ → Prop) (M_fin : Finset ℕ)
    (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (q h : ℕ) : ℂ :=
  ∑ r ∈ (Finset.Icc R₀ R).filter (fun r => Squarefree (q * r) ∧ Nat.Coprime r (f₁.natAbs * f₂) ∧ Nat.Coprime h r),
    c q r *
      ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)), α m *
        ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
          Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((h * k₃ : ℕ) : ZMod (q * r)) *
               ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)


private lemma k3_cauchy_schwarz_h {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_cs : ℝ, 0 < C_cs ∧
      ∀ (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ : ℕ) (P₁ P₂ P₃ : ℕ → Prop)
        (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        1 ≤ Q₀ → Q₀ ≤ Q → 1 ≤ H₁ → 1 ≤ H₂ →
        ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ^ 2 ≤
          C_cs * (Q : ℝ) * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ) *
            ∑ q ∈ (Finset.Icc Q₀ Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂)),
              ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q),
                ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 := by
  obtain ⟨C_d, hC_d, hdiv⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 1 hδ
  refine ⟨C_d, hC_d, ?_⟩
  intro f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α hQ₀ hQ hH₁ hH₂
  let Qset := (Finset.Icc Q₀ Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂))
  let w (h : ℕ) : ℕ := ((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter
    (fun p => P₁ p.1 ∧ P₂ p.2 ∧ p.1 * p.2 = h)).card
  have hrewrite :
      K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α =
      ∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q),
        (w h : ℂ) * K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h := by
    unfold K3Sum K3InnerS
    refine sum_congr rfl fun q _ => ?_

    let Rset := (Finset.Icc R₀ R).filter (fun r => Squarefree (q * r) ∧ Nat.Coprime r (f₁.natAbs * f₂))
    let term (r h : ℕ) : ℂ :=
      c q r * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)), α m *
        ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
          Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((h * k₃ : ℕ) : ZMod (q * r)) *
               ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)
    have hL :
        (∑ r ∈ Rset, c q r * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)), α m *
          ∑ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k => P₁ k ∧ Nat.Coprime k (q * r)),
            ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)),
              ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
                Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((k₁ * k₂ * k₃ : ℕ) : ZMod (q * r)) *
                     ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)) =
        ∑ r ∈ Rset, ∑ p ∈ (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter
            (fun p => P₁ p.1 ∧ P₂ p.2 ∧ Nat.Coprime (p.1 * p.2) (q * r)), term r (p.1 * p.2) := by
      refine sum_congr rfl fun r _ => ?_
      have hf_eq : (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter
          (fun p => P₁ p.1 ∧ P₂ p.2 ∧ Nat.Coprime (p.1 * p.2) (q * r)) =
          (Finset.Icc 1 H₁).filter (fun k => P₁ k ∧ Nat.Coprime k (q * r)) ×ˢ
          (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)) := by
        ext ⟨k₁, k₂⟩; simp only [mem_filter, mem_product, Nat.coprime_mul_iff_left]; tauto
      rw [hf_eq, Finset.sum_product]
      dsimp only [term]
      have h1 : ∀ m, α m * (∑ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k => P₁ k ∧ Nat.Coprime k (q * r)),
          ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)),
            ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
              Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((k₁ * k₂ * k₃ : ℕ) : ZMod (q * r)) *
                   ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)) =
          ∑ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k => P₁ k ∧ Nat.Coprime k (q * r)),
            ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)),
              α m * ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
                Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((k₁ * k₂ * k₃ : ℕ) : ZMod (q * r)) *
                     ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹) := fun m => by simp only [mul_sum]
      simp_rw [h1]
      rw [sum_comm]
      have h2 : ∀ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k => P₁ k ∧ Nat.Coprime k (q * r)),
          (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)),
            ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)),
              α m * ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
                Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((k₁ * k₂ * k₃ : ℕ) : ZMod (q * r)) *
                     ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)) =
          ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k => P₂ k ∧ Nat.Coprime k (q * r)),
            ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)),
              α m * ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)),
                Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((k₁ * k₂ * k₃ : ℕ) : ZMod (q * r)) *
                     ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹) := fun _ _ => sum_comm
      rw [sum_congr rfl h2, mul_sum]
      refine sum_congr rfl fun _ _ => by rw [mul_sum]
    rw [hL]
    have hfib_r : ∀ r ∈ Rset,
        (∑ p ∈ (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter
            (fun p => P₁ p.1 ∧ P₂ p.2 ∧ Nat.Coprime (p.1 * p.2) (q * r)), term r (p.1 * p.2)) =
        ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q),
          if Nat.Coprime h r then (w h : ℂ) * term r h else 0 := by
      intro r _
      have hmaps : ∀ p ∈ (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter
          (fun p => P₁ p.1 ∧ P₂ p.2 ∧ Nat.Coprime (p.1 * p.2) (q * r)),
          p.1 * p.2 ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q) := by
        rintro ⟨k₁, k₂⟩ hp
        obtain ⟨hI, _, _, hcop⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hI
        obtain ⟨h1lo, h1hi⟩ := mem_Icc.mp h1
        obtain ⟨h2lo, h2hi⟩ := mem_Icc.mp h2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1lo h2lo, Nat.mul_le_mul h1hi h2hi⟩,
          hcop.coprime_dvd_right (dvd_mul_right q r)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun h hh => ?_
      have hhq := (mem_filter.mp hh).2
      by_cases hhr : Nat.Coprime h r
      · simp only [eq_true hhr, ↓reduceIte]
        have hf_eq : ((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter
            (fun p => P₁ p.1 ∧ P₂ p.2 ∧ Nat.Coprime (p.1 * p.2) (q * r))).filter (fun p => p.1 * p.2 = h) =
            (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => P₁ p.1 ∧ P₂ p.2 ∧ p.1 * p.2 = h) := by
          ext p; simp only [mem_filter]
          constructor
          · rintro ⟨⟨hI, h1, h2, _⟩, heq⟩; exact ⟨hI, h1, h2, heq⟩
          · rintro ⟨hI, h1, h2, heq⟩; exact ⟨⟨hI, h1, h2, heq.symm ▸ (hhq.mul_right hhr)⟩, heq⟩
        rw [hf_eq, sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2.2], sum_const, nsmul_eq_mul]
      · simp only [hhr, ↓reduceIte]
        refine sum_eq_zero fun p hp => ?_
        obtain ⟨hp1, heq⟩ := mem_filter.mp hp
        have hcop := (mem_filter.mp hp1).2.2.2
        rw [heq] at hcop
        exact False.elim (hhr (hcop.coprime_dvd_right (dvd_mul_left r q)))
    rw [sum_congr rfl hfib_r, sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [← sum_filter, ← mul_sum]
    refine congrArg ((w h : ℂ) * ·) (sum_congr ?_ fun _ _ => rfl)
    ext r; simp only [Rset, mem_filter]; tauto

  let S := Qset.sigma (fun q => (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q))
  have hcs : ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ^ 2 ≤
      (∑ x ∈ S, (w x.2 : ℝ) ^ 2) *
      (∑ x ∈ S, ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2‖ ^ 2) := by
    have hnorm : ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ≤
        ∑ x ∈ S, (w x.2 : ℝ) * ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2‖ := by
      have hsig :
          (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q),
            (w h : ℂ) * K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h) =
          ∑ x ∈ S, (w x.2 : ℂ) * K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2 :=
        (Finset.sum_sigma Qset (fun q => (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q))
          (fun x => (w x.2 : ℂ) * K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2)).symm
      rw [hrewrite, hsig]
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      rw [norm_mul, Complex.norm_natCast]
    have hnn_sum : 0 ≤ ∑ x ∈ S, (w x.2 : ℝ) * ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2‖ :=
      sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg (w x.2)) (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith [norm_nonneg (K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α), hnn_sum]) hnorm
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq S (fun x => (w x.2 : ℝ))
      (fun x => ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2‖))

  have hw_le (h : ℕ) (hh : h ∈ Finset.Icc 1 (H₁ * H₂)) :
      (w h : ℝ) ≤ C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ δ := by
    obtain ⟨hh1, hhH⟩ := mem_Icc.mp hh
    have h1 : (w h : ℝ) ≤ (h.divisors.card : ℝ) := by
      have hsub : (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => P₁ p.1 ∧ P₂ p.2 ∧ p.1 * p.2 = h) ⊆
          (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => p.1 * p.2 = h) :=
        fun p hp => by obtain ⟨hI, _, _, heq⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨hI, heq⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (card_pair_mul_eq_le_divisors H₁ H₂ h hh1)
    have h2 : (h.divisors.card : ℝ) ≤ C_d * (h : ℝ) ^ δ := by simpa only [pow_one] using hdiv h hh1
    have h3 : (h : ℝ) ^ δ ≤ ((H₁ * H₂ : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast hhH) hδ.le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC_d.le))
  have hw_sum : (∑ h ∈ Finset.Icc 1 (H₁ * H₂), (w h : ℝ)) ≤ ((H₁ * H₂ : ℕ) : ℝ) := by
    have hnat : (∑ h ∈ Finset.Icc 1 (H₁ * H₂), w h) ≤ H₁ * H₂ := by
      have hmaps : ∀ p ∈ (Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => P₁ p.1 ∧ P₂ p.2),
          p.1 * p.2 ∈ Finset.Icc 1 (H₁ * H₂) := by
        rintro ⟨k₁, k₂⟩ hp
        obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
        exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1,
          Nat.mul_le_mul (mem_Icc.mp h1).2 (mem_Icc.mp h2).2⟩
      have heq : (∑ h ∈ Finset.Icc 1 (H₁ * H₂), w h) =
          ((Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂).filter (fun p => P₁ p.1 ∧ P₂ p.2)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine sum_congr rfl fun h _ => ?_
        dsimp only [w]; rw [Finset.card_eq_sum_ones]
        refine sum_congr ?_ fun _ _ => rfl
        ext p; simp only [mem_filter]; tauto
      rw [heq]
      exact (card_filter_le _ _).trans_eq (by simp [card_product])
    exact_mod_cast hnat
  have hfirst : (∑ x ∈ S, (w x.2 : ℝ) ^ 2) ≤ C_d * (Q : ℝ) * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ) := by
    rw [Finset.sum_sigma]
    have hH12_pos : (0 : ℝ) < ((H₁ * H₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH₁ hH₂
    have hinner (q : ℕ) :
        (∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q), (w h : ℝ) ^ 2) ≤
        C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ) := by
      calc
        _ ≤ ∑ h ∈ Finset.Icc 1 (H₁ * H₂), (w h : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ ∑ h ∈ Finset.Icc 1 (H₁ * H₂), (C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ δ) * (w h : ℝ) := by
            refine sum_le_sum fun h hh => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hw_le h hh) (Nat.cast_nonneg _)
        _ = (C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ δ) * ∑ h ∈ Finset.Icc 1 (H₁ * H₂), (w h : ℝ) := (mul_sum _ _ _).symm
        _ ≤ (C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ δ) * ((H₁ * H₂ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hw_sum (by positivity)
        _ = C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ) := by
            rw [Real.rpow_add hH12_pos, Real.rpow_one]; ring
    have hQ_card : (Qset.card : ℝ) ≤ (Q : ℝ) := by
      have hsub : Qset ⊆ Finset.Icc 1 Q := fun q hq => by
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
      exact_mod_cast (card_le_card hsub).trans_eq (by simp)
    calc
      (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q), (w h : ℝ) ^ 2)
        ≤ ∑ _q ∈ Qset, (C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ)) := sum_le_sum fun q _ => hinner q
      _ = (Qset.card : ℝ) * (C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * (C_d * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ)) :=
          mul_le_mul_of_nonneg_right hQ_card (by positivity)
      _ = C_d * (Q : ℝ) * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ) := by ring
  have h2nd : (∑ x ∈ S, ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α x.1 x.2‖ ^ 2) =
      ∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q),
        ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 := Finset.sum_sigma _ _ _
  rw [h2nd] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hfirst (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))


def K3CorrBlock (f₁ : ℤ) (f₂ q r₁ r₂ m₁ m₂ k₃ k₃' N : ℕ) (H : ℝ) : ℂ :=
  ∑ h ∈ (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (q * r₁ * r₂)),
    SwitchSqrt.bumpC ((h : ℝ) / H) *
      Kl30 (q * r₁) ((f₁ : ZMod (q * r₁)) * ((h * k₃ : ℕ) : ZMod (q * r₁)) *
           ((m₁ : ZMod (q * r₁)) * (f₂ : ZMod (q * r₁)))⁻¹) *
      conj (Kl30 (q * r₂) ((f₁ : ZMod (q * r₂)) * ((h * k₃' : ℕ) : ZMod (q * r₂)) *
           ((m₂ : ZMod (q * r₂)) * (f₂ : ZMod (q * r₂)))⁻¹))


def QValidSet (f₁ : ℤ) (f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃' : ℕ) : Finset ℕ :=
  (Finset.Icc Q₀ Q).filter (fun q =>
    Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂) ∧
    Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧
    Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧
    Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂))

private lemma prod_triple_sum_eq (S1 S2 S3 : Finset ℕ) (c0 : ℂ) (F G : ℕ → ℕ → ℕ → ℂ) :
    c0 * (∑ r₁ ∈ S1, ∑ m₁ ∈ S2, ∑ k₃ ∈ S3, F r₁ m₁ k₃) *
      (∑ r₂ ∈ S1, ∑ m₂ ∈ S2, ∑ k₃' ∈ S3, G r₂ m₂ k₃') =
    ∑ r₁ ∈ S1, ∑ r₂ ∈ S1, ∑ m₁ ∈ S2, ∑ m₂ ∈ S2,
      ∑ k₃ ∈ S3, ∑ k₃' ∈ S3, c0 * F r₁ m₁ k₃ * G r₂ m₂ k₃' := by
  conv_lhs => arg 1; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun r₁ _ => ?_
  conv_lhs => arg 1; rw [mul_sum]
  rw [sum_mul]
  calc
    (∑ m₁ ∈ S2, (c0 * ∑ k₃ ∈ S3, F r₁ m₁ k₃) * ∑ r₂ ∈ S1, ∑ m₂ ∈ S2, ∑ k₃' ∈ S3, G r₂ m₂ k₃')
      = ∑ m₁ ∈ S2, ∑ r₂ ∈ S1, (c0 * ∑ k₃ ∈ S3, F r₁ m₁ k₃) * ∑ m₂ ∈ S2, ∑ k₃' ∈ S3, G r₂ m₂ k₃' :=
        sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = ∑ r₂ ∈ S1, ∑ m₁ ∈ S2, (c0 * ∑ k₃ ∈ S3, F r₁ m₁ k₃) * ∑ m₂ ∈ S2, ∑ k₃' ∈ S3, G r₂ m₂ k₃' := sum_comm
    _ = ∑ r₂ ∈ S1, ∑ m₁ ∈ S2, ∑ m₂ ∈ S2, (c0 * ∑ k₃ ∈ S3, F r₁ m₁ k₃) * ∑ k₃' ∈ S3, G r₂ m₂ k₃' :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = _ := by
        refine sum_congr rfl fun r₂ _ => sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ => ?_
        conv_lhs => arg 1; rw [mul_sum]
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _



private lemma k3_dyadic_smooth_majorant
    (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ : ℕ) (P₃ : ℕ → Prop)
    (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂)
    (hc : ∀ q r, ‖c q r‖ ≤ 1) (hα : ∀ m ∈ M_fin, ‖α m‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hscale : ∀ H_nat : ℕ, 1 ≤ H_nat → H_nat ≤ H₁ * H₂ →
      (∑ r₁ ∈ (Finset.Icc R₀ R).filter (fun r => Squarefree r ∧ Nat.Coprime r (f₁.natAbs * f₂)),
        ∑ r₂ ∈ (Finset.Icc R₀ R).filter (fun r => Squarefree r ∧ Nat.Coprime r (f₁.natAbs * f₂)),
          ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin, ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
              ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖) ≤ B) :
    (∑ q ∈ (Finset.Icc Q₀ Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂)),
      ∑ h ∈ (Finset.Icc 1 (H₁ * H₂)).filter (fun h => Nat.Coprime h q),
        ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2) ≤
      2 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * B := by
  let Qset := (Finset.Icc Q₀ Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂))
  let Rall := (Finset.Icc R₀ R).filter (fun r => Squarefree r ∧ Nat.Coprime r (f₁.natAbs * f₂))
  let NH := H₁ * H₂
  have hNH1 : 1 ≤ NH := Nat.mul_pos hH₁ hH₂
  let J := Nat.log 2 NH + 1

  have hcover : ∀ h ∈ Finset.Icc 1 NH, ∃ j ∈ Finset.range J, 2 ^ j ≤ h ∧ h ≤ 2 * 2 ^ j := by
    intro h hh
    obtain ⟨hh1, hhNH⟩ := mem_Icc.mp hh
    refine ⟨Nat.log 2 h, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hhNH)),
      Nat.pow_log_le_self 2 (by omega), ?_⟩
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) h
    rw [pow_succ'] at hlt; omega
  have hdyadic_le :
      (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 NH).filter (fun h => Nat.Coprime h q),
        ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2) ≤
      ∑ j ∈ Finset.range J,
        ∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (3 * 2 ^ j)).filter (fun h => Nat.Coprime h q),
          SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun q _ => ?_
    have h1 : ∀ h ∈ (Finset.Icc 1 NH).filter (fun h => Nat.Coprime h q),
        ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 ≤
        ∑ j ∈ Finset.range J,
          if h ≤ 3 * 2 ^ j then
            SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2
          else 0 := by
      intro h hh
      obtain ⟨j, hj, hlo, hhi⟩ := hcover h (mem_filter.mp hh).1
      have hterm_eq : (if h ≤ 3 * 2 ^ j then
            SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 else 0) =
          ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 := by
        have hle3 : h ≤ 3 * 2 ^ j := by omega
        have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        have hge1 : (1 : ℝ) ≤ (h : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
          rw [le_div_iff₀ h2j_pos, one_mul]; exact_mod_cast hlo
        have hle2 : (h : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ h2j_pos]; exact_mod_cast hhi
        simp only [hle3, ↓reduceIte, SwitchSqrt.bumpFun_eq_one hge1 hle2, one_mul]
      conv_lhs => rw [← hterm_eq]
      exact Finset.single_le_sum
        (f := fun j => if h ≤ 3 * 2 ^ j then
          SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 else 0)
        (fun i _ => by
          split_ifs
          · exact mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _)
          · exact le_rfl) hj
    calc
      (∑ h ∈ (Finset.Icc 1 NH).filter (fun h => Nat.Coprime h q),
          ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2)
        ≤ ∑ h ∈ (Finset.Icc 1 NH).filter (fun h => Nat.Coprime h q),
            ∑ j ∈ Finset.range J,
              if h ≤ 3 * 2 ^ j then
                SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
                  ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2
              else 0 := sum_le_sum h1
      _ = ∑ j ∈ Finset.range J,
            ∑ h ∈ ((Finset.Icc 1 NH).filter (fun h => Nat.Coprime h q)).filter (fun h => h ≤ 3 * 2 ^ j),
              SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
                ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 := by
            rw [sum_comm]; refine sum_congr rfl fun j _ => (sum_filter _ _).symm
      _ ≤ ∑ j ∈ Finset.range J,
            ∑ h ∈ (Finset.Icc 1 (3 * 2 ^ j)).filter (fun h => Nat.Coprime h q),
              SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
                ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 := by
            refine sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
              mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _)
            intro h hh
            obtain ⟨h1, hle3⟩ := mem_filter.mp hh
            obtain ⟨hI, hcop⟩ := mem_filter.mp h1
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, hle3⟩, hcop⟩

  have hslice_bd : ∀ j ∈ Finset.range J,
      (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (3 * 2 ^ j)).filter (fun h => Nat.Coprime h q),
        SwitchSqrt.bumpFun ((h : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
          ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2) ≤ B := by
    intro j hj
    let H_nat := 2 ^ j
    have hH_pos : 1 ≤ H_nat := Nat.one_le_two_pow
    have hH_le : H_nat ≤ NH := by
      have hj_le : j ≤ Nat.log 2 NH := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact (Nat.pow_le_pow_right (by norm_num) hj_le).trans (Nat.pow_log_le_self 2 (by omega))

    let Csum : ℂ :=
      ∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h q),
        SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)) *
          K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h *
          conj (K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h)
    have hre : (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h q),
        SwitchSqrt.bumpFun ((h : ℝ) / (H_nat : ℝ)) *
          ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2) = Csum.re := by
      dsimp only [Csum]
      rw [Complex.re_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [Complex.re_sum]
      refine sum_congr rfl fun h _ => ?_
      have hmul : K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h *
          conj (K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h) =
          ((‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hmul]; unfold SwitchSqrt.bumpC
      rw [← Complex.ofReal_mul, Complex.ofReal_re]

    have hexpand : Csum =
        ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if P₃ k₃ ∧ P₃ k₃' then
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                c q r₁ * conj (c q r₂) * α m₁ * conj (α m₂) *
                  K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)
            else 0 := by

      let Ind (q h r₁ r₂ m₁ m₂ k₃ k₃' : ℕ) : Prop :=
        Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧
        Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
        Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧
        P₃ k₃ ∧ P₃ k₃' ∧ Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)
      let Term (q h r₁ r₂ m₁ m₂ k₃ k₃' : ℕ) : ℂ :=
        if Ind q h r₁ r₂ m₁ m₂ k₃ k₃' then
          SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)) *
            c q r₁ * conj (c q r₂) * α m₁ * conj (α m₂) *
            Kl30 (q * r₁) ((f₁ : ZMod (q * r₁)) * ((h * k₃ : ℕ) : ZMod (q * r₁)) *
                 ((m₁ : ZMod (q * r₁)) * (f₂ : ZMod (q * r₁)))⁻¹) *
            conj (Kl30 (q * r₂) ((f₁ : ZMod (q * r₂)) * ((h * k₃' : ℕ) : ZMod (q * r₂)) *
                 ((m₂ : ZMod (q * r₂)) * (f₂ : ZMod (q * r₂)))⁻¹))
        else 0
      have hpoint (q h : ℕ) :
          SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)) *
            K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h *
            conj (K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h) =
          ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
            ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
              Term q h r₁ r₂ m₁ m₂ k₃ k₃' := by
        unfold K3InnerS
        have hRsub (r : ℕ) (hr : Squarefree (q * r)) : Squarefree r := hr.of_mul_right
        have hS_rew (g_fun : ℕ → ℕ → ℕ → ℂ) :
            (∑ r ∈ (Finset.Icc R₀ R).filter (fun r => Squarefree (q * r) ∧ Nat.Coprime r (f₁.natAbs * f₂) ∧ Nat.Coprime h r),
              c q r * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * r)), α m *
                ∑ k ∈ (Finset.Icc 1 H₃).filter (fun k => P₃ k ∧ Nat.Coprime k (q * r)), g_fun r m k) =
            ∑ r ∈ Rall, ∑ m ∈ M_fin, ∑ k ∈ Finset.Icc 1 H₃,
              if Squarefree (q * r) ∧ Nat.Coprime h r ∧ Nat.Coprime m (q * r) ∧ P₃ k ∧ Nat.Coprime k (q * r) then
                c q r * α m * g_fun r m k else 0 := by
          have hfR : (Finset.Icc R₀ R).filter (fun r => Squarefree (q * r) ∧ Nat.Coprime r (f₁.natAbs * f₂) ∧ Nat.Coprime h r) =
              Rall.filter (fun r => Squarefree (q * r) ∧ Nat.Coprime h r) := by
            ext r; simp only [Rall, mem_filter]
            exact ⟨fun ⟨hI, hsq, hc1, hc2⟩ => ⟨⟨hI, hsq.of_mul_right, hc1⟩, hsq, hc2⟩,
              fun ⟨⟨hI, _, hc1⟩, hsq, hc2⟩ => ⟨hI, hsq, hc1, hc2⟩⟩
          rw [hfR, sum_filter]
          refine sum_congr rfl fun r _ => ?_
          by_cases hr1 : Squarefree (q * r) ∧ Nat.Coprime h r
          · rcases hr1 with ⟨hr1a, hr1b⟩
            simp only [eq_true hr1a, eq_true hr1b, true_and, ↓reduceIte, sum_filter, mul_sum]
            refine sum_congr rfl fun m _ => ?_
            by_cases hm1 : Nat.Coprime m (q * r)
            · simp only [eq_true hm1, true_and, ↓reduceIte, mul_sum]
              refine sum_congr rfl fun k _ => by split_ifs <;> ring
            · simp only [eq_false hm1, false_and, ↓reduceIte, mul_zero]; exact sum_const_zero.symm
          · simp only [eq_false hr1, ↓reduceIte]
            refine (sum_eq_zero fun m _ => sum_eq_zero fun k _ => ?_).symm
            have hf : ¬ (Squarefree (q * r) ∧ Nat.Coprime h r ∧ Nat.Coprime m (q * r) ∧ P₃ k ∧ Nat.Coprime k (q * r)) :=
              fun H => hr1 ⟨H.1, H.2.1⟩
            simp only [eq_false hf, ↓reduceIte]
        rw [hS_rew, map_sum]
        simp_rw [map_sum]

        let A (r m k : ℕ) : ℂ :=
          if Squarefree (q * r) ∧ Nat.Coprime h r ∧ Nat.Coprime m (q * r) ∧ P₃ k ∧ Nat.Coprime k (q * r) then
            c q r * α m * Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((h * k : ℕ) : ZMod (q * r)) *
              ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹) else 0
        change SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)) *
            (∑ r₁ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ k₃ ∈ Finset.Icc 1 H₃, A r₁ m₁ k₃) *
            (∑ r₂ ∈ Rall, ∑ m₂ ∈ M_fin, ∑ k₃' ∈ Finset.Icc 1 H₃, conj (A r₂ m₂ k₃')) = _
        rw [prod_triple_sum_eq Rall M_fin (Finset.Icc 1 H₃) (SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)))
          A (fun r m k => conj (A r m k))]
        refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ =>
          sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ =>
            sum_congr rfl fun k₃ _ => sum_congr rfl fun k₃' _ => ?_
        dsimp only [A, Term, Ind]
        by_cases h1 : Squarefree (q * r₁) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime m₁ (q * r₁) ∧ P₃ k₃ ∧ Nat.Coprime k₃ (q * r₁)
        · by_cases h2 : Squarefree (q * r₂) ∧ Nat.Coprime h r₂ ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃' ∧ Nat.Coprime k₃' (q * r₂)
          · have hI : Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
                Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
                Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂) :=
              ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, h1.2.2.2.2, h2.2.2.2.2⟩
            simp only [eq_true h1, eq_true h2, eq_true hI, ↓reduceIte, map_mul]; ring
          · have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
                Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
                Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) :=
              fun H => h2 ⟨H.2.1, H.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2⟩
            simp only [eq_true h1, eq_false h2, eq_false hI, ↓reduceIte, map_zero, mul_zero]
        · have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
              Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
              Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) :=
            fun H => h1 ⟨H.1, H.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.1⟩
          simp only [eq_false h1, eq_false hI, ↓reduceIte, mul_zero, zero_mul]

      dsimp only [Csum]
      have hstep1 : (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h q),
          SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)) *
            K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h *
            conj (K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h)) =
          ∑ q ∈ Qset, ∑ h ∈ Finset.Icc 1 (3 * H_nat),
            ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
              ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
                if Nat.Coprime h q then Term q h r₁ r₂ m₁ m₂ k₃ k₃' else 0 := by
        refine sum_congr rfl fun q _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun h _ => ?_
        by_cases hhq : Nat.Coprime h q
        · simp only [eq_true hhq, ↓reduceIte]; exact hpoint q h
        · simp only [hhq, ↓reduceIte, sum_const_zero]
      rw [hstep1]
      let Outer := Rall ×ˢ (Rall ×ˢ (M_fin ×ˢ (M_fin ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 H₃))))
      let QH := Qset ×ˢ Finset.Icc 1 (3 * H_nat)
      have hflatL :
          (∑ q ∈ Qset, ∑ h ∈ Finset.Icc 1 (3 * H_nat),
            ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
              ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
                if Nat.Coprime h q then Term q h r₁ r₂ m₁ m₂ k₃ k₃' else 0) =
          ∑ qh ∈ QH, ∑ x ∈ Outer,
            if Nat.Coprime qh.2 qh.1 then Term qh.1 qh.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 else 0 := by
        simp only [QH, Outer, Finset.sum_product]
      rw [hflatL, sum_comm]
      have hflatR :
          (∑ x ∈ Outer, ∑ qh ∈ QH,
            if Nat.Coprime qh.2 qh.1 then Term qh.1 qh.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 else 0) =
          ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
            ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
              ∑ q ∈ Qset, ∑ h ∈ Finset.Icc 1 (3 * H_nat),
                if Nat.Coprime h q then Term q h r₁ r₂ m₁ m₂ k₃ k₃' else 0 := by
        simp only [QH, Outer, Finset.sum_product]
      rw [hflatR]
      refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ =>
        sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ =>
          sum_congr rfl fun k₃ _ => sum_congr rfl fun k₃' _ => ?_
      by_cases hP3 : P₃ k₃ ∧ P₃ k₃'
      · simp only [hP3]
        have hQsub : QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃' =
            Qset.filter (fun q => Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧
              Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧
              Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) := by
          ext q; simp only [QValidSet, Qset, mem_filter]; tauto
        conv_rhs => rw [hQsub, sum_filter]
        refine sum_congr rfl fun q _ => ?_
        by_cases hqv : Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧
            Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧
            Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)
        · simp only [eq_true hqv, ↓reduceIte]
          unfold K3CorrBlock
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun h _ => ?_
          dsimp only [Term, Ind]
          have hcop_iff : Nat.Coprime h (q * r₁ * r₂) ↔ Nat.Coprime h q ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ := by
            simp only [Nat.coprime_mul_iff_right, and_assoc]
          by_cases hhq : Nat.Coprime h q <;> by_cases hhr1 : Nat.Coprime h r₁ <;> by_cases hhr2 : Nat.Coprime h r₂
          · have hI : Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
                Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
                Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂) :=
              ⟨hqv.1, hqv.2.1, hhr1, hhr2, hqv.2.2.1, hqv.2.2.2.1, hP3.1, hP3.2, hqv.2.2.2.2.1, hqv.2.2.2.2.2⟩
            have hc3 : Nat.Coprime h (q * r₁ * r₂) := hcop_iff.mpr ⟨hhq, hhr1, hhr2⟩
            simp only [eq_true hhq, eq_true hI, eq_true hc3, ↓reduceIte]; ring
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhr2 (hcop_iff.mp H).2.2
            have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
                Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
                Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) := fun H => hhr2 H.2.2.2.1
            simp only [eq_true hhq, hI, hc3, ↓reduceIte, mul_zero]
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhr1 (hcop_iff.mp H).2.1
            have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
                Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
                Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) := fun H => hhr1 H.2.2.1
            simp only [eq_true hhq, hI, hc3, ↓reduceIte, mul_zero]
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhr1 (hcop_iff.mp H).2.1
            have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
                Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
                Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) := fun H => hhr1 H.2.2.1
            simp only [eq_true hhq, hI, hc3, ↓reduceIte, mul_zero]
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhq (hcop_iff.mp H).1
            simp only [hhq, hc3, ↓reduceIte, mul_zero]
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhq (hcop_iff.mp H).1
            simp only [hhq, hc3, ↓reduceIte, mul_zero]
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhq (hcop_iff.mp H).1
            simp only [hhq, hc3, ↓reduceIte, mul_zero]
          · have hc3 : ¬ Nat.Coprime h (q * r₁ * r₂) := fun H => hhq (hcop_iff.mp H).1
            simp only [hhq, hc3, ↓reduceIte, mul_zero]
        · simp only [hqv, ↓reduceIte]
          refine sum_eq_zero fun h _ => ?_
          dsimp only [Term, Ind]
          have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
              Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
              Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) :=
            fun H => hqv ⟨H.1, H.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2⟩
          simp only [hI, ↓reduceIte, ite_self]
      · simp only [hP3, ↓reduceIte]
        refine sum_eq_zero fun q _ => sum_eq_zero fun h _ => ?_
        dsimp only [Term, Ind]
        have hI : ¬ (Squarefree (q * r₁) ∧ Squarefree (q * r₂) ∧ Nat.Coprime h r₁ ∧ Nat.Coprime h r₂ ∧
            Nat.Coprime m₁ (q * r₁) ∧ Nat.Coprime m₂ (q * r₂) ∧ P₃ k₃ ∧ P₃ k₃' ∧
            Nat.Coprime k₃ (q * r₁) ∧ Nat.Coprime k₃' (q * r₂)) :=
          fun H => hP3 ⟨H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1⟩
        simp only [hI, ↓reduceIte, ite_self]
    rw [hre]
    calc
      Csum.re ≤ ‖Csum‖ := Complex.re_le_norm Csum
      _ ≤ ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
            ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖ := by
          rw [hexpand]
          refine (norm_sum_le _ _).trans (sum_le_sum fun r₁ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun r₂ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun m₁ hm1 =>
            (norm_sum_le _ _).trans (sum_le_sum fun m₂ hm2 =>
            (norm_sum_le _ _).trans (sum_le_sum fun k₃ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun k₃' _ => ?_))))))
          split_ifs
          · refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
            simp only [norm_mul, Complex.norm_conj]
            have hcoeff : ‖c q r₁‖ * ‖c q r₂‖ * ‖α m₁‖ * ‖α m₂‖ ≤ 1 := by
              have h12 : ‖c q r₁‖ * ‖c q r₂‖ ≤ 1 := (mul_le_mul (hc q r₁) (hc q r₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have h34 : ‖α m₁‖ * ‖α m₂‖ ≤ 1 := (mul_le_mul (hα m₁ hm1) (hα m₂ hm2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have h123 : ‖c q r₁‖ * ‖c q r₂‖ * ‖α m₁‖ ≤ 1 := (mul_le_mul h12 (hα m₁ hm1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              exact (mul_le_mul h123 (hα m₂ hm2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans_eq (one_mul _)
          · rw [norm_zero]; exact sum_nonneg fun _ _ => norm_nonneg _
      _ ≤ B := hscale H_nat hH_pos hH_le

  have hJ_le : (J : ℝ) ≤ 2 * (Real.log (NH : ℝ) + 1) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2pow : ((2 ^ Nat.log 2 NH : ℕ) : ℝ) ≤ (NH : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hln : (Nat.log 2 NH : ℝ) * Real.log 2 ≤ Real.log (NH : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 NH : ℕ) : ℝ)) h2pow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h; exact h
    have hnat_le : (Nat.log 2 NH : ℝ) ≤ 2 * Real.log (NH : ℝ) := by nlinarith
    have hlog_nn : 0 ≤ Real.log (NH : ℝ) := Real.log_nonneg (by exact_mod_cast hNH1)
    dsimp only [J]; push_cast; linarith
  calc
    (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 NH).filter (fun h => Nat.Coprime h q),
        ‖K3InnerS f₁ f₂ R₀ R H₃ P₃ M_fin c α q h‖ ^ 2)
      ≤ ∑ _j ∈ Finset.range J, B := hdyadic_le.trans (sum_le_sum hslice_bd)
    _ = (J : ℝ) * B := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (NH : ℝ) + 1)) * B := mul_le_mul_of_nonneg_right hJ_le hB



private lemma k3_diag_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_diag : ℝ, 0 < C_diag ∧
      ∀ (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max H_nat : ℕ) (M_fin : Finset ℕ),
        1 ≤ Q₀ → Q₀ ≤ Q → 1 ≤ R₀ → R₀ ≤ R → 1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ → 1 ≤ M_max →
        1 ≤ H_nat → H_nat ≤ H₁ * H₂ → M_fin ⊆ Finset.Icc 1 M_max →
        let Rall := (Finset.Icc R₀ R).filter (fun r => Squarefree r ∧ Nat.Coprime r (f₁.natAbs * f₂))
        let X : ℝ := ((Q * R * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ)
        (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂ then
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
            else 0) ≤
          C_diag * X ^ δ * ((Q : ℝ) * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ)) := by
  obtain ⟨C_del, hC_del, hdel⟩ := norm_Kl3_sqfree_rpow (ε := δ / 4) (by linarith)
  obtain ⟨C_d2, hC_d2, hdiv2⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 2 (by linarith : (0 : ℝ) < δ / 6)
  refine ⟨3 * C_del ^ 2 * C_d2, by positivity, ?_⟩
  intro f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max H_nat M_fin hQ₀ hQ hR₀ hR hH₁ hH₂ hH₃ hMmax hHnat hHle hMsub Rall X
  have hQ1 : 1 ≤ Q := by omega
  have hR1 : 1 ≤ R := by omega
  have hX1 : (1 : ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hR1) hMmax) hH₁) hH₂) hH₃

  have hblock_bd (r₁ r₂ m₁ m₂ k₃ k₃' q : ℕ)
      (hr1 : r₁ ∈ Rall) (hr2 : r₂ ∈ Rall) (hq : q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃') :
      ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖ ≤
      3 * C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) * (H_nat : ℝ) := by
    obtain ⟨hqI, _, hqf, hsq1, hsq2, hm1, hm2, hk3, hk3'⟩ := mem_filter.mp hq
    obtain ⟨hr1I, _, hr1f⟩ := mem_filter.mp hr1
    obtain ⟨hr2I, _, hr2f⟩ := mem_filter.mp hr2
    have hq_pos : 0 < q := by have := (mem_Icc.mp hqI).1; omega
    have hr1_pos : 0 < r₁ := by have := (mem_Icc.mp hr1I).1; omega
    have hr2_pos : 0 < r₂ := by have := (mem_Icc.mp hr2I).1; omega
    have : NeZero (q * r₁) := ⟨Nat.mul_ne_zero hq_pos.ne' hr1_pos.ne'⟩
    have : NeZero (q * r₂) := ⟨Nat.mul_ne_zero hq_pos.ne' hr2_pos.ne'⟩
    have hqr1_le : ((q * r₁ : ℕ) : ℝ) ≤ ((Q * R : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hqI).2 (mem_Icc.mp hr1I).2
    have hqr2_le : ((q * r₂ : ℕ) : ℝ) ≤ ((Q * R : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hqI).2 (mem_Icc.mp hr2I).2
    have hKl_bd (r m k h : ℕ) [NeZero (q * r)] (hsq : Squarefree (q * r))
        (hrf : Nat.Coprime r (f₁.natAbs * f₂)) (hmc : Nat.Coprime m (q * r))
        (hkc : Nat.Coprime k (q * r)) (hhc : Nat.Coprime h (q * r))
        (hqr_le : ((q * r : ℕ) : ℝ) ≤ ((Q * R : ℕ) : ℝ)) :
        ‖Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((h * k : ℕ) : ZMod (q * r)) *
             ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹)‖ ≤ C_del * ((Q * R : ℕ) : ℝ) ^ (δ / 4) := by
      rw [Kl30_eq]
      have hf1_c : Nat.Coprime f₁.natAbs (q * r) :=
        ((hqf.coprime_dvd_right (dvd_mul_right _ _)).symm).mul_right
          ((hrf.coprime_dvd_right (dvd_mul_right _ _)).symm)
      have hf2_c : Nat.Coprime f₂ (q * r) :=
        ((hqf.coprime_dvd_right (dvd_mul_left _ _)).symm).mul_right
          ((hrf.coprime_dvd_right (dvd_mul_left _ _)).symm)
      have hu : IsUnit ((f₁ : ZMod (q * r)) * ((h * k : ℕ) : ZMod (q * r)) *
          ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹) := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (m * f₂) (q * r)).mpr (hmc.mul_left hf2_c)
        rw [← Nat.cast_mul, ← hu, ZMod.inv_coe_unit]
        exact ((isUnit_intCast_cop hf1_c).mul
          ((ZMod.isUnit_iff_coprime (h * k) (q * r)).mpr (hhc.mul_left hkc))).mul u⁻¹.isUnit
      exact (hdel (q * r) hsq _ hu).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hqr_le (by linarith)) hC_del.le)
    unfold K3CorrBlock
    calc
      ‖∑ h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h (q * r₁ * r₂)), _‖
        ≤ ∑ _h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h (q * r₁ * r₂)),
            (C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
          have hhc := (mem_filter.mp hh).2
          have hhc1 : Nat.Coprime h (q * r₁) := hhc.coprime_dvd_right (dvd_mul_right (q * r₁) r₂)
          have hhc2 : Nat.Coprime h (q * r₂) :=
            (hhc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right q r₁) r₂)).mul_right
              (hhc.coprime_dvd_right (dvd_mul_left r₂ (q * r₁)))
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have hbm : ‖SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ))‖ ≤ 1 := by
            unfold SwitchSqrt.bumpC
            rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
            exact SwitchSqrt.bumpFun_le_one _
          have hk1 := hKl_bd r₁ m₁ k₃ h hsq1 hr1f hm1 hk3 hhc1 hqr1_le
          have hk2 := hKl_bd r₂ m₂ k₃' h hsq2 hr2f hm2 hk3' hhc2 hqr2_le
          have h12 : (C_del * ((Q * R : ℕ) : ℝ) ^ (δ / 4)) * (C_del * ((Q * R : ℕ) : ℝ) ^ (δ / 4)) =
              C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) := by
            have hQR_pos : (0 : ℝ) < ((Q * R : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hQ1 hR1
            have hrp : ((Q * R : ℕ) : ℝ) ^ (δ / 4) * ((Q * R : ℕ) : ℝ) ^ (δ / 4) =
                ((Q * R : ℕ) : ℝ) ^ (δ / 2) := by
              rw [← Real.rpow_add hQR_pos]; congr 1; ring
            calc _ = C_del ^ 2 * (((Q * R : ℕ) : ℝ) ^ (δ / 4) * ((Q * R : ℕ) : ℝ) ^ (δ / 4)) := by ring
              _ = _ := by rw [hrp]
          calc
            ‖SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ))‖ * ‖Kl30 _ _‖ * ‖Kl30 _ _‖
              ≤ 1 * (C_del * ((Q * R : ℕ) : ℝ) ^ (δ / 4)) * (C_del * ((Q * R : ℕ) : ℝ) ^ (δ / 4)) :=
                mul_le_mul (mul_le_mul hbm hk1 (norm_nonneg _) zero_le_one) hk2 (norm_nonneg _) (by positivity)
            _ = C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) := by rw [one_mul, h12]
      _ = (((Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h (q * r₁ * r₂))).card : ℝ) *
            (C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (3 * (H_nat : ℝ)) * (C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : ((Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h (q * r₁ * r₂))).card ≤ 3 * H_nat :=
            (card_filter_le _ _).trans_eq (by simp)
          exact_mod_cast hcard
      _ = 3 * C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) * (H_nat : ℝ) := by ring

  let B0 : ℝ := 3 * C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) * (H_nat : ℝ) * (Q : ℝ)
  have hQcard_le (r₁ r₂ m₁ m₂ k₃ k₃' : ℕ) :
      ((QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃').card : ℝ) ≤ (Q : ℝ) := by
    have hsub : QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃' ⊆ Finset.Icc 1 Q := fun q hq => by
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
    exact_mod_cast (card_le_card hsub).trans_eq (by simp)
  have hstep1 :
      (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
        ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
          if r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂ then
            ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
              ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
          else 0) ≤
      B0 * ∑ r₁ ∈ Finset.Icc 1 R, ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ k₃' ∈ Finset.Icc 1 H₃,
        (((Finset.Icc 1 R ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 M_max)).filter
          (fun p => p.1 ^ 3 * p.2.1 * p.2.2 = r₁ ^ 3 * k₃' * m₁)).card : ℝ) := by
    have hle1 :
        (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂ then
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
            else 0) ≤
        ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R, ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ m₂ ∈ Finset.Icc 1 M_max,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0 := by
      have hRsub : Rall ⊆ Finset.Icc 1 R := fun r hr => by
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hr).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
      have hpoint_le :
          (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
            ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
              if r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂ then
                ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                  ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
              else 0) ≤
          ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
            ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
              if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0 := by
        refine sum_le_sum fun r₁ hr1 => sum_le_sum fun r₂ hr2 =>
          sum_le_sum fun m₁ _ => sum_le_sum fun m₂ _ =>
            sum_le_sum fun k₃ _ => sum_le_sum fun k₃' _ => ?_
        by_cases heq : r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂
        · simp only [eq_true heq, eq_true heq.symm, ↓reduceIte]
          calc
            (∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖)
              ≤ ∑ _q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                  (3 * C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) * (H_nat : ℝ)) :=
                sum_le_sum fun q hq => hblock_bd r₁ r₂ m₁ m₂ k₃ k₃' q hr1 hr2 hq
            _ = ((QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃').card : ℝ) *
                  (3 * C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) * (H_nat : ℝ)) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (Q : ℝ) * (3 * C_del ^ 2 * ((Q * R : ℕ) : ℝ) ^ (δ / 2) * (H_nat : ℝ)) :=
                mul_le_mul_of_nonneg_right (hQcard_le _ _ _ _ _ _) (by positivity)
            _ = B0 := by dsimp only [B0]; ring
        · have hne : r₂ ^ 3 * k₃ * m₂ ≠ r₁ ^ 3 * k₃' * m₁ := Ne.symm heq
          simp only [heq, hne, ↓reduceIte, le_rfl]
      refine hpoint_le.trans ?_
      have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
      have hnn : ∀ r₁ r₂ m₁ m₂ k₃ k₃' : ℕ, 0 ≤ if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0 :=
        fun _ _ _ _ _ _ => by split_ifs <;> [exact hB0_nn; exact le_rfl]
      refine (sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _ _ _ _ _ _).trans ?_
      refine sum_le_sum fun _ _ => (sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _ _ _ _ _ _).trans ?_
      refine sum_le_sum fun _ _ => (sum_le_sum_of_subset_of_nonneg hMsub fun _ _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _ _ _ _ _ _).trans ?_
      refine sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hMsub fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _ _ _ _ _ _
    refine hle1.trans_eq ?_

    let Aset := Finset.Icc 1 R ×ˢ (Finset.Icc 1 M_max ×ˢ Finset.Icc 1 H₃)
    let Bset := Finset.Icc 1 R ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 M_max)
    have hreord :
        (∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R, ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ m₂ ∈ Finset.Icc 1 M_max,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0) =
        ∑ r₁ ∈ Finset.Icc 1 R, ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ k₃' ∈ Finset.Icc 1 H₃,
          ∑ p ∈ Bset, if p.1 ^ 3 * p.2.1 * p.2.2 = r₁ ^ 3 * k₃' * m₁ then B0 else 0 := by
      refine sum_congr rfl fun r₁ _ => ?_
      calc
        (∑ r₂ ∈ Finset.Icc 1 R, ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ m₂ ∈ Finset.Icc 1 M_max,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0)
          = ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ r₂ ∈ Finset.Icc 1 R, ∑ m₂ ∈ Finset.Icc 1 M_max,
              ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
                if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0 := sum_comm
        _ = ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ r₂ ∈ Finset.Icc 1 R, ∑ k₃' ∈ Finset.Icc 1 H₃,
              ∑ m₂ ∈ Finset.Icc 1 M_max, ∑ k₃ ∈ Finset.Icc 1 H₃,
                if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0 := by
              refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
              calc _ = ∑ m₂ ∈ Finset.Icc 1 M_max, ∑ k₃' ∈ Finset.Icc 1 H₃, ∑ k₃ ∈ Finset.Icc 1 H₃, _ :=
                    sum_congr rfl fun _ _ => sum_comm
                _ = _ := sum_comm
        _ = ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ k₃' ∈ Finset.Icc 1 H₃,
              ∑ r₂ ∈ Finset.Icc 1 R, ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ m₂ ∈ Finset.Icc 1 M_max,
                if r₂ ^ 3 * k₃ * m₂ = r₁ ^ 3 * k₃' * m₁ then B0 else 0 := by
              refine sum_congr rfl fun _ _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = _ := by
              refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
              simp only [Bset, Finset.sum_product]
    rw [hreord, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

  have hQR_pow : ((Q * R : ℕ) : ℝ) ^ (δ / 2) ≤ X ^ (δ / 2) := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
    dsimp only [X]
    have h1 : Q * R ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
      have hpos : 1 ≤ M_max * H₁ * H₂ * H₃ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMmax hH₁) hH₂) hH₃
      calc Q * R ≤ (Q * R) * (M_max * H₁ * H₂ * H₃) := Nat.le_mul_of_pos_right _ hpos
        _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
    exact_mod_cast h1
  have hV_bd : ∀ r₁ ∈ Finset.Icc 1 R, ∀ m₁ ∈ Finset.Icc 1 M_max, ∀ k₃' ∈ Finset.Icc 1 H₃,
      (((Finset.Icc 1 R ×ˢ (Finset.Icc 1 H₃ ×ˢ Finset.Icc 1 M_max)).filter
        (fun p => p.1 ^ 3 * p.2.1 * p.2.2 = r₁ ^ 3 * k₃' * m₁)).card : ℝ) ≤ C_d2 * X ^ (δ / 2) := by
    intro r₁ hr1 m₁ hm1 k₃' hk3'
    obtain ⟨hr1_1, hr1_R⟩ := mem_Icc.mp hr1
    obtain ⟨hm1_1, hm1_M⟩ := mem_Icc.mp hm1
    obtain ⟨hk3'_1, hk3'_H⟩ := mem_Icc.mp hk3'
    let V := r₁ ^ 3 * k₃' * m₁
    have hV1 : 1 ≤ V := Nat.mul_pos (Nat.mul_pos (pow_pos hr1_1 3) hk3'_1) hm1_1
    have hVleX3 : (V : ℝ) ≤ X ^ (3 : ℕ) := by
      have hVle : V ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := by
        have hR3 : r₁ ^ 3 ≤ R ^ 3 := Nat.pow_le_pow_left hr1_R 3
        have hRMH : R ^ 3 * (H₃ * M_max) ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := by
          have hRX : R ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
            have hpos : 1 ≤ Q * M_max * H₁ * H₂ * H₃ :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hMmax) hH₁) hH₂) hH₃
            calc R ≤ R * (Q * M_max * H₁ * H₂ * H₃) := Nat.le_mul_of_pos_right _ hpos
              _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
          have h12 : R * (H₃ * M_max) ≤ (Q * R * M_max * H₁ * H₂ * H₃) := by
            have hpos : 1 ≤ Q * H₁ * H₂ := Nat.mul_pos (Nat.mul_pos hQ1 hH₁) hH₂
            calc R * (H₃ * M_max) ≤ (R * (H₃ * M_max)) * (Q * H₁ * H₂) := Nat.le_mul_of_pos_right _ hpos
              _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
          have hR2 : R ^ 2 ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 2 := Nat.pow_le_pow_left hRX 2
          calc R ^ 3 * (H₃ * M_max) = R ^ 2 * (R * (H₃ * M_max)) := by ring
            _ ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 2 * (Q * R * M_max * H₁ * H₂ * H₃) := Nat.mul_le_mul hR2 h12
            _ = (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := by ring
        calc V = r₁ ^ 3 * (k₃' * m₁) := by dsimp only [V]; ring
          _ ≤ R ^ 3 * (H₃ * M_max) := Nat.mul_le_mul hR3 (Nat.mul_le_mul hk3'_H hm1_M)
          _ ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := hRMH
      dsimp only [X]; exact_mod_cast hVle
    calc
      _ ≤ (V.divisors.card : ℝ) ^ 2 := card_cube_triple_eq_le hV1
      _ ≤ C_d2 * (V : ℝ) ^ (δ / 6) := hdiv2 V hV1
      _ ≤ C_d2 * (X ^ (3 : ℕ)) ^ (δ / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hVleX3 (by linarith)) hC_d2.le
      _ = C_d2 * X ^ (δ / 2) := by
          rw [← Real.rpow_natCast X 3, ← Real.rpow_mul (by linarith : 0 ≤ X)]
          congr 2; push_cast; ring
  have hHnat_le : (H_nat : ℝ) ≤ (H₁ : ℝ) * (H₂ : ℝ) := by exact_mod_cast hHle
  have hX_split : X ^ (δ / 2) * X ^ (δ / 2) = X ^ δ := by
    rw [← Real.rpow_add (by linarith : 0 < X)]; congr 1; ring
  calc
    _ ≤ B0 * ∑ r₁ ∈ Finset.Icc 1 R, ∑ m₁ ∈ Finset.Icc 1 M_max, ∑ k₃' ∈ Finset.Icc 1 H₃, (C_d2 * X ^ (δ / 2)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun r₁ hr1 => sum_le_sum fun m₁ hm1 =>
          sum_le_sum fun k₃' hk3' => hV_bd r₁ hr1 m₁ hm1 k₃' hk3') (by dsimp only [B0]; positivity))
    _ = B0 * ((R : ℝ) * (M_max : ℝ) * (H₃ : ℝ) * (C_d2 * X ^ (δ / 2))) := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ (3 * C_del ^ 2 * X ^ (δ / 2) * ((H₁ : ℝ) * (H₂ : ℝ)) * (Q : ℝ)) *
          ((R : ℝ) * (M_max : ℝ) * (H₃ : ℝ) * (C_d2 * X ^ (δ / 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [B0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hQR_pow (by positivity))
          hHnat_le (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    _ = 3 * C_del ^ 2 * C_d2 * (X ^ (δ / 2) * X ^ (δ / 2)) *
          ((Q : ℝ) * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ)) := by ring
    _ = 3 * C_del ^ 2 * C_d2 * X ^ δ *
          ((Q : ℝ) * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ)) := by rw [hX_split]



private lemma k3_offdiag_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_off : ℝ, 0 < C_off ∧
      ∀ (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max H_nat : ℕ) (M_fin : Finset ℕ),
        1 ≤ Q₀ → Q₀ ≤ Q → 1 ≤ R₀ → R₀ ≤ R → 1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ → 1 ≤ M_max →
        1 ≤ H_nat → H_nat ≤ H₁ * H₂ → M_fin ⊆ Finset.Icc 1 M_max →
        let Rall := (Finset.Icc R₀ R).filter (fun r => Squarefree r ∧ Nat.Coprime r (f₁.natAbs * f₂))
        let X : ℝ := ((Q * R * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ)
        (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₁ ^ 3 * k₃' * m₁ ≠ r₂ ^ 3 * k₃ * m₂ then
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
            else 0) ≤
          C_off * X ^ δ *
            ((Q : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 +
             ((Q : ℝ) / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) *
               (Real.log (R : ℝ) + 1) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 * (M_max : ℝ) ^ 2) := by
  obtain ⟨C_corr, hC_corr, hcorr⟩ := norm_kl3CorrSmooth_sqfree_rpow (ε := δ / 4) (by linarith)
  obtain ⟨C_d1, hC_d1, hdiv1⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 1 (by linarith : (0 : ℝ) < δ / 6)
  refine ⟨C_corr * C_d1, mul_pos hC_corr hC_d1, ?_⟩
  intro f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max H_nat M_fin hQ₀ hQ hR₀ hR hH₁ hH₂ hH₃ hMmax hHnat hHle hMsub Rall X
  have hQ1 : 1 ≤ Q := by omega
  have hR1 : 1 ≤ R := by omega
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hX1 : (1 : ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hR1) hMmax) hH₁) hH₂) hH₃
  have hX_split : X ^ (δ / 2) * X ^ (δ / 2) = X ^ δ := by
    rw [← Real.rpow_add (by linarith : 0 < X)]; congr 1; ring

  have hblock_off (r₁ r₂ m₁ m₂ k₃ k₃' q : ℕ)
      (hr1 : r₁ ∈ Rall) (hr2 : r₂ ∈ Rall) (hq : q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃') :
      let D : ℤ := ((r₁ ^ 3 * k₃' * m₁ : ℕ) : ℤ) - ((r₂ ^ 3 * k₃ * m₂ : ℕ) : ℤ)
      ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖ ≤
      C_corr * X ^ (δ / 2) *
        ((Real.sqrt (Q : ℝ) * (R : ℝ) +
          ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (Nat.gcd r₁ r₂ : ℝ)) *
          (Nat.gcd D.natAbs q : ℝ)) := by
    intro D
    obtain ⟨hqI, hqsq, hqf, hsq1, hsq2, hm1, hm2, hk3, hk3'⟩ := mem_filter.mp hq
    obtain ⟨hr1I, hr1sq, hr1f⟩ := mem_filter.mp hr1
    obtain ⟨hr2I, hr2sq, hr2f⟩ := mem_filter.mp hr2
    have hq_pos : 0 < q := by have := (mem_Icc.mp hqI).1; omega
    have hr1_pos : 0 < r₁ := by have := (mem_Icc.mp hr1I).1; omega
    have hr2_pos : 0 < r₂ := by have := (mem_Icc.mp hr2I).1; omega
    have hqr1 : Nat.Coprime q r₁ := (Nat.squarefree_mul_iff.mp hsq1).1
    have hqr2 : Nat.Coprime q r₂ := (Nat.squarefree_mul_iff.mp hsq2).1
    have : NeZero q := ⟨hq_pos.ne'⟩
    have : NeZero r₁ := ⟨hr1_pos.ne'⟩
    have : NeZero r₂ := ⟨hr2_pos.ne'⟩
    have : NeZero (r₁ * q) := ⟨Nat.mul_ne_zero hr1_pos.ne' hq_pos.ne'⟩
    have : NeZero (r₂ * q) := ⟨Nat.mul_ne_zero hr2_pos.ne' hq_pos.ne'⟩
    have : NeZero (q * r₁) := ⟨Nat.mul_ne_zero hq_pos.ne' hr1_pos.ne'⟩
    have : NeZero (q * r₂) := ⟨Nat.mul_ne_zero hq_pos.ne' hr2_pos.ne'⟩
    have hlcm_pos : 0 < Nat.lcm r₁ r₂ := Nat.lcm_pos hr1_pos hr2_pos
    have : NeZero (Nat.lcm r₁ r₂ * q) := ⟨Nat.mul_ne_zero hlcm_pos.ne' hq_pos.ne'⟩
    let A₁ : ZMod (r₁ * q) :=
      (f₁ : ZMod (r₁ * q)) * (k₃ : ZMod (r₁ * q)) * ((m₁ : ZMod (r₁ * q)) * (f₂ : ZMod (r₁ * q)))⁻¹
    let A₂ : ZMod (r₂ * q) :=
      (f₁ : ZMod (r₂ * q)) * (k₃' : ZMod (r₂ * q)) * ((m₂ : ZMod (r₂ * q)) * (f₂ : ZMod (r₂ * q)))⁻¹
    let a₁ : ℤ := (A₁.val : ℤ)
    let a₂ : ℤ := (A₂.val : ℤ)
    let g := Nat.gcd r₁ r₂
    let Δ : ℤ := a₂ * ((r₁ / g : ℕ) : ℤ) ^ 3 - a₁ * ((r₂ / g : ℕ) : ℤ) ^ 3
    let M_q := Nat.lcm r₁ r₂ * q
    obtain ⟨ha1_cop, ha2_cop, hgcd_le⟩ :=
      gcd_delta_le_mul hqr1 hqf hr1f hr2f hm1 hm2 hk3 hk3'

    have heq_block :
        K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ) =
        ∑ h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h (q * r₁ * r₂)),
          SwitchSqrt.bumpC ((h : ℝ) / (H_nat : ℝ)) *
            Kl3 ((a₁ : ZMod (r₁ * q)) * (h : ZMod (r₁ * q))) *
            conj (Kl3 ((a₂ : ZMod (r₂ * q)) * (h : ZMod (r₂ * q)))) := by
      unfold K3CorrBlock
      refine sum_congr rfl fun h _ => ?_
      have hKl_comm (r m k : ℕ) [NeZero (q * r)] [NeZero (r * q)]
          (A : ZMod (r * q)) (hA : A = (f₁ : ZMod (r * q)) * (k : ZMod (r * q)) *
            ((m : ZMod (r * q)) * (f₂ : ZMod (r * q)))⁻¹) :
          Kl30 (q * r) ((f₁ : ZMod (q * r)) * ((h * k : ℕ) : ZMod (q * r)) *
              ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹) =
          Kl3 (((A.val : ℤ) : ZMod (r * q)) * (h : ZMod (r * q))) := by
        rw [Kl30_eq]
        have hrew : ∀ (n : ℕ) (hn : q * r = n) [NeZero n],
            Kl3 ((f₁ : ZMod (q * r)) * ((h * k : ℕ) : ZMod (q * r)) *
              ((m : ZMod (q * r)) * (f₂ : ZMod (q * r)))⁻¹) =
            Kl3 ((f₁ : ZMod n) * ((h * k : ℕ) : ZMod n) *
              ((m : ZMod n) * (f₂ : ZMod n))⁻¹) := by
          intro n hn _; subst hn; rfl
        rw [hrew (r * q) (Nat.mul_comm q r)]
        congr 1
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hA, Nat.cast_mul]; ring
      rw [hKl_comm r₁ m₁ k₃ A₁ rfl, hKl_comm r₂ m₂ k₃' A₂ rfl]
    rw [heq_block]
    have hsmooth := hcorr hqsq hr1sq hr2sq hqr1 hqr2 a₁ a₂ ha1_cop ha2_cop (H_nat : ℝ) (3 * H_nat)
      (by exact_mod_cast hHnat) (by push_cast; linarith)

    have hMq_le_X2 : (M_q : ℝ) ≤ X ^ (2 : ℕ) := by
      have h1 : M_q ≤ Q * R ^ 2 := by
        have hlcm_le : Nat.lcm r₁ r₂ ≤ r₁ * r₂ := by
          have hm := Nat.gcd_mul_lcm r₁ r₂
          have hg1 : 1 ≤ Nat.gcd r₁ r₂ := Nat.gcd_pos_of_pos_left r₂ hr1_pos
          exact (Nat.le_mul_of_pos_left _ hg1).trans_eq hm
        have hqr_le : r₁ * r₂ ≤ R * R := Nat.mul_le_mul (mem_Icc.mp hr1I).2 (mem_Icc.mp hr2I).2
        have hqQ : q ≤ Q := (mem_Icc.mp hqI).2
        calc M_q = Nat.lcm r₁ r₂ * q := rfl
          _ ≤ (R * R) * Q := Nat.mul_le_mul (hlcm_le.trans hqr_le) hqQ
          _ = Q * R ^ 2 := by ring
      have h2 : Q * R ^ 2 ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 2 := by
        have hQRX : Q * R ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
          have hpos : 1 ≤ M_max * H₁ * H₂ * H₃ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMmax hH₁) hH₂) hH₃
          calc Q * R ≤ (Q * R) * (M_max * H₁ * H₂ * H₃) := Nat.le_mul_of_pos_right _ hpos
            _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
        have hRX : R ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
          have hpos : 1 ≤ Q * M_max * H₁ * H₂ * H₃ :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hMmax) hH₁) hH₂) hH₃
          calc R ≤ R * (Q * M_max * H₁ * H₂ * H₃) := Nat.le_mul_of_pos_right _ hpos
            _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
        calc Q * R ^ 2 = (Q * R) * R := by ring
          _ ≤ (Q * R * M_max * H₁ * H₂ * H₃) * (Q * R * M_max * H₁ * H₂ * H₃) := Nat.mul_le_mul hQRX hRX
          _ = (Q * R * M_max * H₁ * H₂ * H₃) ^ 2 := by ring
      dsimp only [X]; exact_mod_cast h1.trans h2
    have hMq_pow : (M_q : ℝ) ^ (δ / 4) ≤ X ^ (δ / 2) := by
      calc (M_q : ℝ) ^ (δ / 4) ≤ (X ^ (2 : ℕ)) ^ (δ / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hMq_le_X2 (by linarith)
        _ = X ^ (δ / 2) := by
            rw [← Real.rpow_natCast X 2, ← Real.rpow_mul (by linarith : 0 ≤ X)]; congr 1; push_cast; ring

    have hMq_g : (M_q : ℝ) * (g : ℝ) = (r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ) := by
      have hnat : M_q * g = r₁ * r₂ * q := by
        dsimp only [M_q, g]
        have := Nat.gcd_mul_lcm r₁ r₂
        calc Nat.lcm r₁ r₂ * q * Nat.gcd r₁ r₂ = (Nat.gcd r₁ r₂ * Nat.lcm r₁ r₂) * q := by ring
          _ = r₁ * r₂ * q := by rw [this]
      exact_mod_cast hnat
    have hMq_pos : (0 : ℝ) < (M_q : ℝ) := by exact_mod_cast NeZero.pos M_q
    have hsqrt_d3_le : Real.sqrt ((Nat.gcd D.natAbs q : ℕ) : ℝ) ≤ (Nat.gcd D.natAbs q : ℝ) := by
      have h1 : (Nat.gcd D.natAbs q : ℝ) ≤ (Nat.gcd D.natAbs q : ℝ) ^ 2 := by
        have hpos : (1 : ℝ) ≤ (Nat.gcd D.natAbs q : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right D.natAbs hq_pos
        rw [sq]; exact le_mul_of_one_le_right (by linarith only [hpos]) hpos
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
    have hsqrt_gcd : Real.sqrt ((Int.gcd Δ (q * g) : ℕ) : ℝ) ≤
        Real.sqrt (g : ℝ) * (Nat.gcd D.natAbs q : ℝ) := by
      have h1 : ((Int.gcd Δ (q * g) : ℕ) : ℝ) ≤ (g : ℝ) * (Nat.gcd D.natAbs q : ℝ) := by
        have : Int.gcd Δ (q * g) ≤ g * Int.gcd D q := by rw [Nat.mul_comm]; exact hgcd_le
        exact_mod_cast this
      calc Real.sqrt ((Int.gcd Δ (q * g) : ℕ) : ℝ)
          ≤ Real.sqrt ((g : ℝ) * (Nat.gcd D.natAbs q : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (g : ℝ) * Real.sqrt (Nat.gcd D.natAbs q : ℝ) := Real.sqrt_mul (Nat.cast_nonneg _) _
        _ ≤ Real.sqrt (g : ℝ) * (Nat.gcd D.natAbs q : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_d3_le (Real.sqrt_nonneg _)

    have htermA : Real.sqrt (M_q : ℝ) * Real.sqrt (g : ℝ) ≤ Real.sqrt (Q : ℝ) * (R : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), hMq_g]
      have hle : (r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ) ≤ (Q : ℝ) * (R : ℝ) ^ 2 := by
        have h1 : (r₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (mem_Icc.mp hr1I).2
        have h2 : (r₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (mem_Icc.mp hr2I).2
        have h3 : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (mem_Icc.mp hqI).2
        have h12 : (r₁ : ℝ) * (r₂ : ℝ) ≤ (R : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc (r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ) ≤ (R : ℝ) ^ 2 * (Q : ℝ) := mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
          _ = (Q : ℝ) * (R : ℝ) ^ 2 := by ring
      calc Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ)) ≤ Real.sqrt ((Q : ℝ) * (R : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (Q : ℝ) * Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
        _ = Real.sqrt (Q : ℝ) * (R : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg _)]

    have htermB : ((H_nat : ℝ) / (M_q : ℝ)) * Real.sqrt (M_q : ℝ) * Real.sqrt (g : ℝ) ≤
        ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (g : ℝ) := by
      have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left r₂ hr1_pos
      have hsq_r12q_pos : 0 < Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have heq_B : ((H_nat : ℝ) / (M_q : ℝ)) * Real.sqrt (M_q : ℝ) * Real.sqrt (g : ℝ) =
          (H_nat : ℝ) * (g : ℝ) / Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ)) := by
        have h1 : Real.sqrt (M_q : ℝ) * Real.sqrt (g : ℝ) = Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _), hMq_g]
        have h2 : Real.sqrt (M_q : ℝ) * Real.sqrt (M_q : ℝ) = (M_q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have h3 : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        rw [← h1]
        have hsM : Real.sqrt (M_q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMq_pos).ne'
        have hsg : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg_posR).ne'
        field_simp [hMq_pos.ne', hsM, hsg]
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [heq_B]
      have hdenom : Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ) ≤ Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ)) := by
        have hle : (Q₀ : ℝ) * (R₀ : ℝ) ^ 2 ≤ (r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ) := by
          have h1 : (R₀ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (mem_Icc.mp hr1I).1
          have h2 : (R₀ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (mem_Icc.mp hr2I).1
          have h3 : (Q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_Icc.mp hqI).1
          have h12 : (R₀ : ℝ) ^ 2 ≤ (r₁ : ℝ) * (r₂ : ℝ) := by rw [sq]; exact mul_le_mul h1 h2 hR₀_pos.le (Nat.cast_nonneg _)
          calc (Q₀ : ℝ) * (R₀ : ℝ) ^ 2 = (R₀ : ℝ) ^ 2 * (Q₀ : ℝ) := by ring
            _ ≤ (r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ) := mul_le_mul h12 h3 hQ₀_pos.le (by positivity)
        calc Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ) = Real.sqrt (Q₀ : ℝ) * Real.sqrt ((R₀ : ℝ) ^ 2) := by rw [Real.sqrt_sq hR₀_pos.le]
          _ = Real.sqrt ((Q₀ : ℝ) * (R₀ : ℝ) ^ 2) := (Real.sqrt_mul hQ₀_pos.le _).symm
          _ ≤ Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ)) := Real.sqrt_le_sqrt hle
      calc (H_nat : ℝ) * (g : ℝ) / Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ) * (q : ℝ))
          ≤ (H_nat : ℝ) * (g : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
        _ = ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (g : ℝ) := by ring
    have hmain_factor :
        ((H_nat : ℝ) / (M_q : ℝ) + 1) * Real.sqrt (M_q : ℝ) * Real.sqrt ((Int.gcd Δ (q * g) : ℕ) : ℝ) ≤
        (Real.sqrt (Q : ℝ) * (R : ℝ) + ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (g : ℝ)) *
          (Nat.gcd D.natAbs q : ℝ) := by
      calc
        ((H_nat : ℝ) / (M_q : ℝ) + 1) * Real.sqrt (M_q : ℝ) * Real.sqrt ((Int.gcd Δ (q * g) : ℕ) : ℝ)
          ≤ ((H_nat : ℝ) / (M_q : ℝ) + 1) * Real.sqrt (M_q : ℝ) * (Real.sqrt (g : ℝ) * (Nat.gcd D.natAbs q : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_gcd (by positivity)
        _ = (((H_nat : ℝ) / (M_q : ℝ)) * Real.sqrt (M_q : ℝ) * Real.sqrt (g : ℝ) +
              Real.sqrt (M_q : ℝ) * Real.sqrt (g : ℝ)) * (Nat.gcd D.natAbs q : ℝ) := by ring
        _ ≤ (((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (g : ℝ) +
              Real.sqrt (Q : ℝ) * (R : ℝ)) * (Nat.gcd D.natAbs q : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add htermB htermA) (Nat.cast_nonneg _)
        _ = _ := by ring
    calc
      ‖∑ h ∈ (Finset.Icc 1 (3 * H_nat)).filter (fun h => Nat.Coprime h (q * r₁ * r₂)), _‖
        ≤ C_corr * (M_q : ℝ) ^ (δ / 4) *
            (((H_nat : ℝ) / (M_q : ℝ) + 1) * Real.sqrt (M_q : ℝ) * Real.sqrt ((Int.gcd Δ (q * g) : ℕ) : ℝ)) := by
          simpa only [mul_assoc] using hsmooth
      _ ≤ (C_corr * X ^ (δ / 2)) *
            ((Real.sqrt (Q : ℝ) * (R : ℝ) +
              ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (g : ℝ)) * (Nat.gcd D.natAbs q : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMq_pow hC_corr.le) hmain_factor (by positivity) (by positivity)
      _ = _ := by ring

  have hsum_q (r₁ r₂ m₁ m₂ k₃ k₃' : ℕ)
      (hr1 : r₁ ∈ Rall) (hr2 : r₂ ∈ Rall) (hm1 : m₁ ∈ M_fin) (hm2 : m₂ ∈ M_fin)
      (hk3 : k₃ ∈ Finset.Icc 1 H₃) (hk3' : k₃' ∈ Finset.Icc 1 H₃)
      (hne : r₁ ^ 3 * k₃' * m₁ ≠ r₂ ^ 3 * k₃ * m₂) :
      (∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
        ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖) ≤
      (C_corr * C_d1 * X ^ δ) * (Q : ℝ) *
        (Real.sqrt (Q : ℝ) * (R : ℝ) + ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (Nat.gcd r₁ r₂ : ℝ)) := by
    let D : ℤ := ((r₁ ^ 3 * k₃' * m₁ : ℕ) : ℤ) - ((r₂ ^ 3 * k₃ * m₂ : ℕ) : ℤ)
    have hD_ne : D ≠ 0 := by dsimp only [D]; omega
    have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD_ne
    have hD_le_X3 : (D.natAbs : ℝ) ≤ X ^ (3 : ℕ) := by
      have hterm_le (r k m : ℕ) (hr : r ≤ R) (hk : k ≤ H₃) (hm : m ≤ M_max) :
          r ^ 3 * k * m ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := by
        have hRX : R ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
          have hpos : 1 ≤ Q * M_max * H₁ * H₂ * H₃ :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hMmax) hH₁) hH₂) hH₃
          calc R ≤ R * (Q * M_max * H₁ * H₂ * H₃) := Nat.le_mul_of_pos_right _ hpos
            _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
        have h12 : R * (H₃ * M_max) ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
          have hpos : 1 ≤ Q * H₁ * H₂ := Nat.mul_pos (Nat.mul_pos hQ1 hH₁) hH₂
          calc R * (H₃ * M_max) ≤ (R * (H₃ * M_max)) * (Q * H₁ * H₂) := Nat.le_mul_of_pos_right _ hpos
            _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
        calc r ^ 3 * k * m = r ^ 3 * (k * m) := by ring
          _ ≤ R ^ 3 * (H₃ * M_max) := Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) (Nat.mul_le_mul hk hm)
          _ = R ^ 2 * (R * (H₃ * M_max)) := by ring
          _ ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 2 * (Q * R * M_max * H₁ * H₂ * H₃) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hRX 2) h12
          _ = (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := by ring
      have hA := hterm_le r₁ k₃' m₁ (mem_Icc.mp (mem_filter.mp hr1).1).2 (mem_Icc.mp hk3').2 (mem_Icc.mp (hMsub hm1)).2
      have hB := hterm_le r₂ k₃ m₂ (mem_Icc.mp (mem_filter.mp hr2).1).2 (mem_Icc.mp hk3).2 (mem_Icc.mp (hMsub hm2)).2
      have hDnat : D.natAbs ≤ (Q * R * M_max * H₁ * H₂ * H₃) ^ 3 := by dsimp only [D]; omega
      dsimp only [X]; exact_mod_cast hDnat
    have htau_D : (D.natAbs.divisors.card : ℝ) ≤ C_d1 * X ^ (δ / 2) := by
      have h1 : (D.natAbs.divisors.card : ℝ) ≤ C_d1 * (D.natAbs : ℝ) ^ (δ / 6) := by
        simpa only [pow_one] using hdiv1 D.natAbs hD1
      calc _ ≤ C_d1 * (X ^ (3 : ℕ)) ^ (δ / 6) :=
            h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_X3 (by linarith)) hC_d1.le)
        _ = C_d1 * X ^ (δ / 2) := by
            rw [← Real.rpow_natCast X 3, ← Real.rpow_mul (by linarith : 0 ≤ X)]; congr 2; push_cast; ring
    have hQsub : QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃' ⊆ Finset.Icc 1 Q := fun q hq => by
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
    let K_fac : ℝ := Real.sqrt (Q : ℝ) * (R : ℝ) + ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (Nat.gcd r₁ r₂ : ℝ)
    calc
      (∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
          ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖)
        ≤ ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
            (C_corr * X ^ (δ / 2) * K_fac) * (Nat.gcd D.natAbs q : ℝ) := by
          refine sum_le_sum fun q hq => ?_
          exact (hblock_off r₁ r₂ m₁ m₂ k₃ k₃' q hr1 hr2 hq).trans_eq (by dsimp only [K_fac]; ring)
      _ = (C_corr * X ^ (δ / 2) * K_fac) *
            ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃', (Nat.gcd D.natAbs q : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (C_corr * X ^ (δ / 2) * K_fac) * ∑ q ∈ Finset.Icc 1 Q, (Nat.gcd D.natAbs q : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hQsub fun _ _ _ => Nat.cast_nonneg _)
            (by dsimp only [K_fac]; positivity)
      _ ≤ (C_corr * X ^ (δ / 2) * K_fac) * ((Q : ℝ) * (C_d1 * X ^ (δ / 2))) :=
          mul_le_mul_of_nonneg_left ((sum_gcd_Icc_le Q D.natAbs hD1).trans
            (mul_le_mul_of_nonneg_left htau_D (Nat.cast_nonneg Q))) (by dsimp only [K_fac]; positivity)
      _ = (C_corr * C_d1 * (X ^ (δ / 2) * X ^ (δ / 2))) * (Q : ℝ) * K_fac := by ring
      _ = (C_corr * C_d1 * X ^ δ) * (Q : ℝ) * K_fac := by rw [hX_split]

  have hRsub : Rall ⊆ Finset.Icc 1 R := fun r hr => by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hr).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hQ32 : (Q : ℝ) * Real.sqrt (Q : ℝ) = (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (Q : ℝ)]
    rw [← Real.rpow_add hQpos]; congr 1; norm_num
  have hHnat_le : (H_nat : ℝ) ≤ (H₁ : ℝ) * (H₂ : ℝ) := by exact_mod_cast hHle
  have hMcard : (M_fin.card : ℝ) ≤ (M_max : ℝ) := by
    exact_mod_cast (card_le_card hMsub).trans_eq (by simp)
  calc
    (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
      ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
        if r₁ ^ 3 * k₃' * m₁ ≠ r₂ ^ 3 * k₃ * m₂ then
          ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
            ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
        else 0)
      ≤ ∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ _m₁ ∈ M_fin, ∑ _m₂ ∈ M_fin,
          ∑ _k₃ ∈ Finset.Icc 1 H₃, ∑ _k₃' ∈ Finset.Icc 1 H₃,
            ((C_corr * C_d1 * X ^ δ) * (Q : ℝ) *
              (Real.sqrt (Q : ℝ) * (R : ℝ) + ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (Nat.gcd r₁ r₂ : ℝ))) := by
        refine sum_le_sum fun r₁ hr1 => sum_le_sum fun r₂ hr2 =>
          sum_le_sum fun m₁ hm1 => sum_le_sum fun m₂ hm2 =>
            sum_le_sum fun k₃ hk3 => sum_le_sum fun k₃' hk3' => ?_
        split_ifs with hne
        · exact hsum_q r₁ r₂ m₁ m₂ k₃ k₃' hr1 hr2 hm1 hm2 hk3 hk3' hne
        · positivity
    _ = (C_corr * C_d1 * X ^ δ) * (Q : ℝ) * (M_fin.card : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 *
          (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall,
            (Real.sqrt (Q : ℝ) * (R : ℝ) + ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (Nat.gcd r₁ r₂ : ℝ))) := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_sum]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ (C_corr * C_d1 * X ^ δ) * (Q : ℝ) * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 *
          (∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R,
            (Real.sqrt (Q : ℝ) * (R : ℝ) + ((H_nat : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * (Nat.gcd r₁ r₂ : ℝ))) := by
        refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
        · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hMcard 2) (by positivity)) (by positivity)
        · refine (sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => sum_nonneg fun _ _ => by positivity).trans ?_
          exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => by positivity
    _ ≤ (C_corr * C_d1 * X ^ δ) * (Q : ℝ) * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 *
          ((R : ℝ) ^ 2 * (Real.sqrt (Q : ℝ) * (R : ℝ)) +
            ((H₁ : ℝ) * (H₂ : ℝ) / (Real.sqrt (Q₀ : ℝ) * (R₀ : ℝ))) * ((R : ℝ) ^ 2 * (Real.log (R : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp_rw [sum_add_distrib, ← mul_sum]
        refine add_le_add ?_ ?_
        · simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; linarith
        · exact mul_le_mul (div_le_div_of_nonneg_right hHnat_le (by positivity))
            (sum_pair_gcd_Icc_le R hR1) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = C_corr * C_d1 * X ^ δ *
          (((Q : ℝ) * Real.sqrt (Q : ℝ)) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 +
           ((Q : ℝ) / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) *
             (Real.log (R : ℝ) + 1) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 * (M_max : ℝ) ^ 2) := by
        have hsqQ0 : Real.sqrt (Q₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ₀_pos).ne'
        field_simp [hsqQ0, hR₀_pos.ne']
    _ = _ := by rw [hQ32]




theorem triple_K3_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max : ℕ)
        (P₁ P₂ P₃ : ℕ → Prop) (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        1 ≤ Q₀ → Q₀ ≤ Q → 1 ≤ R₀ → R₀ ≤ R →
        1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ → 1 ≤ M_max →
        M_fin ⊆ Finset.Icc 1 M_max →
        (∀ q r, ‖c q r‖ ≤ 1) → (∀ m ∈ M_fin, ‖α m‖ ≤ 1) →
        let X : ℝ := ((Q * R * M_max * H₁ * H₂ * H₃ : ℕ) : ℝ)
        ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ^ 2 ≤
          C * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * X ^ δ *
            ((Q : ℝ) ^ 2 * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) +
             (Q : ℝ) ^ ((5 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 +
             ((Q : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) * (Real.log (R : ℝ) + 1) *
               (M_max : ℝ) ^ 2 * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) ^ 2) := by
  obtain ⟨C_cs, hC_cs, hcs⟩ := k3_cauchy_schwarz_h (δ := δ / 2) (by linarith)
  obtain ⟨C_diag, hC_diag, hdiag⟩ := k3_diag_bound (δ := δ / 2) (by linarith)
  obtain ⟨C_off, hC_off, hoff⟩ := k3_offdiag_bound (δ := δ / 2) (by linarith)
  refine ⟨2 * C_cs * max C_diag C_off, by positivity, ?_⟩
  intro f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max P₁ P₂ P₃ M_fin c α hQ₀ hQ hR₀ hR hH₁ hH₂ hH₃ hMmax hMsub hc hα X
  have hQ1 : 1 ≤ Q := by omega
  have hR1 : 1 ≤ R := by omega
  have hH12_pos : (0 : ℝ) < ((H₁ * H₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH₁ hH₂
  have hX1 : (1 : ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hR1) hMmax) hH₁) hH₂) hH₃
  let B_dyad : ℝ :=
    max C_diag C_off * X ^ (δ / 2) *
      ((Q : ℝ) * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) +
       (Q : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 +
       ((Q : ℝ) / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) *
         (Real.log (R : ℝ) + 1) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 * (M_max : ℝ) ^ 2)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) + 1 := by linarith [Real.log_nonneg (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ))]
  have hB_nn : 0 ≤ B_dyad := by dsimp only [B_dyad]; positivity
  have hdyad := k3_dyadic_smooth_majorant f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₃ M_fin c α hH₁ hH₂ hc hα hB_nn ?_
  · have hstep1 := hcs f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α hQ₀ hQ hH₁ hH₂
    have hH12_pow : ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ / 2) ≤ (H₁ : ℝ) * (H₂ : ℝ) * X ^ (δ / 2) := by
      rw [Real.rpow_add hH12_pos, Real.rpow_one, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) (by positivity)
      dsimp only [X]
      have h1 : H₁ * H₂ ≤ Q * R * M_max * H₁ * H₂ * H₃ := by
        have hpos : 1 ≤ Q * R * M_max * H₃ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ1 hR1) hMmax) hH₃
        calc H₁ * H₂ ≤ (H₁ * H₂) * (Q * R * M_max * H₃) := Nat.le_mul_of_pos_right _ hpos
          _ = Q * R * M_max * H₁ * H₂ * H₃ := by ring
      exact_mod_cast h1
    have hX_split : X ^ (δ / 2) * X ^ (δ / 2) = X ^ δ := by
      rw [← Real.rpow_add (by linarith : 0 < X)]; congr 1; ring
    have hQ52 : (Q : ℝ) * (Q : ℝ) ^ ((3 : ℝ) / 2) = (Q : ℝ) ^ ((5 : ℝ) / 2) := by
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
      conv_lhs => arg 1; rw [← Real.rpow_one (Q : ℝ)]
      rw [← Real.rpow_add hQpos]; congr 1; norm_num
    have hlogH_nn : 0 ≤ Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast Nat.mul_pos hH₁ hH₂ : (1 : ℝ) ≤ ((H₁ * H₂ : ℕ) : ℝ))]
    calc
      ‖K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α‖ ^ 2
        ≤ C_cs * (Q : ℝ) * ((H₁ * H₂ : ℕ) : ℝ) ^ (1 + δ / 2) *
            (2 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * B_dyad) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hdyad (by positivity))
      _ ≤ C_cs * (Q : ℝ) * ((H₁ : ℝ) * (H₂ : ℝ) * X ^ (δ / 2)) *
            (2 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * B_dyad) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hH12_pow (by positivity)) (by positivity)
      _ = 2 * C_cs * max C_diag C_off * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) *
            (X ^ (δ / 2) * X ^ (δ / 2)) *
            ((Q : ℝ) ^ 2 * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) +
             ((Q : ℝ) * (Q : ℝ) ^ ((3 : ℝ) / 2)) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 +
             ((Q : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) * (Real.log (R : ℝ) + 1) *
               (M_max : ℝ) ^ 2 * (H₁ : ℝ) ^ 2 * (H₂ : ℝ) ^ 2 * (H₃ : ℝ) ^ 2) := by
          dsimp only [B_dyad]; ring
      _ = _ := by rw [hX_split, hQ52]
  · intro H_nat hHnat hHle
    let Rall := (Finset.Icc R₀ R).filter (fun r => Squarefree r ∧ Nat.Coprime r (f₁.natAbs * f₂))
    have hsplit :
        (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
              ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖) =
        (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂ then
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
            else 0) +
        (∑ r₁ ∈ Rall, ∑ r₂ ∈ Rall, ∑ m₁ ∈ M_fin, ∑ m₂ ∈ M_fin,
          ∑ k₃ ∈ Finset.Icc 1 H₃, ∑ k₃' ∈ Finset.Icc 1 H₃,
            if r₁ ^ 3 * k₃' * m₁ ≠ r₂ ^ 3 * k₃ * m₂ then
              ∑ q ∈ QValidSet f₁ f₂ Q₀ Q r₁ r₂ m₁ m₂ k₃ k₃',
                ‖K3CorrBlock f₁ f₂ q r₁ r₂ m₁ m₂ k₃ k₃' (3 * H_nat) (H_nat : ℝ)‖
            else 0) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => sum_congr rfl fun m₁ _ =>
        sum_congr rfl fun m₂ _ => sum_congr rfl fun k₃ _ => sum_congr rfl fun k₃' _ => ?_
      by_cases h : r₁ ^ 3 * k₃' * m₁ = r₂ ^ 3 * k₃ * m₂ <;> simp [h]
    rw [hsplit]
    have hd := hdiag f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max H_nat M_fin hQ₀ hQ hR₀ hR hH₁ hH₂ hH₃ hMmax hHnat hHle hMsub
    have ho := hoff f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ M_max H_nat M_fin hQ₀ hQ hR₀ hR hH₁ hH₂ hH₃ hMmax hHnat hHle hMsub
    have hd2 : C_diag * X ^ (δ / 2) * ((Q : ℝ) * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ)) ≤
        max C_diag C_off * X ^ (δ / 2) * ((Q : ℝ) * (R : ℝ) * (M_max : ℝ) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    have ho2 : C_off * X ^ (δ / 2) *
          ((Q : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 +
           ((Q : ℝ) / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) *
             (Real.log (R : ℝ) + 1) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 * (M_max : ℝ) ^ 2) ≤
        max C_diag C_off * X ^ (δ / 2) *
          ((Q : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₃ : ℝ) ^ 2 +
           ((Q : ℝ) / Real.sqrt (Q₀ : ℝ)) * ((R : ℝ) ^ 2 / (R₀ : ℝ)) *
             (Real.log (R : ℝ) + 1) * (H₁ : ℝ) * (H₂ : ℝ) * (H₃ : ℝ) ^ 2 * (M_max : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    dsimp only [B_dyad]
    linarith [hd.trans hd2, ho.trans ho2]



end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
