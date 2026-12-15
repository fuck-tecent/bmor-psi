import Conjectures.Goldbach.PcSphericalMeanSquare.RamanujanModel

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PCMom PCFourier PCDist
open scoped Classical

namespace PCSphere

theorem ee_add_int_cast (x : ℝ) (k : ℤ) : ee (x + (k : ℝ)) = ee x := by
  rw [ee_add, ee_int, mul_one]

theorem nat_coprime_to_int {a b : ℕ} (h : a.Coprime b) : IsCoprime (a : ℤ) (b : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr h

theorem int_isCoprime_to_nat {a b : ℕ} (h : IsCoprime (a : ℤ) (b : ℤ)) : a.Coprime b :=
  Int.isCoprime_iff_nat_coprime.mp h

theorem B_tail_fourier_eq {b H : ℕ} (lo_t hi_t : Fin H → ℕ) (θ : ℝ) :
    let B_tail := Fintype.piFinset (fun i : Fin H => Icc (lo_t i) (hi_t i))
    let m_t : ℕ → ℕ := fun i =>
      if hi' : i < H then (Icc (lo_t ⟨i, hi'⟩) (hi_t ⟨i, hi'⟩)).card else b
    ‖∑ w ∈ B_tail, ee ((valD b w : ℝ) * θ)‖ =
      (B_tail.card : ℝ) * PCDist.A b m_t H θ := by
  intro B_tail m_t
  let f : Fin H → ℕ → ℂ := fun i n => ee ((n : ℝ) * ((b : ℝ) ^ (i : ℕ) * θ))
  have hprod : (∑ w ∈ B_tail, ee ((valD b w : ℝ) * θ)) =
      ∏ i : Fin H, ∑ n ∈ Icc (lo_t i) (hi_t i), f i n := by
    dsimp only [B_tail]
    rw [prod_univ_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [valD, Nat.cast_sum, sum_mul, PCDist.ee_sum]
    refine prod_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [Nat.cast_mul, Nat.cast_pow]
    congr 1
    ring
  rw [hprod, norm_prod]
  have hcard : (B_tail.card : ℝ) = ∏ i : Fin H, ((Icc (lo_t i) (hi_t i)).card : ℝ) := by
    dsimp only [B_tail]
    rw [Fintype.card_piFinset, Nat.cast_prod]
  rw [hcard]
  unfold PCDist.A
  rw [← Fin.prod_univ_eq_prod_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  dsimp only [f, m_t]
  rw [PCDist.ee_digit, dite_eq_left_of_eq_true (eq_true i.2)]

theorem coprime_nat_mod {a d : ℕ} (hd : 1 ≤ d) :
    (Nat.mod a d).Coprime d ↔ a.Coprime d := by
  have _ := hd
  change (HMod.hMod a d).Coprime d ↔ a.Coprime d
  exact Nat.coprime_iff_gcd_eq_one.trans
    ((Nat.gcd_rec d a).symm ▸ (Nat.gcd_comm d a ▸ Nat.coprime_iff_gcd_eq_one.symm))

theorem units0_mul_mod_bij {d b : ℕ} (hd : 1 ≤ d) (hcop : d.Coprime b) (F : ℕ → ℝ) :
    ∑ a ∈ units0 d, F (Nat.mod (b * a) d) = ∑ a ∈ units0 d, F a := by
  let φ_m : ℕ → ℕ := fun a => Nat.mod (b * a) d
  have hmaps : ∀ a ∈ units0 d, φ_m a ∈ units0 d := by
    intro a ha
    obtain ⟨_, hac⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · change HMod.hMod (b * a) d < d
      exact Nat.mod_lt _ (by omega)
    · rw [coprime_nat_mod hd]
      exact hcop.symm.mul_left hac
  have hinj : Set.InjOn φ_m ((units0 d : Finset ℕ) : Set ℕ) := by
    intro a₁ h₁ a₂ h₂ heq
    have hlt₁ : a₁ < d := mem_range.mp (mem_filter.mp h₁).1
    have hlt₂ : a₂ < d := mem_range.mp (mem_filter.mp h₂).1
    have hmod_z : Int.ModEq (d : ℤ) ((b * a₁ : ℕ) : ℤ) ((b * a₂ : ℕ) : ℤ) := by
      have hmn : Nat.ModEq d (b * a₁) (b * a₂) := heq
      exact Int.natCast_modEq_iff.mpr hmn
    have hdvd_ba : (d : ℤ) ∣ (b : ℤ) * ((a₂ : ℤ) - (a₁ : ℤ)) := by
      have h1 := Int.modEq_iff_dvd.mp hmod_z
      convert h1 using 1
      push_cast
      ring
    have hcop_z : IsCoprime (d : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hdvd_a : (d : ℤ) ∣ ((a₂ : ℤ) - (a₁ : ℤ)) := hcop_z.dvd_of_dvd_mul_left hdvd_ba
    obtain ⟨k, hk⟩ := hdvd_a
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  have himg : (units0 d).image φ_m = units0 d :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hmaps) (by rw [card_image_of_injOn hinj])
  conv_rhs => rw [← himg, sum_image hinj]

def crt_pair (s r : ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.mod (p.1 * r + p.2 * s) (s * r)

theorem units0_crt_bij {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hcop : s.Coprime r) :
    Set.InjOn (crt_pair s r) ((units0 s ×ˢ units0 r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
    (units0 s ×ˢ units0 r).image (crt_pair s r) = units0 (s * r) ∧
    (∀ (A : ℤ) (p : ℕ × ℕ),
      ee ((crt_pair s r p : ℝ) * (A : ℝ) / ((s * r : ℕ) : ℝ)) =
        ee ((p.1 : ℝ) * (A : ℝ) / (s : ℝ)) * ee ((p.2 : ℝ) * (A : ℝ) / (r : ℝ))) := by
  have hsr : 1 ≤ s * r := Nat.mul_pos hs hr
  have hmaps : ∀ p ∈ units0 s ×ˢ units0 r, crt_pair s r p ∈ units0 (s * r) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have huc : u.Coprime s := (mem_filter.mp hu).2
    have hvc : v.Coprime r := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · unfold crt_pair
      change HMod.hMod (u * r + v * s) (s * r) < s * r
      exact Nat.mod_lt _ (by omega)
    · unfold crt_pair
      rw [coprime_nat_mod hsr, Nat.coprime_mul_iff_right]
      refine ⟨?_, ?_⟩
      · rw [Nat.coprime_add_mul_right_left]
        exact huc.mul_left hcop.symm
      · rw [add_comm, Nat.coprime_add_mul_right_left]
        exact hvc.mul_left hcop
  have hinj : Set.InjOn (crt_pair s r) ((units0 s ×ˢ units0 r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    obtain ⟨hu₁, hv₁⟩ := mem_product.mp h₁
    obtain ⟨hu₂, hv₂⟩ := mem_product.mp h₂
    have hu₁_lt : u₁ < s := mem_range.mp (mem_filter.mp hu₁).1
    have hu₂_lt : u₂ < s := mem_range.mp (mem_filter.mp hu₂).1
    have hv₁_lt : v₁ < r := mem_range.mp (mem_filter.mp hv₁).1
    have hv₂_lt : v₂ < r := mem_range.mp (mem_filter.mp hv₂).1
    have hmn : Nat.ModEq (s * r) (u₁ * r + v₁ * s) (u₂ * r + v₂ * s) := heq
    have hdvd_sr := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmn)
    have hdvd_s : (s : ℤ) ∣ (r : ℤ) * ((u₂ : ℤ) - (u₁ : ℤ)) := by
      have h1 : (s : ℤ) ∣ (((u₂ * r + v₂ * s : ℕ) : ℤ) - ((u₁ * r + v₁ * s : ℕ) : ℤ)) :=
        dvd_trans ⟨(r : ℤ), by push_cast; ring⟩ hdvd_sr
      have h2 : (s : ℤ) ∣ (s : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) := dvd_mul_right _ _
      have hsub := dvd_sub h1 h2
      convert hsub using 1
      push_cast
      ring
    have hdvd_r : (r : ℤ) ∣ (s : ℤ) * ((v₂ : ℤ) - (v₁ : ℤ)) := by
      have h1 : (r : ℤ) ∣ (((u₂ * r + v₂ * s : ℕ) : ℤ) - ((u₁ * r + v₁ * s : ℕ) : ℤ)) :=
        dvd_trans ⟨(s : ℤ), by push_cast; ring⟩ hdvd_sr
      have h2 : (r : ℤ) ∣ (r : ℤ) * ((u₂ : ℤ) - (u₁ : ℤ)) := dvd_mul_right _ _
      have hsub := dvd_sub h1 h2
      convert hsub using 1
      push_cast
      ring
    have hu_dvd : (s : ℤ) ∣ ((u₂ : ℤ) - (u₁ : ℤ)) :=
      (nat_coprime_to_int hcop).dvd_of_dvd_mul_left hdvd_s
    have hv_dvd : (r : ℤ) ∣ ((v₂ : ℤ) - (v₁ : ℤ)) :=
      (nat_coprime_to_int hcop.symm).dvd_of_dvd_mul_left hdvd_r
    obtain ⟨ku, hku⟩ := hu_dvd
    obtain ⟨kv, hkv⟩ := hv_dvd
    have hku0 : ku = 0 := by nlinarith
    have hkv0 : kv = 0 := by nlinarith
    rw [hku0, mul_zero] at hku
    rw [hkv0, mul_zero] at hkv
    exact Prod.ext (by omega) (by omega)
  have himg : (units0 s ×ˢ units0 r).image (crt_pair s r) = units0 (s * r) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hmaps) ?_
    rw [card_image_of_injOn hinj, card_product, units0_card hs, units0_card hr,
      units0_card hsr, Nat.totient_mul hcop]
  refine ⟨hinj, himg, fun A ⟨u, v⟩ => ?_⟩
  unfold crt_pair
  dsimp only
  let q_div : ℕ := (u * r + v * s) / (s * r)
  have hdiv_mod : Nat.mod (u * r + v * s) (s * r) + (s * r) * q_div = u * r + v * s :=
    Nat.mod_add_div (u * r + v * s) (s * r)
  have hcast_eq : (Nat.mod (u * r + v * s) (s * r) : ℝ) =
      (u : ℝ) * (r : ℝ) + (v : ℝ) * (s : ℝ) - ((s * r : ℕ) : ℝ) * (q_div : ℝ) := by
    have hc : ((Nat.mod (u * r + v * s) (s * r) + (s * r) * q_div : ℕ) : ℝ) =
        ((u * r + v * s : ℕ) : ℝ) := congrArg Nat.cast hdiv_mod
    push_cast at hc ⊢
    linarith
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hsr_ne : ((s * r : ℕ) : ℝ) ≠ 0 := by positivity
  have hphase : (Nat.mod (u * r + v * s) (s * r) : ℝ) * (A : ℝ) / ((s * r : ℕ) : ℝ) =
      ((u : ℝ) * (A : ℝ) / (s : ℝ) + (v : ℝ) * (A : ℝ) / (r : ℝ)) +
        ((-(q_div : ℤ) * A : ℤ) : ℝ) := by
    rw [hcast_eq]
    push_cast
    field_simp
    ring
  rw [hphase, ee_add_int_cast, ee_add]

theorem units0_diag_sum {r : ℕ} (hr : 1 ≤ r) {η_s : ℤ} (hη : η_s = 1 ∨ η_s = -1)
    (A₁ T₁ : ℤ) :
    ∑ p ∈ (units0 r ×ˢ units0 r).filter (fun p => (r : ℤ) ∣ ((p.1 : ℤ) + η_s * (p.2 : ℤ))),
      ee ((p.1 : ℝ) * (A₁ : ℝ) / (r : ℝ)) *
        ee ((p.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (r : ℝ)) =
      ((ramR r T₁ : ℝ) : ℂ) := by
  let P_diag := (units0 r ×ˢ units0 r).filter (fun p => (r : ℤ) ∣ ((p.1 : ℤ) + η_s * (p.2 : ℤ)))
  let v1_of : ℕ → ℕ := fun v₂ => (Int.emod (-η_s * (v₂ : ℤ)) (r : ℤ)).toNat
  have hr_z : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hv1_spec : ∀ v₂ ∈ units0 r,
      v1_of v₂ ∈ units0 r ∧ ((r : ℤ) ∣ ((v1_of v₂ : ℤ) + η_s * (v₂ : ℤ))) := by
    intro v₂ hv₂
    obtain ⟨hv₂_rng, hv₂_cop⟩ := mem_filter.mp hv₂
    have hem_nn : 0 ≤ Int.emod (-η_s * (v₂ : ℤ)) (r : ℤ) := Int.emod_nonneg _ hr_z.ne'
    have hem_lt : Int.emod (-η_s * (v₂ : ℤ)) (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ hr_z
    have hcast_v1 : ((v1_of v₂ : ℕ) : ℤ) = Int.emod (-η_s * (v₂ : ℤ)) (r : ℤ) :=
      Int.toNat_of_nonneg hem_nn
    have hlt_nat : v1_of v₂ < r := by
      have : ((v1_of v₂ : ℕ) : ℤ) < (r : ℤ) := hcast_v1.trans_lt hem_lt
      exact_mod_cast this
    have hdvd : (r : ℤ) ∣ ((v1_of v₂ : ℤ) + η_s * (v₂ : ℤ)) := by
      rw [hcast_v1]
      have hm : Int.ModEq (r : ℤ) (Int.emod (-η_s * (v₂ : ℤ)) (r : ℤ)) (-η_s * (v₂ : ℤ)) :=
        Int.mod_modEq _ _
      have hd := Int.modEq_iff_dvd.mp hm.symm
      convert hd using 1
      ring
    have hcop_v1 : (v1_of v₂).Coprime r := by
      apply int_isCoprime_to_nat
      obtain ⟨k, hk⟩ := hdvd
      have heq_v1 : (v1_of v₂ : ℤ) = -η_s * (v₂ : ℤ) + (r : ℤ) * k := by linarith
      rw [heq_v1]
      have hcop_v2z : IsCoprime (v₂ : ℤ) (r : ℤ) := nat_coprime_to_int hv₂_cop
      have hcop_eta : IsCoprime (-η_s * (v₂ : ℤ)) (r : ℤ) := by
        rcases hη with rfl | rfl
        · simpa using hcop_v2z.neg_left
        · simpa using hcop_v2z
      exact hcop_eta.add_mul_left_left k
    exact ⟨mem_filter.mpr ⟨mem_range.mpr hlt_nat, hcop_v1⟩, hdvd⟩
  rw [← ram_units0_eq hr T₁]
  symm
  refine sum_bij (fun v₂ _ => (v1_of v₂, v₂)) ?_ ?_ ?_ ?_
  · intro v₂ hv₂
    obtain ⟨hv1, hd⟩ := hv1_spec v₂ hv₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hv₂⟩, hd⟩
  · intro a₁ _ a₂ _ heq
    exact congrArg Prod.snd heq
  · rintro ⟨v₁, v₂⟩ hp
    obtain ⟨hprod, hdvd⟩ := mem_filter.mp hp
    obtain ⟨hv₁, hv₂⟩ := mem_product.mp hprod
    have hv₁_lt : v₁ < r := mem_range.mp (mem_filter.mp hv₁).1
    have hv1_lt' : v1_of v₂ < r := mem_range.mp (mem_filter.mp (hv1_spec v₂ hv₂).1).1
    have hdvd_diff : (r : ℤ) ∣ ((v₁ : ℤ) - (v1_of v₂ : ℤ)) := by
      have hd2 := (hv1_spec v₂ hv₂).2
      have hs := dvd_sub hdvd hd2
      convert hs using 1
      ring
    obtain ⟨k, hk⟩ := hdvd_diff
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact ⟨v₂, hv₂, Prod.ext (by omega) rfl⟩
  · intro v₂ hv₂
    dsimp only
    obtain ⟨k, hk⟩ := (hv1_spec v₂ hv₂).2
    have hv1_eq : (v1_of v₂ : ℝ) = -(η_s : ℝ) * (v₂ : ℝ) + (r : ℝ) * (k : ℝ) := by
      have hkz : (v1_of v₂ : ℤ) = -η_s * (v₂ : ℤ) + (r : ℤ) * k := by linarith
      exact_mod_cast hkz
    rw [ ← ee_add]
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hph : (v1_of v₂ : ℝ) * (A₁ : ℝ) / (r : ℝ) +
        (v₂ : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (r : ℝ) =
        (v₂ : ℝ) * (T₁ : ℝ) / (r : ℝ) + ((k * A₁ : ℤ) : ℝ) := by
      rw [hv1_eq]
      push_cast
      field_simp
      ring
    rw [hph, ee_add_int_cast]

def P_compat (d s₁ s₂ a : ℕ) (η_s : ℤ) : Finset (ℕ × ℕ) :=
  (units0 s₁ ×ˢ units0 s₂).filter (fun p =>
    (d : ℤ) ∣ ((p.1 : ℤ) * ((d / s₁ : ℕ) : ℤ) +
      η_s * (p.2 : ℤ) * ((d / s₂ : ℕ) : ℤ) - (a : ℤ)))

theorem s_pair_count_le {d s₁ s₂ a : ℕ} {η_s : ℤ}
    (hd : 1 ≤ d) (hsq_d : Squarefree d) (hs₁ : s₁ ∣ d) (hs₂ : s₂ ∣ d)
    (hlcm : s₁.lcm s₂ = d) (hη : η_s = 1 ∨ η_s = -1) :
    ((P_compat d s₁ s₂ a η_s).card : ℝ) / ((s₁.totient : ℝ) * (s₂.totient : ℝ)) ≤
      1 / (d.totient : ℝ) := by
  have hs₁_pos : 1 ≤ s₁ := Nat.pos_of_dvd_of_pos hs₁ hd
  have hs₂_pos : 1 ≤ s₂ := Nat.pos_of_dvd_of_pos hs₂ hd
  let g := s₁.gcd s₂
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left s₂ hs₁_pos
  have hsq_s₁ : Squarefree s₁ := hsq_d.squarefree_of_dvd hs₁
  have hgd₁ : g ∣ s₁ := Nat.gcd_dvd_left s₁ s₂
  have hgd₂ : g ∣ s₂ := Nat.gcd_dvd_right s₁ s₂
  have hmul_eq : g * d = s₁ * s₂ := by
    dsimp only [g]
    rw [← hlcm]
    exact Nat.gcd_mul_lcm s₁ s₂
  have hq₁_eq : d / s₁ = s₂ / g := by
    have h1 : s₁ * (s₂ / g) = d := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      have hdiv2 : g * (s₂ / g) = s₂ := Nat.mul_div_cancel' hgd₂
      nlinarith [hmul_eq, hdiv2]
    rw [← h1, Nat.mul_div_cancel_left _ hs₁_pos]
  have hq₂_eq : d / s₂ = s₁ / g := by
    have h1 : s₂ * (s₁ / g) = d := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      have hdiv1 : g * (s₁ / g) = s₁ := Nat.mul_div_cancel' hgd₁
      nlinarith [hmul_eq, hdiv1]
    rw [← h1, Nat.mul_div_cancel_left _ hs₂_pos]
  have hcop_q : (s₁ / g).Coprime (s₂ / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_g_q₂ : g.Coprime (s₁ / g) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : p ∣ g := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ (s₁ / g) := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hp2 : p * p ∣ s₁ := (Nat.mul_div_cancel' hgd₁) ▸ mul_dvd_mul h1 h2
    exact hp.not_isUnit (hsq_s₁ p hp2)
  let proj : ℕ × ℕ → ℕ := fun p => Nat.mod p.1 g
  have hmaps : ∀ p ∈ P_compat d s₁ s₂ a η_s, proj p ∈ units0 g := by
    rintro ⟨u₁, u₂⟩ hp
    have hu₁ := (mem_product.mp (mem_filter.mp hp).1).1
    have hu₁_cop : u₁.Coprime s₁ := (mem_filter.mp hu₁).2
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · dsimp only [proj]
      change HMod.hMod u₁ g < g
      exact Nat.mod_lt u₁ hg_pos
    · dsimp only [proj]
      rw [coprime_nat_mod hg_pos]
      exact hu₁_cop.coprime_dvd_right hgd₁
  have hinj : Set.InjOn proj ((P_compat d s₁ s₂ a η_s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨u₁, u₂⟩ h₁ ⟨v₁, v₂⟩ h₂ heq
    obtain ⟨hp₁, hd₁⟩ := mem_filter.mp h₁
    obtain ⟨hp₂, hd₂⟩ := mem_filter.mp h₂
    have hu₁_lt : u₁ < s₁ := mem_range.mp (mem_filter.mp (mem_product.mp hp₁).1).1
    have hv₁_lt : v₁ < s₁ := mem_range.mp (mem_filter.mp (mem_product.mp hp₂).1).1
    have hu₂_lt : u₂ < s₂ := mem_range.mp (mem_filter.mp (mem_product.mp hp₁).2).1
    have hv₂_lt : v₂ < s₂ := mem_range.mp (mem_filter.mp (mem_product.mp hp₂).2).1
    have hdiff_d : (d : ℤ) ∣ (((u₁ : ℤ) - (v₁ : ℤ)) * ((s₂ / g : ℕ) : ℤ) +
        η_s * ((u₂ : ℤ) - (v₂ : ℤ)) * ((s₁ / g : ℕ) : ℤ)) := by
      have hs := dvd_sub hd₁ hd₂
      rw [hq₁_eq, hq₂_eq] at hs
      convert hs using 1
      ring
    have hd_fact : d = (s₁ / g) * s₂ := by
      rw [← hq₂_eq, Nat.div_mul_cancel hs₂]
    have hq₂_dvd_d : ((s₁ / g : ℕ) : ℤ) ∣ (d : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨s₂, hd_fact⟩
    have hq₂_dvd_u : ((s₁ / g : ℕ) : ℤ) ∣ ((u₁ : ℤ) - (v₁ : ℤ)) * ((s₂ / g : ℕ) : ℤ) := by
      have h1 := dvd_trans hq₂_dvd_d hdiff_d
      have h2 : ((s₁ / g : ℕ) : ℤ) ∣ η_s * ((u₂ : ℤ) - (v₂ : ℤ)) * ((s₁ / g : ℕ) : ℤ) :=
        dvd_mul_left _ _
      have h3 := dvd_sub h1 h2
      simpa using h3
    have hq₂_dvd_u' : ((s₁ / g : ℕ) : ℤ) ∣ ((u₁ : ℤ) - (v₁ : ℤ)) :=
      (nat_coprime_to_int hcop_q).dvd_of_dvd_mul_right hq₂_dvd_u
    have hg_dvd_u' : (g : ℤ) ∣ ((u₁ : ℤ) - (v₁ : ℤ)) := by
      have hmn : Nat.ModEq g u₁ v₁ := heq
      have hd_uv := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmn)
      have hn := dvd_neg.mpr hd_uv
      convert hn using 1
      ring
    have hs₁_dvd_u' : (s₁ : ℤ) ∣ ((u₁ : ℤ) - (v₁ : ℤ)) := by
      have hm := (nat_coprime_to_int hcop_g_q₂).mul_dvd hg_dvd_u' hq₂_dvd_u'
      have hgm : (g : ℤ) * ((s₁ / g : ℕ) : ℤ) = (s₁ : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hgd₁
      rwa [hgm] at hm
    obtain ⟨ku, hku⟩ := hs₁_dvd_u'
    have hku0 : ku = 0 := by nlinarith
    rw [hku0, mul_zero] at hku
    have hu_eq : u₁ = v₁ := by omega
    subst v₁
    simp only [sub_self, zero_mul, zero_add] at hdiff_d
    obtain ⟨kv, hkv⟩ := hdiff_d
    have hq₂_pos : (0 : ℤ) < ((s₁ / g : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs₁_pos hgd₁) hg_pos
    have hd_cast : (d : ℤ) = ((s₁ / g : ℕ) : ℤ) * (s₂ : ℤ) := by exact_mod_cast hd_fact
    rw [hd_cast] at hkv
    have hkv' : η_s * ((u₂ : ℤ) - (v₂ : ℤ)) = (s₂ : ℤ) * kv := by
      apply mul_right_cancel₀ hq₂_pos.ne'
      linarith
    have hkv2 : (u₂ : ℤ) - (v₂ : ℤ) = (s₂ : ℤ) * (η_s * kv) := by
      rcases hη with rfl | rfl
      · simpa using hkv'
      · linarith
    have hkv2_zero : η_s * kv = 0 := by nlinarith
    rw [hkv2_zero, mul_zero] at hkv2
    exact Prod.ext rfl (by omega)
  have hcard_le : (P_compat d s₁ s₂ a η_s).card ≤ g.totient := by
    rw [← units0_card hg_pos, ← card_image_of_injOn hinj]
    exact card_le_card (image_subset_iff.mpr hmaps)
  have htot_eq : (g.totient : ℝ) * (d.totient : ℝ) = (s₁.totient : ℝ) * (s₂.totient : ℝ) := by
    have hsq_s₂ : Squarefree s₂ := hsq_d.squarefree_of_dvd hs₂
    have hsq_g : Squarefree g := hsq_s₁.squarefree_of_dvd hgd₁
    rw [totient_squarefree_eq hsq_g, totient_squarefree_eq hsq_d,
      totient_squarefree_eq hsq_s₁, totient_squarefree_eq hsq_s₂]
    have hpf_u : d.primeFactors = s₁.primeFactors ∪ s₂.primeFactors := by
      ext p
      simp only [mem_union, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        rcases hp.dvd_mul.mp (dvd_trans hpd (hlcm ▸ Nat.lcm_dvd_mul s₁ s₂)) with h1 | h2
        · exact Or.inl ⟨hp, h1, by omega⟩
        · exact Or.inr ⟨hp, h2, by omega⟩
      · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
        · exact ⟨hp, dvd_trans h1 hs₁, by omega⟩
        · exact ⟨hp, dvd_trans h2 hs₂, by omega⟩
    have hpf_i : g.primeFactors = s₁.primeFactors ∩ s₂.primeFactors := by
      ext p
      simp only [mem_inter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpg, _⟩
        exact ⟨⟨hp, dvd_trans hpg hgd₁, by omega⟩, ⟨hp, dvd_trans hpg hgd₂, by omega⟩⟩
      · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
        exact ⟨hp, Nat.dvd_gcd h1 h2, by omega⟩
    rw [hpf_u, hpf_i, mul_comm (∏ p ∈ _, _), prod_union_inter]
  have htot_pos1 : 0 < (s₁.totient : ℝ) * (s₂.totient : ℝ) :=
    mul_pos (by exact_mod_cast Nat.totient_pos.mpr hs₁_pos)
      (by exact_mod_cast Nat.totient_pos.mpr hs₂_pos)
  have htot_d_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hcard_le_r : ((P_compat d s₁ s₂ a η_s).card : ℝ) ≤ (g.totient : ℝ) := by
    exact_mod_cast hcard_le
  rw [div_le_div_iff₀ htot_pos1 htot_d_pos, one_mul, ← htot_eq, mul_comm (g.totient : ℝ)]
  exact (mul_le_mul_of_nonneg_right hcard_le_r htot_d_pos.le).trans_eq (mul_comm _ _)

def red_da (r₁ r₂ c₁ c₂ : ℕ) (η_s : ℤ) : ℕ × ℕ :=
  let L := r₁.lcm r₂
  let num : ℤ := (c₁ : ℤ) * ((L / r₁ : ℕ) : ℤ) + η_s * (c₂ : ℤ) * ((L / r₂ : ℕ) : ℤ)
  let g₀ : ℕ := Int.gcd num (L : ℤ)
  let d : ℕ := L / g₀
  let a : ℕ := (Int.emod (num / (g₀ : ℤ)) (d : ℤ)).toNat
  (d, a)

theorem squarefree_lcm {r₁ r₂ : ℕ} (h₁ : Squarefree r₁) (h₂ : Squarefree r₂) :
    Squarefree (r₁.lcm r₂) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hcop : (p * p).Coprime 1 := Nat.coprime_one_right _
  have hdvd_mul : p * p ∣ r₁ * r₂ := dvd_trans hp2 (Nat.lcm_dvd_mul r₁ r₂)
  have hnot1 : ¬ (p * p ∣ r₁) := fun h => hp.not_isUnit (h₁ p h)
  have hnot2 : ¬ (p * p ∣ r₂) := fun h => hp.not_isUnit (h₂ p h)
  have hp_r₁ : p ∣ r₁ := by
    rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) hp2 |> fun h => dvd_trans h (Nat.lcm_dvd_mul r₁ r₂)) with h | h
    · exact h
    · by_contra hnr1
      have hcop1 : (p * p).Coprime r₁ := (hp.coprime_iff_not_dvd.mpr hnr1).mul_left (hp.coprime_iff_not_dvd.mpr hnr1)
      exact hnot2 (hcop1.dvd_of_dvd_mul_left hdvd_mul)
  have hp_r₂ : p ∣ r₂ := by
    by_contra hnr2
    have hcop2 : (p * p).Coprime r₂ := (hp.coprime_iff_not_dvd.mpr hnr2).mul_left (hp.coprime_iff_not_dvd.mpr hnr2)
    exact hnot1 (hcop2.dvd_of_dvd_mul_right hdvd_mul)
  have hlcm_dvd : r₁.lcm r₂ ∣ (r₁ * r₂) / p := by
    obtain ⟨k₁, rfl⟩ := hp_r₁
    obtain ⟨k₂, rfl⟩ := hp_r₂
    refine Nat.lcm_dvd ⟨k₂, ?_⟩ ⟨k₁, ?_⟩
    · rw [show p * k₁ * (p * k₂) = p * (p * k₁ * k₂) by ring, Nat.mul_div_cancel_left _ hp.pos]
    · rw [show p * k₁ * (p * k₂) = p * (p * k₂ * k₁) by ring, Nat.mul_div_cancel_left _ hp.pos]
  have hp3 : p * p * p ∣ r₁ * r₂ := by
    have hdiv_eq : p * ((r₁ * r₂) / p) = r₁ * r₂ :=
      Nat.mul_div_cancel' (dvd_trans hp_r₁ (dvd_mul_right r₁ r₂))
    rw [← hdiv_eq, mul_comm (p * p) p]
    exact mul_dvd_mul_left p (dvd_trans hp2 hlcm_dvd)
  obtain ⟨k₁, rfl⟩ := hp_r₁
  obtain ⟨k₂, rfl⟩ := hp_r₂
  have hpk12 : p ∣ k₁ * k₂ := by
    obtain ⟨m, hm⟩ := hp3
    refine ⟨m, ?_⟩
    have hp_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    linarith
  rcases hp.dvd_mul.mp hpk12 with hk1 | hk2
  · obtain ⟨u, rfl⟩ := hk1
    exact hnot1 ⟨u, by ring⟩
  · obtain ⟨u, rfl⟩ := hk2
    exact hnot2 ⟨u, by ring⟩

theorem red_da_spec {b Q : ℕ} {r₁ r₂ c₁ c₂ : ℕ} {η_s : ℤ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hM₁ : r₁ ≤ Q) (hM₂ : r₂ ≤ Q)
    (hsq₁ : Squarefree r₁) (hsq₂ : Squarefree r₂)
    (hcop₁ : r₁.Coprime b) (hcop₂ : r₂.Coprime b) :
    let da := red_da r₁ r₂ c₁ c₂ η_s
    da.1 ∈ (Icc 1 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b) ∧
    da.2 ∈ units0 da.1 ∧
    ∃ k : ℤ, (c₁ : ℝ) / (r₁ : ℝ) + (η_s : ℝ) * (c₂ : ℝ) / (r₂ : ℝ) =
      (da.2 : ℝ) / (da.1 : ℝ) + (k : ℝ) := by
  let L := r₁.lcm r₂
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  let num : ℤ := (c₁ : ℤ) * ((L / r₁ : ℕ) : ℤ) + η_s * (c₂ : ℤ) * ((L / r₂ : ℕ) : ℤ)
  let g₀ : ℕ := Int.gcd num (L : ℤ)
  have hg₀_dvd : g₀ ∣ L := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right num (L : ℤ))
  have hg₀_pos : 1 ≤ g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd hL_pos
  let d : ℕ := L / g₀
  have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hL_pos hg₀_dvd) hg₀_pos
  have hd_dvd_L : d ∣ L := Nat.div_dvd_of_dvd hg₀_dvd
  have hL_le : L ≤ Q ^ 2 := by
    calc
      L ≤ r₁ * r₂ := Nat.div_le_self _ _
      _ ≤ Q * Q := Nat.mul_le_mul hM₁ hM₂
      _ = Q ^ 2 := (sq Q).symm
  have hd_le : d ≤ Q ^ 2 := (Nat.le_of_dvd hL_pos hd_dvd_L).trans hL_le
  have hsq_L : Squarefree L := squarefree_lcm hsq₁ hsq₂
  have hsq_d : Squarefree d := hsq_L.squarefree_of_dvd hd_dvd_L
  have hcop_Lb : L.Coprime b :=
    (hcop₁.mul_left hcop₂).coprime_dvd_left (Nat.lcm_dvd_mul r₁ r₂)
  have hcop_db : d.Coprime b := hcop_Lb.coprime_dvd_left hd_dvd_L
  let k_red : ℤ := num / (g₀ : ℤ)
  have hg₀_dvd_num : (g₀ : ℤ) ∣ num := Int.gcd_dvd_left num (L : ℤ)
  have hnum_eq : (g₀ : ℤ) * k_red = num := Int.mul_ediv_cancel' hg₀_dvd_num
  have hL_eq : (g₀ : ℤ) * (d : ℤ) = (L : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hg₀_dvd
  have hcop_kd : IsCoprime k_red (d : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg1 : Int.gcd ((g₀ : ℤ) * k_red) ((g₀ : ℤ) * (d : ℤ)) = g₀ := by
      rw [hnum_eq, hL_eq]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hg1
    exact Nat.eq_of_mul_eq_mul_left hg₀_pos (hg1.trans (mul_one g₀).symm)
  let a : ℕ := (Int.emod k_red (d : ℤ)).toNat
  have hd_z : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have ha_cast : (a : ℤ) = Int.emod k_red (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k_red hd_z.ne')
  have ha_lt : a < d := by
    have : (a : ℤ) < (d : ℤ) := ha_cast.trans_lt (Int.emod_lt_of_pos k_red hd_z)
    exact_mod_cast this
  let q_k : ℤ := k_red / (d : ℤ)
  have hk_div : (a : ℤ) + (d : ℤ) * q_k = k_red := by
    dsimp only [q_k]
    have ha_hm : (a : ℤ) = HMod.hMod k_red (d : ℤ) := ha_cast
    rw [ha_hm, Int.emod_def]
    ring
  have ha_cop : a.Coprime d := by
    apply int_isCoprime_to_nat
    have hc := hcop_kd
    rw [← hk_div] at hc
    exact hc.of_add_mul_left_left
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le⟩, hsq_d, hcop_db⟩,
    mem_filter.mpr ⟨mem_range.mpr ha_lt, ha_cop⟩, q_k, ?_⟩
  change (c₁ : ℝ) / (r₁ : ℝ) + (η_s : ℝ) * (c₂ : ℝ) / (r₂ : ℝ) =
    (a : ℝ) / (d : ℝ) + (q_k : ℝ)
  have hr₁_dvd_L : r₁ ∣ L := Nat.dvd_lcm_left r₁ r₂
  have hr₂_dvd_L : r₂ ∣ L := Nat.dvd_lcm_right r₁ r₂
  have hL1 : (r₁ : ℝ) * ((L / r₁ : ℕ) : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hr₁_dvd_L
  have hL2 : (r₂ : ℝ) * ((L / r₂ : ℕ) : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hr₂_dvd_L
  have hLr : (g₀ : ℝ) * (d : ℝ) = (L : ℝ) := by exact_mod_cast hL_eq
  have hnumr : (g₀ : ℝ) * (k_red : ℝ) = (num : ℝ) := by exact_mod_cast hnum_eq
  have hkr : (a : ℝ) + (d : ℝ) * (q_k : ℝ) = (k_red : ℝ) := by exact_mod_cast hk_div
  have hnum_def : (num : ℝ) =
      (c₁ : ℝ) * ((L / r₁ : ℕ) : ℝ) + (η_s : ℝ) * (c₂ : ℝ) * ((L / r₂ : ℕ) : ℝ) := by
    dsimp only [num]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hr₁_ne : (r₁ : ℝ) ≠ 0 := by positivity
  have hr₂_ne : (r₂ : ℝ) ≠ 0 := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hg_ne : (g₀ : ℝ) ≠ 0 := by positivity
  have hL_ne : (L : ℝ) ≠ 0 := by positivity
  have hq1_ne : ((L / r₁ : ℕ) : ℝ) ≠ 0 := fun h0 => hL_ne (by rw [← hL1, h0, mul_zero])
  have hq2_ne : ((L / r₂ : ℕ) : ℝ) ≠ 0 := fun h0 => hL_ne (by rw [← hL2, h0, mul_zero])
  have h_lhs : (c₁ : ℝ) / (r₁ : ℝ) + (η_s : ℝ) * (c₂ : ℝ) / (r₂ : ℝ) = (num : ℝ) / (L : ℝ) := by
    have eq1 : (c₁ : ℝ) / (r₁ : ℝ) = (c₁ : ℝ) * ((L / r₁ : ℕ) : ℝ) / (L : ℝ) := by
      rw [← hL1]; field_simp
    have eq2 : (η_s : ℝ) * (c₂ : ℝ) / (r₂ : ℝ) =
        (η_s : ℝ) * (c₂ : ℝ) * ((L / r₂ : ℕ) : ℝ) / (L : ℝ) := by
      rw [← hL2]; field_simp
    rw [eq1, eq2, ← add_div, hnum_def]
  rw [h_lhs, ← hnumr, ← hLr, mul_div_mul_left _ _ hg_ne, ← hkr]
  field_simp

theorem reduced_unique {d₁ a₁ d₂ a₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (ha₁ : a₁ ∈ units0 d₁) (ha₂ : a₂ ∈ units0 d₂)
    (heq : ∃ k : ℤ, (a₁ : ℝ) / (d₁ : ℝ) = (a₂ : ℝ) / (d₂ : ℝ) + (k : ℝ)) :
    (d₁, a₁) = (d₂, a₂) := by
  obtain ⟨k, hk⟩ := heq
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := by positivity
  have hd₂_ne : (d₂ : ℝ) ≠ 0 := by positivity
  have hmul_r : ((a₁ : ℝ)) * (d₂ : ℝ) = ((a₂ : ℝ) + (k : ℝ) * (d₂ : ℝ)) * (d₁ : ℝ) := by
    have h1 := congrArg (fun x => x * ((d₁ : ℝ) * (d₂ : ℝ))) hk
    field_simp at h1
    linarith
  have hmul_z : (a₁ : ℤ) * (d₂ : ℤ) = ((a₂ : ℤ) + k * (d₂ : ℤ)) * (d₁ : ℤ) := by
    exact_mod_cast hmul_r
  have hcop₁ : IsCoprime (a₁ : ℤ) (d₁ : ℤ) :=
    nat_coprime_to_int (mem_filter.mp ha₁).2
  have hcop₂ : IsCoprime ((a₂ : ℤ) + k * (d₂ : ℤ)) (d₂ : ℤ) := by
    rw [mul_comm k (d₂ : ℤ)]
    exact (nat_coprime_to_int (mem_filter.mp ha₂).2).add_mul_left_left k
  have hd₁_dvd : d₁ ∣ d₂ :=
    Int.natCast_dvd_natCast.mp (hcop₁.symm.dvd_of_dvd_mul_left ⟨(a₂ : ℤ) + k * (d₂ : ℤ), by linarith⟩)
  have hd₂_dvd : d₂ ∣ d₁ :=
    Int.natCast_dvd_natCast.mp (hcop₂.symm.dvd_of_dvd_mul_left ⟨(a₁ : ℤ), by linarith⟩)
  have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd₁_dvd hd₂_dvd
  subst d₂
  have hd₁_pos_z : (0 : ℤ) < (d₁ : ℤ) := by exact_mod_cast hd₁
  have ha_eq_z : (a₁ : ℤ) = (a₂ : ℤ) + k * (d₁ : ℤ) :=
    mul_right_cancel₀ hd₁_pos_z.ne' hmul_z
  have ha₁_lt : a₁ < d₁ := mem_range.mp (mem_filter.mp ha₁).1
  have ha₂_lt : a₂ < d₁ := mem_range.mp (mem_filter.mp ha₂).1
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul, add_zero] at ha_eq_z
  exact Prod.ext rfl (by omega)

theorem red_da_eq_iff {b Q : ℕ} {r₁ r₂ c₁ c₂ d a : ℕ} {η_s : ℤ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hM₁ : r₁ ≤ Q) (hM₂ : r₂ ≤ Q)
    (hsq₁ : Squarefree r₁) (hsq₂ : Squarefree r₂)
    (hcop₁ : r₁.Coprime b) (hcop₂ : r₂.Coprime b)
    (hd : 1 ≤ d) (ha : a ∈ units0 d) :
    red_da r₁ r₂ c₁ c₂ η_s = (d, a) ↔
      ∃ k : ℤ, (c₁ : ℝ) / (r₁ : ℝ) + (η_s : ℝ) * (c₂ : ℝ) / (r₂ : ℝ) =
        (a : ℝ) / (d : ℝ) + (k : ℝ) := by
  obtain ⟨hda_mem, ha_mem, k₀, hk₀⟩ :=
    red_da_spec hr₁ hr₂ hM₁ hM₂ hsq₁ hsq₂ hcop₁ hcop₂ (c₁ := c₁) (c₂ := c₂) (η_s := η_s)
  have hd₀ : 1 ≤ (red_da r₁ r₂ c₁ c₂ η_s).1 := (mem_Icc.mp (mem_filter.mp hda_mem).1).1
  constructor
  · intro heq
    rw [heq] at hk₀
    exact ⟨k₀, hk₀⟩
  · rintro ⟨k, hk⟩
    let da₀ := red_da r₁ r₂ c₁ c₂ η_s
    change da₀.1 ∈ _ at hda_mem
    change da₀.2 ∈ _ at ha_mem
    change _ = (da₀.2 : ℝ) / (da₀.1 : ℝ) + _ at hk₀
    change (1 ≤ da₀.1) at hd₀
    refine reduced_unique (d₁ := da₀.1) (a₁ := da₀.2) hd₀ hd ha_mem ha ⟨k - k₀, ?_⟩
    push_cast
    linarith

theorem r0_div_both_of_red_da {b Q : ℕ} {r₁ r₂ c₁ c₂ d a : ℕ} {η_s : ℤ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hM₁ : r₁ ≤ Q) (hM₂ : r₂ ≤ Q)
    (hsq₁ : Squarefree r₁) (hsq₂ : Squarefree r₂)
    (hcop₁ : r₁.Coprime b) (hcop₂ : r₂.Coprime b)
    (hc₁ : c₁ ∈ units0 r₁) (hc₂ : c₂ ∈ units0 r₂)
    (hη : η_s = 1 ∨ η_s = -1)
    (heq : red_da r₁ r₂ c₁ c₂ η_s = (d, a)) :
    let L := r₁.lcm r₂
    let r₀ := L / d
    d ∣ L ∧ r₀ ∣ r₁ ∧ r₀ ∣ r₂ ∧ r₀.Coprime d ∧
      (r₁ / r₀) ∣ d ∧ (r₂ / r₀) ∣ d ∧ (r₁ / r₀).lcm (r₂ / r₀) = d := by
  intro L r₀
  let num : ℤ := (c₁ : ℤ) * ((L / r₁ : ℕ) : ℤ) + η_s * (c₂ : ℤ) * ((L / r₂ : ℕ) : ℤ)
  let g₀ : ℕ := Int.gcd num (L : ℤ)
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hg₀_dvd : g₀ ∣ L := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right num (L : ℤ))
  have hg₀_pos : 1 ≤ g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd hL_pos
  have hd_def : L / g₀ = d := congrArg Prod.fst heq
  have hd_dvd_L : d ∣ L := hd_def ▸ Nat.div_dvd_of_dvd hg₀_dvd
  have hr₀_eq_g₀ : r₀ = g₀ := by
    dsimp only [r₀]
    rw [← hd_def]
    exact Nat.div_div_self hg₀_dvd (by omega)
  have hsq_L : Squarefree L := squarefree_lcm hsq₁ hsq₂
  have hcop_r₀_d : r₀.Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : p ∣ r₀ := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hmul_L : d * r₀ = L := by
      rw [hr₀_eq_g₀, ← hd_def, mul_comm]
      exact Nat.mul_div_cancel' hg₀_dvd
    have hp2 : p * p ∣ L := hmul_L ▸ mul_dvd_mul h2 h1
    exact hp.not_isUnit (hsq_L p hp2)
  have hr₀_dvd_num : (r₀ : ℤ) ∣ num := hr₀_eq_g₀ ▸ Int.gcd_dvd_left num (L : ℤ)
  have hr₀_dvd_r₁ : r₀ ∣ r₁ := by
    have hr₁_L : r₁ * (L / r₁) = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left r₁ r₂)
    have hr₀_L : r₀ ∣ r₁ * (L / r₁) := hr₁_L.symm ▸ (hr₀_eq_g₀ ▸ hg₀_dvd)
    suffices hcop_q1 : r₀.Coprime (L / r₁) from hcop_q1.dvd_of_dvd_mul_right hr₀_L
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_r₀ : p ∣ r₀ := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hp_q₁ : p ∣ (L / r₁) := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hnp_r₁ : ¬ (p ∣ r₁) := fun hpr1 =>
      hp.not_isUnit (hsq_L p (hr₁_L ▸ mul_dvd_mul hpr1 hp_q₁))
    have hp_L : p ∣ L := dvd_trans hp_r₀ (hr₀_eq_g₀ ▸ hg₀_dvd)
    have hp_r₂ : p ∣ r₂ := by
      rcases hp.dvd_mul.mp (dvd_trans hp_L (Nat.lcm_dvd_mul r₁ r₂)) with h1 | h2
      · exact (hnp_r₁ h1).elim
      · exact h2
    have hr₂_L : r₂ * (L / r₂) = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right r₁ r₂)
    have hnp_q₂ : ¬ (p ∣ (L / r₂)) := fun hpq2 =>
      hp.not_isUnit (hsq_L p (hr₂_L ▸ mul_dvd_mul hp_r₂ hpq2))
    have hp_num : (p : ℤ) ∣ num :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hp_r₀) hr₀_dvd_num
    have hp_t1 : (p : ℤ) ∣ (c₁ : ℤ) * ((L / r₁ : ℕ) : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_q₁) _
    have hp_t2 : (p : ℤ) ∣ η_s * (c₂ : ℤ) * ((L / r₂ : ℕ) : ℤ) := by
      have hs := dvd_sub hp_num hp_t1
      dsimp only [num] at hs
      simpa using hs
    have hp_t2' : p ∣ c₂ * (L / r₂) := by
      rcases hη with rfl | rfl
      · exact Int.natCast_dvd_natCast.mp (by simpa using hp_t2)
      · exact Int.natCast_dvd_natCast.mp (by
          have hn := dvd_neg.mpr hp_t2
          have hrew : -( -1 * (c₂ : ℤ) * ((L / r₂ : ℕ) : ℤ)) = ((c₂ * (L / r₂) : ℕ) : ℤ) := by
            push_cast; ring
          rwa [hrew] at hn)
    rcases hp.dvd_mul.mp hp_t2' with hpc2 | hpq2
    · have hcop_c2 : c₂.Coprime r₂ := (mem_filter.mp hc₂).2
      exact hp.not_dvd_one (hcop_c2.gcd_eq_one ▸ Nat.dvd_gcd hpc2 hp_r₂)
    · exact hnp_q₂ hpq2
  have hr₀_dvd_r₂ : r₀ ∣ r₂ := by
    have hr₂_L : r₂ * (L / r₂) = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right r₁ r₂)
    have hr₀_L : r₀ ∣ r₂ * (L / r₂) := hr₂_L.symm ▸ (hr₀_eq_g₀ ▸ hg₀_dvd)
    suffices hcop_q2 : r₀.Coprime (L / r₂) from hcop_q2.dvd_of_dvd_mul_right hr₀_L
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_r₀ : p ∣ r₀ := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hp_q₂ : p ∣ (L / r₂) := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hnp_r₂ : ¬ (p ∣ r₂) := fun hpr2 =>
      hp.not_isUnit (hsq_L p (hr₂_L ▸ mul_dvd_mul hpr2 hp_q₂))
    have hp_L : p ∣ L := dvd_trans hp_r₀ (hr₀_eq_g₀ ▸ hg₀_dvd)
    have hp_r₁ : p ∣ r₁ := by
      rcases hp.dvd_mul.mp (dvd_trans hp_L (Nat.lcm_dvd_mul r₁ r₂)) with h1 | h2
      · exact h1
      · exact (hnp_r₂ h2).elim
    have hr₁_L : r₁ * (L / r₁) = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left r₁ r₂)
    have hnp_q₁ : ¬ (p ∣ (L / r₁)) := fun hpq1 =>
      hp.not_isUnit (hsq_L p (hr₁_L ▸ mul_dvd_mul hp_r₁ hpq1))
    have hp_num : (p : ℤ) ∣ num :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hp_r₀) hr₀_dvd_num
    have hp_t2 : (p : ℤ) ∣ η_s * (c₂ : ℤ) * ((L / r₂ : ℕ) : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_q₂) _
    have hp_t1 : (p : ℤ) ∣ (c₁ : ℤ) * ((L / r₁ : ℕ) : ℤ) := by
      have hs := dvd_sub hp_num hp_t2
      dsimp only [num] at hs
      simpa using hs
    have hp_t1' : p ∣ c₁ * (L / r₁) :=
      Int.natCast_dvd_natCast.mp (by push_cast; exact hp_t1)
    rcases hp.dvd_mul.mp hp_t1' with hpc1 | hpq1
    · have hcop_c1 : c₁.Coprime r₁ := (mem_filter.mp hc₁).2
      exact hp.not_dvd_one (hcop_c1.gcd_eq_one ▸ Nat.dvd_gcd hpc1 hp_r₁)
    · exact hnp_q₁ hpq1
  have hr₀_pos : 1 ≤ r₀ := hr₀_eq_g₀ ▸ hg₀_pos
  have hmul_L : d * r₀ = L := by
    rw [hr₀_eq_g₀, ← hd_def, mul_comm]
    exact Nat.mul_div_cancel' hg₀_dvd
  have hs₁_dvd_d : (r₁ / r₀) ∣ d := by
    have h1 : (r₁ / r₀) * r₀ = r₁ := Nat.div_mul_cancel hr₀_dvd_r₁
    have h2 : (r₁ / r₀) * r₀ ∣ d * r₀ := h1.symm ▸ (hmul_L.symm ▸ Nat.dvd_lcm_left r₁ r₂)
    exact (Nat.mul_dvd_mul_iff_right hr₀_pos).mp h2
  have hs₂_dvd_d : (r₂ / r₀) ∣ d := by
    have h1 : (r₂ / r₀) * r₀ = r₂ := Nat.div_mul_cancel hr₀_dvd_r₂
    have h2 : (r₂ / r₀) * r₀ ∣ d * r₀ := h1.symm ▸ (hmul_L.symm ▸ Nat.dvd_lcm_right r₁ r₂)
    exact (Nat.mul_dvd_mul_iff_right hr₀_pos).mp h2
  have hlcm_s : (r₁ / r₀).lcm (r₂ / r₀) = d := by
    apply Nat.eq_of_mul_eq_mul_right hr₀_pos
    rw [← Nat.lcm_mul_right, Nat.div_mul_cancel hr₀_dvd_r₁,
      Nat.div_mul_cancel hr₀_dvd_r₂, hmul_L]
  have _ := hM₁; have _ := hM₂; have _ := hcop₁; have _ := hcop₂
  exact ⟨hd_dvd_L, hr₀_dvd_r₁, hr₀_dvd_r₂, hcop_r₀_d, hs₁_dvd_d, hs₂_dvd_d, hlcm_s⟩

theorem fiber_coeff_eq {b Q M₁ M₂ d a : ℕ} {η_s : ℤ} (A₁ T₁ : ℤ)
    (hM₁ : M₁ ≤ Q) (hM₂ : M₂ ≤ Q) (hη : η_s = 1 ∨ η_s = -1)
    (hd_mem : d ∈ (Icc 1 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b))
    (ha_mem : a ∈ units0 d) :
    let S₁ := (Icc 1 M₁).filter (fun r => Squarefree r ∧ r.Coprime b)
    let S₂ := (Icc 1 M₂).filter (fun r => Squarefree r ∧ r.Coprime b)
    let All := (S₁ ×ˢ S₂).sigma (fun rr => units0 rr.1 ×ˢ units0 rr.2)
    let μφ : ℕ → ℂ := fun r => ((((moebius r : ℤ) : ℝ) / (r.totient : ℝ)) : ℂ)
    let term : Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) → ℂ := fun q =>
      μφ q.1.1 * μφ q.1.2 *
        (ee ((q.2.1 : ℝ) * (A₁ : ℝ) / (q.1.1 : ℝ)) *
          ee ((q.2.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (q.1.2 : ℝ)))
    ∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)), term q =
      ∑ ss ∈ (d.divisors ×ˢ d.divisors).filter (fun ss => ss.1.lcm ss.2 = d),
        μφ ss.1 * μφ ss.2 *
          (∑ u ∈ P_compat d ss.1 ss.2 a η_s,
            ee ((u.1 : ℝ) * (A₁ : ℝ) / (ss.1 : ℝ)) *
              ee ((u.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (ss.2 : ℝ))) *
          (∑ r₀ ∈ (Icc 1 (min (M₁ / ss.1) (M₂ / ss.2))).filter
              (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b ∧ r₀.Coprime d),
            ((ramR r₀ T₁ : ℝ) : ℂ) / ((r₀.totient : ℂ) ^ 2)) := by
  intro S₁ S₂ All μφ term
  obtain ⟨hdI, hsq_d, hcop_db⟩ := mem_filter.mp hd_mem
  have hd_pos : 1 ≤ d := (mem_Icc.mp hdI).1
  let SS := (d.divisors ×ˢ d.divisors).filter (fun ss => ss.1.lcm ss.2 = d)
  let R₀_of : ℕ × ℕ → Finset ℕ := fun ss =>
    (Icc 1 (min (M₁ / ss.1) (M₂ / ss.2))).filter
      (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b ∧ r₀.Coprime d)
  let P_diag : ℕ → Finset (ℕ × ℕ) := fun r₀ =>
    (units0 r₀ ×ˢ units0 r₀).filter (fun v => (r₀ : ℤ) ∣ ((v.1 : ℤ) + η_s * (v.2 : ℤ)))
  let Big := (SS.sigma R₀_of).sigma (fun sr => P_compat d sr.1.1 sr.1.2 a η_s ×ˢ P_diag sr.2)
  have hrhs_eq :
      (∑ ss ∈ SS,
        μφ ss.1 * μφ ss.2 *
          (∑ u ∈ P_compat d ss.1 ss.2 a η_s,
            ee ((u.1 : ℝ) * (A₁ : ℝ) / (ss.1 : ℝ)) *
              ee ((u.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (ss.2 : ℝ))) *
          (∑ r₀ ∈ R₀_of ss, ((ramR r₀ T₁ : ℝ) : ℂ) / ((r₀.totient : ℂ) ^ 2))) =
      ∑ x ∈ Big,
        μφ x.1.1.1 * μφ x.1.1.2 * (1 / ((x.1.2.totient : ℂ) ^ 2)) *
          (ee ((x.2.1.1 : ℝ) * (A₁ : ℝ) / (x.1.1.1 : ℝ)) *
            ee ((x.2.1.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (x.1.1.2 : ℝ))) *
          (ee ((x.2.2.1 : ℝ) * (A₁ : ℝ) / (x.1.2 : ℝ)) *
            ee ((x.2.2.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (x.1.2 : ℝ))) := by
    dsimp only [Big]
    rw [sum_sigma, sum_sigma]
    refine sum_congr rfl fun ss _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r₀ hr₀ => ?_
    have hr₀_pos : 1 ≤ r₀ := (mem_Icc.mp (mem_filter.mp hr₀).1).1
    rw [← units0_diag_sum hr₀_pos hη A₁ T₁, sum_product]
    dsimp only [P_diag]
    rw [div_eq_mul_inv, mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    ring
  rw [hrhs_eq]
  symm
  let Φ : Sigma (fun sr : Sigma (fun _ : ℕ × ℕ => ℕ) => (ℕ × ℕ) × (ℕ × ℕ)) →
      Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) :=
    fun x => ⟨(x.1.1.1 * x.1.2, x.1.1.2 * x.1.2),
      (crt_pair x.1.1.1 x.1.2 (x.2.1.1, x.2.2.1),
       crt_pair x.1.1.2 x.1.2 (x.2.1.2, x.2.2.2))⟩
  refine sum_bij (fun x _ => Φ x) ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨s₁, s₂⟩, r₀⟩, ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩⟩ hx
    obtain ⟨hsr, huv⟩ := mem_sigma.mp hx
    dsimp only at hsr huv
    obtain ⟨hss, hr₀⟩ := mem_sigma.mp hsr
    dsimp only at hss hr₀
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    dsimp only at hu hv
    obtain ⟨hss_div, hlcm_s⟩ := mem_filter.mp hss
    obtain ⟨hs₁_div, hs₂_div⟩ := mem_product.mp hss_div
    have hs₁_dvd_d : s₁ ∣ d := Nat.dvd_of_mem_divisors hs₁_div
    have hs₂_dvd_d : s₂ ∣ d := Nat.dvd_of_mem_divisors hs₂_div
    have hs₁_pos : 1 ≤ s₁ := Nat.pos_of_mem_divisors hs₁_div
    have hs₂_pos : 1 ≤ s₂ := Nat.pos_of_mem_divisors hs₂_div
    obtain ⟨hr₀I, hsq_r₀, hcop_r₀b, hcop_r₀d⟩ := mem_filter.mp hr₀
    obtain ⟨hr₀_pos, hr₀_le⟩ := mem_Icc.mp hr₀I
    have hcop_s₁r₀ : s₁.Coprime r₀ := hcop_r₀d.symm.coprime_dvd_left hs₁_dvd_d
    have hcop_s₂r₀ : s₂.Coprime r₀ := hcop_r₀d.symm.coprime_dvd_left hs₂_dvd_d
    have hsq₁ : Squarefree (s₁ * r₀) :=
      (Nat.squarefree_mul hcop_s₁r₀).mpr ⟨hsq_d.squarefree_of_dvd hs₁_dvd_d, hsq_r₀⟩
    have hsq₂ : Squarefree (s₂ * r₀) :=
      (Nat.squarefree_mul hcop_s₂r₀).mpr ⟨hsq_d.squarefree_of_dvd hs₂_dvd_d, hsq_r₀⟩
    have hcop₁ : (s₁ * r₀).Coprime b :=
      (hcop_db.coprime_dvd_left hs₁_dvd_d).mul_left hcop_r₀b
    have hcop₂ : (s₂ * r₀).Coprime b :=
      (hcop_db.coprime_dvd_left hs₂_dvd_d).mul_left hcop_r₀b
    have hr₁_le : s₁ * r₀ ≤ M₁ :=
      (Nat.mul_le_mul_left s₁ ((le_min_iff.mp hr₀_le).1)).trans (Nat.mul_div_le M₁ s₁)
    have hr₂_le : s₂ * r₀ ≤ M₂ :=
      (Nat.mul_le_mul_left s₂ ((le_min_iff.mp hr₀_le).2)).trans (Nat.mul_div_le M₂ s₂)
    obtain ⟨hu_prod, hu_dvd⟩ := mem_filter.mp hu
    obtain ⟨hv_prod, hv_dvd⟩ := mem_filter.mp hv
    have hc₁_mem : crt_pair s₁ r₀ (u₁, v₁) ∈ units0 (s₁ * r₀) := by
      rw [← (units0_crt_bij hs₁_pos hr₀_pos hcop_s₁r₀).2.1]
      exact mem_image_of_mem _ (mem_product.mpr ⟨(mem_product.mp hu_prod).1, (mem_product.mp hv_prod).1⟩)
    have hc₂_mem : crt_pair s₂ r₀ (u₂, v₂) ∈ units0 (s₂ * r₀) := by
      rw [← (units0_crt_bij hs₂_pos hr₀_pos hcop_s₂r₀).2.1]
      exact mem_image_of_mem _ (mem_product.mpr ⟨(mem_product.mp hu_prod).2, (mem_product.mp hv_prod).2⟩)
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs₁_pos hr₀_pos, hr₁_le⟩, hsq₁, hcop₁⟩,
       mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs₂_pos hr₀_pos, hr₂_le⟩, hsq₂, hcop₂⟩⟩,
      mem_product.mpr ⟨hc₁_mem, hc₂_mem⟩⟩, ?_⟩
    dsimp only [Φ]
    rw [red_da_eq_iff (Nat.mul_pos hs₁_pos hr₀_pos) (Nat.mul_pos hs₂_pos hr₀_pos)
      (hr₁_le.trans hM₁) (hr₂_le.trans hM₂) hsq₁ hsq₂ hcop₁ hcop₂ hd_pos ha_mem]
    obtain ⟨ku, hku⟩ := hu_dvd
    obtain ⟨kv, hkv⟩ := hv_dvd
    let q₁ : ℕ := (u₁ * r₀ + v₁ * s₁) / (s₁ * r₀)
    let q₂ : ℕ := (u₂ * r₀ + v₂ * s₂) / (s₂ * r₀)
    have hm1 := Nat.mod_add_div (u₁ * r₀ + v₁ * s₁) (s₁ * r₀)
    have hm2 := Nat.mod_add_div (u₂ * r₀ + v₂ * s₂) (s₂ * r₀)
    refine ⟨ku + kv - (q₁ : ℤ) - η_s * (q₂ : ℤ), ?_⟩
    have hc1_r : (crt_pair s₁ r₀ (u₁, v₁) : ℝ) / ((s₁ * r₀ : ℕ) : ℝ) =
        (u₁ : ℝ) / (s₁ : ℝ) + (v₁ : ℝ) / (r₀ : ℝ) - (q₁ : ℝ) := by
      unfold crt_pair
      dsimp only
      have hsr_ne : ((s₁ * r₀ : ℕ) : ℝ) ≠ 0 := by positivity
      have hs1_ne : (s₁ : ℝ) ≠ 0 := by positivity
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by positivity
      have hm1r : (Nat.mod (u₁ * r₀ + v₁ * s₁) (s₁ * r₀) : ℝ) +
          ((s₁ * r₀ : ℕ) : ℝ) * (q₁ : ℝ) = (u₁ : ℝ) * (r₀ : ℝ) + (v₁ : ℝ) * (s₁ : ℝ) := by
        exact_mod_cast hm1
      have hsub : (Nat.mod (u₁ * r₀ + v₁ * s₁) (s₁ * r₀) : ℝ) =
          (u₁ : ℝ) * (r₀ : ℝ) + (v₁ : ℝ) * (s₁ : ℝ) - ((s₁ * r₀ : ℕ) : ℝ) * (q₁ : ℝ) := by
        linarith
      rw [hsub]
      push_cast
      field_simp
    have hc2_r : (crt_pair s₂ r₀ (u₂, v₂) : ℝ) / ((s₂ * r₀ : ℕ) : ℝ) =
        (u₂ : ℝ) / (s₂ : ℝ) + (v₂ : ℝ) / (r₀ : ℝ) - (q₂ : ℝ) := by
      unfold crt_pair
      dsimp only
      have hsr_ne : ((s₂ * r₀ : ℕ) : ℝ) ≠ 0 := by positivity
      have hs2_ne : (s₂ : ℝ) ≠ 0 := by positivity
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by positivity
      have hm2r : (Nat.mod (u₂ * r₀ + v₂ * s₂) (s₂ * r₀) : ℝ) +
          ((s₂ * r₀ : ℕ) : ℝ) * (q₂ : ℝ) = (u₂ : ℝ) * (r₀ : ℝ) + (v₂ : ℝ) * (s₂ : ℝ) := by
        exact_mod_cast hm2
      have hsub : (Nat.mod (u₂ * r₀ + v₂ * s₂) (s₂ * r₀) : ℝ) =
          (u₂ : ℝ) * (r₀ : ℝ) + (v₂ : ℝ) * (s₂ : ℝ) - ((s₂ * r₀ : ℕ) : ℝ) * (q₂ : ℝ) := by
        linarith
      rw [hsub]
      push_cast
      field_simp
    have hu_r : (u₁ : ℝ) / (s₁ : ℝ) + (η_s : ℝ) * (u₂ : ℝ) / (s₂ : ℝ) =
        (a : ℝ) / (d : ℝ) + (ku : ℝ) := by
      have hd1 : (s₁ : ℝ) * ((d / s₁ : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hs₁_dvd_d
      have hd2 : (s₂ : ℝ) * ((d / s₂ : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hs₂_dvd_d
      have hkur : (u₁ : ℝ) * ((d / s₁ : ℕ) : ℝ) +
          (η_s : ℝ) * (u₂ : ℝ) * ((d / s₂ : ℕ) : ℝ) - (a : ℝ) = (d : ℝ) * (ku : ℝ) := by
        dsimp only at hku
        have hc := congrArg (Int.cast : ℤ → ℝ) hku
        push_cast at hc
        exact hc
      have hs1_ne : (s₁ : ℝ) ≠ 0 := by positivity
      have hs2_ne : (s₂ : ℝ) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hqd1_ne : ((d / s₁ : ℕ) : ℝ) ≠ 0 := fun h0 => hd_ne (by rw [← hd1, h0, mul_zero])
      have hqd2_ne : ((d / s₂ : ℕ) : ℝ) ≠ 0 := fun h0 => hd_ne (by rw [← hd2, h0, mul_zero])
      have e1 : (u₁ : ℝ) / (s₁ : ℝ) = (u₁ : ℝ) * ((d / s₁ : ℕ) : ℝ) / (d : ℝ) := by
        rw [← hd1]; field_simp
      have e2 : (η_s : ℝ) * (u₂ : ℝ) / (s₂ : ℝ) =
          (η_s : ℝ) * (u₂ : ℝ) * ((d / s₂ : ℕ) : ℝ) / (d : ℝ) := by
        rw [← hd2]; field_simp
      rw [e1, e2]
      field_simp
      linarith
    have hv_r : (v₁ : ℝ) / (r₀ : ℝ) + (η_s : ℝ) * (v₂ : ℝ) / (r₀ : ℝ) = (kv : ℝ) := by
      have hkvr : (v₁ : ℝ) + (η_s : ℝ) * (v₂ : ℝ) = (r₀ : ℝ) * (kv : ℝ) := by
        dsimp only at hkv
        have hc := congrArg (Int.cast : ℤ → ℝ) hkv
        push_cast at hc
        exact hc
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have hrew2 : (η_s : ℝ) * (crt_pair s₂ r₀ (u₂, v₂) : ℝ) / ((s₂ * r₀ : ℕ) : ℝ) =
        (η_s : ℝ) * ((crt_pair s₂ r₀ (u₂, v₂) : ℝ) / ((s₂ * r₀ : ℕ) : ℝ)) := by ring
    rw [hrew2, hc1_r, hc2_r]
    push_cast
    ring_nf at hu_r hv_r ⊢
    linarith [hu_r, hv_r]
  · rintro ⟨⟨⟨s₁, s₂⟩, r₀⟩, ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩⟩ hx
           ⟨⟨⟨s₁', s₂'⟩, r₀'⟩, ⟨⟨u₁', u₂'⟩, ⟨v₁', v₂'⟩⟩⟩ hx' heq
    dsimp only [Φ] at heq
    have hrr := congrArg Sigma.fst heq
    have hr₁_eq : s₁ * r₀ = s₁' * r₀' := congrArg Prod.fst hrr
    have hr₂_eq : s₂ * r₀ = s₂' * r₀' := congrArg Prod.snd hrr
    obtain ⟨hsr, huv⟩ := mem_sigma.mp hx
    dsimp only at hsr huv
    obtain ⟨hss, hr₀⟩ := mem_sigma.mp hsr
    dsimp only at hss hr₀
    obtain ⟨hsr', huv'⟩ := mem_sigma.mp hx'
    dsimp only at hsr' huv'
    obtain ⟨hss', hr₀'⟩ := mem_sigma.mp hsr'
    dsimp only at hss' hr₀'
    have hlcm_s : s₁.lcm s₂ = d := (mem_filter.mp hss).2
    have hlcm_s' : s₁'.lcm s₂' = d := (mem_filter.mp hss').2
    have hr₀_pos : 1 ≤ r₀ := (mem_Icc.mp (mem_filter.mp hr₀).1).1
    have hd_r₀ : d * r₀ = d * r₀' := by
      calc
        d * r₀ = s₁.lcm s₂ * r₀ := by rw [hlcm_s]
        _ = (s₁ * r₀).lcm (s₂ * r₀) := (Nat.lcm_mul_right s₁ r₀ s₂).symm
        _ = (s₁' * r₀').lcm (s₂' * r₀') := by rw [hr₁_eq, hr₂_eq]
        _ = s₁'.lcm s₂' * r₀' := Nat.lcm_mul_right s₁' r₀' s₂'
        _ = d * r₀' := by rw [hlcm_s']
    have hr₀_eq : r₀ = r₀' := Nat.eq_of_mul_eq_mul_left hd_pos hd_r₀
    subst r₀'
    have hs₁_eq : s₁ = s₁' := Nat.eq_of_mul_eq_mul_right hr₀_pos hr₁_eq
    have hs₂_eq : s₂ = s₂' := Nat.eq_of_mul_eq_mul_right hr₀_pos hr₂_eq
    subst s₁'; subst s₂'
    have hcc : (crt_pair s₁ r₀ (u₁, v₁), crt_pair s₂ r₀ (u₂, v₂)) =
        (crt_pair s₁ r₀ (u₁', v₁'), crt_pair s₂ r₀ (u₂', v₂')) := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using heq
    obtain ⟨hss_div, _⟩ := mem_filter.mp hss
    have hs₁_dvd_d := Nat.dvd_of_mem_divisors (mem_product.mp hss_div).1
    have hs₂_dvd_d := Nat.dvd_of_mem_divisors (mem_product.mp hss_div).2
    have hs₁_pos : 1 ≤ s₁ := Nat.pos_of_mem_divisors (mem_product.mp hss_div).1
    have hs₂_pos : 1 ≤ s₂ := Nat.pos_of_mem_divisors (mem_product.mp hss_div).2
    have hcop_r₀d : r₀.Coprime d := (mem_filter.mp hr₀).2.2.2
    have hinj1 := (units0_crt_bij hs₁_pos hr₀_pos (hcop_r₀d.symm.coprime_dvd_left hs₁_dvd_d)).1
    have hinj2 := (units0_crt_bij hs₂_pos hr₀_pos (hcop_r₀d.symm.coprime_dvd_left hs₂_dvd_d)).1
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    obtain ⟨hu', hv'⟩ := mem_product.mp huv'
    have hmem1 : (u₁, v₁) ∈ units0 s₁ ×ˢ units0 r₀ :=
      mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hu).1).1,
        (mem_product.mp (mem_filter.mp hv).1).1⟩
    have hmem1' : (u₁', v₁') ∈ units0 s₁ ×ˢ units0 r₀ :=
      mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hu').1).1,
        (mem_product.mp (mem_filter.mp hv').1).1⟩
    have hmem2 : (u₂, v₂) ∈ units0 s₂ ×ˢ units0 r₀ :=
      mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hu).1).2,
        (mem_product.mp (mem_filter.mp hv).1).2⟩
    have hmem2' : (u₂', v₂') ∈ units0 s₂ ×ˢ units0 r₀ :=
      mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hu').1).2,
        (mem_product.mp (mem_filter.mp hv').1).2⟩
    have hp1 := hinj1 hmem1 hmem1' (congrArg Prod.fst hcc)
    have hp2 := hinj2 hmem2 hmem2' (congrArg Prod.snd hcc)
    cases hp1; cases hp2
    rfl
  · rintro ⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩ hq
    obtain ⟨hqA, hred⟩ := mem_filter.mp hq
    dsimp only at hred
    obtain ⟨hrr, hcc⟩ := mem_sigma.mp hqA
    dsimp only at hrr hcc
    obtain ⟨hr₁S, hr₂S⟩ := mem_product.mp hrr
    obtain ⟨hc₁, hc₂⟩ := mem_product.mp hcc
    obtain ⟨hr₁I, hsq₁, hcop₁⟩ := mem_filter.mp hr₁S
    obtain ⟨hr₂I, hsq₂, hcop₂⟩ := mem_filter.mp hr₂S
    obtain ⟨hr₁_pos, hr₁_le⟩ := mem_Icc.mp hr₁I
    obtain ⟨hr₂_pos, hr₂_le⟩ := mem_Icc.mp hr₂I
    obtain ⟨hd_dvd_L, hr₀_dvd_r₁, hr₀_dvd_r₂, hcop_r₀d, hs₁_dvd_d, hs₂_dvd_d, hlcm_s⟩ :=
      r0_div_both_of_red_da hr₁_pos hr₂_pos (hr₁_le.trans hM₁) (hr₂_le.trans hM₂)
        hsq₁ hsq₂ hcop₁ hcop₂ hc₁ hc₂ hη hred
    let L := r₁.lcm r₂
    let r₀ := L / d
    let s₁ := r₁ / r₀
    let s₂ := r₂ / r₀
    have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hr₀_pos : 1 ≤ r₀ := Nat.div_pos (Nat.le_of_dvd hL_pos hd_dvd_L) hd_pos
    have hs₁_eq : s₁ * r₀ = r₁ := Nat.div_mul_cancel hr₀_dvd_r₁
    have hs₂_eq : s₂ * r₀ = r₂ := Nat.div_mul_cancel hr₀_dvd_r₂
    have hs₁_pos : 1 ≤ s₁ := Nat.pos_of_dvd_of_pos hs₁_dvd_d hd_pos
    have hs₂_pos : 1 ≤ s₂ := Nat.pos_of_dvd_of_pos hs₂_dvd_d hd_pos
    have hcop_s₁r₀ : s₁.Coprime r₀ := hcop_r₀d.symm.coprime_dvd_left hs₁_dvd_d
    have hcop_s₂r₀ : s₂.Coprime r₀ := hcop_r₀d.symm.coprime_dvd_left hs₂_dvd_d
    have hc₁' : c₁ ∈ (units0 s₁ ×ˢ units0 r₀).image (crt_pair s₁ r₀) := by
      rw [(units0_crt_bij hs₁_pos hr₀_pos hcop_s₁r₀).2.1, hs₁_eq]
      exact hc₁
    have hc₂' : c₂ ∈ (units0 s₂ ×ˢ units0 r₀).image (crt_pair s₂ r₀) := by
      rw [(units0_crt_bij hs₂_pos hr₀_pos hcop_s₂r₀).2.1, hs₂_eq]
      exact hc₂
    obtain ⟨⟨u₁, v₁⟩, huv₁, hc₁_crt⟩ := mem_image.mp hc₁'
    obtain ⟨⟨u₂, v₂⟩, huv₂, hc₂_crt⟩ := mem_image.mp hc₂'
    obtain ⟨k_int, hk_int⟩ := (red_da_eq_iff hr₁_pos hr₂_pos (hr₁_le.trans hM₁)
      (hr₂_le.trans hM₂) hsq₁ hsq₂ hcop₁ hcop₂ hd_pos ha_mem).mp hred
    let q₁ : ℕ := (u₁ * r₀ + v₁ * s₁) / (s₁ * r₀)
    let q₂ : ℕ := (u₂ * r₀ + v₂ * s₂) / (s₂ * r₀)
    have hm1 := Nat.mod_add_div (u₁ * r₀ + v₁ * s₁) (s₁ * r₀)
    have hm2 := Nat.mod_add_div (u₂ * r₀ + v₂ * s₂) (s₂ * r₀)
    have hc1_r : (c₁ : ℝ) / (r₁ : ℝ) =
        (u₁ : ℝ) / (s₁ : ℝ) + (v₁ : ℝ) / (r₀ : ℝ) - (q₁ : ℝ) := by
      rw [← hc₁_crt, ← hs₁_eq]
      unfold crt_pair
      dsimp only
      have hs1_ne : (s₁ : ℝ) ≠ 0 := by positivity
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by positivity
      have hm1r : (Nat.mod (u₁ * r₀ + v₁ * s₁) (s₁ * r₀) : ℝ) +
          ((s₁ * r₀ : ℕ) : ℝ) * (q₁ : ℝ) = (u₁ : ℝ) * (r₀ : ℝ) + (v₁ : ℝ) * (s₁ : ℝ) := by
        exact_mod_cast hm1
      have hsub : (Nat.mod (u₁ * r₀ + v₁ * s₁) (s₁ * r₀) : ℝ) =
          (u₁ : ℝ) * (r₀ : ℝ) + (v₁ : ℝ) * (s₁ : ℝ) - ((s₁ * r₀ : ℕ) : ℝ) * (q₁ : ℝ) := by
        linarith
      rw [hsub]
      push_cast
      field_simp
    have hc2_r : (c₂ : ℝ) / (r₂ : ℝ) =
        (u₂ : ℝ) / (s₂ : ℝ) + (v₂ : ℝ) / (r₀ : ℝ) - (q₂ : ℝ) := by
      rw [← hc₂_crt, ← hs₂_eq]
      unfold crt_pair
      dsimp only
      have hs2_ne : (s₂ : ℝ) ≠ 0 := by positivity
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by positivity
      have hm2r : (Nat.mod (u₂ * r₀ + v₂ * s₂) (s₂ * r₀) : ℝ) +
          ((s₂ * r₀ : ℕ) : ℝ) * (q₂ : ℝ) = (u₂ : ℝ) * (r₀ : ℝ) + (v₂ : ℝ) * (s₂ : ℝ) := by
        exact_mod_cast hm2
      have hsub : (Nat.mod (u₂ * r₀ + v₂ * s₂) (s₂ * r₀) : ℝ) =
          (u₂ : ℝ) * (r₀ : ℝ) + (v₂ : ℝ) * (s₂ : ℝ) - ((s₂ * r₀ : ℕ) : ℝ) * (q₂ : ℝ) := by
        linarith
      rw [hsub]
      push_cast
      field_simp
    let K_tot : ℤ := k_int + (q₁ : ℤ) + η_s * (q₂ : ℤ)
    have htot_r : ((u₁ : ℝ) * ((d / s₁ : ℕ) : ℝ) +
        (η_s : ℝ) * (u₂ : ℝ) * ((d / s₂ : ℕ) : ℝ) - (a : ℝ)) * (r₀ : ℝ) +
        ((v₁ : ℝ) + (η_s : ℝ) * (v₂ : ℝ)) * (d : ℝ) =
        (d : ℝ) * (r₀ : ℝ) * (K_tot : ℝ) := by
      have hd1 : (s₁ : ℝ) * ((d / s₁ : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hs₁_dvd_d
      have hd2 : (s₂ : ℝ) * ((d / s₂ : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hs₂_dvd_d
      have hs1_ne : (s₁ : ℝ) ≠ 0 := by positivity
      have hs2_ne : (s₂ : ℝ) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by positivity
      have e1 : (u₁ : ℝ) * ((d / s₁ : ℕ) : ℝ) = (u₁ : ℝ) / (s₁ : ℝ) * (d : ℝ) := by
        rw [← hd1]; field_simp
      have e2 : (η_s : ℝ) * (u₂ : ℝ) * ((d / s₂ : ℕ) : ℝ) =
          (η_s : ℝ) * (u₂ : ℝ) / (s₂ : ℝ) * (d : ℝ) := by
        rw [← hd2]; field_simp
      rw [e1, e2]
      have hk_mul := congrArg (fun x => x * ((d : ℝ) * (r₀ : ℝ))) hk_int
      dsimp only at hk_mul
      rw [hc1_r, mul_div_assoc, hc2_r] at hk_mul
      dsimp only [K_tot]
      push_cast
      field_simp at hk_mul ⊢
      linarith
    have htot_z : ((u₁ : ℤ) * ((d / s₁ : ℕ) : ℤ) +
        η_s * (u₂ : ℤ) * ((d / s₂ : ℕ) : ℤ) - (a : ℤ)) * (r₀ : ℤ) +
        ((v₁ : ℤ) + η_s * (v₂ : ℤ)) * (d : ℤ) =
        (d : ℤ) * (r₀ : ℤ) * K_tot := by
      apply Int.cast_injective (α := ℝ)
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linarith [htot_r]
    have hd_dvd_u : (d : ℤ) ∣ ((u₁ : ℤ) * ((d / s₁ : ℕ) : ℤ) +
        η_s * (u₂ : ℤ) * ((d / s₂ : ℕ) : ℤ) - (a : ℤ)) := by
      have h1 : (d : ℤ) ∣ (r₀ : ℤ) * ((u₁ : ℤ) * ((d / s₁ : ℕ) : ℤ) +
          η_s * (u₂ : ℤ) * ((d / s₂ : ℕ) : ℤ) - (a : ℤ)) :=
        ⟨(r₀ : ℤ) * K_tot - ((v₁ : ℤ) + η_s * (v₂ : ℤ)), by linarith⟩
      exact (nat_coprime_to_int hcop_r₀d.symm).dvd_of_dvd_mul_left h1
    have hr₀_dvd_v : (r₀ : ℤ) ∣ ((v₁ : ℤ) + η_s * (v₂ : ℤ)) := by
      have h1 : (r₀ : ℤ) ∣ (d : ℤ) * ((v₁ : ℤ) + η_s * (v₂ : ℤ)) :=
        ⟨(d : ℤ) * K_tot - ((u₁ : ℤ) * ((d / s₁ : ℕ) : ℤ) +
          η_s * (u₂ : ℤ) * ((d / s₂ : ℕ) : ℤ) - (a : ℤ)), by linarith⟩
      exact (nat_coprime_to_int hcop_r₀d).dvd_of_dvd_mul_left h1
    have hsq_r₀ : Squarefree r₀ := hsq₁.squarefree_of_dvd hr₀_dvd_r₁
    have hcop_r₀b : r₀.Coprime b := hcop₁.coprime_dvd_left hr₀_dvd_r₁
    have hr₀_le : r₀ ≤ min (M₁ / s₁) (M₂ / s₂) :=
      le_min ((Nat.le_div_iff_mul_le hs₁_pos).mpr (by rw [mul_comm, hs₁_eq]; exact hr₁_le))
             ((Nat.le_div_iff_mul_le hs₂_pos).mpr (by rw [mul_comm, hs₂_eq]; exact hr₂_le))
    refine ⟨⟨⟨(s₁, s₂), r₀⟩, ((u₁, u₂), (v₁, v₂))⟩, mem_sigma.mpr ⟨mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hs₁_dvd_d, by omega⟩,
        Nat.mem_divisors.mpr ⟨hs₂_dvd_d, by omega⟩⟩, hlcm_s⟩,
       mem_filter.mpr ⟨mem_Icc.mpr ⟨hr₀_pos, hr₀_le⟩, hsq_r₀, hcop_r₀b, hcop_r₀d⟩⟩,
      mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp huv₁).1, (mem_product.mp huv₂).1⟩, hd_dvd_u⟩,
         mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp huv₁).2, (mem_product.mp huv₂).2⟩, hr₀_dvd_v⟩⟩⟩, ?_⟩
    dsimp only [Φ]
    exact Sigma.ext (Prod.ext hs₁_eq hs₂_eq) (heq_of_eq (Prod.ext hc₁_crt hc₂_crt))
  · rintro ⟨⟨⟨s₁, s₂⟩, r₀⟩, ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩⟩ hx
    obtain ⟨hsr, _⟩ := mem_sigma.mp hx
    dsimp only at hsr
    obtain ⟨hss, hr₀⟩ := mem_sigma.mp hsr
    dsimp only at hss hr₀
    obtain ⟨hss_div, _⟩ := mem_filter.mp hss
    have hs₁_dvd_d := Nat.dvd_of_mem_divisors (mem_product.mp hss_div).1
    have hs₂_dvd_d := Nat.dvd_of_mem_divisors (mem_product.mp hss_div).2
    have hs₁_pos : 1 ≤ s₁ := Nat.pos_of_mem_divisors (mem_product.mp hss_div).1
    have hs₂_pos : 1 ≤ s₂ := Nat.pos_of_mem_divisors (mem_product.mp hss_div).2
    obtain ⟨hr₀I, hsq_r₀, _, hcop_r₀d⟩ := mem_filter.mp hr₀
    have hr₀_pos : 1 ≤ r₀ := (mem_Icc.mp hr₀I).1
    have hcop_s₁r₀ : s₁.Coprime r₀ := hcop_r₀d.symm.coprime_dvd_left hs₁_dvd_d
    have hcop_s₂r₀ : s₂.Coprime r₀ := hcop_r₀d.symm.coprime_dvd_left hs₂_dvd_d
    dsimp only [term, Φ, μφ]
    rw [(units0_crt_bij hs₁_pos hr₀_pos hcop_s₁r₀).2.2 A₁ (u₁, v₁),
        (units0_crt_bij hs₂_pos hr₀_pos hcop_s₂r₀).2.2 (T₁ + η_s * A₁) (u₂, v₂)]
    have hmu1 : ((moebius (s₁ * r₀) : ℤ) : ℝ) = ((moebius s₁ : ℤ) : ℝ) * ((moebius r₀ : ℤ) : ℝ) := by
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hcop_s₁r₀
    have hmu2 : ((moebius (s₂ * r₀) : ℤ) : ℝ) = ((moebius s₂ : ℤ) : ℝ) * ((moebius r₀ : ℤ) : ℝ) := by
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hcop_s₂r₀
    have hmu_sq : ((moebius r₀ : ℤ) : ℝ) * ((moebius r₀ : ℤ) : ℝ) = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq_r₀]
      have hall : ∀ p ∈ r₀.primeFactors, Nat.Prime p :=
        fun _ hp => Nat.prime_of_mem_primeFactors hp
      revert hall
      refine Finset.induction_on r₀.primeFactors ?_ ?_
      · intro _
        simp
      · intro p S hpS ih hSp
        have hp := hSp p (mem_insert_self p S)
        have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hSp q (mem_insert_of_mem hq)
        have hcop_pS : p.Coprime (∏ q ∈ S, q) :=
          Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hp (hS' q hq)).mpr fun he => hpS (he ▸ hq)
        rw [prod_insert hpS]
        have hm := isMultiplicative_moebius.map_mul_of_coprime hcop_pS
        rw [moebius_apply_prime hp] at hm
        have hmr : ((moebius (p * ∏ q ∈ S, q) : ℤ) : ℝ) =
            ((-1 : ℤ) : ℝ) * ((moebius (∏ q ∈ S, q) : ℤ) : ℝ) := by
          exact_mod_cast hm
        push_cast at hmr
        rw [hmr]
        nlinarith [ih hS']
    have htot1 : ((s₁ * r₀).totient : ℝ) = (s₁.totient : ℝ) * (r₀.totient : ℝ) := by
      rw [Nat.totient_mul hcop_s₁r₀, Nat.cast_mul]
    have htot2 : ((s₂ * r₀).totient : ℝ) = (s₂.totient : ℝ) * (r₀.totient : ℝ) := by
      rw [Nat.totient_mul hcop_s₂r₀, Nat.cast_mul]
    have hcoeff_r :
        (((moebius (s₁ * r₀) : ℤ) : ℝ) / ((s₁ * r₀).totient : ℝ)) *
          (((moebius (s₂ * r₀) : ℤ) : ℝ) / ((s₂ * r₀).totient : ℝ)) =
        (((moebius s₁ : ℤ) : ℝ) / (s₁.totient : ℝ)) *
          (((moebius s₂ : ℤ) : ℝ) / (s₂.totient : ℝ)) *
          (1 / ((r₀.totient : ℝ) ^ 2)) := by
      rw [hmu1, hmu2, htot1, htot2]
      have hs1_t : (s₁.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs₁_pos).ne'
      have hs2_t : (s₂.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs₂_pos).ne'
      have hr0_t : (r₀.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr₀_pos).ne'
      field_simp
      rw [sq, hmu_sq]
      ring
    have hcoeff_c :
        ((((moebius (s₁ * r₀) : ℤ) : ℝ) / ((s₁ * r₀).totient : ℝ)) : ℂ) *
          ((((moebius (s₂ * r₀) : ℤ) : ℝ) / ((s₂ * r₀).totient : ℝ)) : ℂ) =
        ((((moebius s₁ : ℤ) : ℝ) / (s₁.totient : ℝ)) : ℂ) *
          ((((moebius s₂ : ℤ) : ℝ) / (s₂.totient : ℝ)) : ℂ) *
          (1 / ((r₀.totient : ℂ) ^ 2)) := by
      have hc := congrArg Complex.ofReal hcoeff_r
      push_cast at hc
      exact hc
    rw [hcoeff_c]
    ring

theorem ramR_zero_eq (r : ℕ) : ramR r 0 = (r.totient : ℝ) := by
  by_cases hr : 1 ≤ r
  · have h := ram_units0_eq hr 0
    simp only [Int.cast_zero, mul_zero, zero_div, ee_zero, sum_const,
      units0_card hr, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  · have hr0 : r = 0 := by omega
    subst r
    simp [ramR]

theorem r0_sum_abs_bound {X Q : ℕ} (hX : 10 ≤ X) (hQX : Q ≤ X) (T₁ : ℤ) :
    ∑ r ∈ (Icc 1 Q).filter Squarefree, |ramR r T₁| / ((r.totient : ℝ) ^ 2) ≤
      if T₁ = 0 then 60 * (PCFourier.logs X) ^ 3 else 16 * S_sing T₁ := by
  by_cases hT : T₁ = 0
  · subst T₁
    simp only [ite_true]
    have hle : ∑ r ∈ (Icc 1 Q).filter Squarefree, |ramR r 0| / ((r.totient : ℝ) ^ 2) ≤
        ∑ r ∈ Icc 1 Q, 1 / (r.totient : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      refine sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      have htot_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      rw [ramR_zero_eq, abs_of_pos htot_pos, sq, div_mul_eq_div_div, div_self htot_pos.ne']
    exact hle.trans (totient_inv_sum_le hX hQX)
  · rw [ite_eq_right_iff.mpr fun h => (hT h).elim]
    exact squarefree_coprime_sum_bound hT

theorem LambdaCop_tail_diff_eq {b h M₁ M₂ : ℕ} (lo_t hi_t : Fin (h_low h - 1) → ℕ)
    {η_s : ℤ} (A₁ T₁ : ℤ) (hb : 100 ≤ b) (_hh1000 : 1000 ≤ h)
    (hM₁ : M₁ ≤ Q_cut (b ^ h)) (hM₂ : M₂ ≤ Q_cut (b ^ h))
    (hη : η_s = 1 ∨ η_s = -1)
    (hvalid : PCDist.Valid b
      (fun i => if hi' : i < h_low h - 1 then (Icc (lo_t ⟨i, hi'⟩) (hi_t ⟨i, hi'⟩)).card else b)
      (h_low h - 1)) :
    let B_tail := Fintype.piFinset (fun i : Fin (h_low h - 1) => Icc (lo_t i) (hi_t i))
    let Q := Q_cut (b ^ h)
    let S₁ := (Icc 1 M₁).filter (fun r => Squarefree r ∧ r.Coprime b)
    let S₂ := (Icc 1 M₂).filter (fun r => Squarefree r ∧ r.Coprime b)
    let All := (S₁ ×ˢ S₂).sigma (fun rr => units0 rr.1 ×ˢ units0 rr.2)
    let μφ : ℕ → ℂ := fun r => ((((moebius r : ℤ) : ℝ) / (r.totient : ℝ)) : ℂ)
    let term : Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) → ℂ := fun q =>
      μφ q.1.1 * μφ q.1.2 *
        (ee ((q.2.1 : ℝ) * (A₁ : ℝ) / (q.1.1 : ℝ)) *
          ee ((q.2.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (q.1.2 : ℝ)))
    let avg_da : ℕ × ℕ → ℂ := fun da =>
      ((B_tail.card : ℂ)⁻¹) *
        ∑ w ∈ B_tail, ee ((valD b w : ℝ) * ((b : ℝ) * ((da.2 : ℝ) / (da.1 : ℝ))))
    |(B_tail.card : ℝ)⁻¹ *
        (∑ w ∈ B_tail,
          LambdaCop b M₁ (A₁ + (b : ℤ) * (valD b w : ℤ)) *
            LambdaCop b M₂ (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) -
      (∑ r ∈ (Icc 1 (min M₁ M₂)).filter (fun r => Squarefree r ∧ r.Coprime b),
        ramR r T₁ / ((r.totient : ℝ) ^ 2))| =
    ‖∑ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b),
      ∑ a ∈ units0 d,
        avg_da (d, a) *
          (∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)), term q)‖ := by
  intro B_tail Q S₁ S₂ All μφ term avg_da
  have hX1 : 1 ≤ b ^ h := Nat.one_le_pow h b (by omega)
  have hB_pos : 0 < B_tail.card := by
    dsimp only [B_tail]
    rw [Fintype.card_piFinset]
    refine prod_pos fun i _ => ?_
    have hal := hvalid i.1 i.2
    dsimp only at hal
    rw [dite_eq_left_of_eq_true (eq_true i.2)] at hal
    exact lt_of_lt_of_le (by decide : 0 < 2) (PCDist.dims hal).2.1
  have hB_ne_c : (B_tail.card : ℂ) ≠ 0 := by exact_mod_cast hB_pos.ne'
  have hexpand_c :
      ((((B_tail.card : ℝ)⁻¹) *
        ∑ w ∈ B_tail,
          LambdaCop b M₁ (A₁ + (b : ℤ) * (valD b w : ℤ)) *
            LambdaCop b M₂ (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ))) : ℝ) : ℂ) =
      ∑ q ∈ All, term q * avg_da (red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    unfold LambdaCop c_rad
    have hw_eq : ∀ w ∈ B_tail,
        (((∑ r₁ ∈ S₁, ((moebius r₁ : ℤ) : ℝ) / (r₁.totient : ℝ) *
            ramR r₁ (A₁ + (b : ℤ) * (valD b w : ℤ))) *
          (∑ r₂ ∈ S₂, ((moebius r₂ : ℤ) : ℝ) / (r₂.totient : ℝ) *
            ramR r₂ (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) : ℝ) : ℂ) =
        ∑ q ∈ All, term q *
          ee ((valD b w : ℝ) * ((b : ℝ) * ((q.2.1 : ℝ) / (q.1.1 : ℝ) +
            (η_s : ℝ) * (q.2.2 : ℝ) / (q.1.2 : ℝ)))) := by
      intro w _
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul_sum, ← sum_product']
      dsimp only [All]
      rw [sum_sigma]
      refine sum_congr rfl ?_
      rintro ⟨r₁, r₂⟩ hrr
      obtain ⟨hr₁S, hr₂S⟩ := mem_product.mp hrr
      dsimp only at hr₁S hr₂S
      have hr₁_pos : 1 ≤ r₁ := (mem_Icc.mp (mem_filter.mp hr₁S).1).1
      have hr₂_pos : 1 ≤ r₂ := (mem_Icc.mp (mem_filter.mp hr₂S).1).1
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div,
        ← ram_units0_eq hr₁_pos, ← ram_units0_eq hr₂_pos]
      have hmul_sums :
          (μφ r₁ * ∑ a₁ ∈ units0 r₁, ee ((a₁ : ℝ) * ((A₁ + (b : ℤ) * (valD b w : ℤ) : ℤ) : ℝ) / (r₁ : ℝ))) *
          (μφ r₂ * ∑ a₂ ∈ units0 r₂, ee ((a₂ : ℝ) * ((T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)) : ℤ) : ℝ) / (r₂ : ℝ))) =
          ∑ cc ∈ units0 r₁ ×ˢ units0 r₂,
            μφ r₁ * μφ r₂ *
              (ee ((cc.1 : ℝ) * ((A₁ + (b : ℤ) * (valD b w : ℤ) : ℤ) : ℝ) / (r₁ : ℝ)) *
               ee ((cc.2 : ℝ) * ((T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)) : ℤ) : ℝ) / (r₂ : ℝ))) := by
        rw [mul_mul_mul_comm, sum_mul_sum, ← sum_product', mul_sum]
      dsimp only [μφ] at hmul_sums
      rw [hmul_sums]
      refine sum_congr rfl ?_
      rintro ⟨c₁, c₂⟩ _
      dsimp only [term]
      have hp1 : (c₁ : ℝ) * ((A₁ + (b : ℤ) * (valD b w : ℤ) : ℤ) : ℝ) / (r₁ : ℝ) =
          (c₁ : ℝ) * (A₁ : ℝ) / (r₁ : ℝ) + (valD b w : ℝ) * ((b : ℝ) * ((c₁ : ℝ) / (r₁ : ℝ))) := by
        push_cast; ring
      have hp2 : (c₂ : ℝ) * ((T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)) : ℤ) : ℝ) / (r₂ : ℝ) =
          (c₂ : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (r₂ : ℝ) +
          (valD b w : ℝ) * ((b : ℝ) * ((η_s : ℝ) * (c₂ : ℝ) / (r₂ : ℝ))) := by
        push_cast; ring
      rw [hp1, hp2, ee_add, ee_add, mul_add, mul_add, ee_add]
      ring
    rw [sum_congr rfl hw_eq, sum_comm, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hrr, _⟩ := mem_sigma.mp hq
    obtain ⟨hr₁S, hr₂S⟩ := mem_product.mp hrr
    obtain ⟨hr₁I, hsq₁, hcop₁⟩ := mem_filter.mp hr₁S
    obtain ⟨hr₂I, hsq₂, hcop₂⟩ := mem_filter.mp hr₂S
    obtain ⟨_, _, k, hk⟩ := red_da_spec (mem_Icc.mp hr₁I).1 (mem_Icc.mp hr₂I).1
      ((mem_Icc.mp hr₁I).2.trans hM₁) ((mem_Icc.mp hr₂I).2.trans hM₂)
      hsq₁ hsq₂ hcop₁ hcop₂ (c₁ := q.2.1) (c₂ := q.2.2) (η_s := η_s)
    dsimp only [avg_da]
    rw [← mul_sum, mul_left_comm ((B_tail.card : ℂ)⁻¹) (term q)]
    refine congrArg (term q * ·) (congrArg (((B_tail.card : ℂ)⁻¹) * ·) ?_)
    refine sum_congr rfl fun w _ => ?_
    rw [hk]
    have hph : (valD b w : ℝ) * ((b : ℝ) *
        (((red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).2 : ℝ) /
          ((red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).1 : ℝ) + (k : ℝ))) =
        (valD b w : ℝ) * ((b : ℝ) *
          (((red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).2 : ℝ) /
            ((red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).1 : ℝ))) +
        (((valD b w : ℤ) * (b : ℤ) * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [hph, ee_add_int_cast]
  let D_all := (Icc 1 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b)
  let DA_all := D_all.sigma units0
  have hmaps_da : ∀ q ∈ All, (⟨(red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).1,
      (red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).2⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ DA_all := by
    intro q hq
    obtain ⟨hrr, _⟩ := mem_sigma.mp hq
    obtain ⟨hr₁S, hr₂S⟩ := mem_product.mp hrr
    obtain ⟨hr₁I, hsq₁, hcop₁⟩ := mem_filter.mp hr₁S
    obtain ⟨hr₂I, hsq₂, hcop₂⟩ := mem_filter.mp hr₂S
    obtain ⟨hd_mem, ha_mem, _⟩ := red_da_spec (mem_Icc.mp hr₁I).1 (mem_Icc.mp hr₂I).1
      ((mem_Icc.mp hr₁I).2.trans hM₁) ((mem_Icc.mp hr₂I).2.trans hM₂)
      hsq₁ hsq₂ hcop₁ hcop₂ (c₁ := q.2.1) (c₂ := q.2.2) (η_s := η_s)
    exact mem_sigma.mpr ⟨hd_mem, ha_mem⟩
  have hfib_da :
      ∑ q ∈ All, term q * avg_da (red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s) =
      ∑ d ∈ D_all, ∑ a ∈ units0 d,
        avg_da (d, a) *
          (∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)), term q) := by
    rw [← sum_fiberwise_of_maps_to hmaps_da, sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    refine sum_congr rfl fun a _ => ?_
    have heq_f : All.filter (fun q =>
        (⟨(red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).1,
          (red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s).2⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨d, a⟩) =
        All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)) := by
      refine filter_congr fun q _ => ?_
      simp [Prod.ext_iff]
    rw [heq_f, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [(mem_filter.mp hq).2, mul_comm]
  have h1_mem_D : 1 ∈ D_all := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ?_⟩, squarefree_one, Nat.coprime_one_left b⟩
    have hX_gt : (1 : ℝ) ≤ ((b ^ h : ℕ) : ℝ) ^ ((244 / 1000 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
    exact one_le_pow₀ (Nat.le_floor hX_gt)
  have hD_erase : D_all.erase 1 = (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b) := by
    ext d
    simp only [D_all, mem_erase, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hne1, ⟨hd1, hdQ⟩, hsq, hcop⟩
      exact ⟨⟨by omega, hdQ⟩, hsq, hcop⟩
    · rintro ⟨⟨hd2, hdQ⟩, hsq, hcop⟩
      exact ⟨by omega, ⟨by omega, hdQ⟩, hsq, hcop⟩
  rw [← add_sum_erase _ _ h1_mem_D, hD_erase] at hfib_da
  have hd1_val :
      (∑ a ∈ units0 1,
        avg_da (1, a) *
          (∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (1, a)), term q)) =
      ((∑ r ∈ (Icc 1 (min M₁ M₂)).filter (fun r => Squarefree r ∧ r.Coprime b),
        ramR r T₁ / ((r.totient : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hu1 : units0 1 = {0} := by decide
    rw [hu1, sum_singleton, fiber_coeff_eq A₁ T₁ hM₁ hM₂ hη h1_mem_D (by rw [hu1]; exact mem_singleton_self 0)]
    have havg1 : avg_da (1, 0) = 1 := by
      dsimp only [avg_da]
      simp only [Nat.cast_zero, Nat.cast_one, div_one, mul_zero, ee_zero,
        sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hB_ne_c]
    have hss1 : ((1 : ℕ).divisors ×ˢ (1 : ℕ).divisors).filter (fun ss => ss.1.lcm ss.2 = 1) = {(1, 1)} := by
      decide
    have hpc1 : P_compat 1 1 1 0 η_s = {(0, 0)} := by
      ext ⟨u₁, u₂⟩
      simp only [P_compat, hu1, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, one_dvd _⟩⟩
    rw [havg1, one_mul, hss1, sum_singleton, hpc1, sum_singleton]
    dsimp only [μφ]
    simp only [moebius_apply_one, Int.cast_one, Nat.totient_one, Nat.cast_one,
      Complex.ofReal_one, div_one, one_mul, Nat.cast_zero, zero_mul, ee_zero, Nat.div_one]
    have hfil : (Icc 1 (min M₁ M₂)).filter (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b ∧ r₀.Coprime 1) =
        (Icc 1 (min M₁ M₂)).filter (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b) :=
      filter_congr fun r₀ _ => by simp
    rw [hfil, Complex.ofReal_sum]
    refine sum_congr rfl fun r₀ _ => ?_
    push_cast
    rfl
  rw [hd1_val] at hfib_da
  have hdiff_c :
      ((((B_tail.card : ℝ)⁻¹ *
          (∑ w ∈ B_tail,
            LambdaCop b M₁ (A₁ + (b : ℤ) * (valD b w : ℤ)) *
              LambdaCop b M₂ (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) -
        (∑ r ∈ (Icc 1 (min M₁ M₂)).filter (fun r => Squarefree r ∧ r.Coprime b),
          ramR r T₁ / ((r.totient : ℝ) ^ 2)) : ℝ)) : ℂ) =
      ∑ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b),
        ∑ a ∈ units0 d,
          avg_da (d, a) *
            (∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)), term q) := by
    rw [Complex.ofReal_sub, hexpand_c, hfib_da, add_sub_cancel_left]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c]

theorem LambdaCop_tail_corr (b : ℕ) (hb : 100 ≤ b) :
    ∃ C_low c_low : ℝ, ∃ h_low0 : ℕ, 0 < C_low ∧ 0 < c_low ∧ 1000 ≤ h_low0 ∧
      ∀ (h M₁ M₂ : ℕ) (lo_t hi_t : Fin (h_low h - 1) → ℕ) (η_s : ℤ) (A₁ T₁ : ℤ),
        h_low0 ≤ h →
        M₁ ≤ Q_cut (b ^ h) →
        M₂ ≤ Q_cut (b ^ h) →
        (η_s = 1 ∨ η_s = -1) →
        PCDist.Valid b
          (fun i => if hi' : i < h_low h - 1 then (Icc (lo_t ⟨i, hi'⟩) (hi_t ⟨i, hi'⟩)).card else b)
          (h_low h - 1) →
        let B_tail := Fintype.piFinset (fun i : Fin (h_low h - 1) => Icc (lo_t i) (hi_t i))
        |(B_tail.card : ℝ)⁻¹ *
            (∑ w ∈ B_tail,
              LambdaCop b M₁ (A₁ + (b : ℤ) * (valD b w : ℤ)) *
                LambdaCop b M₂ (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) -
          (∑ r ∈ (Icc 1 (min M₁ M₂)).filter (fun r => Squarefree r ∧ r.Coprime b),
            ramR r T₁ / ((r.totient : ℝ) ^ 2))| ≤
          (if T₁ = 0 then 60 * (PCFourier.logs (b ^ h)) ^ 3 else 16 * S_sing T₁) *
            C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) := by
  obtain ⟨C_low, c_low, h_low0, hC_pos, hc_pos, hh0_1000, hmaster⟩ :=
    master_coprime_fourier_sum b 2 hb
  refine ⟨C_low, c_low, h_low0, hC_pos, hc_pos, hh0_1000, ?_⟩
  intro h M₁ M₂ lo_t hi_t η_s A₁ T₁ hh hM₁ hM₂ hη hvalid B_tail
  let H := h_low h - 1
  let X := b ^ h
  let Q := Q_cut X
  have hh1000 : 1000 ≤ h := hh0_1000.trans hh
  have hX10 : 10 ≤ X := by
    dsimp only [X]
    calc
      10 ≤ 100 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ h)
  have hQX : Q ≤ X := by
    dsimp only [Q]
    unfold Q_cut
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hrp : (X : ℝ) ^ ((244 / 1000 : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    rw [Real.rpow_one] at hrp
    exact Nat.floor_le_of_le hrp
  let m_t : ℕ → ℕ := fun i =>
    if hi' : i < H then (Icc (lo_t ⟨i, hi'⟩) (hi_t ⟨i, hi'⟩)).card else b
  have hB_pos : 0 < B_tail.card := by
    dsimp only [B_tail]
    rw [Fintype.card_piFinset]
    refine prod_pos fun i _ => ?_
    have hal := hvalid i.1 i.2
    dsimp only at hal
    rw [dite_eq_left_of_eq_true (eq_true i.2)] at hal
    exact lt_of_lt_of_le (by decide : 0 < 2) (PCDist.dims hal).2.1
  let S₁ := (Icc 1 M₁).filter (fun r => Squarefree r ∧ r.Coprime b)
  let S₂ := (Icc 1 M₂).filter (fun r => Squarefree r ∧ r.Coprime b)
  let All := (S₁ ×ˢ S₂).sigma (fun rr => units0 rr.1 ×ˢ units0 rr.2)
  let μφ : ℕ → ℂ := fun r => ((((moebius r : ℤ) : ℝ) / (r.totient : ℝ)) : ℂ)
  let term : Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) → ℂ := fun q =>
    μφ q.1.1 * μφ q.1.2 *
      (ee ((q.2.1 : ℝ) * (A₁ : ℝ) / (q.1.1 : ℝ)) *
        ee ((q.2.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (q.1.2 : ℝ)))
  let avg_da : ℕ × ℕ → ℂ := fun da =>
    ((B_tail.card : ℂ)⁻¹) *
      ∑ w ∈ B_tail, ee ((valD b w : ℝ) * ((b : ℝ) * ((da.2 : ℝ) / (da.1 : ℝ))))
  let D_all := (Icc 1 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b)
  rw [LambdaCop_tail_diff_eq lo_t hi_t A₁ T₁ hb hh1000 hM₁ hM₂ hη hvalid]
  let B_T1 : ℝ := if T₁ = 0 then 60 * (PCFourier.logs X) ^ 3 else 16 * S_sing T₁
  have hBT1_nn : 0 ≤ B_T1 := by
    dsimp only [B_T1]
    split_ifs with hT
    · have := PCFourier.one_le_logs hX10; positivity
    · exact mul_nonneg (by norm_num) (le_trans zero_le_one (S_sing_ge_one hT))
  have hr0_bd : ∀ ss : ℕ × ℕ, ∀ d : ℕ,
      ‖∑ r₀ ∈ (Icc 1 (min (M₁ / ss.1) (M₂ / ss.2))).filter
          (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b ∧ r₀.Coprime d),
        ((ramR r₀ T₁ : ℝ) : ℂ) / ((r₀.totient : ℂ) ^ 2)‖ ≤ B_T1 := by
    intro ss d
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Icc 1 (min (M₁ / ss.1) (M₂ / ss.2))).filter
        (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b ∧ r₀.Coprime d) ⊆
        (Icc 1 Q).filter Squarefree := by
      intro r₀ hr₀
      obtain ⟨hrI, hsq, _, _⟩ := mem_filter.mp hr₀
      obtain ⟨hr1, hr_min⟩ := mem_Icc.mp hrI
      have hrQ : r₀ ≤ Q := ((le_min_iff.mp hr_min).1).trans ((Nat.div_le_self _ _).trans hM₁)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1, hrQ⟩, hsq⟩
    have hterm_norm : ∀ r₀ : ℕ,
        ‖((ramR r₀ T₁ : ℝ) : ℂ) / ((r₀.totient : ℂ) ^ 2)‖ =
          |ramR r₀ T₁| / ((r₀.totient : ℝ) ^ 2) := by
      intro r₀
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
    simp_rw [hterm_norm]
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (r0_sum_abs_bound hX10 hQX T₁)
  have havg_bd : ∀ d a : ℕ, 1 ≤ d →
      ‖avg_da (d, a)‖ = PCDist.A b m_t H (((Nat.mod (b * a) d : ℕ) : ℝ) / (d : ℝ)) := by
    intro d a hd
    dsimp only [avg_da]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hmod_div := Nat.mod_add_div (b * a) d
    let qd : ℕ := (b * a) / d
    have hcast : (Nat.mod (b * a) d : ℝ) + (d : ℝ) * (qd : ℝ) = (b : ℝ) * (a : ℝ) := by
      have hc : ((Nat.mod (b * a) d + d * qd : ℕ) : ℝ) = ((b * a : ℕ) : ℝ) :=
        congrArg Nat.cast hmod_div
      push_cast at hc ⊢
      linarith
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hrew : ∀ w ∈ B_tail,
        ee ((valD b w : ℝ) * ((b : ℝ) * ((a : ℝ) / (d : ℝ)))) =
        ee ((valD b w : ℝ) * (((Nat.mod (b * a) d : ℕ) : ℝ) / (d : ℝ))) := by
      intro w _
      have hph : (valD b w : ℝ) * ((b : ℝ) * ((a : ℝ) / (d : ℝ))) =
          (valD b w : ℝ) * (((Nat.mod (b * a) d : ℕ) : ℝ) / (d : ℝ)) +
          (((valD b w : ℤ) * (qd : ℤ) : ℤ) : ℝ) := by
        have hba : (b : ℝ) * ((a : ℝ) / (d : ℝ)) =
            ((Nat.mod (b * a) d : ℕ) : ℝ) / (d : ℝ) + (qd : ℝ) := by
          field_simp
          linarith
        rw [hba, mul_add]
        push_cast
        ring
      rw [hph, ee_add_int_cast]
    rw [sum_congr rfl hrew, B_tail_fourier_eq lo_t hi_t, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hB_pos.ne'), one_mul]
  have hfib_bd : ∀ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b),
      ∀ a ∈ units0 d,
        ‖∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)), term q‖ ≤
          (((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) * B_T1 := by
    intro d hd a ha
    obtain ⟨hdI, hsq_d, hcop_db⟩ := mem_filter.mp hd
    have hd1 : 1 ≤ d := le_trans (by decide) (mem_Icc.mp hdI).1
    have hd_mem1 : d ∈ D_all :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, (mem_Icc.mp hdI).2⟩, hsq_d, hcop_db⟩
    rw [fiber_coeff_eq A₁ T₁ hM₁ hM₂ hη hd_mem1 ha]
    refine (norm_sum_le _ _).trans ?_
    have hss_each : ∀ ss ∈ (d.divisors ×ˢ d.divisors).filter (fun ss => ss.1.lcm ss.2 = d),
        ‖μφ ss.1 * μφ ss.2 *
          (∑ u ∈ P_compat d ss.1 ss.2 a η_s,
            ee ((u.1 : ℝ) * (A₁ : ℝ) / (ss.1 : ℝ)) *
              ee ((u.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (ss.2 : ℝ))) *
          (∑ r₀ ∈ (Icc 1 (min (M₁ / ss.1) (M₂ / ss.2))).filter
              (fun r₀ => Squarefree r₀ ∧ r₀.Coprime b ∧ r₀.Coprime d),
            ((ramR r₀ T₁ : ℝ) : ℂ) / ((r₀.totient : ℂ) ^ 2))‖ ≤
          (1 / (d.totient : ℝ)) * B_T1 := by
      intro ss hss
      obtain ⟨hss_div, hlcm_s⟩ := mem_filter.mp hss
      have hs₁_dvd : ss.1 ∣ d := Nat.dvd_of_mem_divisors (mem_product.mp hss_div).1
      have hs₂_dvd : ss.2 ∣ d := Nat.dvd_of_mem_divisors (mem_product.mp hss_div).2
      rw [norm_mul, norm_mul, norm_mul]
      have hm1 : ‖μφ ss.1‖ ≤ 1 / (ss.1.totient : ℝ) := by
        dsimp only [μφ]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast]
        have : |((moebius ss.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := ss.1)
        exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
      have hm2 : ‖μφ ss.2‖ ≤ 1 / (ss.2.totient : ℝ) := by
        dsimp only [μφ]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast]
        have : |((moebius ss.2 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := ss.2)
        exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
      have hu_sum : ‖∑ u ∈ P_compat d ss.1 ss.2 a η_s,
            ee ((u.1 : ℝ) * (A₁ : ℝ) / (ss.1 : ℝ)) *
              ee ((u.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (ss.2 : ℝ))‖ ≤
          ((P_compat d ss.1 ss.2 a η_s).card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ u ∈ P_compat d ss.1 ss.2 a η_s,
            ‖ee ((u.1 : ℝ) * (A₁ : ℝ) / (ss.1 : ℝ)) *
              ee ((u.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (ss.2 : ℝ))‖ = 1 := by
          intro u _
          rw [← ee_add, KcOmegaVeryShortAsymptotic.Basic.norm_ee]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      have h12 : ‖μφ ss.1‖ * ‖μφ ss.2‖ *
          ‖∑ u ∈ P_compat d ss.1 ss.2 a η_s,
            ee ((u.1 : ℝ) * (A₁ : ℝ) / (ss.1 : ℝ)) *
              ee ((u.2 : ℝ) * ((T₁ + η_s * A₁ : ℤ) : ℝ) / (ss.2 : ℝ))‖ ≤
          ((P_compat d ss.1 ss.2 a η_s).card : ℝ) / ((ss.1.totient : ℝ) * (ss.2.totient : ℝ)) := by
        calc
          ‖μφ ss.1‖ * ‖μφ ss.2‖ * _
            ≤ (1 / (ss.1.totient : ℝ)) * (1 / (ss.2.totient : ℝ)) *
                ((P_compat d ss.1 ss.2 a η_s).card : ℝ) :=
              mul_le_mul (mul_le_mul hm1 hm2 (norm_nonneg _) (by positivity))
                hu_sum (norm_nonneg _) (by positivity)
          _ = ((P_compat d ss.1 ss.2 a η_s).card : ℝ) / ((ss.1.totient : ℝ) * (ss.2.totient : ℝ)) := by
              ring
      have hsp := s_pair_count_le hd1 hsq_d hs₁_dvd hs₂_dvd hlcm_s hη (a := a)
      exact mul_le_mul (h12.trans hsp) (hr0_bd ss d) (norm_nonneg _) (by positivity)
    calc
      ∑ ss ∈ (d.divisors ×ˢ d.divisors).filter (fun ss => ss.1.lcm ss.2 = d), _
        ≤ ∑ _ss ∈ (d.divisors ×ˢ d.divisors).filter (fun ss => ss.1.lcm ss.2 = d),
            ((1 / (d.totient : ℝ)) * B_T1) := sum_le_sum hss_each
      _ ≤ ∑ _ss ∈ d.divisors ×ˢ d.divisors, ((1 / (d.totient : ℝ)) * B_T1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) * B_T1 := by
          rw [sum_const, card_product, nsmul_eq_mul]
          push_cast
          ring
  refine (norm_sum_le _ _).trans ?_
  have hd_each : ∀ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b),
      ‖∑ a ∈ units0 d, avg_da (d, a) *
        (∑ q ∈ All.filter (fun q => red_da q.1.1 q.1.2 q.2.1 q.2.2 η_s = (d, a)), term q)‖ ≤
      B_T1 * ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) *
        ∑ a ∈ (range d).filter (fun a => a.Coprime d),
          PCDist.A b m_t H ((a : ℝ) / (d : ℝ))) := by
    intro d hd
    have hd1 : 1 ≤ d := le_trans (by decide) (mem_Icc.mp (mem_filter.mp hd).1).1
    have hcop_db : d.Coprime b := (mem_filter.mp hd).2.2
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ a ∈ units0 d, ‖avg_da (d, a) * _‖
        ≤ ∑ a ∈ units0 d,
            PCDist.A b m_t H (((Nat.mod (b * a) d : ℕ) : ℝ) / (d : ℝ)) *
              ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) * B_T1) := by
          refine sum_le_sum fun a ha => ?_
          rw [norm_mul, havg_bd d a hd1]
          exact mul_le_mul_of_nonneg_left (hfib_bd d hd a ha) (PCDist.A_nn _ _ _ _)
      _ = (∑ a ∈ units0 d, PCDist.A b m_t H (((Nat.mod (b * a) d : ℕ) : ℝ) / (d : ℝ))) *
            ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) * B_T1) := (sum_mul _ _ _).symm
      _ = B_T1 * ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) *
            ∑ a ∈ (range d).filter (fun a => a.Coprime d),
              PCDist.A b m_t H ((a : ℝ) / (d : ℝ))) := by
          rw [units0_mul_mod_bij hd1 hcop_db (fun a => PCDist.A b m_t H ((a : ℝ) / (d : ℝ)))]
          unfold units0
          ring
  have hsub_D2 : (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b) ⊆
      (Icc 2 (Q ^ 2)).filter (fun d => d.Coprime b) :=
    fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.2⟩
  calc
    ∑ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b), _
      ≤ ∑ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => Squarefree d ∧ d.Coprime b),
          B_T1 * ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) *
            ∑ a ∈ (range d).filter (fun a => a.Coprime d),
              PCDist.A b m_t H ((a : ℝ) / (d : ℝ))) := sum_le_sum hd_each
    _ ≤ ∑ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => d.Coprime b),
          B_T1 * ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) *
            ∑ a ∈ (range d).filter (fun a => a.Coprime d),
              PCDist.A b m_t H ((a : ℝ) / (d : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg hsub_D2 fun _ _ _ =>
          mul_nonneg hBT1_nn (mul_nonneg (by positivity) (sum_nonneg fun _ _ => PCDist.A_nn _ _ _ _))
    _ = B_T1 * ∑ d ∈ (Icc 2 (Q ^ 2)).filter (fun d => d.Coprime b),
          ((((d.divisors.card : ℝ) ^ 2) / (d.totient : ℝ)) *
            ∑ a ∈ (range d).filter (fun a => a.Coprime d),
              PCDist.A b m_t H ((a : ℝ) / (d : ℝ))) := (mul_sum _ _ _).symm
    _ ≤ B_T1 * (C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hmaster h m_t hh hvalid) hBT1_nn
    _ = B_T1 * C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) := by ring

theorem LambdaQZ_tail_corr_formula (b : ℕ) (hb : 100 ≤ b) :
    ∃ C_low c_low : ℝ, ∃ h_low0 : ℕ, 0 < C_low ∧ 0 < c_low ∧ 1000 ≤ h_low0 ∧
      ∀ (h : ℕ) (lo_t hi_t : Fin (h_low h - 1) → ℕ) (η_s : ℤ) (A₁ T₁ u₀ : ℤ),
        h_low0 ≤ h →
        (η_s = 1 ∨ η_s = -1) →
        Int.ModEq (b : ℤ) A₁ u₀ →
        PCDist.Valid b
          (fun i => if hi' : i < h_low h - 1 then (Icc (lo_t ⟨i, hi'⟩) (hi_t ⟨i, hi'⟩)).card else b)
          (h_low h - 1) →
        let Q := Q_cut (b ^ h)
        let B_tail := Fintype.piFinset (fun i : Fin (h_low h - 1) => Icc (lo_t i) (hi_t i))
        |(B_tail.card : ℝ)⁻¹ *
            (∑ w ∈ B_tail,
              LambdaQZ Q (A₁ + (b : ℤ) * (valD b w : ℤ)) *
                LambdaQZ Q (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) -
          (∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
            c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
              ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
                ramR r T₁ / ((r.totient : ℝ) ^ 2))| ≤
          ((rad_divs b).card : ℝ) ^ 2 *
            (if T₁ = 0 then 60 * (PCFourier.logs (b ^ h)) ^ 3 else 16 * S_sing T₁) *
            C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) := by
  obtain ⟨C_low, c_low, h_low0, hC_pos, hc_pos, hh0_1000, hcop_corr⟩ :=
    LambdaCop_tail_corr b hb
  refine ⟨C_low, c_low, h_low0, hC_pos, hc_pos, hh0_1000, ?_⟩
  intro h lo_t hi_t η_s A₁ T₁ u₀ hh hη hmod hvalid Q B_tail
  have hb1 : 1 ≤ b := by omega
  have hw_split : ∀ w ∈ B_tail,
      LambdaQZ Q (A₁ + (b : ℤ) * (valD b w : ℤ)) *
        LambdaQZ Q (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ))) =
      ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
        c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
          (LambdaCop b (Q / u) (A₁ + (b : ℤ) * (valD b w : ℤ)) *
           LambdaCop b (Q / v) (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) := by
    intro w _
    have hmod1 : Int.ModEq (b : ℤ) (A₁ + (b : ℤ) * (valD b w : ℤ)) u₀ := by
      have hm_bw : Int.ModEq (b : ℤ) ((b : ℤ) * (valD b w : ℤ)) 0 :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa only [add_zero] using hmod.add hm_bw
    have hmod2 : Int.ModEq (b : ℤ) (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ))) (T₁ + η_s * u₀) :=
      (Int.ModEq.refl T₁).add ((Int.ModEq.refl η_s).mul hmod1)
    rw [LambdaQZ_split_rad hb1 _ u₀ hmod1, LambdaQZ_split_rad hb1 _ (T₁ + η_s * u₀) hmod2,
      sum_mul_sum]
    refine sum_congr rfl fun u _ => ?_
    refine sum_congr rfl fun v _ => ?_
    ring
  have hsum_swap :
      (B_tail.card : ℝ)⁻¹ *
        (∑ w ∈ B_tail,
          LambdaQZ Q (A₁ + (b : ℤ) * (valD b w : ℤ)) *
            LambdaQZ Q (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) =
      ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
        c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
          ((B_tail.card : ℝ)⁻¹ *
            ∑ w ∈ B_tail,
              LambdaCop b (Q / u) (A₁ + (b : ℤ) * (valD b w : ℤ)) *
                LambdaCop b (Q / v) (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) := by
    rw [sum_congr rfl hw_split, sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_congr rfl fun u _ => sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    ring
  rw [hsum_swap, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let Err1 : ℝ :=
    (if T₁ = 0 then 60 * (PCFourier.logs (b ^ h)) ^ 3 else 16 * S_sing T₁) *
      C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)))
  have hErr_nn : 0 ≤ Err1 := by
    dsimp only [Err1]
    have hX10 : 10 ≤ b ^ h := by
      calc
        10 ≤ 100 ^ 2 := by decide
        _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
        _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) (by have := hh0_1000.trans hh; omega)
    have h1 : 0 ≤ (if T₁ = 0 then 60 * (PCFourier.logs (b ^ h)) ^ 3 else 16 * S_sing T₁) := by
      split_ifs with hT
      · have := PCFourier.one_le_logs hX10; positivity
      · exact mul_nonneg (by norm_num) (le_trans zero_le_one (S_sing_ge_one hT))
    exact mul_nonneg (mul_nonneg h1 hC_pos.le) (Real.exp_pos _).le
  have hu_each : ∀ u ∈ rad_divs b,
      |∑ v ∈ rad_divs b, c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
          ((B_tail.card : ℝ)⁻¹ *
            ∑ w ∈ B_tail,
              LambdaCop b (Q / u) (A₁ + (b : ℤ) * (valD b w : ℤ)) *
                LambdaCop b (Q / v) (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) -
        ∑ v ∈ rad_divs b, c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
          ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
            ramR r T₁ / ((r.totient : ℝ) ^ 2)| ≤
      ((rad_divs b).card : ℝ) * Err1 := by
    intro u hu
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hv_each : ∀ v ∈ rad_divs b,
        |c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
            ((B_tail.card : ℝ)⁻¹ *
              ∑ w ∈ B_tail,
                LambdaCop b (Q / u) (A₁ + (b : ℤ) * (valD b w : ℤ)) *
                  LambdaCop b (Q / v) (T₁ + η_s * (A₁ + (b : ℤ) * (valD b w : ℤ)))) -
          c_rad u u₀ * c_rad v (T₁ + η_s * u₀) *
            ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
              ramR r T₁ / ((r.totient : ℝ) ^ 2)| ≤ Err1 := by
      intro v hv
      rw [← mul_sub, abs_mul, abs_mul]
      have hcu : |c_rad u u₀| ≤ 1 := c_rad_abs_le_one (mem_filter.mp hu).2 _
      have hcv : |c_rad v (T₁ + η_s * u₀)| ≤ 1 := c_rad_abs_le_one (mem_filter.mp hv).2 _
      have hcc : |c_rad u u₀| * |c_rad v (T₁ + η_s * u₀)| ≤ 1 :=
        (mul_le_mul hcu hcv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hdiff := hcop_corr h (Q / u) (Q / v) lo_t hi_t η_s A₁ T₁ hh
        (Nat.div_le_self Q u) (Nat.div_le_self Q v) hη hvalid
      exact (mul_le_of_le_one_left (abs_nonneg _) hcc).trans hdiff
    calc
      ∑ v ∈ rad_divs b, _ ≤ ∑ _v ∈ rad_divs b, Err1 := sum_le_sum hv_each
      _ = ((rad_divs b).card : ℝ) * Err1 := by rw [sum_const, nsmul_eq_mul]
  calc
    ∑ u ∈ rad_divs b, _ ≤ ∑ _u ∈ rad_divs b, (((rad_divs b).card : ℝ) * Err1) :=
      sum_le_sum hu_each
    _ = ((rad_divs b).card : ℝ) ^ 2 *
          (if T₁ = 0 then 60 * (PCFourier.logs (b ^ h)) ^ 3 else 16 * S_sing T₁) *
          C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]
      dsimp only [Err1]
      ring

theorem LambdaQZ_low_box_corr (b : ℕ) (hb : 100 ≤ b) :
    ∃ h_low1 : ℕ, 1000 ≤ h_low1 ∧
      ∀ (h : ℕ) (hhl : 1 ≤ h_low h) (lo hi : Fin (h_low h) → ℕ) (η_s : ℤ) (X_hi T₁ : ℤ),
        h_low1 ≤ h →
        lo ⟨0, hhl⟩ ≤ hi ⟨0, hhl⟩ →
        (η_s = 1 ∨ η_s = -1) →
        PCDist.Valid b
          (fun i => if hi' : i < h_low h - 1 then
            (Icc (lo ⟨i + 1, by omega⟩) (hi ⟨i + 1, by omega⟩)).card else b)
          (h_low h - 1) →
        let Q := Q_cut (b ^ h)
        let B_low := Fintype.piFinset (fun j : Fin (h_low h) => Icc (lo j) (hi j))
        |(B_low.card : ℝ)⁻¹ *
          ∑ x_low ∈ B_low,
            LambdaQZ Q (X_hi + (valD b x_low : ℤ)) *
              LambdaQZ Q (T₁ + η_s * (X_hi + (valD b x_low : ℤ)))| ≤
          ((rad_divs b).card : ℝ) ^ 2 *
            (if T₁ = 0 then 63 * (PCFourier.logs (b ^ h)) ^ 3 else 65 / 4 * S_sing T₁) := by
  obtain ⟨C_low, c_low, h_low0, hC_pos, hc_pos, hh0_1000, htail⟩ :=
    LambdaQZ_tail_corr_formula b hb
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  obtain ⟨N_thr, hN_thr⟩ := exists_nat_gt
    (((Real.log (64 * C_low + 1) / c_low) ^ 2) / Real.log (b : ℝ) + 1)
  refine ⟨max h_low0 N_thr, hh0_1000.trans (le_max_left _ _), ?_⟩
  intro h hhl lo hi η_s X_hi T₁ hh hlo0 hη hvalid Q B_low
  have hh0 : h_low0 ≤ h := (le_max_left _ _).trans hh
  have hhN : N_thr ≤ h := (le_max_right _ _).trans hh
  have hh1000 : 1000 ≤ h := hh0_1000.trans hh0
  let X := b ^ h
  have hX10 : 10 ≤ X := by
    dsimp only [X]
    calc
      10 ≤ 100 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ h)
  have hQX : Q ≤ X := by
    dsimp only [Q]
    unfold Q_cut
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hrp : (X : ℝ) ^ ((244 / 1000 : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    rw [Real.rpow_one] at hrp
    exact Nat.floor_le_of_le hrp
  have hexp_small : C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) ≤ 1 / 64 := by
    have hlog_ge : ((Real.log (64 * C_low + 1) / c_low) ^ 2) ≤ Real.log ((b ^ h : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : ((Real.log (64 * C_low + 1) / c_low) ^ 2) / Real.log (b : ℝ) ≤ (h : ℝ) := by
        have h2 : (N_thr : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhN
        linarith
      exact (div_le_iff₀ hlogb_pos).mp h1
    have hlog_pos : 0 ≤ Real.log (64 * C_low + 1) / c_low :=
      div_nonneg (Real.log_nonneg (by linarith)) hc_pos.le
    have hsqrt_ge : Real.log (64 * C_low + 1) / c_low ≤ Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq hlog_pos]
      exact Real.sqrt_le_sqrt hlog_ge
    have hmul_ge : Real.log (64 * C_low + 1) ≤ c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)) := by
      linarith [(div_le_iff₀ hc_pos).mp hsqrt_ge]
    have hexp_le : Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ))) ≤
        1 / (64 * C_low + 1) := by
      rw [one_div, ← Real.exp_log (by positivity : 0 < 64 * C_low + 1), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)))
        ≤ C_low * (1 / (64 * C_low + 1)) := mul_le_mul_of_nonneg_left hexp_le hC_pos.le
      _ ≤ 1 / 64 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  let H := h_low h - 1
  have hH_succ : H + 1 = h_low h := by dsimp only [H]; omega
  let lo_t : Fin H → ℕ := fun i => lo ⟨i.1 + 1, by omega⟩
  let hi_t : Fin H → ℕ := fun i => hi ⟨i.1 + 1, by omega⟩
  let I₀ := Icc (lo ⟨0, by omega⟩) (hi ⟨0, by omega⟩)
  let B_tail := Fintype.piFinset (fun i : Fin H => Icc (lo_t i) (hi_t i))
  have hI₀_pos : 0 < I₀.card := by
    dsimp only [I₀]
    rw [Nat.card_Icc]
    omega
  have hBtail_pos : 0 < B_tail.card := by
    dsimp only [B_tail]
    rw [Fintype.card_piFinset]
    refine prod_pos fun i _ => ?_
    have hal := hvalid i.1 i.2
    dsimp only at hal
    rw [dite_eq_left_of_eq_true (eq_true i.2)] at hal
    exact lt_of_lt_of_le (by decide : 0 < 2) (PCDist.dims hal).2.1
  let cons_low : ℕ × (Fin H → ℕ) → (Fin (h_low h) → ℕ) := fun p j =>
    if hj0 : (j : ℕ) = 0 then p.1 else p.2 ⟨(j : ℕ) - 1, by omega⟩
  have hBlow_split :
      ∑ x_low ∈ B_low,
        LambdaQZ Q (X_hi + (valD b x_low : ℤ)) *
          LambdaQZ Q (T₁ + η_s * (X_hi + (valD b x_low : ℤ))) =
      ∑ u₀ ∈ I₀, ∑ w ∈ B_tail,
        LambdaQZ Q ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
          LambdaQZ Q (T₁ + η_s * ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ))) := by
    rw [← sum_product']
    symm
    refine sum_bij (fun p _ => cons_low p) ?_ ?_ ?_ ?_
    · rintro ⟨u₀, w⟩ hp
      obtain ⟨hu₀, hw⟩ := mem_product.mp hp
      refine Fintype.mem_piFinset.mpr fun j => ?_
      dsimp only [cons_low]
      by_cases hj0 : (j : ℕ) = 0
      · rw [dite_eq_left_of_eq_true (eq_true hj0)]
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rwa [hj_eq]
      · rw [dite_eq_right_of_eq_false (eq_false hj0)]
        have hw_i := Fintype.mem_piFinset.mp hw ⟨(j : ℕ) - 1, by omega⟩
        dsimp only [lo_t, hi_t] at hw_i
        have hj_eq : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (h_low h)) = j :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))
        rwa [hj_eq] at hw_i
    · rintro ⟨u₁, w₁⟩ _ ⟨u₂, w₂⟩ _ heq
      have hu : u₁ = u₂ := by
        have h0 := congrFun heq ⟨0, by omega⟩
        simpa [cons_low] using h0
      have hw : w₁ = w₂ := funext fun i => by
        have hi_eq := congrFun heq ⟨i.1 + 1, by omega⟩
        simpa [cons_low] using hi_eq
      exact Prod.ext hu hw
    · intro x hx
      let u₀ := x ⟨0, by omega⟩
      let w : Fin H → ℕ := fun i => x ⟨i.1 + 1, by omega⟩
      have hu₀ : u₀ ∈ I₀ := Fintype.mem_piFinset.mp hx ⟨0, by omega⟩
      have hw : w ∈ B_tail := Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp hx ⟨i.1 + 1, by omega⟩
      refine ⟨(u₀, w), mem_product.mpr ⟨hu₀, hw⟩, funext fun j => ?_⟩
      dsimp only [cons_low, u₀, w]
      by_cases hj0 : (j : ℕ) = 0
      · rw [dite_eq_left_of_eq_true (eq_true hj0)]
        congr 1; exact Fin.ext hj0.symm
      · rw [dite_eq_right_of_eq_false (eq_false hj0)]
        exact congrArg x (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)))
    · rintro ⟨u₀, w⟩ _
      have hval : valD b (cons_low (u₀, w)) = u₀ + b * valD b w := by
        unfold valD
        let e : Fin (H + 1) ≃ Fin (h_low h) := finCongr hH_succ
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        have h0 : cons_low (u₀, w) (e 0) * b ^ ((e 0 : Fin (h_low h)) : ℕ) = u₀ := by
          dsimp only [e, cons_low]
          simp
        rw [h0, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        have hi_val : ((e i.succ : Fin (h_low h)) : ℕ) = i.1 + 1 := rfl
        have hi_cons : cons_low (u₀, w) (e i.succ) = w i := by
          dsimp only [cons_low]
          have hne0 : ((e i.succ : Fin (h_low h)) : ℕ) ≠ 0 := by
            rw [hi_val]
            exact Nat.succ_ne_zero i.1
          rw [dite_eq_right_of_eq_false (eq_false hne0)]
          apply congrArg w
          exact Fin.ext (by simp [hi_val])
        rw [hi_cons, hi_val, pow_succ']
        ring
      dsimp only
      rw [hval]
      push_cast
      ring_nf
  have hBlow_card : (B_low.card : ℝ) = (I₀.card : ℝ) * (B_tail.card : ℝ) := by
    have hbij_card : B_low.card = (I₀ ×ˢ B_tail).card := by
      dsimp only [B_low, I₀, B_tail]
      rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
      let e : Fin (H + 1) ≃ Fin (h_low h) := finCongr hH_succ
      rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
      congr 1
    rw [hbij_card, card_product, Nat.cast_mul]
  rw [hBlow_split, hBlow_card, mul_inv_rev, mul_comm (B_tail.card : ℝ)⁻¹, mul_assoc, mul_sum]
  refine (abs_mul _ _).trans_le ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  let B_T1 : ℝ := if T₁ = 0 then 60 * (PCFourier.logs X) ^ 3 else 16 * S_sing T₁
  let B_out : ℝ := if T₁ = 0 then 63 * (PCFourier.logs X) ^ 3 else 65 / 4 * S_sing T₁
  have hrow : ∀ u₀ ∈ I₀,
      |(B_tail.card : ℝ)⁻¹ *
        ∑ w ∈ B_tail,
          LambdaQZ Q ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
            LambdaQZ Q (T₁ + η_s * ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)))| ≤
      ((rad_divs b).card : ℝ) ^ 2 * B_out := by
    intro u₀ _
    have hdiff := htail h lo_t hi_t η_s (X_hi + (u₀ : ℤ)) T₁ (X_hi + (u₀ : ℤ))
      hh0 hη (Int.ModEq.refl _) hvalid
    let Main_u0 : ℝ :=
      ∑ u ∈ rad_divs b, ∑ v ∈ rad_divs b,
        c_rad u (X_hi + (u₀ : ℤ)) * c_rad v (T₁ + η_s * (X_hi + (u₀ : ℤ))) *
          ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
            ramR r T₁ / ((r.totient : ℝ) ^ 2)
    have hMain_abs : |Main_u0| ≤ ((rad_divs b).card : ℝ) ^ 2 * B_T1 := by
      dsimp only [Main_u0]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hu_m : ∀ u ∈ rad_divs b,
          |∑ v ∈ rad_divs b, c_rad u (X_hi + (u₀ : ℤ)) * c_rad v (T₁ + η_s * (X_hi + (u₀ : ℤ))) *
            ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
              ramR r T₁ / ((r.totient : ℝ) ^ 2)| ≤
          ((rad_divs b).card : ℝ) * B_T1 := by
        intro u hu
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hv_m : ∀ v ∈ rad_divs b,
            |c_rad u (X_hi + (u₀ : ℤ)) * c_rad v (T₁ + η_s * (X_hi + (u₀ : ℤ))) *
              ∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
                ramR r T₁ / ((r.totient : ℝ) ^ 2)| ≤ B_T1 := by
          intro v hv
          rw [abs_mul, abs_mul]
          have hcu := c_rad_abs_le_one (mem_filter.mp hu).2 (X_hi + (u₀ : ℤ))
          have hcv := c_rad_abs_le_one (mem_filter.mp hv).2 (T₁ + η_s * (X_hi + (u₀ : ℤ)))
          have hcc : |c_rad u (X_hi + (u₀ : ℤ))| * |c_rad v (T₁ + η_s * (X_hi + (u₀ : ℤ)))| ≤ 1 :=
            (mul_le_mul hcu hcv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hr_abs :
              |∑ r ∈ (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b),
                ramR r T₁ / ((r.totient : ℝ) ^ 2)| ≤ B_T1 := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            have hsub : (Icc 1 (min (Q / u) (Q / v))).filter (fun r => Squarefree r ∧ r.Coprime b) ⊆
                (Icc 1 Q).filter Squarefree := by
              intro r hr
              obtain ⟨hrI, hsq, _⟩ := mem_filter.mp hr
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hrI).1,
                ((le_min_iff.mp (mem_Icc.mp hrI).2).1).trans (Nat.div_le_self Q u)⟩, hsq⟩
            have habs_div : ∀ r : ℕ, |ramR r T₁ / ((r.totient : ℝ) ^ 2)| =
                |ramR r T₁| / ((r.totient : ℝ) ^ 2) := fun r => by
              rw [abs_div]
              congr 1
              exact abs_of_nonneg (sq_nonneg _)
            simp_rw [habs_div]
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (r0_sum_abs_bound hX10 hQX T₁)
          exact (mul_le_of_le_one_left (abs_nonneg _) hcc).trans hr_abs
        calc
          ∑ v ∈ rad_divs b, _ ≤ ∑ _v ∈ rad_divs b, B_T1 := sum_le_sum hv_m
          _ = ((rad_divs b).card : ℝ) * B_T1 := by rw [sum_const, nsmul_eq_mul]
      calc
        ∑ u ∈ rad_divs b, _ ≤ ∑ _u ∈ rad_divs b, (((rad_divs b).card : ℝ) * B_T1) :=
          sum_le_sum hu_m
        _ = ((rad_divs b).card : ℝ) ^ 2 * B_T1 := by rw [sum_const, nsmul_eq_mul]; ring
    have htri :
        |(B_tail.card : ℝ)⁻¹ *
          ∑ w ∈ B_tail,
            LambdaQZ Q ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
              LambdaQZ Q (T₁ + η_s * ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)))| ≤
        |Main_u0| + ((rad_divs b).card : ℝ) ^ 2 * B_T1 *
          (C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)))) := by
      have h1 := abs_add_le
        ((B_tail.card : ℝ)⁻¹ *
          ∑ w ∈ B_tail,
            LambdaQZ Q ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
              LambdaQZ Q (T₁ + η_s * ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ))) - Main_u0)
        Main_u0
      rw [sub_add_cancel] at h1
      have hdiff' :
          |(B_tail.card : ℝ)⁻¹ *
            ∑ w ∈ B_tail,
              LambdaQZ Q ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ)) *
                LambdaQZ Q (T₁ + η_s * ((X_hi + (u₀ : ℤ)) + (b : ℤ) * (valD b w : ℤ))) - Main_u0| ≤
          ((rad_divs b).card : ℝ) ^ 2 * B_T1 *
            (C_low * Real.exp (-c_low * Real.sqrt (Real.log ((b ^ h : ℕ) : ℝ)))) := by
        simpa only [B_T1, X, Main_u0, mul_assoc] using hdiff
      linarith
    have hBT1_nn : 0 ≤ ((rad_divs b).card : ℝ) ^ 2 * B_T1 := by
      refine mul_nonneg (sq_nonneg _) ?_
      dsimp only [B_T1]
      split_ifs with hT
      · have := PCFourier.one_le_logs hX10; positivity
      · exact mul_nonneg (by norm_num) (le_trans zero_le_one (S_sing_ge_one hT))
    have h65 : ((rad_divs b).card : ℝ) ^ 2 * B_T1 * (1 + 1 / 64) ≤
        ((rad_divs b).card : ℝ) ^ 2 * B_out := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      dsimp only [B_T1, B_out]
      split_ifs with hT
      · have := PCFourier.one_le_logs hX10; nlinarith [pow_pos (by linarith : 0 < PCFourier.logs X) 3]
      · have := S_sing_ge_one hT; linarith
    calc
      _ ≤ ((rad_divs b).card : ℝ) ^ 2 * B_T1 +
          ((rad_divs b).card : ℝ) ^ 2 * B_T1 * (1 / 64) := by
          linarith [hMain_abs, mul_le_mul_of_nonneg_left hexp_small hBT1_nn]
      _ = ((rad_divs b).card : ℝ) ^ 2 * B_T1 * (1 + 1 / 64) := by ring
      _ ≤ ((rad_divs b).card : ℝ) ^ 2 * B_out := h65
  calc
    (I₀.card : ℝ)⁻¹ * |∑ u₀ ∈ I₀, _|
      ≤ (I₀.card : ℝ)⁻¹ * ∑ u₀ ∈ I₀, |(B_tail.card : ℝ)⁻¹ * _| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (I₀.card : ℝ)⁻¹ * ∑ _u₀ ∈ I₀, (((rad_divs b).card : ℝ) ^ 2 * B_out) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hrow) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((rad_divs b).card : ℝ) ^ 2 * B_out := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hI₀_pos.ne'), one_mul]

end PCSphere
end
end SphMS
