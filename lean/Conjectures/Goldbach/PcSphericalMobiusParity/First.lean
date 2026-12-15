import Conjectures.Goldbach.PcSphericalMobiusParity.Boxes

open Finset Real PCDist Pc4
noncomputable section
namespace SpherePC

variable {h b : ℕ} {A c : ℝ} {t : Fin h → Finset ℕ}

def Single (b h : ℕ) (C : ℝ) :=
  ∀ t : Fin h → Finset ℕ, Regular b t →
    ∑ x ∈ grid t, primeW (value b x) ≤ C * (grid t).card

theorem one_progression (hb : 100 ≤ b) (hp : 0 < h) (ha : 0 < A) (hc : 0 < c)
    (hap : AP b h A c) (ht : Regular b t) {u : ℕ} (hu : u ∈ t ⟨0,hp⟩) :
    let B := slice t ⟨0,hp⟩ u
    ∑ x ∈ B, primeW (value b x) ≤ ((b:ℝ) + A) * B.card := by
  intro B
  have hb0 : 0 < b := by omega
  by_cases huc : u.Coprime b
  · have hap' := hap t hp u 0 ht hu huc
    have hone : 1 ∈ mods (b^h) ((0:ℤ).natAbs*b) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
      rw [Nat.cast_one]
      exact one_le_rpow (Nat.one_le_cast.mpr (pow_pos hb0 _)) (by norm_num [lev])
    have h1 : |discrepancy B (value b) b 0 1| ≤
        A * (B.card:ℝ) * exp (-c * sqrt (log (↑(b^h:ℕ)))) :=
      (single_le_sum (f := fun d => |discrepancy B (value b) b 0 d|)
        (fun _ _ => abs_nonneg _) hone).trans hap'
    have he : exp (-c * sqrt (log (↑(b^h:ℕ)))) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))
    have h2 := (abs_le.mp (h1.trans (mul_le_of_le_one_right (by positivity) he))).2
    simp only [discrepancy,Nat.cast_one,one_dvd,filter_true,Nat.totient_one,div_one] at h2
    have h3 : (b:ℝ) / b.totient ≤ b :=
      div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hb0))
    change (∑ x ∈ B, prime (value b x)) ≤ _
    linarith only [h2,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) B.card)]
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro x hx
    rw [primeW]
    split
    · next hpr =>
      have he : B = (grid t).filter (fun x => x ⟨0,hp⟩ = u) := slice_eq t _ hu
      rw [he,mem_filter] at hx
      have e := (val_mod hp x (ht.lt hx.1)).trans hx.2
      have hd : value b x ∣ b := by
        by_contra hd
        apply huc
        rw [← e]
        rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]
        exact hpr.coprime_iff_not_dvd.mpr hd
      exact (Real.log_le_self (Nat.cast_nonneg _)).trans
        ((Nat.cast_le.mpr (Nat.le_of_dvd hb0 hd)).trans (le_add_of_nonneg_right ha.le))
    · positivity

theorem first_bound (hb : 100 ≤ b) (hp : 0 < h) (ha : 0 < A) (hc : 0 < c)
    (hap : AP b h A c) : Single b h (b+A) := by
  intro t ht
  let j : Fin h := ⟨0,hp⟩
  have hv : ∀ x ∈ grid t, x j ∈ t j := fun _ hx => mem.mp hx j
  have e : ((b:ℝ)+A) * (grid t).card = ∑ _x ∈ grid t, ((b:ℝ)+A) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [e,← sum_fiberwise_of_maps_to hv (fun x => primeW (value b x)),
    ← sum_fiberwise_of_maps_to hv (fun _ => ((b:ℝ)+A))]
  refine sum_le_sum ?_
  intro u hu
  rw [← slice_eq t j hu,sum_const,nsmul_eq_mul,mul_comm]
  exact one_progression hb hp ha hc hap ht hu

end SpherePC
