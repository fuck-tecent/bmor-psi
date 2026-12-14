import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriCorr
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll

/- TriRowCrude -/
section

/-! Uniform bounds for a row and the subfamily with a repeated large prime.
The elementary count of retained frequencies follows TriSquareDiag. -/
namespace Tri
open Finset Filter
open scoped Classical

private theorem mode_sum_le {x D Q U q s t : ℕ} {R : ℝ} (h : Scale x D Q U)
    (hq : q ∈ qset x Q) (hs : s ∈ sset x D) (ht : t ∈ sset x D)
    (hr : ValidR x U R) (m : ℕ) :
    ‖((R / ((q:ℝ)*s*t) : ℝ) : ℂ) *
      ∑ k ∈ modes x D Q U, Wh ((k:ℝ)*R/((q:ℝ)*s*t)) *
        Slope.e ((k:ℝ)*m/((q:ℝ)*s*t))‖ ≤ 4 * L x := by
  have hl : 0 < L x := Real.rpow_pos_of_pos h.x_pos _
  have hb := h.b_pos
  have hm := h.m_pos
  have hq0 := h.q_pos
  have hd0 := h.d_pos
  have hr0 := (half_pos hm).trans_le hr.1
  have hcard : ((modes x D Q U).card:ℝ) ≤ 2 * (L x * B x D Q U) := by
    have hn : (modes x D Q U).card ≤ 2 * ⌊L x * B x D Q U⌋₊ := by
      unfold modes Slope.freq
      rw [card_erase_of_mem (by simp), Int.card_Icc]
      omega
    exact (Nat.cast_le (α := ℝ) |>.mpr hn).trans (by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have hprod : (Q:ℝ)*D^2 ≤ (q:ℝ)*s*t := by
    have h1 := (mem_Ico.mp (mem_filter.mp hq).1).1
    have h2 := (mem_Ico.mp (mem_filter.mp hs).1).1
    have h3 := (mem_Ico.mp (mem_filter.mp ht).1).1
    rw [sq, ← mul_assoc]
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hh : R / ((q:ℝ)*s*t) ≤ M x U / ((Q:ℝ)*D^2) := by
    have hr1 := hr.2
    gcongr
  refine le_trans (mul_le_mul hh
    ((norm_sum_le _ _).trans (sum_le_sum (g := fun _ => (2:ℝ)) ?_))
    (norm_nonneg _) (by positivity)) ?_
  · intro k _
    have he (u : ℝ) : ‖Slope.e u‖ = 1 := by simp [Slope.e, Complex.norm_exp]
    rw [norm_mul, he, mul_one]
    exact Wh_norm_le _
  · rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ M x U / ((Q:ℝ)*D^2))).trans_eq ?_
    unfold B
    field_simp
    ring

theorem ring_crude :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U f t q n : ℕ} {R : ℝ} {S : Finset ℕ} {a : ℕ → ℂ},
      Scale x D Q U → t ∈ sset x D → (q,n) ∈ rowSet x Q U f t → ValidR x U R →
      S ⊆ sset x D → (∀ s ∈ S, ‖a s‖ ≤ 1) →
      ‖ringRow x q t n (n-q*f) R S a‖ ≤ (D:ℝ)*(L x)^5 := by
  filter_upwards [corr_expansion, l_big 5] with x hc hl
  intro D Q U f t q n R S a h ht hz hr hS ha
  obtain ⟨hprod, hy, -, -, -, hyc⟩ := mem_filter.mp hz
  have hq : q ∈ qset x Q := (mem_product.mp hprod).1
  have hfu : U ≤ n - q*f := hy
  have hpos := h.hu
  have he : n = n-q*f + q*f := by omega
  have ht' := (mem_filter.mp ht).2.1
  have hcard : (S.erase t).card ≤ D := by
    have hh := card_le_card (((erase_subset t S).trans hS).trans (filter_subset _ _))
    rw [Nat.card_Ico] at hh
    omega
  have hl0 : 0 < L x := by linarith
  unfold ringRow
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (L x)^5) ?_).trans ?_)
  · intro s hs0
    obtain ⟨hne,hs0⟩ := mem_erase.mp hs0
    have hs := hS hs0
    have hs' := (mem_filter.mp hs).2.1
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (ha s hs0)).trans ?_
    by_cases hn : n.Coprime (q*s)
    · let m := corrRoot x q s t n (n-q*f)
      have hm := corrRoot_spec (x := x) (Corr.q_pos h hq) hs' ht' hne he hn hyc
      have hb := hc h hr hq hs ht hne he hn hyc hm.1 hm.2
      have htot := norm_add_le_of_le hb (mode_sum_le h hq hs ht hr m)
      rw [sub_add_cancel] at htot
      refine htot.trans ?_
      have hpow : L x ^ 2 ≤ L x ^ 5 := pow_le_pow_right₀ (by linarith : 1 ≤ L x) (by decide)
      nlinarith only [hl, hpow, (Corr.error_absorb h).2]
    · simp only [corr, row, ite_eq_right hn, mul_zero, zero_mul, sum_const_zero, norm_zero]
      positivity
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem bad_card {x Q U f t p : ℕ} (hu : 0 < U) (hp : 0 < p) :
    (((rowSet x Q U f t).filter (fun z => p^2 ∣ z.2)).card:ℝ) ≤
      (Q:ℝ)*(2*U/(p:ℝ)^2) := by
  let A := (rowSet x Q U f t).filter fun z => p^2 ∣ z.2
  let T := (Ico Q (2*Q)) ×ˢ Icc 1 (2*U/(p^2))
  have hc : A.card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (z.1,z.2/(p^2))) ?_ ?_
    · intro z hz
      obtain ⟨hz,hd⟩ := mem_filter.mp hz
      obtain ⟨hq,hn⟩ := mem_product.mp (mem_filter.mp hz).1
      obtain ⟨h1,h2⟩ := mem_Ico.mp hn
      exact mem_product.mpr ⟨(mem_filter.mp hq).1, mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (hu.trans_le h1) hd) (by positivity),
          Nat.div_le_div_right h2.le⟩⟩
    · intro z hz w hw he
      have heq : z.2 / p^2 = w.2 / p^2 := congrArg Prod.snd he
      have h1 := congrArg Prod.fst he
      exact Prod.ext h1
        ((Nat.div_mul_cancel (mem_filter.mp hz).2).symm.trans
          ((congrArg (· * p^2) heq).trans (Nat.div_mul_cancel (mem_filter.mp hw).2)))
  rw [show T.card = Q * (2*U/p^2) by
    unfold T
    rw [card_product,Nat.card_Ico,Nat.card_Icc,Nat.add_sub_cancel,show 2*Q-Q=Q by omega]] at hc
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (2*U) (p^2)

private theorem bad_cost {x D Q U p : ℕ} (h : Scale x D Q U)
    (hl : 2 ≤ L x) (hp : (x:ℝ)^(0.0676:ℝ) ≤ p) :
    (Q:ℝ)*(2*U/(p:ℝ)^2)*(D*(L x)^5) ≤ (M x U * U / D) / (L x)^200 := by
  have hp0 := (Real.rpow_pos_of_pos h.x_pos _).trans_le hp
  have hd := h.d_pos
  have hm := h.m_pos
  have hl0 : 0 < L x := by linarith
  have hb := h.b_pos
  have hprice : 2 * B x D Q U * (L x)^205 ≤ (p:ℝ)^2 := by
    calc
      _ ≤ L x * (x:ℝ)^(0.133:ℝ) * (L x)^205 := by
        have hu := h.b_upper
        gcongr
      _ ≤ ((x:ℝ)^(0.0676:ℝ))^2 := by
        rw [l_pow, L, ← Real.rpow_add h.x_pos, ← Real.rpow_add h.x_pos,
          ← Real.rpow_mul_natCast h.x_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le
          (show (1:ℝ) ≤ x from Nat.one_le_cast.mpr ((by decide : 1 ≤ (2:ℕ)).trans h.hx))
          (by norm_num)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hp _
  calc
    _ = (2 * B x D Q U * (L x)^205 / (p:ℝ)^2) * ((M x U * U / D) / (L x)^200) := by
      unfold B
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hprice)

theorem ring_bad :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U f t p : ℕ} {R : ℝ} {S : Finset ℕ} {a : ℕ → ℂ},
      Scale x D Q U → t ∈ sset x D → (x:ℝ)^(0.0676:ℝ) ≤ p → ValidR x U R →
      S ⊆ sset x D → (∀ s ∈ S, ‖a s‖ ≤ 1) →
      (∑ z ∈ (rowSet x Q U f t).filter (fun z => p^2 ∣ z.2),
        ‖ringRow x z.1 t z.2 (z.2-z.1*f) R S a‖) ≤ (M x U * U / D) / (L x)^200 := by
  filter_upwards [ring_crude,l_big 2] with x hc hl
  intro D Q U f t p R S a h ht hp hr hS ha
  have hp0 := Nat.cast_pos.mp ((Real.rpow_pos_of_pos h.x_pos _).trans_le hp)
  have hl0 : 0 < L x := by linarith
  refine (sum_le_sum (g := fun _ => (D:ℝ)*(L x)^5) fun z hz =>
    hc h ht (mem_filter.mp hz).1 hr hS ha).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (bad_card h.hu hp0) (by positivity)).trans
    (bad_cost h hl hp)

end Tri

end
