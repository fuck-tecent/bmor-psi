import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEntry
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriSquareDiag

/- TriCross -/
section

/-! Sum the individual Poisson errors before invoking the two bounds
for the zero frequency and the remaining frequencies. The elementary
count of signed frequencies follows Goldbach-Proofs, Slope.CellFinish
(Apache-2.0). -/

open Finset Filter
noncomputable section
namespace Tri

variable {x D Q U E p t j s s' : ℕ}

private theorem count_pairs (h : Scale x D Q U) {A : Finset (ℤ × ℤ)}
    (ha : fiberOK x D Q U s s' A) :
    (A.card:ℝ) ≤ (2*(x:ℝ))^2 := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x from le_trans (by decide) h.hx)
  have hl : 0 < L x := Real.rpow_pos_of_pos h.x_pos _
  have hbound : L x * B x D Q U ≤ x := by
    apply (mul_le_mul_of_nonneg_left h.b_upper hl.le).trans
    rw [L, ← Real.rpow_add h.x_pos]
    exact Real.rpow_le_self_of_one_le hx (by norm_num)
  have hfreq (J : ℕ) : (Slope.freq J).card ≤ 2*J := by
    unfold Slope.freq
    rw [card_erase_of_mem (by simp),Int.card_Icc]
    omega
  have hm : ((modes x D Q U).card:ℝ) ≤ 2*(x:ℝ) := by
    have hm' := Nat.cast_le (α := ℝ) |>.mpr (hfreq ⌊L x * B x D Q U⌋₊)
    push_cast at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left ((Nat.floor_le
      (mul_pos hl h.b_pos).le).trans hbound) (by norm_num))
  have hA : A ⊆ modes x D Q U ×ˢ modes x D Q U := by
    intro z hz
    exact mem_product.mpr ⟨(ha z hz).1,(ha z hz).2.1⟩
  refine (Nat.cast_le.mpr (card_le_card hA)).trans ?_
  rw [card_product,Nat.cast_mul, sq]
  exact mul_self_le_mul_self (by positivity) hm

private theorem tiny (h : Scale x D Q U) (hx : (16:ℝ) ≤ x) :
    4*(U:ℝ) * ((2*(x:ℝ))^2 * (x:ℝ)^(-15:ℝ)) ≤ U / (L x)^400 := by
  have hx1 : (1:ℝ) ≤ x := by linarith only [hx]
  have hxp := h.x_pos
  have hl : 0 < L x := Real.rpow_pos_of_pos hxp _
  have hb : (L x)^400 ≤ x := by
    rw [l_pow]
    exact Real.rpow_le_self_of_one_le hx1 (by norm_num)
  refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg U) (by positivity) hb)
  rw [Real.rpow_neg hxp.le, show (x:ℝ)^(15:ℝ) = (x:ℝ)^15 by simp]
  have hpow : 16 ≤ (x:ℝ)^12 := hx.trans (le_self_pow₀ hx1 (by decide))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg U)]

private theorem count_vs (s s' U p t j : ℕ) :
    (((vs U p t j).filter (fun v => (s*s').Coprime (p*v))).card:ℝ) ≤ 4*(U:ℝ) := by
  have hh := (Finset.card_filter_le (vs U p t j)
    (fun v => (s*s').Coprime (p*v))).trans (show (vs U p t j).card ≤ (Icc 1 (4*U)).card
    from Finset.card_filter_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
  exact_mod_cast hh

private theorem sum_bound {ι : Type*} {P : Finset ι} {f : ι → ℂ} {C : ℝ}
    (h : ∀ i ∈ P, ‖f i‖ ≤ C) : ‖∑ i ∈ P, f i‖ ≤ P.card * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

private theorem poisson_error :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
    Cluster x D Q U E p t j →
    ∀ {s s' : ℕ} (A : Finset (ℤ × ℤ)), fiberOK x D Q U s s' A →
    ∀ (a : ℤ → ℤ → ℂ), (∀ z ∈ A, ‖a z.1 z.2‖ ≤ 1) →
    ‖(∑ v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)),
      ∑ z ∈ A, a z.1 z.2 * (Wc ((p:ℝ)*v/U) * entry x Q E p t j v s s' z.1 z.2)) -
      ((E:ℂ)*Q) * (fiber x Q U E p t j s s' A a {0} +
        fiber x Q U E p t j s s' A a (ks x D Q U E))‖ ≤ U / (L x)^400 := by
  filter_upwards [entry_poisson, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16:ℝ))] with x hentry hx
  intro D Q U E p t j h s s' A hA a ha
  unfold fiber
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (tiny h.toScale hx)
  refine le_trans (sum_bound ?_) (mul_le_mul_of_nonneg_right (count_vs _ _ _ _ _ _) (by positivity))
  intro v hv
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine le_trans (sum_bound ?_) (mul_le_mul_of_nonneg_right (count_pairs h.toScale hA)
    (by positivity))
  intro z hz
  rw [sum_singleton, ← mul_sum, ← mul_add, mul_left_comm ((E:ℂ)*Q), ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha z hz)).trans (hentry h (mem_filter.mp hv).1)

private theorem absorb {Y P E U Q L : ℝ} (hy : 1 ≤ Y) (hp : 1 ≤ P) (he : 1 ≤ E)
    (hu : 0 ≤ U) (hq : 1 ≤ Q) (hl : 3 ≤ L) :
    U / L^400 + E*Q*(Y*P*U / L^400 + Y*P*U / L^400) ≤ Y*P*E*U*Q / L^390 := by
  have hl' : 0 < L := by linarith
  have hL : 3 ≤ L^10 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  have hb : 1 ≤ Y*P*E*Q := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hy hp) he) hq
  have hU : U ≤ Y*P*E*Q*U := le_mul_of_one_le_left hu hb
  have hU' := mul_le_mul_of_nonneg_right hL (hu.trans hU)
  calc
    _ ≤ 3*(Y*P*E*Q*U) / L^400 := by
      rw [← add_div,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hU]) (by positivity)
    _ ≤ L^10*(Y*P*E*Q*U) / L^400 := div_le_div_of_nonneg_right hU' (by positivity)
    _ = _ := by field_simp

theorem cross_sum : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
    Cluster x D Q U E p t j →
    FiberAt x D Q U E p t j {0} →
    FiberAt x D Q U E p t j (ks x D Q U E) →
    ∀ {s s' : ℕ}, s ∈ (sset x D).erase t → s' ∈ (sset x D).erase t →
    ∀ (A : Finset (ℤ × ℤ)), fiberOK x D Q U s s' A →
    ∀ (a : ℤ → ℤ → ℂ), (∀ z ∈ A, ‖a z.1 z.2‖ ≤ 1) →
    ‖∑ v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)),
      ∑ z ∈ A, a z.1 z.2 * (Wc ((p:ℝ)*v/U) * entry x Q E p t j v s s' z.1 z.2)‖ ≤
      (if s = s' then (D:ℝ) else 1) * p * E * U * Q / (L x)^390 := by
  filter_upwards [poisson_error, l_big 3] with x hx hl
  intro D Q U E p t j h h0 hk s s' hs hs' A hA a ha
  have hy : (1:ℝ) ≤ (if s = s' then (D:ℝ) else 1) := by
    split
    · exact_mod_cast h.hd
    · exact le_rfl
  have he : (1:ℝ) ≤ E := by exact_mod_cast h.he
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.hq
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.hp
  have hb := hx h A hA a ha
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hb ?_).trans
    (absorb hy hp he (Nat.cast_nonneg U) hq hl))
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  exact add_le_add (h0 hs hs' A hA a ha) (hk hs hs' A hA a ha)

end Tri
end

end

/- TriSquare -/
section

/-! Combine the two estimates for the completed sum and the zero determinant terms. -/
open Finset Filter
namespace Tri
open Sq

private theorem square_count {S : Finset ℕ} {D : ℕ} (hs : S.card ≤ D)
    {C : ℝ} (hc : 0 ≤ C) (f : ℕ → ℕ → ℂ)
    (hf : ∀ s ∈ S, ∀ s' ∈ S,
      ‖f s s'‖ ≤ 2 * (if s = s' then (D:ℝ) else 1) * C) :
    ‖∑ s ∈ S, ∑ s' ∈ S, f s s'‖ ≤ 4 * D^2 * C := by
  have hs' : (S.card:ℝ) ≤ D := by exact_mod_cast hs
  refine (norm_sum_le_of_le _ (n := fun _ => 2 * (2 * (D:ℝ)) * C) ?_).trans ?_
  · intro s h
    refine (norm_sum_le_of_le _ (hf s h)).trans ?_
    rw [← sum_mul, ← mul_sum]
    apply mul_le_mul_of_nonneg_right _ hc
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ s' ∈ S, ((if s = s' then (D:ℝ) else 0) + 1) := by
        apply sum_le_sum
        intro s' _
        split <;> simp
      _ = (D:ℝ) + S.card := by rw [sum_add_distrib]; simp [h]
      _ ≤ _ := by linarith only [hs']
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs' (by positivity :
      0 ≤ 2 * (2 * (D:ℝ)) * C)).trans_eq (by ring)

private theorem square_budget {x D Q U E p : ℕ} (hl : 32 ≤ L x) :
    4 * (D:ℝ)^2 * ((p:ℝ)*E*U*Q / L x ^ 390) ≤ alloc x D Q U E p := by
  have hl0 : 0 < L x := by linarith
  have h40 : 4 ≤ L x ^ 40 := (show 4 ≤ L x by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  unfold alloc
  rw [← mul_div_assoc, show L x ^ 390 = L x ^ 350 * L x ^ 40 by rw [← pow_add]]
  rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : 0 < L x ^ 40)]
  calc
    _ = (p*E*U*Q*(D:ℝ)^2 / L x ^ 350) * 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h40 (by positivity)

theorem square_at :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ}, Cluster x D Q U E p t j →
    FiberAt x D Q U E p t j {0} → FiberAt x D Q U E p t j (ks x D Q U E) →
    SquareAt x D Q U E p t j := by
  filter_upwards [cross_sum, l_big 32] with x hc hl
  intro D Q U E p t j h h0 hk I hI a ha
  let S := (sset x D).erase t
  have hcard : S.card ≤ D := by
    have hh : (sset x D).card ≤ (Ico D (2*D)).card := card_filter_le _ _
    rw [Nat.card_Ico] at hh
    exact card_erase_le.trans (hh.trans (by omega))
  have hl0 : 0 < L x := by linarith
  have hsq : square x Q U E p t j I a ≤ ‖(square x Q U E p t j I a:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine hsq.trans ?_
  rw [expand hI a]
  refine le_trans (square_count hcard ?_ _ ?_) (square_budget hl)
  · positivity
  intro s hs s' hs'
  let A := slices I (modes x D Q U) s ×ˢ slices I (modes x D Q U) s'
  let P := fun z : ℤ × ℤ => z.1 * s' - z.2 * s ≠ 0
  let f := fun z : ℤ × ℤ => folded x Q U E p t j a s s' z.1 z.2
  have hA : fiberOK x D Q U s s' (A.filter P) := by
    intro z hz
    obtain ⟨hm,hn⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    exact ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1, hn⟩
  have ha' : ∀ z ∈ A.filter P, ‖a s z.1 * star (a s' z.2)‖ ≤ 1 := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (ha _ (mem_filter.mp h1).2)).trans (ha _ (mem_filter.mp h2).2)
  have hoff := hc h h0 hk hs hs' _ hA (fun m n => a s m * star (a s' n)) ha'
  rw [sum_comm] at hoff
  rw [← sum_filter_add_sum_filter_not A P f]
  refine (norm_add_le _ _).trans <| le_trans (add_le_add hoff
    (diag_le (A := A.filter fun z => ¬P z) h hl hs hs' ha ?_)) ?_
  · intro z hz
    exact ⟨mem_product.mp (mem_filter.mp hz).1, not_not.mp (mem_filter.mp hz).2⟩
  · exact le_of_eq (by ring)

end Tri

end
