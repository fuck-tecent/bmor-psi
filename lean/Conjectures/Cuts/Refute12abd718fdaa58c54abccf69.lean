import Conjectures.Cuts.Refute12abd718fdaa58c54abccf69.Density
open GreenHundred Finset Filter
open scoped Topology BigOperators

namespace FourHundredBridge

theorem fourCount {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    patternDensity (fun i : Fin 4 => (i.val : ℤ)) A =
      ((univ.filter (fun p : ZMod N × ZMod N => p.1 ∈ A ∧ p.1+p.2 ∈ A ∧
        p.1+2*p.2 ∈ A ∧ p.1+3*p.2 ∈ A)).card : ℝ) / (N:ℝ)^2 := by
  classical
  let P := fun p : ZMod N × ZMod N => p.1 ∈ A ∧ p.1+p.2 ∈ A ∧
        p.1+2*p.2 ∈ A ∧ p.1+3*p.2 ∈ A
  have cnt : ∀ x d : ZMod N, (∏ i : Fin 4, ind A (x + ((i.val : ℤ) : ZMod N) * d)) =
      if P (x,d) then 1 else 0 := by
    intro x d
    simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Int.cast_natCast,
      Finset.univ_eq_empty, prod_empty, mul_one, Nat.cast_zero, zero_mul, add_zero,
      Nat.cast_succ, ind, P]
    norm_num
    split_ifs <;> simp_all
  unfold patternDensity
  rw [expect_comm]
  simp_rw [cnt]
  rw [← Finset.expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, ZMod.card, Nat.cast_mul, ← pow_two]
  simp only [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, P]

theorem freq {n : ℕ} (A : Finset (Cyclic n)) (r : Cyclic n) :
    ‖coefficient A r‖ = ‖∑ x ∈ A, ZMod.stdAddChar (r*x)‖ / ((n+1 : ℕ) : ℝ) := by
  change ‖𝔼 x : Cyclic n, (ind A x : ℂ) * ZMod.stdAddChar (x*r)‖ = _
  rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  have e : Fintype.card (Cyclic n) = n+1 := ZMod.card _
  rw [e]
  simp only [ind, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [mul_comm r]

end FourHundredBridge

theorem Conjectures.Cuts.Refute12abd718fdaa58c54abccf69 : ¬ (by
  classical
  exact
    let C : ℝ := 100
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ [NeZero N] (A : Finset (ZMod N)), α*N ≤ (A.card : ℝ) → (∀ r : ZMod N, r ≠ 0 → ‖∑ x ∈ A, ZMod.stdAddChar (r*x)‖ ≤ η*N) → c * α^C * (N : ℝ)^2 ≤ ((Finset.univ.filter (fun p : ZMod N × ZMod N => p.1 ∈ A ∧ p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A ∧ p.1+3*p.2 ∈ A)).card : ℝ)) := by
  intro h
  obtain ⟨c,hc,hg⟩ := h
  have ha : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α < min c 1 :=
    (show ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (gt_mem_nhds (lt_min hc zero_lt_one)))
  obtain ⟨α,⟨hα,hα'⟩,A,hcard,hu,hp⟩ := (ha.and (GreenHundred.ruzsa 101)).exists
  obtain ⟨hαc,hα1⟩ := lt_min_iff.mp hα'
  obtain ⟨η,hη,M,hm⟩ := hg α hα hα1.le
  obtain ⟨n,⟨hn,hd⟩,hf⟩ := (((eventually_ge_atTop M).and hp).and
    (hu.eventually (gt_mem_nhds (show 0 < η ^ 4 by positivity)))).exists
  have hz : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hsize : α * ((n+1 : ℕ) : ℝ) ≤ ((A n).card : ℝ) := by
    rw [hcard]
    exact Nat.le_ceil _
  have bound := hm (n+1) (by omega) (A n) hsize (by
    intro r hr
    have hx : ‖coefficient (A n) r‖^4 < η^4 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun s => ‖coefficient (A n) s‖ ^ 4)
        (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)) hf
    have hy : ‖coefficient (A n) r‖ ≤ η := by
      by_contra! hh
      exact (not_lt_of_ge (pow_le_pow_left₀ hη.le hh.le 4)) hx
    rw [FourHundredBridge.freq] at hy
    exact (div_le_iff₀ hz).mp hy)
  rw [FourHundredBridge.fourCount] at hd
  have hsmall : α ^ (101:ℝ) < c * α ^ (100:ℝ) := by
    rw [show (101:ℝ) = 1 + 100 by norm_num, Real.rpow_add hα, Real.rpow_one]
    exact mul_lt_mul_of_pos_right hαc (Real.rpow_pos_of_pos hα _)
  exact (not_lt_of_ge bound) ((div_lt_iff₀ (pow_pos hz 2)).mp (hd.trans hsmall))
