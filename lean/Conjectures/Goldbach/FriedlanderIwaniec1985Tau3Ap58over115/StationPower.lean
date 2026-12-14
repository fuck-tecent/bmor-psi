import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationHessian
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationPhase

/-!
# Point and correlation estimates over prime powers

Combining the mixed-difference estimate, the critical-point counts and the
rank bounds yields the two local estimates. The two powers of the prime in
the layer may coincide. For odd exponents one further residue-field layer
contributes through the kernel bound.
-/

noncomputable section
namespace Dwork.Tau
open Finset Station

variable {q m l p f : ℕ}

private theorem prime_layer (p : ℕ) (hf : 2 ≤ f) :
    Layer (p^f) (p^(f / 2)) (p^(f % 2)) where
  eqn := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  dvd := pow_dvd_pow _ (by omega)

private theorem final_layer [Fact p.Prime] (f : ℕ) : p^(f % 2) = 1 ∨ (p^(f % 2)).Prime := by
  rcases Nat.mod_two_eq_zero_or_one f with h | h
  · exact Or.inl (by rw [h, pow_zero])
  · exact Or.inr (by rw [h, pow_one]; exact Fact.out)

section
variable [NeZero q] [NeZero m] [NeZero l]

private theorem k_layer (h : Layer q m l) (hl : l = 1 ∨ l.Prime) (t : ZMod q)
    (ht : IsUnit t) :
    ‖K3 t‖ ≤ ((univ.filter fun x =>
        kGrad (ZMod.castHom h.dm (ZMod m) t) x = 0).card : ℝ) *
      Real.sqrt ((q : ℝ)^2 * 9) := by
  rw [K3_eq_sum]
  have hj := k_jet h t
  have hG (x : Fin 2 → (ZMod q)ˣ) (hx : red h.dm (kGrad t x) = 0) :
      ured h.dm x ∈ univ.filter (fun y => kGrad (ZMod.castHom h.dm (ZMod m) t) y = 0) :=
    mem_filter.mpr ⟨mem_univ _, (red_kGrad h.dm t x).symm.trans hx⟩
  refine (hj.norm_le _ hG 9 ?_).trans_eq (by norm_num)
  intro x _
  refine ⟨_, kHess_card hl (ht.map (ZMod.castHom h.dl (ZMod l))) (ured h.dl x), ?_⟩
  exact fun z hz => mem_filter.mpr ⟨mem_univ _, (red_kHess h.dl t x z).symm.trans hz⟩

private theorem s_layer (h : Layer q m l) (hl : l = 1 ∨ l.Prime) (k t₁ t₂ : ZMod q)
    (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂) :
    ‖S k t₁ t₂‖ ≤ ((univ.filter fun x =>
      sGrad (ZMod.castHom h.dm (ZMod m) k) (ZMod.castHom h.dm (ZMod m) t₁)
        (ZMod.castHom h.dm (ZMod m) t₂) x = 0).card : ℝ) *
      Real.sqrt ((q : ℝ)^5 * (243 * ((t₁ - t₂).val.gcd q : ℝ)^2)) := by
  rw [S_eq_sum]
  have hj := s_jet h k t₁ t₂
  have hG (x : Fin 5 → (ZMod q)ˣ) (hx : red h.dm (sGrad k t₁ t₂ x) = 0) :
      ured h.dm x ∈ univ.filter (fun y => sGrad (ZMod.castHom h.dm (ZMod m) k)
        (ZMod.castHom h.dm (ZMod m) t₁) (ZMod.castHom h.dm (ZMod m) t₂) y = 0) :=
    mem_filter.mpr ⟨mem_univ _, (red_sGrad h.dm k t₁ t₂ x).symm.trans hx⟩
  refine (hj.norm_le _ hG (243 * ((t₁ - t₂).val.gcd q)^2) ?_).trans_eq (by push_cast; rfl)
  intro x hx
  have hx' : red h.dl (sGrad k t₁ t₂ x) = 0 := by
    rw [← red_trans h.dvd h.dm, hx, red_zero]
  rw [red_sGrad] at hx'
  have hV := sHess_card hl (ht₁.map (ZMod.castHom h.dl (ZMod l)))
    (ht₂.map (ZMod.castHom h.dl (ZMod l))) hx'
  have hg := gcd_cast_le h.dl (t₁ - t₂)
  rw [map_sub] at hg
  refine ⟨_, hV.trans (Nat.mul_le_mul_left 243 (Nat.pow_le_pow_left hg 2)), ?_⟩
  exact fun z hz => mem_filter.mpr ⟨mem_univ _, (red_sHess h.dl t₁ t₂ x z).symm.trans hz⟩

end

private theorem sqrt_s_le {Q d : ℝ} (hQ : 0 ≤ Q) (hd : 0 ≤ d) :
    Real.sqrt (Q^5 * (243 * d^2)) ≤ 16 * Q^(5/2 : ℝ) * d := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hQ]
  norm_num
  calc
    _ ≤ Q^5 * (256 * d^2) := by gcongr; norm_num
    _ = _ := by ring

theorem K3_power_bound [Fact p.Prime] (hf : 2 ≤ f)
    (t : ZMod (p^f)) (ht : IsUnit t) :
    ‖K3 t‖ ≤ 300 * ((p^f : ℕ) : ℝ) := by
  have h := prime_layer p hf
  have hh := kGrad_card (p := p) (g := f / 2) (by omega) _
    (ht.map (ZMod.castHom h.dm (ZMod _)))
  refine (k_layer h (final_layer f) t ht).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh)
    (Real.sqrt_nonneg _)).trans ?_
  have hs : Real.sqrt (((p^f : ℕ) : ℝ)^2 * 9) ≤ 3 * ((p^f : ℕ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact le_of_eq (by ring)⟩
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

theorem S_power_bound [Fact p.Prime] (hf : 2 ≤ f)
    (k t₁ t₂ : ZMod (p^f)) (_hk : k ≠ 0) (h1 : IsUnit t₁) (h2 : IsUnit t₂) :
    ‖S k t₁ t₂‖ ≤ 300 * ((p^f : ℕ) : ℝ) ^ (5/2:ℝ) * (k.val.gcd (p^f) : ℝ) *
      ((t₁ - t₂).val.gcd (p^f) : ℝ) := by
  have h := prime_layer p hf
  have hh := (sGrad_card (p := p) (g := f / 2) (by omega)
    (ZMod.castHom h.dm (ZMod _) k) _ _ (h1.map (ZMod.castHom h.dm (ZMod _)))
    (h2.map (ZMod.castHom h.dm (ZMod _)))).trans (Nat.mul_le_mul_left 12 (gcd_cast_le h.dm k))
  refine (s_layer h (final_layer f) k t₁ t₂ h1 h2).trans ?_
  refine (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hh)
    (sqrt_s_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = 192 * ((p^f : ℕ) : ℝ) ^ (5/2:ℝ) * (k.val.gcd (p^f) : ℝ) *
        ((t₁ - t₂).val.gcd (p^f) : ℝ) := by ring
    _ ≤ _ := by gcongr; norm_num

end Dwork.Tau
