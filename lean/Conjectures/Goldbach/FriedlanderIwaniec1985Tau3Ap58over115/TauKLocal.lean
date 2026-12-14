import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRT

/-!
Local factors at primes dividing at least one frequency of a primitive
triple, following D. R. Heath-Brown, *The divisor function d₃(n) in
arithmetic progressions*, Acta Arith. 47 (1986), §§3–4.

We fix the exact three gcds. The local constant is independent of all
unit factors, including the target residue class. At higher prime powers
the cancellation follows by translation by a square-zero element.
-/

noncomputable section
open Finset

namespace Dwork.Tau.CRT

variable {q : ℕ} [NeZero q]

private def translate (j : ZMod q) (hj : j * j = 0) (x : (ZMod q)ˣ) : (ZMod q)ˣ :=
  let y := (x⁻¹).val
  have hy : x.val * y = 1 := by simp [y, ← Units.val_mul]
  have h : (x.val + j) * (y - j * y ^ 2) = 1 := by
    linear_combination (1 - j * y) * hy - y ^ 2 * hj
  ⟨x.val + j, y - j * y ^ 2, h, (mul_comm _ _).trans h⟩

private def translateEquiv (j : ZMod q) (hj : j * j = 0) : Equiv.Perm (ZMod q)ˣ where
  toFun := translate j hj
  invFun := translate (-j) (by rwa [neg_mul_neg])
  left_inv x := by
    apply Units.ext
    change x.val + j + -j = _
    simp
  right_inv x := by
    apply Units.ext
    change x.val + -j + j = _
    simp

theorem K_vanish {j r t : ZMod q} (hj : j * j = 0) (hr : r * j ≠ 0)
    (ht : t * j = 0) (s : ZMod q) : K r s t = 0 := by
  have e : K r s t = phase (r * j) * K r s t := by
    unfold K
    conv_lhs => rw [← Equiv.sum_comp (translateEquiv j hj)]
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← phase_add, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul]
    congr 1
    change r * (x.val + j) + s * y.val + t * ((y⁻¹).val *
      ((x⁻¹).val - j * (x⁻¹).val ^ 2)) = _
    linear_combination - (y⁻¹).val * (x⁻¹).val ^ 2 * ht
  have hne : 1 - phase (r * j) ≠ 0 := sub_ne_zero.mpr fun h =>
    hr (ZMod.injective_stdAddChar (h.symm.trans phase_zero.symm))
  apply (mul_eq_zero.mp _).resolve_left hne
  rw [sub_mul, one_mul, sub_eq_zero]
  exact e

private theorem phase_units {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    (∑ x : (ZMod p)ˣ, phase (r * x.val)) = (if r = 0 then (p : ℂ) else 0) - 1 := by
  have h : (∑ x : (ZMod p)ˣ, phase (r * x.val)) =
      ∑ x ∈ (univ : Finset (ZMod p)).erase 0, phase (r * x) := by
    apply sum_bij (fun x _ => x.val)
    · intro x _
      exact mem_erase.mpr ⟨x.ne_zero, mem_univ _⟩
    · exact fun _ _ _ _ he => Units.ext he
    · intro x hx
      exact ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩
    · intros; rfl
  rw [h, sum_erase_eq_sub (mem_univ _), phase_orthog, mul_zero, phase_zero]

/-- A fixed primitive triple of gcds. The variable arguments run
independently over the three prescribed gcd conditions. -/
def Factor (q : ℕ) [NeZero q] (g₁ g₂ g₃ : ℕ) : Prop :=
  ∃ (V M : ℕ) (_ : NeZero M) (B : ℂ), V * M = q ∧ V.Coprime M ∧
    g₁ ∣ V ∧ g₂ ∣ V ∧ g₃ ∣ V ∧ ‖B‖ * V ≤ (g₁ : ℝ) * g₂ * g₃ ∧
    ∀ a b c : ZMod q, IsUnit a → IsUnit b → IsUnit c →
      ∃ z : ZMod M, IsUnit z ∧
      ∀ r s t : ℕ, (g₁ * r).gcd q = g₁ → (g₂ * s).gcd q = g₂ → (g₃ * t).gcd q = g₃ →
        K (a * (↑(g₁ * r) : ZMod q)) (b * (↑(g₂ * s) : ZMod q))
          (c * (↑(g₃ * t) : ZMod q)) = B * K3 (z * (↑(r * s * t) : ZMod M))

theorem Factor.swap {g₁ g₂ g₃ : ℕ} (h : Factor q g₁ g₂ g₃) : Factor q g₂ g₁ g₃ := by
  obtain ⟨V,M,hM,B,hq,hV,h₁,h₂,h₃,hB,h⟩ := h
  refine ⟨V,M,hM,B,hq,hV,h₂,h₁,h₃,?_,?_⟩
  · rwa [mul_comm (g₂ : ℝ)]
  intro a b c ha hb hc
  obtain ⟨z,hz,he⟩ := h b a c hb ha hc
  refine ⟨z,hz,?_⟩
  intro r s t hr hs ht
  rw [K_swap, he s r t hs hr ht, mul_comm s r]

theorem Factor.last {g₁ g₂ g₃ : ℕ} (h : Factor q g₁ g₂ g₃) : Factor q g₁ g₃ g₂ := by
  obtain ⟨V,M,hM,B,hq,hV,h₁,h₂,h₃,hB,h⟩ := h
  refine ⟨V,M,hM,B,hq,hV,h₁,h₃,h₂,?_,?_⟩
  · rwa [mul_right_comm (g₁ : ℝ)]
  intro a b c ha hb hc
  obtain ⟨z,hz,he⟩ := h a c b ha hc hb
  refine ⟨z,hz,?_⟩
  intro r s t hr hs ht
  rw [K_swap_last, he r t s hr ht hs, mul_right_comm r]

theorem Factor.unit (q : ℕ) [NeZero q] : Factor q 1 1 1 := by
  refine ⟨1,q,inferInstance,1,one_mul q,Nat.coprime_one_left _,dvd_rfl,dvd_rfl,dvd_rfl,
    by simp,?_⟩
  intro a b c ha hb hc
  refine ⟨a * b * c,(ha.mul hb).mul hc,?_⟩
  intro r s t hr hs _
  have hu : IsUnit (↑(1 * r) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hr
  have hv : IsUnit (↑(1 * s) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hs
  rw [K_eq_K3 (ha.mul hu) (hb.mul hv), one_mul (K3 _)]
  congr 1
  push_cast
  ring

private theorem K3_mod_one (z : ZMod 1) : K3 z = 1 := by
  have hs : ∀ w : ZMod 1, phase w = 1 := fun w => (congrArg phase (Subsingleton.elim w 0)).trans phase_zero
  simp [K3, K, hs]

private theorem phase_units_fixed {p g : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : IsUnit a) {r : ℕ} (hr : (g * r).gcd p = g) :
    (∑ x : (ZMod p)ˣ, phase (a * (↑(g * r) : ZMod p) * x.val)) =
      (if g = p then (p : ℂ) else 0) - 1 := by
  have he : a * (↑(g * r) : ZMod p) = 0 ↔ g = p := by
    rw [mul_eq_zero, or_iff_right ha.ne_zero, ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => hr.symm.trans (Nat.gcd_eq_right h),
      fun h => h ▸ (dvd_mul_right g r)⟩
  simp only [phase_units, he]

private theorem factor_prime_bad {p g : ℕ} [hp : Fact p.Prime] (hg : g ∣ p) :
    Factor p 1 g p := by
  let B := -((if g = p then (p : ℂ) else 0) - 1)
  refine ⟨p,1,inferInstance,B,mul_one _,Nat.coprime_one_right _,one_dvd _,hg,dvd_rfl,?_,?_⟩
  · rw [Nat.cast_one, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases (Nat.dvd_prime hp.out).mp hg with rfl | he
    · simp [B,hp.out.ne_one.symm]
    · subst g
      have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
      rw [show B = -((p : ℂ) - 1) by simp [B], norm_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
  intro a b c ha hb _
  refine ⟨1,isUnit_one,?_⟩
  intro r s t hr hs _
  have ht : c * (↑(p * t) : ZMod p) = 0 := by simp
  rw [ht, K_zero_last, phase_units_fixed ha hr, phase_units_fixed hb hs, K3_mod_one]
  simp [B,hp.out.ne_one.symm]

private theorem prime_dvd_factor {p f g : ℕ} (hp : p.Prime)
    (hg : g ∣ p ^ f) (hne : g ≠ 1) : p ∣ g := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hg
  exact dvd_pow_self _ (by intro h; simp [h] at hne)

private theorem factor_power_bad {p f g i : ℕ} [hp : Fact p.Prime] (hf : 0 < f)
    (hg : g ∣ p ^ f) (hi : i ∣ p ^ f) (hne : i ≠ 1) : Factor (p ^ f) 1 g i := by
  have hpi := prime_dvd_factor hp.out hi hne
  rcases eq_or_lt_of_le (show 1 ≤ f from hf) with he | hf
  · rw [← he, pow_one] at hg hi
    have h := ((Nat.dvd_prime hp.out).mp hi).resolve_left hne
    rw [h]
    simpa only [← he, pow_one] using factor_prime_bad hg
  refine ⟨p ^ f,1,inferInstance,0,mul_one _,Nat.coprime_one_right _,one_dvd _,hg,hi,
    by simp; positivity,?_⟩
  intro a b c ha _ _
  refine ⟨1,isUnit_one,?_⟩
  intro r s t hr _ _
  let j := p ^ (f - 1)
  have hu := ha.mul ((ZMod.isUnit_iff_coprime (1 * r) (p ^ f)).mpr hr)
  have hj : (j : ZMod (p ^ f)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos _)
      (pow_lt_pow_right₀ hp.out.one_lt (by omega))
  have hj' : (j : ZMod (p ^ f)) * (j : ZMod (p ^ f)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    dsimp [j]
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  have hct : c * (↑(i * t) : ZMod (p ^ f)) * (j : ZMod (p ^ f)) = 0 := by
    rw [mul_assoc, ← Nat.cast_mul]
    have hd : p ^ f ∣ i * t * j := by
      rw [show p ^ f = p * j from by dsimp [j]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      exact mul_dvd_mul (dvd_mul_of_dvd_left hpi t) dvd_rfl
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero]
  have hx : a * (↑(1 * r) : ZMod (p ^ f)) * (j : ZMod (p ^ f)) ≠ 0 := by
    intro h
    apply hj
    apply hu.mul_left_cancel
    rw [h, mul_zero]
  rw [K_vanish hj' hx hct, zero_mul]

theorem factor_power {p f g₁ g₂ g₃ : ℕ} [hp : Fact p.Prime] (hf : 0 < f)
    (h₁ : g₁ ∣ p ^ f) (h₂ : g₂ ∣ p ^ f) (h₃ : g₃ ∣ p ^ f)
    (h : g₁.gcd (g₂.gcd g₃) = 1) : Factor (p ^ f) g₁ g₂ g₃ := by
  by_cases e₁ : g₁ = 1
  · subst g₁
    by_cases e₃ : g₃ = 1
    · subst g₃
      by_cases e₂ : g₂ = 1
      · rw [e₂]
        exact Factor.unit _
      · exact (factor_power_bad hf h₃ h₂ e₂).last
    · exact factor_power_bad hf h₂ h₃ e₃
  by_cases e₂ : g₂ = 1
  · subst g₂
    exact (factor_power_bad hf h₃ h₁ e₁).last.swap
  by_cases e₃ : g₃ = 1
  · subst g₃
    exact (factor_power_bad hf h₁ h₂ e₂).swap.last
  have hd := Nat.dvd_gcd (prime_dvd_factor hp.out h₁ e₁)
    (Nat.dvd_gcd (prime_dvd_factor hp.out h₂ e₂) (prime_dvd_factor hp.out h₃ e₃))
  rw [h] at hd
  exact (hp.out.not_dvd_one hd).elim

end Dwork.Tau.CRT
