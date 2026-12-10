import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Expand

/-! Block H-B, Steps 1 to 4 of Section 4, assembled: on the arc of `j/q`, the sum `G(θ)` over
the six variables is `Σ_{c, d, χ, χ'} Φ(c - d) ∫∫ F P_{c,χ}(τ₁) P'_{d,χ'}(τ₂)`, where
`P_{c,χ}(τ) = Σ_{b,m,n} w_B(b) f(m) g(n) (b m n / (Y X))^(iτ)` factors as
`(Y X)^(-iτ) B(τ) M(τ) N(τ)`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-- `b m n / (Y X)`. -/
def wfun (Yr Xr : ℝ) (b m n : ℕ) : ℝ := ((b * m * n : ℕ) : ℝ) / (Yr * Xr)

/-- The Dirichlet polynomial of one side. -/
def P3 (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) (Yr Xr τ : ℝ) : ℂ :=
  ∑ b ∈ S, ∑ m ∈ I₁, ∑ n ∈ I₂, wB b * f m * g n *
    ((wfun Yr Xr b m n : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ))

lemma P3_eq_prod (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) (Yr Xr τ : ℝ) :
    P3 S I₁ I₂ wB f g Yr Xr τ = ∑ p ∈ S ×ˢ (I₁ ×ˢ I₂), (wB p.1 * f p.2.1 * g p.2.2) *
      ((wfun Yr Xr p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  unfold P3
  simp only [Finset.sum_product]

lemma P3_factor (S I₁ I₂ : Finset ℕ) (hS : ∀ b ∈ S, 0 < b) (h₁ : ∀ m ∈ I₁, 0 < m)
    (h₂ : ∀ n ∈ I₂, 0 < n) (wB f g : ℕ → ℂ) {Yr Xr : ℝ} (hY : 0 < Yr) (hX : 0 < Xr) (τ : ℝ) :
    P3 S I₁ I₂ wB f g Yr Xr τ = (((1 / (Yr * Xr)) : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) *
      ((∑ b ∈ S, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))) *
        ((∑ m ∈ I₁, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
          (∑ n ∈ I₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))))) := by
  unfold P3
  rw [Finset.sum_mul_sum (s := I₁) (t := I₂), Finset.sum_mul_sum (s := S) (t := I₁), Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hS b hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h₁ m hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h₂ n hn
  have hw : wfun Yr Xr b m n = ((b : ℝ) * m * n) * (1 / (Yr * Xr)) := by
    unfold wfun; push_cast; ring
  rw [hw, cpowI_mul (by positivity) (by positivity), cpowI_mul (by positivity) hn0,
    cpowI_mul hb0 hm0]
  push_cast
  ring

lemma norm_P3 (S I₁ I₂ : Finset ℕ) (hS : ∀ b ∈ S, 0 < b) (h₁ : ∀ m ∈ I₁, 0 < m)
    (h₂ : ∀ n ∈ I₂, 0 < n) (wB f g : ℕ → ℂ) {Yr Xr : ℝ} (hY : 0 < Yr) (hX : 0 < Xr) (τ : ℝ) :
    ‖P3 S I₁ I₂ wB f g Yr Xr τ‖ =
      ‖∑ b ∈ S, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ *
        ‖(∑ m ∈ I₁, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
          (∑ n ∈ I₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ)))‖ := by
  rw [P3_factor S I₁ I₂ hS h₁ h₂ wB f g hY hX τ, norm_mul, norm_mul,
    norm_cpowI (by positivity), one_mul]

lemma continuous_P3 (S I₁ I₂ : Finset ℕ) (hS : ∀ b ∈ S, 0 < b) (h₁ : ∀ m ∈ I₁, 0 < m)
    (h₂ : ∀ n ∈ I₂, 0 < n) (wB f g : ℕ → ℂ) {Yr Xr : ℝ} (hY : 0 < Yr) (hX : 0 < Xr) :
    Continuous (P3 S I₁ I₂ wB f g Yr Xr) := by
  unfold P3
  refine continuous_finsetSum _ fun b hb => continuous_finsetSum _ fun m hm =>
    continuous_finsetSum _ fun n hn => continuous_const.mul (continuous_cpowI ?_)
  unfold wfun
  have := hS b hb; have := h₁ m hm; have := h₂ n hn
  have : (0 : ℝ) < ((b * m * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  positivity

lemma norm_P3_le (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) {Yr Xr : ℝ} (hY : 0 < Yr) (hX : 0 < Xr)
    (hS : ∀ b ∈ S, 0 < b) (h₁ : ∀ m ∈ I₁, 0 < m) (h₂ : ∀ n ∈ I₂, 0 < n) (τ : ℝ) :
    ‖P3 S I₁ I₂ wB f g Yr Xr τ‖ ≤ ∑ b ∈ S, ∑ m ∈ I₁, ∑ n ∈ I₂, ‖wB b * f m * g n‖ := by
  unfold P3
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun b hb => ?_)
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun m hm => ?_)
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_cpowI, mul_one]
  unfold wfun
  have := hS b hb; have := h₁ m hm; have := h₂ n hn
  have : (0 : ℝ) < ((b * m * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  positivity

/-! ## The weights of the two sides -/

section Sides

variable (Q : ℕ) (η : ℝ → ℝ) (h α β : ℕ → ℂ) (Y : ℕ) (θ : ℝ)
  (A : ZMod Q → ℕ → DirichletCharacter ℂ Q → ℂ)

def wBx (χ : DirichletCharacter ℂ Q) (b : ℕ) : ℂ :=
  ((η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * star (h b) * ee (-(θ * b)) * χ (b : ZMod Q)

def fx (χ : DirichletCharacter ℂ Q) (m : ℕ) : ℂ := α m * χ (m : ZMod Q)

def gx (c : ZMod Q) (χ : DirichletCharacter ℂ Q) (n : ℕ) : ℂ := β n * A c n χ

def wBy (χ : DirichletCharacter ℂ Q) (a : ℕ) : ℂ :=
  ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * ee (θ * a) * χ (a : ZMod Q)

def fy (χ : DirichletCharacter ℂ Q) (r : ℕ) : ℂ := star (α r) * χ (r : ZMod Q)

def gy (d : ZMod Q) (χ : DirichletCharacter ℂ Q) (s : ℕ) : ℂ := star (β s) * A d s χ

end Sides

/-- The decomposition of `G(θ)` on the arc of `j/q`. -/
theorem G_decomp (x : ℝ) {N : ℤ} (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) {Y : ℕ} (hY : 0 < Y) (θ : ℝ)
    {q : ℕ} (hq : 0 < q) (j : ℤ) (Q : ℕ) [NeZero Q] (hQ : Q = N.natAbs * q)
    (A : ZMod Q → ℕ → DirichletCharacter ℂ Q → ℂ)
    (hA : ∀ (c : ZMod Q) (n : ℕ) (u : ZMod Q), IsUnit u →
      (if u * (n : ZMod Q) = c then (1 : ℂ) else 0) = ∑ χ : DirichletCharacter ℂ Q, A c n χ * χ u)
    (hbU : ∀ b ∈ AY x N k lam Y, IsUnit (b : ZMod Q))
    (hmU : ∀ m ∈ I₁, α m ≠ 0 → IsUnit (m : ZMod Q))
    {Xr : ℝ} (hX : 0 < Xr) (F : ℝ × ℝ → ℂ) (hF : Integrable F)
    (hK : ∀ b ∈ AY x N k lam Y, ∀ m ∈ I₁, ∀ n ∈ I₂, ∀ a ∈ AY x N k lam Y, ∀ r ∈ I₁, ∀ s ∈ I₂,
      Kf ψ (Xr / N) ((θ - (j : ℝ) / q) * Y) (wfun Y Xr b m n) (wfun Y Xr a r s) =
        ∫ p : ℝ × ℝ, F p * ((wfun Y Xr b m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((wfun Y Xr a r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)))
    (hpos : (∀ b ∈ AY x N k lam Y, 0 < b) ∧ (∀ m ∈ I₁, 0 < m) ∧ (∀ n ∈ I₂, 0 < n)) :
    Gθ x N k lam η ψ h I₁ I₂ α β Y θ =
      ∑ i : ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q,
        Phi N q j ((i.1.val : ℤ) - (i.2.1.val : ℤ)) *
          ∫ p : ℝ × ℝ, F p *
            P3 (AY x N k lam Y) I₁ I₂ (wBx Q η h Y θ i.2.2.1) (fx Q α i.2.2.1)
              (gx Q β A i.1 i.2.2.1) Y Xr p.1 *
            P3 (AY x N k lam Y) I₁ I₂ (wBy Q η h Y θ i.2.2.2) (fy Q α i.2.2.2)
              (gy Q β A i.2.1 i.2.2.2) Y Xr p.2 := by
  set S := AY x N k lam Y with hSdef
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  set lamv := (θ - (j : ℝ) / q) * Y with hlamv
  -- Step 1: one tuple
  have step1 : ∀ a ∈ S, ∀ b ∈ S, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * β n * star (β s) *
        kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b =
      ∑ i : ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q,
        Phi N q j ((i.1.val : ℤ) - (i.2.1.val : ℤ)) *
          ((wBx Q η h Y θ i.2.2.1 b * fx Q α i.2.2.1 m * gx Q β A i.1 i.2.2.1 n) *
            (wBy Q η h Y θ i.2.2.2 a * fy Q α i.2.2.2 r * gy Q β A i.2.1 i.2.2.2 s) *
            Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)) := by
    intro a ha b hb m hm r hr n hn s hs
    by_cases hαm : α m = 0
    · simp [hαm, fx]
    by_cases hαr : α r = 0
    · simp [hαr, fy]
    have hw : (Xr / N) * (wfun Y Xr b m n - wfun Y Xr a r s) =
        (((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) := by
      unfold wfun
      push_cast
      field_simp
    rw [ker_split hN ψ θ (q := q) j (Xr / N) _ _ _ a b hw hYr]
    have ht : (b : ℤ) * m * n - (a : ℤ) * r * s = ((b * m * n : ℕ) : ℤ) - ((a * r * s : ℕ) : ℤ) := by
      push_cast; ring
    rw [ht, Phi_decomp hN hq j Q hQ]
    have hub : IsUnit ((b : ZMod Q) * (m : ZMod Q)) := (hbU b hb).mul (hmU m hm hαm)
    have hua : IsUnit ((a : ZMod Q) * (r : ZMod Q)) := (hbU a ha).mul (hmU r hr hαr)
    have hIx : ∀ c : ZMod Q, (if ((b * m * n : ℕ) : ZMod Q) = c then (1 : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ Q, A c n χ * (χ (b : ZMod Q) * χ (m : ZMod Q)) := by
      intro c
      have := hA c n _ hub
      push_cast
      rw [this]
      refine sum_congr rfl fun χ _ => ?_
      rw [map_mul]
    have hIy : ∀ d : ZMod Q, (if ((a * r * s : ℕ) : ZMod Q) = d then (1 : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ Q, A d s χ * (χ (a : ZMod Q) * χ (r : ZMod Q)) := by
      intro d
      have := hA d s _ hua
      push_cast
      rw [this]
      refine sum_congr rfl fun χ _ => ?_
      rw [map_mul]
    simp_rw [hIx, hIy]
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun χ _ => sum_congr rfl fun χ' _ => ?_
    simp only [wBx, fx, gx, wBy, fy, gy]
    push_cast
    ring
  -- Step 2: sum over the tuples
  have step2 : Gθ x N k lam η ψ h I₁ I₂ α β Y θ =
      ∑ i : ZMod Q × ZMod Q × DirichletCharacter ℂ Q × DirichletCharacter ℂ Q,
        ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          Phi N q j ((i.1.val : ℤ) - (i.2.1.val : ℤ)) *
            ((wBx Q η h Y θ i.2.2.1 b * fx Q α i.2.2.1 m * gx Q β A i.1 i.2.2.1 n) *
              (wBy Q η h Y θ i.2.2.2 a * fy Q α i.2.2.2 r * gy Q β A i.2.1 i.2.2.2 s) *
              Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)) := by
    rw [← sum6_pull]
    unfold Gθ
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun m hm =>
      sum_congr rfl fun r hr => sum_congr rfl fun n hn => sum_congr rfl fun s hs => ?_
    exact step1 a ha b hb m hm r hr n hn s hs
  rw [step2]
  refine sum_congr rfl fun i _ => ?_
  rw [reorder6]
  simp only [← Finset.mul_sum]
  congr 1
  simp only [P3_eq_prod]
  rw [← bilinear_integral (S ×ˢ (I₁ ×ˢ I₂)) (S ×ˢ (I₁ ×ˢ I₂))
    (fun p => wBx Q η h Y θ i.2.2.1 p.1 * fx Q α i.2.2.1 p.2.1 * gx Q β A i.1 i.2.2.1 p.2.2)
    (fun p => wBy Q η h Y θ i.2.2.2 p.1 * fy Q α i.2.2.2 p.2.1 * gy Q β A i.2.1 i.2.2.2 p.2.2)
    (fun p => wfun Y Xr p.1 p.2.1 p.2.2) (fun p => wfun Y Xr p.1 p.2.1 p.2.2) ?_ ?_ F hF]
  · refine sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => ?_
    simp only [mem_product] at hp hp'
    rw [hK p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 p'.1 hp'.1 p'.2.1 hp'.2.1 p'.2.2 hp'.2.2]
  all_goals
    intro p hp
    simp only [mem_product] at hp
    have h1 := hpos.1 _ hp.1
    have h2 := hpos.2.1 _ hp.2.1
    have h3 := hpos.2.2 _ hp.2.2
    unfold wfun
    have : (0 : ℝ) < ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    positivity

end KcShiftTII.HB
