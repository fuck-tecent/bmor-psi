import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P057
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P059
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P056
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P045

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Inst.
Source SHA256 d536e486cca61d1aad58047cbc5bd4595b7a679a9424c4a7dd3291f6c08bf815; Git blob 5e3fc898fac09d7ac8ab4def3cbf5e42fc3eb8f3.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# The Type I moduli as one generic family

The moduli of `T₁` (`h = d`, `κ = ν(d)`, `ω(v) = log v - log d`) and of `T₂`
(`h = d ℓ`, `κ = -μ(d) Λ(ℓ) R_z(d ℓ)`, `ω = 1`) form one family indexed by
`Icc 1 U ⊕ (Icc 1 U × Icc 1 U)`.  Then `Φ(v) = Σ_i κ_i 1_(h_i ∣ v) ω_i(v) R_z(v / h_i)` and
`Σ_i κ_i ω_i(v) / φ(h_i) = B(v)`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- The index set. -/
noncomputable def I12 (U : ℝ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (Icc 1 (Nat.floor U)).disjSum (Icc 1 (Nat.floor U) ×ˢ Icc 1 (Nat.floor U))

def hS : ℕ ⊕ (ℕ × ℕ) → ℕ := Sum.elim (fun d => d) (fun p => p.1 * p.2)

noncomputable def κS (z : ℝ) : ℕ ⊕ (ℕ × ℕ) → ℝ :=
  Sum.elim (fun d => nuz z d) (fun p => -((ArithmeticFunction.moebius p.1 : ℝ) *
    ArithmeticFunction.vonMangoldt p.2 * Rz z (p.1 * p.2)))

noncomputable def ωS : ℕ ⊕ (ℕ × ℕ) → ℕ → ℝ :=
  Sum.elim (fun d n => Real.log (n : ℝ) - Real.log (d : ℝ)) (fun _ _ => 1)

theorem Phi_eq (z U : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Phi z U U n = ∑ i ∈ I12 U, κS z i *
      (if hS i ∣ n then ωS i n * Rz z (n / hS i) else 0) := by
  unfold Phi I12
  rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    by_cases hdn : d ∣ n
    · have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
        rw [Nat.cast_div hdn (by exact_mod_cast hd0), Real.log_div (by exact_mod_cast hn)
          (by exact_mod_cast hd0)]
      simp only [hS, κS, ωS, Sum.elim_inl, hdn, ite_true]
      rw [hlog]
      ring
    · simp [hS, κS, ωS, hdn]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases hdn : d * ℓ ∣ n
    · simp [hS, κS, ωS, hdn]
      try ring
    · simp [hS, κS, ωS, hdn]

theorem Bp_eq (z U : ℝ) (n : ℕ) :
    ∑ i ∈ I12 U, κS z i * ωS i n / ((hS i).totient : ℝ) = Bp z U n := by
  unfold Bp I12
  rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    simp only [hS, κS, ωS, Sum.elim_inl]
    ring
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    simp only [hS, κS, ωS, Sum.elim_inr]
    ring

theorem hS_ne_zero (U : ℝ) : ∀ i ∈ I12 U, hS i ≠ 0 := by
  intro i hi
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inl]
    omega
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]
    exact Nat.mul_ne_zero (by omega) (by omega)

theorem κS_rough (z U : ℝ) : ∀ i ∈ I12 U, κS z i ≠ 0 → Rz z (hS i) = 1 := by
  intro i _ hκ
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, hS, Sum.elim_inl, nuz] at hκ ⊢
    rcases Rz_eq_zero_or_one z d with h0 | h1
    · rw [h0, mul_zero] at hκ; exact absurd rfl hκ
    · exact h1
  · simp only [κS, hS, Sum.elim_inr] at hκ ⊢
    rcases Rz_eq_zero_or_one z (d * ℓ) with h0 | h1
    · rw [h0, mul_zero, neg_zero] at hκ; exact absurd rfl hκ
    · exact h1

end KcShiftP71.TypeI

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Decomp.
Source SHA256 7bb07df0ebc46e65bc3713367ae0dd00c90c825ffea456094e8aa074e3fedbb2; Git blob eb04c47633bd94db29ec1077d9eb6382b8312863.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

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

end
end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Marks.
Source SHA256 256a9645d7b57ed35147b124b73c7e6bef6192dc66f491841a54f239d664b8dd; Git blob b99a80168c484d59b364d4e205c71c2e8931018a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! Block H-B, the set `A` at a scale `Y` (Section 4): its elements are products of one mark
from each interval, so that `Σ_{b ∈ A ∩ [Y, 4Y]} 1/b ≤ V`, their prime factors exceed
`exp λ₁`; and the bridge to KcShiftLem43 (Lemma 4.3), whose mark sets are cut at
`exp(2 L^θ₂)` instead of `5x + |N|`: for large `x` both give the same set `A`, once the
exponent `θ₂` of KcShiftLem43 is enlarged to `(θ₂ + 1/2)/2`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## The objects of KcShiftLem43 -/

def P43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ =>
    Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

def inA43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P43 k θ₂ x lam N i)).card = 1)

def V43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ P43 k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ)

def Aset43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : Finset ℕ :=
  @Finset.filter ℕ (inA43 k θ₂ x lam N) (Classical.decPred (inA43 k θ₂ x lam N))
    (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))))

def Bg43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  (1 / (V43 k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset43 k θ₂ x lam N,
    g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)

def fam43 (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) : Prop :=
  B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧
    Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧
    (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0)

def meas43 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ₁ T₀ T : ℝ) : ℝ :=
  MeasureTheory.volume.real (Set.Icc T₀ (T₀ + T) ∩ {τ : ℝ | ρ₁ < ‖Bg43 k θ₂ x lam N g q χ τ‖})

theorem lem43_meas (θ₂ B : ℝ) (h1 : 0 < θ₂) (h2 : θ₂ < 1 / 2) (h3 : 2 ≤ B) (k : ℕ)
    (hk : 1 ≤ k) (A₂ : ℝ) (hA₂ : 0 < A₂) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ,
      fam43 k B θ₂ x lam Y g →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ n₀ : ℕ,
          (4 * Y) ^ n₀ ≤ x ^ 2 → x ^ 2 < (4 * Y) ^ (n₀ + 1) →
          ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
            meas43 k θ₂ x lam 1 g q χ ((Real.log x) ^ (-A₂)) T₀ T ≤
              x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B) := by
  obtain ⟨_, _, _, h⟩ := Conjectures.Goldbach.KcShiftLem43FewLargeFrequencies θ₂ B h1 h2 h3
  exact (h k hk).2 A₂ hA₂

/-! ## The marks -/

section Marks

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}

lemma markSet_prime (i : Fin k) (p : ℕ) (hp : p ∈ markSet x N k lam i) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma markSet_gt (i : Fin k) (p : ℕ) (hp : p ∈ markSet x N k lam i) :
    Real.exp (lam ((i : ℕ) + 1)) < p :=
  (mem_filter.mp hp).2.2.1

lemma markSet_le (i : Fin k) (p : ℕ) (hp : p ∈ markSet x N k lam i) :
    (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
  (mem_filter.mp hp).2.2.2

lemma lam_le_top (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (i : Fin k) : lam ((i : ℕ) + 1) ≤ lam k := by
  have h := KcMaj.lam_mono hpos hsep (k - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega)
    (by have := i.isLt; omega)
  rwa [show (i : ℕ) + 1 + (k - ((i : ℕ) + 1)) = k by have := i.isLt; omega] at h

lemma lam_ge_one (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (i : Fin k) : lam 1 ≤ lam ((i : ℕ) + 1) :=
  KcMaj.lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)

lemma markSet_disj (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ i j : Fin k, i ≠ j → ∀ p ∈ markSet x N k lam i, p ∉ markSet x N k lam j := by
  have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p ∈ markSet x N k lam i,
      p ∈ markSet x N k lam j → False := by
    intro i j hij p hi hj
    have hi' := markSet_le i p hi
    have hj' := markSet_gt j p hj
    have hj0 : (j : ℕ) < k := j.isLt
    have h1 := KcMaj.lam_mono hpos hsep ((j : ℕ) - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega)
      (by omega)
    rw [show (i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)) = j by omega] at h1
    have h2 := hsep j (by omega) hj0
    have h3 := KcMaj.lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by omega)
    have h4 : 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1) := by linarith
    have h5 := Real.exp_le_exp.mpr h4
    linarith
  intro i j hij p hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h p hi hj
  · exact key j i h p hj hi

lemma inA_exists (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {a : ℕ} (ha : InA x N k lam a) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSet x N k lam i) ∧ a = ∏ i, f i :=
  KcMaj.exists_of_inP (markSet x N k lam) (markSet_disj hpos hsep) ha

lemma AY_mem (Y b : ℕ) : b ∈ AY x N k lam Y ↔ (Y ≤ b ∧ b ≤ 4 * Y) ∧ InA x N k lam b := by
  simp only [AY, Finset.mem_filter, Finset.mem_Icc]

/-- The prime factors of the elements of `A` exceed `exp λ₁`. -/
lemma AY_prime_gt (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) (p : ℕ) (hp : p.Prime) (hpb : p ∣ b) :
    Real.exp (lam 1) < p := by
  obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  obtain ⟨i, _, hi⟩ := hp.prime.exists_mem_finset_dvd hpb
  have hfi := markSet_prime i (f i) (hf i)
  have hpe : p = f i := (Nat.prime_dvd_prime_iff_eq hp hfi).mp hi
  rw [hpe]
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (lam_ge_one hpos hsep i)) (markSet_gt i _ (hf i))

lemma AY_coprime (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) (Q : ℕ) (hQ0 : 0 < Q) (hQ : (Q : ℝ) < Real.exp (lam 1)) :
    Nat.Coprime b Q := by
  apply Nat.coprime_of_dvd
  intro p hp hpb hpQ
  have h1 := AY_prime_gt hpos hsep hb p hp hpb
  have h3 : p ≤ Q := Nat.le_of_dvd hQ0 hpQ
  have h4 : (p : ℝ) ≤ Q := by exact_mod_cast h3
  linarith

lemma AY_lower (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (hk : 1 ≤ k) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) : Real.exp (lam 1) < b := by
  obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  have hle : f ⟨0, hk⟩ ≤ ∏ i, f i := by
    refine Finset.single_le_prod' (fun i _ => ?_) (mem_univ _)
    exact (markSet_prime i _ (hf i)).one_lt.le
  have h1 := markSet_gt ⟨0, hk⟩ _ (hf ⟨0, hk⟩)
  have h2 : (f ⟨0, hk⟩ : ℝ) ≤ ((∏ i, f i : ℕ) : ℝ) := by exact_mod_cast hle
  simp only [Fin.val_mk, zero_add] at h1
  linarith

lemma AY_upper (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y b : ℕ}
    (hb : b ∈ AY x N k lam Y) : (b : ℝ) ≤ Real.exp (2 * lam k) ^ k := by
  obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  push_cast
  calc ∏ i, (f i : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * lam k) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
        exact le_trans (markSet_le i _ (hf i))
          (Real.exp_le_exp.mpr (by linarith [lam_le_top hpos hsep i]))
    _ = Real.exp (2 * lam k) ^ k := by simp

/-- `Σ_{b ∈ A ∩ [Y, 4Y]} 1/b ≤ V`. -/
lemma sum_recip_AY_le (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (Y : ℕ) :
    ∑ b ∈ AY x N k lam Y, (1 : ℝ) / (b : ℝ) ≤ Vmass x N k lam := by
  classical
  set S := Fintype.piFinset (markSet x N k lam) with hS
  have hsub : AY x N k lam Y ⊆ S.image (fun f : Fin k → ℕ => (∏ i, f i : ℕ)) := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
    exact mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
  calc ∑ b ∈ AY x N k lam Y, (1 : ℝ) / (b : ℝ)
      ≤ ∑ b ∈ S.image (fun f : Fin k → ℕ => (∏ i, f i : ℕ)), (1 : ℝ) / (b : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun (b : ℕ) _ _ => by positivity)
    _ ≤ ∑ f ∈ S, (1 : ℝ) / ((∏ i, f i : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun (b : ℕ) _ => by positivity)
    _ = ∑ f ∈ S, ∏ i, (1 : ℝ) / (f i : ℝ) := by
        refine sum_congr rfl fun f _ => ?_
        push_cast
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
    _ = Vmass x N k lam := by
        unfold Vmass
        rw [Finset.prod_univ_sum]

lemma card_AY_le (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (Y : ℕ) :
    ((AY x N k lam Y).card : ℝ) ≤ 4 * Y * Vmass x N k lam := by
  have h1 := sum_recip_AY_le (x := x) (N := N) hpos hsep Y
  have h2 : ((AY x N k lam Y).card : ℝ) ≤ ∑ b ∈ AY x N k lam Y, 4 * (Y : ℝ) / (b : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun b hb => ?_
    have hbY := ((AY_mem Y b).mp hb).1
    have hb0 : 0 < b := Nat.pos_of_ne_zero ((AY_mem Y b).mp hb).2.1.ne_zero
    rw [le_div_iff₀ (by exact_mod_cast hb0), one_mul]
    exact_mod_cast hbY.2
  calc ((AY x N k lam Y).card : ℝ) ≤ ∑ b ∈ AY x N k lam Y, 4 * (Y : ℝ) / (b : ℝ) := h2
    _ = 4 * Y * ∑ b ∈ AY x N k lam Y, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ ≤ 4 * Y * Vmass x N k lam := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma Vmass_pos (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) {Y : ℕ}
    (hne : (AY x N k lam Y).Nonempty) : 0 < Vmass x N k lam := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨f, hf, -⟩ := inA_exists hpos hsep ((AY_mem Y b).mp hb).2
  unfold Vmass
  refine Finset.prod_pos fun i _ => ?_
  refine Finset.sum_pos (fun ℓ hℓ => ?_) ⟨f i, hf i⟩
  have := (markSet_prime i ℓ hℓ).pos
  positivity

lemma norm_Bs_le (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (Y : ℕ) (wB : ℕ → ℂ)
    (hw : ∀ b, ‖wB b‖ ≤ 1) (τ : ℝ) :
    ‖∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      4 * Y * Vmass x N k lam := by
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (card_AY_le hpos hsep Y))
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_le_sum fun b hb => ?_
  have hb0 : 0 < b := Nat.pos_of_ne_zero ((AY_mem Y b).mp hb).2.1.ne_zero
  rw [norm_mul, norm_natCpowI hb0, mul_one]
  exact hw b

end Marks

/-! ## The bridge to KcShiftLem43 -/

lemma rpow_gap' {a b K L : ℝ} (hab : a < b) (hK : 0 < K) (hL1 : 1 ≤ L)
    (hL : K ^ (1 / (b - a)) ≤ L) : K * L ^ a ≤ L ^ b := by
  have hLpos : 0 < L := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : K ≤ L ^ (b - a) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hL hba.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hba.ne', Real.rpow_one] at this
  calc K * L ^ a ≤ L ^ (b - a) * L ^ a :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    _ = L ^ b := by rw [← Real.rpow_add hLpos]; congr 1; ring

/-- Lemma 4.3 for the set `A` of the Defs: the frequencies in a window of length `2x²` where
the sum over the multipliers exceeds `V Y L^(-A₂)` have measure at most `x^((4A₂+2k+3)/B)`. -/
theorem exc_bound (θ₂ B A₂ : ℝ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ)
    (hk : 1 ≤ k) (hA₂ : 0 < A₂) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (N : ℤ) (lam : ℕ → ℝ) (Y : ℕ),
      Family x k lam B θ₂ → (AY x N k lam Y).Nonempty →
      ∀ wB : ℕ → ℂ, (∀ b, ‖wB b‖ ≤ 1) → (∀ b, ¬ (Y ≤ b ∧ b ≤ 4 * Y) → wB b = 0) →
      ∀ s : ℝ, volume.real (excSet x s (Vmass x N k lam * Y * Real.log x ^ (-A₂))
          (fun τ => ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤
        x ^ ((4 * A₂ + 2 * (k : ℝ) + 3) / B) := by
  set θ' := (θ₂ + 1 / 2) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'1 : θ' < 1 / 2 := by rw [hθ']; linarith
  have hθθ' : θ₂ < θ' := by rw [hθ']; linarith
  obtain ⟨x₁, hx₁, hmeas⟩ := lem43_meas θ' B hθ'0 hθ'1 hB k hk A₂ hA₂
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L₀ : ℝ := max (max ((k : ℝ) ^ (1 / (θ' - θ₂))) ((2 : ℝ) ^ (1 / (1 - θ₂)))) 3 with hL₀
  refine ⟨max x₁ (Real.exp L₀), le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx N lam Y hF hne wB hw hw0 s
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁ hx1
  have hxpos : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  -- size conditions
  have hc2 : (k : ℝ) * L ^ θ₂ ≤ L ^ θ' :=
    rpow_gap' hθθ' hk0 hL1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
  have hc3 : 2 * L ^ θ₂ ≤ L := by
    have := rpow_gap' (a := θ₂) (b := 1) (K := 2) (by linarith) (by norm_num) hL1
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀)
    rwa [Real.rpow_one] at this
  have hθle : L ^ θ₂ ≤ L ^ θ' := Real.rpow_le_rpow_of_exponent_le hL1 hθθ'.le
  -- the family
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hF.1
  have hsep := hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  -- marks are equal
  have hP : ∀ i : Fin k, P43 k θ' x lam 1 i = markSet x N k lam i := by
    intro i
    ext ℓ
    simp only [P43, markSet, mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, hp, h1, h2, _⟩
      refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2⟩
      have h3 : (ℓ : ℝ) ≤ 5 * x := by
        refine le_trans h2 ?_
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 5 * x)]
        refine Real.exp_le_exp.mpr ?_
        have := lam_le_top hpos hsep i
        have h5 : Real.log x ≤ Real.log (5 * x) :=
          Real.log_le_log hxpos (by linarith)
        linarith
      have : ℓ ≤ Nat.floor (5 * x) := Nat.le_floor h3
      omega
    · rintro ⟨_, hp, h1, h2⟩
      refine ⟨⟨hp.one_lt.le, Nat.le_floor ?_⟩, hp, h1, h2, ?_⟩
      · refine le_trans h2 (Real.exp_le_exp.mpr ?_)
        have := lam_le_top hpos hsep i
        linarith
      · simp only [Int.natAbs_one, Nat.dvd_one]
        exact hp.one_lt.ne'
  have hInA : ∀ a, inA43 k θ' x lam 1 a ↔ InA x N k lam a := by
    intro a
    simp only [inA43, InA, hP]
  have hV : V43 k θ' x lam 1 = Vmass x N k lam := by
    simp only [V43, Vmass, hP]
  -- elements of A are small
  have hbig : ∀ b ∈ AY x N k lam Y, (b : ℝ) ≤ Real.exp (2 * L ^ θ') := by
    intro b hb
    refine le_trans (AY_upper hpos hsep hb) ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hsub : AY x N k lam Y ⊆ Aset43 k θ' x lam 1 := by
    intro b hb
    have hb' := (AY_mem Y b).mp hb
    simp only [Aset43, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.pos_of_ne_zero hb'.2.1.ne_zero, Nat.le_floor (hbig b hb)⟩, (hInA b).mpr hb'.2⟩
  -- the weight of KcShiftLem43
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀' := (AY_mem Y b₀).mp hb₀
  have hY0 : 0 < Y := by
    have h1 := AY_lower hpos hsep hk hb₀
    have h2 : (1 : ℝ) < b₀ := lt_of_le_of_lt (Real.one_le_exp hpos.le) h1
    have : 1 < b₀ := by exact_mod_cast h2
    omega
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY0
  have hVpos := Vmass_pos hpos hsep ⟨b₀, hb₀⟩
  set g : ℕ → ℂ := fun b => ((b : ℂ) / (Y : ℂ)) * wB b with hg
  have hfam : fam43 k B θ' x lam (Y : ℝ) g := by
    refine ⟨hF.1, le_trans hlamk hθle, hsep, ?_, ?_, ?_, ?_⟩
    · have h1 := AY_lower hpos hsep hk hb₀
      have h2 : L ^ B = Real.exp (B * Real.log L) := by
        rw [Real.rpow_def_of_pos hLpos]; ring_nf
      have h3 : L ^ B ≤ Real.exp (lam 1) := by
        rw [h2]; exact Real.exp_le_exp.mpr (by rw [hLdef]; linarith [hF.1])
      have h4 : (b₀ : ℝ) ≤ 4 * Y := by exact_mod_cast hb₀'.1.2
      linarith
    · have h1 : (Y : ℝ) ≤ b₀ := by exact_mod_cast hb₀'.1.1
      refine le_trans h1 (le_trans (hbig b₀ hb₀) (Real.exp_le_exp.mpr ?_))
      have : 0 ≤ L ^ θ' := by positivity
      linarith
    · intro b
      simp only [hg]
      by_cases hb : Y ≤ b ∧ b ≤ 4 * Y
      · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have h1 : (b : ℝ) / Y ≤ 4 := by
          rw [div_le_iff₀ hYR]; exact_mod_cast hb.2
        have h2 := hw b
        have h3 : 0 ≤ (b : ℝ) / Y := by positivity
        nlinarith [norm_nonneg (wB b)]
      · rw [hw0 b hb, mul_zero, norm_zero]; norm_num
    · intro b hb
      simp only [hg]
      rw [hw0 b (fun h => hb ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩), mul_zero]
  -- n₀
  have h4Y : (1 : ℝ) < 4 * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
    linarith
  obtain ⟨n₀, hn₁, hn₂⟩ := exists_nat_pow_near (by nlinarith : (1 : ℝ) ≤ x ^ 2) h4Y
  have hm := hmeas x hx1 lam (Y : ℝ) g hfam 1 1 n₀ hn₁ hn₂ (s / 2 - x ^ 2) (2 * x ^ 2)
    (by positivity) (by nlinarith)
  refine le_trans (le_of_eq ?_) hm
  -- the two sets agree
  unfold meas43 excSet
  congr 1
  have hIcc : s / 2 - x ^ 2 + 2 * x ^ 2 = s / 2 + x ^ 2 := by ring
  rw [hIcc]
  congr 1
  ext τ
  simp only [Set.mem_setOf_eq]
  have hBg : Bg43 k θ' x lam 1 g 1 1 τ =
      (1 / ((Vmass x N k lam * Y : ℝ) : ℂ)) *
        ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    unfold Bg43
    rw [hV]
    have hsum : ∑ b ∈ Aset43 k θ' x lam 1,
        g b * (1 : DirichletCharacter ℂ 1) (b : ZMod 1) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) =
        (1 / (Y : ℂ)) * ∑ b ∈ AY x N k lam Y, wB b * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_subset hsub ?_ |>.trans (sum_congr rfl fun b hb => ?_)
      · intro b hb hbn
        have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
            inA43 k θ' x lam 1 b := by simpa only [Aset43, Finset.mem_filter] using hb
        have hbA : InA x N k lam b := (hInA b).mp hb'.2
        have : ¬ (Y ≤ b ∧ b ≤ 4 * Y) := fun h => hbn ((AY_mem Y b).mpr ⟨h, hbA⟩)
        rw [hw0 b this]; simp
      · have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
            inA43 k θ' x lam 1 b := by simpa only [Aset43, Finset.mem_filter] using hb
        have hb1 : 1 ≤ b := (mem_Icc.mp hb'.1).1
        have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
        rw [dirichlet_one_apply]
        simp only [hg]
        field_simp
    rw [hsum]
    push_cast
    field_simp
  rw [hBg, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end KcShiftTII.HB

end
end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.SideConc.
Source SHA256 486cfcfcd733f40cd6e645efc24c92c73438929b996fc0139a339bf40766676f; Git blob 8ead649bf108d59ee04604d16f88d89bed9c0422.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-! Block H-B, Steps 6 and 7 of Section 4 with the concrete Dirichlet polynomials
`M(τ) = Σ_{a < m ≤ b} f(m) m^(iτ)` and `N(τ) = Σ_{c₂ < n ≤ d₂} g(n) n^(iτ)`: the product is a
Dirichlet polynomial of length `4X` with coefficients bounded by `K² τ(u)`, so its second moment
is at most `K⁴ C (4X) (log 4X)³`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

lemma continuous_natCpowI {n : ℕ} (hn : 0 < n) :
    Continuous fun τ : ℝ => (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have := continuous_cpowI (w := (n : ℝ)) (by exact_mod_cast hn)
  simpa using this

lemma continuous_dpoly (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (f : ℕ → ℂ) :
    Continuous fun τ : ℝ => ∑ n ∈ I, f n * (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  refine continuous_finsetSum _ fun n hn => ?_
  exact continuous_const.mul (continuous_natCpowI (hI n hn))

lemma norm_dpoly_le (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (f : ℕ → ℂ) (τ : ℝ) :
    ‖∑ n ∈ I, f n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ ∑ n ∈ I, ‖f n‖ := by
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_natCpowI (hI n hn), mul_one]

theorem side_concrete {x K CB KM ρ mT KN T : ℝ} {M₁ M₂ a b c₂ d₂ : ℕ}
    (hx : 2 ≤ x) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM) (hρ : 0 ≤ ρ) (hT : 0 < T) (hTx : T ≤ x ^ 2)
    (C31 : ℝ) (hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y →
      ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (Bs : ℝ → ℂ) (hBc : Continuous Bs) (hB : ∀ τ, ‖Bs τ‖ ≤ CB)
    (f g : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ K) (hg : ∀ n, ‖g n‖ ≤ K)
    (P : ℝ → ℂ)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖(∑ m ∈ Ioc a b, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
      (∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ)))‖)
    (hM : ∀ τ : ℝ, |τ| ≤ x ^ 3 → ‖∑ m ∈ Ioc a b, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM)
    (hExc : ∀ s, volume.real (excSet x s ρ Bs) ≤ mT)
    (hLS : ∀ T₀ : ℝ, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) →
      volume.real E ≤ mT →
        ∫ τ in E, ‖∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN) :
    (∀ s, ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (80 * (T + ((4 * M₁ * M₂ : ℕ) : ℝ)) *
        (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3)))) ∧
    (∀ s, |s| ≤ x → ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + ((4 * M₁ * M₂ : ℕ) : ℝ)) *
        (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))) +
      ρ ^ 2 * (80 * (T + ((4 * M₁ * M₂ : ℕ) : ℝ)) *
        (K ^ 4 * (C31 * ((4 * M₁ * M₂ : ℕ) : ℝ) * Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ^ 3))) +
      CB ^ 2 * KM ^ 2 * KN) := by
  set U : ℕ := 4 * M₁ * M₂ with hU
  set S := K ^ 4 * (C31 * (U : ℝ) * Real.log (U : ℝ) ^ 3) with hS
  set Ms : ℝ → ℂ := fun τ => ∑ m ∈ Ioc a b, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ)) with hMs
  set Ns : ℝ → ℂ := fun τ => ∑ n ∈ Ioc c₂ d₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ)) with hNs
  have hI1 : ∀ m ∈ Ioc a b, 0 < m := fun m hm => by have := (mem_Ioc.mp hm).1; omega
  have hI2 : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun n hn => by have := (mem_Ioc.mp hn).1; omega
  have hMc : Continuous Ms := continuous_dpoly _ hI1 f
  have hNc : Continuous Ns := continuous_dpoly _ hI2 g
  have hUI : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ U := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = U := by rw [hU]; ring
  have hconv : ∀ τ, Ms τ * Ns τ =
      ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, conv (Ioc a b) (Ioc c₂ d₂) f g u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro τ
    rw [Nat.floor_natCast]
    exact conv_eq _ _ f g U hUI τ
  have hU1 : (1 : ℝ) ≤ U := by
    have : 1 ≤ U := by rw [hU]; nlinarith
    exact_mod_cast this
  have hU3 : (3 : ℝ) ≤ U := by
    have : 4 ≤ U := by rw [hU]; nlinarith
    have : (4 : ℝ) ≤ U := by exact_mod_cast this
    linarith
  have hS2 : ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ S := by
    calc ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2
        ≤ ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by
          refine sum_le_sum fun u hu => ?_
          have h1 := norm_conv_le (Ioc a b) (Ioc c₂ d₂) f g K hK hf hg u (mem_Icc.mp hu).1
          calc ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ (K ^ 2 * u.divisors.card) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by ring
      _ = K ^ 4 * ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ((u.divisors.card : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ S := mul_le_mul_of_nonneg_left (hdiv U hU3) (by positivity)
  have hS0 : 0 ≤ ∑ u ∈ Icc 1 ⌊(U : ℝ)⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have hMV : ∀ s, ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤ 80 * (T + U) * S := by
    intro s
    have h := (mv_weighted (U : ℝ) hU1 (conv (Ioc a b) (Ioc c₂ d₂) f g) T (s / 2) hT).1
    simp_rw [hconv]
    refine le_trans h (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hTail : ∀ s, ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤
      304 * (T / x ^ 2) ^ 3 * (T + U) * S := by
    intro s
    have h := (mv_weighted (U : ℝ) hU1 (conv (Ioc a b) (Ioc c₂ d₂) f g) T (s / 2) hT).2
      (x ^ 2) hTx
    simp_rw [hconv]
    refine le_trans h (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ (∑ m ∈ Ioc a b, ‖f m‖) * ∑ n ∈ Ioc c₂ d₂, ‖g n‖ := by
    intro τ
    rw [norm_mul]
    exact mul_le_mul (norm_dpoly_le _ hI1 f τ) (norm_dpoly_le _ hI2 g τ) (norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · exact side_big hT hCB s Bs Ms Ns P hBc hMc hNc hP hB _ hMNb (hMV s)
  · exact side_small hT hCB hKM hρ hx hTx s hs Bs Ms Ns P hBc hMc hNc hP hB _ hMNb (hMV s)
      (hTail s) hM (hExc s) KN hLS

end KcShiftTII.HB

end
end SourcePart004

