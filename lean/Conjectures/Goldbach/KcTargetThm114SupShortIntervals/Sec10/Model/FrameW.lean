import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Interface
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.ForkW.P3
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.ForkW.UnlinkedP

/-! Section 10, block (a1): the weighted model (owner KTa1).

* `ModelParamsW`: the model with an edge weight `P.ew` (symmetric, in `[0, 1]`) and a position
  predicate `P.pos` (in place of the row `1 ≤ t₀ τ - ν₀ w₂ ≤ 2`).
* `multW U`: the weight `1_U(a) 1_U(b)` (multipliers in `U`); `cellW U T x y N r`: the weight
  `1_U(a) 1_U(b) 1_{T_a}(p) 1_{T_b}(p')` of Proposition A.11, with
  `p = u₁(w)/c · u₂(w')`, `p' = u₁(w')/c' · u₂(w)`, `u₁(w) = x τ(w)`, `u₂(w) = y τ(w) + N w₂ / x`.
* `posOne`, `posTwo`: the positions of one sign (`t₀ τ - ν₀ w₂ ∈ [1, 2]`) and of both signs
  (`∈ [1, 2] ∪ [-2, -1]`), `ν₀ = N / (D Y M₁ M₂ s)`.
* `ModelUStmt g₁ g₂ kcond Bfun`: `ModelStmt` with the multipliers restricted to a set `U`
  (uniformly in `U`) and the positions of both signs. -/

namespace KcSec10.MW

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.GW

noncomputable section

/-- The weighted model. -/
abbrev ModelParamsW := KcThm26.CM.GW.MomentParams

/-- The indicator that both multipliers of the edge `u → v` lie in `U`. -/
def multInd (U : Finset ℕ) (u v : Vertex) : ℝ :=
  if u.2 / Nat.gcd u.2 v.2 ∈ U ∧ v.2 / Nat.gcd u.2 v.2 ∈ U then 1 else 0

theorem multInd_symm (U : Finset ℕ) (u v : Vertex) : multInd U u v = multInd U v u := by
  unfold multInd
  rw [Nat.gcd_comm v.2 u.2]
  by_cases h1 : u.2 / Nat.gcd u.2 v.2 ∈ U <;> by_cases h2 : v.2 / Nat.gcd u.2 v.2 ∈ U <;>
    simp [h1, h2]

theorem multInd_nonneg (U : Finset ℕ) (u v : Vertex) : 0 ≤ multInd U u v := by
  unfold multInd; split <;> norm_num

theorem multInd_le_one (U : Finset ℕ) (u v : Vertex) : multInd U u v ≤ 1 := by
  unfold multInd; split <;> norm_num

/-- The weight `1_U(a) 1_U(b)`. -/
def multW (U : Finset ℕ) : EdgeW :=
  ⟨multInd U, multInd_nonneg U, multInd_le_one U, multInd_symm U⟩

/-- The product `p = u₁(w)/c · u₂(w')` of the edge `u = (w, c) → v = (w', c')`, with
`u₁(w) = x τ(w)` and `u₂(w) = y τ(w) - N w₂ / x` (matching `tRow` and `ChowlaHadicMomentTransfer`). -/
def cellPt (x y N r : ℝ) (u v : Vertex) : ℝ :=
  (x * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ))) / (u.2 : ℝ) *
    (y * ((v.1.1 : ℝ) + r * (v.1.2 : ℝ)) - N * (v.1.2 : ℝ) / x)

/-- First physical coordinate `u₁(w) = (D Y M₁) s τ(w)`. -/
def u1Pt (M₁ Y D : ℕ) (s r : ℝ) (w : ℤ × ℤ) : ℝ :=
  ((D * Y * M₁ : ℕ) : ℝ) * s * ((w.1 : ℝ) + r * (w.2 : ℝ))

/-- Second physical coordinate `u₂(w) = M₂ (t₀ τ(w) - (N / (D Y M₁ M₂ s)) w₂)`. -/
def u2Pt (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w : ℤ × ℤ) : ℝ :=
  (M₂ : ℝ) * (t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
    ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ))

/-- The second ratio `ρ₂(w) = -r_rel(w, r) + N / (u₁(w) u₂(w))` (modulo one). -/
def rho2Rel (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w : ℤ × ℤ) : ℝ :=
  -rrel r w + (N : ℝ) / (u1Pt M₁ Y D s r w * u2Pt N M₁ M₂ Y D s t₀ r w)

theorem u2Pt_eq (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w : ℤ × ℤ)
    (hM₂ : (M₂ : ℝ) ≠ 0) :
    u2Pt N M₁ M₂ Y D s t₀ r w =
      ((M₂ : ℝ) * t₀) * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        (N : ℝ) * (w.2 : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * s) := by
  unfold u2Pt
  field_simp

theorem cellPt_eq_u1_u2 (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (u v : Vertex)
    (hM₂ : (M₂ : ℝ) ≠ 0) :
    cellPt (((D * Y * M₁ : ℕ) : ℝ) * s) ((M₂ : ℝ) * t₀) (N : ℝ) r u v =
      (u1Pt M₁ Y D s r u.1 / (u.2 : ℝ)) * u2Pt N M₁ M₂ Y D s t₀ r v.1 := by
  unfold cellPt u1Pt
  rw [u2Pt_eq N M₁ M₂ Y D s t₀ r v.1 hM₂]

theorem u1_u2_det (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w w' : ℤ × ℤ)
    (hx : ((D * Y * M₁ : ℕ) : ℝ) * s ≠ 0) (hM₂ : (M₂ : ℝ) ≠ 0) :
    u1Pt M₁ Y D s r w * u2Pt N M₁ M₂ Y D s t₀ r w' -
      u2Pt N M₁ M₂ Y D s t₀ r w * u1Pt M₁ Y D s r w' =
      (N : ℝ) * (-(((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ))) := by
  rw [u2Pt_eq N M₁ M₂ Y D s t₀ r w hM₂, u2Pt_eq N M₁ M₂ Y D s t₀ r w' hM₂]
  unfold u1Pt
  set x : ℝ := ((D * Y * M₁ : ℕ) : ℝ) * s
  have : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = (w.1 : ℝ) * (w'.2 : ℝ) - (w.2 : ℝ) * (w'.1 : ℝ) := by
    push_cast; ring
  rw [this]
  field_simp [hx]
  ring

/-- The indicator of the cell `T a`. -/
def inCell (T : ℕ → ℝ × ℝ) (a : ℕ) (p : ℝ) : ℝ := if (T a).1 ≤ p ∧ p ≤ (T a).2 then 1 else 0

theorem inCell_nonneg (T : ℕ → ℝ × ℝ) (a : ℕ) (p : ℝ) : 0 ≤ inCell T a p := by
  unfold inCell; split <;> norm_num

theorem inCell_le_one (T : ℕ → ℝ × ℝ) (a : ℕ) (p : ℝ) : inCell T a p ≤ 1 := by
  unfold inCell; split <;> norm_num

/-- The weight of Proposition A.11: `1_U(a) 1_U(b) 1_{T_a}(p) 1_{T_b}(p')`. -/
def cellInd (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (x y N r : ℝ) (u v : Vertex) : ℝ :=
  multInd U u v * inCell T (v.2 / Nat.gcd u.2 v.2) (cellPt x y N r u v) *
    inCell T (u.2 / Nat.gcd u.2 v.2) (cellPt x y N r v u)

theorem cellInd_symm (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (x y N r : ℝ) (u v : Vertex) :
    cellInd U T x y N r u v = cellInd U T x y N r v u := by
  unfold cellInd
  rw [multInd_symm U u v, Nat.gcd_comm v.2 u.2]
  ring

theorem cellInd_nonneg (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (x y N r : ℝ) (u v : Vertex) :
    0 ≤ cellInd U T x y N r u v := by
  unfold cellInd
  exact mul_nonneg (mul_nonneg (multInd_nonneg U u v) (inCell_nonneg _ _ _)) (inCell_nonneg _ _ _)

theorem cellInd_le_one (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (x y N r : ℝ) (u v : Vertex) :
    cellInd U T x y N r u v ≤ 1 := by
  unfold cellInd
  have h1 := multInd_le_one U u v
  have h2 := inCell_le_one T (v.2 / Nat.gcd u.2 v.2) (cellPt x y N r u v)
  have h3 := inCell_le_one T (u.2 / Nat.gcd u.2 v.2) (cellPt x y N r v u)
  have h0 := multInd_nonneg U u v
  have h4 := inCell_nonneg T (v.2 / Nat.gcd u.2 v.2) (cellPt x y N r u v)
  have h5 := inCell_nonneg T (u.2 / Nat.gcd u.2 v.2) (cellPt x y N r v u)
  calc multInd U u v * inCell T (v.2 / Nat.gcd u.2 v.2) (cellPt x y N r u v) *
        inCell T (u.2 / Nat.gcd u.2 v.2) (cellPt x y N r v u) ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

/-- The weight of Proposition A.11. -/
def cellW (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (x y N r : ℝ) : EdgeW :=
  ⟨cellInd U T x y N r, cellInd_nonneg U T x y N r, cellInd_le_one U T x y N r,
    cellInd_symm U T x y N r⟩

/-- Alias for `cellW` (the cell-weighted edge constructor). -/
abbrev cellEdgeW := cellW

/-- The positions of one sign: `1 ≤ t₀ τ(w) - ν₀ w₂ ≤ 2`. -/
def posOne (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w : ℤ × ℤ) : Prop :=
  tRow N M₁ M₂ Y D s t₀ r w

/-- The positions of both signs: `t₀ τ(w) - ν₀ w₂ ∈ [1, 2] ∪ [-2, -1]`. -/
def posTwo (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w : ℤ × ℤ) : Prop :=
  tRow N M₁ M₂ Y D s t₀ r w ∨
    (-2 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ -1)

/-- The weighted model at `N` (with `J = ⌊L^ι⌋`, `R = 2^⌊ϱ log L / log 2⌋`, `Jp = range k`). -/
def modelParamsW (lam : ℕ → ℝ) (N k : ℕ) (ι ϱ A₀ : ℝ) (η ψ : ℝ → ℝ) (M₁ M₂ Y D : ℕ)
    (s t₀ r : ℝ) (test : ℤ × ℤ → ℕ → Prop) (ew : EdgeW) (pos : ℤ × ℤ → Prop) : ModelParamsW :=
  ⟨lam, ⌊Real.log (N : ℝ) ^ ι⌋₊, 2 ^ ⌊(ϱ * Real.log (Real.log (N : ℝ)) / Real.log 2)⌋₊, A₀, k,
    η, ψ, N, Finset.range k, M₁, M₂, Y, D, s, t₀, r, test, ew, pos⟩

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- The edge operator is the sum of its three parts. -/
theorem edge_norm_of_partsW (P : ModelParamsW) (m : ℕ) {B₁ B₂ B₃ : ℝ}
    (hd : weightedBound P.weight (P.diagMatrix m) B₁)
    (hr : weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) m) B₂)
    (hm : weightedBound P.weight (P.offMatrix (majorKernel P.ψ P.level P.Y) m) B₃) :
    weightedBound P.weight (P.matrix m) (B₁ + B₂ + B₃) :=
  P.full_from_three m hd hr hm

/-- The moment is bounded by the `n`-th power of a bound for the edge operator. -/
theorem moment_of_edgeW (P : ModelParamsW) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.lam P.H P.Jp) {B : ℝ} (hB : 0 ≤ B) (n : ℕ)
    (h : weightedBound P.weight (P.matrix (P.k * n)) B) :
    ‖P.moment n‖ ≤ B ^ n := by
  rw [P.moment_pairing hH hJ]
  have hB' := (pairing_iterate_bound (P.weight_nonneg) hB h P.boundary n).trans
    (mul_le_mul_of_nonneg_left (P.boundary_energy hH hJ hv) (pow_nonneg hB n))
  rwa [mul_one] at hB'

def ModelUStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ F t A₀ : ℝ, 0 < F → F < t → t + 1 ≤ A₀ → ∀ k : ℕ, 1 ≤ k → kcond ι ϱ k t →
      ∀ η ψ : ℝ → ℝ, KcThm26.IsBump η → KcThm26.IsCutoff ψ →
      ∀ B₀ : ℝ, 2 ≤ B₀ → Bfun k t A₀ ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let J := ⌊L ^ ι⌋₊
        let R := 2 ^ ⌊(ϱ * Real.log L / Real.log 2)⌋₊
        let P := KcThm26.markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := KcThm26.Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ * M₂ < N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (KcThm26.AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1, ∀ U : Finset ℕ,
          let A_Y := KcThm26.AY N k lam Y
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ KcThm26.majorArcs L A₀ Y
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodState := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ g₁⌋₊,
                (Y : ℝ) ^ (-g₂) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := lam ((i_star : ℕ) + 1)
              let Z_set := (Finset.Icc 1 N).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 N).filter (isProdOn (Finset.univ \ I))
              let V_out := ∏ i ∈ Finset.univ \ I, V_i i
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let W_box :=
            ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
              (fun w =>
                Int.gcd w.1 w.2 = 1 ∧
                1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                ((1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
                t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2) ∨
                (-2 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
                t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ -1)))
          let relStates := (W_box ×ˢ C_set).filter (fun sc => goodState sc.2 (r_rel sc.1))
          let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
            (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
            (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
            (∀ j : Fin (2 * R),
              let u := γ j.castSucc
              let u' := γ j.succ
              let d := Nat.gcd u.2 u'.2
              (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
              (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
            (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
              ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
          let M_R : ℂ :=
            ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
              (κ_J : ℂ) *
                (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                  (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                (∏ j : Fin (2 * R),
                  let u := γ j.castSucc
                  let u' := γ j.succ
                  let d := Nat.gcd u.2 u'.2
                  let b := u.2 / d
                  let a := u'.2 / d
                  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                  (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                    η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
                    (if b ∈ U ∧ a ∈ U then (1 : ℝ) else 0)) : ℂ) *
                    H_min_rel ((-detw) / (d : ℤ)) a b)
          ‖M_R‖ ≤ C' * L ^ (-(2 * (R : ℝ)) * F)

/-- The first test (G1) with exponents `(g₁, g₂)` on a state `(w, c)`. -/
def g1TestW (lam : ℕ → ℝ) (H k Y D : ℕ) (g₁ g₂ r : ℝ) (w : ℤ × ℤ) (c : ℕ) : Prop :=
  ∀ b ∈ c.divisors.filter (fun b => b ∈ KcThm26.CM.AY lam H (Finset.range k) Y ∧
      D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ g₁⌋₊,
      (Y : ℝ) ^ (-g₂) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * rrel r w)

/-- The edge bound for the multiplier-weighted model (uniform in `U` and in the position
predicate `pos`). -/
def EdgeUStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
    ϱ < 1 - θ₂ →
    ∀ F t A₀ : ℝ, 0 < F → F < t → t + 1 ≤ A₀ → ∀ k : ℕ, 1 ≤ k → kcond ι ϱ k t →
    ∀ η ψ : ℝ → ℝ, KcThm26.IsBump η → KcThm26.IsCutoff ψ →
    ∀ B₀ : ℝ, 2 ≤ B₀ → Bfun k t A₀ ≤ B₀ →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
    ∀ M₁ M₂ Y D : ℕ,
      (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) → M₁ * M₂ < N →
      1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
      (KcThm26.AY N k lam Y).Nonempty →
      1 ≤ D → Real.exp ((⌊Real.log (N : ℝ) ^ ι⌋₊ : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
      D ≤ (4 * Y) ^ (2 * ⌊Real.log (N : ℝ) ^ ι⌋₊) →
    ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ∀ U : Finset ℕ, ∀ pos : ℤ × ℤ → Prop,
      let P := modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r
        (g1TestW lam N k Y D g₁ g₂ r) (multW U) pos
      weightedBound P.weight (P.matrix (k * (2 * P.R))) (Real.log (N : ℝ) ^ (-t))

end

end KcSec10.MW
