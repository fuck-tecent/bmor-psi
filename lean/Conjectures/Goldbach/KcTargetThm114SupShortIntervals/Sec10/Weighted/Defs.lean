import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs

/-! Weighted fork of the minor-arc reduction of `KcThm26` (block (e), Proposition 10.17,
Steps 3 to 5).  Owner KTw; signatures agreed with KTe and approved by KT
(scratch/KTe/weighted_spec.md).

* `TW`: a symmetric transition weight `w a b p p'` with values in `[0,1]`; `p` is tested by the
  cell of the multiplier `a`, `p'` by the cell of `b`.  Proposition 10.17 uses `cellTW U T`,
  Proposition 10.1 / 10.3(i) use `TW.one`.
* `QYw`: the expanded square (3.2) over the cofactors of both signs, with the factor
  `w a b (mn) (rs)`.
* `QmajYw`: (3.8) with the same factor; `QmajY2`: (3.8) with `h₁(a) h₂(b)` and two pairs of
  coefficient sequences (left side of (10.16)).
* `KTw`, `pairTw`: the kernel and the pairing of Section 5 with the factor of Step 4.
* `r2_fib`: the second ratio of a fiber state (the third test (G3) is read at it).

The kernel `KTw` and `pairTw` copy `K_T` and `pairT` of `KcThm26.MinRed` (Minor/Reduction.lean,
`prop34_of_split`) and of `KcThm26.MinBadStmt` (Minor/Interface.lean), with the extra factor. -/

namespace KcSec10.W

open Finset Complex KcThm26

/-- A symmetric transition weight with values in `[0,1]`. -/
structure TW where
  w : ℕ → ℕ → ℕ → ℕ → ℝ
  nonneg : ∀ a b p p', 0 ≤ w a b p p'
  le_one : ∀ a b p p', w a b p p' ≤ 1
  symm : ∀ a b p p', w a b p p' = w b a p' p

/-- The trivial weight `w ≡ 1`. -/
def TW.one : TW where
  w := fun _ _ _ _ => 1
  nonneg := fun _ _ _ _ => zero_le_one
  le_one := fun _ _ _ _ => le_rfl
  symm := fun _ _ _ _ => rfl

/-- Indicator that the integer `p` lies in the cell `[T a].1 ≤ p ≤ (T a).2`. -/
noncomputable def cellInd (T : ℕ → ℝ × ℝ) (a p : ℕ) : ℝ :=
  by
    classical
    exact if (T a).1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (T a).2 then 1 else 0

/-- Indicator of a set of multipliers. -/
noncomputable def setInd (U : Finset ℕ) (a : ℕ) : ℝ :=
  by
    classical
    exact if a ∈ U then 1 else 0

lemma cellInd_mem (T : ℕ → ℝ × ℝ) (a p : ℕ) : cellInd T a p = 0 ∨ cellInd T a p = 1 := by
  unfold cellInd; split_ifs <;> simp

lemma setInd_mem (U : Finset ℕ) (a : ℕ) : setInd U a = 0 ∨ setInd U a = 1 := by
  unfold setInd; split_ifs <;> simp

lemma mul_le_one_aux {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hy0]

lemma zero_one_mem_Icc {x : ℝ} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- The weight of Proposition 10.17: `1_U(a) 1_U(b) 1_{T_a}(p) 1_{T_b}(p')`. -/
noncomputable def cellTW (U : Finset ℕ) (T : ℕ → ℝ × ℝ) : TW where
  w := fun a b p p' => setInd U a * setInd U b * cellInd T a p * cellInd T b p'
  nonneg := fun a b p p' => by
    have h1 := zero_one_mem_Icc (setInd_mem U a)
    have h2 := zero_one_mem_Icc (setInd_mem U b)
    have h3 := zero_one_mem_Icc (cellInd_mem T a p)
    have h4 := zero_one_mem_Icc (cellInd_mem T b p')
    have := mul_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1) h4.1
    exact this
  le_one := fun a b p p' => by
    have h1 := zero_one_mem_Icc (setInd_mem U a)
    have h2 := zero_one_mem_Icc (setInd_mem U b)
    have h3 := zero_one_mem_Icc (cellInd_mem T a p)
    have h4 := zero_one_mem_Icc (cellInd_mem T b p')
    have h12 : setInd U a * setInd U b ≤ 1 := mul_le_one_aux h1.2 h2.1 h2.2
    have h123 : setInd U a * setInd U b * cellInd T a p ≤ 1 := mul_le_one_aux h12 h3.1 h3.2
    exact mul_le_one_aux h123 h4.1 h4.2
  symm := fun a b p p' => by ring

/-- The cofactor condition of both signs: `N - mn = a q` and `N - rs = b q` for a common
`q ∈ [-4N, 4N]`. -/
def CommonCof (N a b m n r s : ℕ) : Prop :=
  ∃ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
    (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧ (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * q

/-- The expanded square (3.2) over the cofactors of both signs, with the factor
`w a b (mn) (rs)`, without `V⁻²`.  Triples `x = (a,m,n)`, `y = (b,r,s)` as in Cells/Step2. -/
noncomputable def QYw (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Y : ℕ) (W : TW) : ℂ :=
  by
    classical
    exact
      ∑ a ∈ AY N k lam Y, ∑ b ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if CommonCof N a b m n r s then
          ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s)
        else 0

/-- `Q^maj_Y` of (3.8) with the factor `w a b (mn) (rs)`, without `V⁻²`. -/
noncomputable def QmajYw (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) (W : TW) : ℂ :=
  ∑ a ∈ AY N k lam Y, ∑ b ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      α m * star (α r) * β n * star (β s) *
      Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

/-- `Q^maj_{h₁,h₂}(α,β; α',β')` of Step 3 of Proposition 10.17: (3.8) with the factor
`h₁(a) h₂(b)` and `α_m conj(α'_r) β_n conj(β'_s)`, without `V⁻²`.  Left side of (10.16). -/
noncomputable def QmajY2 (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (h₁ h₂ : ℕ → ℂ) (α β α' β' : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AY N k lam Y, ∑ b ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h₁ a * h₂ b *
      α m * star (α' r) * β n * star (β' s) *
      Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

/-- The minor-arc kernel `H^min` of (3.7) (as in `prop34_of_split`). -/
noncomputable def Hmin (N : ℕ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  by
    classical
    exact
      if (N : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral
            (MeasureTheory.volume.restrict
              (Set.Icc (0 : ℝ) 1 \ majorArcs (Real.log (N : ℝ)) A₀ Y))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0

/-- The product labels `isProdCard (J+1) c` of the marks. -/
def IsProdCard (N k : ℕ) (lam : ℕ → ℝ) (m c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet N k lam i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

/-- The fiber condition of a state vector `v` in the fiber `g`. -/
abbrev InFiber (N g : ℕ) (v : ℕ × ℕ) : Prop :=
  (N : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ)) = 1

/-- The states of the fiber `g` at scale `D` (box `[DYM, 16DYM] × [N₀, 2N₀]`). -/
noncomputable def SFiber (N k : ℕ) (lam : ℕ → ℝ) (J M N₀ Y D g : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  by
    classical
    exact
      ((Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)).filter
          (InFiber N g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ IsProdCard N k lam (J + 1) c)).image
          (fun c => (v, c)))

/-- The first ratio `r(g, v) = (z⁻¹ mod v₁)/v₁`, `z = (v₂ - g v₁)/N` (as `r_fib`). -/
noncomputable def rFib (N g : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

/-- The second ratio `r₂ = û₂/v₂ mod 1` with `det(v, û) = N`; in fiber coordinates
`r₂ ≡ -r(g,v) + N/(v₁ v₂) (mod 1)` (KTe/KTw, scratch/KTe/weighted_spec.md). -/
noncomputable def r2Fib (N g : ℕ) (v : ℕ × ℕ) : ℝ :=
  Int.fract (-(rFib N g v) + (N : ℝ) / ((v.1 : ℝ) * (v.2 : ℝ)))

/-- The weighted transition kernel `K_T^♮` of Step 4: `w a b p p' · K_T u u'` with
`p = (u₁/c) u₂'` (the product `mn` of the multiplier `a`) and `p' = (u₁'/c') u₂` (the
product `rs` of `b`). -/
noncomputable def KTw (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J Y D : ℕ) (W : TW)
    (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  by
    classical
    exact
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ AY N k lam Y ∧ a ∈ AY N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        ((W.w a b ((u.1.1 / u.2) * u'.1.2) ((u'.1.1 / u'.2) * u.1.2) : ℝ) : ℂ) *
          (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass N k lam) * ((D : ℝ) / (d : ℝ)) *
            η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
            Hmin N ψ A₀ Y (detv / (d : ℤ)) a b
      else 0

/-- The endpoint vector `f_D(u) = α(u₁/c) β(u₂)` on the ranges `I_M × I_N`. -/
noncomputable def fD (I_M I_N : Finset ℕ) (α β : ℕ → ℂ) (u : (ℕ × ℕ) × ℕ) : ℂ :=
  by
    classical
    exact if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then α (u.1.1 / u.2) * β u.1.2 else 0

/-- `κ_J = ((J+1)!)^k / V^(J+1)`. -/
noncomputable def kappaJ (N k : ℕ) (lam : ℕ → ℝ) (J : ℕ) : ℝ :=
  ((Nat.factorial (J + 1) : ℝ) ^ k) / (Vmass N k lam ^ (J + 1))

/-- The weighted pairing `⟨f_D, T^♮_D f_D⟩` at scale `D` (`pairT` of `MinBadStmt` with `KTw`). -/
noncomputable def pairTw (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J M N₀ Y D : ℕ)
    (I_M I_N : Finset ℕ) (α β : ℕ → ℂ) (W : TW) : ℂ :=
  ∑ g ∈ Finset.range N, (kappaJ N k lam J : ℂ) *
    ∑ u ∈ SFiber N k lam J M N₀ Y D g, ∑ u' ∈ SFiber N k lam J M N₀ Y D g,
      star (fD I_M I_N α β u) * KTw N k lam η ψ A₀ J Y D W u u' * fD I_M I_N α β u'

/-- The weighted pairing with the good-state projections: `good` is the test of the source and
target states (`goodState ∧ ext` in Step 5), read at the label and the fiber point. -/
noncomputable def pairAw (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J M N₀ Y D : ℕ)
    (I_M I_N : Finset ℕ) (α β : ℕ → ℂ) (W : TW) (good : ℕ → (ℕ × ℕ) × ℕ → Prop) : ℂ :=
  by
    classical
    exact
      ∑ g ∈ Finset.range N, (kappaJ N k lam J : ℂ) *
        ∑ u ∈ SFiber N k lam J M N₀ Y D g, ∑ u' ∈ SFiber N k lam J M N₀ Y D g,
          star (fD I_M I_N α β u) *
            (if good g u ∧ good g u' then KTw N k lam η ψ A₀ J Y D W u u' else 0) *
            fD I_M I_N α β u'

/-- The scales `D = 2^r` of the dyadic decomposition (as `DyadicR` in `prop34_of_split`). -/
noncomputable def DyadicR (lam : ℕ → ℝ) (J Y : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
    (fun r => Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))

/-! ### The trivial weight -/

@[simp] lemma TW.one_w (a b p p' : ℕ) : TW.one.w a b p p' = 1 := rfl

end KcSec10.W
