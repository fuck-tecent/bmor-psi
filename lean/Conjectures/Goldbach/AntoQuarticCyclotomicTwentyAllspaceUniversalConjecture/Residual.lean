import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Extremal

/- Based on @zhengjieji, Seven, Parts 021 and 022 (108bb05fa), the
   conductor-fifteen proof at a9ec837a3 and the conductor-twenty odd
   moment and variable-margin argument. Apache License 2.0,
   https://www.apache.org/licenses/LICENSE-2.0

   Retain the sum of squared errors on every set of good centers.
   This gives an independent route to a strict improvement on four. -/

open Seven Filter Finset CMGold
open scoped Matrix.Norms.L2Operator Classical BigOperators ComplexConjugate
namespace Twenty
noncomputable section
namespace WedgeGrid
open Twenty.WedgeWalk

variable {ι : Type*} [Fintype ι] {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def pointError (t P w : ℝ) (u : ι → ℝ) (f : ι → ℂ) :=
  w * (t * P - (∑ i, (u i:ℂ) * f i).re)^2

lemma prime_gram_error (t P : ℝ) (f : ι → ℂ) (b : ι → ι → ℝ)
    {w : ℝ} (hw : 0 ≤ w) {u : ι → ℝ} (hp : P ≠ 0 → w = 1 ∧ ∀ i, u i = 1) :
    2*t*(P*(∑ i, f i).re) ≤ t^2 * P^2 + w * gramValue b f +
      ((∑ i, ∑ j, (star (f i) * (((w * (u i * u j - b i j):ℝ):ℂ) * f j)).re)
       - pointError t P w u f) := by
  have h (z : ℂ) : z.re^2 ≤ ‖z‖^2 :=
    sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))
  rw [← add_sub_assoc,add_assoc,← gram_expand,pointError]
  by_cases he : P = 0
  · subst P
    simp only [zero_mul,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_sub,neg_sq,zero_add,sub_nonneg]
    exact mul_le_mul_of_nonneg_left (h _) hw
  obtain ⟨hw',hu⟩ := hp he
  simp only [hw',hu,Complex.ofReal_one,one_mul]
  linarith only [h (∑ i, f i)]

variable {m k N : ℕ} [NeZero k] [NeZero N] {η C : ℝ} (G : WedgeGrid m k N η C)
  {γ δ ρ : ℝ}

omit [NeZero N] in
def scanError (π₀ : O →+ Γ) (z : O) (g : ℤ × ℤ) (f : ι → Γ → ℂ)
    (P w : Γ → ℝ) (u : Γ → G.V → ι → ℝ) (t : ℝ) (x : Γ) (v : G.V) :=
  let y := x + G.axis π₀ z g v
  pointError t (P y) (w y) (u x v) (fun i => f i y)

omit [NeZero N] in
def Escape (π₀ : O →+ Γ) (z : O) (g : ℤ × ℤ) (f : ι → Γ → ℂ)
    (P w : Γ → ℝ) (u : Γ → G.V → ι → ℝ) (S : Finset Γ) (t B ρ : ℝ) : Prop :=
  ∀ T : Finset Γ, (T.card:ℝ) ≤ (Fintype.card ι:ℝ)^2*B →
    (G.V.card:ℝ) * ρ ≤ ∑ x ∈ S \ T, ∑ v, G.scanError π₀ z g f P w u t x v

theorem sieve_residual (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : ∀ y, 0 ≤ gramValue b y)
    (S T : Finset Γ)
    (hS : ∀ x ∉ S, x ∉ T → ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) (hδ : ∀ i j, ∀ x ∈ S,
      ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖ ≤ δ)
    (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hρ : (G.V.card:ℝ)*ρ ≤ ∑ x ∈ S, ∑ v, G.scanError π z g f P w u t x v) :
    2*t*(∑ x, P x * (∑ i, f i x).re) + ρ ≤
      t^2 * (∑ x, P x^2) + (∑ x, w x * gramValue b (fun i => f i x)) +
      (t^2/r)*T.card + r*(∑ x, ‖∑ i, f i x‖^2) +
      δ * (G.V.card:ℝ)^(2*η) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  let X := G.diffWeight π z g w u b
  let E (x : Γ) (v : G.V) := ∑ i, ∑ j, (star (f i (x + G.axis π z g v)) *
    ((X i j x v : ℂ) * f j (x + G.axis π z g v))).re
  have hs := scan_bound (G.axis π z g) P (fun x => ∑ i, f i x)
    (fun x => w x * gramValue b (fun i => f i x)) (fun x v => E x v - G.scanError π z g f P w u t x v) S T t hr hp
    (fun x => mul_nonneg (hw x) (hb _))
    (fun x hx v => prime_gram_error t _ (fun i => f i (x + G.axis π z g v)) b
      (hw _) (hU x hx v)) hS
  have he := G.pair_bounds π z g hγ hγ' hk a f hf X S hd hδ
  rw [Fintype.card_coe] at hs
  have hn := Nat.cast_pos (α := ℝ) |>.mpr G.rows_pos
  apply le_of_mul_le_mul_left _ hn
  simp only [sum_sub_distrib] at hs
  have he' : (∑ x ∈ S, ∑ v, E x v) ≤ (G.V.card:ℝ) *
      (δ * (G.V.card:ℝ)^(2*η) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2) := by
    refine he.trans_eq ?_
    rw [Real.rpow_add hn,Real.rpow_one]
    ring
  linarith only [hs,he',hρ]

theorem selected_residual (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : ∀ y, 0 ≤ gramValue b y)
    (hsym : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖)).card:ℝ) ≤ B)
    (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hρ : G.Escape π z g f P w u S t B ρ) :
    2*t*(∑ x, P x * (∑ i, f i x).re) + ρ ≤
      t^2 * (∑ x, P x^2) + (∑ x, w x * gramValue b (fun i => f i x)) +
      (t^2/r)*(Fintype.card ι:ℝ)^2*B +
      (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  have hX (i j : ι) : G.diffWeight π z g w u b i j = G.diffWeight π z g w u b j i := by
    funext x v
    rw [diffWeight, diffWeight, hsym i j,mul_comm (u x v i)]
  obtain ⟨T,hT,hδ⟩ := G.choose_good (fun i => a i - 5*γ)
    (G.diffWeight π z g w u b) hX S hB
    (δ := δ) (fun i j h => ht i j (by linarith))
  have hs (x : Γ) (hx : x ∉ S \ T) (ht : x ∉ T) : ∀ v, P (x + G.axis π z g v) = 0 :=
    hS x (fun hh => hx (mem_sdiff.mpr ⟨hh,ht⟩))
  have he := G.sieve_residual π z g hγ hγ' hk a f hf P w hw hp u b hb (S \ T) T hs
    (fun x hx => hU x (mem_sdiff.mp hx).1) hd hδ t hr (hρ T hT)
  have he' := mul_le_mul_of_nonneg_left hT (show 0 ≤ t^2/r by positivity)
  have hq := mul_le_mul_of_nonneg_left (square_sum_bound f) hr.le
  linarith only [he, he', hq]

theorem gain_residual (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    {a : ι → ℝ} {φ : AddChar Γ ℂ → ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖WedgeWalk.patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖)).card:ℝ) ≤ B)
    {L K t E r e : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (ht' : 0 < t) (hr : 0 < r)
    (hdiag : ∀ i, (a i)^2 * b i i ≤ L * a i)
    (hsmall : ∑ x, w x * gramValue b (fun i => layerTest P a φ i x) ≤
      K * (∑ x, gramValue b (fun i => layerTest P a φ i x)) + e)
    (hmain : K * L + (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι ≤ t)
    (herr : e + t^2/r*(Fintype.card ι:ℝ)^2*B ≤ t * E)
    (hρ : G.Escape π z g (layerTest P a φ) P w u S t B (t*ρ)) :
    gain P a φ + ρ ≤ t * (∑ x, P x^2) + E := by
  have hnon (i : ι) (ξ : AddChar Γ ℂ) (hh : fiberFourier (layerTest P a φ i) ξ ≠ 0) :
      a i ≤ G.localCost π z g ξ := by
    apply hf
    intro hz
    simp [layerTest_fourier,hz] at hh
  have he := G.selected_residual π z g hγ hγ' hk a (layerTest P a φ) hnon P w hw hp u b
    hb.complex hs S hS hU hd hB ht t hr hρ
  rw [gain_eq] at he
  have h₁ := hsmall.trans (add_le_add
    (mul_le_mul_of_nonneg_left (layerTest_gram P hb hs ha hφ hφ' hL hdiag) hK) le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left (layerTest_sq P ha ha' hφ hφ')
    (show 0 ≤ (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hmain (gain_nonneg P ha hφ)
  apply le_of_mul_le_mul_left _ ht'
  linarith only [he,h₁,h₂,h₃,herr]

end WedgeGrid
end
end Twenty
