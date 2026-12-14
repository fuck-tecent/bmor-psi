import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.HashPrune
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.HashMoment
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPolynomial
import Mathlib
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.PolynomialTripleCollisions.Grid

/- HashSelectStage -/
section

/-! Hashing one degree at a time. We use the monomial coordinates of
OAI.NumberTheory.Transcendence.PolyAction, imported from
PolynomialTripleCollisions.FoundationPolynomial (OpenAI, Apache-2.0).
The logarithmic determinant budget is for the full Cartesian square. -/

namespace MixPow.Hash
open Finset MvPolynomial Matrix OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical
noncomputable section

variable {σ : Type} [Finite σ]

omit [Finite σ] in
private theorem monomial_bounds {D X : ℕ} (hX : 1 ≤ X) {x : σ → ℚ}
    (hx : ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ x i = n) (m : Mon σ D) :
    (∃ z : ℤ, evalVec D x m = z) ∧ |((evalVec D x m : ℚ) : ℝ)| ≤ (X:ℝ)^D := by
  choose n hn using hx
  have he : evalVec D x m = (evalVec D n m : ℕ) := by
    have h : x = fun i => (Nat.castRingHom ℚ) (n i) := funext fun i => (hn i).2.2
    rw [h, ← map_evalVec]
    rfl
  have hb : evalVec D n m ≤ X^D := by
    calc
      _ ≤ ∏ i ∈ m.val.support, X ^ m.val i :=
        prod_le_prod fun i _ => Nat.pow_le_pow_left (hn i).2.1 _
      _ = X ^ m.val.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ X^D := Nat.pow_le_pow_right hX m.le
  rw [he]
  refine ⟨⟨(evalVec D n m : ℕ),by simp⟩,?_⟩
  rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hb

private theorem full_rank (D : ℕ) {α : Type} {U : Finset α} {f : α → σ → ℚ}
    (hz : ∀ P : MvPolynomial σ ℚ, P ≠ 0 → P.totalDegree ≤ D →
      2*(U.filter fun z => eval (f z) P = 0).card < U.card)
    (V : Finset α) (hs : V ⊆ U) (hc : U.card ≤ 2*V.card)
    (x : Mon σ D → ℚ) (hx : ∀ w ∈ V, evalVec D (f w) ⬝ᵥ x = 0) : x = 0 := by
  by_contra hn
  have hp : fromCoeffs x ≠ 0 := by
    intro h
    exact hn ((coeffVec_fromCoeffs x).symm.trans (by rw [h, map_zero]))
  have hsub : V ⊆ U.filter fun z => eval (f z) (fromCoeffs x) = 0 := by
    intro w hw
    refine mem_filter.mpr ⟨hs hw, ?_⟩
    rw [eval_fromCoeffs, dotProduct_comm, hx w hw]
  exact (hz _ hp (totalDegree_fromCoeffs x)).not_ge
    (hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

private theorem detects_of_hash {D p : ℕ} {σ τ α : Type} [Finite σ] [DecidableEq (τ → ℚ)] (π : σ → τ)
    {U V : Finset α} (hs : V ⊆ U) (f : α → τ → ℚ) (z : α → ZMod p × ZMod p)
    {a : ZMod p × ZMod p × ZMod p}
    (ha : ∀ c : Mon σ D → ℚ, (∀ w ∈ V,
      a.1 + a.2.1 * (z w).1 + a.2.2 * (z w).2 = 0 →
        (∑ i, c i * evalVec D (fun j => f w (π j)) i) = 0) → c = 0) :
    Detects π ((U.filter fun w =>
      a.1 + a.2.1 * (z w).1 + a.2.2 * (z w).2 = 0).image f) D := by
  intro P hD hP
  have hc : coeffVec D P = 0 := by
    apply ha
    intro w hw he
    exact (coeffVec_dotProduct _ hD).trans
      (hP _ (mem_image.mpr ⟨w, mem_filter.mpr ⟨hs hw, he⟩, rfl⟩))
  exact (fromCoeffs_coeffVec hD).symm.trans (by rw [hc, map_zero])

theorem choose_stage {D X p : ℕ} [Fact p.Prime] (π : σ → Fin 2 × Index)
    {T : Finset (Index → ℚ)}
    (hX : 1 ≤ X)
    (hc : ∀ w ∈ T ×ˢ T, ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ flatten w (π i) = n)
    (hinj : Set.InjOn (key p) ↑(T ×ˢ T : Finset _))
    (hz : ∀ P : MvPolynomial σ ℚ, P ≠ 0 → P.totalDegree ≤ D →
      2 * ((T ×ˢ T).filter fun w =>
        eval (fun i => flatten w (π i)) P = 0).card < T.card^2)
    (hsize : 2 ≤ T.card^2)
    {θ : ℝ} (hθ : 0 < θ)
    (hlog : 4*(Real.log ((Fintype.card (Mon σ D)).factorial:ℝ) +
      (Fintype.card (Mon σ D):ℝ)*(Real.log ((T.card^2:ℕ):ℝ) +
      2*Real.log ((X:ℝ)^D))) < θ*((T.card^2:ℕ):ℝ))
    (hbudget : (p:ℝ)*θ*Fintype.card (Mon σ D) + 1/p < 1) :
    ∃ a : ZMod p × ZMod p × ZMod p, a.2.1 ≠ 0 ∧ Detects π (hitSet T p a) D := by
  let f (w : (Index → ℚ) × (Index → ℚ)) := fun i => flatten w (π i)
  let v := fun w => evalVec D (f w)
  have hb : 1 ≤ (X:ℝ)^D := one_le_pow₀ (by exact_mod_cast hX)
  have hcard : (T ×ˢ T).card = T.card^2 := by rw [card_product, sq]
  rw [← hcard] at hz hsize hlog
  obtain ⟨V,hs,hdet,hle⟩ := prune (T ×ˢ T) v hb
    (fun w hw i => (monomial_bounds hX (hc w hw) i).1)
    (fun w hw i => (monomial_bounds hX (hc w hw) i).2)
    (full_rank D (f := f) hz) hθ hlog hsize
  obtain ⟨a,ha,ha'⟩ := exists_hash V v p (key p) (hinj.mono hs) θ hθ.le hbudget hdet hle
  exact ⟨a,ha,detects_of_hash π hs flatten (key p) ha'⟩

end
end MixPow.Hash

end

/- HashBudget -/
section

/-! Parameter budget for determinant-pruned pair hashing modulo a prime. -/

namespace MixPow.Hash
open Filter

theorem budget {δ c C : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hC : 0 < C) (D m : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n p : ℕ,
      c*(X:ℝ)^(1/2+δ) ≤ n → n ≤ X →
      (X:ℝ)^(1+δ) < p → (p:ℝ) ≤ C*(X:ℝ)^(1+δ) →
      X < p ∧ 1 ≤ (X:ℝ)^D ∧ 2 ≤ n^2 ∧
      ∃ θ : ℝ, 0 < θ ∧
        4*(Real.log (m.factorial:ℝ) + m*(Real.log ((n^2:ℕ):ℝ) +
          2*Real.log ((X:ℝ)^D))) < θ*((n^2:ℕ):ℝ) ∧
        (p:ℝ)*θ*m + 1/p < 1 := by
  have hX_tendsto : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hrpow_half : Tendsto (fun X : ℕ => c * (X : ℝ) ^ (1 / 2 + δ)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp hX_tendsto).const_mul_atTop hc
  have hrpow_delta : Tendsto (fun X : ℕ => (X : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hX_tendsto
  have hlog_div : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ) ^ δ) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp hX_tendsto
  let A : ℝ := 4 * Real.log (m.factorial : ℝ)
  let B : ℝ := 8 * (m : ℝ) * (1 + (D : ℝ))
  let K : ℝ := c ^ 2 / (4 * C * ((m : ℝ) + 1))
  have hK : 0 < K := by positivity
  have h_lim : Tendsto (fun X : ℕ => A * ((X : ℝ) ^ δ)⁻¹ + B * (Real.log (X : ℝ) / (X : ℝ) ^ δ))
      atTop (nhds 0) := by
    simpa using (hrpow_delta.inv_tendsto_atTop.const_mul A).add (hlog_div.const_mul B)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hrpow_half.eventually_ge_atTop (2 : ℝ),
    h_lim.eventually (gt_mem_nhds hK)] with X hX2 hn_ev hbudget_ev n p hn_lo hn_hi hp_lo hp_hi
  have hX2_real : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hXp : X < p := by
    have h1 : (X : ℝ) ≤ (X : ℝ) ^ (1 + δ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith : (1 : ℝ) ≤ 1 + δ)
    have h2 : (X : ℝ) < (p : ℝ) := lt_of_le_of_lt h1 hp_lo
    exact_mod_cast h2
  have hXD : 1 ≤ (X : ℝ) ^ D := one_le_pow₀ hX_ge1
  have hn2_nat : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := le_trans hn_ev hn_lo
    exact_mod_cast this
  have hn_sq2 : 2 ≤ n ^ 2 := by nlinarith
  refine ⟨hXp, hXD, hn_sq2, 1 / (4 * (p : ℝ) * ((m : ℝ) + 1)), ?_, ?_, ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 2 < p := lt_of_le_of_lt hX2 hXp
      positivity
    positivity
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 2 < p := lt_of_le_of_lt hX2 hXp
      positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2_nat
      linarith
    have hlog_n2 : Real.log ((n ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hle : ((n ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn_hi
        push_cast
        nlinarith
      have hpos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
        push_cast
        positivity
      calc
        Real.log ((n ^ 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hpos hle
        _ = 2 * Real.log (X : ℝ) := by simp [Real.log_pow]
    have hlog_XD : Real.log ((X : ℝ) ^ D) = (D : ℝ) * Real.log (X : ℝ) := Real.log_pow (X : ℝ) D
    have hLHS : 4 * (Real.log (m.factorial : ℝ) + (m : ℝ) * (Real.log ((n ^ 2 : ℕ) : ℝ) +
        2 * Real.log ((X : ℝ) ^ D))) ≤ A + B * Real.log (X : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [hlog_XD]
      dsimp only [A, B]
      nlinarith
    have hXd_pos : (0 : ℝ) < (X : ℝ) ^ δ := Real.rpow_pos_of_pos hX_pos δ
    have hX1d_pos : (0 : ℝ) < (X : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hX_pos (1 + δ)
    have hAB_lt : A + B * Real.log (X : ℝ) < K * (X : ℝ) ^ δ := by
      have hdiv : (A + B * Real.log (X : ℝ)) / (X : ℝ) ^ δ < K := by
        have heq : (A + B * Real.log (X : ℝ)) / (X : ℝ) ^ δ =
            A * ((X : ℝ) ^ δ)⁻¹ + B * (Real.log (X : ℝ) / (X : ℝ) ^ δ) := by
          rw [add_div, div_eq_mul_inv, mul_div_assoc]
        rw [heq]
        exact hbudget_ev
      exact (div_lt_iff₀ hXd_pos).mp hdiv
    have hRHS : K * (X : ℝ) ^ δ ≤ 1 / (4 * (p : ℝ) * ((m : ℝ) + 1)) * ((n ^ 2 : ℕ) : ℝ) := by
      have hn_sq_lo : c ^ 2 * ((X : ℝ) ^ (1 + δ) * (X : ℝ) ^ δ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
        have h1 : (c * (X : ℝ) ^ (1 / 2 + δ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn_lo 2
        have h2 : ((X : ℝ) ^ (1 / 2 + δ)) ^ 2 = (X : ℝ) ^ (1 + δ) * (X : ℝ) ^ δ := by
          rw [sq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          ring_nf
        push_cast
        calc
          c ^ 2 * ((X : ℝ) ^ (1 + δ) * (X : ℝ) ^ δ)
            = (c * (X : ℝ) ^ (1 / 2 + δ)) ^ 2 := by rw [mul_pow, h2]
          _ ≤ (n : ℝ) ^ 2 := h1
      have hp_denom : 4 * (p : ℝ) * ((m : ℝ) + 1) ≤ 4 * (C * (X : ℝ) ^ (1 + δ)) * ((m : ℝ) + 1) := by
        have : (0 : ℝ) ≤ ((m : ℝ) + 1) := by positivity
        nlinarith
      calc
        K * (X : ℝ) ^ δ
          = (c ^ 2 * ((X : ℝ) ^ (1 + δ) * (X : ℝ) ^ δ)) /
              (4 * (C * (X : ℝ) ^ (1 + δ)) * ((m : ℝ) + 1)) := by
            dsimp only [K]
            have hne : (X : ℝ) ^ (1 + δ) ≠ 0 := ne_of_gt hX1d_pos
            field_simp
        _ ≤ ((n ^ 2 : ℕ) : ℝ) / (4 * (p : ℝ) * ((m : ℝ) + 1)) := by
            exact div_le_div₀ (by positivity) hn_sq_lo (by positivity) hp_denom
        _ = 1 / (4 * (p : ℝ) * ((m : ℝ) + 1)) * ((n ^ 2 : ℕ) : ℝ) := by
            rw [one_div_mul_eq_div]
    exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hAB_lt hRHS)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      have : 2 < p := lt_of_le_of_lt hX2 hXp
      have : 2 ≤ p := le_of_lt this
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hdenom_pos : (0 : ℝ) < 4 * (p : ℝ) * ((m : ℝ) + 1) := by positivity
    rw [← sub_pos]
    have hcalc : (1 : ℝ) - ((p : ℝ) * (1 / (4 * (p : ℝ) * ((m : ℝ) + 1))) * (m : ℝ) + 1 / (p : ℝ)) =
        ((3 * (p : ℝ) - 4) * (m : ℝ) + 4 * ((p : ℝ) - 1)) / (4 * (p : ℝ) * ((m : ℝ) + 1)) := by
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hcalc]
    have hnum_pos : (0 : ℝ) < (3 * (p : ℝ) - 4) * (m : ℝ) + 4 * ((p : ℝ) - 1) := by
      nlinarith
    exact div_pos hnum_pos hdenom_pos

end MixPow.Hash

end

/- HashSelect -/
section

/-! One affine hash sequence for the entire projected coordinate ring. -/

namespace MixPow.Hash
open Filter Finset BLLarge MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical

variable {T : Finset (Index → ℚ)} {X p : ℕ}

private theorem size_le (hb : ∀ x ∈ T, ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ x i = n)
    (hi : Set.InjOn (fun x : Index → ℚ => x none) T) : T.card ≤ X := by
  let f := fun x : Index → ℚ => x none
  have hs : T.image f ⊆ (Icc 1 X).image (Nat.cast : ℕ → ℚ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨n,hl,hu,he⟩ := hb x hx none
    exact mem_image.mpr ⟨n,mem_Icc.mpr ⟨hl,hu⟩,he.symm⟩
  have hcard := (card_le_card hs).trans card_image_le
  rwa [card_image_iff.mpr hi, Nat.card_Icc, Nat.add_sub_cancel] at hcard

private theorem key_inj (h : X < p)
    (hb : ∀ x ∈ T, ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ x i = n)
    (hi : Set.InjOn (fun x : Index → ℚ => x none) T) :
    Set.InjOn (key p) ↑(T ×ˢ T : Finset _) := by
  have h₁ : Set.InjOn (fun x : Index → ℚ => ((x none).num : ZMod p)) T := by
    intro x hx y hy he
    obtain ⟨m,_,hm,em⟩ := hb x hx none
    obtain ⟨n,_,hn,en⟩ := hb y hy none
    have hval := congrArg ZMod.val he
    simp only [em,en,Rat.num_natCast, Int.cast_natCast, ZMod.val_natCast_of_lt (hm.trans_lt h),
      ZMod.val_natCast_of_lt (hn.trans_lt h)] at hval
    exact hi hx hy (em.trans ((congrArg Nat.cast hval).trans en.symm))
  intro z hz w hw he
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  obtain ⟨hx',hy'⟩ := mem_product.mp hw
  exact Prod.ext (h₁ hx hx' (congrArg Prod.fst he)) (h₁ hy hy' (congrArg Prod.snd he))

private theorem pair_coords (s : Finset Index)
    (hb : ∀ x ∈ T, ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ x i = n)
    (w : (Index → ℚ) × (Index → ℚ)) (hw : w ∈ T ×ˢ T) (i : Fin 2 × ↥s) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ flatten w (i.1,i.2.val) = n := by
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  rcases i with ⟨j,i⟩
  fin_cases j
  · exact hb w.1 hx i.val
  · exact hb w.2 hy i.val

theorem hashed_dense {l : Ultrafilter ℕ} {X p : ℕ → ℕ} {δ C : ℝ}
    {T : ℕ → Finset (Index → ℚ)} {s : Finset Index}
    (hδ : 0 < δ) (hC : 0 < C) (hx : Tendsto X (l : Filter ℕ) atTop)
    (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    (hd : BLBasisPick.Dense (points l T) s)
    (hb : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, ∀ i, ∃ n : ℕ,
      1 ≤ n ∧ n ≤ X k ∧ x i = n)
    (hi : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (T k))
    (hp : ∀ᶠ k in (l : Filter ℕ), (p k).Prime ∧
      (X k : ℝ)^(1+δ) < p k ∧ (p k : ℝ) ≤ C * (X k : ℝ)^(1+δ)) :
    ∃ a : ∀ k, ZMod (p k) × ZMod (p k) × ZMod (p k),
      (∀ᶠ k in (l : Filter ℕ), (a k).2.1 ≠ 0) ∧
      ∀ P : MvPolynomial (Fin 2 × ↥s) (K l),
        (∀ z ∈ points l (MixPow.Hash.hits T p a),
          eval (fun i => z (i.1,i.2.val)) P = 0) → P = 0 := by
  let π := fun i : Fin 2 × ↥s => (i.1,i.2.val)
  refine choose_dense (α := fun k => ZMod (p k) × ZMod (p k) × ZMod (p k))
    hx π (fun k => hitSet (T k) (p k)) (fun _ a => a.2.1 ≠ 0) ?_
  intro D
  have hz := ht.pair_zeros hl hx hd D
  obtain ⟨c,hc,hh⟩ := hl
  have hbudget := hx.eventually (budget hδ hc hC D (Fintype.card (Mon (Fin 2 × ↥s) D)))
  filter_upwards [hz, hbudget, hh, hb, hi, hp, hx.eventually (eventually_ge_atTop 1)]
    with k hzero hbud hn hcoord hinj hprime hX
  obtain ⟨hpk,hlo,hhi⟩ := hprime
  obtain ⟨hlt,_,hsize,θ,hθ,hlog,hpay⟩ := hbud _ _ hn (size_le hcoord hinj) hlo hhi
  let : Fact (p k).Prime := ⟨hpk⟩
  exact choose_stage (D := D) π hX (pair_coords s hcoord) (key_inj hlt hcoord hinj)
    hzero hsize hθ hlog hpay

end MixPow.Hash

end

/- HashPrepare -/
section

/-! Apply BLPrime.avoid from PolynomialTripleCollisions.Grid before
choosing the pair hash. Rounding the desired prime scale down preserves
its strict lower bound and the retained half has the original ideal. -/

namespace MixPow.Hash
open Filter Finset BLLarge MvPolynomial
open scoped Classical

private theorem avoid_scale {X C : ℕ} {δ : ℝ} (hx : 1 < X) (hδ : 0 < δ)
    (T : Finset (Index → ℚ)) (D : (Index → ℚ) → ℤ)
    (hD : ∀ x ∈ T, D x ≠ 0 ∧ (D x).natAbs ≤ X^C) :
    ∃ p : ℕ, p.Prime ∧ (X:ℝ)^(1+δ) < p ∧ (p:ℝ) ≤ 2^(2*C+1) * (X:ℝ)^(1+δ) ∧
      T.card ≤ 2 * (T.filter fun x => ¬(p:ℤ) ∣ D x).card := by
  let H := ⌊(X:ℝ)^(1+δ)⌋₊
  have hX : (1:ℝ) < X := by exact_mod_cast hx
  have hXH : X ≤ H := Nat.le_floor (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX.le (show (1:ℝ) ≤ 1+δ by linarith))
  have hH : 1 < H := hx.trans_le hXH
  have hpow : 0 ≤ (X:ℝ)^(1+δ) := by positivity
  obtain ⟨p,hp,hlo,hhi,hrest⟩ := BLPrime.avoid (C := C) hH T D
    (fun x hx => (hD x hx).1) (fun x hx => (hD x hx).2.trans (Nat.pow_le_pow_left hXH C))
  refine ⟨p,hp,?_,?_,hrest⟩
  · exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show H+1 ≤ p from hlo))
  · exact (show (p:ℝ) ≤ 2^(2*C+1) * H by exact_mod_cast hhi).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hpow) (by positivity))

private theorem valid_coord {X : ℕ} {x : Index → ℚ} (h : Valid X x) (i : Index) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ x i = n := by
  obtain ⟨n,a,b,hn,hnX,hr,rfl⟩ := h
  rcases i with _ | (i | i)
  · exact ⟨n,hn,hnX,rfl⟩
  · refine ⟨a i,hr.ha i,?_,rfl⟩
    have hp : a i ≤ a i ^ 2 := Nat.le_self_pow (by decide) _
    have := hr.eqn i
    omega
  · refine ⟨b i,hr.hb i,?_,rfl⟩
    have hp : b i ≤ b i ^ 3 := Nat.le_self_pow (by decide) _
    have := hr.eqn i
    omega

private theorem dense_of_ideal {l : Ultrafilter ℕ}
    {T U : ℕ → Finset (Index → ℚ)} {s : Finset Index}
    (hd : BLBasisPick.Dense (points l T) s)
    (he : ideal l U = ideal l T) : BLBasisPick.Dense (points l U) s := by
  intro P hP
  have hu : rename Subtype.val P ∈ ideal l U := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    change eval z (rename Subtype.val P) = 0
    rw [eval_rename]
    exact hP z hz
  rw [he] at hu
  apply hd
  intro z hz
  have h : eval z (rename Subtype.val P) = 0 := mem_vanishingIdeal_iff.mp hu z hz
  rw [eval_rename] at h
  exact h

private theorem nat_key {p X : ℕ} {x : Index → ℚ} (h : Valid X x) :
    ((x none).num.natAbs : ZMod p) = (x none).num := by
  obtain ⟨n,_,_,hn⟩ := valid_coord h none
  simp [hn]

private theorem congruence {p X : ℕ} [NeZero p]
    {a : ZMod p × ZMod p × ZMod p} {x y : Index → ℚ}
    (hx : Valid X x) (hy : Valid X y)
    (h : a.1 + a.2.1 * (x none).num + a.2.2 * (y none).num = 0) :
    p ∣ a.1.val + a.2.1.val * (x none).num.natAbs + a.2.2.val * (y none).num.natAbs := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, nat_key hx, nat_key hy]
  exact h

theorem prepare {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ}
    {T : ℕ → Finset (Index → ℚ)} {s : Finset Index}
    {D : ℕ → (Index → ℚ) → ℤ} {C : ℕ}
    (hδ : 0 < δ) (hx : Tendsto X (l : Filter ℕ) atTop)
    (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    (hd : BLBasisPick.Dense (points l T) s)
    (hi : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (T k))
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Valid (X k) x)
    (hD : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k,
      D k x ≠ 0 ∧ (D k x).natAbs ≤ (X k)^C) :
    ∃ (p l₀ l₁ l₂ : ℕ → ℕ) (C' : ℝ) (S : ℕ → Finset (Fin 2 × Index → ℚ)),
      0 < C' ∧
      (∀ᶠ k in (l : Filter ℕ), (p k).Prime ∧
        (X k : ℝ)^(1+δ) < p k ∧ (p k : ℝ) ≤ C' * (X k : ℝ)^(1+δ) ∧
        l₀ k < p k ∧ l₁ k < p k ∧ l₂ k < p k ∧ ¬p k ∣ l₁ k ∧
        ∀ w ∈ S k, (∀ j, (fun i => w (j,i)) ∈ T k ∧
          ¬(p k:ℤ) ∣ D k (fun i => w (j,i))) ∧
          p k ∣ l₀ k + l₁ k * (w (0,none)).num.natAbs + l₂ k * (w (1,none)).num.natAbs) ∧
      ∀ P : MvPolynomial (Fin 2 × ↥s) (K l),
        (∀ z ∈ points l S, eval (fun i => z (i.1,i.2.val)) P = 0) → P = 0 := by
  have hprime : ∀ᶠ k in (l : Filter ℕ), ∃ p : ℕ, p.Prime ∧
      (X k : ℝ)^(1+δ) < p ∧ (p:ℝ) ≤ 2^(2*C+1) * (X k : ℝ)^(1+δ) ∧
      (T k).card ≤ 2 * ((T k).filter fun x => ¬(p:ℤ) ∣ D k x).card := by
    filter_upwards [hx.eventually (eventually_gt_atTop 1), hD] with k hk he
    exact avoid_scale hk hδ (T k) (D k) he
  obtain ⟨p,hp⟩ := hprime.choice
  let U := fun k => (T k).filter fun x => ¬(p k:ℤ) ∣ D k x
  have hs (k : ℕ) : U k ⊆ T k := filter_subset _ _
  have hs' : ∀ᶠ k in (l : Filter ℕ), U k ⊆ T k := Eventually.of_forall hs
  have hl' : DenseSize l X δ U := hl.of_le_double (hp.mono fun _ h => h.2.2.2)
  have hd' := dense_of_ideal hd (ht U hs' hl')
  have hi' : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (U k) :=
    hi.mono fun k h => h.mono (hs k)
  have hb : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ U k, ∀ i, ∃ n : ℕ,
      1 ≤ n ∧ n ≤ X k ∧ x i = n :=
    hv.mono fun k h x hw => valid_coord (h x (hs k hw))
  have hC : 0 < (2:ℝ)^(2*C+1) := by positivity
  obtain ⟨a,ha,hden⟩ := hashed_dense (p:=p) hδ hC hx (ht.restrict hs' hl') hl' hd' hb hi'
    (hp.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  refine ⟨p,fun k => (a k).1.val, fun k => (a k).2.1.val, fun k => (a k).2.2.val,
    (2:ℝ)^(2*C+1), MixPow.Hash.hits U p a, hC, ?_, hden⟩
  filter_upwards [hp, ha, hv] with k hk hne hvalid
  let : NeZero (p k) := ⟨hk.1.ne_zero⟩
  have hnd : ¬ p k ∣ (a k).2.1.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact hne
  refine ⟨hk.1,hk.2.1,hk.2.2.1, (a k).1.val_lt, (a k).2.1.val_lt,
    (a k).2.2.val_lt, hnd, ?_⟩
  intro w hw
  obtain ⟨hw',he⟩ := mem_hits.mp hw
  refine ⟨fun j => mem_filter.mp (hw' j),?_⟩
  exact congruence (a := a k) (hvalid _ (hs k (hw' 0))) (hvalid _ (hs k (hw' 1))) he

end MixPow.Hash

end
