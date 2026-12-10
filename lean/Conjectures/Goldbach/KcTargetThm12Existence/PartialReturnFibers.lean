import Conjectures.Goldbach.KcTargetThm12Existence.PartialReturnCoordinates
import Conjectures.Goldbach.KcTargetThm12Existence.AffineBox

-- From PartialReturnBox.
section

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

/-- C.8 for one fixed departing factor and returning product. All source and
target positions use the coordinates and good-state test of the moment model. -/
theorem matched_return_box_weight {u : Vertex} (hu : u ∈ P.states) (z : P.Memory)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) (S : Finset Vertex) {d Z : ℕ} (hZ : 0 < Z)
    (hH : 4 ≤ P.H) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y) (hs : 0 < P.s)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧ divisor u v = d ∧
      P.partProd u v I = Z ∧ ∀ i ∈ I, P.matchesLine u z v i)
    {E : ℝ} (h1Z : 1 / (Z : ℝ) ≤ E) (hZY : (Z : ℝ) / P.Y ≤ 4 * E) :
    (S.card : ℝ) * ((Z : ℝ) / P.Y) ≤
      4 * (10 ^ 12 + 1) * (E + (P.Y : ℝ) ^ (-1 / 5 : ℝ)) := by
  have hZr : 0 < (Z : ℝ) := by exact_mod_cast hZ
  have hE : 0 ≤ E := (one_div_pos.mpr hZr).le.trans h1Z
  have hYr : 1 ≤ (P.Y : ℝ) := by exact_mod_cast hY
  obtain rfl | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨hv₀s, hv₀a, hv₀raw, hv₀d, hv₀Z, hv₀line⟩ := hS v₀ hv₀
  let b₀ := departing u v₀
  have hb₀ : b₀ ∈ P.divisors u.2 := (P.admissible_divisor hu hv₀a).1
  have hd₀ : u.2 / b₀ = d :=
    (Nat.div_div_self (Nat.gcd_dvd_left u.2 v₀.2) (P.state_props hu).2.1).trans hv₀d
  have hd1 : 1 ≤ d := hD.trans (hv₀d ▸ hv₀a.2.2.1)
  have hdNZ : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let α : ℝ := (d : ℝ) * rrel P.r u.1
  have hgood (l : ℕ) (hl : l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ (1 / 5 : ℝ)⌋₊) :
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α) := by
    have he := (P.state_props hu).2.2.2.2.1 b₀ hb₀ l hl
    rw [hd₀] at he
    simpa only [α, mul_assoc] using he
  obtain ⟨a, b, c, e, had, A, B, hA, hB, hAB, hbox⟩ := lattice_box P.Y hY α hgood
  let L (v : Vertex) : ℤ × ℤ := (det u.1 v.1 / (d : ℤ), coord u.1 v.1)
  let f (v : Vertex) := (a * (L v).1 + b * (L v).2, c * (L v).1 + e * (L v).2)
  have hdZ : Z.Coprime d := by
    have hc := (P.matched_returns_residue hH hu hv₀s hv₀s hv₀a hv₀a
      hv₀raw hv₀raw z hI hv₀Z hv₀Z hv₀line hv₀line).2.1
    exact hc.coprime_dvd_right (hv₀d ▸ Nat.gcd_dvd_left u.2 v₀.2)
  have hdDet (v : Vertex) (hv : v ∈ S) : (d : ℤ) ∣ det u.1 v.1 :=
    (hS v hv).2.2.2.1 ▸ (hS v hv).2.1.2.2.2.2
  have hLmul (v : Vertex) (hv : v ∈ S) : (L v).1 * (d : ℤ) = det u.1 v.1 :=
    Int.ediv_mul_cancel (hdDet v hv)
  have hτ (v : Vertex) (hv : v ∈ P.states) :
      1 ≤ P.s * tau P.r v.1 ∧ P.s * tau P.r v.1 ≤ 16 := by
    have hw := (Finset.mem_filter.mp (P.state_props hv).2.2.1).2
    exact ⟨hw.2.1, hw.2.2.1⟩
  have hsmall (v : Vertex) (hv : v ∈ S) : |((L v).1 : ℝ)| ≤ 17280 * (P.Y : ℝ) := by
    obtain ⟨hvs, hva, hvr, hvd, _, _⟩ := hS v hv
    have har := P.allowed_arithmetic hH hu hvs hva
    let av := incoming u v
    let bv := departing u v
    have hall : av ∈ Finset.Icc P.Y (4 * P.Y) := (Finset.mem_filter.mp hva.2.1).1
    have hbll : bv ∈ Finset.Icc P.Y (4 * P.Y) := (Finset.mem_filter.mp hva.1).1
    have heq : (L v).1 = (av : ℤ) - (bv : ℤ) := by
      apply mul_right_cancel₀ hdNZ
      rw [hLmul v hv]
      change det u.1 v.1 = (v.2 : ℤ) - (u.2 : ℤ) at hvr
      rw [hvr, har.2.2.2.1, har.2.2.2.2, hvd]
      push_cast
      ring
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp hall
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hbll
    have ha₁r : (P.Y : ℝ) ≤ av := by exact_mod_cast ha₁
    have ha₂r : (av : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast ha₂
    have hb₁r : (P.Y : ℝ) ≤ bv := by exact_mod_cast hb₁
    have hb₂r : (bv : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast hb₂
    rw [heq, Int.cast_sub, abs_le]
    push_cast
    constructor <;> linarith
  have hfBox (v : Vertex) (hv : v ∈ S) : |(f v).1| ≤ (A : ℤ) ∧ |(f v).2| ≤ (B : ℤ) := by
    have hvτ := hτ v (hS v hv).1
    have huτ := hτ u hu
    have he := tau_ratio (P.state_props hu).1 hs huτ.1 huτ.2 hvτ.1 hvτ.2
    rw [← hLmul v hv] at he
    have hratio : ((L v).2 : ℝ) + ((L v).1 : ℝ) * α ∈ Set.Icc (1 / 16 : ℝ) 16 := by
      simpa only [α, L, Int.cast_mul, Int.cast_natCast, mul_assoc] using he
    exact hbox (L v).1 (L v).2 (hsmall v hv) hratio.1 hratio.2
  have hfmod (v : Vertex) (hv : v ∈ S) :
      Int.ModEq (Z : ℤ) (f v).1 (f v₀).1 ∧ Int.ModEq (Z : ℤ) (f v).2 (f v₀).2 := by
    obtain ⟨hvs, hva, hvr, _, hvZ, hvline⟩ := hS v hv
    obtain ⟨_, _, h₁, h₂⟩ := P.matched_returns_residue hH hu hvs hv₀s hva hv₀a hvr hv₀raw
      z hI hvZ hv₀Z hvline hv₀line
    obtain ⟨hℓ, hh⟩ := KCSevenMinor.lattice_coords_modEq hZ hdZ (hdDet v hv) (hdDet v₀ hv₀) h₁ h₂
    exact ⟨(hℓ.mul_left a).add (hh.mul_left b), (hℓ.mul_left c).add (hh.mul_left e)⟩
  have hfInj : Set.InjOn f (S : Set Vertex) := by
    intro v hv v' hv' h
    have he := LATOP_unimod_injective had h
    have hdet : det u.1 v.1 = det u.1 v'.1 :=
      (hLmul v hv).symm.trans ((congrArg (fun q : ℤ × ℤ => q.1 * (d : ℤ)) he).trans (hLmul v' hv'))
    have hpos : v.1 = v'.1 :=
      coord_injective (P.state_props hu).1 (congrArg Prod.snd he) hdet
    have hr := (hS v hv).2.2.1
    have hr' := (hS v' hv').2.2.1
    change det u.1 v.1 = (v.2 : ℤ) - (u.2 : ℤ) at hr
    change det u.1 v'.1 = (v'.2 : ℤ) - (u.2 : ℤ) at hr'
    exact Prod.ext hpos (by omega)
  have hBr : (B : ℝ) ≤ 10 ^ 12 * (P.Y : ℝ) ^ (4 / 5 : ℝ) :=
    hB.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hYr (by norm_num)) (by norm_num))
  have hYpos : 0 < (P.Y : ℝ) := by linarith
  have hc := KCSevenMinor.card_box_return_weight (S.image f) A B Z hZ
    ((f v₀).1 % (Z : ℤ)) ((f v₀).2 % (Z : ℤ)) (fun p hp => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(hfBox v hv).1, (hfBox v hv).2, (hfmod v hv).1, (hfmod v hv).2⟩)
    hYpos (by norm_num) hA hBr hAB h1Z hZY
  simpa only [Finset.card_image_of_injOn hfInj] using hc

end

end KcThm26.CM.MomentParams

end

-- From PartialReturnFibers.
section

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

def matchedReturningTargets (u : Vertex) (z : P.Memory) (I : Finset ℕ) : Finset Vertex :=
  P.states.filter (fun v => P.allowed u v ∧ rawDet u v ∧ P.returnIndices u z v = I ∧
    ∀ i ∈ I, P.matchesLine u z v i)

def returnedProducts (z : P.Memory) (I : Finset ℕ) : Finset ℕ :=
  (I.pi fun _ => P.stored z).image (fun g => ∏ j : I, g j.val j.property)

private theorem returnedProducts_card (z : P.Memory) (I : Finset ℕ) :
    (P.returnedProducts z I).card ≤ (P.support z).card ^ I.card := by
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_pi, Finset.prod_const, P.stored_card])

private theorem returnedProducts_mem (z : P.Memory) {I : Finset ℕ} {u v : Vertex}
    (h : P.returnIndices u z v = I) :
    P.partProd u v I ∈ P.returnedProducts z I := by
  let f := P.incomingFactor u v
  let g (i : ℕ) (_ : i ∈ I) := f i
  refine Finset.mem_image.mpr ⟨g, Finset.mem_pi.mpr (fun i hi => ?_), ?_⟩
  · have hi' : i ∈ P.returnIndices u z v := by rwa [h]
    exact (P.stored_iff z _).mpr (Finset.mem_filter.mp hi').2
  · exact Finset.prod_coe_sort I f

private theorem partProd_split {u v : Vertex} (ha : P.allowed u v) {I : Finset ℕ} (hI : I ⊆ P.Jp) :
    P.partProd u v I * P.partProd u v (P.Jp \ I) = incoming u v := by
  unfold partProd
  rw [mul_comm, Finset.prod_sdiff hI]
  exact (factors_spec (Finset.mem_filter.mp ha.2.1).2).2.symm

private theorem exp_firstScale_le_partProd {u v : Vertex} (ha : P.allowed u v)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) (hIn : I.Nonempty) :
    Real.exp P.firstScale ≤ (P.partProd u v I : ℝ) := by
  obtain ⟨i, hi⟩ := hIn
  have hf := (factors_spec (Finset.mem_filter.mp ha.2.1).2).1
  have hpos : 0 < P.partProd u v I := Finset.prod_pos (fun j hj => (hf j (hI hj)).1.pos)
  have hmark : Real.exp (P.logScale i) < (P.incomingFactor u v i : ℝ) := (hf i (hI hi)).2.2.1
  exact ((Real.exp_le_exp.mpr (P.firstScale_le (hI hi))).trans hmark.le).trans
    (by exact_mod_cast Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (P.incomingFactor u v) hi))

/-- The matched part of a row with a proper nonempty returning set. Grouping by
the cofactor and the returning product accounts for the memory choices in C.8. -/
theorem matchedReturning_sum (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hD : 1 ≤ P.D) (hY : 1 ≤ P.Y)
    {u : Vertex} (hu : u ∈ P.states) (hs : 0 < P.s) (z : P.Memory) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) (hIn : I.Nonempty) (hOut : (P.Jp \ I).Nonempty) :
    ∑ v ∈ P.matchedReturningTargets u z I, P.rowMass u z v ≤
      P.candidateBound u z I * ((3 : ℝ) ^ P.k * (4 * (10 ^ 12 + 1)) *
        (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-1 / 5 : ℝ))) := by
  let S := P.matchedReturningTargets u z I
  let W := P.cofactors u.2 ×ˢ P.returnedProducts z I
  let key (v : Vertex) := (divisor u v, P.partProd u v I)
  let E := Real.exp (-P.firstScale)
  let F := 4 * ((10 : ℝ) ^ 12 + 1) * (E + (P.Y : ℝ) ^ (-1 / 5 : ℝ))
  have hYr : 0 < (P.Y : ℝ) := by exact_mod_cast (show 0 < P.Y by omega)
  have hmap (v : Vertex) (hv : v ∈ S) : key v ∈ W := by
    have h := (Finset.mem_filter.mp hv).2
    exact Finset.mem_product.mpr ⟨(P.admissible_divisor hu h.1).2, P.returnedProducts_mem z h.2.2.1⟩
  have hfiber (p : ℕ × ℕ) (_ : p ∈ W) :
      ∑ v ∈ S.filter (fun v => key v = p), P.rowMass u z v ≤ (3 : ℝ) ^ P.k * F := by
    let U := S.filter (fun v => key v = p)
    obtain hU | ⟨v₀, hv₀⟩ := U.eq_empty_or_nonempty
    · change ∑ v ∈ U, P.rowMass u z v ≤ _
      rw [hU, Finset.sum_empty]
      unfold F E
      positivity
    have hUs (v : Vertex) (hv : v ∈ U) :
        v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧ divisor u v = p.1 ∧
          P.partProd u v I = p.2 ∧ ∀ i ∈ I, P.matchesLine u z v i := by
      obtain ⟨hvS, hvkey⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvs, hva, hvr, _, hline⟩ := Finset.mem_filter.mp hvS
      exact ⟨hvs, hva, hvr, congrArg Prod.fst hvkey, congrArg Prod.snd hvkey, hline⟩
    have hZlo : Real.exp P.firstScale ≤ (p.2 : ℝ) := by
      rw [← (hUs v₀ hv₀).2.2.2.2.1]
      exact P.exp_firstScale_le_partProd (hUs v₀ hv₀).2.1 hI hIn
    have hZr : 0 < (p.2 : ℝ) := (Real.exp_pos _).trans_le hZlo
    let T₀ := P.partProd u v₀ (P.Jp \ I)
    have hTlo : Real.exp P.firstScale ≤ (T₀ : ℝ) :=
      P.exp_firstScale_le_partProd (hUs v₀ hv₀).2.1 Finset.sdiff_subset hOut
    have hTr : 0 < (T₀ : ℝ) := (Real.exp_pos _).trans_le hTlo
    have heq : p.2 * T₀ = incoming u v₀ := by
      rw [← (hUs v₀ hv₀).2.2.2.2.1]
      exact P.partProd_split (hUs v₀ hv₀).2.1 hI
    have hb : p.2 * T₀ ≤ 4 * P.Y := by
      rw [heq]
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hUs v₀ hv₀).2.1.2.1).1).2
    have h1Z : 1 / (p.2 : ℝ) ≤ E := by
      dsimp only [E]
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hZlo
    have hZY : (p.2 : ℝ) / P.Y ≤ 4 * E := by
      calc
        _ ≤ 4 / (T₀ : ℝ) := (div_le_div_iff₀ hYr hTr).mpr (by exact_mod_cast hb)
        _ = 4 * (1 / (T₀ : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          dsimp only [E]
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) hTlo) (by norm_num)
    have hcount : (U.card : ℝ) * ((p.2 : ℝ) / P.Y) ≤ F :=
      P.matched_return_box_weight hu z hI U (by exact_mod_cast hZr) hH hD hY hs hUs h1Z hZY
    have hmass (v : Vertex) (hv : v ∈ U) :
        P.rowMass u z v ≤ (3 : ℝ) ^ P.k * ((p.2 : ℝ) / P.Y) := by
      obtain ⟨hvS, _⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvs, hva, hvr, hvI, hvline⟩ := Finset.mem_filter.mp hvS
      let Tv := P.partProd u v (P.Jp \ I)
      have hcohort : v ∈ P.cohort u z I Tv :=
        Finset.mem_filter.mpr ⟨hvs, hva, hvI, rfl⟩
      have hT : 0 < (Tv : ℝ) := (Real.exp_pos _).trans_le
        (P.exp_firstScale_le_partProd hva Finset.sdiff_subset hOut)
      have hvsplit : p.2 * Tv = incoming u v := by
        rw [← (hUs v hv).2.2.2.2.1]
        exact P.partProd_split hva hI
      have hYv : P.Y ≤ p.2 * Tv := by
        rw [hvsplit]
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hva.2.1).1).1
      have hone : (1 : ℝ) / Tv ≤ (p.2 : ℝ) / P.Y :=
        (div_le_div_iff₀ hT hYr).mpr (by rw [one_mul]; exact_mod_cast hYv)
      calc
        _ ≤ (3 : ℝ) ^ P.k / Tv := P.cohort_weight z I Tv hcohort hH hJ hu
        _ = (3 : ℝ) ^ P.k * (1 / (Tv : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
    calc
      _ ≤ (U.card : ℝ) * ((3 : ℝ) ^ P.k * ((p.2 : ℝ) / P.Y)) :=
        sum_const_card_bound _ _ (by positivity) le_rfl hmass
      _ = (3 : ℝ) ^ P.k * ((U.card : ℝ) * ((p.2 : ℝ) / P.Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  have hcountW : (W.card : ℝ) ≤ P.candidateBound u z I := by
    unfold W candidateBound
    rw [Finset.card_product]
    exact_mod_cast Nat.mul_le_mul_left (P.cofactors u.2).card (P.returnedProducts_card z I)
  calc
    _ ≤ ∑ p ∈ W, (3 : ℝ) ^ P.k * F := sum_by_fibers S W key (P.rowMass u z) _ hmap hfiber
    _ = (W.card : ℝ) * ((3 : ℝ) ^ P.k * F) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcountW (by unfold F E; positivity)).trans_eq (by
      dsimp only [F, E]
      ring)

end

end KcThm26.CM.MomentParams

end
