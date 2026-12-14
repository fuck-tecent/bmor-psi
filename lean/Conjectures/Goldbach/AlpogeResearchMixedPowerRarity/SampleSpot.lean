import Conjectures.Goldbach.PolynomialTripleCollisions.Grid
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleData
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleDataFrame

/- LocalSpotsFinite -/
section

/-! Local estimates at finite places. We use the rational-place conventions and
the ultrafield embedding of Goldbach-Proofs, PolynomialTripleCollisions.Grid
(Apache-2.0). -/

namespace MixPow.LocalSpots
open Filter NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

variable {l : Ultrafilter ℕ} {h : ℕ → ℝ} {F : Type} [Field F]
  {φ : F →+* BLArith.U l} (L : ArithmeticLimit l h (fun _ => ℚ) φ) (v : L.V)

theorem ne_of_representative {x : F} {X : ℕ → ℚ} (hx : Ultrafield.mk X = φ x)
    (hn : ∀ᶠ k in l, X k ≠ 0) : x ≠ 0 := by
  intro e
  rw [e,map_zero] at hx
  exact Ultrafield.mk_ne_zero.mpr hn hx

private theorem finite_rat {w : Place ℚ} (hw : ¬w.IsInf) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : ℚ, w.abv x = (padicNorm p x : ℝ) := by
  cases w with
  | inf _ => exact (hw rfl).elim
  | fin f =>
    let p := f.resPrime.val
    have hp : p.Prime := f.resPrime.prop
    let : Fact p.Prime := ⟨hp⟩
    let W : PPlace ℚ p := ⟨f, rfl⟩
    refine ⟨p,hp,fun x => ?_⟩
    simpa only [Place.abv_fin, Rat.cast_id, Padic.eq_padicNorm] using W.abv_ratCast x

theorem finite_unit {β : Type} [Finite β] {d : β → ℕ → ℤ} {δ : β → F}
    (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, ¬u.2.IsInf)
    (hd : ∀ j, Ultrafield.mk (fun k => (d j k : ℚ)) = φ (δ j))
    (hg : ∀ᶠ k in l, ∀ r : ℕ, r.Prime → ∃ j, ¬(r:ℤ) ∣ d j k) :
    ∃ j, L.G.abs v (δ j) = 1 := by
  have hv : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, ∃ j, u.2.abv (d j u.1 : ℚ) = 1 := by
    filter_upwards [hf, (L.proj v).eventually hg] with u hu hu'
    obtain ⟨p,hp,h⟩ := finite_rat hu
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨j,hj⟩ := hu' p hp
    exact ⟨j, by rw [h,(padicNorm.int_eq_one_iff _).mpr hj,Rat.cast_one]⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hv
  refine ⟨j, ?_⟩
  by_contra he
  obtain ⟨_, hu, hn⟩ := (hj.and (L.eventual_nonunit v (hd j) he)).exists
  exact hn hu

theorem finite_nat {Z : ℕ → ℕ} {z : F}
    (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, ¬u.2.IsInf)
    (hz : Ultrafield.mk (fun k => (Z k : ℚ)) = φ z) : L.G.abs v z ≤ 1 := by
  apply BLArith.limit_le_one L v hz
  filter_upwards [hf] with u hu
  obtain ⟨p,hp,h⟩ := finite_rat hu
  let : Fact p.Prime := ⟨hp⟩
  rw [h]
  exact_mod_cast padicNorm.of_nat _

theorem choose_prime {p : ℕ → ℕ} {P : F}
    (hp : ∀ᶠ k in l, (p k).Prime) (hP : Ultrafield.mk (fun k => (p k : ℚ)) = φ P) :
    ∃ r : ℕ → ℕ, (∀ k, (r k).Prime) ∧
      Ultrafield.mk (fun k => (r k : ℚ)) = φ P ∧ ∀ᶠ k in l, r k = p k := by
  let r (k : ℕ) := if (p k).Prime then p k else 2
  have he : ∀ᶠ k in l, r k = p k := hp.mono fun _ h => ite_eq_left h
  refine ⟨r,fun k => ?_,?_,he⟩
  · unfold r
    split
    · assumption
    · exact Nat.prime_two
  · rw [← hP,Ultrafield.mk_eq_mk]
    exact he.mono fun _ h => congr_arg Nat.cast h

theorem prime_estimate {p l₀ l₁ l₂ n₀ n₁ : ℕ → ℕ} {P a₀ a₁ a₂ t₀ t₁ : F}
    (hp : ∀ᶠ k in l, (p k).Prime)
    (hP : Ultrafield.mk (fun k => (p k:ℚ)) = φ P)
    (h₀ : Ultrafield.mk (fun k => (l₀ k:ℚ)) = φ a₀)
    (h₁ : Ultrafield.mk (fun k => (l₁ k:ℚ)) = φ a₁)
    (h₂ : Ultrafield.mk (fun k => (l₂ k:ℚ)) = φ a₂)
    (ht₀ : Ultrafield.mk (fun k => (n₀ k:ℚ)) = φ t₀)
    (ht₁ : Ultrafield.mk (fun k => (n₁ k:ℚ)) = φ t₁)
    (ha : ∀ᶠ k in l, ¬p k ∣ l₁ k)
    (hc : ∀ᶠ k in l, p k ∣ l₀ k + l₁ k*n₀ k + l₂ k*n₁ k)
    (hv : L.G.abs v P < 1) :
    L.G.abs v a₁ = 1 ∧ L.G.abs v ((a₀+a₁*t₀+a₂*t₁)/P) ≤ 1 := by
  obtain ⟨r,hr,hr',hrp⟩ := choose_prime hp hP
  constructor
  · apply BLArith.unit_at_prime L hr hr' v hv h₁
    filter_upwards [ha,hrp] with k hk he
    let : Fact (r k).Prime := ⟨hr k⟩
    exact (padicNorm.nat_eq_one_iff _).mpr (he.symm ▸ hk)
  · let q (n : ℕ → ℕ) := fun k => (n k:ℚ)
    have hm : Ultrafield.mk ((q l₀ + q l₁*q n₀ + q l₂*q n₁) / q p) =
        φ ((a₀+a₁*t₀+a₂*t₁)/P) := by
      rw [map_div₀,map_add,map_add,map_mul,map_mul]
      rw [Ultrafield.mk_div,map_add,map_add,map_mul,map_mul]
      unfold q
      rw [hP,h₀,h₁,h₂,ht₀,ht₁]
    apply BLArith.int_at_prime L hr hr' v hv hm
    filter_upwards [hc,hp] with k hk hk'
    obtain ⟨a,ha⟩ := hk
    refine ⟨a, ?_⟩
    change ((l₀ k:ℚ)+l₁ k*n₀ k+l₂ k*n₁ k)/p k = _
    rw [div_eq_iff (by exact_mod_cast hk'.ne_zero),mul_comm ((a:ℤ):ℚ)]
    exact_mod_cast ha

end MixPow.LocalSpots

end

/- LocalSpotsArch -/
section

/-! The logarithmic bound from a real minor. A fixed integer denominator
contributes zero in the scaled limit. -/

namespace MixPow.LocalSpots
open Filter NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open scoped Topology

variable {l : Ultrafilter ℕ} {h : ℕ → ℝ} {F : Type} [Field F]
  {φ : F →+* BLArith.U l} (L : ArithmeticLimit l h (fun _ => ℚ) φ) (v : L.V)

private theorem arch_nat {w : Place ℚ} (hw : w.IsInf) (n : ℕ) :
    w.abv (n : ℚ) = n := by
  cases w with
  | inf f => exact f.map_natCast _
  | fin _ => cases hw

private theorem arch_int {w : Place ℚ} (hw : w.IsInf) (n : ℤ) :
    w.abv (n : ℚ) = |(n:ℝ)| := by
  cases w with
  | inf f => exact (f.map_intCast _).trans (Real.norm_eq_abs _)
  | fin _ => cases hw

private theorem nat_lim {Z : ℕ → ℕ} {z : F}
    (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, u.2.IsInf)
    (hz : Ultrafield.mk (fun k => (Z k : ℚ)) = φ z) :
    Tendsto (fun u : (Σ _ : ℕ, Place ℚ) => Real.log (Z u.1) / L.scl u)
      (L.spot v) (𝓝 (Real.log (L.G.abs v z))) := by
  refine (L.val_lim v hz).congr' ?_
  filter_upwards [hf] with u hu
  rw [arch_nat hu]

private theorem int_lim {D : ℕ → ℤ} {d : F}
    (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, u.2.IsInf)
    (hd : Ultrafield.mk (fun k => (D k : ℚ)) = φ d) :
    Tendsto (fun u : (Σ _ : ℕ, Place ℚ) => Real.log |(D u.1:ℝ)| / L.scl u)
      (L.spot v) (𝓝 (Real.log (L.G.abs v d))) := by
  refine (L.val_lim v hd).congr' ?_
  filter_upwards [hf] with u hu
  rw [arch_int hu]

private theorem const_lim (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, u.2.IsInf)
    (C : ℕ) (hc : 0 < C) :
    Tendsto (fun u : (Σ _ : ℕ, Place ℚ) => Real.log C / L.scl u)
      (L.spot v) (𝓝 0) := by
  have hm : Ultrafield.mk (fun _ => (C:ℚ)) = φ (C:F) := by
    change Ultrafield.mk (C:ℕ → ℚ) = _
    rw [map_natCast,map_natCast]
  have hh := nat_lim L v hf (Z := fun _ => C) hm
  rwa [L.trivial_nat v C hc.ne',Real.log_one] at hh

variable {ι : Type} [Fintype ι]

private theorem scale_log {C X D s : ℝ} {z : ι → ℝ} (hc : 0 < C) (hx : 0 < X)
    (hz : ∀ i, 0 < z i) (hs : 0 < s)
    (hh : 1/C * X^(-(1/2:ℝ)) * ∏ i, z i ≤ |D|) :
    D ≠ 0 ∧ -1/2 * (Real.log X / s) - Real.log C / s ≤
      Real.log |D| / s - ∑ i, Real.log (z i) / s := by
  have hp : 0 < ∏ i, z i := Finset.prod_pos (fun i _ => hz i)
  have hp' : 0 < 1/C * X^(-(1/2:ℝ)) := by positivity
  have h := Real.log_le_log (mul_pos hp' hp) hh
  rw [Real.log_mul hp'.ne' hp.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_div one_ne_zero hc.ne', Real.log_one, Real.log_rpow hx,
    Real.log_prod (fun i _ => (hz i).ne')] at h
  refine ⟨abs_pos.mp ((mul_pos hp' hp).trans_le hh),?_⟩
  rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

theorem arch_estimate {C : ℕ} (hc : 0 < C)
    {X : ℕ → ℕ} {X₀ d : F} {Z : ι → ℕ → ℕ} {z : ι → F} {D : ℕ → ℤ}
    (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, u.2.IsInf)
    (hX : Ultrafield.mk (fun k => (X k : ℚ)) = φ X₀)
    (hd : Ultrafield.mk (fun k => (D k : ℚ)) = φ d)
    (hz : ∀ i, Ultrafield.mk (fun k => (Z i k : ℚ)) = φ (z i))
    (hx : ∀ᶠ k in l, 0 < X k) (hp : ∀ᶠ k in l, ∀ i, 0 < Z i k)
    (hh : ∀ᶠ k in l, 1/(C:ℝ) * (X k:ℝ)^(-(1/2:ℝ)) *
      ∏ i, (Z i k:ℝ) ≤ |(D k:ℝ)|) :
    d ≠ 0 ∧ -1/2 * max (Real.log (L.G.abs v X₀)) 0 ≤
      Real.log (L.G.abs v d) - ∑ i, Real.log (L.G.abs v (z i)) := by
  have hi : ∀ᶠ k in l, ∀ s : ℝ, 0 < s → (D k:ℝ) ≠ 0 ∧
      -1/2 * (Real.log (X k) / s) - Real.log C / s ≤
        Real.log |(D k:ℝ)| / s - ∑ i, Real.log (Z i k) / s := by
    filter_upwards [hx,hp,hh] with k hk hp' hh' s hs
    exact scale_log (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hk)
      (z := fun i => Z i k) (fun i => Nat.cast_pos.mpr (hp' i)) hs hh'
  constructor
  · apply ne_of_representative hd
    filter_upwards [hi] with k hk
    exact_mod_cast (hk 1 one_pos).1
  · have hl := ((nat_lim L v hf hX).const_mul (-1/2)).sub (const_lim L v hf C hc)
    have hr := (int_lim L v hf hd).sub
      (tendsto_finsetSum Finset.univ fun i _ => nat_lim L v hf (hz i))
    rw [sub_zero] at hl
    refine (mul_le_mul_of_nonpos_left (le_max_left _ _) (by norm_num : (-1:ℝ)/2 ≤ 0)).trans
      (le_of_tendsto_of_tendsto hl hr ?_)
    filter_upwards [(L.proj v).eventually hi] with u hu
    exact (hu _ (L.scl_pos u)).2

end MixPow.LocalSpots

end

/- LocalSpots -/
section

/-! Passing from integral representatives to the local column hypotheses.
For zero step we split the ultrafilter according to the type of place.
At a finite place primitivity suffices, with no real-size estimate. -/

namespace MixPow.LocalColumns
open Filter LocalSpots
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

theorem spot_of_arithmetic {l : Ultrafilter ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {E F : IntermediateField ℚ (BLLarge.K l)} (hEF : E ≤ F)
    {p X l₀ l₁ l₂ : ℕ → ℕ} {T : Fin 2 → ι → ℕ → ℕ}
    {Z : Fin 2 → Col → ℕ → ℕ} {D : Fin 2 → ℕ → ℤ}
    {d : Fin 2 → (ι → Col) → ℕ → ℤ}
    (L : ArithmeticLimit l (fun k => Real.log (X k)) (fun _ => ℚ) (BLArith.embed F))
    (v : L.V) (k₀ : ι)
    {P a₀ a₁ a₂ : E} {X₀ : F} {t : Fin 2 → ι → E} {z : Fin 2 → Col → E}
    {Δ : Fin 2 → F} {δ : Fin 2 → (ι → Col) → F}
    (hP : Germ.ofFun (fun k => (p k : ℚ)) = (P : BLLarge.K l))
    (hX : Germ.ofFun (fun k => (X k : ℚ)) = (X₀ : BLLarge.K l))
    (h₀ : Germ.ofFun (fun k => (l₀ k : ℚ)) = (a₀ : BLLarge.K l))
    (h₁ : Germ.ofFun (fun k => (l₁ k : ℚ)) = (a₁ : BLLarge.K l))
    (h₂ : Germ.ofFun (fun k => (l₂ k : ℚ)) = (a₂ : BLLarge.K l))
    (ht : ∀ s i, Germ.ofFun (fun k => (T s i k : ℚ)) = (t s i : BLLarge.K l))
    (hz : ∀ s j, Germ.ofFun (fun k => (Z s j k : ℚ)) = (z s j : BLLarge.K l))
    (hΔ : ∀ s, Germ.ofFun (fun k => (D s k : ℚ)) = (Δ s : BLLarge.K l))
    (hδ : ∀ s J, Germ.ofFun (fun k => (d s J k : ℚ)) = (δ s J : BLLarge.K l))
    (hp : ∀ᶠ k in l, (p k).Prime)
    (hXpos : ∀ᶠ k in l, 0 < X k)
    (hZpos : ∀ᶠ k in l, ∀ s j, 0 < Z s j k)
    (ha : ∀ᶠ k in l, ¬p k ∣ l₁ k)
    (hD : ∀ᶠ k in l, ∀ s, ¬(p k:ℤ) ∣ D s k)
    (hc : ∀ᶠ k in l, p k ∣ l₀ k + l₁ k*T 0 k₀ k + l₂ k*T 1 k₀ k)
    (hg : ∀ᶠ k in l, ∀ s, ∀ r : ℕ, r.Prime → ∃ J, ¬(r:ℤ) ∣ d s J k)
    (hh : ∀ᶠ k in l, ∀ s, ∃ J : ι → Col,
      1/(6:ℝ)^13 * (X k:ℝ)^(-(1/2:ℝ)) * ∏ i, (Z s (J i) k:ℝ) ≤ |(d s J k:ℝ)|) :
    Spot (IntermediateField.inclusion hEF).toRingHom k₀ P X₀ a₀ a₁ a₂ t z Δ δ (L.G.abs v) (L.τ v) := by
  let σ := (IntermediateField.inclusion hEF).toRingHom
  have hP' := BLArith.embed_mk F (x := σ P) hP
  have ht' := fun s i => BLArith.embed_mk F (x := σ (t s i)) (ht s i)
  have hz' := fun s j => BLArith.embed_mk F (x := σ (z s j)) (hz s j)
  have hδ' := fun s J => BLArith.embed_mk F (hδ s J)
  have hzn (s : Fin 2) (j : Col) : z s j ≠ 0 := by
    apply ne_of_representative (BLArith.embed_mk E (hz s j))
    filter_upwards [hZpos] with k hk
    exact_mod_cast (hk s j).ne'
  have hfin (hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, ¬u.2.IsInf) (s : Fin 2) :
      ∃ J, L.G.abs v (δ s J) = 1 ∧ ∀ i, L.G.abs v (σ (z s (J i))) ≤ 1 := by
    obtain ⟨J,hJ⟩ := finite_unit L v hf (hδ' s) (hg.mono fun _ hk => hk s)
    exact ⟨J,hJ,fun i => finite_nat L v hf (hz' s (J i))⟩
  refine ⟨?_, ?_, L.τ_nonneg v, ?_, ?_, fun hu => hfin (L.eventual_fin hu)⟩
  · apply ne_of_representative (BLArith.embed_mk E hP)
    filter_upwards [hp] with k hk
    exact_mod_cast hk.ne_zero
  · intro s
    apply ne_of_representative (BLArith.embed_mk F (hΔ s))
    filter_upwards [hD] with k hk
    exact_mod_cast (show D s k ≠ 0 by
      intro e
      exact hk s (e.symm ▸ dvd_zero _))
  · intro hv
    obtain ⟨hu,hq⟩ := prime_estimate L v hp hP'
      (BLArith.embed_mk F (x := σ a₀) h₀)
      (BLArith.embed_mk F (x := σ a₁) h₁)
      (BLArith.embed_mk F (x := σ a₂) h₂)
      (ht' 0 k₀) (ht' 1 k₀) ha hc hv
    obtain ⟨r,hr,hpr,he⟩ := choose_prime hp hP'
    refine ⟨hu, ?_, ?_, ?_⟩
    · intro s
      apply BLArith.unit_at_prime L hr hpr v hv (BLArith.embed_mk F (hΔ s))
      filter_upwards [he,hD] with k hk hd
      let : Fact (r k).Prime := ⟨hr k⟩
      exact (padicNorm.int_eq_one_iff _).mpr (hk.symm ▸ hd s)
    · rw [map_div₀,map_add,map_add,map_mul,map_mul]
      exact hq
    · intro s i
      apply BLArith.int_at_prime L hr hpr v hv (ht' s i)
      exact Eventually.of_forall fun k => ⟨T s i k, (Int.cast_natCast _).symm⟩
  · intro _ s
    by_cases hf : ∀ᶠ u : (Σ _ : ℕ, Place ℚ) in L.spot v, u.2.IsInf
    · obtain ⟨J,hJ⟩ := Ultrafilter.eventually_exists_iff.mp (hh.mono fun _ hk => hk s)
      obtain ⟨hne,hl⟩ := arch_estimate L v (C := 6^13) (by positivity)
        hf (BLArith.embed_mk F hX) (hδ' s J) (fun i => hz' s (J i)) hXpos
        (hZpos.mono fun _ hk i => hk s (J i)) (by simp only [Nat.cast_pow, Nat.cast_ofNat]; exact hJ)
      exact ⟨J,hne,fun i => hzn s (J i),hl⟩
    · obtain ⟨J,hJ,hj⟩ := hfin (Ultrafilter.eventually_not.mpr hf) s
      have he : δ s J ≠ 0 := by
        intro e
        rw [e,map_zero] at hJ
        exact zero_ne_one hJ
      refine ⟨J,he,fun i => hzn s (J i), ?_⟩
      rw [hJ,Real.log_one]
      exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _)).trans
        (sub_nonneg.mpr (Finset.sum_nonpos fun i _ =>
          Real.log_nonpos ((L.G.abs v).nonneg _) (hj i)))

end MixPow.LocalColumns

end

/- SampleSpot -/
section

/-! Realizing the local hypotheses on a sample by its positive integral coordinates. -/

namespace MixPow
open BLLarge Filter
open OAI.NumberTheory.Vojta.Geometry

private theorem sample_coord {N : ℕ} {x : Index → ℚ} (h : Valid N x) (i : Index) :
    0 < (x i).num.natAbs ∧ ((x i).num.natAbs:ℚ) = x i := by
  obtain ⟨n,a,b,hn,_,hr,rfl⟩ := h
  have he : ∃ m : ℕ, 0 < m ∧ pack n a b i = m := by
    rcases i with _ | (j | j)
    · exact ⟨n,hn,rfl⟩
    · exact ⟨a j,hr.ha j,rfl⟩
    · exact ⟨b j,hr.hb j,rfl⟩
  obtain ⟨m,hm,em⟩ := he
  simp only [em,Rat.num_natCast,Int.natAbs_natCast,hm,and_self]

variable {l : Ultrafilter ℕ} {X p a₀ a₁ a₂ : ℕ → ℕ}
    {hX : Tendsto X (l : Filter ℕ) atTop} {s : Finset Index}
    {x : PairRow (K l)} {f : Eqns ↥s (K l)}
    {C E F : IntermediateField ℚ (K l)}

theorem Sample.spot (S : Sample hX p a₀ a₁ a₂ f x) (hEF : E ≤ F)
    (L : ArithmeticLimit l (fun k => Real.log (X k)) (fun _ => ℚ) (BLArith.embed F))
    (v : L.V) (k₀ : ↥s) (hk : k₀.val = none)
    (hp : ∀ᶠ k in l, (p k).Prime) (h1 : ∀ᶠ k in l, ¬p k ∣ a₁ k)
    {P A₀ A₁ A₂ : E} {X₀ : F} {t : Fin 2 → ↥s → E} {z : Fin 2 → Col → E}
    {D : Fin 2 → F} {Δ : Fin 2 → (↥s → Col) → F}
    (hP : natG l p = (P : K l)) (hXX : natG l X = (X₀ : K l))
    (h₀ : natG l a₀ = (A₀ : K l)) (h₁ : natG l a₁ = (A₁ : K l))
    (h₂ : natG l a₂ = (A₂ : K l))
    (ht : ∀ i j, x (i,j.val) = (t i j : K l))
    (hz : ∀ i j, x (i,some j) = (z i j : K l))
    (hD : ∀ i, intG l (S.D i) = (D i : K l))
    (hΔ : ∀ i J, intG l (S.Δ i J) = (Δ i J : K l)) :
    LocalColumns.Spot (IntermediateField.inclusion hEF).toRingHom k₀ P X₀ A₀ A₁ A₂
      t z D Δ (L.G.abs v) (L.τ v) := by
  let c (i : Fin 2) (j : Index) (k : ℕ) := (S.y k (i,j)).num.natAbs
  have hcoord (i : Fin 2) (j : Index) : natG l (c i j) = x (i,j) := by
    refine Eq.trans ?_ (congrFun S.lift (i,j))
    apply Germ.coe_eq.mpr
    filter_upwards [S.valid] with k hv
    exact (sample_coord (hv i) j).2
  refine LocalColumns.spot_of_arithmetic hEF L v k₀
    (T := fun i j => c i j.val) (Z := fun i j => c i (some j))
    (D := S.D) (d := S.Δ)
    hP hXX h₀ h₁ h₂ (fun i j => (hcoord i j.val).trans (ht i j))
    (fun i j => (hcoord i (some j)).trans (hz i j)) hD hΔ hp
    (hX.eventually (eventually_gt_atTop 0)) ?_ h1 S.prime ?_ S.cop ?_
  · filter_upwards [S.valid] with k hv i j
    exact (sample_coord (hv i) (some j)).1
  · rw [hk]
    exact S.cong
  · filter_upwards [S.valid,S.high] with k hv hh i
    obtain ⟨J,hJ⟩ := hh i
    refine ⟨J, ?_⟩
    have he (j : Col) : (c i (some j) k:ℝ) = ((side (S.y k) i (some j) : ℚ) : ℝ) := by
      rw [← Rat.cast_natCast, show (c i (some j) k:ℚ) = side (S.y k) i (some j) from
        (sample_coord (hv i) (some j)).2]
    simp only [he]
    exact hJ

theorem sample_spot (W : Params hX p a₀ a₁ a₂ f C)
    (hp : ∀ᶠ k in l, (p k).Prime) (h1 : ∀ᶠ k in l, ¬p k ∣ a₁ k)
    (k₀ : ↥s) (hk : k₀.val = none) (S : Sample hX p a₀ a₁ a₂ f x)
    (hCE : C ≤ E) (hEF : E ≤ F) (y : PairRow E) (hy : ∀ i, (y i : K l) = x i)
    {X₀ : F} {D : Fin 2 → F} {Δ : Fin 2 → (↥s → Col) → F}
    (hXX : natG l X = (X₀ : K l))
    (hD : ∀ i, intG l (S.D i) = (D i : K l))
    (hΔ : ∀ i J, intG l (S.Δ i J) = (Δ i J : K l))
    (L : ArithmeticLimit l (fun k => Real.log (X k)) (fun _ => ℚ) (BLArith.embed F))
    (v : L.V) :
    LocalColumns.Spot (IntermediateField.inclusion hEF).toRingHom k₀
      ⟨_,hCE W.hP⟩ X₀ ⟨_,hCE W.h₀⟩ ⟨_,hCE W.h₁⟩ ⟨_,hCE W.h₂⟩
      (fun i => proj s (side y i)) (fun i => cols (side y i)) D Δ (L.G.abs v) (L.τ v) :=
  S.spot hEF L v k₀ hk hp h1 rfl hXX rfl rfl rfl
    (fun i j => (hy (i,j.val)).symm) (fun i j => (hy (i,some j)).symm) hD hΔ

end MixPow

end
