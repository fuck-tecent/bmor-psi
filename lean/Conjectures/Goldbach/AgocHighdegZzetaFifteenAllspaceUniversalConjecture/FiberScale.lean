import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.FiberGrid

/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- FiberMassBound
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

variable {n : ℕ} [Fintype (Γ n)] (hl : principalGrid n ≤ spanI q.modulus)
    (hI : I ⊆ q.D) [∀ i : I, Fact i.val.Prime]

set_option maxHeartbeats 700000 in
theorem probe_return
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (i : Fin 5)
    {W : ℝ} (hW : 0 ≤ W) (hst : q.stableBound n W)
    {G : Type*} [CommGroup G] [Fintype G]
    (π : ∀ j : I, G →* (ZMod j.val)ˣ)
    (hstable : ∀ e ∈ unitRayGroup m, ∃ g : G, ∀ j : I,
      halfProject hI j (splitTuple q.φ e) = (π j g : ZMod j.val))
    (d : ∀ j : I, ZMod j.val) (hd : ∀ j, d j ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ j, B ≤ (Nat.card (π j).range : ℝ)) :
    (∑ y ∈ fiberUnits (fun j : I => ZMod j.val),
      fiberMass (q.probe hl hI) (q.probeShift hI i) (fun a => (q.F n i a : ℂ)) y *
        fiberReturn (fiberUnitLabel π d) (fiberUnits (fun j : I => ZMod j.val)) y) ≤
      W * totalMass (q.F n) * (Real.exp (-residueH (fun j : I => ZMod j.val) / 2) + 2 / B) := by
  let _ := fintypeQMod q.hd
  let _ : Fintype (QMod q.modulus)ˣ := Fintype.ofFinite _
  let _ : ∀ p : q.D, NeZero p.val := fun p => ⟨(q.D_prime _ p.property).ne_zero⟩
  let _ : Fintype (HalfRing q.D)ˣ := Fintype.ofFinite _
  have hS : 0 ≤ totalMass (q.F n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ (q.F_indicator hi) i)
  rw [q.probe_mass hl hI hi i (hst.1 i)]
  refine (ray_return_bound π d q.A (q.hw i).unit q.primary q.conjugate
    (splitTuple q.φ) q.hA (E := unitRayGroup m) inf_le_left (halfProject hI)
    (halfProject_surjective hI) hstable hd hB hcard (q.hits i)
    (fun x => qModMk q.modulus (x + shiftedPosition z q.b₀ i)) (hst.1 i)
    (V := W * totalMass (q.F n) / Fintype.card (HalfRing q.D)ˣ) (by positivity)
    (hst.2 i)).trans_eq ?_
  rw [div_mul_cancel₀ _ (by positivity)]

end ConeSelection
end
end Fifteen
end

-- FiberAux
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

theorem unitScale_infinite {m : ℕ} (hm : 0 < m) :
    ¬IsOfFinOrder (unitScale m (1,0)) := by
  intro hf
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  let g : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1,0)
  change unitScaleHom m g ^ n = 1 at he
  rw [← map_pow, ← unitScale_zero m] at he
  have hh : (g ^ n).toAdd = (0:ℤ × ℤ) := unitScale_injective hm he
  have h := congrArg Prod.fst hh
  simp [g] at h
  omega

/-- The order cutoff works with every reduction, including one selected
at a later stage by the covering argument. -/
theorem reduction_gt_order {F : Type*} [Field F] [NumberField F]
    {N p : ℕ} (hp : p.Prime) (φ : 𝓞 F →+* ZMod p)
    {u : (𝓞 F)ˣ} (hu : ¬IsOfFinOrder u) (hcut : unitOrderCutoff u N < p) :
    N < orderOf (Units.map φ.toMonoidHom u) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := orderOf (Units.map φ.toMonoidHom u)
  have hn : 0 < n := (isOfFinOrder_of_finite (Units.map φ.toMonoidHom u)).orderOf_pos
  by_contra! hnN
  have hnm : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn,hnN⟩
  let x := ((u ^ n : (𝓞 F)ˣ) : 𝓞 F) - 1
  have hx : x ≠ 0 := by
    intro h
    exact hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Units.ext (sub_eq_zero.mp h)⟩)
  have hv : Units.map φ.toMonoidHom (u ^ n) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one (Units.map φ.toMonoidHom u)
  have hzero : φ x = 0 := by
    unfold x
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hv
  have hle : Ideal.span {x} ≤ RingHom.ker φ :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
  have hd := hle (Ideal.absNorm_mem (Ideal.span {x}))
  rw [RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff] at hd
  have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr hx))
  have hmax : Ideal.absNorm (Ideal.span {x}) ≤ unitOrderCutoff u N :=
    Finset.single_le_sum (f := fun i : ℕ => Ideal.absNorm (Ideal.span {((u ^ i : (𝓞 F)ˣ) : 𝓞 F) - 1}))
      (fun _ _ => Nat.zero_le _) hnm
  exact not_le.mpr hcut ((Nat.le_of_dvd hpos hd).trans hmax)

structure FiberAux (m N : ℕ) (z : O) (B : ℝ) (D : Finset ℕ) : Prop where
  prime : ∀ p ∈ D, p.Prime
  progress : ∀ p ∈ D, p ≡ 1 [MOD 15]
  level : ∀ p ∈ D, shellSplitBase m z < p
  cutoff : ∀ p ∈ D, unitOrderCutoff (unitScale m (1,0)) N < p
  weight : B ≤ ∑ p ∈ D, 1 / ((p:ℝ) - 1)

theorem two_fiber_aux (m N : ℕ) (z : O) (B : ℝ) :
    ∃ D₁ D₂ : Finset ℕ, FiberAux m N z B D₁ ∧ FiberAux m N z B D₂ ∧ Disjoint D₁ D₂ := by
  have h (L : ℕ) : ∃ D, FiberAux m N z B D ∧ ∀ p ∈ D, L < p := by
    let A := shellSplitBase m z
    let M := unitOrderCutoff (unitScale m (1,0)) N
    obtain ⟨D,hD,hB⟩ := exists_prime_ap_reciprocal (by decide : Nat.Coprime 1 15) (A + M + L) B
    refine ⟨D, ⟨fun p hp => (hD p hp).1, fun p hp => (hD p hp).2.1, ?_, ?_, hB.le⟩, ?_⟩
    · exact fun p hp => lt_of_le_of_lt ((Nat.le_add_right A M).trans (Nat.le_add_right _ L))
        (hD p hp).2.2
    · exact fun p hp => lt_of_le_of_lt ((Nat.le_add_left M A).trans (Nat.le_add_right _ L))
        (hD p hp).2.2
    · exact fun p hp => lt_of_le_of_lt (Nat.le_add_left L _) (hD p hp).2.2
  obtain ⟨D₁,h₁,_⟩ := h 0
  obtain ⟨D₂,h₂,hd⟩ := h (D₁.sup id)
  refine ⟨D₁,D₂,h₁,h₂,Finset.disjoint_left.mpr fun p hp hp' => ?_⟩
  exact (not_le.mpr (hd p hp')) (Finset.le_sup (f := id) hp)

theorem one_of_two_aux {m N : ℕ} {z : O} {B : ℝ} {D₁ D₂ : Finset ℕ}
    (h₁ : FiberAux m N z B D₁) (h₂ : FiberAux m N z B D₂) (hd : Disjoint D₁ D₂) :
    ∀ᶠ T : ℕ in atTop, ∀ D ⊆ shellSplit m z T, (shellSplit m z T).card ≤ D.card + 1 →
      D₁ ⊆ D ∨ D₂ ⊆ D := by
  have h {I} (hi : FiberAux m N z B I) :
      ∀ᶠ T : ℕ in atTop, I ⊆ shellSplit m z T := by
    filter_upwards [(splitScale_atTop.comp shellY_tendsto).eventually
      (eventually_ge_atTop (↑(I.sup id) : ℝ))] with T hT
    intro p hp
    have hh : (↑(I.sup id) : ℝ) ≤ splitScale (shellY T) := hT
    exact Finset.mem_filter.mpr ⟨(mem_splitRange ((Nat.cast_nonneg _).trans hh)).mpr
      ⟨hi.prime p hp, hi.progress p hp, (Nat.cast_le.mpr
        (show p ≤ I.sup id from Finset.le_sup (f := id) hp)).trans hh⟩, hi.level p hp⟩
  filter_upwards [h h₁,h h₂] with T h₁' h₂'
  intro D hD hc
  by_contra! hn
  obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hn.1
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hn.2
  have hle : (shellSplit m z T \ D).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hD]; omega
  have he := Finset.card_le_one.mp hle p (Finset.mem_sdiff.mpr ⟨h₁' hp,hp'⟩)
    q (Finset.mem_sdiff.mpr ⟨h₂' hq,hq'⟩)
  exact Finset.disjoint_left.mp hd hp (he ▸ hq)

end
end Fifteen
end

-- FiberPhysical
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {n : ℕ} [Fintype (Γ n)] (hl : principalGrid n ≤ spanI q.modulus)
    (hI : I ⊆ q.D) [∀ i : I, Fact i.val.Prime]

def unitProbeEvent (q : ConeSelection m z ε δ c C T h S) (hI : I ⊆ q.D)
    (n : ℕ) [Fintype (Γ n)] (d : O) (M : ℕ) (τ : ℝ) :=
  fiberTableEvent (unitSquare m T) (unitQ (gridMap n) m (z*d))
    (unitQ (unitResidues (selectedPrime q.φ hI) z) m (z*d)) M (τ * (unitSquare m T).card)

include hl in
set_option maxHeartbeats 1000000 in
theorem grid_small (hm : 0 < m)
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    {W : ℝ} (hW : 0 ≤ W) (hst : q.stableBound n W)
    {a ε₀ K₀ v ρ B : ℝ} {M N : ℕ} (p : FiberParameters a W ε₀ K₀ v ρ B M)
    (hN : B ≤ (N:ℝ)) (haux : FiberAux m N z B I)
    (hsmall : (M : ℝ) * (ρ + fiberBoxError (∀ i : I, (ZMod i.val)ˣ)
        (unitRadius m T + 1) (unitRadius m T + 1)) ≤ 1 / 2)
    (r : Fin 5 → O) (i j k : Fin 5) (hd : IsUnit (r j - r i)) {t : ℝ} (ht : 0 ≤ t)
    (htail : fiberWeight (fun y => (q.F n k y : ℂ))
      (q.unitProbeEvent hI n (r j - r i) M (4*v*t)) ≤
        W * totalMass (q.F n) / (v * Real.sqrt v)) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z r (unitPoolEquiv hm T) i j) (a*t)) ≤
        ε₀ * totalMass (q.F n) := by
  let φ := selectedPrime q.φ hI
  let σ := coordinateGroupMap (unitScaleHom m) φ
  let π := coordinateProjection (unitScaleHom m) φ
  let F (i : I) := ZMod i.val
  let d := r j - r i
  let d' (l : I) : F l := φ l d
  let L := unitRadius m T + 1
  let u := unitIndicesEquiv (unitRadius m T)
  let x := unitQ (gridMap n) m (z*d)
  let y := unitQ (unitResidues φ z) m (z*d)
  let l (w : Fin L × Fin L) := x (u w)
  let P (y : Γ n) := (q.F n k y : ℂ)
  let R := q.probe hl hI
  let _ : Fintype σ.range := Fintype.ofFinite _
  have hcard : (Fintype.card σ.range : ℝ) ≤ Fintype.card (∀ i, (F i)ˣ) := by
    exact_mod_cast Fintype.card_le_of_injective (fun x : σ.range => x.val) Subtype.val_injective
  have hS : 0 ≤ totalMass (q.F n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ (q.F_indicator hi) k)
  have horder (i : I) : N < orderOf (Units.map (φ i).toMonoidHom (unitScale m (1,0))) :=
    reduction_gt_order (haux.prime _ i.property) (φ i) (unitScale_infinite hm)
      (haux.cutoff _ i.property)
  have hB (i : I) : B ≤ (Nat.card (π i).range : ℝ) :=
    hN.trans (coordinateProjection_card (unitScaleHom m) φ
      (Multiplicative.ofAdd (1,0)) horder i)
  have hweight : B ≤ residueH F := haux.weight.trans_eq (prime_coordinate_height I).symm
  have hbox : (M:ℝ) * (ρ + fiberBoxError σ.range L L) ≤ 1/2 := by
    refine le_trans ?_ hsmall
    unfold fiberBoxError
    gcongr
  have hcompare := fiber_box_from_lattice R (fiberUnitLabel π d') σ.rangeRestrict
    σ.rangeRestrict_surjective 1 L L l (by
      intro w
      rw [one_mul]
      change q.probe hl hI (gridMap n _) = _
      rw [q.probe_mk]
      exact unitResidues_unit φ (q.selectedPrime_ne hI) d m _)
  have hbad : ∀ ξ, fiberExceptional R l M (a*t) ξ →
      ξ ∈ q.unitProbeEvent hI n d M (4*v*t) := by
    intro ξ hξ
    obtain ⟨row,hr,hh⟩ := fiber_exceptional_table (s:=unitSquare m T) u R x y
      (fun _ _ => q.probe_mk hl hI _) p.order hξ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,row,hr,(p.row_threshold _ ht).trans hh⟩
  have hret := q.probe_return hl hI hi k hW hst π
    (halfProject_stable hI q.φ m) d' (fun l => (hd.map (φ l)).ne_zero) p.auxiliary hB
  refine p.small hW hS hweight htail ?_
  refine (fiber_transfer_amplify R (q.probeShift hI k) P (fiberUnits F)
    (q.probe_support hl hI k (hst.1 k)) (fiberUnitLabel π d') l p.pos.le p.size
    (fiber_box_error_nonneg σ.range L L) hcompare M p.order hbox (fiberEvent l (a*t))
    _ (fun _ hξ => (Finset.mem_filter.mp hξ).2) hbad).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hret (Nat.cast_nonneg _))

end ConeSelection
end
end Fifteen
end

-- ScaleGrid
section
open NumberField CMGold Filter
open scoped BigOperators Classical
namespace Fifteen
noncomputable section

def scaleT (t : ℝ) := ⌊Real.exp (t^100)⌋₊

theorem scaleT_atTop : Tendsto scaleT atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0)))

theorem scaleT_log :
    ∀ᶠ t : ℝ in atTop, 0 < scaleT t ∧
      t ^ 100 / 2 ≤ Real.log (scaleT t : ℝ) ∧ Real.log (scaleT t : ℝ) ≤ t ^ 100 := by
  filter_upwards [scaleT_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (2 * Real.log 2))] with t ht hl
  have hpos : (0 : ℝ) < scaleT t := by exact_mod_cast ht
  have hge : (1 : ℝ) ≤ scaleT t := by exact_mod_cast ht
  have hsmall : (scaleT t : ℝ) ≤ Real.exp (t ^ 100) := Nat.floor_le (Real.exp_pos _).le
  have hbig : Real.exp (t ^ 100) ≤ 2 * (scaleT t : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by change (scaleT t : ℝ) + 1 ≤ _; linarith)
  have hlog := Real.log_le_log (Real.exp_pos _) hbig
  rw [Real.log_exp, Real.log_mul (by norm_num) hpos.ne'] at hlog
  exact ⟨ht, by linarith, (Real.log_le_iff_le_exp hpos).mpr hsmall⟩

theorem scaleT_shell_logs :
    ∀ᶠ t : ℝ in atTop,
      3 * t ^ 100 ≤ Real.log (shellX (scaleT t) : ℝ) ∧
      Real.log (shellX (scaleT t) : ℝ) ≤ 12 * t ^ 100 ∧
      Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log (Real.log (shellY (scaleT t) : ℝ))) ∧
      Real.sqrt (Real.log (Real.log (shellY (scaleT t) : ℝ))) ≤ 20 * Real.sqrt (Real.log t) := by
  filter_upwards [scaleT_log, eventually_ge_atTop (12 : ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (2 * Real.log 8))] with t ht h₁ h₂
  have ht0 : 0 < t := by linarith
  have hp : (scaleT t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.1.ne'
  have hx : Real.log (shellX (scaleT t) : ℝ) =
      8 * (Real.log 8 + Real.log (scaleT t : ℝ)) := by
    simp only [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hp]
  have hy : Real.log (shellY (scaleT t) : ℝ) =
      8 * (Real.log 7 + Real.log (scaleT t : ℝ)) := by
    simp only [shellY, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by norm_num : (7:ℝ) ≠ 0) hp]
  obtain ⟨_, h₃, h₄⟩ := ht
  have h₅ : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have h₆ : Real.log 7 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have h₇ : t ≤ t ^ 100 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 100)
  have h₈ : t ≤ Real.log (shellY (scaleT t) : ℝ) := by linarith
  have h₉ : Real.log (shellY (scaleT t) : ℝ) ≤ t ^ 101 := by
    rw [show 101 = 100 + 1 by decide, pow_succ]
    have h₁₀ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ t ^ 100)
    linarith
  refine ⟨by linarith, by linarith, Real.sqrt_le_sqrt (Real.log_le_log ht0 h₈), ?_⟩
  have hl := Real.log_le_log (ht0.trans_le h₈) h₉
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hlog]
  linarith

theorem scaleT_card {m : ℕ} (hm : 0 < m) :
    ∀ᶠ t : ℝ in atTop,
      t^100 / (2 * unitIndexCost m) ≤ Real.sqrt (unitSquare m (scaleT t)).card ∧
      Real.sqrt (unitSquare m (scaleT t)).card ≤ 2 * t^100 / unitIndexCost m ∧
      ((unitSquare₂ m (scaleT t)).card : ℝ) ≤ 16 * (t^100 / unitIndexCost m)^2 ∧
      ∀ u ∈ unitSquare₂ m (scaleT t), cubicHeight (unitScale m u) ≤ Real.exp (t^100) := by
  filter_upwards [scaleT_log, (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
    (eventually_ge_atTop (unitIndexCost m))] with t ht hlarge
  obtain ⟨_, hl, hu⟩ := ht
  have hc := unitIndexCost_pos hm
  have ha := Real.log_natCast_nonneg (scaleT t)
  obtain ⟨h₁, h₂⟩ := unitSquare_size hm (scaleT t)
  have hle : Real.log (scaleT t : ℝ) / unitIndexCost m + 1 ≤ 2 * t^100 / unitIndexCost m := by
    rw [← div_self hc.ne', ← add_div, div_le_div_iff_of_pos_right hc]
    linarith
  refine ⟨?_, ?_, ?_, fun u hi => (unitSquare₂_height hm hi).trans ?_⟩
  · have hh := Real.sqrt_le_sqrt h₁
    rw [Real.sqrt_sq (by positivity)] at hh
    rw [show t^100 / (2 * unitIndexCost m) = t^100 / 2 / unitIndexCost m by ring]
    exact (div_le_div_of_nonneg_right hl hc.le).trans hh
  · have hh := Real.sqrt_le_sqrt h₂
    rw [Real.sqrt_sq (by positivity)] at hh
    exact hh.trans hle
  · have he : ((unitSquare₂ m (scaleT t)).card : ℝ) ≤ 4 * (unitSquare m (scaleT t)).card :=
      by exact_mod_cast unitSquare₂_card _ _
    exact (he.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (pow_le_pow_left₀ (by positivity) hle 2)) (by norm_num))).trans_eq (by ring)
  · apply Real.exp_le_exp.mpr
    linarith
def frozenDensityFactor (m : ℕ) : ℝ :=
  ((frozenLevel m).absNorm : ℝ) /
    (dedekindZeta_residue K * Nat.card (O ⧸ frozenLevel m)ˣ)

lemma frozenDensityFactor_pos (m : ℕ) : 0 < frozenDensityFactor m := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  exact div_pos (Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m)))
    (mul_pos (dedekindZeta_residue_pos K) (Nat.cast_pos.mpr Nat.card_pos))

theorem ConeSelection.density_eq {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) :
    q.density = frozenDensityFactor m / (splitEta q.D * Real.log (shellX T : ℝ)) := by
  have hb : (splitB q.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (splitB_pos q.D_prime).ne'
  rw [ConeSelection.density, ConeSelection.price, coneCost_split _ q.D_prime, frozenDensityFactor]
  rw [show dedekindZeta_residue K *
      ((Nat.card (O ⧸ frozenLevel m)ˣ : ℝ) * (splitB q.D * splitEta q.D) *
        Real.log (shellX T : ℝ)) =
      (dedekindZeta_residue K * Nat.card (O ⧸ frozenLevel m)ˣ *
        (splitEta q.D * Real.log (shellX T : ℝ))) * splitB q.D by ring,
    mul_div_mul_right _ _ hb]
  ring

private lemma density_numeric {L W X A E c C H : ℝ}
    (hL : 0 < L) (hW : 0 ≤ W) (hA : 0 < A) (hE : 0 < E)
    (hc : 0 < c) (hC : 0 < C)
    (hx : 3 * L ≤ X) (hx' : X ≤ 12 * L)
    (hh : W ≤ H) (hh' : H ≤ 20 * W)
    (hlo : c ≤ E * H) (hhi : E * H ≤ C) :
    A / (12 * C) * W ≤ A / (E * X) * L ∧
      A / (E * X) * L ≤ (20 * A / (3 * c)) * W := by
  have hX : 0 < X := by linarith
  have h₁ : E * W ≤ C := (mul_le_mul_of_nonneg_left hh hE.le).trans hhi
  have h₂ : c ≤ E * (20 * W) := hlo.trans (mul_le_mul_of_nonneg_left hh' hE.le)
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = A * (E * W * X) := by ring
      _ ≤ A * (C * (12 * L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ hx' hX.le hC.le) hA.le
      _ = _ := by ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = A * (c * (3 * L)) := by ring
      _ ≤ A * (E * (20 * W) * X) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₂ hx (by positivity) (by positivity)) hA.le
      _ = _ := by ring

theorem scaleT_density (m : ℕ) {z : O} (hz : z ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {h : ℕ} {ε δ c C : ℝ}
        (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t))),
      a * Real.sqrt (Real.log t) ≤ q.density * t^100 ∧
      q.density * t^100 ≤ b * Real.sqrt (Real.log t) := by
  obtain ⟨a, b, ha, hb, hs⟩ := shellSplit_bounds m hz
  have hf := frozenDensityFactor_pos m
  refine ⟨frozenDensityFactor m / (12 * b), 20 * frozenDensityFactor m / (3 * a),
    by positivity, by positivity, ?_⟩
  filter_upwards [scaleT_atTop.eventually hs, scaleT_shell_logs, eventually_gt_atTop 0]
    with t ht hlog hpos h ε δ c C q
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hlog
  obtain ⟨_, h₅, h₆⟩ := ht.2.2 q.D q.hD q.hcard
  rw [q.density_eq]
  exact density_numeric (by positivity) (Real.sqrt_nonneg _) hf (splitEta_pos q.D_prime)
    ha hb h₁ h₂ h₃ h₄ h₅ h₆

theorem scaleT_unit_grid {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1 / 1000) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∃ q : ConeSelection m z ε δ c C (scaleT t) (gridSide δ (scaleT t))
        (shellSplit m z (scaleT t)), Nonempty (UnitGridChoice q) := by
  obtain ⟨δ, c, C, hd, hc, hC, h⟩ := unit_grid_selection hm hz he he'
  exact ⟨δ, c, C, hd, hc, hC, scaleT_atTop.eventually h⟩


end
end Fifteen
end

-- FiberUniform
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section
namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {n : ℕ} [Fintype (Γ n)]

def tableEvent (n : ℕ) [Fintype (Γ n)] (d : O) (m T : ℕ)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ) (τ : ℝ) : Finset (AddChar (Γ n) ℂ) :=
  Finset.univ.filter fun ξ => ∃ r ∈ s, τ * (unitSquare m T).card ≤
    ‖∑ w ∈ unitSquare m T, u r w * ξ (unitQ (gridMap n) m d w)‖

def direction (i j : Fin 5) := positions realPeriod j - positions realPeriod i

/-- All events for a fixed modulus are tested against the actual six functions
on the grid. The constant and lower cutoff are independent of row count and size. -/
def tableBound (n : ℕ) [Fintype (Γ n)] (W K₀ ℓ t : ℝ) (R : ℕ) (A : ℝ) : Prop :=
  ∀ v : ℝ, K₀ ≤ v → v ≤ ℓ^2 * Real.sqrt ℓ →
  ∀ i j : Fin 5, i ≠ j → ∀ k : Fin 5, ∀ {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ),
    s.card ≤ R → (∀ r ∈ s, ∀ w ∈ unitSquare m T, ‖u r w‖ ≤ A) →
    (∀ r ∈ s, ∑ w ∈ unitSquare m T, ‖u r w‖^2 ≤ 3 * (unitSquare m T).card / 2) →
    fiberWeight (fun y => (q.F n k y : ℂ)) (tableEvent n (z*direction i j) m T s u (4*v*t)) ≤
      W * totalMass (q.F n) / (v * Real.sqrt v)

theorem table_singleton (hm : 0 < m) (i j : Fin 5) (τ : ℝ) :
    tableEvent n (z*direction i j) m T ({()} : Finset Unit) (fun _ _ => 1) τ =
      fiberEvent (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j) τ := by
  let e := unitIndicesEquiv (unitRadius m T)
  have hp : 0 < ((unitSquare m T).card:ℝ) := by rw [unitSquare_card]; positivity
  ext ξ
  simp only [tableEvent,fiberEvent,Finset.mem_filter,Finset.mem_singleton,
    Finset.mem_univ,true_and,exists_const,one_mul,unit_edge_labels, fiberMultiplier,
    Fintype.expect_eq_sum_div_card]
  change _ ↔ τ ≤ ‖(∑ w, ξ (unitQ (gridMap n) m (z * direction i j) (e w))) /
    (Fintype.card (Fin (unitRadius m T + 1) × Fin (unitRadius m T + 1)) : ℂ)‖
  rw [show (∑ w, ξ (unitQ (gridMap n) m (z * direction i j) (e w))) =
      ∑ w ∈ unitSquare m T, ξ (unitQ (gridMap n) m (z * direction i j) w) from
      fiber_sum_reindex (s := unitSquare m T) e (fun w => ξ (unitQ (gridMap n) m (z*direction i j) w))]
  rw [(Fintype.card_congr e).trans (Fintype.card_coe (unitSquare m T)), norm_div,Complex.norm_natCast,
    le_div_iff₀ hp]

variable {W W' K₀ ℓ t A : ℝ} {R : ℕ}

theorem stableBound.mono {q : ConeSelection m z ε δ c C T h S}
    (h : q.stableBound n W) (hS : 0 ≤ totalMass (q.F n)) (hw : W ≤ W') :
    q.stableBound n W' := by
  refine ⟨h.1, ?_⟩
  intro _ _ i D hD he
  exact (h.2 i D hD he).trans (by gcongr)

theorem tableBound.edge {q : ConeSelection m z ε δ c C T h S}
    (h : q.tableBound n W K₀ ℓ t R A) (hm : 0 < m) (hR : 1 ≤ R) (hA : 1 ≤ A)
    {v : ℝ} (hv : K₀ ≤ v) (hv' : v ≤ ℓ^2 * Real.sqrt ℓ)
    (i j : Fin 5) (hij : i ≠ j) (k : Fin 5) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j)
        (4*v*t)) ≤ W * totalMass (q.F n) / (v * Real.sqrt v) := by
  rw [← table_singleton hm]
  refine h v hv hv' i j hij k _ _ (by simpa using hR)
    (fun _ _ _ _ => by simpa using hA) (fun _ _ => ?_)
  simp
  linarith only [Nat.cast_nonneg (α:=ℝ) (unitSquare m T).card]

abbrev auxRowCount (I : Finset ℕ) [∀ i : I, Fact i.val.Prime] :=
  Fintype.card (FiberRow (∀ i : I, ZMod i.val))

set_option maxHeartbeats 700000 in
theorem tableBound.small {q : ConeSelection m z ε δ c C T h S}
    (h : q.tableBound n W K₀ ℓ t R A) (hm : 0 < m)
    (hl : principalGrid n ≤ spanI q.modulus) (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (hW : 0 ≤ W) (hst : q.stableBound n W')
    (hW' : W' ≤ W) (ht : 0 ≤ t)
    {a ε₀ v ρ B : ℝ} {M N : ℕ} (p : FiberParameters a W ε₀ K₀ v ρ B M)
    (hv : v ≤ ℓ^2 * Real.sqrt ℓ) (hN : B ≤ (N:ℝ))
    [∀ i : I, Fact i.val.Prime] (hI : I ⊆ q.D) (haux : FiberAux m N z B I)
    (hR : auxRowCount I ≤ R) (hA : Real.sqrt M ≤ A)
    (hsmall : (M : ℝ) * (ρ + fiberBoxError (∀ i : I, (ZMod i.val)ˣ)
        (unitRadius m T + 1) (unitRadius m T + 1)) ≤ 1 / 2)
    (i j : Fin 5) (hij : i ≠ j) (k : Fin 5) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z (positions realPeriod) (unitPoolEquiv hm T) i j)
        (a*t)) ≤ ε₀ * totalMass (q.F n) := by
  have hS : 0 ≤ totalMass (q.F n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ (q.F_indicator hi) k)
  refine q.grid_small hl hI hm hi hW (hst.mono hS hW') p hN haux hsmall (positions realPeriod)
    i j k (positions_units realPeriod period_equation i j hij) ht ?_
  let y := unitQ (unitResidues (selectedPrime q.φ hI) z) m (z*direction i j)
  exact h v p.large hv i j hij k (fiberRows (unitSquare m T) y M)
    (fiberRowCoeff M y) ((fiber_rows_card _ _ _).trans hR)
    (fun _ hr w _ => (fiber_row_bound p.order hr w).trans hA)
    (fun _ hr => fiber_row_energy hr)

end ConeSelection
end
end Fifteen
end
