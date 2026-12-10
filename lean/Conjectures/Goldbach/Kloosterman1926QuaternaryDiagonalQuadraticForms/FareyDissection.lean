import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareyArcsComb
import Conjectures.SieveParity.KloostermanPrimePowerWeil
import Conjectures.SieveParity.KloostermanGeneralWeilBound

namespace KloostermanQuaternary

noncomputable section

open Finset MeasureTheory

/-- The representative of a residue in the last block of length `q` at order `Q`. -/
def fareyNeighborDen (Q q : ℕ) (r : ZMod q) : ℕ :=
  Q + 1 - q + (r - ((Q + 1 - q : ℕ) : ZMod q)).val

theorem fareyNeighborDen_spec {Q q : ℕ} [NeZero q] (hq : q ≤ Q) (r : ZMod q) :
    0 < fareyNeighborDen Q q r ∧ fareyNeighborDen Q q r ≤ Q ∧
      Q < q + fareyNeighborDen Q q r ∧ (fareyNeighborDen Q q r : ZMod q) = r := by
  have hval := ZMod.val_lt (r - ((Q + 1 - q : ℕ) : ZMod q))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fareyNeighborDen
    omega
  · unfold fareyNeighborDen
    omega
  · unfold fareyNeighborDen
    omega
  · simp only [fareyNeighborDen, Nat.cast_add, ZMod.natCast_zmod_val]
    abel

theorem fareyNeighborDen_eq_of_cast {Q q s : ℕ} [NeZero q] (hq : q ≤ Q)
    (hs : s ≤ Q) (hsum : Q < q + s) {r : ZMod q} (hr : (s : ZMod q) = r) :
    fareyNeighborDen Q q r = s := by
  let B := Q + 1 - q
  have hB : B ≤ s := by dsimp [B]; omega
  have hlt : s - B < q := by dsimp [B]; omega
  have hcast : r - (B : ZMod q) = ((s - B : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hB, hr]
  change B + (r - (B : ZMod q)).val = s
  rw [hcast, ZMod.val_natCast_of_lt hlt]
  omega

/-- The number of initial representatives admitted by a positive distance from an arc center. -/
def fareyCutoffLength (Q q : ℕ) (t : ℝ) : ℕ :=
  min q (⌊1 / ((q : ℝ) * t)⌋₊ + 1 - (q + (Q + 1 - q)))

/-- At fixed positive distance, the mediant cutoff is an interval of shifted residues. -/
theorem farey_width_cutoff_iff {Q q : ℕ} [NeZero q] (r : ZMod q) {t : ℝ} (ht : 0 < t) :
    t ≤ 1 / ((q : ℝ) * ((q : ℝ) + fareyNeighborDen Q q r)) ↔
      (r - ((Q + 1 - q : ℕ) : ZMod q)).val < fareyCutoffLength Q q t := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hden : (0 : ℝ) < q * ((q : ℝ) + fareyNeighborDen Q q r) := by positivity
  have hqt : (0 : ℝ) < q * t := mul_pos hq ht
  rw [le_div_iff₀ hden, show t * ((q : ℝ) * ((q : ℝ) + fareyNeighborDen Q q r)) =
      ((q : ℝ) + fareyNeighborDen Q q r) * ((q : ℝ) * t) by ring, ← le_div_iff₀ hqt]
  rw [← Nat.cast_add, ← Nat.le_floor_iff (by positivity)]
  have hval := ZMod.val_lt (r - ((Q + 1 - q : ℕ) : ZMod q))
  unfold fareyNeighborDen fareyCutoffLength
  omega

private theorem cast_mul_eq_one_left {a q b s : ℕ} (hdet : a * s = b * q + 1) :
    (a : ZMod q) * (s : ZMod q) = 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod q)) hdet
  simpa using h

private theorem cast_mul_eq_neg_one_right {a q b s : ℕ} (hdet : b * q = a * s + 1) :
    (a : ZMod q) * (s : ZMod q) = -1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod q)) hdet
  simp at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem farey_left_neighbor_eq {Q a q b s : ℕ} [NeZero q] (hq : q ≤ Q)
    (hs : s ≤ Q) (hsum : Q < q + s) (hdet : a * s = b * q + 1)
    (u : (ZMod q)ˣ) (hu : (u : ZMod q) = (a : ZMod q)) :
    s = fareyNeighborDen Q q (↑(u⁻¹) : ZMod q) := by
  symm
  apply fareyNeighborDen_eq_of_cast hq hs hsum
  have hm := cast_mul_eq_one_left hdet
  calc
    (s : ZMod q) = ↑(u⁻¹) * ((u : ZMod q) * (s : ZMod q)) := by simp [← mul_assoc]
    _ = ↑(u⁻¹) := by rw [hu, hm, mul_one]

theorem farey_right_neighbor_eq {Q a q b s : ℕ} [NeZero q] (hq : q ≤ Q)
    (hs : s ≤ Q) (hsum : Q < q + s) (hdet : b * q = a * s + 1)
    (u : (ZMod q)ˣ) (hu : (u : ZMod q) = (a : ZMod q)) :
    s = fareyNeighborDen Q q (-(↑(u⁻¹) : ZMod q)) := by
  symm
  apply fareyNeighborDen_eq_of_cast hq hs hsum
  have hm := cast_mul_eq_neg_one_right hdet
  calc
    (s : ZMod q) = ↑(u⁻¹) * ((u : ZMod q) * (s : ZMod q)) := by simp [← mul_assoc]
    _ = -(↑(u⁻¹) : ZMod q) := by rw [hu, hm, mul_neg_one]

/-- The width on the side of the arc whose neighbor has the given inverse residue. -/
def fareyWidth (Q q : ℕ) (r : ZMod q) : ℝ :=
  1 / ((q : ℝ) * ((q : ℝ) + fareyNeighborDen Q q r))

private theorem farey_mediant_widths {Q : ℕ} {x y : ℕ × ℕ}
    (hx : 1 ≤ x.2 ∧ x.2 ≤ Q ∧ x.1.Coprime x.2)
    (hy : 1 ≤ y.2 ∧ y.2 ≤ Q ∧ y.1.Coprime y.2)
    (hxy : y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) :
    let m : ℝ := ((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)
    m - (x.1 : ℝ) / x.2 = fareyWidth Q x.2 (-(x.1 : ZMod x.2)⁻¹) ∧
      (y.1 : ℝ) / y.2 - m = fareyWidth Q y.2 ((y.1 : ZMod y.2)⁻¹) := by
  intro m
  let : NeZero x.2 := ⟨by omega⟩
  let : NeZero y.2 := ⟨by omega⟩
  let u := ZMod.unitOfCoprime x.1 hx.2.2
  let v := ZMod.unitOfCoprime y.1 hy.2.2
  have hu : (u : ZMod x.2) = x.1 := ZMod.coe_unitOfCoprime ..
  have hv : (v : ZMod y.2) = y.1 := ZMod.coe_unitOfCoprime ..
  have hright : y.2 = fareyNeighborDen Q x.2 (-(x.1 : ZMod x.2)⁻¹) := by
    rw [← hu, ZMod.inv_coe_unit]
    exact farey_right_neighbor_eq hx.2.1 hy.2.1 hxy.2 hxy.1 u hu
  have hleft : x.2 = fareyNeighborDen Q y.2 ((y.1 : ZMod y.2)⁻¹) := by
    rw [← hv, ZMod.inv_coe_unit]
    exact farey_left_neighbor_eq hy.2.1 hx.2.1 (by omega) hxy.1 v hv
  have hxp : (0 : ℝ) < x.2 := by exact_mod_cast hx.1
  have hyp : (0 : ℝ) < y.2 := by exact_mod_cast hy.1
  have hdet : (y.1 : ℝ) * x.2 = (x.1 : ℝ) * y.2 + 1 := by exact_mod_cast hxy.1
  constructor
  · unfold fareyWidth
    rw [← hright]
    dsimp only [m]
    push_cast
    field_simp
    linear_combination hdet
  · unfold fareyWidth
    rw [← hleft]
    dsimp only [m]
    push_cast
    field_simp
    linear_combination ((x.2 : ℝ) + y.2) * hdet

private theorem farey_arcs_aux_widths {Q : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (left : ℝ),
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ z.1.Coprime z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      (∀ x xs, L = x :: xs →
        (x.1 : ℝ) / x.2 - left = fareyWidth Q x.2 ((x.1 : ZMod x.2)⁻¹)) →
      ∀ z ∈ SingleN2sMain.fareyArcsAux left L,
        (z.1 : ℝ) / z.2.1 - z.2.2.1 = fareyWidth Q z.2.1 ((z.1 : ZMod z.2.1)⁻¹) ∧
        z.2.2.2 - (z.1 : ℝ) / z.2.1 = fareyWidth Q z.2.1 (-(z.1 : ZMod z.2.1)⁻¹) := by
  intro L
  induction L with
  | nil => intro left _ _ _ z hz; simp [SingleN2sMain.fareyArcsAux] at hz
  | cons x xs ih =>
    cases xs with
    | nil => intro left _ _ _ z hz; simp [SingleN2sMain.fareyArcsAux] at hz
    | cons y ys =>
      intro left hval hchain hleft z hz
      have hxy := List.isChain_cons_cons.mp hchain
      have hx := hval x List.mem_cons_self
      have hy := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm := farey_mediant_widths ⟨hx.1, hx.2.1, hx.2.2.2⟩ ⟨hy.1, hy.2.1, hy.2.2.2⟩ hxy.1
      unfold SingleN2sMain.fareyArcsAux at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hleft x (y :: ys) rfl, hm.1⟩
      · apply ih _ (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hxy.2 _ z hz
        intro w ws heq
        cases heq
        exact hm.2

theorem farey_arcs_widths {Q : ℕ} (hQ : 1 ≤ Q) {z : ℕ × ℕ × ℝ × ℝ}
    (hz : z ∈ SingleN2sMain.fareyArcs Q) :
    (z.1 : ℝ) / z.2.1 - z.2.2.1 = fareyWidth Q z.2.1 ((z.1 : ZMod z.2.1)⁻¹) ∧
      z.2.2.2 - (z.1 : ℝ) / z.2.1 = fareyWidth Q z.2.1 (-(z.1 : ZMod z.2.1)⁻¹) := by
  have h := SingleN2sMain.fareyList_inv Q hQ
  refine farey_arcs_aux_widths (SingleN2sMain.fareyList Q) _ h.valid h.adj ?_ z hz
  intro x xs hx
  have hx' : x = (0, 1) := by simpa [hx] using h.head_eq
  subst x
  have hden : fareyNeighborDen Q 1 (0 : ZMod 1)⁻¹ = Q := by
    apply fareyNeighborDen_eq_of_cast hQ le_rfl (by omega)
    exact Subsingleton.elim _ _
  simp [fareyWidth, hden, add_comm]

/-- Dissect one period into translated mediant arcs, indexed by reduced fractions. -/
theorem integral_eq_sum_farey_arcs {Q : ℕ} (hQ : 1 ≤ Q) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) (hper : Function.Periodic f 1) :
    (∫ t in (0 : ℝ)..1, f t) =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ u in -(fareyWidth Q q ((a : ZMod q)⁻¹))..fareyWidth Q q (-(a : ZMod q)⁻¹),
          f ((a : ℝ) / q + u) := by
  let x₀ : ℝ := -(1 / ((Q : ℝ) + 1))
  let arc := SingleN2sMain.fareyArcs Q
  let F (p : ℕ × ℕ) : E :=
    ∫ u in -(fareyWidth Q p.2 ((p.1 : ZMod p.2)⁻¹))..fareyWidth Q p.2 (-(p.1 : ZMod p.2)⁻¹),
      f ((p.1 : ℝ) / p.2 + u)
  let L := arc.map (fun t => (t.1, t.2.1))
  let S := (Icc 1 Q).sigma fun q => (range q).filter (fun a => a.Coprime q)
  let convert : (q : ℕ) × ℕ → ℕ × ℕ := fun p => (p.2, p.1)
  have h := SingleN2sMain.fareyArcs_props hQ
  have hperiod : (∫ t in (0 : ℝ)..1, f t) = ∫ t in x₀..x₀ + 1, f t := by
    simpa only [zero_add] using hper.intervalIntegral_add_eq 0 x₀
  calc
    _ = ∫ t in x₀..x₀ + 1, f t := hperiod
    _ = (arc.map fun z => ∫ t in z.2.2.1..z.2.2.2, f t).sum := by
      apply SingleN2sMain.integral_eq_list_sum_of_chain f arc x₀ (x₀ + 1)
        (fun _ _ => hf.intervalIntegrable ..) h.nonempty h.head_left _ h.chain
      intro z hz
      rw [h.last_right z hz]
      dsimp [x₀]
      ring
    _ = (L.map F).sum := by
      simp only [L, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z hz
      obtain ⟨hl, hr⟩ := farey_arcs_widths hQ hz
      simp only [Function.comp_apply, F]
      rw [intervalIntegral.integral_comp_add_left, ← hl, ← hr]
      congr 1 <;> ring
    _ = ∑ p ∈ L.toFinset, F p := (List.sum_toFinset F h.nodup_cr).symm
    _ = ∑ p ∈ S, F (convert p) := by
      symm
      refine Finset.sum_bij (fun p _ => convert p) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨q, a⟩ hp
        obtain ⟨hq, ha⟩ := mem_sigma.mp hp
        obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
        obtain ⟨haq, hac⟩ := mem_filter.mp ha
        exact List.mem_toFinset.mpr ((h.mem_cr a q).mpr ⟨hq₁, hqQ, mem_range.mp haq, hac⟩)
      · rintro ⟨q, a⟩ _ ⟨r, b⟩ _ hp
        have h₁ : a = b := congrArg Prod.fst hp
        have h₂ : q = r := congrArg Prod.snd hp
        subst r
        subst b
        rfl
      · rintro ⟨a, q⟩ hp
        obtain ⟨hq₁, hqQ, haq, hac⟩ := (h.mem_cr a q).mp (List.mem_toFinset.mp hp)
        exact ⟨⟨q, a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq₁, hqQ⟩,
          mem_filter.mpr ⟨mem_range.mpr haq, hac⟩⟩, rfl⟩
    _ = _ := by simp only [S, sum_sigma, F, convert]

theorem farey_width_bounds {Q q : ℕ} [NeZero q] (hq : q ≤ Q) (r : ZMod q) :
    1 / (2 * (q : ℝ) * Q) ≤ fareyWidth Q q r ∧
      fareyWidth Q q r ≤ 1 / ((q : ℝ) * (Q + 1)) := by
  obtain ⟨_, hn, hs, _⟩ := fareyNeighborDen_spec hq r
  have hqR : (q : ℝ) ≤ Q := by exact_mod_cast hq
  have hnR : (fareyNeighborDen Q q r : ℝ) ≤ Q := by exact_mod_cast hn
  have hsR : (Q : ℝ) + 1 ≤ (q : ℝ) + fareyNeighborDen Q q r := by exact_mod_cast hs
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQpos : (0 : ℝ) < Q := hqpos.trans_le hqR
  unfold fareyWidth
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_nonneg hqpos.le (sub_nonneg.mpr hqR),
      mul_nonneg hqpos.le (sub_nonneg.mpr hnR)]
  · exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsR hqpos.le)

/-- Put all one-sided arcs at a fixed denominator on the same interval. -/
theorem sum_integral_farey_cutoff {Q q : ℕ} [NeZero q] (hq : q ≤ Q)
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ι) (r : ι → ZMod q) (f : ι → ℝ → E) (hf : ∀ j ∈ S, Continuous (f j)) :
    (∑ j ∈ S, ∫ t in (0 : ℝ)..fareyWidth Q q (r j), f j t) =
      ∫ t in (0 : ℝ)..(1 / ((q : ℝ) * (Q + 1))),
        ∑ j ∈ S, if t ≤ fareyWidth Q q (r j) then f j t else 0 := by
  classical
  let U := 1 / ((q : ℝ) * (Q + 1))
  let F (j : ι) := (Set.Iic (fareyWidth Q q (r j))).indicator (f j)
  have hmem (j : ι) : fareyWidth Q q (r j) ∈ Set.Icc 0 U :=
    ⟨by unfold fareyWidth; positivity, (farey_width_bounds hq (r j)).2⟩
  have hint (j : ι) (hj : j ∈ S) : IntervalIntegrable (F j) volume 0 U := by
    have h : IntervalIntegrable (f j) volume 0 U := (hf j hj).intervalIntegrable ..
    exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩
  calc
    _ = ∑ j ∈ S, ∫ t in (0 : ℝ)..U, F j t := by
      exact sum_congr rfl fun j _ => (intervalIntegral.integral_indicator (hmem j)).symm
    _ = ∫ t in (0 : ℝ)..U, ∑ j ∈ S, F j t := (intervalIntegral.integral_finsetSum hint).symm
    _ = _ := by simp only [U, F, Set.indicator_apply, Set.mem_Iic]

theorem farey_sum_reduced_eq_units {q : ℕ} [NeZero q] {E : Type*} [AddCommMonoid E]
    (F : ℕ → E) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), F a = ∑ u : (ZMod q)ˣ, F (u : ZMod q).val := by
  classical
  symm
  refine sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod q)) h
  · intro a ha
    obtain ⟨h, hac⟩ := mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime a hac, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp h)]

theorem sum_farey_cutoff_eq_range {Q q : ℕ} [NeZero q] {t : ℝ} (ht : 0 < t)
    {E : Type*} [AddCommMonoid E] (F : ZMod q → E) :
    ∑ r : ZMod q, (if t ≤ fareyWidth Q q r then F r else 0) =
      ∑ j ∈ range (fareyCutoffLength Q q t), F (((Q + 1 - q : ℕ) : ZMod q) + (j : ZMod q)) := by
  classical
  rw [← sum_filter]
  symm
  let B := ((Q + 1 - q : ℕ) : ZMod q)
  let L := fareyCutoffLength Q q t
  have hL : L ≤ q := min_le_left ..
  have hval (j : ℕ) (hj : j ∈ range L) : (B + (j : ZMod q) - B).val = j := by
    have heq : B + (j : ZMod q) - B = (j : ZMod q) := by abel
    rw [heq, ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hL)]
  refine sum_bij (fun j _ => B + (j : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _, (farey_width_cutoff_iff _ ht).mpr ?_⟩
    change (B + (j : ZMod q) - B).val < L
    rwa [hval j hj, ← mem_range]
  · intro j hj k hk h
    have heq : (B + (j : ZMod q) - B).val = (B + (k : ZMod q) - B).val :=
      congrArg (fun r : ZMod q => (r - B).val) h
    rwa [hval j hj, hval k hk] at heq
  · intro r hr
    have hcut := (farey_width_cutoff_iff r ht).mp (mem_filter.mp hr).2
    refine ⟨(r - B).val, mem_range.mpr hcut, ?_⟩
    rw [ZMod.natCast_zmod_val]
    abel

open Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

/-- A Kloosterman sum truncated by the mediant cutoff on the inverse residue. -/
def fareyReciprocal (Q q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) (t : ℝ) : ℂ :=
  ∑ r : ZMod q, if t ≤ fareyWidth Q q r then ZMod.stdAddChar (m * r) * reciprocalPhase q d r else 0

private theorem fareyReciprocal_eq_sum_units {Q q : ℕ} [NeZero q] (m : ZMod q)
    (d : ℤ) (t : ℝ) :
    fareyReciprocal Q q m d t = ∑ u : (ZMod q)ˣ,
      if t ≤ fareyWidth Q q (u : ZMod q) then
        ZMod.stdAddChar (m * (u : ZMod q) + (d : ZMod q) * (↑(u⁻¹) : ZMod q)) else 0 := by
  classical
  unfold fareyReciprocal
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hnu : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [reciprocalPhase, hnu]
  · intro u
    simp [reciprocalPhase, u.isUnit, ZMod.inv_coe_unit, AddChar.map_add_eq_mul]

/-- The left arc cutoff, with the coefficient of the numerator as the fixed frequency. -/
theorem farey_left_reciprocal {Q q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ) (t : ℝ) :
    (∑ u : (ZMod q)ˣ, if t ≤ fareyWidth Q q (↑(u⁻¹) : ZMod q) then
      ZMod.stdAddChar ((d : ZMod q) * (u : ZMod q) + m * (↑(u⁻¹) : ZMod q)) else 0) =
      fareyReciprocal Q q m d t := by
  rw [fareyReciprocal_eq_sum_units]
  have h := Equiv.sum_comp (Equiv.inv ((ZMod q)ˣ)) (fun u : (ZMod q)ˣ =>
    if t ≤ fareyWidth Q q (u : ZMod q) then
      ZMod.stdAddChar (m * (u : ZMod q) + (d : ZMod q) * (↑(u⁻¹) : ZMod q)) else 0)
  simpa only [Equiv.inv_apply, inv_inv, add_comm] using h

/-- The right arc cutoff changes the signs of the two frequencies after reindexing. -/
theorem farey_right_reciprocal {Q q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ) (t : ℝ) :
    (∑ u : (ZMod q)ˣ, if t ≤ fareyWidth Q q (-(↑(u⁻¹) : ZMod q)) then
      ZMod.stdAddChar ((d : ZMod q) * (u : ZMod q) + m * (↑(u⁻¹) : ZMod q)) else 0) =
      fareyReciprocal Q q (-m) (-d) t := by
  rw [fareyReciprocal_eq_sum_units]
  let e : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.inv ((ZMod q)ˣ)).trans (Equiv.neg ((ZMod q)ˣ))
  have h := Equiv.sum_comp e (fun u : (ZMod q)ˣ =>
    if t ≤ fareyWidth Q q (u : ZMod q) then
      ZMod.stdAddChar ((-m) * (u : ZMod q) + ((-d : ℤ) : ZMod q) * (↑(u⁻¹) : ZMod q)) else 0)
  simpa [e, mul_comm, add_comm] using h

theorem fareyReciprocal_completion {Q q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ) {t : ℝ}
    (ht : 0 < t) :
    fareyReciprocal Q q m d t = (q : ℂ)⁻¹ *
      ∑ k : ZMod q, intervalFourier q (↑(Q + 1 - q : ℕ) : ℤ) (fareyCutoffLength Q q t) (k + m) *
        completeKloosterman q (-k) d := by
  rw [fareyReciprocal, sum_farey_cutoff_eq_range ht]
  have hfourier (r : ZMod q) :
      ZMod.stdAddChar (m * r) * reciprocalPhase q d r = (q : ℂ)⁻¹ *
        ∑ k : ZMod q, ZMod.stdAddChar ((k + m) * r) * completeKloosterman q (-k) d := by
    rw [reciprocalPhase_fourier, mul_left_comm, mul_sum]
    refine congrArg (fun z : ℂ => (q : ℂ)⁻¹ * z) (sum_congr rfl (fun k _ => ?_))
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul, add_comm m k]
  simp_rw [hfourier]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]
  simp only [intervalFourier, Int.cast_natCast]

theorem fareyReciprocal_norm_le_complete {Q q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ)
    {t B : ℝ} (ht : 0 < t) (hB : ∀ k : ZMod q, ‖completeKloosterman q k d‖ ≤ B) :
    ‖fareyReciprocal Q q m d t‖ ≤ (3 + 2 * Real.log q) * B := by
  let A : ℤ := ↑(Q + 1 - q : ℕ)
  let L := fareyCutoffLength Q q t
  let F (k : ZMod q) := intervalFourier q A L (k + m)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hsum : ∑ k : ZMod q, ‖F k‖ ≤ (q : ℝ) * (3 + 2 * Real.log q) := by
    have heq := Equiv.sum_comp (Equiv.addRight m) (fun k : ZMod q => ‖intervalFourier q A L k‖)
    change ∑ k : ZMod q, ‖F k‖ = _ at heq
    rw [heq]
    exact intervalFourier_lone A L (min_le_left ..)
  rw [fareyReciprocal_completion m d ht, norm_mul, norm_inv, Complex.norm_natCast]
  change (q : ℝ)⁻¹ * ‖∑ k : ZMod q, F k * completeKloosterman q (-k) d‖ ≤ _
  calc
    _ ≤ (q : ℝ)⁻¹ * (∑ k : ZMod q, ‖F k‖ * B) := by
      gcongr
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (-k)) (norm_nonneg _)
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hB₀
    _ = _ := by field_simp

private theorem farey_complete_weil {q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by
  have hp (p k : ℕ) (_ : Fact p.Prime) (a b : ℤ)
      (hprim : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ b) :
      ‖Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.completeKloosterman
        (p ^ k) (a : ZMod (p ^ k)) b‖ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ) := by
    change ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) b‖ ≤ _
    by_cases hp₂ : p = 2
    · subst p
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        completeKloosterman_two_power_primitive_weil k a b hprim
    · exact completeKloosterman_odd_prime_power_primitive_weil p k hp₂ a b hprim
  have h := Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.completeKloosterman_weil_zmod_of_primitive_prime_power
    hp q m d
  change ‖completeKloosterman q m d‖ ≤ _ at h
  refine h.trans ?_
  gcongr
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)))

/-- Completion loses a logarithm and retains only the gcd of the linear frequency with `q`. -/
theorem fareyReciprocal_weil {Q q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ) {t : ℝ}
    (ht : 0 < t) :
    ‖fareyReciprocal Q q m d t‖ ≤ (3 + 2 * Real.log q) *
      ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q) :=
  fareyReciprocal_norm_le_complete m d ht (fun k => farey_complete_weil k d)

/-- Truncation by a mediant cutoff costs one logarithm of the maximum Fourier coefficient. -/
theorem farey_weighted_norm_le_dft {Q q : ℕ} [NeZero q] (F : ZMod q → ℂ) {t B : ℝ}
    (ht : 0 < t) (hB : ∀ k, ‖ZMod.dft F k‖ ≤ B) :
    ‖∑ v : ZMod q, (if t ≤ fareyWidth Q q v then F v else 0)‖ ≤ (3 + 2 * Real.log q) * B := by
  let A : ℤ := ↑(Q + 1 - q : ℕ)
  let L := fareyCutoffLength Q q t
  have heq : (∑ v : ZMod q, if t ≤ fareyWidth Q q v then F v else 0) = (q : ℂ)⁻¹ *
      ∑ k : ZMod q, intervalFourier q A L k * ZMod.dft F k := by
    have hInv (u : ZMod q) : F u = (q : ℂ)⁻¹ *
        ∑ k : ZMod q, ZMod.stdAddChar (k * u) * ZMod.dft F k := by
      simpa only [ZMod.invDFT_apply, smul_eq_mul] using
        (congrFun (ZMod.dft.symm_apply_apply F) u).symm
    rw [sum_farey_cutoff_eq_range ht]
    simp_rw [hInv]
    rw [← mul_sum, sum_comm]
    simp_rw [← sum_mul]
    simp only [intervalFourier, A, L, Int.cast_natCast]
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  calc
    _ ≤ (q : ℝ)⁻¹ * (∑ k : ZMod q, ‖intervalFourier q A L k‖ * B) := by
      gcongr
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (intervalFourier_lone A L (min_le_left ..)) (by positivity)) hB₀
    _ = _ := by field_simp

/-- A reciprocal phase on one CRT factor, with arbitrary weight on the other factor. -/
def fareyCrtPhase {r s : ℕ} [NeZero s] (h : r.Coprime s) (W : ZMod r → ℂ)
    (m : ZMod s) (d : ℤ) (v : ZMod (r * s)) : ℂ :=
  let p := ZMod.chineseRemainder h v
  W p.1 * (ZMod.stdAddChar (m * p.2) * reciprocalPhase s d p.2)

private theorem farey_dft_crt_eq {r s : ℕ} [NeZero r] [NeZero s] (h : r.Coprime s)
    (W : ZMod r → ℂ) (m : ZMod s) (d : ℤ) (k : ZMod (r * s)) :
    ZMod.dft (fareyCrtPhase h W m d) k =
      (∑ u : ZMod r, ZMod.stdAddChar (-((r.gcdB s : ZMod r) * (ZMod.chineseRemainder h k).1) * u) * W u) *
      completeKloosterman s (m - (r.gcdA s : ZMod s) * (ZMod.chineseRemainder h k).2) d := by
  let e := ZMod.chineseRemainder h
  let a := (r.gcdB s : ZMod r) * (e k).1
  let b := (r.gcdA s : ZMod s) * (e k).2
  let P (p : ZMod r × ZMod s) := (ZMod.stdAddChar (-a * p.1) * W p.1) *
    (ZMod.stdAddChar ((m - b) * p.2) * reciprocalPhase s d p.2)
  rw [ZMod.dft_apply, completeKloosterman, sum_mul]
  simp_rw [mul_sum, smul_eq_mul]
  change _ = ∑ u : ZMod r, ∑ v : ZMod s, P (u, v)
  rw [← Fintype.sum_prod_type P]
  apply Fintype.sum_equiv e.toEquiv
  intro v
  change ZMod.stdAddChar (-(v * k)) * fareyCrtPhase h W m d v = P (e v)
  rw [stdAddChar_crt r s h]
  simp only [fareyCrtPhase, P, a, b, e, map_neg, map_mul, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_mul, Prod.snd_mul]
  have h₁ : (r.gcdB s : ZMod r) *
      (-((ZMod.chineseRemainder h v).1 * (ZMod.chineseRemainder h k).1)) =
      -((r.gcdB s : ZMod r) * (ZMod.chineseRemainder h k).1) * (ZMod.chineseRemainder h v).1 := by ring
  have h₂ : (r.gcdA s : ZMod s) *
      (-((ZMod.chineseRemainder h v).2 * (ZMod.chineseRemainder h k).2)) =
      -((r.gcdA s : ZMod s) * (ZMod.chineseRemainder h k).2 * (ZMod.chineseRemainder h v).2) := by ring
  rw [h₁, h₂, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- An arbitrary bounded weight at the bad CRT factor preserves the Weil saving at the good factor. -/
theorem farey_weighted_crt_weil {Q r s : ℕ} [NeZero r] [NeZero s] (h : r.Coprime s)
    (W : ZMod r → ℂ) (m : ZMod s) (d : ℤ) {t B : ℝ} (ht : 0 < t) (hW : ∀ u, ‖W u‖ ≤ B) :
    ‖∑ v : ZMod (r * s), (if t ≤ fareyWidth Q (r * s) v then fareyCrtPhase h W m d v else 0)‖ ≤
      (3 + 2 * Real.log (r * s : ℕ)) *
        ((r : ℝ) * B * ((s.divisors.card : ℝ) * Real.sqrt (s.gcd d.natAbs) * Real.sqrt s)) := by
  apply farey_weighted_norm_le_dft _ ht
  intro k
  rw [farey_dft_crt_eq, norm_mul]
  have hbound : ‖∑ u : ZMod r, ZMod.stdAddChar
      (-((r.gcdB s : ZMod r) * (ZMod.chineseRemainder h k).1) * u) * W u‖ ≤ (r : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, stdAddChar_norm, one_mul]
    calc
      _ ≤ ∑ _u : ZMod r, B := sum_le_sum fun u _ => hW u
      _ = _ := by simp [ZMod.card]
  exact mul_le_mul hbound (farey_complete_weil _ d) (norm_nonneg _) ((norm_nonneg _).trans hbound)

/-- A weight supported on units can be summed over residues or over units at the same cutoff. -/
theorem sum_farey_cutoff_eq_units_of_support {Q q : ℕ} [NeZero q] (F : ZMod q → ℂ)
    (hF : ∀ v, ¬ IsUnit v → F v = 0) (t : ℝ) :
    (∑ v : ZMod q, if t ≤ fareyWidth Q q v then F v else 0) =
      ∑ u : (ZMod q)ˣ, if t ≤ fareyWidth Q q (u : ZMod q) then F (u : ZMod q) else 0 := by
  classical
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hnu : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hF u hnu]
  · intro u
    rfl

private theorem sum_inv_sqrt_le (M : ℕ) :
    ∑ j ∈ Icc 1 M, (Real.sqrt (j : ℝ))⁻¹ ≤ 2 * Real.sqrt M := by
  have hstep (j : ℕ) : (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ ≤
      2 * (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt j) := by
    have hpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    have hs := Real.sq_sqrt hpos.le
    have h's := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
    push_cast at hs ⊢
    nlinarith only [hs, h's, sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j)]
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : insert (M + 1) (Icc 1 M) = Icc 1 (M + 1) :=
      insert_Icc_right_eq_Icc_succ (a := 1) (b := M) (show 1 ≤ M + 1 by omega)
    rw [← hIcc, sum_insert (by simp)]
    have h := hstep M
    linarith

/-- The gcd factor in the completed sums costs at most a divisor count after summation. -/
theorem sum_farey_gcd_weight_le {N : ℕ} (hN : 0 < N) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, Real.sqrt (q.gcd N : ℕ) / Real.sqrt q ≤
      2 * Real.sqrt Q * (N.divisors.card : ℝ) := by
  classical
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ N.divisors,
        if d ∣ q then Real.sqrt (d : ℝ) / Real.sqrt q else 0 := by
      apply sum_le_sum
      intro q _
      have hm : q.gcd N ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q N, hN.ne'⟩
      have hs := single_le_sum (f := fun d : ℕ => if d ∣ q then
        Real.sqrt (d : ℝ) / Real.sqrt q else 0)
        (fun d _ => by split_ifs <;> positivity) hm
      simpa [Nat.gcd_dvd_left] using hs
    _ = ∑ d ∈ N.divisors, ∑ q ∈ Icc 1 Q,
        if d ∣ q then Real.sqrt (d : ℝ) / Real.sqrt q else 0 := sum_comm
    _ ≤ ∑ _d ∈ N.divisors, 2 * Real.sqrt Q := by
      apply sum_le_sum
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      rw [← sum_filter]
      have heq : (∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), Real.sqrt (d : ℝ) / Real.sqrt q) =
          ∑ j ∈ Icc 1 (Q / d), (Real.sqrt (j : ℝ))⁻¹ := by
        symm
        refine sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d j⟩
          · exact Nat.mul_pos hdpos hj₁
          · rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hdpos).mp hj₂
        · intro j _ k _ h
          exact Nat.eq_of_mul_eq_mul_left hdpos h
        · intro q hq
          obtain ⟨hqmem, ⟨j, rfl⟩⟩ := mem_filter.mp hq
          obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hqmem
          refine ⟨j, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra! hj
            have : j = 0 := by omega
            simp [this] at hq₁
          · exact (Nat.le_div_iff_mul_le hdpos).mpr (by simpa only [mul_comm j d] using hq₂)
        · intro j hj
          have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
          have hjR : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
          rw [Nat.cast_mul, Real.sqrt_mul hdR.le]
          field_simp
      rw [heq]
      exact (sum_inv_sqrt_le _).trans (by
        gcongr
        exact Nat.div_le_self ..)
    _ = _ := by simp [mul_comm]

-- Adapted from the divisor bound of caciniep in FordDivisorParityGrhClosure.
private theorem farey_prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ S, f x) ^ r = ∏ x ∈ S, (f x) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

theorem farey_divisors_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ M * (n : ℝ) ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set c : ℝ := (2 : ℝ) ^ δ - 1
  have hc_pos : 0 < c := by linarith
  set B : ℝ := max 1 (1 / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨B ^ P₀, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hn_prod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hfac, farey_prod_rpow_eq _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  have hratio : (n.divisors.card : ℝ) / (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    rw [hcard_prod, hn_prod, Finset.prod_div_distrib]
  have hfactor_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < P₀ then B else 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set e := n.factorization p
    have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ δ) ^ e := by positivity
    split_ifs with hlt
    · have hbase : 1 + c ≤ (p : ℝ) ^ δ := by
        have : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
        linarith
      have hbern : 1 + (e : ℝ) * c ≤ ((p : ℝ) ^ δ) ^ e := by
        have h1 : 1 + (e : ℝ) * c ≤ (1 + c) ^ e := one_add_mul_le_pow (by linarith) e
        exact h1.trans (pow_le_pow_left₀ (by linarith) hbase e)
      rw [div_le_iff₀ hpow_pos]
      have hB_ge_inv : 1 / c ≤ B := le_max_right _ _
      have hBc : 1 ≤ B * c := by
        have := mul_le_mul_of_nonneg_right hB_ge_inv hc_pos.le
        rwa [one_div_mul_cancel hc_pos.ne'] at this
      calc
        (e : ℝ) + 1 ≤ B * 1 + (e : ℝ) * (B * c) := by nlinarith
        _ = B * (1 + (e : ℝ) * c) := by ring
        _ ≤ B * ((p : ℝ) ^ δ) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
    · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hbase2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      rw [div_le_one hpow_pos]
      have he2 : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
        linarith
      exact he2.trans (pow_le_pow_left₀ (by norm_num) hbase2 e)
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤ B ^ P₀ := by
    rw [hratio]
    calc
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p)
          ≤ ∏ p ∈ n.primeFactors, (if p < P₀ then B else 1) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor_le
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P₀), B := by
            rw [← Finset.prod_filter]
      _ = B ^ (n.primeFactors.filter (fun p => p < P₀)).card := by
            rw [Finset.prod_const]
      _ ≤ B ^ P₀ := by
            refine pow_le_pow_right₀ hB1 ?_
            have hsub : n.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) δ)] at hprod_le

private def fareyInvSqrtHom : ℕ →* ℝ where
  toFun n := (Real.sqrt (n : ℝ))⁻¹
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev, mul_comm]

/-- The inverse square roots of the integers supported on a finite prime set are summable. -/
theorem farey_factored_inv_sqrt_summable (S : Finset ℕ) :
    Summable (fun n : Nat.factoredNumbers S => (Real.sqrt (n.val : ℝ))⁻¹) := by
  have hp {p : ℕ} (h : p.Prime) : ‖fareyInvSqrtHom p‖ < 1 := by
    change ‖(Real.sqrt (p : ℝ))⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    have hlt : (1 : ℝ) < p := by exact_mod_cast h.one_lt
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hlt
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hp S).2.summable

theorem sum_farey_factored_inv_sqrt_le (S : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ,
      ∑ r ∈ (Icc 1 Q).filter (fun r => r ∈ Nat.factoredNumbers S), (Real.sqrt (r : ℝ))⁻¹ ≤ C := by
  let f : ℕ → ℝ := Set.indicator (Nat.factoredNumbers S) (fun r => (Real.sqrt (r : ℝ))⁻¹)
  have hsum : Summable f := summable_subtype_iff_indicator.mp (farey_factored_inv_sqrt_summable S)
  have hnonneg (r : ℕ) : 0 ≤ f r := by
    unfold f Set.indicator
    split_ifs <;> positivity
  refine ⟨∑' r, f r, tsum_nonneg hnonneg, fun Q => ?_⟩
  rw [sum_filter]
  calc
    _ = ∑ r ∈ Icc 1 Q, f r := by
      apply sum_congr rfl
      intro r _
      by_cases h : r ∈ Nat.factoredNumbers S <;> simp [f, h]
    _ ≤ _ := hsum.sum_le_tsum _ (fun r _ => hnonneg r)

/-- The part of `q` supported on the bad primes. -/
def fareyBadPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  (q.primeFactorsList.filter (fun p => p ∈ S)).prod

/-- The part of `q` supported on the remaining primes. -/
def fareyGoodPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  (q.primeFactorsList.filter (fun p => p ∉ S)).prod

theorem farey_parts_mul {q : ℕ} (hq : q ≠ 0) (S : Finset ℕ) :
    fareyBadPart S q * fareyGoodPart S q = q := by
  simpa only [fareyBadPart, fareyGoodPart, List.map_id] using
    (List.prod_map_filter_mul_prod_map_filter_not (· ∈ S) id q.primeFactorsList).trans
      (by simpa only [List.map_id] using Nat.prod_primeFactorsList hq)

theorem farey_bad_part_factored (S : Finset ℕ) (q : ℕ) :
    fareyBadPart S q ∈ Nat.factoredNumbers S := Nat.prod_mem_factoredNumbers S q

theorem farey_parts_coprime (S : Finset ℕ) (q : ℕ) :
    (fareyBadPart S q).Coprime (fareyGoodPart S q) := by
  rw [fareyGoodPart, Nat.coprime_list_prod_right_iff]
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp)
  have hnot : p ∉ S := by simpa only [decide_eq_true_eq] using List.of_mem_filter hp
  exact (hp'.factoredNumbers_coprime hnot (farey_bad_part_factored S q)).symm

theorem farey_good_part_coprime {D : ℕ} (hD : D ≠ 0) (q : ℕ) :
    (fareyGoodPart D.primeFactors q).Coprime D := by
  rw [fareyGoodPart, Nat.coprime_list_prod_left_iff]
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp)
  have hnot : p ∉ D.primeFactors := by simpa only [decide_eq_true_eq] using List.of_mem_filter hp
  exact hp'.coprime_iff_not_dvd.mpr (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hp', hd, hD⟩))

/-- Summation over the CRT factors preserves the square-root saving in the Farey modulus. -/
theorem sum_farey_good_gcd_weight_le (S : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ Q : ℕ,
      (∑ q ∈ Icc 1 Q, Real.sqrt ((fareyGoodPart S q).gcd N : ℕ) / Real.sqrt (fareyGoodPart S q)) ≤
        C * Real.sqrt Q * (N.divisors.card : ℝ) := by
  obtain ⟨C, hC, hsum⟩ := sum_farey_factored_inv_sqrt_le S
  refine ⟨2 * C, by positivity, fun {N} hN Q => ?_⟩
  let B := (Icc 1 Q).filter (fun r => r ∈ Nat.factoredNumbers S)
  let T := B.sigma (fun r => Icc 1 (Q / r))
  let e (q : ℕ) : Σ _r : ℕ, ℕ := ⟨fareyBadPart S q, fareyGoodPart S q⟩
  let F (s : ℕ) := Real.sqrt (s.gcd N : ℕ) / Real.sqrt (s : ℝ)
  have he : Set.InjOn e (Icc 1 Q) := by
    intro q hq q' hq' h
    have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
    have hq'0 : q' ≠ 0 := by have := (mem_Icc.mp hq').1; omega
    have hm := congrArg (fun p : Σ _r : ℕ, ℕ => p.1 * p.2) h
    change fareyBadPart S q * fareyGoodPart S q = fareyBadPart S q' * fareyGoodPart S q' at hm
    rwa [farey_parts_mul hq0 S, farey_parts_mul hq'0 S] at hm
  have ht : (Icc 1 Q).image e ⊆ T := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hmul := farey_parts_mul (by omega : q ≠ 0) S
    have hr : 0 < fareyBadPart S q := Nat.pos_of_ne_zero (farey_bad_part_factored S q).1
    have hs : 0 < fareyGoodPart S q := by
      by_contra! h
      have hz : fareyGoodPart S q = 0 := by omega
      rw [hz, mul_zero] at hmul
      omega
    have hrQ : fareyBadPart S q ≤ Q := (Nat.le_of_dvd hq1 ⟨_, hmul.symm⟩).trans hqQ
    have hsQ : fareyGoodPart S q ≤ Q / fareyBadPart S q := by
      apply (Nat.le_div_iff_mul_le hr).mpr
      rwa [mul_comm, hmul]
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, hrQ⟩, farey_bad_part_factored S q⟩,
      mem_Icc.mpr ⟨hs, hsQ⟩⟩
  calc
    _ ≤ ∑ p ∈ T, F p.2 :=
      sum_le_sum_of_injOn e he ht (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
    _ = ∑ r ∈ B, ∑ s ∈ Icc 1 (Q / r), F s := sum_sigma ..
    _ ≤ ∑ r ∈ B, 2 * Real.sqrt (Q / r : ℕ) * (N.divisors.card : ℝ) :=
      sum_le_sum fun r _ => sum_farey_gcd_weight_le hN (Q / r)
    _ ≤ ∑ r ∈ B, (Real.sqrt (r : ℝ))⁻¹ * (2 * Real.sqrt Q * (N.divisors.card : ℝ)) := by
      apply sum_le_sum
      intro r hr
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hr).1).1
      have hdiv : ((Q / r : ℕ) : ℝ) ≤ (Q : ℝ) / r := Nat.cast_div_le
      have hsqrt := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv] at hsqrt
      calc
        _ ≤ 2 * (Real.sqrt Q * (Real.sqrt (r : ℝ))⁻¹) * (N.divisors.card : ℝ) := by gcongr
        _ = _ := by ring
    _ = (∑ r ∈ B, (Real.sqrt (r : ℝ))⁻¹) * (2 * Real.sqrt Q * (N.divisors.card : ℝ)) := by
      rw [sum_mul]
    _ ≤ C * (2 * Real.sqrt Q * (N.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (hsum Q) (by positivity)
    _ = _ := by ring

/-- Sum the divisor, logarithm and gcd factors from the completed Farey sums. -/
theorem sum_farey_weil_weights_le (S : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N Q : ℕ}, 0 < N → 0 < Q →
      (∑ q ∈ Icc 1 Q, (3 + 2 * Real.log q) * ((fareyGoodPart S q).divisors.card : ℝ) *
        (Real.sqrt ((fareyGoodPart S q).gcd N : ℕ) / Real.sqrt (fareyGoodPart S q))) ≤
          C * (Q : ℝ) ^ (1 / 2 + (δ + δ)) * (N : ℝ) ^ δ := by
  obtain ⟨C, hC, hgcd⟩ := sum_farey_good_gcd_weight_le S
  obtain ⟨M, hM, hcard⟩ := farey_divisors_card_le_rpow δ hδ
  let L := 3 + 2 / δ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L * M * C * M, by positivity, fun {N Q} hN hQ => ?_⟩
  let A := (Q : ℝ) ^ δ
  let G (q : ℕ) := Real.sqrt ((fareyGoodPart S q).gcd N : ℕ) / Real.sqrt (fareyGoodPart S q)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hA₁ : 1 ≤ A := Real.one_le_rpow (by exact_mod_cast hQ) hδ.le
  have hA : 0 ≤ A := by positivity
  have hweight (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (3 + 2 * Real.log q) * ((fareyGoodPart S q).divisors.card : ℝ) ≤ (L * A) * (M * A) := by
    obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq₁
    have hqR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hpow : (q : ℝ) ^ δ ≤ A := Real.rpow_le_rpow hq0.le hqR hδ.le
    have hlog₀ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 δ)
    rw [Real.log_rpow hq0] at hlog₀
    have hlog : Real.log q ≤ A / δ := (le_div_iff₀ hδ).mpr (by nlinarith only [hlog₀, hpow])
    have hlog' : 3 + 2 * Real.log q ≤ L * A := by
      calc
        _ ≤ 3 * A + 2 * (A / δ) := by linarith only [hlog, hA₁]
        _ = _ := by dsimp [L]; ring
    have hmul := farey_parts_mul (by omega : q ≠ 0) S
    have hgood : 0 < fareyGoodPart S q := by
      by_contra! h
      have : fareyGoodPart S q = 0 := by omega
      rw [this, mul_zero] at hmul
      omega
    have hgQ : fareyGoodPart S q ≤ Q := (Nat.le_of_dvd hq₁ ⟨_, by rw [mul_comm, hmul]⟩).trans hqQ
    have hgQR : (fareyGoodPart S q : ℝ) ≤ Q := by exact_mod_cast hgQ
    have hcard' : ((fareyGoodPart S q).divisors.card : ℝ) ≤ M * A := (hcard _ hgood).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hgQR hδ.le) (by positivity))
    exact mul_le_mul hlog' hcard' (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (L * A) * (M * A) * G q := by
      exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hweight q hq) (by positivity)
    _ = (L * A) * (M * A) * ∑ q ∈ Icc 1 Q, G q := by rw [mul_sum]
    _ ≤ (L * A) * (M * A) * (C * Real.sqrt Q * (N.divisors.card : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (hgcd hN Q) (by positivity)
    _ ≤ (L * A) * (M * A) * (C * Real.sqrt Q * (M * (N : ℝ) ^ δ)) := by
      gcongr
      exact hcard N hN
    _ = _ := by
      rw [Real.rpow_add hQpos, Real.rpow_add hQpos, Real.sqrt_eq_rpow]
      dsimp [A]
      ring

end

end KloostermanQuaternary
