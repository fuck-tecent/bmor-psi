import Conjectures.Erdos.P269.Part21
noncomputable section
/- Inlined local module SourceStageForecastRosterBound. -/
section



/-! Bound the slots and saved charts using the forecast tree before picking any current return. -/

namespace Erdos269Proof

open scoped BigOperators Classical

theorem sourceStage_forecast_slot_count {ι J : Type*} (slots : Finset ι) (cones : Finset J)
    (n bands : ℕ) (assign : ι → J × (Fin n → Fin (bands + 1)))
    (hcone : ∀ a ∈ slots, (assign a).1 ∈ cones) (hinj : Set.InjOn assign slots) :
    slots.card ≤ cones.card * (bands + 1) ^ n := by
  let all := cones ×ˢ (Finset.univ : Finset (Fin n → Fin (bands + 1)))
  have hmap : ∀ a ∈ slots, assign a ∈ all := fun a ha =>
    Finset.mem_product.mpr ⟨hcone a ha, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card_of_injOn assign hmap hinj
  simpa only [all, Finset.card_product, Finset.card_univ, sourceStage_width_tuple_card] using hcard

theorem sourceStage_forecast_saved_entry_count {J : Type*}
    (roster : ℕ → List J) (next : ℕ → J → List J) (entries : Finset J) (steps arity : ℕ)
    (harity : 1 ≤ arity)
    (hnext : ∀ i < steps, roster (i + 1) = (roster i).flatMap (next i))
    (hchildren : ∀ i < steps, ∀ t ∈ roster i, (next i t).length ≤ arity)
    (hsaved : ∀ j ∈ entries, ∃ i ≤ steps, j ∈ roster i) :
    entries.card ≤ (steps + 1) * ((roster 0).length * arity ^ steps) := by
  let candidates := (Finset.range (steps + 1)).biUnion (fun i => (roster i).toFinset)
  have hsub : entries ⊆ candidates := by
    intro j hj
    obtain ⟨i, hi, hmem⟩ := hsaved j hj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), List.mem_toFinset.mpr hmem⟩
  calc
    _ ≤ candidates.card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (steps + 1), ((roster i).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (steps + 1), (roster 0).length * arity ^ steps := by
      apply Finset.sum_le_sum
      intro i hi
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ ≤ (roster i).length := List.toFinset_card_le (roster i)
        _ ≤ (roster 0).length * arity ^ i := sourceStage_forecast_level_card roster next i arity
          (fun j hj => hnext j (hj.trans_le hle)) (fun j hj => hchildren j (hj.trans_le hle))
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (zero_lt_one.trans_le harity) hle)
    _ = _ := by simp

end Erdos269Proof

end

/- Inlined local module SourceStageCertifiedRoster. -/
section


/-! Assemble a source packet while retaining each resolved child's stage certificate. -/

namespace Erdos269Proof

theorem sourceStage_resolve_certified_leaves {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (domain : SourceStageDomain X) (leaves : List (SourceStageLeaf X n))
    (valid : RecursiveSourceChart X → Prop)
    (resolve : ∀ l ∈ leaves,
      let chart : SourceStageRawChart X k := ⟨R.endpointGates l.bands, l.masks, fun x _ m => R.clip x m⟩
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ valid out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m) :
    ∃ roster : RecursiveSourceRoster X, roster.length = leaves.length ∧
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, domain x h m →
        (leaves.map (fun l => l.value R x h m)).sum = recursiveSourceRosterCount roster x h m := by
  induction leaves with
  | nil => exact ⟨[], rfl, by simp, fun _ _ _ _ => rfl⟩
  | cons first rest ih =>
    obtain ⟨tail, htail, hvalid, hsum⟩ := ih (fun l hl => resolve l (List.mem_cons_of_mem _ hl))
    obtain ⟨child, hrank, hchild, heq⟩ := resolve first List.mem_cons_self
    refine ⟨(first.weight, child) :: tail, by simp [htail], ?_, ?_⟩
    · simpa only [List.forall_mem_cons] using And.intro (And.intro hrank hchild) hvalid
    · intro x h m hd
      change first.value R x h m + (rest.map (fun l => l.value R x h m)).sum =
        first.weight * child.count x h m + recursiveSourceRosterCount tail x h m
      rw [hsum x h m hd]
      unfold SourceStageLeaf.value
      rw [sourceStageAlignedCount_eq_raw, heq x h m hd]

theorem SourceStageConePlan.reduce_certified {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (P : SourceStageConePlan X ι k good allowed U e) (valid : RecursiveSourceChart X → Prop)
    (resolve : ∀ leaf : SourceStageLeaf X P.rowCount, (∀ i, leaf.tuple i ≤ P.tuple i) →
      ¬ P.short leaf.tuple →
      (∀ i, P.rows.hasWidth allowed i (leaf.bands i) (P.bandWidth i (leaf.tuple i))) →
      (∃ S ⊆ U, leaf.masks = sourceStageShiftMasks P.masks (sourceStageOffset e S)) →
      let chart : SourceStageRawChart X k :=
        ⟨P.rows.endpointGates leaf.bands, leaf.masks, fun x _ m => P.rows.clip x m⟩
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ valid out ∧
        ∀ x h m, good x h m → allowed m → chart.count x h m = out.count x h m) :
    ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => P.count S x h m) = recursiveSourceRosterCount roster x h m := by
  classical
  obtain ⟨leaves, hleaves, hpacket⟩ :=
    sourceStage_width_descent P.rows allowed good P.masks e P.reindex P.bandWidth P.tuple
      P.short P.slot P.slotInjective P.shortAboveBottom P.clockPeriods P.clockErrors
      P.tuple P.bands U (fun _ => le_rfl) P.initialWidths
      (fun t htop _ hs => P.slotAvailable t htop hs)
  let domain : SourceStageDomain X := fun x h m => good x h m ∧ allowed m
  have hresolve (leaf : SourceStageLeaf X P.rowCount) (hl : leaf ∈ leaves) :
      let chart : SourceStageRawChart X k :=
        ⟨P.rows.endpointGates leaf.bands, leaf.masks, fun x _ m => P.rows.clip x m⟩
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ valid out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
    rcases hleaves leaf hl with ⟨htuple, hshort, hwidth, hmasks⟩
    obtain ⟨out, hrank, hvalid, hcount⟩ := resolve leaf htuple hshort hwidth hmasks
    exact ⟨out, hrank, hvalid, fun (x : X) (h m : ℤ) (hd : domain x h m) => hcount x h m hd.1 hd.2⟩
  obtain ⟨roster, _, hvalid, hcount⟩ :=
    sourceStage_resolve_certified_leaves P.rows domain leaves valid hresolve
  exact ⟨roster, hvalid, fun x h m hg hm => (hpacket x h m hg hm).trans (hcount x h m ⟨hg, hm⟩)⟩

theorem sourceStage_full_certified_packet {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (components : List (ℤ × SourceStageConePlan X ι k good allowed U e))
    (valid : RecursiveSourceChart X → Prop) (A : ℤ) (f : X → ℤ → ℤ → ℤ)
    (aligned : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m →
      f x (h + m * sourceStageOffset e S) (A * m) =
        (components.map (fun term => term.1 * term.2.count S x h m)).sum)
    (reduced : ∀ term ∈ components, ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => term.2.count S x h m) = recursiveSourceRosterCount roster x h m) :
    ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => f x (h + m * sourceStageOffset e S) (A * m)) =
          recursiveSourceRosterCount roster x h m := by
  classical
  have hjoin : ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, good x h m → allowed m →
        (components.map (fun t => t.1 * sourceStagePacketSum U
          (fun S => t.2.count S x h m))).sum = recursiveSourceRosterCount roster x h m := by
    clear aligned A f
    induction components with
    | nil => exact ⟨[], by simp, fun _ _ _ _ _ => rfl⟩
    | cons first rest ih =>
      obtain ⟨head, hhead, hfirst⟩ := reduced first List.mem_cons_self
      obtain ⟨tail, htail, hrest⟩ := ih (fun t ht => reduced t (List.mem_cons_of_mem _ ht))
      let scaled := head.map (fun t => (first.1 * t.1, t.2))
      refine ⟨scaled ++ tail, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with hs | hs
        · obtain ⟨prior, hp, rfl⟩ := List.mem_map.mp hs
          exact hhead prior hp
        · exact htail t hs
      · intro x h m hg hm
        simp only [List.map_cons, List.sum_cons, hfirst x h m hg hm, hrest x h m hg hm]
        unfold recursiveSourceRosterCount
        simp only [scaled, List.map_append, List.sum_append, List.map_map, Function.comp_def]
        congr 1
        rw [← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro prior _
        ring
  obtain ⟨roster, hvalid, hcount⟩ := hjoin
  refine ⟨roster, hvalid, ?_⟩
  intro x h m hg hm
  calc
    _ = sourceStagePacketSum U (fun S => (components.map (fun t =>
      t.1 * t.2.count S x h m)).sum) := sourceStagePacketSum_congr U _ _
        (fun S hS => aligned S hS x h m hg hm)
    _ = (components.map (fun t => t.1 * sourceStagePacketSum U (fun S =>
      t.2.count S x h m))).sum := by
      rw [sourceStagePacketSum_list]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      exact sourceStagePacketSum_mul U t.1 _
    _ = _ := hcount x h m hg hm

theorem sourceStage_join_certified_roster_packet {X ι : Type*}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} (U : Finset ι) (e : ι → ℤ) (A : ℤ)
    (old : RecursiveSourceRoster X) (valid : RecursiveSourceChart X → Prop)
    (reduced : ∀ head ∈ old, ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, valid t.2) ∧
      (∀ (c : ℤ) (k : ℕ) (chart : SourceStageRawChart X k), (c, .continued k chart) ∈ roster →
        ∃ (k₀ : ℕ) (parent : SourceStageRawChart X k₀), head.2 = .continued k₀ parent ∧ k < k₀) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => head.1 * head.2.count x (h + m * sourceStageOffset e S) (A * m)) =
          recursiveSourceRosterCount roster x h m) :
    ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, valid t.2) ∧
      (∀ (c : ℤ) (k : ℕ) (chart : SourceStageRawChart X k), (c, .continued k chart) ∈ roster →
        ∃ (c₀ : ℤ) (k₀ : ℕ) (parent : SourceStageRawChart X k₀), (c₀, .continued k₀ parent) ∈ old ∧ k < k₀) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => recursiveSourceRosterCount old x (h + m * sourceStageOffset e S) (A * m)) =
          recursiveSourceRosterCount roster x h m := by
  induction old with
  | nil =>
    refine ⟨[], by simp, by simp, ?_⟩
    intro x h m _ _
    simp [recursiveSourceRosterCount, sourceStagePacketSum]
  | cons first rest ih =>
    obtain ⟨head, hvHead, hrHead, hcHead⟩ := reduced first List.mem_cons_self
    obtain ⟨tail, hvTail, hrTail, hcTail⟩ := ih (fun t ht => reduced t (List.mem_cons_of_mem _ ht))
    refine ⟨head ++ tail, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hvHead t ht
      · exact hvTail t ht
    · intro c k chart ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨k₀, p₀, heq, hk⟩ := hrHead c k chart ht
        exact ⟨first.1, k₀, p₀, by simpa [← heq] using List.mem_cons_self (a := first) (l := rest), hk⟩
      · obtain ⟨c₀, k₀, p₀, hp₀, hk⟩ := hrTail c k chart ht
        exact ⟨c₀, k₀, p₀, List.mem_cons_of_mem _ hp₀, hk⟩
    · intro x h m hg hm
      have hadd (f g : Finset ι → ℤ) : sourceStagePacketSum U (fun S => f S + g S) =
          sourceStagePacketSum U f + sourceStagePacketSum U g := by
        simp only [sourceStagePacketSum, mul_add, Finset.sum_add_distrib]
      change sourceStagePacketSum U (fun S =>
        first.1 * first.2.count x (h + m * sourceStageOffset e S) (A * m) +
        recursiveSourceRosterCount rest x (h + m * sourceStageOffset e S) (A * m)) = _
      rw [hadd, hcHead x h m hg hm, hcTail x h m hg hm]
      simp [recursiveSourceRosterCount]

end Erdos269Proof

end

/- Inlined local module SourceStageEndpointHeights. -/
section


/-! Width descent changes an endpoint only by a signed source-clock increment. -/
namespace Erdos269Proof

open scoped BigOperators Classical

theorem sourceStageBandDifference_endpoint_origin {δ : ℝ} {band : List SourceStageEndpoint}
    {child : ℤ × List SourceStageEndpoint} (hc : child ∈ sourceStageBandDifference δ band)
    {a : SourceStageEndpoint} (ha : a ∈ child.2) :
    ∃ b ∈ band, a.scale = b.scale ∨ a.scale = b.scale + δ := by
  induction band generalizing child with
  | nil => simp [sourceStageBandDifference] at hc
  | cons b rest ih =>
    simp only [sourceStageBandDifference, List.mem_cons, List.mem_map] at hc
    rcases hc with h | h | ⟨prior,hp,h⟩
    · subst child
      simp only [List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | rfl | ⟨c,hc,rfl⟩
      · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨b, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, Or.inr rfl⟩
    · subst child
      simp only [List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | rfl | ⟨c,hc,rfl⟩
      · exact ⟨b, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨b, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, Or.inr rfl⟩
    · subst child
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
      · obtain ⟨old,hold,hs⟩ := ih hp ha
        exact ⟨old, List.mem_cons_of_mem _ hold, hs⟩

theorem sourceStageBandChildren_endpoint_origin {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ)
    {child : ℤ × SourceStageBands n} (hc : child ∈ sourceStageBandChildren B δ)
    (i : Fin n) {a : SourceStageEndpoint} (ha : a ∈ child.2 i) :
    ∃ b ∈ B i, a.scale = b.scale ∨ a.scale = b.scale + δ i := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  by_cases hi : i = j
  · subst i
    have ha' : a ∈ b.2 := by simpa only [sourceStageMixedBands, ite_true] using ha
    exact sourceStageBandDifference_endpoint_origin hb ha'
  · by_cases hij : i < j
    · have ha' : a ∈ B i := by
        simpa only [sourceStageMixedBands, ite_eq_right hi, ite_eq_left hij] using ha
      exact ⟨a,ha',Or.inl rfl⟩
    · have ha' : a ∈ (B i).map (·.shift (δ i)) := by
        simpa only [sourceStageMixedBands, ite_eq_right hi, ite_eq_right hij, sourceStageShiftBands] using ha
      obtain ⟨old,hold,rfl⟩ := List.mem_map.mp ha'
      exact ⟨old,hold,Or.inr rfl⟩

theorem sourceStageBandChildren_endpoint_height {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ)
    {child : ℤ × SourceStageBands n} (hc : child ∈ sourceStageBandChildren B δ)
    {H J : ℝ} (hJ : 0 ≤ J) (hB : ∀ i, ∀ a ∈ B i, |a.scale| ≤ H)
    (hδ : ∀ i, |δ i| ≤ J) :
    ∀ i, ∀ a ∈ child.2 i, |a.scale| ≤ H + J := by
  intro i a ha
  obtain ⟨b,hb,h | h⟩ := sourceStageBandChildren_endpoint_origin B δ hc i ha
  · exact h ▸ ((hB i b hb).trans (le_add_of_nonneg_right hJ))
  · rw [h]
    exact (abs_add_le _ _).trans (add_le_add (hB i b hb) (hδ i))

theorem sourceStageBandChildren_endpoint_den {n : ℕ} (B : SourceStageBands n) (δ : Fin n → ℝ)
    {child : ℤ × SourceStageBands n} (hc : child ∈ sourceStageBandChildren B δ)
    (D : ℕ) (hB : ∀ i, ∀ a ∈ B i, ∃ x : ℚ, (x : ℝ) = a.scale ∧ x.den ∣ D)
    (hδ : ∀ i, ∃ x : ℚ, (x : ℝ) = δ i ∧ x.den ∣ D) :
    ∀ i, ∀ a ∈ child.2 i, ∃ x : ℚ, (x : ℝ) = a.scale ∧ x.den ∣ D := by
  intro i a ha
  obtain ⟨b,hb,h | h⟩ := sourceStageBandChildren_endpoint_origin B δ hc i ha
  · exact h ▸ hB i b hb
  · obtain ⟨x,hx,hxd⟩ := hB i b hb
    obtain ⟨y,hy,hyd⟩ := hδ i
    exact ⟨x + y, by rw [Rat.cast_add,hx,hy,h],
      (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hxd hyd)⟩

theorem SourceStageRows.increment_arithmetic {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    (i : Fin n) (N : Fin k → ℤ) (u : ℚ) (D : ℕ) (hu : (u : ℝ) = R.own i)
    (hden : u.den ∣ D) (hrow : ∀ j, R.row i (Pi.single j 1) = (N j : ℝ))
    (e : ℤ) (d : Fin k → ℤ) {H E J : ℝ} (hH : 0 ≤ H)
    (huH : |R.own i| ≤ H) (hnH : ∀ j, |(N j : ℝ)| ≤ H)
    (he : |(e : ℝ)| ≤ E) (hd : ∀ j, |(d j : ℝ)| ≤ J) :
    ∃ inc : ℚ, (inc : ℝ) = R.increment e d i ∧ inc.den ∣ D ∧
      |(inc : ℝ)| ≤ H * E + (k : ℝ) * H * J := by
  let v : ℤ := ∑ j, N j * d j
  have hv : (v : ℝ) = R.row i (fun j => (d j : ℝ)) := by
    have hvec : (fun j => (d j : ℝ)) = ∑ j, (d j : ℝ) • Pi.single j (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    conv_rhs => rw [hvec]
    simp only [v, Int.cast_sum, Int.cast_mul, map_sum, map_smul, smul_eq_mul, hrow]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hvH : |(v : ℝ)| ≤ (k : ℝ) * H * J := by
    simp only [v, Int.cast_sum, Int.cast_mul]
    calc
      _ ≤ ∑ j, |(N j : ℝ) * (d j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, H * J := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hnH j) (hd j) (abs_nonneg _) hH)
      _ = _ := by simp [mul_assoc]
  let inc : ℚ := u * (e : ℚ) - (v : ℚ)
  have hD₁ : (u * (e : ℚ)).den ∣ D :=
    (Rat.mul_den_dvd _ _).trans (by simpa using hden)
  have hD₂ : ((v : ℚ).den : ℕ) ∣ D := by rw [Rat.den_intCast]; exact one_dvd D
  refine ⟨inc, ?_, (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hD₁ hD₂), ?_⟩
  · simp only [inc, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, hu, hv, SourceStageRows.increment]
  · simp only [inc, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, hu]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul huH he (abs_nonneg _) hH) hvH





end Erdos269Proof

end

/- Inlined local module SourceStageBandOrigins. -/
section


/-! Each saved endpoint is an incoming endpoint shifted along an actual subset of the slots. -/

namespace Erdos269Proof

open scoped BigOperators

def SourceStageBandOrigins {ι : Type*} {n : ℕ} (initial final : SourceStageBands n)
    (slots : Finset ι) (increment : ι → Fin n → ℝ) : Prop :=
  ∀ i a, a ∈ final i → ∃ b ∈ initial i, ∃ S ⊆ slots, a.scale = b.scale + ∑ s ∈ S, increment s i

theorem SourceStageBandOrigins.after_split {ι : Type*} [DecidableEq ι] {n : ℕ}
    (initial final : SourceStageBands n) (slots : Finset ι) (increment : ι → Fin n → ℝ)
    {s : ι} (hs : s ∈ slots) {child : ℤ × SourceStageBands n}
    (hc : child ∈ sourceStageBandChildren initial (increment s))
    (origins : SourceStageBandOrigins child.2 final (slots.erase s) increment) :
    SourceStageBandOrigins initial final slots increment := by
  intro i a ha
  obtain ⟨b, hb, T, hT, heq⟩ := origins i a ha
  obtain ⟨c, hc', hc'' | hc''⟩ := sourceStageBandChildren_endpoint_origin initial (increment s) hc i hb
  · exact ⟨c, hc', T, hT.trans (Finset.erase_subset _ _), hc'' ▸ heq⟩
  · have hn : s ∉ T := fun hin => Finset.notMem_erase _ _ (hT hin)
    refine ⟨c, hc', insert s T, Finset.insert_subset hs (hT.trans (Finset.erase_subset _ _)), ?_⟩
    rw [heq, hc'', Finset.sum_insert hn, add_assoc]

theorem SourceStageRows.increment_offset {X ι : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (e : ι → ℤ) (d : ι → Fin k → ℤ) (S : Finset ι) (i : Fin n) :
    R.increment (sourceStageOffset e S) (sourceStageOffset d S) i =
      ∑ a ∈ S, R.increment (e a) (d a) i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sourceStageOffset, SourceStageRows.increment]
    exact map_zero _
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    simp only [sourceStageOffset, Finset.sum_insert ha, SourceStageRows.increment, Int.cast_add, Pi.add_apply]
    rw [show (fun j => (d a j : ℝ) + ((∑ s ∈ S, d s) j : ℝ)) =
      (fun j => (d a j : ℝ)) + (fun j => ((∑ s ∈ S, d s) j : ℝ)) from rfl, map_add]
    ring

theorem SourceStageRows.shifted_band_origins {X ι : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (e : ι → ℤ) (d : ι → Fin k → ℤ)
    (B : SourceStageBands n) {S U : Finset ι} (hS : S ⊆ U) :
    SourceStageBandOrigins B
      (sourceStageShiftBands B (R.increment (sourceStageOffset e S) (sourceStageOffset d S)))
      U (fun j => R.increment (e j) (d j)) := by
  intro i a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact ⟨b, hb, S, hS, congrArg (b.scale + ·) (R.increment_offset e d S i)⟩

end Erdos269Proof

end

/- Inlined local module SourceStageWidthForecastBound. -/
section



/-! Explicit uniform size of the signed width-descent roster. -/

open scoped BigOperators

namespace Erdos269Proof

private theorem flatMap_length_bound {X Y : Type*} (L : List X) (f : X → List Y) (b : ℕ)
    (hb : ∀ x ∈ L, (f x).length ≤ b) : (L.flatMap f).length ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have hx := hb x List.mem_cons_self
    have ht := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))
    omega

theorem sourceStage_width_descent_bounded {ι X : Type*} [DecidableEq ι] {k n : ℕ}
    (R : SourceStageRows X k n) (allowed : ℤ → Prop) (good : X → ℤ → ℤ → Prop)
    (masks : SourceStageMasks X) (e : ι → ℤ) (d : ι → Fin k → ℤ)
    (bandWidth : Fin n → ℕ → ℝ) (top : Fin n → ℕ)
    (short : (Fin n → ℕ) → Prop) (slot : (Fin n → ℕ) → ι)
    (hinjective : Set.InjOn slot {t | ∀ i, t i ≤ top i})
    (hshort : ∀ t, (∀ i, t i ≤ top i) → short t → ∀ i, 0 < t i)
    (hperiod : ∀ t, (∀ i, t i ≤ top i) → short t →
      ∀ x h m, good x h m → allowed m →
      ∀ f ∈ masks, ∀ H : ℤ, f x (H + m * e (slot t)) m ↔ f x H m)
    (herror : ∀ t, (∀ i, t i ≤ top i) → short t →
      ∀ i (m : ℤ), allowed m →
        |(m : ℝ) * R.increment (e (slot t)) (d (slot t)) i| ≤ bandWidth i (t i - 1))
    (tuple : Fin n → ℕ) (B : SourceStageBands n) (U : Finset ι)
    (hvalid : ∀ i, tuple i ≤ top i)
    (hwidth : ∀ i, R.hasWidth allowed i (B i) (bandWidth i (tuple i)))
    (havailable : ∀ t, (∀ i, t i ≤ top i) → (∑ i, t i) ≤ ∑ i, tuple i →
      short t → slot t ∈ U)
    (Bmax : ℕ) (hBmax : 1 ≤ Bmax)
    (hbudget : 2 * (sourceStageEndpointCount B + ∑ i, tuple i) ≤ Bmax) :
    ∃ leaves : List (SourceStageLeaf X n),
      leaves.length ≤ Bmax ^ ((∑ i, tuple i) + 1) * 2 ^ U.card ∧
      (∀ l ∈ leaves, (∀ i, l.tuple i ≤ tuple i) ∧ ¬ short l.tuple ∧
        sourceStageEndpointCount l.bands ≤ sourceStageEndpointCount B + ∑ i, tuple i ∧
        SourceStageBandOrigins B l.bands U (fun j => R.increment (e j) (d j)) ∧
        (∀ i, R.hasWidth allowed i (l.bands i) (bandWidth i (l.tuple i))) ∧
        ∃ S ⊆ U, l.masks = sourceStageShiftMasks masks (sourceStageOffset e S)) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => sourceStageAlignedCount R masks B x h m
          (sourceStageOffset e S) (sourceStageOffset d S)) =
        (leaves.map (fun l => l.value R x h m)).sum := by
  classical
  induction ht : (∑ i, tuple i) using Nat.strong_induction_on generalizing tuple B U with
  | _ t ih =>
    by_cases hs : short tuple
    · let a := slot tuple
      have ha : a ∈ U := havailable tuple hvalid le_rfl hs
      let V := U.erase a
      let δ := R.increment (e a) (d a)
      let children := sourceStageBandChildren B δ
      have hchild (child : ℤ × SourceStageBands n) (hc : child ∈ children) :
          ∃ leaves : List (SourceStageLeaf X n),
            leaves.length ≤ Bmax ^ t * 2 ^ U.card ∧
            (∀ l ∈ leaves, (∀ i, l.tuple i ≤ tuple i) ∧ ¬ short l.tuple ∧
              sourceStageEndpointCount l.bands ≤ sourceStageEndpointCount B + ∑ i, tuple i ∧
              SourceStageBandOrigins B l.bands U (fun j => R.increment (e j) (d j)) ∧
              (∀ i, R.hasWidth allowed i (l.bands i) (bandWidth i (l.tuple i))) ∧
              ∃ S ⊆ V, l.masks = sourceStageShiftMasks masks (sourceStageOffset e S)) ∧
            ∀ x h m, good x h m → allowed m →
              sourceStagePacketSum V (fun S => sourceStageAlignedCount R masks child.2 x h m
                (sourceStageOffset e S) (sourceStageOffset d S)) =
              (leaves.map (fun l => l.value R x h m)).sum := by
        obtain ⟨next, hle, hlt, hw⟩ :=
          sourceStageBandChild_decrease R allowed bandWidth tuple B δ hwidth
            (hshort tuple hvalid hs) (herror tuple hvalid hs) hc
        have hvalid' : ∀ i, next i ≤ top i := fun i => (hle i).trans (hvalid i)
        have havail' : ∀ u, (∀ i, u i ≤ top i) → (∑ i, u i) ≤ ∑ i, next i →
            short u → slot u ∈ V := by
          intro u hu hsize hsu
          apply Finset.mem_erase.mpr
          have husize := lt_of_le_of_lt hsize hlt
          refine ⟨?_, havailable u hu husize.le hsu⟩
          intro hsame
          have htu := hinjective hu hvalid hsame
          exact (ne_of_lt husize) (congrArg (fun f : Fin n → ℕ => ∑ i, f i) htu)
        have hbudget' : 2 * (sourceStageEndpointCount child.2 + ∑ i, next i) ≤ Bmax := by
          rw [sourceStageBandChild_endpointCount B δ hc]
          omega
        obtain ⟨ls, hlen, hls, heq⟩ := ih (∑ i, next i) (ht ▸ hlt) next child.2 V
          hvalid' hw havail' hbudget' rfl
        have hpow : Bmax ^ ((∑ i, next i) + 1) ≤ Bmax ^ t :=
          Nat.pow_le_pow_right (zero_lt_one.trans_le hBmax) (by omega)
        have hV : 2 ^ V.card ≤ 2 ^ U.card :=
          Nat.pow_le_pow_right (by decide) (Finset.card_le_card (Finset.erase_subset _ _))
        refine ⟨ls, hlen.trans (Nat.mul_le_mul hpow hV), ?_, heq⟩
        intro l hl
        obtain ⟨hle', hshort', hends, horigin, hrest⟩ := hls l hl
        have hends' : sourceStageEndpointCount l.bands ≤ sourceStageEndpointCount B + ∑ i, tuple i := by
          rw [sourceStageBandChild_endpointCount B δ hc] at hends
          omega
        exact ⟨fun i => (hle' i).trans (hle i), hshort', hends',
          SourceStageBandOrigins.after_split B l.bands U _ ha hc horigin, hrest⟩
      choose output hlen hout heq using hchild
      let signed := fun (c : ℤ × SourceStageBands n) (l : SourceStageLeaf X n) =>
        { l with weight := -c.1 * l.weight }
      let leaves := children.attach.flatMap (fun c => (output c.val c.property).map (signed c.val))
      refine ⟨leaves, ?_, ?_, ?_⟩
      · have hchildren : children.length ≤ Bmax := by
          change (sourceStageBandChildren B δ).length ≤ Bmax
          rw [sourceStageBandChildren_length]
          omega
        calc
          leaves.length ≤ children.attach.length * (Bmax ^ t * 2 ^ U.card) :=
            flatMap_length_bound _ _ _ (fun c _ => by
              simpa only [List.length_map] using hlen c.val c.property)
          _ ≤ Bmax * (Bmax ^ t * 2 ^ U.card) :=
            Nat.mul_le_mul_right _ (by simpa only [List.length_attach] using hchildren)
          _ = Bmax ^ (t + 1) * 2 ^ U.card := by
            rw [pow_succ', mul_assoc]
      · intro l hl
        simp only [leaves, List.mem_flatMap, List.mem_map] at hl
        obtain ⟨c, _, l', hu, rfl⟩ := hl
        obtain ⟨hle, hshort', hends, horigin, hwidth', S, hSV, hm⟩ := hout c.val c.property l' hu
        exact ⟨hle, hshort', ht ▸ hends, horigin, hwidth', S, hSV.trans (Finset.erase_subset _ _), hm⟩
      · intro x h m hg hm
        have hins : insert a V = U := Finset.insert_erase ha
        have hna : a ∉ V := Finset.notMem_erase _ _
        rw [← hins, sourceStagePacket_pair R masks B V hna e d x h m
          (hperiod tuple hvalid hs x h m hg hm)]
        change (children.map (fun c => -c.1 * sourceStagePacketSum V (fun S =>
          sourceStageAlignedCount R masks c.2 x h m (sourceStageOffset e S)
            (sourceStageOffset d S)))).sum = _
        calc
          _ = (children.attach.map (fun c => -c.val.1 * sourceStagePacketSum V (fun S =>
            sourceStageAlignedCount R masks c.val.2 x h m (sourceStageOffset e S)
              (sourceStageOffset d S)))).sum := by
            have hattach := congrArg (fun L => (L.map (fun c => -c.1 * sourceStagePacketSum V (fun S =>
              sourceStageAlignedCount R masks c.2 x h m (sourceStageOffset e S)
                (sourceStageOffset d S)))).sum) (List.attach_map_subtype_val children).symm
            simpa only [List.map_map, Function.comp_def] using hattach
          _ = _ := by
            simp only [leaves, List.flatMap, List.map_flatten, List.sum_flatten,
              List.map_map, Function.comp_def]
            congr 1
            apply List.map_congr_left
            intro c _
            rw [heq c.val c.property x h m hg hm, ← List.sum_map_mul_left]
            apply congrArg List.sum
            apply List.map_congr_left
            intro l _
            simp only [signed, SourceStageLeaf.value]
            ring
    · let expand (S : Finset ι) : SourceStageLeaf X n :=
        ⟨(-1 : ℤ) ^ (U.card - S.card), sourceStageShiftMasks masks (sourceStageOffset e S),
          sourceStageShiftBands B (R.increment (sourceStageOffset e S) (sourceStageOffset d S)),
          tuple⟩
      refine ⟨U.powerset.toList.map expand, ?_, ?_, ?_⟩
      · simp only [List.length_map, Finset.length_toList, Finset.card_powerset]
        have hpow : 1 ≤ Bmax ^ (t + 1) := by
          exact Nat.pow_pos (zero_lt_one.trans_le hBmax)
        simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ U.card) hpow
      · intro l hl
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hl
        have hends : sourceStageEndpointCount (expand S).bands = sourceStageEndpointCount B := by
          simp [expand, sourceStageEndpointCount, sourceStageShiftBands]
        have hS' := Finset.mem_powerset.mp (Finset.mem_toList.mp hS)
        exact ⟨fun _ => le_rfl, hs, hends.le.trans (Nat.le_add_right _ _),
          R.shifted_band_origins e d B hS', fun i => R.hasWidth_shift (hwidth i) _,
          S, Finset.mem_powerset.mp (Finset.mem_toList.mp hS), rfl⟩
      · intro x h m _ _
        unfold sourceStagePacketSum
        simp only [List.map_map, Function.comp_def]
        rw [Finset.sum_map_toList]
        apply Finset.sum_congr rfl
        intro S _
        unfold SourceStageLeaf.value expand
        rw [← sourceStageAlignedCount_freeze]

end Erdos269Proof

end

/- Inlined local module SourceStageBoundedRoster. -/
section



/-! The actual certified chart reductions respect the forecast branching budget. -/

namespace Erdos269Proof

open scoped BigOperators

theorem SourceStageConePlan.reduce_certified_bounded {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (P : SourceStageConePlan X ι k good allowed U e) (valid : RecursiveSourceChart X → Prop)
    (Bmax : ℕ) (hBmax : 1 ≤ Bmax)
    (hbudget : 2 * (sourceStageEndpointCount P.bands + ∑ i, P.tuple i) ≤ Bmax)
    (resolve : ∀ leaf : SourceStageLeaf X P.rowCount, (∀ i, leaf.tuple i ≤ P.tuple i) →
      ¬ P.short leaf.tuple →
      sourceStageEndpointCount leaf.bands ≤ sourceStageEndpointCount P.bands + ∑ i, P.tuple i →
      SourceStageBandOrigins P.bands leaf.bands U (fun j => P.rows.increment (e j) (P.reindex j)) →
      (∀ i, P.rows.hasWidth allowed i (leaf.bands i) (P.bandWidth i (leaf.tuple i))) →
      (∃ S ⊆ U, leaf.masks = sourceStageShiftMasks P.masks (sourceStageOffset e S)) →
      let chart : SourceStageRawChart X k :=
        ⟨P.rows.endpointGates leaf.bands, leaf.masks, fun x _ m => P.rows.clip x m⟩
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ valid out ∧
        ∀ x h m, good x h m → allowed m → chart.count x h m = out.count x h m) :
    ∃ roster : RecursiveSourceRoster X,
      roster.length ≤ Bmax ^ ((∑ i, P.tuple i) + 1) * 2 ^ U.card ∧
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => P.count S x h m) = recursiveSourceRosterCount roster x h m := by
  classical
  obtain ⟨leaves, hlength, hleaves, hpacket⟩ :=
    sourceStage_width_descent_bounded P.rows allowed good P.masks e P.reindex P.bandWidth P.tuple
      P.short P.slot P.slotInjective P.shortAboveBottom P.clockPeriods P.clockErrors
      P.tuple P.bands U (fun _ => le_rfl) P.initialWidths
      (fun t htop _ hs => P.slotAvailable t htop hs) Bmax hBmax hbudget
  let domain : SourceStageDomain X := fun x h m => good x h m ∧ allowed m
  have hresolve (leaf : SourceStageLeaf X P.rowCount) (hl : leaf ∈ leaves) :
      let chart : SourceStageRawChart X k :=
        ⟨P.rows.endpointGates leaf.bands, leaf.masks, fun x _ m => P.rows.clip x m⟩
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ valid out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
    rcases hleaves leaf hl with ⟨htuple, hshort, hends, horigin, hwidth, hmasks⟩
    obtain ⟨out, hrank, hvalid, hcount⟩ := resolve leaf htuple hshort hends horigin hwidth hmasks
    exact ⟨out, hrank, hvalid, fun (x : X) (h m : ℤ) (hd : domain x h m) => hcount x h m hd.1 hd.2⟩
  obtain ⟨roster, hlen, hvalid, hcount⟩ :=
    sourceStage_resolve_certified_leaves P.rows domain leaves valid hresolve
  refine ⟨roster, by rwa [hlen], hvalid, fun x h m hg hm => ?_⟩
  exact (hpacket x h m hg hm).trans (hcount x h m ⟨hg, hm⟩)

theorem sourceStage_sum_bounded_rosters {X J : Type*}
    (pieces : List J) (cap : ℕ) (domain : SourceStageDomain X) (effect : J → X → ℤ → ℤ → ℤ)
    (valid : J → (ℤ × RecursiveSourceChart X) → Prop)
    (reduce : ∀ j ∈ pieces, ∃ roster : RecursiveSourceRoster X,
      roster.length ≤ cap ∧ (∀ t ∈ roster, valid j t) ∧
      ∀ x h m, domain x h m → effect j x h m = recursiveSourceRosterCount roster x h m) :
    ∃ roster : RecursiveSourceRoster X,
      roster.length ≤ pieces.length * cap ∧ (∀ t ∈ roster, ∃ j ∈ pieces, valid j t) ∧
      ∀ x h m, domain x h m → (pieces.map (fun j => effect j x h m)).sum = recursiveSourceRosterCount roster x h m := by
  induction pieces with
  | nil => exact ⟨[], by simp, by simp, fun _ _ _ _ => rfl⟩
  | cons j rest ih =>
    obtain ⟨head, hhead, hvalid, heq⟩ := reduce j List.mem_cons_self
    obtain ⟨tail, htail, hvalidTail, heqTail⟩ := ih (fun k hk => reduce k (List.mem_cons_of_mem _ hk))
    refine ⟨head ++ tail, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ⟨j, List.mem_cons_self, hvalid t ht⟩
      · obtain ⟨k, hk, hv⟩ := hvalidTail t ht
        exact ⟨k, List.mem_cons_of_mem _ hk, hv⟩
    · intro x h m hd
      simp [heq x h m hd, heqTail x h m hd, recursiveSourceRosterCount]

end Erdos269Proof

end

/- Inlined local module SourceStageBoundedPacket. -/
section



/-! The whole signed packet has a preclock size bound from its cone, endpoint and width caps. -/

namespace Erdos269Proof

open scoped BigOperators

def sourceStagePacketArity (cones endpoints widths slots : ℕ) : ℕ :=
  max 1 cones * (max 1 (2 * (endpoints + widths))) ^ (widths + 1) * 2 ^ slots

theorem sourceStage_packet_arity_positive (cones endpoints widths slots : ℕ) :
    1 ≤ sourceStagePacketArity cones endpoints widths slots := by
  unfold sourceStagePacketArity
  exact Nat.mul_pos (Nat.mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (Nat.pow_pos (zero_lt_one.trans_le (le_max_left _ _)))) (Nat.pow_pos (by decide))

theorem sourceStage_full_bounded_packet {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (pieces : List (ℤ × SourceStageConePlan X ι k good allowed U e))
    (valid : RecursiveSourceChart X → Prop) (A : ℤ) (f : X → ℤ → ℤ → ℤ)
    (cones endpoints widths slots : ℕ) (hcones : pieces.length ≤ cones) (hslots : U.card ≤ slots)
    (hcap : ∀ t ∈ pieces, sourceStageEndpointCount t.2.bands ≤ endpoints ∧ (∑ j, t.2.tuple j) ≤ widths)
    (aligned : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m →
      f x (h + m * sourceStageOffset e S) (A * m) =
        (pieces.map (fun term => term.1 * term.2.count S x h m)).sum)
    (resolve : ∀ t ∈ pieces, ∀ leaf : SourceStageLeaf X t.2.rowCount,
      (∀ j, leaf.tuple j ≤ t.2.tuple j) → ¬ t.2.short leaf.tuple →
      sourceStageEndpointCount leaf.bands ≤ endpoints + widths →
      SourceStageBandOrigins t.2.bands leaf.bands U (fun j => t.2.rows.increment (e j) (t.2.reindex j)) →
      (∀ j, t.2.rows.hasWidth allowed j (leaf.bands j) (t.2.bandWidth j (leaf.tuple j))) →
      (∃ S ⊆ U, leaf.masks = sourceStageShiftMasks t.2.masks (sourceStageOffset e S)) →
      let chart : SourceStageRawChart X k :=
        ⟨t.2.rows.endpointGates leaf.bands, leaf.masks, fun x _ m => t.2.rows.clip x m⟩
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ valid out ∧
        ∀ x h m, good x h m → allowed m → chart.count x h m = out.count x h m) :
    ∃ roster : RecursiveSourceRoster X, roster.length ≤ sourceStagePacketArity cones endpoints widths slots ∧
      (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => f x (h + m * sourceStageOffset e S) (A * m)) =
          recursiveSourceRosterCount roster x h m := by
  let Bmax := max 1 (2 * (endpoints + widths))
  let cap := Bmax ^ (widths + 1) * 2 ^ slots
  let domain : SourceStageDomain X := fun x h m => good x h m ∧ allowed m
  let effect := fun (t : ℤ × SourceStageConePlan X ι k good allowed U e) x h m =>
    t.1 * sourceStagePacketSum U (fun S => t.2.count S x h m)
  obtain ⟨roster, hlen, hvalid, heq⟩ := sourceStage_sum_bounded_rosters pieces cap domain effect
    (fun _ t => t.2.continuedRanksBelow k ∧ valid t.2) (fun t ht => by
      have hwidth := hcap t ht
      have hbudget : 2 * (sourceStageEndpointCount t.2.bands + ∑ j, t.2.tuple j) ≤ Bmax :=
        (Nat.mul_le_mul_left _ (Nat.add_le_add hwidth.1 hwidth.2)).trans (le_max_right _ _)
      obtain ⟨subroster, hnum, hsub, hcount⟩ := t.2.reduce_certified_bounded valid Bmax
        (le_max_left _ _) hbudget (fun leaf htop hshort hends =>
          resolve t ht leaf htop hshort (hends.trans (Nat.add_le_add hwidth.1 hwidth.2)))
      let scaled : RecursiveSourceRoster X := subroster.map (fun s => (t.1 * s.1, s.2))
      refine ⟨scaled, ?_, ?_, ?_⟩
      · change (subroster.map _).length ≤ cap
        rw [List.length_map]
        exact hnum.trans (Nat.mul_le_mul
          (Nat.pow_le_pow_right (zero_lt_one.trans_le (le_max_left _ _)) (Nat.add_le_add_right hwidth.2 1))
          (Nat.pow_le_pow_right (by decide) hslots))
      · intro s hs
        obtain ⟨prior, hp, rfl⟩ := List.mem_map.mp hs
        exact hsub prior hp
      · intro x h m hdom
        change t.1 * sourceStagePacketSum U (fun S => t.2.count S x h m) = _
        rw [hcount x h m hdom.1 hdom.2]
        simp only [recursiveSourceRosterCount, scaled, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro s _
        ring)
  have hlen' : roster.length ≤ sourceStagePacketArity cones endpoints widths slots := by
    unfold sourceStagePacketArity
    rw [mul_assoc]
    exact hlen.trans (Nat.mul_le_mul_right cap (hcones.trans (le_max_right _ _)))
  refine ⟨roster, hlen', fun t ht => (hvalid t ht).choose_spec.2, ?_⟩
  intro x h m hg hm
  calc
    _ = sourceStagePacketSum U (fun S => (pieces.map (fun t =>
      t.1 * t.2.count S x h m)).sum) := sourceStagePacketSum_congr U _ _ (fun S hS => aligned S hS x h m hg hm)
    _ = (pieces.map (fun t => effect t x h m)).sum := by
      rw [sourceStagePacketSum_list]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      exact sourceStagePacketSum_mul U t.1 _
    _ = _ := heq x h m ⟨hg, hm⟩

theorem sourceStage_bounded_passive_packet {X ι : Type*} (U : Finset ι) (clock : ι → ℤ)
    (amp c : ℤ) (chart : RecursiveSourceChart X) (cones endpoints widths slots : ℕ)
    (hslots : U.card ≤ slots) :
    let roster := U.powerset.toList.map (fun S =>
      ((-1 : ℤ) ^ (U.card - S.card) * c, chart.translateLabels (sourceStageOffset clock S) amp))
    roster.length ≤ sourceStagePacketArity cones endpoints widths slots ∧
      ∀ x h m, sourceStagePacketSum U (fun S => c * chart.count x
        (h + m * sourceStageOffset clock S) (amp * m)) = recursiveSourceRosterCount roster x h m := by
  refine ⟨?_, recursiveSource_outerWord_packet U clock amp c chart⟩
  simp only [List.length_map, Finset.length_toList, Finset.card_powerset]
  apply (Nat.pow_le_pow_right (by decide) hslots).trans
  unfold sourceStagePacketArity
  have hpos : 1 ≤ max 1 cones * (max 1 (2 * (endpoints + widths))) ^ (widths + 1) :=
    Nat.mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (Nat.pow_pos (zero_lt_one.trans_le (le_max_left _ _)))
  simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ slots) hpos

end Erdos269Proof

end

/- Inlined local module SourceStageClips. -/
section



/-! Inclusion and exclusion for the common aligned clip, with cap bounds from a constituent. -/

namespace Erdos269Proof

open scoped BigOperators Classical

theorem sourceStage_common_clip_cells {ι G : Type*} [AddCommGroup G]
    (cap : Finset G) (shifts : ι → G) (packets : Finset (Finset ι)) (f : G → ℤ) :
    (∑ z ∈ commonSourceClip cap shifts packets, f z) =
      ∑ C : packets.powerset.filter (·.Nonempty), (-1 : ℤ) ^ (C.val.card + 1) *
        ∑ z ∈ C.val.inf' (Finset.mem_filter.mp C.property).2
          (fun S => cap.image (fun z => z - ∑ a ∈ S, shifts a)), f z := by
  classical
  simpa [commonSourceClip, zsmul_eq_mul] using
    Finset.inclusion_exclusion_sum_biUnion packets
      (fun S => cap.image (fun z => z - ∑ a ∈ S, shifts a)) f

theorem sourceStage_clip_cell_subset {ι G : Type*} [DecidableEq G] [AddCommGroup G]
    (cap : Finset G) (shifts : ι → G)
    (C : Finset (Finset ι)) (hC : C.Nonempty) (T : Finset ι) (hT : T ∈ C) :
    C.inf' hC (fun S => cap.image (fun z => z - ∑ a ∈ S, shifts a)) ⊆
      cap.image (fun z => z - ∑ a ∈ T, shifts a) :=
  Finset.inf'_le _ hT

theorem sourceStage_box_cell_membership {T : Type*} {k : ℕ}
    (cells : Finset T) (hcell : cells.Nonempty) (box : Finset (Fin k → ℤ))
    (low high z : Fin k → ℤ) (translate : T → Fin k → ℤ) (m : ℤ)
    (hbox : ∀ w, w ∈ box ↔ ∀ i, m * low i ≤ w i ∧ w i ≤ m * high i) :
    z ∈ cells.inf' hcell (fun j => box.image (fun w => w - m • translate j)) ↔
      ∀ j ∈ cells, ∀ i,
        m * (low i - translate j i) ≤ z i ∧ z i ≤ m * (high i - translate j i) := by
  rw [← Finset.singleton_subset_iff, Finset.le_inf'_iff]
  simp only [Finset.le_eq_subset, Finset.singleton_subset_iff]
  have htrans (j : T) : z ∈ box.image (fun w => w - m • translate j) ↔
      z + m • translate j ∈ box := by
    constructor
    · intro hz
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hz
      rw [← heq, sub_add_cancel]
      exact hw
    · intro hz
      exact Finset.mem_image.mpr ⟨z + m • translate j, hz, add_sub_cancel_right _ _⟩
  simp_rw [htrans, hbox]
  constructor <;> intro haz j hj i
  · obtain ⟨ha, hb⟩ := haz j hj i
    change m * low i ≤ z i + m * translate j i at ha
    change z i + m * translate j i ≤ m * high i at hb
    simp only [mul_sub]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := haz j hj i
    simp only [mul_sub] at ha hb
    change m * low i ≤ z i + m * translate j i ∧ z i + m * translate j i ≤ m * high i
    exact ⟨by linarith, by linarith⟩

theorem sourceStage_shifted_clip_width {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) {allowed : ℤ → Prop} {i : Fin n} {W : ℝ}
    (d : Fin k → ℤ) (clip : X → ℤ → Finset (Fin k → ℤ))
    (hsub : ∀ x m, clip x m ⊆ (R.clip x m).image (fun z => z - m • d))
    (hwidth : ∃ center : X → ℝ, ∃ c : ℝ, ∀ x m, allowed m → ∀ z ∈ R.clip x m,
      |R.row i (fun j => (z j : ℝ)) - center x - (m : ℝ) * c| ≤ W)
    (B : List SourceStageEndpoint) :
    ({ R with clip := clip }).hasWidth allowed i B W := by
  obtain ⟨center, c, hc⟩ := hwidth
  refine Or.inl ⟨center, c - R.row i (fun j => (d j : ℝ)), ?_⟩
  intro x m hm z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hsub x m hz)
  have hcast : (fun j => (((w - m • d) j : ℤ) : ℝ)) =
      (fun j => (w j : ℝ)) - (m : ℝ) • (fun j => (d j : ℝ)) := by
    funext j
    simp
  simp only at *
  rw [hcast, map_sub, map_smul, smul_eq_mul]
  have heq : R.row i (fun j => (w j : ℝ)) - (m : ℝ) * R.row i (fun j => (d j : ℝ)) -
      center x - (m : ℝ) * (c - R.row i (fun j => (d j : ℝ))) =
        R.row i (fun j => (w j : ℝ)) - center x - (m : ℝ) * c := by ring
  rw [heq]
  exact hc x m hm w hw

end Erdos269Proof

end

/- Inlined local module SourceStageBoxGates. -/
section



/-! The common clip of a polar cell is represented by its exact homogeneous raw gates. -/

namespace Erdos269Proof

def sourceStageIntegerBox {k : ℕ} (low high : Fin k → ℤ) (m : ℤ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (m * low i) (m * high i))

theorem mem_sourceStageIntegerBox {k : ℕ} (low high z : Fin k → ℤ) (m : ℤ) :
    z ∈ sourceStageIntegerBox low high m ↔ ∀ i, m * low i ≤ z i ∧ z i ≤ m * high i := by
  simp only [sourceStageIntegerBox, Fintype.mem_piFinset, Finset.mem_Icc]

def sourceStageBoxLower {X : Type*} {k : ℕ} (low : Fin k → ℤ) (i : Fin k) : SourceStageGate X k :=
  ⟨-LinearMap.proj i, fun _ => 0, 0, -(low i : ℝ), .weak⟩

def sourceStageBoxUpper {X : Type*} {k : ℕ} (high : Fin k → ℤ) (i : Fin k) : SourceStageGate X k :=
  ⟨LinearMap.proj i, fun _ => 0, 0, high i, .weak⟩

theorem sourceStageBoxLower_holds {X : Type*} {k : ℕ} (low : Fin k → ℤ) (i : Fin k)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (sourceStageBoxLower low i).holds x z h m ↔ m * low i ≤ z i := by
  simp only [sourceStageBoxLower, SourceStageGate.holds, sourceRowValue, upperCondition,
    LinearMap.neg_apply, LinearMap.proj_apply, zero_mul, sub_zero, neg_mul]
  have hcast : ((m * low i : ℤ) : ℝ) = (low i : ℝ) * (m : ℝ) := by push_cast; ring
  rw [← hcast]
  constructor <;> intro hz
  · exact_mod_cast (by linarith : ((m * low i : ℤ) : ℝ) ≤ z i)
  · have hz' : ((m * low i : ℤ) : ℝ) ≤ z i := by exact_mod_cast hz
    linarith

theorem sourceStageBoxUpper_holds {X : Type*} {k : ℕ} (high : Fin k → ℤ) (i : Fin k)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (sourceStageBoxUpper high i).holds x z h m ↔ z i ≤ m * high i := by
  simp only [sourceStageBoxUpper, SourceStageGate.holds, sourceRowValue, upperCondition,
    LinearMap.proj_apply, zero_mul, sub_zero]
  have hcast : ((m * high i : ℤ) : ℝ) = (high i : ℝ) * (m : ℝ) := by push_cast; ring
  rw [← hcast, sub_nonpos]
  exact Int.cast_le

def sourceStageBoxGates {X : Type*} {k : ℕ} (low high : Fin k → ℤ) : List (SourceStageGate X k) :=
  (List.finRange k).flatMap (fun i => [sourceStageBoxLower low i, sourceStageBoxUpper high i])

theorem sourceStage_box_gates_hold {X : Type*} {k : ℕ} (low high z : Fin k → ℤ)
    (x : X) (h m : ℤ) :
    (∀ g ∈ sourceStageBoxGates low high, g.holds x z h m) ↔ z ∈ sourceStageIntegerBox low high m := by
  rw [mem_sourceStageIntegerBox]
  simp only [sourceStageBoxGates, List.forall_mem_flatMap, List.mem_finRange, true_implies,
    List.forall_mem_cons, sourceStageBoxLower_holds, sourceStageBoxUpper_holds]
  simp

noncomputable def sourceStageCellGates {X T : Type*} {k : ℕ} (cells : Finset T)
    (low high : T → Fin k → ℤ) : List (SourceStageGate X k) :=
  cells.toList.flatMap (fun j => sourceStageBoxGates (low j) (high j))

theorem sourceStage_aligned_cell_gates_hold {X T : Type*} {k : ℕ} (cells : Finset T)
    (hne : cells.Nonempty) (low high z : Fin k → ℤ) (shift : T → Fin k → ℤ)
    (x : X) (h m : ℤ) :
    let gates : List (SourceStageGate X k) :=
      sourceStageCellGates cells (fun t => low - shift t) (fun t => high - shift t)
    (∀ g ∈ gates, g.holds x z h m) ↔
      z ∈ cells.inf' hne (fun t => (sourceStageIntegerBox low high m).image (fun w => w - m • shift t)) := by
  dsimp only
  classical
  rw [sourceStage_box_cell_membership cells hne _ low high z shift m (fun w => mem_sourceStageIntegerBox low high w m)]
  simp only [sourceStageCellGates, List.forall_mem_flatMap, Finset.mem_toList,
    sourceStage_box_gates_hold, mem_sourceStageIntegerBox, Pi.sub_apply]

end Erdos269Proof

end

/- Inlined local module SourceStageQuotientBounds. -/
section



/-! A homogeneous ambient box for the next source rank depends only on the old box and section. -/

namespace Erdos269Proof

open scoped BigOperators

noncomputable def sourceStageFiberCoordinateMap {k l q : ℕ}
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker) :
    (Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ) :=
  basis.equivFun.toLinearMap.comp (integerKernelProjection Q sectionMap hsec)

theorem sourceStageFiberCoordinateMap_eq {k l q : ℕ}
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (v : Fin q → ℤ) (z : {z : Fin k → ℤ // Q z = v}) :
    integerFiberCoordinates Q sectionMap hsec v basis z = sourceStageFiberCoordinateMap Q sectionMap hsec basis z :=
  rfl

noncomputable def sourceStageBoxImageRadius {k l : ℕ} (T : (Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ))
    (B : ℤ) (j : Fin l) : ℤ := B * ∑ i, |T (Pi.basisFun ℤ (Fin k) i) j|

private theorem sourceStage_linear_coordinate_expansion {k l : ℕ}
    (T : (Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ)) (z : Fin k → ℤ) (j : Fin l) :
    T z j = ∑ i : Fin k, z i * T (Pi.basisFun ℤ (Fin k) i) j := by
  have hexpand : (∑ i : Fin k, z i • Pi.basisFun ℤ (Fin k) i) = z := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℤ (Fin k)).sum_repr z
  calc
    T z j = T (∑ i : Fin k, z i • Pi.basisFun ℤ (Fin k) i) j :=
      congrArg (fun w => T w j) hexpand.symm
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]

theorem sourceStage_box_linear_image {k l : ℕ} (T : (Fin k → ℤ) →ₗ[ℤ] (Fin l → ℤ))
    (B m : ℤ) (z : Fin k → ℤ) (hz : z ∈ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    T z ∈ sourceStageIntegerBox (-sourceStageBoxImageRadius T B) (sourceStageBoxImageRadius T B) m := by
  apply (mem_sourceStageIntegerBox _ _ _ _).mpr
  intro j
  have hzAbs (i : Fin k) : |z i| ≤ m * B := by
    obtain ⟨hl, hu⟩ := (mem_sourceStageIntegerBox _ _ _ _).mp hz i
    exact abs_le.mpr ⟨by simpa only [mul_neg] using hl, hu⟩
  have hbound : |T z j| ≤ m * sourceStageBoxImageRadius T B j := by
    rw [sourceStage_linear_coordinate_expansion, sourceStageBoxImageRadius, ← mul_assoc, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hzAbs i) (abs_nonneg _)
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  exact ⟨by simpa only [Pi.neg_apply, mul_neg] using hl, hu⟩

theorem SourceStageRawChart.quotient_subset_homogeneous_box {X : Type*} {k l q : ℕ}
    (chart : SourceStageRawChart X k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (β θ : Fin q → ℚ) (x : X) (h m B : ℤ)
    (hbox : chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    let radius := sourceStageBoxImageRadius (sourceStageFiberCoordinateMap Q sectionMap hsec basis) B
    (chart.quotient Q sectionMap hsec basis L β θ).points x h m ⊆ sourceStageIntegerBox (-radius) radius m := by
  classical
  dsimp only
  intro c hc
  let v := rationalVectorNumerators (L x + h • β + m • θ)
  change c ∈ ((chart.points x h m).subtype (fun z => Q z = v)).map
    (integerFiberCoordinates Q sectionMap hsec v basis).toEmbedding at hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
  rw [Equiv.toEmbedding_apply, sourceStageFiberCoordinateMap_eq]
  exact sourceStage_box_linear_image _ B m z (hbox (Finset.mem_subtype.mp hz))

theorem sourceStage_fiber_coordinate_matrix_bound {k l q : ℕ}
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    {BQ BS K : ℝ} (hBQ : 0 ≤ BQ) (hBS : 0 ≤ BS) (hK : 0 ≤ K)
    (hq : ∀ i a, |(Q (Pi.basisFun ℤ (Fin k) i) a : ℝ)| ≤ BQ)
    (hs : ∀ a i, |(sectionMap (Pi.basisFun ℤ (Fin q) a) i : ℝ)| ≤ BS)
    (hbasis : ∀ j i, |((basis j : Fin k → ℤ) i : ℝ)| ≤ K)
    (i : Fin k) (j : Fin l) :
    let T := sourceStageFiberCoordinateMap Q sectionMap hsec basis
    let V := 1 + (q : ℝ) * BQ * BS
    |(T (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤
      (Nat.factorial l : ℝ) * ((k : ℝ) * K ^ 2 + k * K * V) ^ l := by
  let z := Pi.basisFun ℤ (Fin k) i
  let y := integerKernelProjection Q sectionMap hsec z
  have hsBound (a : Fin k) : |(sectionMap (Q z) a : ℝ)| ≤ (q : ℝ) * BQ * BS := by
    rw [sourceStage_linear_coordinate_expansion]
    push_cast
    calc
      |∑ b : Fin q, (Q z b : ℝ) * (sectionMap (Pi.basisFun ℤ (Fin q) b) a : ℝ)|
          ≤ ∑ b : Fin q, |(Q z b : ℝ) * (sectionMap (Pi.basisFun ℤ (Fin q) b) a : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin q, BQ * BS := Finset.sum_le_sum (fun b _ => by
        rw [abs_mul]
        exact mul_le_mul (hq i b) (hs b a) (abs_nonneg _) hBQ)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hz (a : Fin k) : |(z a : ℝ)| ≤ 1 := by
    classical
    simp only [z, Pi.basisFun_apply, Pi.single_apply]
    split <;> norm_num
  have hy (a : Fin k) : |((y : Fin k → ℤ) a : ℝ)| ≤ 1 + (q : ℝ) * BQ * BS := by
    simp only [y, integerKernelProjection_coe, Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (hz a) (hsBound a))
  exact integer_basis_coordinate_bound basis y hK (by positivity) hbasis hy j

end Erdos269Proof

end

/- Inlined local module ForcingSampleProfiles. -/
section



/-! Finite breakpoint profiles for the integer affine interval counts on a forcing sample. -/

namespace Erdos269Proof

noncomputable def forcingBreakpoints (offsets : Finset ℝ) : Finset ℝ := by
  classical
  exact insert 0 (offsets.image fun a => 1 - Int.fract a)

noncomputable def forcingRoundProfile (offsets : Finset ℝ) (x : ℝ) :
    Fin 8 × Fin ((forcingBreakpoints offsets).card + 1) ×
      Fin ((forcingBreakpoints offsets).card + 1) := by
  classical
  let points := forcingBreakpoints offsets
  refine (⟨⌊8 * Int.fract x⌋₊, (Nat.floor_lt (by positivity)).mpr ?_⟩,
    ⟨(points.filter (· < Int.fract x)).card, Nat.lt_succ_of_le
      (Finset.card_filter_le _ _)⟩,
    ⟨(points.filter (· ≤ Int.fract x)).card, Nat.lt_succ_of_le
      (Finset.card_filter_le _ _)⟩)
  norm_num
  linarith [Int.fract_lt_one x]

theorem card_forcingRoundProfile_bound (offsets : Finset ℝ) :
    Fintype.card (Fin 8 × Fin ((forcingBreakpoints offsets).card + 1) ×
      Fin ((forcingBreakpoints offsets).card + 1)) ≤ 8 * (offsets.card + 2) ^ 2 := by
  classical
  have h : (forcingBreakpoints offsets).card ≤ offsets.card + 1 := by
    unfold forcingBreakpoints
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  simp only [Fintype.card_prod, Fintype.card_fin, pow_two]
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega) (by omega))

theorem forcing_cutoff_iff_of_card_eq (points : Finset ℝ)
    (rel : ℝ → ℝ → Prop) [DecidableRel rel]
    (hmono : ∀ z, Monotone (fun x => rel z x)) {x y : ℝ}
    (h : (points.filter (fun z => rel z x)).card = (points.filter (fun z => rel z y)).card)
    {z : ℝ} (hz : z ∈ points) : rel z x ↔ rel z y := by
  have hset : points.filter (fun z => rel z x) = points.filter (fun z => rel z y) := by
    rcases le_total x y with hxy | hyx
    · apply Finset.eq_of_subset_of_card_le _ h.ge
      intro w hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
        hmono w hxy (Finset.mem_filter.mp hw).2⟩
    · symm
      apply Finset.eq_of_subset_of_card_le _ h.le
      intro w hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
        hmono w hyx (Finset.mem_filter.mp hw).2⟩
  simpa only [Finset.mem_filter, hz, true_and] using Finset.ext_iff.mp hset z

private theorem forcingRoundProfile_signs {offsets : Finset ℝ} {x y c : ℝ}
    (h : forcingRoundProfile offsets x = forcingRoundProfile offsets y)
    (hc : c ∈ forcingBreakpoints offsets) :
    (c < Int.fract x ↔ c < Int.fract y) ∧ (c ≤ Int.fract x ↔ c ≤ Int.fract y) := by
  classical
  exact ⟨forcing_cutoff_iff_of_card_eq (forcingBreakpoints offsets) (· < ·)
    (fun _ _ _ hle hlt => hlt.trans_le hle)
    (by simpa only [forcingRoundProfile, Finset.filter_congr_decidable] using
      congrArg (fun k => k.2.1.val) h) hc,
    forcing_cutoff_iff_of_card_eq (forcingBreakpoints offsets) (· ≤ ·)
    (fun _ _ _ hle hlt => hlt.trans hle)
    (by simpa only [forcingRoundProfile, Finset.filter_congr_decidable] using
      congrArg (fun k => k.2.2.val) h) hc⟩

private theorem forcingRoundProfile_interval (offsets : Finset ℝ) (x : ℝ) :
    Int.fract x ∈ Set.Icc ((forcingRoundProfile offsets x).1.val / 8 : ℝ)
      (((forcingRoundProfile offsets x).1.val + 1) / 8 : ℝ) := by
  classical
  change Int.fract x ∈ Set.Icc ((⌊8 * Int.fract x⌋₊ : ℝ) / 8)
    (((⌊8 * Int.fract x⌋₊ : ℝ) + 1) / 8)
  have hf := (Nat.floor_eq_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
    (Int.fract_nonneg x))).mp (rfl : ⌊8 * Int.fract x⌋₊ = ⌊8 * Int.fract x⌋₊)
  exact ⟨by linarith [hf.1], by linarith [hf.2]⟩

private theorem translated_floor_shift_eq {offsets : Finset ℝ} {x y a : ℝ}
    (h : forcingRoundProfile offsets x = forcingRoundProfile offsets y) (ha : a ∈ offsets) :
    ⌊x + a⌋ - ⌊x⌋ = ⌊y + a⌋ - ⌊y⌋ := by
  classical
  have hc : 1 - Int.fract a ∈ forcingBreakpoints offsets :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
  have hs := (forcingRoundProfile_signs h hc).2
  have decomp (z : ℝ) : ⌊z + a⌋ = ⌊Int.fract z + Int.fract a⌋ + (⌊z⌋ + ⌊a⌋) := by
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    linarith [Int.floor_add_fract z, Int.floor_add_fract a]
  have eval (z : ℝ) : ⌊Int.fract z + Int.fract a⌋ =
      if 1 - Int.fract a ≤ Int.fract z then 1 else 0 := by
    have hz := Int.fract_nonneg z
    have hz' := Int.fract_lt_one z
    have ha' := Int.fract_nonneg a
    have ha'' := Int.fract_lt_one a
    split_ifs with hh <;> (apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith)
  rw [decomp x, decomp y, eval x, eval y]
  simp only [hs]
  omega

private theorem translated_ceil_shift_eq {offsets : Finset ℝ} {x y a : ℝ}
    (h : forcingRoundProfile offsets x = forcingRoundProfile offsets y) (ha : a ∈ offsets) :
    ⌈x + a⌉ - ⌊x⌋ = ⌈y + a⌉ - ⌊y⌋ := by
  classical
  have hc : 1 - Int.fract a ∈ forcingBreakpoints offsets :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
  have hzero : 0 ∈ forcingBreakpoints offsets := Finset.mem_insert_self _ _
  have hs := (forcingRoundProfile_signs h hc).1
  have hz := (forcingRoundProfile_signs h hzero).1
  have decomp (z : ℝ) : ⌈z + a⌉ = ⌈Int.fract z + Int.fract a⌉ + (⌊z⌋ + ⌊a⌋) := by
    rw [← Int.ceil_add_intCast]
    congr 1
    push_cast
    linarith [Int.floor_add_fract z, Int.floor_add_fract a]
  have eval (z : ℝ) : ⌈Int.fract z + Int.fract a⌉ =
      if 1 - Int.fract a < Int.fract z then 2 else
      if 0 < Int.fract z ∨ 0 < Int.fract a then 1 else 0 := by
    have hz₁ := Int.fract_nonneg z
    have hz₂ := Int.fract_lt_one z
    have ha₁ := Int.fract_nonneg a
    have ha₂ := Int.fract_lt_one a
    split_ifs with hh hpos
    · apply Int.ceil_eq_iff.mpr
      push_cast
      constructor <;> linarith
    · apply Int.ceil_eq_iff.mpr
      push_cast
      rcases hpos with hp | hp <;> constructor <;> linarith
    · apply Int.ceil_eq_iff.mpr
      push_cast
      push Not at hpos
      constructor <;> linarith [hpos.1, hpos.2]
  rw [decomp x, decomp y, eval x, eval y]
  simp only [hs, hz]
  omega

theorem translated_rounding_parallelogram {offsets : Finset ℝ} {x₀ x₁ x₂ x₃ a : ℝ}
    (ha : a ∈ offsets) (hlinear : x₀ + x₃ = x₁ + x₂)
    (h₁ : forcingRoundProfile offsets x₀ = forcingRoundProfile offsets x₁)
    (h₂ : forcingRoundProfile offsets x₀ = forcingRoundProfile offsets x₂)
    (h₃ : forcingRoundProfile offsets x₀ = forcingRoundProfile offsets x₃) :
    (⌊x₀ + a⌋ + ⌊x₃ + a⌋ = ⌊x₁ + a⌋ + ⌊x₂ + a⌋) ∧
      (⌈x₀ + a⌉ + ⌈x₃ + a⌉ = ⌈x₁ + a⌉ + ⌈x₂ + a⌉) := by
  let g := ((forcingRoundProfile offsets x₀).1.val : ℝ)
  have hwidth : (g + 1) / 8 - g / 8 < 1 / 2 := by linarith
  have hval {x : ℝ} (hx : forcingRoundProfile offsets x₀ = forcingRoundProfile offsets x) :
      x - (⌊x⌋ : ℝ) ∈ Set.Icc (g / 8) ((g + 1) / 8) := by
    rw [← Int.fract, show g = ((forcingRoundProfile offsets x).1.val : ℝ) by rw [← hx]]
    exact forcingRoundProfile_interval offsets x
  have hbase := integer_rounding_parallelogram hlinear hwidth
    (hval rfl) (hval h₁) (hval h₂) (hval h₃)
  constructor
  · have hf₁ := translated_floor_shift_eq h₁ ha
    have hf₂ := translated_floor_shift_eq h₂ ha
    have hf₃ := translated_floor_shift_eq h₃ ha
    omega
  · have hc₁ := translated_ceil_shift_eq h₁ ha
    have hc₂ := translated_ceil_shift_eq h₂ ha
    have hc₃ := translated_ceil_shift_eq h₃ ha
    omega

theorem forcing_integer_interval_parallelogram {lo hi : Fin 4 → ℤ}
    (hlo : lo 0 + lo 3 = lo 1 + lo 2) (hhi : hi 0 + hi 3 = hi 1 + hi 2)
    (hfeasible : (∀ i, lo i ≤ hi i + 1) ∨ (∀ i, hi i < lo i)) :
    (Finset.Icc (lo 0) (hi 0)).card + (Finset.Icc (lo 3) (hi 3)).card =
      (Finset.Icc (lo 1) (hi 1)).card + (Finset.Icc (lo 2) (hi 2)).card := by
  rcases hfeasible with h | h
  · simp only [Int.card_Icc]
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    omega
  · simp only [Finset.Icc_eq_empty_of_lt (h _), Finset.card_empty]

end Erdos269Proof

end

/- Inlined local module ForcingSampleTerminal. -/
section


/-! Exact cancellation for terminal intervals with tagged strict and weak endpoints. -/

namespace Erdos269Proof

noncomputable def forcingLowerIntegral (strict : Bool) (x : ℝ) : ℤ :=
  if strict then ⌊x⌋ + 1 else ⌈x⌉

noncomputable def forcingUpperIntegral (strict : Bool) (x : ℝ) : ℤ :=
  if strict then ⌈x⌉ - 1 else ⌊x⌋

theorem forcingLowerIntegral_spec (strict : Bool) (x : ℝ) (n : ℤ) :
    forcingLowerIntegral strict x ≤ n ↔ if strict then x < (n : ℝ) else x ≤ (n : ℝ) := by
  cases strict with
  | false => simp [forcingLowerIntegral, Int.ceil_le]
  | true => simp [forcingLowerIntegral, Int.floor_lt]

theorem forcingUpperIntegral_spec (strict : Bool) (x : ℝ) (n : ℤ) :
    n ≤ forcingUpperIntegral strict x ↔ if strict then (n : ℝ) < x else (n : ℝ) ≤ x := by
  cases strict with
  | false => simp [forcingUpperIntegral, Int.le_floor]
  | true => simp [forcingUpperIntegral, le_sub_iff_add_le, Int.lt_ceil]

private theorem forcing_interval_width {a b : ℝ} (sl su : Bool)
    (h : a < b ∨ (a = b ∧ sl = false ∧ su = false)) :
    forcingLowerIntegral sl a ≤ forcingUpperIntegral su b + 1 := by
  have ha : (forcingLowerIntegral sl a : ℝ) - 1 ≤ a := by
    cases sl with
    | false => simpa [forcingLowerIntegral, sub_le_iff_le_add] using (Int.ceil_lt_add_one a).le
    | true => simpa [forcingLowerIntegral] using Int.floor_le a
  have hb : b ≤ (forcingUpperIntegral su b : ℝ) + 1 := by
    cases su with
    | false => simpa [forcingUpperIntegral] using (Int.lt_floor_add_one b).le
    | true => simpa [forcingUpperIntegral] using Int.le_ceil b
  rcases h with hab | ⟨rfl, rfl, rfl⟩
  · by_contra nh
    have hcast : (forcingUpperIntegral su b : ℝ) + 2 ≤ (forcingLowerIntegral sl a : ℝ) := by
      exact_mod_cast (show forcingUpperIntegral su b + 2 ≤ forcingLowerIntegral sl a by omega)
    linarith
  · by_contra nh
    have hcast : (forcingUpperIntegral false a : ℝ) + 2 ≤ (forcingLowerIntegral false a : ℝ) := by
      exact_mod_cast (show forcingUpperIntegral false a + 2 ≤ forcingLowerIntegral false a by omega)
    have hceil := Int.ceil_lt_add_one a
    change (⌊a⌋ : ℝ) + 2 ≤ (⌈a⌉ : ℝ) at hcast
    have hf := Int.lt_floor_add_one a
    linarith

theorem translated_terminal_interval_parallelogram {G : Type*} [AddCommGroup G]
    {x : Fin 4 → G} (hclass : x 0 + x 3 = x 1 + x 2)
    (L U : G →+ ℝ) (lowerOffsets upperOffsets : Finset ℝ) {l u : ℝ}
    (hl : l ∈ lowerOffsets) (hu : u ∈ upperOffsets) (sl su : Bool)
    (hlProfile : ∀ i, forcingRoundProfile lowerOffsets (L (x 0)) =
      forcingRoundProfile lowerOffsets (L (x i)))
    (huProfile : ∀ i, forcingRoundProfile upperOffsets (U (x 0)) =
      forcingRoundProfile upperOffsets (U (x i)))
    (horder : (∀ i, L (x i) + l < U (x i) + u ∨
      (L (x i) + l = U (x i) + u ∧ sl = false ∧ su = false)) ∨
      (∀ i, U (x i) + u < L (x i) + l ∨
        (L (x i) + l = U (x i) + u ∧ (sl = true ∨ su = true)))) :
    let c (i : Fin 4) := (Finset.Icc (forcingLowerIntegral sl (L (x i) + l))
      (forcingUpperIntegral su (U (x i) + u))).card
    c 0 + c 3 = c 1 + c 2 := by
  have hL : L (x 0) + L (x 3) = L (x 1) + L (x 2) := by simpa using congrArg L hclass
  have hU : U (x 0) + U (x 3) = U (x 1) + U (x 2) := by simpa using congrArg U hclass
  have hLow := translated_rounding_parallelogram hl hL (hlProfile 1) (hlProfile 2) (hlProfile 3)
  have hUp := translated_rounding_parallelogram hu hU (huProfile 1) (huProfile 2) (huProfile 3)
  let lo := fun i => forcingLowerIntegral sl (L (x i) + l)
  let hi := fun i => forcingUpperIntegral su (U (x i) + u)
  have hlow : lo 0 + lo 3 = lo 1 + lo 2 := by
    cases sl <;> simp [lo, forcingLowerIntegral] <;> omega
  have hhigh : hi 0 + hi 3 = hi 1 + hi 2 := by
    cases su <;> simp [hi, forcingUpperIntegral] <;> omega
  apply forcing_integer_interval_parallelogram hlow hhigh
  rcases horder with h | h
  · exact Or.inl (fun i => forcing_interval_width sl su (h i))
  · right
    intro i
    by_contra hn
    have hlo := (forcingLowerIntegral_spec sl (L (x i) + l) (lo i)).mp le_rfl
    have hhi := (forcingUpperIntegral_spec su (U (x i) + u) (lo i)).mp (le_of_not_gt hn)
    rcases h i with hlt | ⟨heq, hs⟩
    · cases sl <;> cases su <;> simp at hlo hhi <;> linarith
    · rcases hs with rfl | rfl
      · cases su <;> simp at hlo hhi <;> linarith
      · cases sl <;> simp at hlo hhi <;> linarith

theorem forcing_signed_terminal_balanced {D : Type*} [Fintype D]
    (coefficient : D → ℤ) (term : Fin 4 → D → ℤ) {drift : ℤ}
    (h : ∀ d, term 0 d + term 3 d = term 1 d + term 2 d) :
    (drift + ∑ d, coefficient d * term 0 d) + (drift + ∑ d, coefficient d * term 3 d) =
      (drift + ∑ d, coefficient d * term 1 d) + (drift + ∑ d, coefficient d * term 2 d) := by
  have hsum (a b : Fin 4) :
      (∑ d, coefficient d * term a d) + (∑ d, coefficient d * term b d) =
        ∑ d, coefficient d * (term a d + term b d) := by
    simp [mul_add, Finset.sum_add_distrib]
  suffices (∑ d, coefficient d * term 0 d) + (∑ d, coefficient d * term 3 d) =
      (∑ d, coefficient d * term 1 d) + (∑ d, coefficient d * term 2 d) by omega
  rw [hsum, hsum]
  simp_rw [h]

end Erdos269Proof

end

/- Inlined local module ForcingSampleGateInterval. -/
section



/-! A terminal rank-one gate system is an integer interval with tagged active endpoints. -/

namespace Erdos269Proof

def forcingStrictGate : GateBoundary → Bool
  | .strict => true
  | .weak => false

theorem forcing_rank_one_gate_positive (boundary : GateBoundary) {a q z : ℝ} (hq : 0 < q) :
    upperCondition boundary 0 (q * z + a) ↔ upperCondition boundary (-a / q) z := by
  cases boundary with
  | strict =>
    change q * z + a < 0 ↔ z < -a / q
    rw [lt_div_iff₀ hq]
    constructor <;> intro h <;> linarith
  | weak =>
    change q * z + a ≤ 0 ↔ z ≤ -a / q
    rw [le_div_iff₀ hq]
    constructor <;> intro h <;> linarith

theorem forcing_rank_one_gate_negative (boundary : GateBoundary) {a q z : ℝ} (hq : q < 0) :
    upperCondition boundary 0 (q * z + a) ↔ upperCondition boundary z (-a / q) := by
  cases boundary with
  | strict =>
    change q * z + a < 0 ↔ -a / q < z
    rw [div_lt_iff_of_neg hq]
    constructor <;> intro h <;> linarith
  | weak =>
    change q * z + a ≤ 0 ↔ -a / q ≤ z
    rw [div_le_iff_of_neg hq]
    constructor <;> intro h <;> linarith

theorem exists_forcing_active_lower {J : Type*} (rows : Finset J) (hn : rows.Nonempty)
    (endpoint : J → ℝ) (boundary : J → GateBoundary) :
    ∃ active ∈ rows, ∀ j ∈ rows, endpoint j ≤ endpoint active ∧
      (endpoint j = endpoint active → boundary j = .strict → boundary active = .strict) := by
  classical
  have hvalues : (rows.image endpoint).Nonempty := hn.image _
  let height := (rows.image endpoint).max' hvalues
  have hheight : height ∈ rows.image endpoint := Finset.max'_mem _ _
  by_cases hstrict : ∃ j ∈ rows, endpoint j = height ∧ boundary j = .strict
  · obtain ⟨a, ha, hea, hba⟩ := hstrict
    exact ⟨a, ha, fun j hj => ⟨(Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)).trans_eq hea.symm,
      fun _ _ => hba⟩⟩
  · obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hheight
    refine ⟨a, ha, fun j hj => ⟨(Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)).trans_eq hea.symm, ?_⟩⟩
    intro he hb
    exact (hstrict ⟨j, hj, he.trans hea, hb⟩).elim

theorem exists_forcing_active_upper {J : Type*} (rows : Finset J) (hn : rows.Nonempty)
    (endpoint : J → ℝ) (boundary : J → GateBoundary) :
    ∃ active ∈ rows, ∀ j ∈ rows, endpoint active ≤ endpoint j ∧
      (endpoint j = endpoint active → boundary j = .strict → boundary active = .strict) := by
  obtain ⟨active, ha, hdom⟩ := exists_forcing_active_lower rows hn (fun j => -endpoint j) boundary
  refine ⟨active, ha, fun j hj => ⟨neg_le_neg_iff.mp (hdom j hj).1, ?_⟩⟩
  intro he hstrict
  exact (hdom j hj).2 (congrArg Neg.neg he) hstrict

private theorem forcing_lower_gate_dominated {a b x : ℝ} (left right : GateBoundary)
    (hab : a ≤ b) (htie : a = b → left = .strict → right = .strict)
    (hx : upperCondition right x b) : upperCondition left x a := by
  cases left with
  | strict =>
    rcases hab.lt_or_eq with hlt | he
    · suffices b ≤ x from hlt.trans_le this
      cases right
      · exact le_of_lt hx
      · exact hx
    · have hs := htie he rfl
      simpa [he, hs] using hx
  | weak =>
    apply hab.trans
    cases right
    · exact le_of_lt hx
    · exact hx

private theorem forcing_upper_neg_condition (boundary : GateBoundary) (a x : ℝ) :
    upperCondition boundary (-x) (-a) ↔ upperCondition boundary a x := by
  cases boundary <;> simp [upperCondition]

theorem forcing_terminal_gates_interval {L U : Type*} (lower : Finset L) (upper : Finset U)
    (lo : L → ℝ) (hi : U → ℝ) (lowerTag : L → GateBoundary) (upperTag : U → GateBoundary)
    {l : L} {u : U} (hl : l ∈ lower) (hu : u ∈ upper)
    (hlmax : ∀ i ∈ lower, lo i ≤ lo l ∧
      (lo i = lo l → lowerTag i = .strict → lowerTag l = .strict))
    (humin : ∀ j ∈ upper, hi u ≤ hi j ∧
      (hi j = hi u → upperTag j = .strict → upperTag u = .strict))
    (z : ℤ) :
    (∀ i ∈ lower, upperCondition (lowerTag i) z (lo i)) ∧
      (∀ j ∈ upper, upperCondition (upperTag j) (hi j) z) ↔
      z ∈ Finset.Icc (forcingLowerIntegral (forcingStrictGate (lowerTag l)) (lo l))
        (forcingUpperIntegral (forcingStrictGate (upperTag u)) (hi u)) := by
  rw [Finset.mem_Icc, forcingLowerIntegral_spec, forcingUpperIntegral_spec]
  have hL : (if forcingStrictGate (lowerTag l) then lo l < (z : ℝ) else lo l ≤ (z : ℝ)) ↔
      upperCondition (lowerTag l) z (lo l) := by cases lowerTag l <;> rfl
  have hU : (if forcingStrictGate (upperTag u) then (z : ℝ) < hi u else (z : ℝ) ≤ hi u) ↔
      upperCondition (upperTag u) (hi u) z := by cases upperTag u <;> rfl
  rw [hL, hU]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁ l hl, h₂ u hu⟩
  · rintro ⟨hlz, huz⟩
    constructor
    · intro i hi
      exact forcing_lower_gate_dominated _ _ (hlmax i hi).1 (hlmax i hi).2 hlz
    · intro j hj
      have hz := (forcing_upper_neg_condition (upperTag u) (hi u) (z : ℝ)).mpr huz
      have hj' := forcing_lower_gate_dominated (upperTag j) (upperTag u)
        (neg_le_neg (humin j hj).1) (fun he hstrict => (humin j hj).2 (neg_injective he) hstrict) hz
      exact (forcing_upper_neg_condition (upperTag j) (hi j) (z : ℝ)).mp hj'

end Erdos269Proof

end

/- Inlined local module SourceStageTerminal. -/
section



/-! Terminal source counts at the selected strict and weak raw endpoints. -/

namespace Erdos269Proof

open scoped BigOperators Classical

def SourceStageGate.terminalCoefficient {X : Type*} (g : SourceStageGate X 1) : ℝ :=
  g.row (fun _ => 1)

def SourceStageGate.terminalCutoff {X : Type*} (g : SourceStageGate X 1)
    (x : X) (h m : ℤ) : ℝ :=
  g.base x + g.own * (h : ℝ) + g.scale * (m : ℝ)

noncomputable def SourceStageGate.terminalEndpoint {X : Type*} (g : SourceStageGate X 1)
    (x : X) (h m : ℤ) : ℝ :=
  g.terminalCutoff x h m / g.terminalCoefficient

theorem SourceStageGate.terminal_endpoint_affine {X : Type*} [AddMonoid X]
    (g : SourceStageGate X 1) (base : X →+ ℝ) (offset : ℝ)
    (hbase : ∀ x, g.base x = base x + offset) :
    ∃ slope : X →+ ℝ, ∀ x h m, g.terminalEndpoint x h m =
      slope x + (offset + g.own * (h : ℝ) + g.scale * (m : ℝ)) / g.terminalCoefficient := by
  let slope : X →+ ℝ := {
    toFun := fun x => base x / g.terminalCoefficient
    map_zero' := by simp
    map_add' := fun x y => by simp [add_div] }
  refine ⟨slope, fun x h m => ?_⟩
  change (g.base x + g.own * (h : ℝ) + g.scale * (m : ℝ)) / g.terminalCoefficient =
    base x / g.terminalCoefficient +
      (offset + g.own * (h : ℝ) + g.scale * (m : ℝ)) / g.terminalCoefficient
  rw [hbase x, ← add_div]
  congr 1
  ring

theorem SourceStageGate.terminal_gate_eq {X : Type*} (g : SourceStageGate X 1)
    (x : X) (h m : ℤ) (z : Fin 1 → ℤ) :
    g.holds x z h m ↔
      upperCondition g.boundary 0 (g.terminalCoefficient * (z 0 : ℝ) - g.terminalCutoff x h m) := by
  have hcoord : (fun j => (z j : ℝ)) = (z 0 : ℝ) • (fun _ => (1 : ℝ)) := by
    funext j
    fin_cases j
    simp
  have heq : sourceRowValue g.row g.base g.own g.scale x z h m =
      g.terminalCoefficient * (z 0 : ℝ) - g.terminalCutoff x h m := by
    unfold sourceRowValue terminalCoefficient terminalCutoff
    rw [hcoord, map_smul, smul_eq_mul]
    ring
  rw [SourceStageGate.holds, heq]

theorem SourceStageGate.terminal_gate_upper {X : Type*} (g : SourceStageGate X 1)
    (x : X) (h m : ℤ) (z : Fin 1 → ℤ) (hg : 0 < g.terminalCoefficient) :
    g.holds x z h m ↔ upperCondition g.boundary (g.terminalEndpoint x h m) (z 0 : ℝ) := by
  rw [g.terminal_gate_eq, sub_eq_add_neg]
  simpa [terminalEndpoint] using
    forcing_rank_one_gate_positive g.boundary (a := -g.terminalCutoff x h m)
      (z := (z 0 : ℝ)) hg

theorem SourceStageGate.terminal_gate_lower {X : Type*} (g : SourceStageGate X 1)
    (x : X) (h m : ℤ) (z : Fin 1 → ℤ) (hg : g.terminalCoefficient < 0) :
    g.holds x z h m ↔ upperCondition g.boundary (z 0 : ℝ) (g.terminalEndpoint x h m) := by
  rw [g.terminal_gate_eq, sub_eq_add_neg]
  simpa [terminalEndpoint] using
    forcing_rank_one_gate_negative g.boundary (a := -g.terminalCutoff x h m)
      (z := (z 0 : ℝ)) hg

def SourceStageRawChart.terminalZeroFeasible {X : Type*} (p : SourceStageRawChart X 1)
    (x : X) (h m : ℤ) : Prop :=
  ∀ g ∈ p.gates, g.terminalCoefficient = 0 →
    upperCondition g.boundary 0 (-g.terminalCutoff x h m)

private theorem sourceStage_rank_one_selection {X : Type*} (p : SourceStageRawChart X 1)
    (x : X) (h m : ℤ) (interval : Finset ℤ)
    (hcap : ∀ z : Fin 1 → ℤ, (∀ g ∈ p.gates, g.holds x z h m) → z ∈ p.points x h m)
    (hall : ∀ z : Fin 1 → ℤ, (∀ g ∈ p.gates, g.holds x z h m) ↔
      p.terminalZeroFeasible x h m ∧ z 0 ∈ interval) :
    p.count x h m = sourceStageMaskValue p.masks x h m *
      predicateBit (p.terminalZeroFeasible x h m) * (interval.card : ℤ) := by
  classical
  unfold SourceStageRawChart.count
  simp only [sourceStageGate_product_eq]
  rw [sum_predicateBit_eq_card]
  by_cases hz : p.terminalZeroFeasible x h m
  · let selected := (p.points x h m).filter (fun z => ∀ g ∈ p.gates, g.holds x z h m)
    have hc : selected.card = interval.card := by
      apply Finset.card_bij (fun z _ => z 0)
      · intro z hsel
        exact ((hall z).mp (Finset.mem_filter.mp hsel).2).2
      · intro z _ w _ he
        funext i
        fin_cases i
        exact he
      · intro a ha
        let z : Fin 1 → ℤ := fun _ => a
        have hgate := (hall z).mpr ⟨hz, ha⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨hcap z hgate, hgate⟩, rfl⟩
    change sourceStageMaskValue p.masks x h m * (selected.card : ℤ) = _
    rw [hc]
    simp [predicateBit, hz]
  · have hnone : ∀ z, ¬ ∀ g ∈ p.gates, g.holds x z h m := fun z h => hz ((hall z).mp h).1
    simp [predicateBit, hnone, hz]

theorem SourceStageRawChart.terminal_rank_one {X : Type*}
    (p : SourceStageRawChart X 1) (x : X) (h m : ℤ)
    (hL : ∃ g ∈ p.gates, g.terminalCoefficient < 0)
    (hU : ∃ g ∈ p.gates, 0 < g.terminalCoefficient)
    (hcap : sourceStageMaskValue p.masks x h m ≠ 0 → ∀ z : Fin 1 → ℤ,
      (∀ g ∈ p.gates, g.holds x z h m) → z ∈ p.points x h m) :
    ∃ lower ∈ p.gates, ∃ upper ∈ p.gates,
      lower.terminalCoefficient < 0 ∧ 0 < upper.terminalCoefficient ∧
      (∀ g ∈ p.gates, g.terminalCoefficient < 0 →
        g.terminalEndpoint x h m ≤ lower.terminalEndpoint x h m ∧
        (g.terminalEndpoint x h m = lower.terminalEndpoint x h m →
          g.boundary = .strict → lower.boundary = .strict)) ∧
      (∀ g ∈ p.gates, 0 < g.terminalCoefficient →
        upper.terminalEndpoint x h m ≤ g.terminalEndpoint x h m ∧
        (g.terminalEndpoint x h m = upper.terminalEndpoint x h m →
          g.boundary = .strict → upper.boundary = .strict)) ∧
      p.count x h m =
        sourceStageMaskValue p.masks x h m * predicateBit (p.terminalZeroFeasible x h m) *
          ((Finset.Icc (forcingLowerIntegral (forcingStrictGate lower.boundary)
            (lower.terminalEndpoint x h m)) (forcingUpperIntegral (forcingStrictGate upper.boundary)
            (upper.terminalEndpoint x h m))).card : ℤ) := by
  classical
  let lows := p.gates.toFinset.filter (fun g => g.terminalCoefficient < 0)
  let highs := p.gates.toFinset.filter (fun g => 0 < g.terminalCoefficient)
  let endpoint := fun g : SourceStageGate X 1 => g.terminalEndpoint x h m
  have hlow (g : SourceStageGate X 1) :
      g ∈ lows ↔ g ∈ p.gates ∧ g.terminalCoefficient < 0 := by simp [lows]
  have hhigh (g : SourceStageGate X 1) :
      g ∈ highs ↔ g ∈ p.gates ∧ 0 < g.terminalCoefficient := by simp [highs]
  have hlo : lows.Nonempty := by simpa only [Finset.Nonempty, hlow] using hL
  have hhi : highs.Nonempty := by simpa only [Finset.Nonempty, hhigh] using hU
  obtain ⟨lower, hl, hldom⟩ := exists_forcing_active_lower lows hlo endpoint SourceStageGate.boundary
  obtain ⟨upper, hu, hudom⟩ := exists_forcing_active_upper highs hhi endpoint SourceStageGate.boundary
  refine ⟨lower, ((hlow lower).mp hl).1, upper, ((hhigh upper).mp hu).1,
    ((hlow lower).mp hl).2, ((hhigh upper).mp hu).2,
    fun g hg hs => hldom g ((hlow g).mpr ⟨hg, hs⟩),
    fun g hg hs => hudom g ((hhigh g).mpr ⟨hg, hs⟩), ?_⟩
  by_cases hmask : sourceStageMaskValue p.masks x h m = 0
  · simp [SourceStageRawChart.count, hmask]
  apply sourceStage_rank_one_selection p x h m _ (hcap hmask)
  intro z
  have hinterval := forcing_terminal_gates_interval lows highs endpoint endpoint SourceStageGate.boundary
    SourceStageGate.boundary hl hu hldom hudom (z 0)
  constructor
  · intro hgate
    refine ⟨fun g hg hzero => ?_, hinterval.mp ⟨?_, ?_⟩⟩
    · simpa only [hzero, zero_mul, zero_sub] using
        (g.terminal_gate_eq x h m z).mp (hgate g hg)
    · intro g hg
      obtain ⟨hmem, hn⟩ := (hlow g).mp hg
      exact (g.terminal_gate_lower x h m z hn).mp (hgate g hmem)
    · intro g hg
      obtain ⟨hmem, hn⟩ := (hhigh g).mp hg
      exact (g.terminal_gate_upper x h m z hn).mp (hgate g hmem)
  · rintro ⟨hzero, hz⟩ g hg
    rcases lt_trichotomy g.terminalCoefficient 0 with hn | he | hp
    · exact (g.terminal_gate_lower x h m z hn).mpr ((hinterval.mpr hz).1 g ((hlow g).mpr ⟨hg, hn⟩))
    · apply (g.terminal_gate_eq x h m z).mpr
      simpa only [he, zero_mul, zero_sub] using hzero g hg he
    · exact (g.terminal_gate_upper x h m z hp).mpr ((hinterval.mpr hz).2 g ((hhigh g).mpr ⟨hg, hp⟩))

theorem SourceStageRawChart.terminal_rank_zero {X : Type*}
    (p : SourceStageRawChart X 0) (x : X) (h m : ℤ) :
    p.count x h m = sourceStageMaskValue p.masks x h m *
      predicateBit (0 ∈ p.points x h m ∧ ∀ g ∈ p.gates, g.holds x 0 h m) := by
  classical
  unfold SourceStageRawChart.count
  simp only [sourceStageGate_product_eq]
  by_cases hzero : (0 : Fin 0 → ℤ) ∈ p.points x h m
  · have hpts : p.points x h m = {0} := by
      ext z
      have heq : z = 0 := Subsingleton.elim _ _
      rw [heq]
      simp only [Finset.mem_singleton, hzero]
    rw [hpts, Finset.sum_singleton]
    simp
  · have hpts : p.points x h m = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z
      simpa only [Subsingleton.elim z (0 : Fin 0 → ℤ)] using hzero
    simp [hpts, predicateBit]

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalClipped. -/
section




/-! Exact clipped terminal charts at fixed integer labels, with the cap as explicit gates. -/
namespace Erdos269Proof

/-- Padding a chart already evaluated on a box with its box inequalities leaves its count unchanged. -/
theorem sourceStage_count_append_box_gates {X : Type*} {k : ℕ}
    (gates : List (SourceStageGate X k)) (masks : SourceStageMasks X)
    (low high : Fin k → ℤ) (x : X) (h m : ℤ) :
    SourceStageRawChart.count
      ⟨gates ++ sourceStageBoxGates low high, masks, fun _ _ m => sourceStageIntegerBox low high m⟩ x h m =
    SourceStageRawChart.count
      ⟨gates, masks, fun _ _ m => sourceStageIntegerBox low high m⟩ x h m := by
  classical
  unfold SourceStageRawChart.count
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hBox := (sourceStage_box_gates_hold low high z x h m).mpr hz
  simp only [sourceStageGate_product_eq, List.forall_mem_append]
  exact congrArg predicateBit (propext ⟨And.left, fun H => ⟨H, hBox⟩⟩)

theorem sourceStage_rank_one_box_gates_both_signs {X : Type*} (low high : Fin 1 → ℤ)
    (gates : List (SourceStageGate X 1)) :
    (∃ g ∈ gates ++ sourceStageBoxGates low high, g.terminalCoefficient < 0) ∧
      (∃ g ∈ gates ++ sourceStageBoxGates low high, 0 < g.terminalCoefficient) := by
  refine ⟨⟨sourceStageBoxLower low 0, ?_, ?_⟩, ⟨sourceStageBoxUpper high 0, ?_, ?_⟩⟩
  · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨0, List.mem_finRange _, by simp⟩))
  · norm_num [SourceStageGate.terminalCoefficient, sourceStageBoxLower]
  · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨0, List.mem_finRange _, by simp⟩))
  · norm_num [SourceStageGate.terminalCoefficient, sourceStageBoxUpper]

namespace SourceStageTerminalFit

variable {X : Type*} {k : ℕ} {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageTerminalFit chart domain)

/-- The fitted rational vector is affine in the evaluation point at each fixed outerWord label. -/
def labelBase (labelH labelM : ℤ) (x : X) : Fin fit.q → ℚ :=
  fit.base x + fit.intercept labelH labelM

noncomputable def boxRadius (B : ℤ) : Fin fit.rank → ℤ :=
  sourceStageBoxImageRadius
    (sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis) B

noncomputable def clippedChildAt (cap : List (SourceStageGate X k)) (B labelH labelM : ℤ) :
    SourceStageRawChart X fit.rank :=
  let L := fit.labelBase labelH labelM
  let child := chart.quotient fit.quotientMap fit.sectionMap fit.sectionRight fit.basis L 0 0
  let radius := fit.boxRadius B
  ⟨(child.gates ++ cap.map (fun g => g.pullback fit.quotientMap fit.sectionMap fit.basis L 0 0)) ++
      sourceStageBoxGates (-radius) radius,
    child.masks, fun _ _ m => sourceStageIntegerBox (-radius) radius m⟩

theorem clippedChildAt_gate_length (cap : List (SourceStageGate X k)) (B labelH labelM : ℤ) :
    (fit.clippedChildAt cap B labelH labelM).gates.length =
      chart.gates.length + cap.length +
        (sourceStageBoxGates (X := X) (-fit.boxRadius B) (fit.boxRadius B)).length := by
  simp only [clippedChildAt, SourceStageRawChart.quotient, List.length_append, List.length_map]

theorem clippedChildAt_rows_eq (cap : List (SourceStageGate X k)) (B h m h' m' : ℤ) :
    ((fit.clippedChildAt cap B h m).gates.map SourceStageGate.row) =
      ((fit.clippedChildAt cap B h' m').gates.map SourceStageGate.row) := by
  simp only [clippedChildAt, SourceStageRawChart.quotient, SourceStageGate.pullback,
    List.map_append, List.map_map, Function.comp_def]

theorem clippedChildAt_masks (cap : List (SourceStageGate X k)) (B h m : ℤ) :
    (fit.clippedChildAt cap B h m).masks =
      (fun x _ _ => integralRationalVector (fit.labelBase h m x)) :: chart.masks := by
  simp only [clippedChildAt, SourceStageRawChart.quotient, smul_zero, add_zero]

theorem clippedChildAt_all_gated_in_box (cap : List (SourceStageGate X k)) (B labelH labelM : ℤ)
    (x : X) (h m : ℤ) (z : Fin fit.rank → ℤ)
    (hg : ∀ g ∈ (fit.clippedChildAt cap B labelH labelM).gates, g.holds x z h m) :
    z ∈ (fit.clippedChildAt cap B labelH labelM).points x h m := by
  apply (sourceStage_box_gates_hold _ _ z x h m).mp
  intro g hm
  exact hg g (List.mem_append.mpr (Or.inr hm))

theorem clippedChildAt_count (cap : List (SourceStageGate X k)) (B : ℤ)
    (x : X) (h m : ℤ) (hd : domain x h m)
    (hcap : ∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ cap, g.holds x z h m)
    (hbox : chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    (fit.clippedChildAt cap B h m).count x h m = chart.count x h m := by
  let L := fit.labelBase h m
  let child := chart.quotient fit.quotientMap fit.sectionMap fit.sectionRight fit.basis L 0 0
  have hFit := fit.exactGraph x h m hd
  calc
    _ = SourceStageRawChart.count
        ⟨child.gates ++ cap.map (fun g => g.pullback fit.quotientMap fit.sectionMap fit.basis L 0 0),
          child.masks, (fit.clippedChildAt cap B h m).points⟩ x h m :=
      sourceStage_count_append_box_gates _ _ _ _ x h m
    _ = child.count x h m :=
      (chart.quotient_explicit_clip_count fit.quotientMap fit.sectionMap fit.sectionRight fit.basis L
        0 0 x h m cap hcap (fit.clippedChildAt cap B h m).points
        (chart.quotient_subset_homogeneous_box fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
          L 0 0 x h m B hbox)).symm
    _ = chart.count x h m :=
      (chart.quotient_count_exact fit.quotientMap fit.sectionMap fit.sectionRight fit.basis L 0 0 x h m
        (fun z hz hg => by simpa only [L, labelBase, smul_zero, add_zero] using hFit z hz hg)).symm

end SourceStageTerminalFit

theorem SourceStageGate.pullback_base_affine {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {k l q : ℕ} (g : SourceStageGate X k) (embed : X → E)
    (rowBase : E →ₗ[ℝ] ℝ) (rowOffset : ℝ) (hg : ∀ x, g.base x = rowBase (embed x) + rowOffset)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : X → Fin q → ℚ) (own scale : Fin q → ℚ) (P : E →ₗ[ℝ] (Fin q → ℝ))
    (δ : Fin q → ℝ) (hP : ∀ x j, (L x j : ℝ) = P (embed x) j + δ j) (x : X) :
    (g.pullback Q sectionMap basis L own scale).base x =
      (rowBase - g.row.comp ((realExtensionIntegerMap sectionMap).comp P)) (embed x) +
        (rowOffset - g.row (realExtensionIntegerMap sectionMap δ)) := by
  have he : (fun i => (L x i : ℝ)) = P (embed x) + δ := funext (hP x)
  simp only [SourceStageGate.pullback, LinearMap.sub_apply, LinearMap.comp_apply, hg x, he, map_add]
  ring

theorem SourceStageTerminalFit.clippedChildAt_gate_affine {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageTerminalFit chart domain) (cap : List (SourceStageGate X k))
    (B h m : ℤ) (embed : X → E) (P : E →ₗ[ℝ] (Fin fit.q → ℝ))
    (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
    (hrow : ∀ g ∈ chart.gates ++ cap, ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ x, g.base x = L (embed x) + c) :
    ∀ g ∈ (fit.clippedChildAt cap B h m).gates, ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ x, g.base x = L (embed x) + c := by
  intro g hg
  let pull (p : SourceStageGate X k) :=
    p.pullback fit.quotientMap fit.sectionMap fit.basis (fit.labelBase h m) 0 0
  let radius := fit.boxRadius B
  change g ∈ (chart.gates.map pull ++ cap.map pull) ++ sourceStageBoxGates (-radius) radius at hg
  rw [← List.map_append] at hg
  rcases List.mem_append.mp hg with hmapped | hbox
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmapped
    obtain ⟨L, c, hL⟩ := hrow p hp
    let δ (j : Fin fit.q) := ((fit.intercept h m j : ℚ) : ℝ)
    have hbase (x : X) (j : Fin fit.q) : (fit.labelBase h m x j : ℝ) = P (embed x) j + δ j := by
      simp only [SourceStageTerminalFit.labelBase, Pi.add_apply, Rat.cast_add, hP, δ]
    exact ⟨_, _, fun x => p.pullback_base_affine embed L c hL fit.quotientMap fit.sectionMap
      fit.basis (fit.labelBase h m) 0 0 P δ hbase x⟩
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hbox
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact ⟨0, 0, by simp [sourceStageBoxLower, sourceStageBoxUpper]⟩

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalTables. -/
section


/-! Endpoint comparison tests and rounding offsets from a finite family of actual source charts. -/
namespace Erdos269Proof

def SourceStageGate.precomposeBase {X Y : Type*} {k : ℕ}
    (g : SourceStageGate X k) (f : Y → X) : SourceStageGate Y k :=
  ⟨g.row, g.base ∘ f, g.own, g.scale, g.boundary⟩

theorem SourceStageGate.precomposeBase_holds {X Y : Type*} {k : ℕ}
    (g : SourceStageGate X k) (f : Y → X) (y : Y) (z : Fin k → ℤ) (h m : ℤ) :
    (g.precomposeBase f).holds y z h m ↔ g.holds (f y) z h m := Iff.rfl

def SourceStageRawChart.precomposeBase {X Y : Type*} {k : ℕ}
    (p : SourceStageRawChart X k) (f : Y → X) : SourceStageRawChart Y k :=
  ⟨p.gates.map (·.precomposeBase f), p.masks.map (· ∘ f), p.points ∘ f⟩

theorem SourceStageRawChart.precomposeBase_count {X Y : Type*} {k : ℕ}
    (p : SourceStageRawChart X k) (f : Y → X) (y : Y) (h m : ℤ) :
    (p.precomposeBase f).count y h m = p.count (f y) h m := by
  simp only [SourceStageRawChart.count, SourceStageRawChart.precomposeBase, sourceStageMaskValue,
    List.forall_mem_map, Function.comp_apply, List.map_map, Function.comp_def,
    SourceStageGate.precomposeBase_holds]

section TerminalTables

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]

/-- Each label fixes the two outerWord integer arguments and a presentation of every actual gate base. -/
structure SourceStageTerminalFamily (I : Type*) (point : G →+ E) (rank : ℕ) where
  chart : I → SourceStageRawChart G rank
  ownLabel : I → ℤ
  scaleLabel : I → ℤ
  baseLinear : ∀ i, Fin (chart i).gates.length → E →ₗ[ℝ] ℝ
  baseIntercept : ∀ i, Fin (chart i).gates.length → ℝ
  base_eq : ∀ i j x, ((chart i).gates.get j).base x =
    baseLinear i j (point x) + baseIntercept i j

namespace SourceStageTerminalFamily

variable {I : Type*} {point : G →+ E} {rank : ℕ}
    (F : SourceStageTerminalFamily I point rank)

abbrev Gate := Σ i, Fin (F.chart i).gates.length

def gate (j : F.Gate) : SourceStageGate G rank := (F.chart j.1).gates.get j.2

theorem gate_mem (j : F.Gate) : F.gate j ∈ (F.chart j.1).gates := List.get_mem _ _

theorem exists_gate_index {i : I} {g : SourceStageGate G rank} (hg : g ∈ (F.chart i).gates) :
    ∃ j : Fin (F.chart i).gates.length, F.gate ⟨i, j⟩ = g :=
  List.mem_iff_get.mp hg

def cutoffSlope (j : F.Gate) : E →ₗ[ℝ] ℝ := F.baseLinear j.1 j.2

def cutoffOffset (j : F.Gate) : ℝ :=
  F.baseIntercept j.1 j.2 + (F.gate j).own * F.ownLabel j.1 + (F.gate j).scale * F.scaleLabel j.1

theorem cutoff_eq (j : F.Gate) (x : G) :
    (F.gate j).base x + (F.gate j).own * F.ownLabel j.1 + (F.gate j).scale * F.scaleLabel j.1 =
      F.cutoffSlope j (point x) + F.cutoffOffset j := by
  rw [show (F.gate j).base x = _ from F.base_eq j.1 j.2 x]
  unfold cutoffOffset cutoffSlope
  ring

theorem rankZero_gate_holds (F : SourceStageTerminalFamily I point 0) (j : F.Gate) (x : G) :
    (F.gate j).holds x 0 (F.ownLabel j.1) (F.scaleLabel j.1) ↔
      upperCondition (F.gate j).boundary (F.cutoffSlope j (point x) + F.cutoffOffset j) 0 := by
  have hcast : (fun k : Fin 0 => ((0 : Fin 0 → ℤ) k : ℝ)) = 0 := Subsingleton.elim _ _
  unfold SourceStageGate.holds sourceRowValue
  rw [hcast, map_zero]
  cases (F.gate j).boundary <;> simp only [upperCondition] <;>
    constructor <;> intro hg <;> linarith [F.cutoff_eq j x]

theorem rankOne_zero_gate (F : SourceStageTerminalFamily I point 1) (j : F.Gate) (x : G) :
    upperCondition (F.gate j).boundary 0
      (-(F.gate j).terminalCutoff x (F.ownLabel j.1) (F.scaleLabel j.1)) ↔
      upperCondition (F.gate j).boundary (F.cutoffSlope j (point x) + F.cutoffOffset j) 0 := by
  rw [SourceStageGate.terminalCutoff, F.cutoff_eq j x]
  cases (F.gate j).boundary <;> simp only [upperCondition] <;>
    constructor <;> intro h <;> linarith

noncomputable def endpointSlope (F : SourceStageTerminalFamily I point 1) (j : F.Gate) :
    E →ₗ[ℝ] ℝ :=
  ((F.gate j).terminalCoefficient)⁻¹ • F.cutoffSlope j

noncomputable def endpointOffset (F : SourceStageTerminalFamily I point 1) (j : F.Gate) : ℝ :=
  F.cutoffOffset j / (F.gate j).terminalCoefficient

theorem endpoint_eq (F : SourceStageTerminalFamily I point 1) (j : F.Gate) (x : G) :
    (F.gate j).terminalEndpoint x (F.ownLabel j.1) (F.scaleLabel j.1) =
      F.endpointSlope j (point x) + F.endpointOffset j := by
  rw [SourceStageGate.terminalEndpoint, SourceStageGate.terminalCutoff, F.cutoff_eq j x]
  simp only [endpointSlope, endpointOffset, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Gate pairs for a single label suffice to compare the winning lower and upper endpoints. -/
abbrev Comparison :=
  Σ i : I, Fin (F.chart i).gates.length × Fin (F.chart i).gates.length

/-- Label translations change the offsets while stable rows keep a single rounding key. -/
def commonRoundKey {n : ℕ} (hlen : ∀ i, (F.chart i).gates.length = n) (j : F.Gate) : Fin n :=
  Fin.cast (hlen j.1) j.2

theorem endpointSlope_commonRoundKey {n : ℕ} (F : SourceStageTerminalFamily I point 1)
    (hlen : ∀ i, (F.chart i).gates.length = n) (base : Fin n → E →ₗ[ℝ] ℝ) (coeff : Fin n → ℝ)
    (hbase : ∀ j, F.cutoffSlope j = base (F.commonRoundKey hlen j))
    (hcoeff : ∀ j, (F.gate j).terminalCoefficient = coeff (F.commonRoundKey hlen j)) (j : F.Gate) :
    F.endpointSlope j = (coeff (F.commonRoundKey hlen j))⁻¹ • base (F.commonRoundKey hlen j) := by
  rw [endpointSlope, hbase, hcoeff]

variable [Fintype I]

noncomputable def roundOffsets {Rounded : Type*} (F : SourceStageTerminalFamily I point 1)
    (key : F.Gate → Rounded) (r : Rounded) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset F.Gate).filter (fun j => key j = r)).image F.endpointOffset

theorem endpointOffset_mem_roundOffsets {Rounded : Type*} (F : SourceStageTerminalFamily I point 1)
    (key : F.Gate → Rounded) (j : F.Gate) :
    F.endpointOffset j ∈ F.roundOffsets key (key j) := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem roundOffsets_card_le {Rounded : Type*} (F : SourceStageTerminalFamily I point 1)
    (key : F.Gate → Rounded) (r : Rounded) :
    (F.roundOffsets key r).card ≤ Fintype.card F.Gate := by
  classical
  unfold roundOffsets
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

end SourceStageTerminalFamily

variable {I₀ I₁ : Type*} {point : G →+ E}

abbrev SourceStageTerminalTest (Z : SourceStageTerminalFamily I₀ point 0)
    (O : SourceStageTerminalFamily I₁ point 1) := Z.Gate ⊕ (O.Gate ⊕ O.Comparison)

theorem card_sourceStageTerminalTest [Fintype I₀] [Fintype I₁]
    (Z : SourceStageTerminalFamily I₀ point 0) (O : SourceStageTerminalFamily I₁ point 1) :
    Fintype.card (SourceStageTerminalTest Z O) = (∑ i, (Z.chart i).gates.length) +
      ((∑ i, (O.chart i).gates.length) + ∑ i, (O.chart i).gates.length ^ 2) := by
  simp [SourceStageTerminalTest, SourceStageTerminalFamily.Gate,
    SourceStageTerminalFamily.Comparison, pow_two]

noncomputable def sourceStageTerminalTestSlope (Z : SourceStageTerminalFamily I₀ point 0)
    (O : SourceStageTerminalFamily I₁ point 1) : SourceStageTerminalTest Z O → E →ₗ[ℝ] ℝ
  | .inl i => Z.cutoffSlope i
  | .inr (.inl i) => O.cutoffSlope i
  | .inr (.inr ⟨i, j, k⟩) => O.endpointSlope ⟨i, k⟩ - O.endpointSlope ⟨i, j⟩

noncomputable def sourceStageTerminalTestOffset (Z : SourceStageTerminalFamily I₀ point 0)
    (O : SourceStageTerminalFamily I₁ point 1) : SourceStageTerminalTest Z O → ℝ
  | .inl i => Z.cutoffOffset i
  | .inr (.inl i) => O.cutoffOffset i
  | .inr (.inr ⟨i, j, k⟩) => O.endpointOffset ⟨i, k⟩ - O.endpointOffset ⟨i, j⟩

theorem sourceStageTerminalTest_comparison (Z : SourceStageTerminalFamily I₀ point 0)
    (O : SourceStageTerminalFamily I₁ point 1) (q : O.Comparison) (x : G) :
    sourceStageTerminalTestSlope Z O (.inr (.inr q)) (point x) +
      sourceStageTerminalTestOffset Z O (.inr (.inr q)) =
      (O.gate ⟨q.1, q.2.2⟩).terminalEndpoint x (O.ownLabel q.1) (O.scaleLabel q.1) -
      (O.gate ⟨q.1, q.2.1⟩).terminalEndpoint x (O.ownLabel q.1) (O.scaleLabel q.1) := by
  rcases q with ⟨i, j, k⟩
  rw [O.endpoint_eq ⟨i, k⟩, O.endpoint_eq ⟨i, j⟩]
  simp only [sourceStageTerminalTestSlope, sourceStageTerminalTestOffset, LinearMap.sub_apply]
  ring

end TerminalTables

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalShapes. -/
section




/-! Saved gate positions carry one row and one base slope across all their actual labels. -/
namespace Erdos269Proof

section TerminalShapes

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]

structure SourceStageTerminalGateShape (E : Type*) [AddCommGroup E] [Module ℝ E] (rank : ℕ) where
  row : (Fin rank → ℝ) →ₗ[ℝ] ℝ
  baseLinear : E →ₗ[ℝ] ℝ

def SourceStageTerminalGateShape.Matches {rank : ℕ} (point : G →+ E)
    (gate : SourceStageGate G rank) (shape : SourceStageTerminalGateShape E rank) : Prop :=
  gate.row = shape.row ∧ ∀ x, gate.base x = shape.baseLinear (point x) + gate.base 0

theorem sourceStage_terminal_shapes_of_affine {rank : ℕ} (point : G →+ E)
    (gates : List (SourceStageGate G rank))
    (h : ∀ g ∈ gates, ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, g.base x = L (point x) + c) :
    ∃ shapes : List (SourceStageTerminalGateShape E rank),
      List.Forall₂ (SourceStageTerminalGateShape.Matches point) gates shapes := by
  induction gates with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons g rest ih =>
    obtain ⟨L, c, hL⟩ := h g List.mem_cons_self
    obtain ⟨shapes, hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h0 : g.base 0 = c := by simpa using hL 0
    refine ⟨⟨g.row, L⟩ :: shapes, List.Forall₂.cons ⟨rfl, fun x => ?_⟩ hs⟩
    rw [h0]
    exact hL x

noncomputable def SourceStageTerminalGateShape.pullback {k l q : ℕ}
    (shape : SourceStageTerminalGateShape E k) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (P : E →ₗ[ℝ] (Fin q → ℝ)) : SourceStageTerminalGateShape E l :=
  ⟨sourceKernelRow basis shape.row,
    shape.baseLinear - shape.row.comp ((realExtensionIntegerMap sectionMap).comp P)⟩

theorem SourceStageTerminalGateShape.matches_pullback {k l q : ℕ}
    (point : G →+ E) (g : SourceStageGate G k) (s : SourceStageTerminalGateShape E k)
    (hg : s.Matches point g) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (L : G → Fin q → ℚ) (own scale : Fin q → ℚ) (P : E →ₗ[ℝ] (Fin q → ℝ))
    (δ : Fin q → ℝ) (hP : ∀ x j, (L x j : ℝ) = P (point x) j + δ j) :
    (s.pullback Q sectionMap basis P).Matches point (g.pullback Q sectionMap basis L own scale) := by
  have h (x : G) := g.pullback_base_affine point s.baseLinear (g.base 0) hg.2
    Q sectionMap basis L own scale P δ hP x
  have h0 := h 0
  rw [map_zero, map_zero, zero_add] at h0
  constructor
  · simp only [SourceStageGate.pullback, pullback, hg.1]
  · intro x
    rw [h0]
    simpa only [pullback, hg.1] using h x

noncomputable def sourceStageTerminalBoxShapes {rank : ℕ} (low high : Fin rank → ℤ) :
    List (SourceStageTerminalGateShape E rank) :=
  (sourceStageBoxGates (X := G) low high).map (fun g => ⟨g.row, 0⟩)

theorem sourceStageTerminalBoxShapes_match {rank : ℕ} (point : G →+ E) (low high : Fin rank → ℤ) :
    List.Forall₂ (SourceStageTerminalGateShape.Matches point) (sourceStageBoxGates low high)
      (sourceStageTerminalBoxShapes (G := G) (E := E) low high) := by
  unfold sourceStageTerminalBoxShapes
  rw [List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro g hg
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;>
    simp [SourceStageTerminalGateShape.Matches, sourceStageBoxLower, sourceStageBoxUpper]

private theorem forall₂_append_lists {α β : Type*} {rel : α → β → Prop}
    {a b : List α} {c d : List β} (h₁ : List.Forall₂ rel a c) (h₂ : List.Forall₂ rel b d) :
    List.Forall₂ rel (a ++ b) (c ++ d) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

namespace SourceStageTerminalFit

variable {k : ℕ} {chart : SourceStageRawChart G k} {domain : SourceStageDomain G}
    (fit : SourceStageTerminalFit chart domain) (cap : List (SourceStageGate G k)) (B : ℤ)
    (P : E →ₗ[ℝ] (Fin fit.q → ℝ)) (shapes : List (SourceStageTerminalGateShape E k))

/-- Both the pulled rows and their real base slopes are fixed by the saved fit. -/
noncomputable def clippedChildShapes : List (SourceStageTerminalGateShape E fit.rank) :=
  shapes.map (fun s => s.pullback fit.quotientMap fit.sectionMap fit.basis P) ++
    sourceStageTerminalBoxShapes (G := G) (-fit.boxRadius B) (fit.boxRadius B)

theorem clippedChildAt_matchesShapes (point : G →+ E)
    (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (hshapes : List.Forall₂ (SourceStageTerminalGateShape.Matches point) (chart.gates ++ cap) shapes)
    (h m : ℤ) :
    List.Forall₂ (SourceStageTerminalGateShape.Matches point) (fit.clippedChildAt cap B h m).gates
      (fit.clippedChildShapes B P shapes) := by
  let L := fit.labelBase h m
  let δ : Fin fit.q → ℝ := fun j => fit.intercept h m j
  have hL (x : G) (j : Fin fit.q) : (L x j : ℝ) = P (point x) j + δ j := by
    simp only [L, SourceStageTerminalFit.labelBase, Pi.add_apply, Rat.cast_add, hP, δ]
  let pullGate := fun g : SourceStageGate G k =>
    g.pullback fit.quotientMap fit.sectionMap fit.basis L 0 0
  let pullShape := fun s : SourceStageTerminalGateShape E k =>
    s.pullback fit.quotientMap fit.sectionMap fit.basis P
  have hpull : List.Forall₂ (SourceStageTerminalGateShape.Matches point)
      ((chart.gates ++ cap).map pullGate) (shapes.map pullShape) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hshapes.imp (fun g s hg => SourceStageTerminalGateShape.matches_pullback point g s hg
      fit.quotientMap fit.sectionMap fit.basis L 0 0 P δ hL)
  rw [List.map_append] at hpull
  exact forall₂_append_lists hpull
    (sourceStageTerminalBoxShapes_match point (-fit.boxRadius B) (fit.boxRadius B))

end SourceStageTerminalFit

section Labels

variable {I J : Type*} {rank : ℕ} (point : G →+ E) (charts : I → SourceStageRawChart G rank)
    (own scale : I → ℤ) (occurrence : I → J)
    (shapes : J → List (SourceStageTerminalGateShape E rank))
    (hshape : ∀ i, List.Forall₂ (SourceStageTerminalGateShape.Matches point)
      (charts i).gates (shapes (occurrence i)))

/-- The offset at a label is the actual gate base at zero. -/
def sourceStageTerminalFamilyOfShapes : SourceStageTerminalFamily I point rank where
  chart := charts
  ownLabel := own
  scaleLabel := scale
  baseLinear i j := ((shapes (occurrence i)).get (Fin.cast (hshape i).length_eq j)).baseLinear
  baseIntercept i j := ((charts i).gates.get j).base 0
  base_eq i j := ((hshape i).get j.isLt (Fin.cast (hshape i).length_eq j).isLt).2

abbrev SourceStageTerminalShapeKey (shapes : J → List (SourceStageTerminalGateShape E rank)) :=
  Σ j, Fin (shapes j).length

def sourceStageTerminalShapeKey
    (j : (sourceStageTerminalFamilyOfShapes point charts own scale occurrence shapes hshape).Gate) :
    SourceStageTerminalShapeKey shapes :=
  ⟨occurrence j.1, Fin.cast (hshape j.1).length_eq j.2⟩

noncomputable def sourceStageTerminalShapeSlope
    (shape : SourceStageTerminalGateShape E 1) : E →ₗ[ℝ] ℝ :=
  (shape.row (fun _ => 1))⁻¹ • shape.baseLinear

end Labels

theorem sourceStageTerminalFamilyOfShapes_endpointSlope {I J : Type*}
    (point : G →+ E) (charts : I → SourceStageRawChart G 1)
    (own scale : I → ℤ) (occurrence : I → J) (shapes : J → List (SourceStageTerminalGateShape E 1))
    (hshape : ∀ i, List.Forall₂ (SourceStageTerminalGateShape.Matches point)
      (charts i).gates (shapes (occurrence i)))
    (j : (sourceStageTerminalFamilyOfShapes point charts own scale occurrence shapes hshape).Gate) :
    (sourceStageTerminalFamilyOfShapes point charts own scale occurrence shapes hshape).endpointSlope j =
      let key := sourceStageTerminalShapeKey point charts own scale occurrence shapes hshape j
      sourceStageTerminalShapeSlope ((shapes key.1).get key.2) := by
  have hrow : ((charts j.1).gates.get j.2).row =
      ((shapes (occurrence j.1)).get (Fin.cast (hshape j.1).length_eq j.2)).row :=
    ((hshape j.1).get j.2.isLt (Fin.cast (hshape j.1).length_eq j.2).isLt).1
  simp only [SourceStageTerminalFamily.endpointSlope, SourceStageGate.terminalCoefficient,
    SourceStageTerminalFamily.gate, SourceStageTerminalFamily.cutoffSlope, sourceStageTerminalFamilyOfShapes,
    sourceStageTerminalShapeKey, sourceStageTerminalShapeSlope, hrow]

end TerminalShapes

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalCancellation. -/
section


/-! Exact rank-zero and rank-one source counts on one terminal profile. -/
namespace Erdos269Proof

open scoped BigOperators

theorem SourceStageRawChart.terminal_rank_zero_of_cap {G : Type*}
    (p : SourceStageRawChart G 0) (x : G) (h m : ℤ)
    (hcap : sourceStageMaskValue p.masks x h m ≠ 0 →
      (∀ g ∈ p.gates, g.holds x 0 h m) → 0 ∈ p.points x h m) :
    p.count x h m = sourceStageMaskValue p.masks x h m *
      predicateBit (∀ g ∈ p.gates, g.holds x 0 h m) := by
  rw [p.terminal_rank_zero]
  by_cases hMask : sourceStageMaskValue p.masks x h m = 0
  · simp only [hMask, zero_mul]
  · apply congrArg (fun a => sourceStageMaskValue p.masks x h m * a)
    apply congrArg predicateBit
    exact propext ⟨And.right, fun hGate => ⟨hcap hMask hGate, hGate⟩⟩

theorem SourceStageRawChart.terminal_rank_zero_same_profile {G : Type*}
    (p : SourceStageRawChart G 0) (x : Fin 4 → G) (h m : ℤ)
    (hcap : ∀ i, sourceStageMaskValue p.masks (x i) h m ≠ 0 →
      (∀ g ∈ p.gates, g.holds (x i) 0 h m) → 0 ∈ p.points (x i) h m)
    (hmask : ∀ i, sourceStageMaskValue p.masks (x 0) h m =
      sourceStageMaskValue p.masks (x i) h m)
    (hgate : ∀ i, ∀ g ∈ p.gates, g.holds (x 0) 0 h m ↔ g.holds (x i) 0 h m) :
    p.count (x 0) h m + p.count (x 3) h m = p.count (x 1) h m + p.count (x 2) h m := by
  have he (i : Fin 4) : p.count (x i) h m = p.count (x 0) h m := by
    rw [p.terminal_rank_zero_of_cap _ _ _ (hcap i), p.terminal_rank_zero_of_cap _ _ _ (hcap 0),
      ← hmask i]
    have hg : (∀ g ∈ p.gates, g.holds (x 0) 0 h m) ↔ (∀ g ∈ p.gates, g.holds (x i) 0 h m) :=
      ⟨fun H g hg => (hgate i g hg).mp (H g hg), fun H g hg => (hgate i g hg).mpr (H g hg)⟩
    rw [hg]
  rw [he 1, he 2, he 3]

private theorem strictGate_eq_of_ties {a b : GateBoundary}
    (h₁ : a = .strict → b = .strict) (h₂ : b = .strict → a = .strict) :
    forcingStrictGate a = forcingStrictGate b := by
  cases a <;> cases b <;> simp_all [forcingStrictGate]

/-- The same winning pair of rows works at every corner. The integer interval formula
treats an open singleton as empty and allows a positive real gap with no integer. -/
theorem SourceStageRawChart.terminal_rank_one_same_profile
    {G : Type*} [AddCommGroup G] (p : SourceStageRawChart G 1)
    (x : Fin 4 → G) (hclass : x 0 + x 3 = x 1 + x 2) (h m : ℤ)
    (hL : ∃ g ∈ p.gates, g.terminalCoefficient < 0)
    (hU : ∃ g ∈ p.gates, 0 < g.terminalCoefficient)
    (hcap : ∀ i, sourceStageMaskValue p.masks (x i) h m ≠ 0 → ∀ z : Fin 1 → ℤ,
      (∀ g ∈ p.gates, g.holds (x i) z h m) → z ∈ p.points (x i) h m)
    (hmask : ∀ i, sourceStageMaskValue p.masks (x 0) h m =
      sourceStageMaskValue p.masks (x i) h m)
    (hzero : ∀ i, p.terminalZeroFeasible (x 0) h m ↔ p.terminalZeroFeasible (x i) h m)
    (hcmp : ∀ i, ∀ g ∈ p.gates, ∀ q ∈ p.gates,
      (g.terminalEndpoint (x 0) h m ≤ q.terminalEndpoint (x 0) h m ↔
        g.terminalEndpoint (x i) h m ≤ q.terminalEndpoint (x i) h m) ∧
      (g.terminalEndpoint (x 0) h m = q.terminalEndpoint (x 0) h m ↔
        g.terminalEndpoint (x i) h m = q.terminalEndpoint (x i) h m))
    (hround : ∀ g ∈ p.gates, ∃ (slope : G →+ ℝ) (offset : ℝ) (offsets : Finset ℝ),
      (∀ i, g.terminalEndpoint (x i) h m = slope (x i) + offset) ∧ offset ∈ offsets ∧
      ∀ i, forcingRoundProfile offsets (slope (x 0)) = forcingRoundProfile offsets (slope (x i))) :
    p.count (x 0) h m + p.count (x 3) h m = p.count (x 1) h m + p.count (x 2) h m := by
  obtain ⟨l, hl, u, hu, hlNeg, huPos, hlMax, huMin, _⟩ :=
    p.terminal_rank_one (x 0) h m hL hU (hcap 0)
  obtain ⟨lSlope, lOffset, lOffsets, hAffineL, hOffsetL, hRoundL⟩ := hround l hl
  obtain ⟨uSlope, uOffset, uOffsets, hAffineU, hOffsetU, hRoundU⟩ := hround u hu
  let L (i : Fin 4) := l.terminalEndpoint (x i) h m
  let U (i : Fin 4) := u.terminalEndpoint (x i) h m
  let sl := forcingStrictGate l.boundary
  let su := forcingStrictGate u.boundary
  let count (i : Fin 4) :=
    (Finset.Icc (forcingLowerIntegral sl (L i)) (forcingUpperIntegral su (U i))).card
  let factor := sourceStageMaskValue p.masks (x 0) h m * predicateBit (p.terminalZeroFeasible (x 0) h m)
  have heCount (i : Fin 4) : p.count (x i) h m = factor * (count i : ℤ) := by
    obtain ⟨g, hg, q, hq, hgNeg, hqPos, hgMax, hqMin, hc⟩ :=
      p.terminal_rank_one (x i) h m hL hU (hcap i)
    have hlG := hlMax g hg hgNeg
    have huQ := huMin q hq hqPos
    have hlg : g.terminalEndpoint (x i) h m = L i :=
      le_antisymm ((hcmp i g hg l hl).1.mp hlG.1) (hgMax l hl hlNeg).1
    have huq : q.terminalEndpoint (x i) h m = U i :=
      le_antisymm (hqMin u hu huPos).1 ((hcmp i u hu q hq).1.mp huQ.1)
    have hsl : forcingStrictGate g.boundary = sl := strictGate_eq_of_ties
      (hlG.2 ((hcmp i g hg l hl).2.mpr hlg)) ((hgMax l hl hlNeg).2 hlg.symm)
    have hsu : forcingStrictGate q.boundary = su := strictGate_eq_of_ties
      (huQ.2 ((hcmp i q hq u hu).2.mpr huq)) ((hqMin u hu huPos).2 huq.symm)
    rw [hc, hlg, huq, hsl, hsu, ← hmask i, ← propext (hzero i)]
  have hlt (i : Fin 4) : L 0 < U 0 ↔ L i < U i := by
    simp only [lt_iff_not_ge, L, U, (hcmp i u hu l hl).1]
  have hgt (i : Fin 4) : U 0 < L 0 ↔ U i < L i := by
    simp only [lt_iff_not_ge, L, U, (hcmp i l hl u hu).1]
  have heq (i : Fin 4) : L 0 = U 0 ↔ L i = U i := (hcmp i l hl u hu).2
  have horder : (∀ i, L i < U i ∨ (L i = U i ∧ sl = false ∧ su = false)) ∨
      (∀ i, U i < L i ∨ (L i = U i ∧ (sl = true ∨ su = true))) := by
    rcases lt_trichotomy (L 0) (U 0) with h | h | h
    · exact Or.inl (fun i => Or.inl ((hlt i).mp h))
    · cases sl <;> cases su
      · exact Or.inl (fun i => Or.inr ⟨(heq i).mp h, rfl, rfl⟩)
      · exact Or.inr (fun i => Or.inr ⟨(heq i).mp h, Or.inr rfl⟩)
      · exact Or.inr (fun i => Or.inr ⟨(heq i).mp h, Or.inl rfl⟩)
      · exact Or.inr (fun i => Or.inr ⟨(heq i).mp h, Or.inl rfl⟩)
    · exact Or.inr (fun i => Or.inl ((hgt i).mp h))
  have hbalance : count 0 + count 3 = count 1 + count 2 := by
    simp only [L, U, hAffineL, hAffineU] at horder
    simpa only [count, L, U, hAffineL, hAffineU] using
      translated_terminal_interval_parallelogram hclass lSlope uSlope lOffsets uOffsets hOffsetL hOffsetU
        sl su hRoundL hRoundU horder
  simp only [heCount, ← mul_add]
  exact congrArg (fun n : ℤ => factor * n) (by exact_mod_cast hbalance)

end Erdos269Proof

end

/- Inlined local module LinearSignPatterns. -/
section





/-! A shattered collection of homogeneous sign tests is linearly independent. -/

namespace Erdos269Proof

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

noncomputable def linearPositivePattern (f : ι → E →ₗ[ℝ] ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun i => 0 < f i x

theorem mem_linearPositivePattern (f : ι → E →ₗ[ℝ] ℝ) (x : E) (i : ι) :
    i ∈ linearPositivePattern f x ↔ 0 < f i x := by
  simp [linearPositivePattern]

noncomputable def linearPositivePatterns (f : ι → E →ₗ[ℝ] ℝ) : Finset (Finset ι) := by
  classical
  exact (Finset.univ : Finset ι).powerset.filter fun s => ∃ x : E, linearPositivePattern f x = s

theorem mem_linearPositivePatterns (f : ι → E →ₗ[ℝ] ℝ) (s : Finset ι) :
    s ∈ linearPositivePatterns f ↔ ∃ x : E, linearPositivePattern f x = s := by
  classical
  simp [linearPositivePatterns]

variable [DecidableEq ι]

theorem linearIndependent_of_shattered_linear_tests (f : ι → E →ₗ[ℝ] ℝ) {s : Finset ι}
    (hs : (linearPositivePatterns f).Shatters s) :
    LinearIndependent ℝ (fun i : s => f i) := by
  classical
  have noPositive (coef : s → ℝ) (hz : (∑ j : s, coef j • f j) = 0) (i : s) : coef i ≤ 0 := by
    by_contra! hi
    let t := s.filter fun j => ∃ hj : j ∈ s, 0 < coef ⟨j, hj⟩
    obtain ⟨u, hu, hinter⟩ := hs (Finset.filter_subset _ _ : t ⊆ s)
    obtain ⟨x, rfl⟩ := (mem_linearPositivePatterns f u).mp hu
    have hsign (j : s) : 0 < f j x ↔ 0 < coef j := by
      have hm := congrArg (fun a : Finset ι => j.val ∈ a) hinter
      simpa [t, j.property, mem_linearPositivePattern] using iff_of_eq hm
    have hnonnegative (j : s) : 0 ≤ coef j * f j x := by
      by_cases hj : 0 < coef j
      · exact mul_nonneg hj.le ((hsign j).mpr hj).le
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hj) (le_of_not_gt ((hsign j).not.mpr hj))
    have hpos : 0 < ∑ j : s, coef j * f j x :=
      Finset.sum_pos' (fun j _ => hnonnegative j) ⟨i, Finset.mem_univ _, mul_pos hi ((hsign i).mpr hi)⟩
    have heval := congrArg (fun L : E →ₗ[ℝ] ℝ => L x) hz
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at heval
    linarith only [hpos, heval]
  apply Fintype.linearIndependent_iff.mpr
  intro coef hz i
  have hzNeg : ∑ j : s, (-(coef j)) • f j = 0 := calc
    _ = ∑ j : s, -(coef j • f j) :=
      Finset.sum_congr rfl (fun j _ => neg_smul (coef j) (f j))
    _ = -(∑ j : s, coef j • f j) := Finset.sum_neg_distrib (fun j : s => coef j • f j)
    _ = 0 := by rw [hz, neg_zero]
  have h := noPositive (fun j => -(coef j)) hzNeg i
  exact le_antisymm (noPositive coef hz i) (by linarith only [h])

theorem linearPositivePatterns_vcDim_le [FiniteDimensional ℝ E] (f : ι → E →ₗ[ℝ] ℝ) :
    (linearPositivePatterns f).vcDim ≤ Module.finrank ℝ E := by
  classical
  unfold Finset.vcDim
  apply Finset.sup_le
  intro s hs
  have h := LinearIndependent.fintype_card_le_finrank
    (linearIndependent_of_shattered_linear_tests f (Finset.mem_shatterer.mp hs))
  simpa only [Fintype.card_coe, Subspace.dual_finrank_eq] using h

theorem card_linearPositivePatterns_le [FiniteDimensional ℝ E] (f : ι → E →ₗ[ℝ] ℝ) :
    (linearPositivePatterns f).card ≤
      ∑ k ∈ Finset.Iic (Module.finrank ℝ E), (Fintype.card ι).choose k := by
  classical
  have hdim := linearPositivePatterns_vcDim_le f
  refine (Finset.card_le_card_shatterer (linearPositivePatterns f)).trans
    (Finset.card_shatterer_le_sum_vcDim.trans ?_)
  exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hdim)

end Erdos269Proof

end

/- Inlined local module AffineSignProfiles. -/
section


/-! Exact strict and weak sign profiles for all terminal affine cutoffs. -/

namespace Erdos269Proof

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

def signedAffineTests (f : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    (ι × Bool) → (E × ℝ) →ₗ[ℝ] ℝ := fun i =>
  let L := (f i.1).comp (LinearMap.fst ℝ E ℝ) + c i.1 • LinearMap.snd ℝ E ℝ
  if i.2 then L else -L

abbrev AffineSignProfiles (f : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) :=
  ↥(linearPositivePatterns (signedAffineTests f c))

noncomputable def affineSignProfile (f : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) (x : E) :
    AffineSignProfiles f c :=
  ⟨linearPositivePattern (signedAffineTests f c) (x, 1),
    (mem_linearPositivePatterns _ _).mpr ⟨(x, 1), rfl⟩⟩

theorem affineSignProfile_preserves (f : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) {x y : E}
    (h : affineSignProfile f c x = affineSignProfile f c y) (i : ι) :
    (0 < f i x + c i ↔ 0 < f i y + c i) ∧
      (f i x + c i < 0 ↔ f i y + c i < 0) ∧
      (f i x + c i = 0 ↔ f i y + c i = 0) := by
  have hprofile := congrArg Subtype.val h
  have hp : (0 < f i x + c i ↔ 0 < f i y + c i) := by
    have htest := congrArg (fun u : Finset (ι × Bool) => (i, true) ∈ u) hprofile
    simpa [affineSignProfile, signedAffineTests, mem_linearPositivePattern] using iff_of_eq htest
  have hn : (f i x + c i < 0 ↔ f i y + c i < 0) := by
    have htest := congrArg (fun u : Finset (ι × Bool) => (i, false) ∈ u) hprofile
    have hneg : f i x < -c i ↔ f i y < -c i := by
      simpa [affineSignProfile, signedAffineTests, mem_linearPositivePattern] using iff_of_eq htest
    constructor
    · intro hx
      have hx' : f i x < -c i := by linarith only [hx]
      linarith only [hneg.mp hx']
    · intro hy
      have hy' : f i y < -c i := by linarith only [hy]
      linarith only [hneg.mpr hy']
  refine ⟨hp, hn, ?_⟩
  constructor <;> intro hzero
  · exact le_antisymm (le_of_not_gt (fun hy => (not_lt_of_ge hzero.le) (hp.mpr hy)))
      (le_of_not_gt (fun hy => (not_lt_of_ge hzero.ge) (hn.mpr hy)))
  · exact le_antisymm (le_of_not_gt (fun hx => (not_lt_of_ge hzero.le) (hp.mp hx)))
      (le_of_not_gt (fun hx => (not_lt_of_ge hzero.ge) (hn.mp hx)))

theorem card_affineSignProfiles_le [FiniteDimensional ℝ E] (f : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    Fintype.card (AffineSignProfiles f c) ≤
      (Module.finrank ℝ E + 2) * (2 * Fintype.card ι + 1) ^ (Module.finrank ℝ E + 1) := by
  classical
  let m := 2 * Fintype.card ι
  let d := Module.finrank ℝ E + 1
  have hsum : Fintype.card (AffineSignProfiles f c) ≤ ∑ k ∈ Finset.Iic d, m.choose k := by
    simpa only [AffineSignProfiles, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
      Module.finrank_prod, Module.finrank_self, d, m, mul_comm (Fintype.card ι) 2] using
      card_linearPositivePatterns_le (signedAffineTests f c)
  refine hsum.trans ?_
  change (∑ k ∈ Finset.Iic d, m.choose k) ≤ (d + 1) * (m + 1) ^ d
  calc
    _ ≤ ∑ _k ∈ Finset.Iic d, (m + 1) ^ d := by
      apply Finset.sum_le_sum
      intro k hk
      apply (Nat.choose_le_pow m k).trans
      exact (Nat.pow_le_pow_left (Nat.le_succ m) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos m) (Finset.mem_Iic.mp hk))
    _ = _ := by simp

end Erdos269Proof

end

/- Inlined local module ForcingSampleColoring. -/
section


/-! Period cosets, affine signs and rounded endpoints in a single finite profile. -/

namespace Erdos269Proof

noncomputable def forcingRawSignProfile (cuts : Finset ℝ) (x : ℝ) :
    Fin (cuts.card + 1) × Fin (cuts.card + 1) := by
  classical
  exact (⟨(cuts.filter (· < x)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩,
    ⟨(cuts.filter (· ≤ x)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩)

theorem forcingRawSignProfile_preserves {cuts : Finset ℝ} {x y c : ℝ}
    (h : forcingRawSignProfile cuts x = forcingRawSignProfile cuts y) (hc : c ∈ cuts) :
    (c < x ↔ c < y) ∧ (c ≤ x ↔ c ≤ y) := by
  classical
  exact ⟨forcing_cutoff_iff_of_card_eq cuts (· < ·)
    (fun _ _ _ hle hlt => hlt.trans_le hle)
    (by simpa only [forcingRawSignProfile, Finset.filter_congr_decidable] using
      congrArg (fun k => k.1.val) h) hc,
    forcing_cutoff_iff_of_card_eq cuts (· ≤ ·)
    (fun _ _ _ hle hlt => hlt.trans hle)
    (by simpa only [forcingRawSignProfile, Finset.filter_congr_decidable] using
      congrArg (fun k => k.2.val) h) hc⟩

abbrev ForcingTerminalProfile {G Raw Rounded Period : Type*} [AddCommGroup G]
    (period : Period → AddSubgroup G) (rawCuts : Raw → Finset ℝ) (offsets : Rounded → Finset ℝ) :=
  (∀ p, G ⧸ period p) ×
    (∀ j, Fin ((rawCuts j).card + 1) × Fin ((rawCuts j).card + 1)) ×
      (∀ j, Fin 8 × Fin ((forcingBreakpoints (offsets j)).card + 1) ×
        Fin ((forcingBreakpoints (offsets j)).card + 1))

noncomputable def forcingTerminalProfile {G Raw Rounded Period : Type*} [AddCommGroup G]
    (period : Period → AddSubgroup G) (rawCuts : Raw → Finset ℝ) (offsets : Rounded → Finset ℝ)
    (rawSlope : Raw → G →+ ℝ) (roundSlope : Rounded → G →+ ℝ) (x : G) :
    ForcingTerminalProfile period rawCuts offsets :=
  (fun p => (QuotientAddGroup.mk x : G ⧸ period p),
    fun j => forcingRawSignProfile (rawCuts j) (rawSlope j x),
    fun j => forcingRoundProfile (offsets j) (roundSlope j x))

theorem forcingPeriodProfile_coset_invariant {G Raw Rounded Period : Type*} [AddCommGroup G]
    (period : Period → AddSubgroup G) (rawCuts : Raw → Finset ℝ) (offsets : Rounded → Finset ℝ)
    (rawSlope : Raw → G →+ ℝ) (roundSlope : Rounded → G →+ ℝ) {x y : G}
    (h : forcingTerminalProfile period rawCuts offsets rawSlope roundSlope x =
      forcingTerminalProfile period rawCuts offsets rawSlope roundSlope y) (i : Period) (a : G) :
    x - a ∈ period i ↔ y - a ∈ period i := by
  have he : (QuotientAddGroup.mk x : G ⧸ period i) = QuotientAddGroup.mk y :=
    congrArg (fun c => c.1 i) h
  simp_rw [← QuotientAddGroup.eq_iff_sub_mem, he]

theorem card_forcingTerminalProfile_bound {G Raw Rounded Period : Type*} [AddCommGroup G]
    [Fintype Raw] [Fintype Rounded] [Fintype Period]
    [DecidableEq Raw] [DecidableEq Rounded] [DecidableEq Period]
    (period : Period → AddSubgroup G) [∀ i, Fintype (G ⧸ period i)]
    (rawCuts : Raw → Finset ℝ) (offsets : Rounded → Finset ℝ) :
    Fintype.card (ForcingTerminalProfile period rawCuts offsets) ≤
      (∏ i, Fintype.card (G ⧸ period i)) *
      (∏ j, ((rawCuts j).card + 1) ^ 2) *
      (∏ j, 8 * ((offsets j).card + 2) ^ 2) := by
  classical
  have h : (∏ j : Rounded, Fintype.card (Fin 8 ×
      Fin ((forcingBreakpoints (offsets j)).card + 1) ×
      Fin ((forcingBreakpoints (offsets j)).card + 1))) ≤
      ∏ j, 8 * ((offsets j).card + 2) ^ 2 :=
    Finset.prod_le_prod (fun j _ => card_forcingRoundProfile_bound (offsets j))
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, pow_two]
  rw [mul_assoc]
  simp only [Fintype.card_prod, Fintype.card_fin, pow_two] at h
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

end Erdos269Proof

end
