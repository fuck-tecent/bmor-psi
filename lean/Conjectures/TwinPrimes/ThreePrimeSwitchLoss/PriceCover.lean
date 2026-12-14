import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine

section PartPriceMesh

open Finset Set

namespace Tri.Price

noncomputable def meshPoint (i : ℕ) : ℝ := (i:ℝ)/(scale:ℝ)

theorem meshPoint_mono : Monotone meshPoint := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg scale)

theorem meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

theorem mesh_partition (f : ℕ → ℝ) (hf : Monotone f) (n : ℕ) :
    (⋃ i ∈ range n, Set.Ioc (f i) (f (i+1))) = Set.Ioc (f 0) (f n) := by
  apply Subset.antisymm _ (Ioc_subset_biUnion_Ioc n f)
  intro x hx
  simp only [Set.mem_iUnion,Finset.mem_range,exists_prop] at hx
  obtain ⟨i,hi,hx⟩ := hx
  exact ⟨(hf (Nat.zero_le i)).trans_lt hx.1, hx.2.trans (hf hi)⟩

private theorem mesh_cover (f : ℕ → ℝ) (hf : Monotone f) {n : ℕ} (hn : 0 < n)
    {v : ℝ} (hv : v ∈ Set.Icc (f 0) (f n)) :
    ∃ i < n, v ∈ Set.Icc (f i) (f (i+1)) := by
  by_cases he : f 0 = v
  · exact ⟨0,hn,le_of_eq he,he.symm.le.trans (hf (by decide : 0 ≤ 1))⟩
  · have hv' : v ∈ ⋃ i ∈ range n, Set.Ioc (f i) (f (i+1)) :=
      Ioc_subset_biUnion_Ioc n f ⟨lt_of_le_of_ne hv.1 he,hv.2⟩
    simp only [Set.mem_iUnion,Finset.mem_range,exists_prop] at hv'
    obtain ⟨i,hi,ha,hb⟩ := hv'
    exact ⟨i,hi,ha.le,hb⟩

theorem Mesh.cut_mono (m : Mesh) : Monotone m.cut := by
  intro i j hij
  apply Nat.div_le_div_right
  change 73728*i*(m.count+3*i) ≤ 73728*j*(m.count+3*j)
  gcongr

theorem Mesh.cut_zero (m : Mesh) : m.cut 0 = 0 := by
  change 73728*0*(m.count+3*0)/(4*(m.count*m.count)) = 0
  simp

theorem Mesh.cut_last (m : Mesh) (hm : 0 < m.count) : m.cut m.count = 73728 := by
  change 73728*m.count*(m.count+3*m.count)/(4*(m.count*m.count)) = _
  rw [show 73728*m.count*(m.count+3*m.count) = 73728*(4*(m.count*m.count)) by ring]
  exact Nat.mul_div_cancel _ (by positivity)

theorem Mesh.cut_cover (m : Mesh) (hm : 0 < m.count) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (3/56)) :
    ∃ i < m.count, k ∈ Set.Icc (meshPoint (m.cut i)) (meshPoint (m.cut (i+1))) := by
  apply mesh_cover (fun i => meshPoint (m.cut i)) (meshPoint_mono.comp (m.cut_mono)) hm
  rw [m.cut_zero,m.cut_last hm,meshPoint_zero]
  have he : meshPoint 73728 = 3/56 := by norm_num [meshPoint,scale]
  rwa [he]

theorem place_mono (a b n : ℕ) : Monotone (place a b n) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left (b-a) hij)) a

theorem place_zero (a b n : ℕ) : place a b n 0 = a := by
  change a+(b-a)*0/n = a
  simp

theorem place_last {a b n : ℕ} (hab : a ≤ b) (hn : 0 < n) : place a b n n = b := by
  change a+(b-a)*n/n = b
  rw [Nat.mul_div_cancel _ hn]
  omega

theorem place_cover {a b n : ℕ} (hab : a ≤ b) (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Set.Icc (meshPoint a) (meshPoint b)) :
    ∃ j < n, p ∈ Set.Icc (meshPoint (place a b n j)) (meshPoint (place a b n (j+1))) := by
  apply mesh_cover (fun j => meshPoint (place a b n j)) (meshPoint_mono.comp (place_mono a b n)) hn
  rwa [place_zero,place_last hab hn]

theorem Mesh.num_pos (m : Mesh) (hd : 0 < m.density) {a b : ℕ} (hab : a < b) : 0 < m.num a b := by
  have hn : 0 < (b-a)*m.density := Nat.mul_pos (Nat.sub_pos_of_lt hab) hd
  have hs : 0 < scale := by decide
  have he : scale ≤ (b-a)*m.density+scale-1 := by omega
  change 1 ≤ ((b-a)*m.density+scale-1)/scale
  exact (Nat.le_div_iff_mul_le hs).mpr (by simpa only [one_mul] using he)

theorem rowSum_eq_sum (r : Row) (m : Mesh) (kl kh a b n k : ℕ) :
    rowSum r m kl kh a b n k =
      ∑ j ∈ range k, slab r m kl kh (place a b n j) (place a b n (j+1)) := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    rw [rowSum,ih,sum_range_succ]
    exact Nat.add_comm _ _

theorem block_eq_sum (r : Row) (m : Mesh) (i n : ℕ) :
    block r m i n = ∑ j ∈ range n, levelCost r m (i+j) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,ih,sum_range_succ]
    exact Nat.add_comm _ _

end Tri.Price

end PartPriceMesh

section PartPriceIntegral

open MeasureTheory Finset Set Filter
open scoped ENNReal

namespace Tri.Price

noncomputable section

def priceDomain : Set (ℝ × ℝ) := Set.Icc 0 (3/56) ×ˢ Set.Icc 0 (5/12)

def priceCell (kl kh pl ph : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (meshPoint kl) (meshPoint kh) ×ˢ Set.Icc (meshPoint pl) (meshPoint ph)

def segmentCells (m : Mesh) (kl kh : ℕ) (ab : Band) : Set (ℝ × ℝ) :=
  let n := m.num ab.1 ab.2
  ⋃ j ∈ range n, priceCell kl kh (place ab.1 ab.2 n j) (place ab.1 ab.2 n (j+1))

def levelCells (r : Row) (m : Mesh) (i : ℕ) : Set (ℝ × ℝ) :=
  ⋃ ab ∈ pRanges r (m.cut i) (m.cut (i+1)), segmentCells m (m.cut i) (m.cut (i+1)) ab

def allCells (r : Row) (m : Mesh) : Set (ℝ × ℝ) :=
  ⋃ i ∈ range m.count, levelCells r m i

theorem allCells_measurable (r : Row) (m : Mesh) : MeasurableSet (allCells r m) := by
  unfold allCells levelCells segmentCells priceCell
  measurability

private theorem price_finset_cover {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (a : ι → Set X) (c : ι → ℕ) (I : Finset ι)
    (h : ∀ i ∈ I, (whole:ℝ≥0∞)*(∫⁻ x in a i, f x ∂μ) ≤ (c i:ℝ≥0∞)) :
    (whole:ℝ≥0∞)*(∫⁻ x in ⋃ i ∈ I, a i, f x ∂μ) ≤ ∑ i ∈ I, (c i:ℝ≥0∞) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    calc
      _ ≤ (whole:ℝ≥0∞)*((∫⁻ x in a i, f x ∂μ)+(∫⁻ x in ⋃ j ∈ I, a j, f x ∂μ)) :=
        mul_le_mul_of_nonneg_left (lintegral_union_le f _ _) zero_le
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem price_list_cover {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (a : ι → Set X) (c : ι → ℕ) (I : List ι)
    (h : ∀ i ∈ I, (whole:ℝ≥0∞)*(∫⁻ x in a i, f x ∂μ) ≤ (c i:ℝ≥0∞)) :
    (whole:ℝ≥0∞)*(∫⁻ x in ⋃ i ∈ I, a i, f x ∂μ) ≤ ((I.map c).sum:ℝ≥0∞) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hu : (⋃ j ∈ i::I, a j) = a i ∪ (⋃ j ∈ I, a j) := by
      ext x
      simp only [Set.mem_iUnion,List.mem_cons,Set.mem_union]
      constructor
      · rintro ⟨j,hj,hx⟩
        exact hj.elim (fun hj => Or.inl (hj ▸ hx)) (fun hj => Or.inr ⟨j,hj,hx⟩)
      · rintro (hi|⟨j,hj,hx⟩)
        · exact ⟨i,Or.inl rfl,hi⟩
        · exact ⟨j,Or.inr hj,hx⟩
    rw [hu,List.map_cons,List.sum_cons,Nat.cast_add]
    calc
      _ ≤ (whole:ℝ≥0∞)*((∫⁻ x in a i, f x ∂μ)+(∫⁻ x in ⋃ j ∈ I, a j, f x ∂μ)) :=
        mul_le_mul_of_nonneg_left (lintegral_union_le f _ _) zero_le
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (h i (List.mem_cons_self)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem le_list_sum {xs : List ℕ} {x : ℕ} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hx
    · exact Nat.le_add_right _ _
    · exact (ih hx).trans (Nat.le_add_left _ _)

theorem slab_le_totalCost (r : Row) (m : Mesh) {i j : ℕ} {ab : Band}
    (hi : i < m.count) (hab : ab ∈ pRanges r (m.cut i) (m.cut (i+1)))
    (hj : j < m.num ab.1 ab.2) :
    let n := m.num ab.1 ab.2
    slab r m (m.cut i) (m.cut (i+1)) (place ab.1 ab.2 n j) (place ab.1 ab.2 n (j+1)) ≤
      totalCost r m := by
  intro n
  calc
    _ ≤ segment r m (m.cut i) (m.cut (i+1)) ab := by
      unfold segment
      rw [rowSum_eq_sum]
      dsimp only [n]
      exact single_le_sum (f := fun k => slab r m (m.cut i) (m.cut (i+1))
        (place ab.1 ab.2 (m.num ab.1 ab.2) k) (place ab.1 ab.2 (m.num ab.1 ab.2) (k+1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    _ ≤ levelCost r m i := by
      unfold levelCost
      exact le_list_sum (List.mem_map.mpr ⟨ab,hab,rfl⟩)
    _ ≤ _ := by
      unfold totalCost
      rw [block_eq_sum]
      simp only [zero_add]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem slab_lt_whole (r : Row) (m : Mesh) {i j : ℕ} {ab : Band}
    (hi : i < m.count) (hab : ab ∈ pRanges r (m.cut i) (m.cut (i+1)))
    (hj : j < m.num ab.1 ab.2) (hprice : totalCost r m < whole) :
    let n := m.num ab.1 ab.2
    slab r m (m.cut i) (m.cut (i+1)) (place ab.1 ab.2 n j) (place ab.1 ab.2 n (j+1)) < whole :=
  (slab_le_totalCost r m hi hab hj).trans_lt hprice

/-- The bound on a generated rectangle includes zero charges when the
stage-specific placement check has settled the entire rectangle. -/
def SlabBounds (r : Row) (m : Mesh) (f : ℝ × ℝ → ℝ≥0∞) : Prop :=
  ∀ i < m.count, ∀ ab ∈ pRanges r (m.cut i) (m.cut (i+1)),
    ∀ j < m.num ab.1 ab.2,
      let kl := m.cut i
      let kh := m.cut (i+1)
      let n := m.num ab.1 ab.2
      let pl := place ab.1 ab.2 n j
      let ph := place ab.1 ab.2 n (j+1)
      (whole:ℝ≥0∞)*(∫⁻ x in priceCell kl kh pl ph, f x) ≤ (slab r m kl kh pl ph:ℝ≥0∞)

private theorem segment_bound (r : Row) (m : Mesh) (f : ℝ × ℝ → ℝ≥0∞)
    (hs : SlabBounds r m f) {i : ℕ} (hi : i < m.count)
    {ab : Band} (hab : ab ∈ pRanges r (m.cut i) (m.cut (i+1))) :
    (whole:ℝ≥0∞)*(∫⁻ x in segmentCells m (m.cut i) (m.cut (i+1)) ab, f x) ≤
      (segment r m (m.cut i) (m.cut (i+1)) ab:ℝ≥0∞) := by
  unfold segmentCells segment
  rw [rowSum_eq_sum,Nat.cast_sum]
  exact price_finset_cover _ _ _ _ _ (fun j hj => hs i hi ab hab j (mem_range.mp hj))

private theorem level_bound (r : Row) (m : Mesh) (f : ℝ × ℝ → ℝ≥0∞)
    (hs : SlabBounds r m f) {i : ℕ} (hi : i < m.count) :
    (whole:ℝ≥0∞)*(∫⁻ x in levelCells r m i, f x) ≤ (levelCost r m i:ℝ≥0∞) := by
  unfold levelCells levelCost
  exact price_list_cover _ _ _ _ _ (fun ab hab => segment_bound r m f hs hi hab)

theorem allCells_integral_le (r : Row) (m : Mesh) (f : ℝ × ℝ → ℝ≥0∞)
    (hs : SlabBounds r m f) :
    (whole:ℝ≥0∞)*(∫⁻ x in allCells r m, f x) ≤ (totalCost r m:ℝ≥0∞) := by
  unfold allCells totalCost
  rw [block_eq_sum,Nat.cast_sum]
  simp only [zero_add]
  exact price_finset_cover _ _ _ _ _ (fun i hi => level_bound r m f hs (mem_range.mp hi))

theorem totalCost_integral_of_cover (r : Row) (m : Mesh) (f : ℝ × ℝ → ℝ≥0∞)
    (hs : SlabBounds r m f)
    (hCover : ∀ᵐ x ∂(volume.restrict priceDomain), f x ≠ 0 → x ∈ allCells r m) :
    (whole:ℝ≥0∞)*(∫⁻ x in priceDomain, f x) ≤ (totalCost r m:ℝ≥0∞) := by
  have hh : (∫⁻ x in priceDomain, f x) ≤ (∫⁻ x in allCells r m, f x) := by
    rw [← lintegral_indicator (allCells_measurable r m)]
    calc
      _ ≤ ∫⁻ x in priceDomain, (allCells r m).indicator f x := by
        apply lintegral_mono_ae
        filter_upwards [hCover] with x hx
        by_cases h0 : f x = 0
        · simp [h0]
        · rw [indicator_of_mem (hx h0)]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  exact (mul_le_mul_of_nonneg_left hh zero_le).trans (allCells_integral_le r m f hs)

end

end Tri.Price

end PartPriceIntegral

section PartPriceUnsafeSound

namespace Tri.Price

private theorem boundaryLevel_lower {r : Row} {kl ph : ℕ} {k p u : ℝ}
    (hden : 0 < r.den) (hhi : 3*r.hi ≤ r.den) (hph : ph ≤ pBudget)
    (hk : (kl:ℝ) ≤ k) (hp : p ≤ (ph:ℝ)) (hpk : p ≤ (pBudget:ℝ)-k)
    (huw : u ≤ (r.hi:ℝ)/r.den) :
    (boundaryLevel r kl ph:ℝ) ≤ (pBudget:ℝ)-p-3*u*((pBudget:ℝ)-k-p) := by
  let w := (r.hi:ℝ)/r.den
  have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr hden
  have hThree : 3*(r.hi:ℝ) ≤ (r.den:ℝ) := by exact_mod_cast hhi
  have h3w : 0 ≤ 1-3*w := by
    have hw : (r.hi:ℝ)/r.den ≤ 1/3 := (div_le_iff₀ hd).mpr (by linarith)
    dsimp only [w]
    linarith
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hca : 0 ≤ (pBudget:ℝ)-k-p := by linarith
  have hkw := mul_nonneg hw₀ (sub_nonneg.mpr hk)
  have hpw := mul_nonneg h3w (sub_nonneg.mpr hp)
  have hwu := mul_nonneg (sub_nonneg.mpr huw) hca
  have he :
      (((pBudget-ph)*(r.den-3*r.hi)+3*r.hi*kl:ℕ):ℝ)/(r.den:ℝ) =
        ((pBudget:ℝ)-ph)*(1-3*w)+3*w*kl := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hph,Nat.cast_sub hhi]
    simp only [Nat.cast_mul,Nat.cast_ofNat,w]
    field_simp [hd.ne']
  calc
    _ ≤ (((pBudget-ph)*(r.den-3*r.hi)+3*r.hi*kl:ℕ):ℝ)/(r.den:ℝ) := Nat.cast_div_le
    _ = _ := he
    _ ≤ _ := by nlinarith only [hkw,hpw,hwu]

private theorem prefix_bounds {r : Row} {kl kh pl ph : ℕ} {k p u : ℝ}
    (hden : 0 < r.den) (hr₀ : r.lo ≤ r.hi) (hr₁ : r.hi ≤ r.den)
    (hbox : kh+ph ≤ pBudget) (hk₀ : (kl:ℝ) ≤ k) (hk₁ : k ≤ kh)
    (hp₀ : (pl:ℝ) ≤ p) (hp₁ : p ≤ ph)
    (hu₀ : (r.lo:ℝ)/r.den ≤ u) (hu₁ : u ≤ (r.hi:ℝ)/r.den) :
    let P := p+u*((pBudget:ℝ)-k-p)
    (prefixLower r kh pl:ℝ)/(r.den:ℝ) ≤ P ∧ P ≤ (prefixUpper r kl ph:ℝ)/(r.den:ℝ) := by
  intro P
  have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr hden
  have hlow : 0 ≤ u := (div_nonneg (Nat.cast_nonneg _) hd.le).trans hu₀
  have hhigh : u ≤ 1 := hu₁.trans ((div_le_one hd).mpr (Nat.cast_le.mpr hr₁))
  have hkl : kl ≤ kh := Nat.cast_le.mp (hk₀.trans hk₁)
  have hpl : pl ≤ ph := Nat.cast_le.mp (hp₀.trans hp₁)
  have hkh : kh ≤ pBudget := by omega
  have hkl' : kl ≤ pBudget := hkl.trans hkh
  have hbox' : (kh:ℝ)+ph ≤ pBudget := by exact_mod_cast hbox
  have hsumlo : 0 ≤ (pBudget:ℝ)-kh-pl := by linarith only [hbox',hp₀,hp₁]
  have hsumhi : 0 ≤ (pBudget:ℝ)-kl-ph := by linarith only [hbox',hk₀,hk₁]
  have hL :
      (prefixLower r kh pl:ℝ)/(r.den:ℝ) =
        (pl:ℝ)+(r.lo:ℝ)/r.den*((pBudget:ℝ)-kh-pl) := by
    change (((r.den-r.lo)*pl+r.lo*(pBudget-kh):ℕ):ℝ)/(r.den:ℝ) = _
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (hr₀.trans hr₁),Nat.cast_sub hkh]
    field_simp [hd.ne']
    ring
  have hU :
      (prefixUpper r kl ph:ℝ)/(r.den:ℝ) =
        (ph:ℝ)+(r.hi:ℝ)/r.den*((pBudget:ℝ)-kl-ph) := by
    change (((r.den-r.hi)*ph+r.hi*(pBudget-kl):ℕ):ℝ)/(r.den:ℝ) = _
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr₁,Nat.cast_sub hkl']
    field_simp [hd.ne']
    ring
  rw [hL,hU]
  dsimp only [P]
  have hpl' := mul_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr hp₀)
  have hph' := mul_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr hp₁)
  have hkl' := mul_nonneg hlow (sub_nonneg.mpr hk₀)
  have hkh' := mul_nonneg hlow (sub_nonneg.mpr hk₁)
  have hul := mul_le_mul_of_nonneg_right hu₀ hsumlo
  have huh := mul_le_mul_of_nonneg_right hu₁ hsumhi
  constructor <;> nlinarith only [hpl',hph',hkl',hkh',hul,huh]

theorem skipUnsafe_sound {r : Row} {kl kh pl ph : ℕ} {k p u : ℝ}
    (hrow : r.lo ≤ r.hi) (hrow' : r.hi < r.den)
    (hk₀ : (kl:ℝ) ≤ k) (hk₁ : k ≤ kh) (hp₀ : (pl:ℝ) ≤ p) (hp₁ : p ≤ ph)
    (hu₀ : (r.lo:ℝ)/r.den ≤ u) (hu₁ : u ≤ (r.hi:ℝ)/r.den)
    (hSkip : skipUnsafe r kl kh pl ph = true) :
    let k' := (pBudget:ℝ)-p-3*u*((pBudget:ℝ)-k-p)
    let P := p+u*((pBudget:ℝ)-k-p)
    r.stage = 0 ∧ (3*(scale:ℝ)/56 ≤ k' ∨
      (pAlphaReal k' ≤ p ∧ p ≤ pBetaReal k') ∨
      (pAlphaReal k' ≤ P ∧ P ≤ pBetaReal k')) := by
  intro k' P
  unfold skipUnsafe at hSkip
  split at hSkip
  · rename_i hc
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hc
    obtain ⟨hStage,h3,hBox⟩ := hc
    change kh+ph ≤ pBudget at hBox
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at hSkip
    have hden := Nat.zero_lt_of_lt hrow'
    have hbox' : (kh:ℝ)+ph ≤ pBudget := by exact_mod_cast hBox
    have hph : ph ≤ pBudget := by omega
    have hpk : p ≤ (pBudget:ℝ)-k := by linarith only [hbox',hk₁,hp₁]
    have hK : (boundaryLevel r kl ph:ℝ) ≤ k' :=
      boundaryLevel_lower hden h3 hph hk₀ hp₁ hpk hu₁
    have hA : pAlphaReal k' ≤ (pAlpha (boundaryLevel r kl ph):ℝ) := by
      have h := alpha_round (boundaryLevel r kl ph)
      unfold pAlphaReal at h ⊢
      linarith only [h,hK]
    have hB : (pBeta (boundaryLevel r kl ph):ℝ) ≤ pBetaReal k' := by
      have h := beta_round (boundaryLevel r kl ph)
      unfold pBetaReal at h ⊢
      linarith only [h,hK]
    refine ⟨hStage,?_⟩
    rcases hSkip with ht|⟨ht,hu⟩|⟨ht,hu⟩
    · left
      have hh : ((3*(scale/56):ℕ):ℝ) ≤ (boundaryLevel r kl ph:ℝ) := Nat.cast_le.mpr ht
      have he : 3*(scale:ℝ)/56 = ((3*(scale/56):ℕ):ℝ) := by norm_num [scale]
      rw [he]
      exact hh.trans hK
    · exact Or.inr (Or.inl ⟨hA.trans ((Nat.cast_le.mpr ht).trans hp₀),
        hp₁.trans ((Nat.cast_le.mpr hu).trans hB)⟩)
    · right
      right
      have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr hden
      have ht' : (r.den:ℝ)*(pAlpha (boundaryLevel r kl ph):ℝ) ≤ (prefixLower r kh pl:ℝ) := by
        exact_mod_cast ht
      have hu' : (prefixUpper r kl ph:ℝ) ≤ (r.den:ℝ)*(pBeta (boundaryLevel r kl ph):ℝ) := by
        exact_mod_cast hu
      have ht'' : (pAlpha (boundaryLevel r kl ph):ℝ) ≤ (prefixLower r kh pl:ℝ)/r.den :=
        (le_div_iff₀ hd).mpr (by rwa [mul_comm])
      have hu'' : (prefixUpper r kl ph:ℝ)/r.den ≤ (pBeta (boundaryLevel r kl ph):ℝ) :=
        (div_le_iff₀ hd).mpr (by rwa [mul_comm])
      have hb := prefix_bounds hden hrow hrow'.le hBox hk₀ hk₁ hp₀ hp₁ hu₀ hu₁
      exact ⟨hA.trans (ht''.trans hb.1),hb.2.trans (hu''.trans hB)⟩
  · simp at hSkip

end Tri.Price

end PartPriceUnsafeSound

section PartPriceCover

open MeasureTheory Finset Set Filter
open scoped ENNReal

namespace Tri.Price

noncomputable section

/-- The constraints on the third label after integrating out its
analytic marginal. The two coordinates are normalized by scale. -/
def ActivePair (r : Row) (x : ℝ × ℝ) : Prop :=
  let k := x.1*(scale:ℝ)
  let p := x.2*(scale:ℝ)
  ∃ u : ℝ, (r.lo:ℝ)/r.den ≤ u ∧ u ≤ (r.hi:ℝ)/r.den ∧ 0 < p ∧
    p ≤ 2*pAlphaReal k ∧ 2*u*((pBudget:ℝ)-k)/(1+2*u) ≤ p ∧
    ¬ (pAlphaReal k ≤ p ∧ p ≤ pBetaReal k) ∧
    ¬ (pAlphaReal k ≤ p+u*((pBudget:ℝ)-k-p) ∧ p+u*((pBudget:ℝ)-k-p) ≤ pBetaReal k)

theorem priceDomain_measurable : MeasurableSet priceDomain :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem ae_avoid_vertical (p : ℝ) : ∀ᵐ x : ℝ × ℝ ∂volume, x.2 ≠ p := by
  rw [ae_iff]
  have he : {x : ℝ × ℝ | ¬ x.2 ≠ p} = (univ : Set ℝ) ×ˢ ({p} : Set ℝ) := by
    ext x
    simp
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

theorem activePair_in_cells {r : Row} {m : Mesh} (hm : 0 < m.count) (hmd : 0 < m.density)
    (hrow : r.lo ≤ r.hi) (hrow' : r.hi < r.den) :
    ∀ᵐ x ∂(volume.restrict priceDomain), ActivePair r x → x ∈ allCells r m := by
  have hVert : ∀ᵐ x : ℝ × ℝ ∂volume, ∀ i : ℕ,
      x.2 ≠ meshPoint (pFloor r (m.cut (i+1))) :=
    ae_all_iff.mpr fun i => ae_avoid_vertical _
  filter_upwards [ae_restrict_mem priceDomain_measurable,ae_restrict_of_ae hVert] with x hDomain hNone
  intro hx
  let k := x.1*(scale:ℝ)
  let p := x.2*(scale:ℝ)
  have hs : (0:ℝ) < scale := by norm_num [scale]
  obtain ⟨hK,hP⟩ := hDomain
  obtain ⟨i,hi,hI⟩ := m.cut_cover hm hK
  have hLower : (m.cut i:ℝ) ≤ k := (div_le_iff₀ hs).mp hI.1
  have hUpper : k ≤ (m.cut (i+1):ℝ) := (le_div_iff₀ hs).mp hI.2
  have hkh : m.cut (i+1) ≤ pBudget := by
    refine ((m.cut_mono) (show i+1 ≤ m.count by omega)).trans ?_
    rw [m.cut_last hm]
    decide
  have hpx : p ≤ (5:ℝ)/12*scale := mul_le_mul_of_nonneg_right hP.2 hs.le
  have hkx : k ≤ (3:ℝ)/56*scale := mul_le_mul_of_nonneg_right hK.2 hs.le
  have hpk : p ≤ (pBudget:ℝ)-k := by norm_num [scale,pBudget] at hpx hkx ⊢; linarith
  obtain ⟨u,hul,huh,hp₀,hα,hguard,hfirst,hsecond⟩ := hx
  rcases pRanges_cover hrow hrow' hkh hLower hUpper hp₀ hpk hul huh hpx hα hguard hfirst hsecond with h|h
  · obtain ⟨ab,hab,hpa,hpb⟩ := h
    have hpos := pRanges_positive hab
    have hn := m.num_pos hmd hpos
    have hpI : x.2 ∈ Set.Icc (meshPoint ab.1) (meshPoint ab.2) :=
      ⟨(div_le_iff₀ hs).mpr hpa,(le_div_iff₀ hs).mpr hpb⟩
    obtain ⟨j,hj,hJ⟩ := place_cover hpos.le hn hpI
    simp only [allCells,levelCells,segmentCells,Set.mem_iUnion,exists_prop]
    exact ⟨i,Finset.mem_range.mpr hi,ab,hab,j,Finset.mem_range.mpr hj,hI,hJ⟩
  · have he : x.2 = meshPoint (pFloor r (m.cut (i+1))) := (eq_div_iff hs.ne').mpr h.1.symm
    exact False.elim (hNone i he)

def ClearedPair (x : ℝ × ℝ) (u : ℝ) : Prop :=
  let k := x.1*(scale:ℝ)
  let p := x.2*(scale:ℝ)
  let z := u*((pBudget:ℝ)-k-p)
  let k' := (pBudget:ℝ)-p-3*u*((pBudget:ℝ)-k-p)
  3*(scale:ℝ)/56 ≤ k' ∨ (pAlphaReal k' ≤ p ∧ p ≤ pBetaReal k') ∨
    (pAlphaReal k' ≤ p+z ∧ p+z ≤ pBetaReal k')

theorem skipUnsafe_ae_zero {r : Row} {kl kh pl ph : ℕ} {f : ℝ × ℝ → ℝ≥0∞}
    (hrow : r.lo ≤ r.hi) (hrow' : r.hi < r.den)
    (hSkip : skipUnsafe r kl kh pl ph = true)
    (hZero : ∀ᵐ x ∂(volume.restrict (priceCell kl kh pl ph)),
      r.stage = 0 → (∀ u ∈ Set.Icc ((r.lo:ℝ)/r.den) ((r.hi:ℝ)/r.den), ClearedPair x u) → f x = 0) :
    ∀ᵐ x ∂(volume.restrict (priceCell kl kh pl ph)), f x = 0 := by
  have hm : MeasurableSet (priceCell kl kh pl ph) := measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hm,hZero] with x hx h
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hk₀ := (div_le_iff₀ hs).mp hx.1.1
  have hk₁ := (le_div_iff₀ hs).mp hx.1.2
  have hp₀ := (div_le_iff₀ hs).mp hx.2.1
  have hp₁ := (le_div_iff₀ hs).mp hx.2.2
  have huv : (r.lo:ℝ)/r.den ≤ (r.hi:ℝ)/r.den :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hrow) (Nat.cast_nonneg _)
  have hStage := (skipUnsafe_sound hrow hrow' hk₀ hk₁ hp₀ hp₁ le_rfl huv hSkip).1
  refine h hStage ?_
  intro u hu
  exact (skipUnsafe_sound hrow hrow' hk₀ hk₁ hp₀ hp₁ hu.1 hu.2 hSkip).2

theorem SlabBounds.of_active {r : Row} {m : Mesh} {f : ℝ × ℝ → ℝ≥0∞}
    (hActive : ∀ i < m.count, ∀ ab ∈ pRanges r (m.cut i) (m.cut (i+1)),
      ∀ j < m.num ab.1 ab.2,
        let kl := m.cut i
        let kh := m.cut (i+1)
        let n := m.num ab.1 ab.2
        let pl := place ab.1 ab.2 n j
        let ph := place ab.1 ab.2 n (j+1)
        skipUnsafe r kl kh pl ph = false →
          (whole:ℝ≥0∞)*(∫⁻ x in priceCell kl kh pl ph, f x) ≤ (slab r m kl kh pl ph:ℝ≥0∞))
    (hInactive : ∀ i < m.count, ∀ ab ∈ pRanges r (m.cut i) (m.cut (i+1)),
      ∀ j < m.num ab.1 ab.2,
        let kl := m.cut i
        let kh := m.cut (i+1)
        let n := m.num ab.1 ab.2
        let pl := place ab.1 ab.2 n j
        let ph := place ab.1 ab.2 n (j+1)
        skipUnsafe r kl kh pl ph = true →
          ∀ᵐ x ∂(volume.restrict (priceCell kl kh pl ph)), f x = 0) :
    SlabBounds r m f := by
  intro i hi ab hab j hj kl kh n pl ph
  by_cases h : skipUnsafe r kl kh pl ph = true
  · have hz := hInactive i hi ab hab j hj h
    rw [lintegral_congr_ae hz]
    simp
  · exact hActive i hi ab hab j hj (Bool.eq_false_iff.mpr h)

theorem totalCost_integral_of_active (r : Row) (m : Mesh) (f : ℝ × ℝ → ℝ≥0∞)
    (hm : 0 < m.count) (hmd : 0 < m.density) (hrow : r.lo ≤ r.hi) (hrow' : r.hi < r.den)
    (hs : SlabBounds r m f)
    (hActive : ∀ᵐ x ∂(volume.restrict priceDomain), f x ≠ 0 → ActivePair r x) :
    (whole:ℝ≥0∞)*(∫⁻ x in priceDomain, f x) ≤ (totalCost r m:ℝ≥0∞) := by
  apply totalCost_integral_of_cover r m f hs
  filter_upwards [hActive,activePair_in_cells hm hmd hrow hrow'] with x hx hy
  exact fun h => hy (hx h)

end

end Tri.Price

end PartPriceCover

section PartPriceInvoice

open MeasureTheory
open scoped ENNReal

namespace Tri.Price

noncomputable section

theorem Invoice.integral_bound {rows : List Row} {cost : ℕ} (hInv : Invoice rows cost)
    (ht : cost < whole) (F : Row → ℝ × ℝ → ℝ≥0∞)
    (hRow : ∀ r ∈ rows, r.lo ≤ r.hi ∧ r.hi < r.den)
    (hMeas : ∀ r ∈ rows, AEMeasurable (F r) (volume.restrict priceDomain))
    (hActive : ∀ r ∈ rows, ∀ᵐ x ∂(volume.restrict priceDomain), F r x ≠ 0 → ActivePair r x)
    (hSlabs : ∀ r ∈ rows, ∀ m : Mesh, 0 < m.count → 0 < m.density →
      totalCost r m < whole → SlabBounds r m (F r)) :
    (whole:ℝ≥0∞)*(∫⁻ x in priceDomain, (rows.map (fun r => F r x)).sum) ≤ (cost:ℝ≥0∞) := by
  induction hInv with
  | nil => simp
  | @cons r rs x y hPaid hTail ih =>
    obtain ⟨m,hm,hmd,hEq⟩ := hPaid
    have hr : r ∈ r::rs := List.mem_cons_self
    have hlt : totalCost r m < whole := by rw [hEq]; omega
    have hs := hSlabs r hr m hm hmd hlt
    have hhead := totalCost_integral_of_active r m (F r) hm hmd (hRow r hr).1 (hRow r hr).2 hs
      (hActive r hr)
    rw [hEq] at hhead
    have htail := ih (by omega) (fun q hq => hRow q (List.mem_cons_of_mem _ hq))
      (fun q hq => hMeas q (List.mem_cons_of_mem _ hq))
      (fun q hq => hActive q (List.mem_cons_of_mem _ hq))
      (fun q hq => hSlabs q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [lintegral_add_left' (hMeas r hr),mul_add]
    exact add_le_add hhead htail

end

end Tri.Price

end PartPriceInvoice
