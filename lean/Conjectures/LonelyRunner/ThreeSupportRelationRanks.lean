import Conjectures.LonelyRunner.ThreeSupportRelationRanks.Sandwich

/-!
We use the short relation space to choose coordinates in its quotient.
Independent coordinates have no nontrivial resonance supported on at
most three of them in the frequency box. This makes the two- and
three-factor averages in the closed-arc bound exact.

The coordinate strategy is from the task brief (lXiaoSel1). The grid
estimate and the conversion to characters adapt qubyyang's argument in
Conjectures.LonelyRunner.TwoSupportRelationComponents (b3ecfb09e).
-/

open Finset Module Submodule
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace RankThree

abbrev I := Fin 11
variable {p : ℕ} [Fact p.Prime] [NeZero p]
abbrev V (p : ℕ) := I → ZMod p


def R (u : V p) (H : ℕ) (h : I → ℤ) : Prop :=
  (∀ j, (h j).natAbs ≤ H) ∧
  (univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
  (∑ j, (h j : ZMod p) * u j) = 0

def row (p : ℕ) (h : I → ℤ) : V p := fun i => (h i : ZMod p)

def short (u : V p) (H s : ℕ) : Prop := ∃ h : Fin s → I → ℤ,
  LinearIndependent (ZMod p) (fun i => row p (h i)) ∧ ∀ i, R u H (h i)

def rows (u : V p) (H : ℕ) : Set (V p) :=
  {v | ∃ h, row p h = v ∧ R u H h}

def S (u : V p) (H : ℕ) := span (ZMod p) (rows u H)

def axis (u : V p) (H : ℕ) (i : I) : V p ⧸ S u H :=
  (S u H).mkQ ((Pi.basisFun (ZMod p) I) i)

theorem short_of_dim {u : V p} {H s : ℕ} (hs : s ≤ finrank (ZMod p) (S u H)) :
    short u H s := by
  classical
  obtain ⟨b, hb, he, hl⟩ := exists_linearIndependent (ZMod p) (rows u H)
  letI : Fintype b := Fintype.ofFinite b
  have hcard : s ≤ Fintype.card b := by
    rw [← finrank_span_eq_card hl, Subtype.range_coe, he]
    exact hs
  let e : Fin s ↪ b := (Fin.castLEEmb hcard).trans (Fintype.equivFin b).symm.toEmbedding
  choose h hh hr using fun i : Fin s => show ∃ h, row p h = (e i).val ∧ R u H h from
    hb (e i).property
  refine ⟨h, ?_, hr⟩
  simp_rw [hh]
  exact hl.comp e e.injective

theorem axis_span (u : V p) (H : ℕ) :
    span (ZMod p) (Set.range (axis u H)) = ⊤ := by
  rw [show axis u H = (S u H).mkQ ∘ (Pi.basisFun (ZMod p) I) from rfl,
    Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr (S u H).mkQ_surjective]

theorem axis_ne (u : V p) (hu : ∀ i, u i ≠ 0) (H : ℕ) (i : I) : axis u H i ≠ 0 := by
  intro h
  have he : (Pi.basisFun (ZMod p) I) i ∈ S u H := by
    rw [← (S u H).ker_mkQ, LinearMap.mem_ker]
    exact h
  let φ : V p →ₗ[ZMod p] ZMod p := ∑ i : I, (u i) • LinearMap.proj i
  have hφ (v : V p) : φ v = ∑ j, v j * u j := by
    simp [φ, LinearMap.sum_apply, mul_comm]
  have hs : S u H ≤ LinearMap.ker φ := by
    apply span_le.mpr
    rintro v ⟨h, rfl, -, -, hv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    exact hv
  have hz := LinearMap.mem_ker.mp (hs he)
  rw [hφ, Pi.basisFun_apply] at hz
  exact hu i (by simpa [Pi.single_apply] using hz)


section
variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Module.Finite F W]
  {v : I → W}

lemma dimOn {A : Finset I} (ha : LinearIndepOn F v ↑A) :
    finrank F (span F (v '' (A : Set I))) = A.card := by
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card ha).trans (Fintype.card_coe A)

lemma chooseAxis {r : ℕ} (htop : span F (Set.range v) = ⊤)
    (hd : r ≤ finrank F W) :
    ∃ A : Finset I, A.card = r ∧ LinearIndepOn F v ↑A := by
  classical
  obtain ⟨b, -, -, hs, hb⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v ∅ by simp) (Set.empty_subset (Set.univ : Set I))
  have he : span F (v '' b) = ⊤ := by
    rw [Set.image_univ] at hs
    exact top_unique (htop ▸ (span_le.mpr hs : span F (Set.range v) ≤ span F (v '' b)))
  have hi : LinearIndepOn F v ↑b.toFinset := by simpa
  have hc := dimOn hi
  rw [Set.coe_toFinset, he, finrank_top] at hc
  obtain ⟨A, ha, hr⟩ := exists_subset_card_eq (hd.trans_eq hc)
  exact ⟨A, hr, hi.mono (coe_subset.mpr ha)⟩

lemma chooseBefore {r : ℕ} {A : Finset I} (ha : LinearIndepOn F v ↑A) (hr : r+1 ≤ A.card)
    (i : I) (hi : v i ≠ 0) :
    ∃ J : Finset I, J ⊆ A ∧ i ∉ J ∧ J.card = r ∧ LinearIndepOn F v ↑(insert i J) := by
  classical
  obtain ⟨b,hb,hbi,hs,hl⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v {i} from (linearIndepOn_singleton_iff F).mpr hi)
    (show ({i} : Set I) ⊆ insert i (A : Set I) by simp)
  have hm : span F (v '' (A : Set I)) ≤ span F (v '' b) :=
    span_le.mpr ((Set.image_mono (Set.subset_insert i _)).trans hs)
  have ht := finrank_mono hm
  have hli : LinearIndepOn F v ↑b.toFinset := by simpa
  rw [dimOn ha, ← Set.coe_toFinset b, dimOn hli] at ht
  obtain ⟨J, hj, hc⟩ := exists_subset_card_eq
    (show r ≤ (b.toFinset.erase i).card by rw [card_erase_of_mem (Set.mem_toFinset.mpr (hbi (by simp)))]; omega)
  refine ⟨J, ?_, fun h => notMem_erase _ _ (hj h), hc, hl.mono ?_⟩
  · intro j h
    have h' := mem_erase.mp (hj h)
    exact (Set.mem_insert_iff.mp (hb (Set.mem_toFinset.mp h'.2))).resolve_left h'.1
  · intro j h
    rcases mem_insert.mp h with rfl|h
    · exact hbi (by simp)
    exact Set.mem_toFinset.mp (mem_erase.mp (hj h)).2
end


lemma mixed (u : V p) (h₈ : short u 39 8) (h₉ : short u 49 9) :
    ∃ h : Fin 9 → I → ℤ, LinearIndependent (ZMod p) (fun i => row p (h i)) ∧
      ∀ i, R u (if i.val < 8 then 39 else 49) (h i) := by
  obtain ⟨a, ha, ha'⟩ := h₈
  obtain ⟨b, hb, hb'⟩ := h₉
  have h : ∃ i, row p (b i) ∉ span (ZMod p) (Set.range fun j => row p (a j)) := by
    by_contra! hc
    have hle : span (ZMod p) (Set.range fun j => row p (b j)) ≤
        span (ZMod p) (Set.range fun j => row p (a j)) := span_le.mpr (Set.range_subset_iff.mpr hc)
    have hbad := finrank_mono hle
    rw [finrank_span_eq_card ha, finrank_span_eq_card hb, Fintype.card_fin, Fintype.card_fin] at hbad
    omega
  obtain ⟨j,hj⟩ := h
  refine ⟨Fin.snoc a (b j), ?_, ?_⟩
  · convert ha.finSnoc hj using 1
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last]
      exact hb' j
    · simpa [k.isLt] using ha' k

lemma anchors {u : V p} {H r s : ℕ} (hrs : r+s=12) (hn : ¬ short u H s) :
    ∃ A : Finset I, A.card = r ∧ LinearIndepOn (ZMod p) (axis u H) ↑A := by
  apply chooseAxis (axis_span u H)
  have h := (S u H).finrank_quotient_add_finrank
  have h' : ¬ s ≤ finrank (ZMod p) (S u H) := fun he => hn (short_of_dim he)
  rw [show finrank (ZMod p) (V p) = 11 by simp [V,I]] at h
  omega


lemma zeroRow {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A)
    {h : I → ℤ} (rh : R u H h) (hh : ∀ i, i ∉ A → h i = 0) (hp : H < p) :
    ∀ i, h i = 0 := by
  have hz : ∑ i ∈ A, (h i : ZMod p) • axis u H i = 0 := by
    have hmem : row p h ∈ S u H := subset_span (show row p h ∈ rows u H from ⟨h,rfl,rh⟩)
    have he : (∑ i ∈ A, (h i : ZMod p) • (Pi.basisFun (ZMod p) I) i) = row p h := by
      ext j
      by_cases hj : j ∈ A
      · simp [sum_apply, Pi.basisFun_apply, Pi.single_apply, hj, row]
      · simp [sum_apply, Pi.basisFun_apply, Pi.single_apply, hj, row, hh j hj]
    rw [← (S u H).ker_mkQ, LinearMap.mem_ker, ← he, map_sum] at hmem
    simp only [map_smul] at hmem
    exact hmem
  intro i
  by_cases hi : i ∈ A
  · have hv := (linearIndepOn_iff'.mp ha) A (fun j => (h j : ZMod p)) (by rfl) hz i hi
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) p).mp hv
    have dvd : p ∣ (h i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra hn
    exact (not_le.mpr (lt_of_le_of_lt (rh.1 i) hp)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dvd)
  · exact hh i hi

lemma clean3 {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ℤ) (ha' : a.natAbs ≤ H) (hb' : b.natAbs ≤ H) (hc' : c.natAbs ≤ H)
    (hs : (a : ZMod p)*u i + (b : ZMod p)*u j + (c : ZMod p)*u k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let h : I → ℤ := fun l => if l=i then a else if l=j then b else if l=k then c else 0
  have h0 := fun (l : I) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) =>
    show h l = 0 by simp [h,hli,hlj,hlk]
  have hr : R u H h := by
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp [h]; split_ifs <;> simp [*]
    · apply le_trans (b := ({i,j,k} : Finset I).card)
      · apply card_le_card
        intro l hl
        have hne := (mem_filter.mp hl).2
        simp only [mem_insert,mem_singleton]
        by_contra! hn
        exact hne (h0 l hn.1 hn.2.1 hn.2.2)
      · simp [hij,hik,hjk]
    · rw [← sum_subset (subset_univ ({i,j,k} : Finset I)) (by
        intro l _ hn
        simp at hn
        rw [h0 l hn.1 hn.2.1 hn.2.2]; simp)]
      simp [h,hij,hik,hjk,hij.symm,hik.symm,hjk.symm,← add_assoc,hs]
  have hz := zeroRow ha hr (fun l hl => h0 l (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)) hp
  exact ⟨by simpa [h] using hz i, by simpa [h,hij.symm] using hz j,
    by simpa [h,hik.symm,hjk.symm] using hz k⟩


lemma clean2 {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (a b : ℤ) (ha' : a.natAbs ≤ H) (hb' : b.natAbs ≤ H)
    (hs : (a : ZMod p)*u i + (b : ZMod p)*u j = 0) :
    a = 0 ∧ b = 0 := by
  let h : I → ℤ := fun l => if l=i then a else if l=j then b else 0
  have h0 := fun (l : I) (hli : l ≠ i) (hlj : l ≠ j) =>
    show h l = 0 by simp [h,hli,hlj]
  have hr : R u H h := by
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp [h]; split_ifs <;> simp [*]
    · apply le_trans (b := ({i,j} : Finset I).card)
      · apply card_le_card
        intro l hl
        have hne := (mem_filter.mp hl).2
        simp only [mem_insert,mem_singleton]
        by_contra! hn
        exact hne (h0 l hn.1 hn.2)
      · simp [hij]
    · rw [← sum_subset (subset_univ ({i,j} : Finset I)) (by
        intro l _ hn
        simp at hn
        rw [h0 l hn.1 hn.2]; simp)]
      simp [h,hij,hij.symm,hs]
  have hz := zeroRow ha hr (fun l hl => h0 l (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)) hp
  exact ⟨by simpa [h] using hz i, by simpa [h,hij.symm] using hz j⟩

lemma boxBound {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p) (hc : 3 ≤ A.card) :
    (H+1)^3 ≤ p := by
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hB
  have hi := hBA (show i ∈ ({i,j,k} : Finset I) by simp)
  have hj := hBA (show j ∈ ({i,j,k} : Finset I) by simp)
  have hk := hBA (show k ∈ ({i,j,k} : Finset I) by simp)
  let f : Fin (H+1) × Fin (H+1) × Fin (H+1) → ZMod p :=
    fun v => (v.1.val : ZMod p) * u i + (v.2.1.val : ZMod p) * u j + (v.2.2.val : ZMod p) * u k
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
    dsimp only [f] at h
    obtain ⟨h₁,h₂,h₃⟩ := clean3 ha hp hi hj hk hij hik hjk ((a.val : ℤ) - d.val)
      ((b.val : ℤ) - e.val) ((c.val : ℤ) - g.val) (by omega) (by omega) (by omega)
      (by push_cast; rw [sub_mul,sub_mul,sub_mul,sub_add_sub_comm,sub_add_sub_comm,h,sub_self])
    exact Prod.ext (Fin.ext (by simp only; omega)) (Prod.ext (Fin.ext (by simp only; omega))
      (Fin.ext (by simp only; omega)))
  have h := Fintype.card_le_of_injective _ hf
  simpa [ZMod.card, pow_succ, mul_assoc] using h


/- The one-dimensional count and character conversion here are adapted from
   qubyyang's TwoSupportRelationComponents (b3ecfb09e, Apache-2.0).
   We use the degree H sandwich instead of the fixed degree 189. -/
theorem gridBound (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun j : Fin d =>
      Int.fract (a + (j.val : ℝ) / (d : ℝ)) ≤ (1 : ℝ) / 20 ∨
      (19 : ℝ) / 20 ≤ Int.fract (a + (j.val : ℝ) / (d : ℝ)))).card ≤ d / 10 + 1 := by
  let lo : ℝ := (d : ℝ) * (-1 / 20) - (d : ℝ) * a
  let hi : ℝ := (d : ℝ) * (1 / 20) - (d : ℝ) * a
  let f : ℤ → Fin d := fun z => ⟨z.natMod d, Int.natMod_lt hd.ne'⟩
  refine le_trans (Finset.card_le_card_of_surjOn (s := Finset.Icc ⌈lo⌉ ⌊hi⌋) f ?_) ?_
  · intro j hj
    let x := a + (j.val : ℝ) / (d : ℝ)
    have hx : Int.fract x ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract x :=
      (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht₁, ht₂⟩ : ∃ t : ℤ, -1 / 20 ≤ x - (t : ℝ) ∧ x - (t : ℝ) ≤ 1 / 20 := by
      rcases hx with h | h
      · refine ⟨⌊x⌋, ?_, h⟩
        exact le_trans (by norm_num : (-1 : ℝ) / 20 ≤ 0) (Int.fract_nonneg x)
      · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
        · push_cast
          linarith only [h, Int.fract_add_floor x]
        · push_cast
          linarith only [Int.fract_lt_one x, Int.fract_add_floor x]
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    let z : ℤ := (j.val : ℤ) - (d : ℤ) * t
    have hz : (z : ℝ) = (d : ℝ) * (x - (t : ℝ)) - (d : ℝ) * a := by
      dsimp only [z, x]
      push_cast
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hdR.ne']
      ring
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₁ hdR.le) _
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₂ hdR.le) _
    · apply Fin.ext
      change z.natMod d = j.val
      have hjd : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      dsimp only [z, Int.natMod]
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjd,
        Int.toNat_natCast]
  · rw [Int.card_Icc]
    have hgap : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by
      have hreal : (10 : ℝ) * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
        have hlen : 10 * (hi - lo) = (d : ℝ) := by
          dsimp only [hi, lo]
          ring
        linarith only [Int.floor_le hi, Int.le_ceil lo, hlen]
      exact_mod_cast hreal
    omega
def arcBad (x : ℝ) : Prop :=
  Int.fract x ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ Int.fract x

def badInd (x : ℝ) : ℝ := if arcBad x then 1 else 0

theorem badInd_binary (x : ℝ) : badInd x = 0 ∨ badInd x = 1 := by
  by_cases hx : arcBad x <;> simp [badInd, hx]

theorem sum_bad {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 0 < p)
    (a : ℝ) (v : ZMod p) (hv : v ≠ 0) :
    (∑ l : ZMod p, badInd (a + ((l * v).val : ℝ) / (p : ℝ))) ≤ (p : ℝ) / 10 + 1 := by
  let e : ZMod p ≃ Fin p := (Equiv.mulRight₀ v hv).trans
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun j => (j.val : ZMod p)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  have hs := e.sum_comp (fun j => badInd (a + (j.val : ℝ) / (p : ℝ)))
  change (∑ l : ZMod p, badInd (a + ((l * v).val : ℝ) / (p : ℝ))) = _ at hs
  rw [hs]
  unfold badInd
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb := gridBound a p hp
  have hR : (((Finset.univ.filter (fun j : Fin p =>
      arcBad (a + (j.val : ℝ) / (p : ℝ)))).card : ℕ) : ℝ) ≤ ((p / 10 + 1 : ℕ) : ℝ) := by
    unfold arcBad
    exact_mod_cast hb
  refine hR.trans ?_
  push_cast
  apply add_le_add_left
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
  exact_mod_cast Nat.div_mul_le_self p 10

def ePhase (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem mode_eq_phase {p : ℕ} [NeZero p] (w l : ZMod p) (k : ℤ) :
    ZMod.stdAddChar ((k : ZMod p) * w * l) =
      ePhase ((k : ℝ) * (((l*w).val : ℝ)/(p : ℝ))) := by
  have hm : ((k : ZMod p) * w * l) = ((k * ((l*w).val : ℤ) : ℤ) : ZMod p) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ac_rfl
  rw [hm, ZMod.stdAddChar_coe, ePhase]
  congr 1
  push_cast
  ring



def band (H : ℕ) := Finset.Icc (-(H:ℤ)) (H:ℤ)

def poly (H : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ band H, c k * ePhase ((k : ℝ)*x)).re

lemma polyReal {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k)) (x : ℝ) :
    (poly H c x : ℂ) = ∑ k ∈ band H, c k * ePhase ((k : ℝ)*x) := by
  let f : ℤ → ℂ := fun k => c k * ePhase ((k : ℝ)*x)
  have hsymm : conj (∑ k ∈ band H, f k) = ∑ k ∈ band H, f k := by
    rw [map_sum]
    refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
    · simp [band]; omega
    · simp [band]; omega
    · simp
    · simp
    · intro k _
      simp only [f, hc, ePhase, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.star_def, map_ofNat]
      push_cast
      congr 2 <;> ring
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im] at him
  change (((∑ k ∈ band H, f k).re : ℝ) : ℂ) = ∑ k ∈ band H, f k
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;> linarith

def Wave (H : ℕ) (v : ZMod p) (f : ZMod p → ℝ) (m : ℝ) : Prop :=
  ∃ c : ℤ → ℂ, c 0 = (m : ℂ) ∧ ∀ l, (f l : ℂ) =
    ∑ k ∈ band H, c k * ZMod.stdAddChar ((k : ZMod p)*v*l)

lemma wave_poly {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k))
    {m : ℝ} (hm : c 0 = (m : ℂ)) (v : ZMod p) (z : ℝ) :
    Wave H v (fun l => poly H c (z + ((l*v).val : ℝ)/(p : ℝ))) m := by
  refine ⟨fun k => c k * ePhase ((k : ℝ)*z), by simp [ePhase,hm], fun l => ?_⟩
  rw [polyReal hc]
  refine sum_congr rfl fun k _ => ?_
  rw [mode_eq_phase, mul_assoc]
  unfold ePhase
  rw [← Complex.exp_add]
  push_cast
  congr 2 <;> ring

lemma char_total (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)


lemma freq_cancel {α : Type} (T : Finset α) (a₀ : α) (h₀ : a₀ ∈ T)
    (t : α → ZMod p) (c : α → ℂ) (hz : t a₀ = 0)
    (ht : ∀ a ∈ T, t a = 0 → a = a₀) :
    (∑ l : ZMod p, ∑ a ∈ T, c a * ZMod.stdAddChar (t a * l)) = c a₀ * p := by
  rw [sum_comm, sum_eq_single_of_mem a₀ h₀]
  · rw [← mul_sum, char_total, if_pos hz]
  · intro a ha hne
    rw [← mul_sum, char_total, if_neg (mt (ht a ha) hne), mul_zero]

lemma inBand {H : ℕ} {a : ℤ} (ha : a ∈ band H) : a.natAbs ≤ H := by
  have := mem_Icc.mp ha
  omega

lemma pairAvg {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    {f g : ZMod p → ℝ} {m n : ℝ}
    (hf : Wave H (u i) f m) (hg : Wave H (u j) g n) :
    ∑ l, f l * g l = m * n * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  let t := fun a : ℤ × ℤ => (a.1 : ZMod p)*u i + (a.2 : ZMod p)*u j
  let w := fun a : ℤ × ℤ => c a.1 * d a.2
  have h := freq_cancel (band H ×ˢ band H) (0,0) (by simp [band]) t w (by simp [t]) (by
    rintro ⟨a,b⟩ hab he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨rfl,rfl⟩ := clean2 ha hp hi hj hij a b (inBand h₁) (inBand h₂) he
    rfl)
  apply Complex.ofReal_injective
  push_cast
  change _ = (m : ℂ) * (n : ℂ) * p
  rw [← hc, ← hd, show c 0 * d 0 = w (0,0) from rfl, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl


lemma tripleAvg {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f g h : ZMod p → ℝ} {m n r : ℝ}
    (hf : Wave H (u i) f m) (hg : Wave H (u j) g n) (hh : Wave H (u k) h r) :
    ∑ l, f l * g l * h l = m * n * r * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  obtain ⟨e,he,hh⟩ := hh
  let t := fun a : ℤ × ℤ × ℤ =>
    (a.1 : ZMod p)*u i + (a.2.1 : ZMod p)*u j + (a.2.2 : ZMod p)*u k
  let w := fun a : ℤ × ℤ × ℤ => c a.1 * d a.2.1 * e a.2.2
  have ht := freq_cancel (band H ×ˢ band H ×ˢ band H) (0,0,0) (by simp [band]) t w
    (by simp [t]) (by
    rintro ⟨a,b,c'⟩ hab hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
    obtain ⟨rfl,rfl,rfl⟩ := clean3 ha hp hi hj hk hij hik hjk a b c'
      (inBand h₁) (inBand h₂) (inBand h₃) hz
    rfl)
  apply Complex.ofReal_injective
  push_cast
  rw [← hc, ← hd, ← he, show c 0 * d 0 * e 0 = w (0,0,0) from rfl, ← ht]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,hh,mul_assoc,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl


def X (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  z i + ((l*u i).val : ℝ)/(p : ℝ)

def B (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ := badInd (X u z i l)

lemma arcI (x : ℝ) :
    badInd x = if Int.fract (x - (-1/20)) ≤ 1/10 then 1 else 0 := by
  have h : Int.fract (x - (-1/20)) = Int.fract (Int.fract x + 1/20) := by
    rw [neg_div, sub_neg_eq_add, Int.fract_fract_add]
  rw [h]
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  by_cases hx : 19/20 ≤ Int.fract x
  · have he : Int.fract (Int.fract x + 1/20) = Int.fract x + 1/20 - 1 := by
      rw [Int.fract, show ⌊Int.fract x + 1/20⌋ = 1 by
        apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith, Int.cast_one]
    simp only [badInd, arcBad, he, hx, or_true, ↓reduceIte, show Int.fract x + 1/20 - 1 ≤ 1/10 by linarith]
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    have he : Int.fract x + 1/20 ≤ 1/10 ↔ Int.fract x ≤ 1/20 := by constructor <;> intro <;> linarith
    simp only [badInd,arcBad,hx,he,or_false]

lemma sandwich (u : V p) (z : I → ℝ) (H K : ℕ) (hk : 1 ≤ K) (he : 10*K = H+1) :
    ∃ v q : I → ZMod p → ℝ,
      (∀ i, Wave H (u i) (v i) (1/10)) ∧
      (∀ i, Wave H (u i) (q i) (1/((H:ℝ)+1))) ∧
      ∀ l i, (B u z i l = 0 ∨ B u z i l = 1) ∧
        0 ≤ v i l ∧ v i l ≤ 1 ∧ |B u z i l - v i l| ≤ q i l := by
  obtain ⟨a,b,ha,hb,hc,-,-,h⟩ :=
    RankThree.Sandwich.1 (H+1) K hk (by omega) (-1/20)
  have hn : (K : ℝ) / ((H+1:ℕ) : ℝ) = 1/10 := by
    rw [← he]; push_cast
    have : (0:ℝ) < K := by exact_mod_cast hk
    field_simp
  refine ⟨fun i l => poly H a (X u z i l), fun i l => poly H b (X u z i l),
    fun i => wave_poly (fun k => (hc k).1) ?_ (u i) (z i),
    fun i => wave_poly (fun k => (hc k).2) ?_ (u i) (z i), fun l i => ?_⟩
  · rw [ha, ← hn]; push_cast; rfl
  · rw [hb]; push_cast; rfl
  · refine ⟨badInd_binary _, ?_⟩
    have hs := h (X u z i l)
    dsimp only [B,poly,band,ePhase]
    rw [arcI]
    rw [hn, show 1 - ((H+1:ℕ) : ℤ) = -(H:ℤ) by omega,
      show ((H+1:ℕ) : ℤ) - 1 = (H:ℤ) by omega] at hs
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hs

lemma countPairs (J : Finset I) :
    ∑ j ∈ J, (J.filter (fun k => j < k)).card = J.card.choose 2 := by
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert i J hi ih =>
    have hn : i ∉ J := fun h => lt_irrefl _ (hi i h)
    rw [sum_insert hn, card_insert_of_notMem hn, Nat.choose_succ_succ' J.card 1, Nat.choose_one_right]
    congr 1
    · rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem hi]
    · rw [← ih]
      exact sum_congr rfl (fun j hj => by simp [filter_insert,not_lt.mpr (hi j hj).le])


def overlap (u : V p) (z : I → ℝ) (i : I) (J : Finset I) (l : ZMod p) : ℝ :=
  if B u z i l = 1 ∧ ∃ j ∈ J, B u z j l = 1 then 1 else 0

def rate (H n : ℕ) : ℝ :=
  (n:ℝ) * (1/10 * (1/10) - 1/((H:ℝ)+1)*(1/10) - 1/((H:ℝ)+1)*(1/10))
   - (n.choose 2 : ℝ) * (1/10 * (1/10) * (1/10))

lemma contribution {u : V p} {z : I → ℝ} {H K : ℕ}
    (hk : 1 ≤ K) (he : 10*K = H+1) (hp : H < p)
    (i : I) (J : Finset I) (hi : i ∉ J)
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑(insert i J)) :
    rate H J.card * p ≤ ∑ l, overlap u z i J l := by
  obtain ⟨v,q,hv,hq,h⟩ := sandwich u z H K hk he
  have him : i ∈ insert i J := mem_insert_self ..
  have hjm : ∀ j ∈ J, j ∈ insert i J := fun j hj => mem_insert_of_mem hj
  have hd : ∀ j ∈ J, i ≠ j := fun j hj he => hi (he.symm ▸ hj)
  have hl (l : ZMod p) := RankThree.Sandwich.2
    11 i J (fun j => B u z j l) (fun j => v j l) (fun j => q j l) hi (h l)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun l _ => hl l))
  rw [sum_sub_distrib, sum_comm, sum_comm (s := univ) (t := J)]
  have hpairs : (∑ j ∈ J, ∑ l,
      (v i l * v j l - q i l * v j l - q j l * v i l)) =
      J.card * (1/10 * (1/10) - 1/((H:ℝ)+1)*(1/10) - 1/((H:ℝ)+1)*(1/10)) * (p:ℝ) := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sum_sub_distrib, sum_sub_distrib,
      pairAvg ha hp him (hjm j hj) (hd j hj) (hv i) (hv j),
      pairAvg ha hp him (hjm j hj) (hd j hj) (hq i) (hv j),
      pairAvg ha hp (hjm j hj) him (hd j hj).symm (hq j) (hv i)]
    ring

  have htrip : (∑ j ∈ J, ∑ l, ∑ k ∈ J.filter (fun k => j < k),
        v i l * v j l * v k l) =
      (J.card.choose 2 : ℝ) * (1/10 * (1/10) * (1/10)) * (p:ℝ) := by
    rw [← countPairs, Nat.cast_sum, sum_mul, sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sum_comm,mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun k hkk => ?_)
    obtain ⟨hk', hjk⟩ := mem_filter.mp hkk
    exact tripleAvg ha hp him (hjm j hj) (hjm k hk') (hd j hj) (hd k hk') hjk.ne
      (hv i) (hv j) (hv k)
  rw [hpairs, htrip, rate, sub_mul]


def cover (u : V p) (z : I → ℝ) (A : Finset I) (l : ZMod p) : ℝ :=
  if ∃ i ∈ A, B u z i l = 1 then 1 else 0

def saved (u : V p) (z : I → ℝ) (A : Finset I) : ℝ :=
  (∑ i ∈ A, ∑ l, B u z i l) - ∑ l, cover u z A l

lemma saved_insert {u : V p} {z : I → ℝ} {J A : Finset I}
    {i : I} (hi : i ∉ A) (hj : J ⊆ A) :
    (∑ l, overlap u z i J l) + saved u z A ≤ saved u z (insert i A) := by
  have h (l : ZMod p) :
      overlap u z i J l + cover u z (insert i A) l ≤ B u z i l + cover u z A l := by
    unfold overlap cover
    have he : (∃ j ∈ insert i A, B u z j l = 1) ↔
        B u z i l = 1 ∨ (∃ j ∈ A, B u z j l = 1) := by simp
    have hm : (∃ j ∈ J, B u z j l = 1) → ∃ j ∈ A, B u z j l = 1 := by
      rintro ⟨j,hj',hj''⟩
      exact ⟨j,hj hj',hj''⟩
    simp only [he]
    rcases (show B u z i l = 0 ∨ B u z i l = 1 from badInd_binary _) with h|h
    · simp [h]
    · by_cases hc : ∃ j ∈ J, B u z j l = 1
      · simp [h,hc,hm hc]
      · simp [h,hc]; split <;> norm_num
  have hs := sum_le_sum (s := univ) (fun l _ => h l)
  rw [sum_add_distrib,sum_add_distrib] at hs
  unfold saved
  rw [sum_insert hi]
  linarith only [hs]

def total (H n : ℕ) := ∑ k ∈ range n, rate H k

lemma initial {u : V p} {z : I → ℝ} {H K : ℕ} (hk : 1 ≤ K) (he : 10*K = H+1)
    (hp : H < p) (A : Finset I) (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) :
    total H A.card * p ≤ saved u z A := by
  induction A using Finset.induction_on with
  | empty => simp [total,saved,cover]
  | @insert i J hi ih =>
    have h := ih (ha.mono (by simp))
    have h' := contribution (z := z) hk he hp i J hi ha
    rw [card_insert_of_notMem hi, total, sum_range_succ, add_mul, add_comm]
    exact (add_le_add h' h).trans (saved_insert hi (Subset.refl J))


lemma fullSavings {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    {H K r : ℕ} (hk : 1 ≤ K) (he : 10*K = H+1) (hp : H < p)
    (A : Finset I) (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hc : A.card = r+1) :
    total H (r+1) * p + (11-((r:ℝ)+1)) * (rate H r * p) ≤ saved u z univ := by
  have step (T : Finset I) (ht : Disjoint T A) :
      total H (r+1)*p + (T.card:ℝ)*(rate H r*p) ≤ saved u z (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simpa [hc] using initial (z := z) hk he hp A ha
    | @insert i T hi ih =>
      rw [disjoint_insert_left] at ht
      obtain ⟨J,hj,hij,hc',hl⟩ := chooseBefore ha hc.ge i (axis_ne u hu H i)
      have h₀ : i ∉ T ∪ A := by simp [hi, ht.1]
      have h₁ := contribution (z := z) hk he hp i J hij hl
      rw [hc'] at h₁
      have h₂ := saved_insert (z := z) (u := u) h₀ (show J ⊆ T ∪ A from hj.trans subset_union_right)
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, insert_union]
      linarith only [h₁,h₂,ih ht.2]
  have h := step (univ \ A) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ A),card_sdiff_of_subset (subset_univ A),hc] at h
  have hn : r+1 ≤ 11 := by simpa [I, hc] using card_le_univ A
  rw [card_univ, show Fintype.card I = 11 from rfl, Nat.cast_sub hn] at h
  push_cast at h
  exact h


def good (u : V p) (z : I → ℝ) : Finset (ZMod p) :=
  univ.filter (fun l => ∀ i, (1:ℝ)/20 < min (Int.fract (X u z i l)) (1 - Int.fract (X u z i l)))

lemma countGood {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0) :
    saved u z univ ≤ (p:ℝ)/10 + (good u z).card + 11 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hs : (∑ i, ∑ l, B u z i l) ≤ ∑ _ : I, ((p:ℝ)/10 + 1) :=
    sum_le_sum (fun i _ => sum_bad hp (z i) (u i) (hu i))
  rw [sum_const, card_univ, show Fintype.card I = 11 from rfl, nsmul_eq_mul] at hs
  have hcov (l : ZMod p) : cover u z univ l + (if l ∈ good u z then (1:ℝ) else 0) = 1 := by
    have he : l ∈ good u z ↔ ¬ ∃ i ∈ univ, B u z i l = 1 := by
      simp only [good,mem_filter,mem_univ,true_and,lt_min_iff,not_exists]
      apply forall_congr'
      intro i
      unfold B badInd arcBad
      split_ifs with h
      · simp only [ne_eq,not_true_eq_false,iff_false]
        rintro ⟨h₁,h₂⟩
        rcases h with h|h <;> linarith
      · push Not at h
        simp only [zero_ne_one, not_false_eq_true, iff_true]
        constructor <;> linarith
    simp only [he,cover]
    by_cases hm : ∃ i ∈ univ, B u z i l = 1 <;>
      simp only [hm,not_true_eq_false,not_false_eq_true,↓reduceIte,add_zero,zero_add]
  have hcs := sum_congr (show (univ : Finset (ZMod p)) = univ from rfl) (fun l _ => hcov l)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ, ZMod.card, nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hcs
  unfold saved
  push_cast at hs
  linarith only [hs,hcs]


lemma density {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    {H K r s : ℕ} (hk : 1 ≤ K) (he : 10*K = H+1) (hp : H < p)
    (hr : 2 ≤ r) (hrs : r+1+s = 12)
    (c : ℝ) (hc : total H (r+1) + (11-((r:ℝ)+1)) * rate H r = c + 1/10)
    (hn : ¬ short u H s) :
    (H+1)^3 ≤ p ∧ c - 11 / (p:ℝ) ≤ ((good u z).card:ℝ) / (p:ℝ) := by
  obtain ⟨A,hc',ha⟩ := anchors hrs hn
  refine ⟨boxBound ha hp (by omega), ?_⟩
  have hs := (fullSavings (z := z) hu hk he hp A ha hc').trans (countGood hu)
  have hpos : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [le_div_iff₀ hpos,sub_mul,div_mul_cancel₀ _ hpos.ne']
  linarith only [hs, congrArg (fun t => t * (p:ℝ)) hc]

lemma positiveGood {n : ℕ} {c : ℝ} (h : n = 0)
    (hp : 40^3 ≤ p) (hc : 1/200 ≤ c)
    (hbound : c - 11/(p:ℝ) ≤ (n:ℝ)/(p:ℝ)) : False := by
  have hp' : (64000:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  rw [h,Nat.cast_zero,zero_div] at hbound
  have he := (div_lt_iff₀ (show (0:ℝ) < p by linarith)).mpr
    (show (11:ℝ) < 1/200 * p by linarith)
  linarith


end RankThree
end

open RankThree

theorem Conjectures.LonelyRunner.ThreeSupportRelationRanks : (by
  classical
  exact ∀ (p : ℕ), p.Prime → ∀ (hp : 400 < p),
    letI : NeZero p := ⟨by omega⟩
    ∀ (u : Fin 11 → ZMod p) (z : Fin 11 → ℝ), (∀ i, u i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let good : Finset (ZMod p) := Finset.univ.filter (fun l =>
      ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
    let relation : ℕ → (Fin 11 → ℤ) → Prop := fun H h =>
      (∀ j, (h j).natAbs ≤ H) ∧
      (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
      (∑ j, (h j : ZMod p) * u j) = 0
    let short : ℕ → ℕ → Prop := fun H s =>
      ∃ h : Fin s → Fin 11 → ℤ,
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, relation H (h i)
    let g : ℝ := (good.card : ℝ) / (p : ℝ)
    (good.card = 0 →
      ∃ h : Fin 9 → Fin 11 → ℤ,
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, relation (if i.val < 8 then 39 else 49) (h i)) ∧
    (¬ short 39 8 → 40 ^ 3 ≤ p ∧ 1 / 100 - 11 / (p : ℝ) ≤ g) ∧
    (¬ short 49 9 → 50 ^ 3 ≤ p ∧ 1 / 200 - 11 / (p : ℝ) ≤ g)) := by
  classical
  intro p hp hp'
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨by omega⟩
  intro u z hu
  have h₁ := density (z := z) (H := 39) (K := 4) (r := 3) (s := 8) hu
    (by decide) (by decide) (by omega) (by decide) (by decide) (1/100)
    (by norm_num [total, rate, sum_range_succ, Nat.choose])
  have h₂ := density (z := z) (H := 49) (K := 5) (r := 2) (s := 9) hu
    (by decide) (by decide) (by omega) (by decide) (by decide) (1/200)
    (by norm_num [total, rate, sum_range_succ, Nat.choose])
  refine ⟨?_,h₁,h₂⟩
  intro hz
  change (good u z).card = 0 at hz
  apply mixed u
  · by_contra h
    exact positiveGood hz (h₁ h).1 (by norm_num : (1:ℝ)/200 ≤ 1/100) (h₁ h).2
  · by_contra h
    exact positiveGood hz (le_trans (by decide : 40^3 ≤ (49+1:ℕ)^3) (h₂ h).1) le_rfl (h₂ h).2
