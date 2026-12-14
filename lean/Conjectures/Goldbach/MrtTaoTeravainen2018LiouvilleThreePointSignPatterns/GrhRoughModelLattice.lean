import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelDensity

/-!
# Lattice Point Counting Modulo `L` on Box and Gowers Cube Domains

Defines `boxDomain H` and `gowersDomain H` in `Fin 4 → ℤ` and bounds the discrepancy
between exact congruence counts and `|E| * (#R / L^4)` on both domains.
-/

namespace MrtTt2018

open Finset Real

noncomputable section

/-- Box lattice domain `[1, H]^4 ⊂ (Fin 4 → ℤ)`. -/
def boxDomain (H : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (1 : ℤ) H

/-- Interval Gowers cube domain `Ω_H ⊂ (Fin 4 → ℤ)`. -/
def gowersDomain (H : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun i : Fin 4 =>
    if i = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H).filter
    (fun v => ∀ ω : Fin 3 → Bool, 1 ≤ linForm ω v ∧ linForm ω v ≤ H)

lemma card_boxDomain (H : ℕ) : (boxDomain H).card = H ^ 4 := by
  unfold boxDomain; rw [Fintype.card_piFinset]; simp [Int.card_Icc]

lemma card_gowersDomain_le (H : ℕ) (hH : 1 ≤ H) :
    ((gowersDomain H).card : ℝ) ≤ 27 * (H : ℝ) ^ 4 := by
  have h1 : (gowersDomain H).card ≤
      (Fintype.piFinset fun i : Fin 4 =>
        if i = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H).card :=
    Finset.card_filter_le _ _
  rw [Fintype.card_piFinset, Fin.prod_univ_four] at h1
  have h0 : (if (0 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H).card = H := by
    simp [Int.card_Icc]
  have h1' : (if (1 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
    rw [if_neg (by decide)]; rw [Int.card_Icc]; omega
  have h2' : (if (2 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
    rw [if_neg (by decide)]; rw [Int.card_Icc]; omega
  have h3' : (if (3 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
    rw [if_neg (by decide)]; rw [Int.card_Icc]; omega
  rw [h0, h1', h2', h3'] at h1
  have hcast : ((gowersDomain H).card : ℝ) ≤ (H : ℝ) * (2 * (H : ℝ) + 1) ^ 3 := by
    have : (gowersDomain H).card ≤ H * (2 * H + 1) ^ 3 := by
      calc (gowersDomain H).card ≤ H * (2 * H + 1) * (2 * H + 1) * (2 * H + 1) := h1
        _ = H * (2 * H + 1) ^ 3 := by ring
    exact_mod_cast this
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h23 : (2 * (H : ℝ) + 1) ^ 3 ≤ (3 * (H : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  nlinarith [mul_le_mul_of_nonneg_left h23 (by positivity : (0 : ℝ) ≤ (H : ℝ))]

/-- Every `L`-cube `∏_i [a_i L, (a_i + 1) L - 1]` contains exactly `#R` solutions of any `L`-periodic set `R`. -/
lemma card_cube_congr {L : ℕ} [NeZero L] (a : Fin 4 → ℤ)
    (R : Finset (Fin 4 → ZMod L)) :
    ((Fintype.piFinset fun i : Fin 4 =>
        Finset.Ico (a i * (L : ℤ)) ((a i + 1) * (L : ℤ))).filter
      (fun v => (fun i => (v i : ZMod L)) ∈ R)).card = R.card := by
  symm
  refine Finset.card_bij (fun r _ i => a i * (L : ℤ) + ((r i).val : ℤ)) ?_ ?_ ?_
  · intro r hr
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr ?_, ?_⟩
    · have hlt : (r i).val < L := ZMod.val_lt (r i)
      constructor <;> nlinarith
    · convert hr using 1; funext i; simp
  · intro r₁ _ r₂ _ heq
    funext i
    have hi : a i * (L : ℤ) + ((r₁ i).val : ℤ) = a i * (L : ℤ) + ((r₂ i).val : ℤ) := congrFun heq i
    exact ZMod.val_injective L (by omega)
  · intro v hv
    rcases mem_filter.mp hv with ⟨hvC, hvR⟩
    refine ⟨fun i => (v i : ZMod L), hvR, ?_⟩
    funext i
    have hmem := mem_Ico.mp (Fintype.mem_piFinset.mp hvC i)
    have hnn : 0 ≤ v i - a i * (L : ℤ) := by linarith
    have hltZ : v i - a i * (L : ℤ) < (L : ℤ) := by linarith
    have hlt : (v i - a i * (L : ℤ)).toNat < L := by
      exact_mod_cast (by rwa [Int.toNat_of_nonneg hnn] : ((v i - a i * (L : ℤ)).toNat : ℤ) < (L : ℤ))
    have hcast : ((v i : ZMod L).val : ℤ) = v i - a i * (L : ℤ) := by
      have h1 : (v i : ZMod L) = (((v i - a i * (L : ℤ)).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; simp
      rw [h1, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hnn]
    linarith

/-- Box lattice counting modulo `L`: `|#(boxDomain H ∩ R) - H^4 * (#R / L^4)| ≤ 4 * L * H^3`. -/
lemma boxDomain_congr_card_sub_le {H L : ℕ} [NeZero L] (hH : 1 ≤ H)
    (R : Finset (Fin 4 → ZMod L)) :
    |(((boxDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) -
      ((boxDomain H).card : ℝ) * ((R.card : ℝ) / ((L : ℝ) ^ 4))| ≤
      4 * (L : ℝ) * (H : ℝ) ^ 3 := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  let q := H / L
  have hqL : q * L ≤ H := Nat.div_mul_le_self H L
  have hrem : H - q * L < L := by
    have hdm := Nat.div_add_mod H L
    have hlt := Nat.mod_lt H (by omega : 0 < L)
    dsimp only [q]; rw [mul_comm] at hdm; omega
  let inner : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Ico (1 : ℤ) (1 + (q * L : ℕ))
  have hsub : inner ⊆ boxDomain H := by
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have hi := mem_Ico.mp (Fintype.mem_piFinset.mp hv i)
    omega
  let shiftR : Finset (Fin 4 → ZMod L) := R.image (fun r i => r i - 1)
  have hshift_card : shiftR.card = R.card :=
    Finset.card_image_of_injective R fun r₁ r₂ heq => by
      funext i; exact sub_left_inj.mp (congrFun heq i)
  let cubes : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0 : ℤ) q
  let cubeAt : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ) := fun a =>
    Fintype.piFinset fun i : Fin 4 => Finset.Ico (1 + a i * (L : ℤ)) (1 + (a i + 1) * (L : ℤ))
  have hpart : inner = cubes.biUnion cubeAt := by
    ext v; simp only [inner, cubes, cubeAt, mem_biUnion, Fintype.mem_piFinset, mem_Ico]
    constructor
    · intro hv
      refine ⟨fun i => (v i - 1) / (L : ℤ), fun i => ?_, fun i => ?_⟩
      · have hi := hv i
        refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_⟩
        refine (Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < L)).mpr ?_
        have hcast : ((q * L : ℕ) : ℤ) = (q : ℤ) * (L : ℤ) := by push_cast; rfl
        linarith
      · have hdm := Int.mul_ediv_add_emod (v i - 1) (L : ℤ)
        have hlt := Int.emod_lt_of_pos (v i - 1) (by omega : (0 : ℤ) < L)
        have hge := Int.emod_nonneg (v i - 1) (by omega : (L : ℤ) ≠ 0)
        constructor <;> nlinarith
    · rintro ⟨a, ha, hv⟩ i
      have hai := ha i; have hvi := hv i
      have hcast : ((q * L : ℕ) : ℤ) = (q : ℤ) * (L : ℤ) := by push_cast; rfl
      have hle : a i + 1 ≤ (q : ℤ) := by omega
      constructor <;> nlinarith
  have hdisj : Set.PairwiseDisjoint (cubes : Set (Fin 4 → ℤ)) cubeAt := by
    intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
    funext i
    have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hv1 i)
    have h2 := mem_Ico.mp (Fintype.mem_piFinset.mp hv2 i)
    nlinarith
  have hcube_sol : ∀ a : Fin 4 → ℤ,
      ((cubeAt a).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card = R.card := by
    intro a
    rw [← hshift_card, ← card_cube_congr a shiftR]
    refine Finset.card_bij (fun v _ i => v i - 1) ?_ ?_ ?_
    · intro v hv
      rcases mem_filter.mp hv with ⟨hvc, hvr⟩
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr ?_, ?_⟩
      · have hi := mem_Ico.mp (Fintype.mem_piFinset.mp hvc i); constructor <;> linarith
      · refine mem_image.mpr ⟨fun i => (v i : ZMod L), hvr, ?_⟩
        funext i; simp
    · intro v₁ _ v₂ _ heq
      funext i; have : v₁ i - 1 = v₂ i - 1 := congrFun heq i; omega
    · intro u hu
      rcases mem_filter.mp hu with ⟨huc, hur⟩
      rcases mem_image.mp hur with ⟨r, hr, hru⟩
      refine ⟨fun i => u i + 1, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr ?_, ?_⟩, ?_⟩
      · have hi := mem_Ico.mp (Fintype.mem_piFinset.mp huc i); constructor <;> linarith
      · convert hr using 1; funext i
        have : r i - 1 = (u i : ZMod L) := congrFun hru i
        push_cast; rw [← this]; ring
      · funext i; ring
  have hinner_sol : ((inner).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card = q ^ 4 * R.card := by
    rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
    · simp only [hcube_sol, Finset.sum_const, cubes, Fintype.card_piFinset, Int.card_Ico,
        sub_zero, Int.toNat_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro a₁ ha₁ a₂ ha₂ hne
      exact (hdisj ha₁ ha₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hinner_card : inner.card = (q * L) ^ 4 := by
    unfold inner; rw [Fintype.card_piFinset]
    simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hRle : (R.card : ℝ) / ((L : ℝ) ^ 4) ≤ 1 := by
    have h1 : R.card ≤ L ^ 4 := (Finset.card_le_univ R).trans (by simp)
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast h1)
  have hRnn : 0 ≤ (R.card : ℝ) / ((L : ℝ) ^ 4) := by positivity
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hlo : (q * L : ℝ) ^ 4 * ((R.card : ℝ) / ((L : ℝ) ^ 4)) ≤
      (((boxDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) := by
    have h1 := Finset.card_le_card
      (Finset.filter_subset_filter (fun v : Fin 4 → ℤ => (fun i => (v i : ZMod L)) ∈ R) hsub)
    rw [hinner_sol] at h1
    have h2 : ((q ^ 4 * R.card : ℕ) : ℝ) ≤
        (((boxDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) := by
      exact_mod_cast h1
    refine le_trans (le_of_eq ?_) h2; push_cast; field_simp [hLne]
  have hhi : (((boxDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) ≤
      (q * L : ℝ) ^ 4 * ((R.card : ℝ) / ((L : ℝ) ^ 4)) + ((H : ℝ) ^ 4 - (q * L : ℝ) ^ 4) := by
    have hsplit : (boxDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R) ⊆
        inner.filter (fun v => (fun i => (v i : ZMod L)) ∈ R) ∪ (boxDomain H \ inner) := by
      intro v hv
      by_cases hi : v ∈ inner
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, (mem_filter.mp hv).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hv).1, hi⟩)
    have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    rw [hinner_sol, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_boxDomain, hinner_card] at hc
    have hpow_le : (q * L) ^ 4 ≤ H ^ 4 := Nat.pow_le_pow_left hqL 4
    have hcast : (((boxDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) ≤
        ((q ^ 4 * R.card : ℕ) : ℝ) + ((H ^ 4 : ℕ) : ℝ) - (((q * L) ^ 4 : ℕ) : ℝ) := by
      have : ((q ^ 4 * R.card + (H ^ 4 - (q * L) ^ 4) : ℕ) : ℝ) =
          ((q ^ 4 * R.card : ℕ) : ℝ) + ((H ^ 4 : ℕ) : ℝ) - (((q * L) ^ 4 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hpow_le]; ring
      rw [← this]; exact_mod_cast hc
    have heq : (q * L : ℝ) ^ 4 * ((R.card : ℝ) / ((L : ℝ) ^ 4)) = ((q ^ 4 * R.card : ℕ) : ℝ) := by
      push_cast; field_simp [hLne]
    rw [heq]; push_cast at hcast ⊢; linarith
  have hdiff_pow : (H : ℝ) ^ 4 - (q * L : ℝ) ^ 4 ≤ 4 * (L : ℝ) * (H : ℝ) ^ 3 := by
    have hqL_R : (q * L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hqL
    have hgap : (H : ℝ) - (q * L : ℝ) ≤ (L : ℝ) := by
      have : H ≤ q * L + L := by omega
      have : (H : ℝ) ≤ (q * L : ℝ) + (L : ℝ) := by exact_mod_cast this
      linarith
    have hfac : (H : ℝ) ^ 4 - (q * L : ℝ) ^ 4 =
        ((H : ℝ) - (q * L : ℝ)) *
          ((H : ℝ) ^ 3 + (H : ℝ) ^ 2 * (q * L : ℝ) + (H : ℝ) * (q * L : ℝ) ^ 2 + (q * L : ℝ) ^ 3) := by
      ring
    have hnn : 0 ≤ (q * L : ℝ) := by positivity
    have hHnn : 0 ≤ (H : ℝ) := by positivity
    have h1 : (H : ℝ) ^ 2 * (q * L : ℝ) ≤ (H : ℝ) ^ 3 := by nlinarith
    have h2 : (H : ℝ) * (q * L : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := by
      have hsq : (q * L : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ hnn hqL_R 2
      nlinarith
    have h3 : (q * L : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 := pow_le_pow_left₀ hnn hqL_R 3
    rw [hfac]
    calc _ ≤ (L : ℝ) * (4 * (H : ℝ) ^ 3) := mul_le_mul hgap (by linarith) (by positivity) (by positivity)
      _ = 4 * (L : ℝ) * (H : ℝ) ^ 3 := by ring
  rw [card_boxDomain, Nat.cast_pow, abs_le]
  have hnn_gap : 0 ≤ (H : ℝ) ^ 4 - (q * L : ℝ) ^ 4 := by
    have : (q * L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hqL
    linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ q * L) this 4]
  constructor <;> nlinarith

/-- Gowers interval-domain lattice counting modulo `L`:
`|#(gowersDomain H ∩ R) - #(gowersDomain H) * (#R / L^4)| ≤ 30000 * L * H^3` for `1 ≤ L ≤ H`. -/
lemma gowersDomain_congr_card_sub_le {H L : ℕ} [NeZero L] (hH : 1 ≤ H) (hLH : L ≤ H)
    (R : Finset (Fin 4 → ZMod L)) :
    |(((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) -
      ((gowersDomain H).card : ℝ) * ((R.card : ℝ) / ((L : ℝ) ^ 4))| ≤
      30000 * (L : ℝ) * (H : ℝ) ^ 3 := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  let B : ℤ := (H : ℤ) / (L : ℤ) + 2
  let allA : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-B) B
  let cubeAt : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ) := fun a =>
    Fintype.piFinset fun i : Fin 4 => Finset.Ico (a i * (L : ℤ)) ((a i + 1) * (L : ℤ))
  have hdisj : Set.PairwiseDisjoint (allA : Set (Fin 4 → ℤ)) cubeAt := by
    intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
    funext i
    have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hv1 i)
    have h2 := mem_Ico.mp (Fintype.mem_piFinset.mp hv2 i)
    nlinarith
  have hcover : gowersDomain H ⊆ allA.biUnion cubeAt := by
    intro v hv
    have hvbox := Fintype.mem_piFinset.mp (mem_filter.mp hv).1
    have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast (by omega : 0 < L)
    refine mem_biUnion.mpr ⟨fun i => v i / (L : ℤ), Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_,
      Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr ?_⟩
    · have hi := hvbox i
      have hbound : -(H : ℤ) ≤ v i ∧ v i ≤ (H : ℤ) := by
        split_ifs at hi
        · rcases mem_Icc.mp hi with ⟨a, b⟩; omega
        · exact mem_Icc.mp hi
      have hdiv_le : v i / (L : ℤ) ≤ (H : ℤ) / (L : ℤ) := Int.ediv_le_ediv hLpos hbound.2
      have hdiv_ge : -B ≤ v i / (L : ℤ) := by
        have hdm := Int.mul_ediv_add_emod (v i) (L : ℤ)
        have hlt := Int.emod_lt_of_pos (v i) hLpos
        have hdmH := Int.mul_ediv_add_emod (H : ℤ) (L : ℤ)
        have hltH := Int.emod_lt_of_pos (H : ℤ) hLpos
        have hgeH := Int.emod_nonneg (H : ℤ) hLpos.ne'
        dsimp only [B]; nlinarith
      exact ⟨hdiv_ge, by dsimp only [B]; omega⟩
    · have hdm := Int.mul_ediv_add_emod (v i) (L : ℤ)
      have hlt := Int.emod_lt_of_pos (v i) hLpos
      have hge := Int.emod_nonneg (v i) hLpos.ne'
      constructor <;> nlinarith
  let Cin := allA.filter (fun a => cubeAt a ⊆ gowersDomain H)
  let Cout := allA.filter (fun a => (cubeAt a ∩ gowersDomain H).Nonempty)
  have hCin_sub : Cin.biUnion cubeAt ⊆ gowersDomain H := by
    intro v hv; rcases mem_biUnion.mp hv with ⟨a, ha, hva⟩
    exact (mem_filter.mp ha).2 hva
  have hCout_sup : gowersDomain H ⊆ Cout.biUnion cubeAt := by
    intro v hv
    rcases mem_biUnion.mp (hcover hv) with ⟨a, ha, hva⟩
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, ⟨v, mem_inter.mpr ⟨hva, hv⟩⟩⟩, hva⟩
  have hcard_cube : ∀ a : Fin 4 → ℤ, (cubeAt a).card = L ^ 4 := by
    intro a; dsimp only [cubeAt]; rw [Fintype.card_piFinset]
    have h1 : ∀ i : Fin 4, (Finset.Ico (a i * (L : ℤ)) ((a i + 1) * (L : ℤ))).card = L := by
      intro i; rw [Int.card_Ico]; have : (a i + 1) * (L : ℤ) - a i * (L : ℤ) = (L : ℤ) := by ring
      rw [this]; exact Int.toNat_natCast L
    simp [h1]
  have hbiUnion_sol : ∀ S : Finset (Fin 4 → ℤ), S ⊆ allA →
      ((S.biUnion cubeAt).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card = S.card * R.card := by
    intro S hS
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · simp only [cubeAt, card_cube_congr, Finset.sum_const, smul_eq_mul]
    · intro a₁ ha₁ a₂ ha₂ hne
      exact (hdisj (hS ha₁) (hS ha₂) hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hbiUnion_card : ∀ S : Finset (Fin 4 → ℤ), S ⊆ allA →
      (S.biUnion cubeAt).card = S.card * L ^ 4 := by
    intro S hS
    rw [Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne => hdisj (hS ha₁) (hS ha₂) hne)]
    simp [hcard_cube]
  have hsol_lo : Cin.card * R.card ≤ ((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card := by
    rw [← hbiUnion_sol Cin (Finset.filter_subset _ _)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hCin_sub)
  have hsol_hi : ((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card ≤ Cout.card * R.card := by
    rw [← hbiUnion_sol Cout (Finset.filter_subset _ _)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hCout_sup)
  have hdom_lo : Cin.card * L ^ 4 ≤ (gowersDomain H).card := by
    rw [← hbiUnion_card Cin (Finset.filter_subset _ _)]; exact Finset.card_le_card hCin_sub
  have hdom_hi : (gowersDomain H).card ≤ Cout.card * L ^ 4 := by
    rw [← hbiUnion_card Cout (Finset.filter_subset _ _)]; exact Finset.card_le_card hCout_sup
  let bdyPts : Finset (Fin 4 → ℤ) :=
    (Finset.univ : Finset (Fin 3 → Bool)).biUnion fun ω =>
      (Finset.Icc (1 - 4 * (L : ℤ)) (1 + 4 * (L : ℤ)) ∪
       Finset.Icc ((H : ℤ) - 4 * (L : ℤ)) ((H : ℤ) + 4 * (L : ℤ))).biUnion fun t =>
        (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(H : ℤ) - L) ((H : ℤ) + L)).image
          (fun u i => match i with
            | ⟨0, _⟩ => t - cubeOffsetZ (u 0) (u 1) (u 2) ω
            | ⟨1, _⟩ => u 0
            | ⟨2, _⟩ => u 1
            | ⟨3, _⟩ => u 2)
  have hbdy_sub : (Cout \ Cin).biUnion cubeAt ⊆ bdyPts := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨a, ha, hva⟩
    rcases mem_sdiff.mp ha with ⟨haOut, haNotIn⟩
    obtain ⟨v₁, hv₁⟩ := (mem_filter.mp haOut).2
    rcases mem_inter.mp hv₁ with ⟨hv₁c, hv₁d⟩
    have hnotSub : ¬ cubeAt a ⊆ gowersDomain H := fun hsub => haNotIn (mem_filter.mpr ⟨(mem_filter.mp haOut).1, hsub⟩)
    obtain ⟨v₂, hv₂c, hv₂not⟩ := Finset.not_subset.mp hnotSub
    have hclose : ∀ x y, x ∈ cubeAt a → y ∈ cubeAt a → ∀ i : Fin 4, |x i - y i| ≤ (L : ℤ) := by
      intro x y hx hy i
      have hx' := mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
      have hy' := mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
      rw [abs_le]; constructor <;> nlinarith
    have hlin_close : ∀ x y, x ∈ cubeAt a → y ∈ cubeAt a → ∀ ω, |linForm ω x - linForm ω y| ≤ 4 * (L : ℤ) := by
      intro x y hx hy ω
      have h0 := hclose x y hx hy 0; have h1 := hclose x y hx hy 1
      have h2 := hclose x y hx hy 2; have h3 := hclose x y hx hy 3
      dsimp only [linForm, cubeOffsetZ]
      rw [abs_le] at h0 h1 h2 h3 ⊢
      split_ifs <;> constructor <;> linarith
    have hex_ω : ∃ ω : Fin 3 → Bool, ¬ (1 ≤ linForm ω v₂ ∧ linForm ω v₂ ≤ H) := by
      by_contra hall; push Not at hall
      have hv₂in : v₂ ∈ gowersDomain H := by
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun ω => ?_⟩
        · have h00 : 1 ≤ linForm (fun _ => false) v₂ ∧ linForm (fun _ => false) v₂ ≤ H :=
            ⟨by have := hall (fun _ => false); omega, by have := hall (fun _ => false); omega⟩
          have hv20 : 1 ≤ v₂ 0 ∧ v₂ 0 ≤ H := by simpa [linForm, cubeOffsetZ] using h00
          fin_cases i
          · simp [mem_Icc, hv20]
          · have h1 := hall (fun j => j = 0)
            have heq1 : linForm (fun j => j = 0) v₂ = v₂ 0 + v₂ 1 := by simp [linForm, cubeOffsetZ]
            rw [heq1] at h1
            change v₂ 1 ∈ (if (1 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H)
            rw [if_neg (by decide), mem_Icc]; omega
          · have h2 := hall (fun j => j = 1)
            have heq2 : linForm (fun j => j = 1) v₂ = v₂ 0 + v₂ 2 := by simp [linForm, cubeOffsetZ]
            rw [heq2] at h2
            change v₂ 2 ∈ (if (2 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H)
            rw [if_neg (by decide), mem_Icc]; omega
          · have h3 := hall (fun j => j = 2)
            have heq3 : linForm (fun j => j = 2) v₂ = v₂ 0 + v₂ 3 := by simp [linForm, cubeOffsetZ]
            rw [heq3] at h3
            change v₂ 3 ∈ (if (3 : Fin 4) = 0 then Finset.Icc (1 : ℤ) H else Finset.Icc (-(H : ℤ)) H)
            rw [if_neg (by decide), mem_Icc]; omega
        · have := hall ω; exact ⟨by omega, by omega⟩
      exact hv₂not hv₂in
    obtain ⟨ω, hωbad⟩ := hex_ω
    have hωgood := (mem_filter.mp hv₁d).2 ω
    have hc1 := hlin_close v v₁ hva hv₁c ω
    have hc2 := hlin_close v v₂ hva hv₂c ω
    rw [abs_le] at hc1 hc2
    have htmem : linForm ω v ∈ Finset.Icc (1 - 4 * (L : ℤ)) (1 + 4 * (L : ℤ)) ∪
        Finset.Icc ((H : ℤ) - 4 * (L : ℤ)) ((H : ℤ) + 4 * (L : ℤ)) := by
      simp only [mem_union, mem_Icc]; omega
    have hu : (fun j : Fin 3 => v ⟨j.val + 1, by omega⟩) ∈
        Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(H : ℤ) - L) ((H : ℤ) + L) := by
      refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr ?_
      have hbox := Fintype.mem_piFinset.mp (mem_filter.mp hv₁d).1 ⟨j.val + 1, by omega⟩
      have hne0 : (⟨j.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hne0, ↓reduceIte, mem_Icc] at hbox
      have hcl := hclose v v₁ hva hv₁c ⟨j.val + 1, by omega⟩
      rw [abs_le] at hcl; constructor <;> linarith
    refine mem_biUnion.mpr ⟨ω, mem_univ _, mem_biUnion.mpr ⟨linForm ω v, htmem, mem_image.mpr ⟨_, hu, ?_⟩⟩⟩
    funext i; fin_cases i
    · change v 0 + cubeOffsetZ (v 1) (v 2) (v 3) ω - cubeOffsetZ (v 1) (v 2) (v 3) ω = v 0; ring
    · rfl
    · rfl
    · rfl
  have hbdy_card : (bdyPts.card : ℝ) ≤ 30000 * (L : ℝ) * (H : ℝ) ^ 3 := by
    have h1 : bdyPts.card ≤ 8 * ((8 * L + 1) + (8 * L + 1)) * (2 * (H + L) + 1) ^ 3 := by
      calc bdyPts.card
          ≤ ∑ ω : Fin 3 → Bool,
              ((Finset.Icc (1 - 4 * (L : ℤ)) (1 + 4 * (L : ℤ)) ∪
                Finset.Icc ((H : ℤ) - 4 * (L : ℤ)) ((H : ℤ) + 4 * (L : ℤ))).biUnion fun t =>
                  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(H : ℤ) - L) ((H : ℤ) + L)).image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ω : Fin 3 → Bool, ((8 * L + 1) + (8 * L + 1)) * (2 * (H + L) + 1) ^ 3 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            calc _ ≤ ∑ _t ∈ (Finset.Icc (1 - 4 * (L : ℤ)) (1 + 4 * (L : ℤ)) ∪
                    Finset.Icc ((H : ℤ) - 4 * (L : ℤ)) ((H : ℤ) + 4 * (L : ℤ))),
                    ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(H : ℤ) - L) ((H : ℤ) + L)).image _).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _t ∈ (Finset.Icc (1 - 4 * (L : ℤ)) (1 + 4 * (L : ℤ)) ∪
                    Finset.Icc ((H : ℤ) - 4 * (L : ℤ)) ((H : ℤ) + 4 * (L : ℤ))),
                    (2 * (H + L) + 1) ^ 3 := by
                  refine Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (le_of_eq ?_)
                  rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const,
                    Finset.card_univ, Fintype.card_fin]
                  congr 1; omega
              _ = _ * (2 * (H + L) + 1) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ((8 * L + 1) + (8 * L + 1)) * (2 * (H + L) + 1) ^ 3 := by
                  refine Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans ?_)
                  simp only [Int.card_Icc]; omega
        _ = 8 * ((8 * L + 1) + (8 * L + 1)) * (2 * (H + L) + 1) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 3 → Bool) = 8 by decide,
              smul_eq_mul, mul_assoc]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hLH_R : (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hLH
    have hcast : (bdyPts.card : ℝ) ≤ 8 * ((8 * (L : ℝ) + 1) + (8 * (L : ℝ) + 1)) *
        (2 * ((H : ℝ) + (L : ℝ)) + 1) ^ 3 := by exact_mod_cast h1
    have hA : 8 * ((8 * (L : ℝ) + 1) + (8 * (L : ℝ) + 1)) ≤ 144 * (L : ℝ) := by linarith
    have hB : (2 * ((H : ℝ) + (L : ℝ)) + 1) ^ 3 ≤ (5 * (H : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hC : (144 * (L : ℝ)) * (5 * (H : ℝ)) ^ 3 = 18000 * (L : ℝ) * (H : ℝ) ^ 3 := by ring
    nlinarith [mul_le_mul hA hB (by positivity) (by positivity)]
  have hCin_le_Cout : Cin ⊆ Cout := by
    intro a ha
    have hne : (cubeAt a).Nonempty := Finset.card_pos.mp (by rw [hcard_cube]; positivity)
    obtain ⟨v, hv⟩ := hne
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, ⟨v, mem_inter.mpr ⟨hv, (mem_filter.mp ha).2 hv⟩⟩⟩
  have hdiff_cubes : ((Cout.card - Cin.card : ℕ) : ℝ) * ((L : ℝ) ^ 4) ≤ 30000 * (L : ℝ) * (H : ℝ) ^ 3 := by
    have h1 : (Cout \ Cin).card * L ^ 4 ≤ bdyPts.card := by
      rw [← hbiUnion_card (Cout \ Cin) (Finset.sdiff_subset.trans (Finset.filter_subset _ _))]
      exact Finset.card_le_card hbdy_sub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCin_le_Cout] at h1
    exact (by exact_mod_cast h1 : ((Cout.card - Cin.card : ℕ) : ℝ) * ((L : ℝ) ^ 4) ≤ (bdyPts.card : ℝ)).trans hbdy_card
  have hRle : (R.card : ℝ) / ((L : ℝ) ^ 4) ≤ 1 := by
    have h1 : R.card ≤ L ^ 4 := (Finset.card_le_univ R).trans (by simp)
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast h1)
  have hRnn : 0 ≤ (R.card : ℝ) / ((L : ℝ) ^ 4) := by positivity
  have hLne : (L : ℝ) ^ 4 ≠ 0 := by positivity
  have hCin_le : Cin.card ≤ Cout.card := Finset.card_le_card hCin_le_Cout
  have hsubR : ((Cout.card : ℝ) - (Cin.card : ℝ)) * ((L : ℝ) ^ 4) ≤ 30000 * (L : ℝ) * (H : ℝ) ^ 3 := by
    rwa [← Nat.cast_sub hCin_le]
  have hsol_lo' : (Cin.card : ℝ) * ((L : ℝ) ^ 4) * ((R.card : ℝ) / ((L : ℝ) ^ 4)) ≤
      (((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) := by
    have h1 : ((Cin.card * R.card : ℕ) : ℝ) ≤
        (((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) := by
      exact_mod_cast hsol_lo
    refine le_trans (le_of_eq ?_) h1; push_cast; field_simp [hLne]
  have hsol_hi' : (((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) ≤
      (Cout.card : ℝ) * ((L : ℝ) ^ 4) * ((R.card : ℝ) / ((L : ℝ) ^ 4)) := by
    have h1 : (((gowersDomain H).filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) ≤
        ((Cout.card * R.card : ℕ) : ℝ) := by
      exact_mod_cast hsol_hi
    refine h1.trans (le_of_eq ?_); push_cast; field_simp [hLne]
  have hdom_lo' : (Cin.card : ℝ) * ((L : ℝ) ^ 4) ≤ ((gowersDomain H).card : ℝ) := by exact_mod_cast hdom_lo
  have hdom_hi' : ((gowersDomain H).card : ℝ) ≤ (Cout.card : ℝ) * ((L : ℝ) ^ 4) := by exact_mod_cast hdom_hi
  rw [abs_le]
  constructor <;> nlinarith

end

end MrtTt2018
