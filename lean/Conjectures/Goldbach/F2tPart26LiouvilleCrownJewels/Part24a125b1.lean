import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17bDoubleFrobeniusLocalPhase
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17cDoubleFrobeniusGlobalBridge
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17fGlobalPhaseClosure

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part24a1CubicAnnihilation + Part25b1BooleanANFAndDiff) for the Goldbach proof bundle.

section Merged_Part24a1CubicAnnihilation

namespace Char2Chowla.Part24a1

open Polynomial Finset
open scoped Classical

noncomputable def frobNormMap (δ : (ZMod 2)[X] × (ZMod 2)[X]) : (ZMod 2)[X] :=
  δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2

noncomputable def splitPair (F : (ZMod 2)[X]) : (ZMod 2)[X] × (ZMod 2)[X] :=
  (Char2Chowla.Part5.split0 F, Char2Chowla.Part5.split1 F)

theorem frobNormMap_zero : frobNormMap 0 = 0 := by
  simp [frobNormMap]

theorem frobNormMap_add (δ₁ δ₂ : (ZMod 2)[X] × (ZMod 2)[X]) :
    frobNormMap (δ₁ + δ₂) = frobNormMap δ₁ + frobNormMap δ₂ := by
  simp only [frobNormMap, Prod.fst_add, Prod.snd_add, CharTwo.add_sq]
  ring

theorem frobNormMap_sub (δ₁ δ₂ : (ZMod 2)[X] × (ZMod 2)[X]) :
    frobNormMap (δ₁ - δ₂) = frobNormMap δ₁ + frobNormMap δ₂ := by
  have hsub : δ₁ - δ₂ = δ₁ + δ₂ := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Char2Chowla.Part17c.char2_sub_eq_add]
  rw [hsub, frobNormMap_add]

theorem frobNormMap_splitPair (F : (ZMod 2)[X]) : frobNormMap (splitPair F) = F :=
  (Char2Chowla.Part5.frobenius_split_exists F).symm

theorem splitPair_frobNormMap (δ : (ZMod 2)[X] × (ZMod 2)[X]) :
    splitPair (frobNormMap δ) = δ := by
  have h : (Char2Chowla.Part5.split0 (frobNormMap δ)) ^ 2 +
      Polynomial.X * (Char2Chowla.Part5.split1 (frobNormMap δ)) ^ 2 =
      δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2 :=
    (Char2Chowla.Part5.frobenius_split_exists (frobNormMap δ)).symm
  obtain ⟨h1, h2⟩ := Char2Chowla.Part5.frobenius_split_unique (F := frobNormMap δ) h
  exact Prod.ext h1 h2

theorem frobNormMap_injective : Function.Injective frobNormMap := by
  intro δ₁ δ₂ h
  have := congrArg splitPair h
  rwa [splitPair_frobNormMap, splitPair_frobNormMap] at this

theorem splitPair_injective : Function.Injective splitPair := by
  intro F G h
  have := congrArg frobNormMap h
  rwa [frobNormMap_splitPair, frobNormMap_splitPair] at this

theorem splitPair_add (F G : (ZMod 2)[X]) : splitPair (F + G) = splitPair F + splitPair G := by
  apply frobNormMap_injective
  rw [frobNormMap_add, frobNormMap_splitPair, frobNormMap_splitPair, frobNormMap_splitPair]

noncomputable def subBox (α β : ℕ) (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) :
    Finset ((ZMod 2)[X] × (ZMod 2)[X]) :=
  (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β)).image
    (fun p => (x₀.1 + p.1.1, x₀.2 + p.2.1))

theorem mem_subBox_iff {α β : ℕ} {x₀ x : (ZMod 2)[X] × (ZMod 2)[X]} :
    x ∈ subBox α β x₀ ↔
      x.1 + x₀.1 ∈ Polynomial.degreeLT (ZMod 2) α ∧
      x.2 + x₀.2 ∈ Polynomial.degreeLT (ZMod 2) β := by
  unfold subBox
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 : x.1 = x₀.1 + a.1 := (congrArg Prod.fst hab).symm
    have h2 : x.2 = x₀.2 + b.1 := (congrArg Prod.snd hab).symm
    have ha : x.1 + x₀.1 = a.1 := by
      rw [h1]; calc x₀.1 + a.1 + x₀.1 = a.1 + (x₀.1 + x₀.1) := by ring
        _ = a.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have hb : x.2 + x₀.2 = b.1 := by
      rw [h2]; calc x₀.2 + b.1 + x₀.2 = b.1 + (x₀.2 + x₀.2) := by ring
        _ = b.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    exact ⟨ha ▸ a.2, hb ▸ b.2⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨x.1 + x₀.1, ha⟩, ⟨x.2 + x₀.2, hb⟩, Prod.ext ?_ ?_⟩
    · calc x₀.1 + (x.1 + x₀.1) = x.1 + (x₀.1 + x₀.1) := by ring
        _ = x.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    · calc x₀.2 + (x.2 + x₀.2) = x.2 + (x₀.2 + x₀.2) := by ring
        _ = x.2 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

theorem card_subBox (α β : ℕ) (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) :
    (subBox α β x₀).card = 2 ^ (α + β) := by
  unfold subBox
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod,
      Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2, pow_add]
  · intro p q hpq
    have h1 : x₀.1 + p.1.1 = x₀.1 + q.1.1 := congrArg Prod.fst hpq
    have h2 : x₀.2 + p.2.1 = x₀.2 + q.2.1 := congrArg Prod.snd hpq
    exact Prod.ext (Subtype.ext (add_left_cancel h1)) (Subtype.ext (add_left_cancel h2))

theorem mem_subBox_zero_iff_frobNormMap_mem {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (δ : (ZMod 2)[X] × (ZMod 2)[X]) :
    δ ∈ subBox α β 0 ↔ frobNormMap δ ∈ Polynomial.degreeLT (ZMod 2) (α + β) := by
  rw [mem_subBox_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Polynomial.mem_degreeLT,
    Polynomial.degree_lt_iff_coeff_zero]
  have h1 : ∀ j, (frobNormMap δ).coeff (2 * j) = δ.1.coeff j := fun j => by
    have := Char2Chowla.Part17d.coeff_split0_eq (frobNormMap δ) j
    have hs : Char2Chowla.Part5.split0 (frobNormMap δ) = δ.1 :=
      congrArg Prod.fst (splitPair_frobNormMap δ)
    rw [hs] at this; exact this.symm
  have h2 : ∀ j, (frobNormMap δ).coeff (2 * j + 1) = δ.2.coeff j := fun j => by
    have := Char2Chowla.Part17d.coeff_split1_eq (frobNormMap δ) j
    have hs : Char2Chowla.Part5.split1 (frobNormMap δ) = δ.2 :=
      congrArg Prod.snd (splitPair_frobNormMap δ)
    rw [hs] at this; exact this.symm
  constructor
  · rintro ⟨hA, hB⟩ k hk
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by ring, h1]; exact hA j (by omega)
    · rw [h2]; exact hB j (by omega)
  · intro hF
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← h1]; exact hF (2 * j) (by omega)
    · rw [← h2]; exact hF (2 * j + 1) (by omega)

noncomputable def frobNormSubspace (α β : ℕ) (B : (ZMod 2)[X]) :
    Finset ((ZMod 2)[X] × (ZMod 2)[X]) :=
  (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (α + β - B.natDegree))).image
    (fun w => splitPair (B * w.1))

theorem mem_frobNormSubspace_iff {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {B : (ZMod 2)[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β)
    (δ : (ZMod 2)[X] × (ZMod 2)[X]) :
    δ ∈ frobNormSubspace α β B ↔ δ ∈ subBox α β 0 ∧ B ∣ frobNormMap δ := by
  unfold frobNormSubspace
  rw [Finset.mem_image, mem_subBox_zero_iff_frobNormMap_mem hbal]
  constructor
  · rintro ⟨w, _, rfl⟩
    rw [frobNormMap_splitPair]
    refine ⟨?_, dvd_mul_right B w.1⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hw : w.1 = 0
    · rw [hw, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hB0 : B ≠ 0 := hBm.ne_zero
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hB0 hw), Polynomial.natDegree_mul hB0 hw]
      have hwd : w.1.natDegree < α + β - B.natDegree := by
        have hlt := Polynomial.mem_degreeLT.mp w.2
        rw [Polynomial.degree_eq_natDegree hw] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      have hlt_nat : B.natDegree + w.1.natDegree < α + β := by omega
      exact WithBot.coe_lt_coe.mpr hlt_nat
  · rintro ⟨hmem, ⟨w, hw⟩⟩
    have hwmem : w ∈ Polynomial.degreeLT (ZMod 2) (α + β - B.natDegree) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hw0 : w = 0
      · rw [hw0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hmul0 : B * w ≠ 0 := mul_ne_zero hBm.ne_zero hw0
        have hlt := Polynomial.mem_degreeLT.mp hmem
        rw [hw, Polynomial.degree_eq_natDegree hmul0,
          Polynomial.natDegree_mul hBm.ne_zero hw0] at hlt
        have hnat : B.natDegree + w.natDegree < α + β := WithBot.coe_lt_coe.mp hlt
        rw [Polynomial.degree_eq_natDegree hw0]
        have hlt_nat : w.natDegree < α + β - B.natDegree := by omega
        exact WithBot.coe_lt_coe.mpr hlt_nat
    refine ⟨⟨w, hwmem⟩, Finset.mem_univ _, ?_⟩
    rw [← hw, splitPair_frobNormMap]

theorem frobNormSubspace_subset_subBox {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {B : (ZMod 2)[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β) :
    frobNormSubspace α β B ⊆ subBox α β 0 :=
  fun _ h => ((mem_frobNormSubspace_iff hbal hBm hBd _).mp h).1

theorem card_frobNormSubspace {α β : ℕ} (_hbal : α = β ∨ α = β + 1)
    {B : (ZMod 2)[X]} (hBm : B.Monic) (_hBd : B.natDegree ≤ α + β) :
    (frobNormSubspace α β B).card = 2 ^ (α + β - B.natDegree) := by
  unfold frobNormSubspace
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
  · intro w₁ w₂ hw
    exact Subtype.ext (mul_left_cancel₀ hBm.ne_zero (splitPair_injective hw))

theorem card_subBox_filter_dvd {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) {P : (ZMod 2)[X]} (hPm : P.Monic)
    (hPd : P.natDegree ≤ α + β) (r : (ZMod 2)[X]) :
    ((subBox α β x₀).filter (fun x => P ∣ frobNormMap x + r)).card =
      2 ^ (α + β - P.natDegree) := by
  set c : (ZMod 2)[X] := (frobNormMap x₀ + r) %ₘ P
  have hc_mem : c ∈ Polynomial.degreeLT (ZMod 2) (α + β) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hP1 : P = 1
    · rw [show c = 0 by simp [c, hP1], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hlt : c.natDegree < α + β :=
        lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt (frobNormMap x₀ + r) hPm hP1) hPd
      have hlt' : (c.natDegree : WithBot ℕ) < ((α + β : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt')
  have hc_dvd : P ∣ frobNormMap x₀ + r + c := by
    have hdiv := Polynomial.modByMonic_add_div (frobNormMap x₀ + r) P
    refine ⟨(frobNormMap x₀ + r) /ₘ P, ?_⟩
    calc frobNormMap x₀ + r + c = (c + P * ((frobNormMap x₀ + r) /ₘ P)) + c := by
            conv_lhs => rw [← hdiv]
      _ = (c + c) + P * ((frobNormMap x₀ + r) /ₘ P) := by ring
      _ = P * ((frobNormMap x₀ + r) /ₘ P) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
  let g : ((ZMod 2)[X] × (ZMod 2)[X]) → ((ZMod 2)[X] × (ZMod 2)[X]) :=
    fun δ => x₀ + splitPair c + δ
  have hbij : (subBox α β x₀).filter (fun x => P ∣ frobNormMap x + r) =
      (frobNormSubspace α β P).image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_subBox_iff,
      mem_frobNormSubspace_iff hbal hPm hPd]
    have hsc : splitPair c ∈ subBox α β 0 :=
      (mem_subBox_zero_iff_frobNormMap_mem hbal _).mpr (by rwa [frobNormMap_splitPair])
    have hsc_mem := (mem_subBox_iff.mp hsc)
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hsc_mem
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hdvd⟩
      refine ⟨x + x₀ + splitPair c, ⟨?_, ?_⟩, ?_⟩
      · simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]
        exact ⟨add_mem hx1 hsc_mem.1, add_mem hx2 hsc_mem.2⟩
      · rw [frobNormMap_add, frobNormMap_add, frobNormMap_splitPair]
        have hsum : frobNormMap x + frobNormMap x₀ + c =
            (frobNormMap x + r) + (frobNormMap x₀ + r + c) := by
          calc frobNormMap x + frobNormMap x₀ + c
              = frobNormMap x + frobNormMap x₀ + c + (r + r) := by
                  rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = (frobNormMap x + r) + (frobNormMap x₀ + r + c) := by ring
        rw [hsum]; exact dvd_add hdvd hc_dvd
      · dsimp only [g]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]
          calc x₀.1 + (splitPair c).1 + (x.1 + x₀.1 + (splitPair c).1)
              = x.1 + (x₀.1 + x₀.1) + ((splitPair c).1 + (splitPair c).1) := by ring
            _ = x.1 := by simp [Char2Chowla.Part17d.add_self_eq_zero_poly]
        · simp only [Prod.snd_add]
          calc x₀.2 + (splitPair c).2 + (x.2 + x₀.2 + (splitPair c).2)
              = x.2 + (x₀.2 + x₀.2) + ((splitPair c).2 + (splitPair c).2) := by ring
            _ = x.2 := by simp [Char2Chowla.Part17d.add_self_eq_zero_poly]
    · rintro ⟨δ, ⟨hδ0, hδP⟩, rfl⟩
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hδ0
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp only [g]; simp only [Prod.fst_add]
        have heq : x₀.1 + (splitPair c).1 + δ.1 + x₀.1 = (splitPair c).1 + δ.1 := by
          calc x₀.1 + (splitPair c).1 + δ.1 + x₀.1 = (splitPair c).1 + δ.1 + (x₀.1 + x₀.1) := by ring
            _ = (splitPair c).1 + δ.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        rw [heq]; exact add_mem hsc_mem.1 hδ0.1
      · dsimp only [g]; simp only [Prod.snd_add]
        have heq : x₀.2 + (splitPair c).2 + δ.2 + x₀.2 = (splitPair c).2 + δ.2 := by
          calc x₀.2 + (splitPair c).2 + δ.2 + x₀.2 = (splitPair c).2 + δ.2 + (x₀.2 + x₀.2) := by ring
            _ = (splitPair c).2 + δ.2 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        rw [heq]; exact add_mem hsc_mem.2 hδ0.2
      · dsimp only [g]
        rw [frobNormMap_add, frobNormMap_add, frobNormMap_splitPair]
        have hsum : frobNormMap x₀ + c + frobNormMap δ + r =
            (frobNormMap x₀ + r + c) + frobNormMap δ := by ring
        rw [hsum]; exact dvd_add hc_dvd hδP
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => add_left_cancel hab)]
  exact card_frobNormSubspace hbal hPm hPd

def deltaOne {G : Type*} [Add G] (δ : G) (f : G → ℤ) (x : G) : ℤ :=
  f x * f (x + δ)

def deltaList {G : Type*} [Add G] : List G → (G → ℤ) → (G → ℤ)
  | [], f => f
  | δ :: ds, f => deltaList ds (deltaOne δ f)

@[simp] theorem deltaList_nil {G : Type*} [Add G] (f : G → ℤ) :
    deltaList [] f = f := rfl

@[simp] theorem deltaList_cons {G : Type*} [Add G] (δ : G) (ds : List G) (f : G → ℤ) :
    deltaList (δ :: ds) f = deltaList ds (deltaOne δ f) := rfl

theorem deltaList_append {G : Type*} [Add G] (ds₁ ds₂ : List G) (f : G → ℤ) :
    deltaList (ds₁ ++ ds₂) f = deltaList ds₂ (deltaList ds₁ f) := by
  induction ds₁ generalizing f with
  | nil => rfl
  | cons δ ds ih => simp only [List.cons_append, deltaList_cons, ih]

theorem deltaOne_mul {G : Type*} [Add G] (δ : G) (f g : G → ℤ) (x : G) :
    deltaOne δ (fun y => f y * g y) x = deltaOne δ f x * deltaOne δ g x := by
  unfold deltaOne; ring

theorem deltaList_mul {G : Type*} [Add G] (ds : List G) (f g : G → ℤ) (x : G) :
    deltaList ds (fun y => f y * g y) x = deltaList ds f x * deltaList ds g x := by
  induction ds generalizing f g with
  | nil => rfl
  | cons δ ds ih =>
    simp only [deltaList_cons]
    have hfun : deltaOne δ (fun y => f y * g y) = fun y => deltaOne δ f y * deltaOne δ g y :=
      funext (deltaOne_mul δ f g)
    rw [hfun, ih]

theorem deltaList_finset_prod {G ι : Type*} [Add G] (ds : List G) (s : Finset ι)
    (f : ι → G → ℤ) (x : G) :
    deltaList ds (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, deltaList ds (f i) x := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ∀ l : List G, deltaList l (fun _ => (1 : ℤ)) x = 1 := by
      intro l; induction l generalizing x with
      | nil => rfl
      | cons δ l ih =>
        have : deltaOne δ (fun _ => (1 : ℤ)) = fun _ => 1 := funext (fun _ => by simp [deltaOne])
        rw [deltaList_cons, this, ih]
    simpa using h1 ds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [deltaList_mul, ih]

theorem deltaOne_comm {G : Type*} [AddCommSemigroup G] (δ₁ δ₂ : G) (f : G → ℤ) :
    deltaOne δ₁ (deltaOne δ₂ f) = deltaOne δ₂ (deltaOne δ₁ f) := by
  ext x; unfold deltaOne
  have h : x + δ₁ + δ₂ = x + δ₂ + δ₁ := by rw [add_assoc, add_comm δ₁ δ₂, ← add_assoc]
  rw [h]; ring

theorem deltaList_comm_head {G : Type*} [AddCommSemigroup G] (δ : G) (ds : List G) (f : G → ℤ) :
    deltaList (ds ++ [δ]) f = deltaList (δ :: ds) f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, deltaList_cons]
    rw [ih (deltaOne d f), deltaList_cons, deltaOne_comm d δ f]

theorem deltaList_abs_le_one {G : Type*} [Add G] (ds : List G) {f : G → ℤ}
    (hf : ∀ x, |f x| ≤ 1) (x : G) : |deltaList ds f x| ≤ 1 := by
  induction ds generalizing f with
  | nil => exact hf x
  | cons δ ds ih =>
    rw [deltaList_cons]
    refine ih (fun y => ?_)
    unfold deltaOne
    rw [abs_mul]
    calc |f y| * |f (y + δ)| ≤ 1 * 1 := mul_le_mul (hf y) (hf _) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

def bitShiftSum {G : Type*} [AddCommMonoid G] (ds : List G) (ε : Fin ds.length → Bool) : G :=
  ∑ i : Fin ds.length, if ε i then ds[i] else 0

theorem deltaList_eq_prod_bits {G : Type*} [AddCommMonoid G] (ds : List G) (f : G → ℤ) (x : G) :
    deltaList ds f x = ∏ ε : Fin ds.length → Bool, f (x + bitShiftSum ds ε) := by
  induction ds generalizing f x with
  | nil =>
    simp only [deltaList_nil, List.length_nil, bitShiftSum, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ε; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.prod_singleton]
  | cons δ ds ih =>
    rw [deltaList_cons, ih (deltaOne δ f) x]
    unfold deltaOne
    rw [Finset.prod_mul_distrib]
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (δ :: ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨b, g⟩ => Prod.ext rfl (funext fun j => rfl)
        right_inv := fun ε => funext fun i => by refine Fin.cases rfl (fun j => rfl) i }
    rw [← Fintype.prod_equiv e (fun p => f (x + bitShiftSum (δ :: ds) (e p)))
      (fun ε => f (x + bitShiftSum (δ :: ds) ε)) (fun _ => rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    have hfalse : ∀ g : Fin ds.length → Bool,
        bitShiftSum (δ :: ds) (e (false, g)) = bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (false, g) i then (δ :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    have htrue : ∀ g : Fin ds.length → Bool,
        bitShiftSum (δ :: ds) (e (true, g)) = δ + bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (true, g) i then (δ :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    simp_rw [hfalse, htrue]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun g _ => ?_)
    rw [add_assoc, add_comm δ, ← add_assoc]

theorem cube_three_diff_eq_zero {E : Type*} [CommRing E] [CharP E 2] (y s₁ s₂ s₃ : E) :
    (∑ ε : Fin 3 → Bool,
      (y + (if ε 0 then s₁ else 0) + (if ε 1 then s₂ else 0) + (if ε 2 then s₃ else 0)) ^ 3) = 0 := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun ε => (ε 0, ε 1, ε 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ε => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p => (y + (if p.1 then s₁ else 0) +
      (if p.2.1 then s₂ else 0) + (if p.2.2 then s₃ else 0)) ^ 3)
      (fun ε => (y + (if ε 0 then s₁ else 0) + (if ε 1 then s₂ else 0) + (if ε 2 then s₃ else 0)) ^ 3)
      (fun ⟨_, _, _⟩ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
  have h2 : (2 : E) = 0 := by
    have := CharP.cast_eq_zero E 2
    simpa using this
  have hexp :
      ((y + s₁ + s₂ + s₃) ^ 3 + (y + s₁ + s₂) ^ 3 + ((y + s₁ + s₃) ^ 3 + (y + s₁) ^ 3) +
        ((y + s₂ + s₃) ^ 3 + (y + s₂) ^ 3 + ((y + s₃) ^ 3 + y ^ 3))) =
      2 * (4 * y ^ 3 + 6 * y ^ 2 * s₁ + 6 * y ^ 2 * s₂ + 6 * y ^ 2 * s₃ +
        6 * y * s₁ ^ 2 + 6 * y * s₂ ^ 2 + 6 * y * s₃ ^ 2 +
        6 * y * s₁ * s₂ + 6 * y * s₁ * s₃ + 6 * y * s₂ * s₃ +
        2 * s₁ ^ 3 + 2 * s₂ ^ 3 + 2 * s₃ ^ 3 +
        3 * s₁ ^ 2 * s₂ + 3 * s₁ ^ 2 * s₃ + 3 * s₁ * s₂ ^ 2 + 3 * s₁ * s₃ ^ 2 +
        3 * s₂ ^ 2 * s₃ + 3 * s₂ * s₃ ^ 2 + 3 * s₁ * s₂ * s₃) := by ring
  rw [hexp, h2, zero_mul]

noncomputable def poleCoord (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : AdjoinRoot P :=
  AdjoinRoot.mk P x.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P x.2

noncomputable def poleSet (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (U : Finset (ZMod 2)[X]) : Finset (AdjoinRoot P) :=
  U.image (fun u => Char2Chowla.Part17b.etaLocal P u)

theorem poleCoord_add (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x δ : (ZMod 2)[X] × (ZMod 2)[X]) :
    poleCoord P (x + δ) = poleCoord P x + poleCoord P δ := by
  unfold poleCoord
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem poleCoord_sq (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    (poleCoord P x) ^ 2 = AdjoinRoot.mk P (frobNormMap x) := by
  unfold poleCoord frobNormMap
  rw [CharTwo.add_sq, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num,
    Char2Chowla.Part17b.sigmaRoot_pow_four P]
  simp only [Char2Chowla.Part17b.tRoot, map_add, map_mul, map_pow]

theorem poleCoord_eq_zero_iff (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    poleCoord P x = 0 ↔ P ∣ frobNormMap x := by
  rw [← AdjoinRoot.mk_eq_zero, ← poleCoord_sq P x, sq_eq_zero_iff]

theorem poleCoord_mem_poleSet_iff (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (U : Finset (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    poleCoord P x ∈ poleSet P U ↔ ∃ u ∈ U, P ∣ frobNormMap x + u := by
  unfold poleSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨u, hu, ?_⟩
    have h0 : poleCoord P (x + splitPair u) = 0 := by
      rw [poleCoord_add, ← heq]
      have heta : poleCoord P (splitPair u) = Char2Chowla.Part17b.etaLocal P u := rfl
      rw [heta, CharTwo.add_self_eq_zero]
    have hd := (poleCoord_eq_zero_iff P (x + splitPair u)).mp h0
    rwa [frobNormMap_add, frobNormMap_splitPair] at hd
  · rintro ⟨u, hu, hdvd⟩
    refine ⟨u, hu, ?_⟩
    have h0 : poleCoord P (x + splitPair u) = 0 :=
      (poleCoord_eq_zero_iff P _).mpr (by rwa [frobNormMap_add, frobNormMap_splitPair])
    rw [poleCoord_add] at h0
    have heta : poleCoord P (splitPair u) = Char2Chowla.Part17b.etaLocal P u := rfl
    rw [heta] at h0
    exact ((Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp h0).symm

noncomputable def chiMultiPaux (P M : (ZMod 2)[X]) (U : Finset (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  if poleCoord P x ∈ poleSet P U then 0
  else Char2Chowla.Part2.signZ2
    (∑ u ∈ U, Char2Chowla.Part17c.localPhiSimple P M
      (x.1 + Char2Chowla.Part5.split0 u) (x.2 + Char2Chowla.Part5.split1 u) hP)

noncomputable def chiMultiP (M : (ZMod 2)[X]) (U : Finset (ZMod 2)[X])
    (P : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  if hIrr : Irreducible P then
    @chiMultiPaux P M U (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero) ⟨hIrr⟩
      (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero))
      x
  else 0

theorem chiMultiPaux_modByMonic (P M : (ZMod 2)[X]) (U : Finset (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    chiMultiPaux P M U hP x = chiMultiPaux P M U hP (x.1 %ₘ P, x.2 %ₘ P) := by
  simp only [chiMultiPaux, poleCoord, Char2Chowla.Part17c.localPhiSimple,
    Char2Chowla.Part17c.mk_modByMonic, Char2Chowla.Part17c.mk_modByMonic_add]
  rfl

theorem chiMultiP_modByMonic (M : (ZMod 2)[X]) (U : Finset (ZMod 2)[X])
    (P : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    chiMultiP M U P x = chiMultiP M U P (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiP
  split_ifs with hIrr
  · exact @chiMultiPaux_modByMonic P M U (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
      ⟨hIrr⟩ (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)) x
  · rfl

theorem abs_chiMultiPaux_le_one (P M : (ZMod 2)[X]) (U : Finset (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |chiMultiPaux P M U hP x| ≤ 1 := by
  unfold chiMultiPaux; split_ifs
  · simp
  · rw [Char2Chowla.Part2.abs_signZ2]

theorem abs_chiMultiP_le_one (M : (ZMod 2)[X]) (U : Finset (ZMod 2)[X])
    (P : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |chiMultiP M U P x| ≤ 1 := by
  unfold chiMultiP; split_ifs with hIrr
  · exact @abs_chiMultiPaux_le_one P M U (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
      ⟨hIrr⟩ (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)) x
  · simp

theorem lem_3step_cubic_annihilation_local {P M : (ZMod 2)[X]} {U : Finset (ZMod 2)[X]}
    (hP : P.Monic) [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (h1 : P ∣ frobNormMap δ₁) (h2 : P ∣ frobNormMap δ₂) (h3 : P ∣ frobNormMap δ₃)
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPaux P M U hP) x =
      if poleCoord P x ∉ poleSet P U then 1 else 0 := by
  rw [deltaList_eq_prod_bits]
  have hp1 : poleCoord P δ₁ = 0 := (poleCoord_eq_zero_iff P δ₁).mpr h1
  have hp2 : poleCoord P δ₂ = 0 := (poleCoord_eq_zero_iff P δ₂).mpr h2
  have hp3 : poleCoord P δ₃ = 0 := (poleCoord_eq_zero_iff P δ₃).mpr h3
  have hshift_eq : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
      bitShiftSum [δ₁, δ₂, δ₃] ε =
        (if ε 0 then δ₁ else 0) + (if ε 1 then δ₂ else 0) + (if ε 2 then δ₃ else 0) := fun ε => by
    unfold bitShiftSum
    change (∑ i : Fin 3, if ε i then [δ₁, δ₂, δ₃][i] else 0) = _
    rw [Fin.sum_univ_three]; rfl
  have hpc_inv : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
      poleCoord P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) = poleCoord P x := fun ε => by
    rw [hshift_eq ε, poleCoord_add, poleCoord_add, poleCoord_add]
    have h0 : poleCoord P 0 = 0 := by simp [poleCoord]
    have c1 : poleCoord P (if ε 0 then δ₁ else 0) = 0 := by split_ifs <;> assumption
    have c2 : poleCoord P (if ε 1 then δ₂ else 0) = 0 := by split_ifs <;> assumption
    have c3 : poleCoord P (if ε 2 then δ₃ else 0) = 0 := by split_ifs <;> assumption
    rw [c1, c2, c3, add_zero, add_zero, add_zero]
  by_cases hmem : poleCoord P x ∈ poleSet P U
  · rw [ite_eq_right (not_not.mpr hmem)]
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
    unfold chiMultiPaux; rw [hpc_inv, ite_eq_left hmem]
  · rw [ite_eq_left hmem]
    have hfac : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        chiMultiPaux P M U hP (x + bitShiftSum [δ₁, δ₂, δ₃] ε) =
          Char2Chowla.Part2.signZ2
            (∑ u ∈ U, Char2Chowla.Part17c.localPhiSimple P M
              ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + Char2Chowla.Part5.split0 u)
              ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + Char2Chowla.Part5.split1 u) hP) := fun ε => by
      unfold chiMultiPaux; rw [hpc_inv, ite_eq_right hmem]
    simp_rw [hfac]
    rw [Char2Chowla.Part17f.prod_signZ2, Finset.sum_comm]
    suffices hzero : ∀ u ∈ U,
        (∑ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
          Char2Chowla.Part17c.localPhiSimple P M
            ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + Char2Chowla.Part5.split0 u)
            ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + Char2Chowla.Part5.split1 u) hP) = 0 by
      rw [Finset.sum_eq_zero hzero, Char2Chowla.Part2.signZ2_zero]
    intro u _
    unfold Char2Chowla.Part17c.localPhiSimple
    rw [← map_sum (Char2Chowla.Part17b.trE P hP)]
    set denom : AdjoinRoot P := (Char2Chowla.Part17b.dLocal P M) ^ 2 *
      (poleCoord P x + Char2Chowla.Part17b.etaLocal P u)
    have hden : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        (Char2Chowla.Part17b.dLocal P M) ^ 2 *
          (AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + Char2Chowla.Part5.split0 u) +
            (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
              AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 +
                Char2Chowla.Part5.split1 u)) = denom := fun ε => by
      congr 1
      have h1' : AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + Char2Chowla.Part5.split0 u) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
            AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + Char2Chowla.Part5.split1 u) =
          poleCoord P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) + Char2Chowla.Part17b.etaLocal P u := by
        unfold poleCoord Char2Chowla.Part17b.etaLocal
        simp only [map_add]; ring
      rw [h1', hpc_inv]
    simp_rw [hden, div_eq_mul_inv, ← Finset.sum_mul]
    set y : AdjoinRoot P := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u) +
      Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M
    set s₁ : AdjoinRoot P := AdjoinRoot.mk P δ₁.2
    set s₂ : AdjoinRoot P := AdjoinRoot.mk P δ₂.2
    set s₃ : AdjoinRoot P := AdjoinRoot.mk P δ₃.2
    have hnum : ∀ ε : Fin 3 → Bool,
        (AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + Char2Chowla.Part5.split1 u) +
          Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M) ^ 3 =
        (y + (if ε 0 then s₁ else 0) + (if ε 1 then s₂ else 0) + (if ε 2 then s₃ else 0)) ^ 3 := by
      intro ε
      rw [hshift_eq ε]
      have hif : ∀ (b : Bool) (d : (ZMod 2)[X] × (ZMod 2)[X]),
          AdjoinRoot.mk P (if b then d else (0 : (ZMod 2)[X] × (ZMod 2)[X])).2 =
            if b then AdjoinRoot.mk P d.2 else 0 := fun b d => by cases b <;> simp
      simp only [Prod.snd_add, map_add, hif]
      congr 1; dsimp only [y, s₁, s₂, s₃]; ring
    have hsum0 : (∑ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        (AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + Char2Chowla.Part5.split1 u) +
          Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M) ^ 3) = 0 := by
      change (∑ ε : Fin 3 → Bool, _) = 0
      simp_rw [hnum]
      exact cube_three_diff_eq_zero y s₁ s₂ s₃
    rw [hsum0, zero_mul, map_zero]

theorem lem_3step_cubic_annihilation_local_plain {P M : (ZMod 2)[X]} {U : Finset (ZMod 2)[X]}
    (hIrr : Irreducible P) {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (h1 : P ∣ frobNormMap δ₁) (h2 : P ∣ frobNormMap δ₂) (h3 : P ∣ frobNormMap δ₃)
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiP M U P) x =
      if ∀ u ∈ U, ¬ (P ∣ frobNormMap x + u) then 1 else 0 := by
  have hPm : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPm
  have hfn : chiMultiP M U P = chiMultiPaux P M U hPm := by
    ext y; unfold chiMultiP; rw [dite_eq_left hIrr]
  rw [hfn, lem_3step_cubic_annihilation_local hPm h1 h2 h3 x]
  have hiff : poleCoord P x ∉ poleSet P U ↔ ∀ u ∈ U, ¬ (P ∣ frobNormMap x + u) := by
    rw [poleCoord_mem_poleSet_iff]; push Not; rfl
  simp only [hiff]

noncomputable def chiProd (compM : (ZMod 2)[X] → (ZMod 2)[X])
    (compU : (ZMod 2)[X] → Finset (ZMod 2)[X]) (B : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  ∏ P ∈ Char2Chowla.Part17a.irredSupp B, chiMultiP (compM P) (compU P) P x

private theorem lem_3step_pointwise_bound
    (compM : (ZMod 2)[X] → (ZMod 2)[X]) (compU : (ZMod 2)[X] → Finset (ZMod 2)[X])
    {B : (ZMod 2)[X]} (hBm : B.Monic)
    (ds_other : List ((ZMod 2)[X] × (ZMod 2)[X]))
    {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (hd1 : B ∣ frobNormMap δ₁) (hd2 : B ∣ frobNormMap δ₂) (hd3 : B ∣ frobNormMap δ₃)
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProd compM compU B) x : ℝ)| ≤
      ∑ P ∈ Char2Chowla.Part17a.irredSupp B,
        ∑ ε : Fin ds_other.length → Bool,
          ∑ u ∈ compU P,
            if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 := by
  have hcomm_list : ∀ f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := by
    intro f
    rw [deltaList_append]
    have hstep : ∀ (δ : (ZMod 2)[X] × (ZMod 2)[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' : deltaList (ds_other ++ [δ]) g = deltaList (δ :: ds_other) g :=
        deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'
      simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]
    rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ Char2Chowla.Part17a.irredSupp B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiP (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMap (y + bitShiftSum ds_other ε) + u) then 1 else 0 := by
    intro P hP y
    have hPr : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hIrr : Irreducible P := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPr
    have hPB : P ∣ B := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hBm.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
    rw [hcomm_list, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃] (chiMultiP (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMap z + u) then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_local_plain hIrr (dvd_trans hPB hd1) (dvd_trans hPB hd2)
        (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMap (y + bitShiftSum ds_other ε) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
      rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProd
  rw [deltaList_finset_prod]
  have hprod_eq : (∏ P ∈ Char2Chowla.Part17a.irredSupp B,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiP (compM P) (compU P) P) x) =
      if ∀ P ∈ Char2Chowla.Part17a.irredSupp B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
          ¬ (P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u) then 1 else 0 := by
    by_cases hall : ∀ P ∈ Char2Chowla.Part17a.irredSupp B, ∀ ε : Fin ds_other.length → Bool,
        ∀ u ∈ compU P, ¬ (P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero hP ?_
      rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩
  rw [hprod_eq]
  by_cases hall : ∀ P ∈ Char2Chowla.Part17a.irredSupp B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u)
  · rw [ite_eq_left hall, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · rw [ite_eq_right hall, Int.cast_zero, sub_zero, abs_one]
    push Not at hall
    obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have hnonneg : ∀ Q ∈ Char2Chowla.Part17a.irredSupp B,
        (0 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool, ∑ v ∈ compU Q,
          if Q ∣ frobNormMap (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0 :=
      fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have h1' : (1 : ℝ) ≤ ∑ v ∈ compU P,
        if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + v then (1 : ℝ) else 0 := by
      have hle := Finset.single_le_sum
        (f := fun v => if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + v then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
      simpa [hd] using hle
    have h2' : (1 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool, ∑ v ∈ compU P,
        if P ∣ frobNormMap (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0 :=
      h1'.trans (Finset.single_le_sum
        (f := fun e => ∑ v ∈ compU P,
          if P ∣ frobNormMap (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        (Finset.mem_univ ε))
    exact h2'.trans (Finset.single_le_sum hnonneg hP)

theorem lem_3step_cubic_annihilation_l1 {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (compM : (ZMod 2)[X] → (ZMod 2)[X]) (compU : (ZMod 2)[X] → Finset (ZMod 2)[X])
    {B : (ZMod 2)[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β)
    (hU : ∀ P ∈ Char2Chowla.Part17a.irredSupp B, (compU P).card ≤ L)
    (ds_other : List ((ZMod 2)[X] × (ZMod 2)[X]))
    {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (h1 : δ₁ ∈ frobNormSubspace α β B) (h2 : δ₂ ∈ frobNormSubspace α β B)
    (h3 : δ₃ ∈ frobNormSubspace α β B) :
    (1 / (2 : ℝ) ^ (α + β)) *
      ∑ x ∈ subBox α β x₀,
        |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProd compM compU B) x : ℝ)| ≤
        (2 : ℝ) ^ ds_other.length * (L : ℝ) *
          ∑ P ∈ Char2Chowla.Part17a.irredSupp B, (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hd1 : B ∣ frobNormMap δ₁ := ((mem_frobNormSubspace_iff hbal hBm hBd _).mp h1).2
  have hd2 : B ∣ frobNormMap δ₂ := ((mem_frobNormSubspace_iff hbal hBm hBd _).mp h2).2
  have hd3 : B ∣ frobNormMap δ₃ := ((mem_frobNormSubspace_iff hbal hBm hBd _).mp h3).2
  have hpt := fun x => lem_3step_pointwise_bound compM compU hBm ds_other hd1 hd2 hd3 x
  
  have hsum_le : (∑ x ∈ subBox α β x₀,
      |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProd compM compU B) x : ℝ)|) ≤
      ∑ P ∈ Char2Chowla.Part17a.irredSupp B,
        (2 : ℝ) ^ ds_other.length * (L : ℝ) * (2 : ℝ) ^ (α + β - P.natDegree) := by
    calc _ ≤ ∑ x ∈ subBox α β x₀, ∑ P ∈ Char2Chowla.Part17a.irredSupp B,
            ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
              if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ P ∈ Char2Chowla.Part17a.irredSupp B, ∑ ε : Fin ds_other.length → Bool,
            ∑ u ∈ compU P, ∑ x ∈ subBox α β x₀,
              if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ε _ => Finset.sum_comm)
      _ ≤ ∑ P ∈ Char2Chowla.Part17a.irredSupp B,
            (2 : ℝ) ^ ds_other.length * (L : ℝ) * (2 : ℝ) ^ (α + β - P.natDegree) := by
          refine Finset.sum_le_sum (fun P hP => ?_)
          have hPr : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
          have hPm : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
          have hPB : P ∣ B := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hBm.ne_zero).mpr
            (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
          have hPd : P.natDegree ≤ α + β :=
            le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
          have hinner : ∀ (ε : Fin ds_other.length → Bool) (u : (ZMod 2)[X]),
              (∑ x ∈ subBox α β x₀,
                if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0) =
              (2 : ℝ) ^ (α + β - P.natDegree) := fun ε u => by
            have hrew : ∀ x, (P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u) ↔
                (P ∣ frobNormMap x + (frobNormMap (bitShiftSum ds_other ε) + u)) := fun x => by
              rw [frobNormMap_add, add_assoc]
            simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            exact_mod_cast card_subBox_filter_dvd hbal x₀ hPm hPd _
          simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool]
          push_cast
          have hUL : ((compU P).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hU P hP
          calc (2 : ℝ) ^ ds_other.length * (((compU P).card : ℝ) * (2 : ℝ) ^ (α + β - P.natDegree))
              ≤ (2 : ℝ) ^ ds_other.length * ((L : ℝ) * (2 : ℝ) ^ (α + β - P.natDegree)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUL (by positivity)) (by positivity)
            _ = _ := by ring
  calc (1 / (2 : ℝ) ^ (α + β)) *
        ∑ x ∈ subBox α β x₀,
          |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProd compM compU B) x : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (α + β)) *
        ∑ P ∈ Char2Chowla.Part17a.irredSupp B,
          (2 : ℝ) ^ ds_other.length * (L : ℝ) * (2 : ℝ) ^ (α + β - P.natDegree) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ ds_other.length * (L : ℝ) *
        ∑ P ∈ Char2Chowla.Part17a.irredSupp B, (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun P hP => ?_)
        have hPr : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
        have hPB : P ∣ B := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hBm.ne_zero).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
        have hPd : P.natDegree ≤ α + β :=
          le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
        have hpow : (2 : ℝ) ^ (α + β - P.natDegree) / (2 : ℝ) ^ (α + β) =
            (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have hadd : (2 : ℝ) ^ (α + β) = (2 : ℝ) ^ (α + β - P.natDegree) * (2 : ℝ) ^ P.natDegree := by
            rw [← pow_add, Nat.sub_add_cancel hPd]
          rw [hadd]; field_simp
        rw [← hpow]; ring

theorem deltaList_perm {G : Type*} [AddCommMonoid G] {ds₁ ds₂ : List G}
    (hperm : ds₁.Perm ds₂) (f : G → ℤ) : deltaList ds₁ f = deltaList ds₂ f := by
  induction hperm generalizing f with
  | nil => rfl
  | cons x _ ih => simp only [deltaList_cons]; exact ih (deltaOne x f)
  | swap x y l => simp only [deltaList_cons]; rw [deltaOne_comm x y f]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem abs_one_sub_finset_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) :
    |1 - ∏ i ∈ s, a i| ≤ ∑ i ∈ s, |1 - a i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hai : |a i| ≤ 1 := ha i (Finset.mem_insert_self i s)
    have hsplit : (1 : ℝ) - a i * ∏ j ∈ s, a j =
        (1 - a i) + a i * (1 - ∏ j ∈ s, a j) := by ring
    have hih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    calc |1 - a i * ∏ j ∈ s, a j|
        = |(1 - a i) + a i * (1 - ∏ j ∈ s, a j)| := by rw [hsplit]
      _ ≤ |1 - a i| + |a i * (1 - ∏ j ∈ s, a j)| := abs_add_le _ _
      _ = |1 - a i| + |a i| * |1 - ∏ j ∈ s, a j| := by rw [abs_mul]
      _ ≤ |1 - a i| + 1 * |1 - ∏ j ∈ s, a j| :=
            (add_le_add_right (mul_le_mul_of_nonneg_right hai (abs_nonneg _)) _)
      _ ≤ |1 - a i| + ∑ j ∈ s, |1 - a j| := by
            rw [one_mul]; exact add_le_add_right hih _

theorem lem_3step_cubic_annihilation_l1_multi {α β L t : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (compM : (ZMod 2)[X] → (ZMod 2)[X]) (compU : (ZMod 2)[X] → Finset (ZMod 2)[X])
    (B : Fin t → (ZMod 2)[X])
    (hBm : ∀ r, (B r).Monic) (hBd : ∀ r, (B r).natDegree ≤ α + β)
    (hU : ∀ r, ∀ P ∈ Char2Chowla.Part17a.irredSupp (B r), (compU P).card ≤ L)
    (ds : List ((ZMod 2)[X] × (ZMod 2)[X]))
    (h3 : ∀ r : Fin t, ∃ (ds_other : List ((ZMod 2)[X] × (ZMod 2)[X]))
      (δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]),
      ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
      δ₁ ∈ frobNormSubspace α β (B r) ∧
      δ₂ ∈ frobNormSubspace α β (B r) ∧
      δ₃ ∈ frobNormSubspace α β (B r)) :
    (1 / (2 : ℝ) ^ (α + β)) *
      ∑ x ∈ subBox α β x₀,
        |(1 : ℝ) - ∏ r : Fin t, (deltaList ds (chiProd compM compU (B r)) x : ℝ)| ≤
        (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (B r), (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have habs : ∀ r : Fin t, ∀ x, |(deltaList ds (chiProd compM compU (B r)) x : ℝ)| ≤ 1 := by
    intro r x
    have h1 : ∀ y, |chiProd compM compU (B r) y| ≤ 1 := fun y => by
      unfold chiProd
      rw [Finset.abs_prod]
      calc ∏ P ∈ Char2Chowla.Part17a.irredSupp (B r), |chiMultiP (compM P) (compU P) P y|
          ≤ ∏ _P ∈ Char2Chowla.Part17a.irredSupp (B r), (1 : ℤ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiP_le_one _ _ _ _)
        _ = 1 := by simp
    exact_mod_cast deltaList_abs_le_one ds h1 x
  calc (1 / (2 : ℝ) ^ (α + β)) *
        ∑ x ∈ subBox α β x₀,
          |(1 : ℝ) - ∏ r : Fin t, (deltaList ds (chiProd compM compU (B r)) x : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (α + β)) *
        ∑ x ∈ subBox α β x₀,
          ∑ r : Fin t, |(1 : ℝ) - (deltaList ds (chiProd compM compU (B r)) x : ℝ)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
        exact abs_one_sub_finset_prod_le Finset.univ _ (fun r _ => habs r x)
    _ = ∑ r : Fin t, (1 / (2 : ℝ) ^ (α + β)) *
          ∑ x ∈ subBox α β x₀, |(1 : ℝ) - (deltaList ds (chiProd compM compU (B r)) x : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ r : Fin t, (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ Char2Chowla.Part17a.irredSupp (B r), (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        obtain ⟨ds_other, δ₁, δ₂, δ₃, hperm, h1, h2, h3'⟩ := h3 r
        have hlen : ds_other.length = ds.length - 3 := by
          have := hperm.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
        have hdl : ∀ x, deltaList ds (chiProd compM compU (B r)) x =
            deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProd compM compU (B r)) x := fun x =>
          congrFun (deltaList_perm hperm _) x
        simp_rw [hdl]
        rw [← hlen]
        exact lem_3step_cubic_annihilation_l1 hbal x₀ compM compU (hBm r) (hBd r) (hU r)
          ds_other h1 h2 h3'
    _ = (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (B r), (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum]

end Char2Chowla.Part24a1

end Merged_Part24a1CubicAnnihilation

section Merged_Part25b1BooleanANFAndDiff

namespace Char2Chowla.Part25b1

open Polynomial Finset
open scoped Classical

def ANFDegreeLe {V : Type*} [AddCommGroup V] (D : ℕ) (Φ : V → ZMod 2) : Prop :=
  ∀ (ds : Fin (D + 1) → V) (x : V),
    (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0

private def finBoolSuccEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun ε := (fun i => ε i.castSucc, ε (Fin.last n))
  invFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  left_inv ε := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext i
    · simp
    · simp

private theorem sum_fin_snoc_bool {V : Type*} [AddCommGroup V] {n : ℕ}
    (ds : Fin n → V) (δ : V) (ε : Fin n → Bool) (b : Bool) :
    (∑ i : Fin (n + 1), if Fin.snoc (α := fun _ => Bool) ε b i then Fin.snoc (α := fun _ => V) ds δ i else 0) =
      (∑ i : Fin n, if ε i then ds i else 0) + (if b then δ else 0) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_); simp
  · simp

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  · rintro rfl; exact CharTwo.add_self_eq_zero a

theorem anf_diff_step_decreases_deg {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLe (D + 1) Φ) (δ : V) :
    ANFDegreeLe D (fun x => Φ (x + δ) - Φ x) := by
  intro ds x
  have h := hΦ (Fin.snoc (α := fun _ => V) ds δ) x
  rw [← Equiv.sum_comp (finBoolSuccEquiv (D + 1)).symm] at h
  have h1 : (∑ p : (Fin (D + 1) → Bool) × Bool,
      Φ (x + ∑ i, if (finBoolSuccEquiv (D + 1)).symm p i then Fin.snoc (α := fun _ => V) ds δ i else 0)) =
      ∑ ε : Fin (D + 1) → Bool, ∑ b : Bool,
        Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun b _ => ?_))
    congr 2; exact sum_fin_snoc_bool ds δ ε b
  rw [h1] at h
  have hpair : ∀ ε : Fin (D + 1) → Bool,
      (∑ b : Bool, Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0))) =
        Φ (x + (∑ i : Fin (D + 1), if ε i then ds i else 0) + δ) -
          Φ (x + ∑ i : Fin (D + 1), if ε i then ds i else 0) := fun ε => by
    rw [Fintype.sum_bool, zmod2_sub_eq_add]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_assoc]
  simpa only [hpair] using h

theorem anf_mono {V : Type*} [AddCommGroup V] {D₁ D₂ : ℕ} {Φ : V → ZMod 2}
    (hle : D₁ ≤ D₂) (hΦ : ANFDegreeLe D₁ Φ) : ANFDegreeLe D₂ Φ := by
  induction hle with
  | refl => exact hΦ
  | @step m _ ih =>
    intro ds x
    rw [← Equiv.sum_comp (finBoolSuccEquiv (m + 1)).symm, Fintype.sum_prod_type]
    have hsplit : ∀ b : Bool,
        (∑ ε : Fin (m + 1) → Bool,
          Φ (x + ∑ i : Fin (m + 2), if (finBoolSuccEquiv (m + 1)).symm (ε, b) i then ds i else 0)) = 0 := fun b => by
      have hrew : ∀ ε : Fin (m + 1) → Bool,
          x + (∑ i : Fin (m + 2), if (finBoolSuccEquiv (m + 1)).symm (ε, b) i then ds i else 0) =
            (x + if b then ds (Fin.last (m + 1)) else 0) +
              ∑ i : Fin (m + 1), if ε i then ds i.castSucc else 0 := fun ε => by
        change x + (∑ i : Fin (m + 2), if Fin.snoc (α := fun _ => Bool) ε b i then ds i else 0) = _
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; abel
      simp_rw [hrew]; exact ih (fun i => ds i.castSucc) _
    rw [Finset.sum_comm, Fintype.sum_bool, hsplit true, hsplit false, add_zero]

theorem anf_deg_zero_eq_const {V : Type*} [AddCommGroup V] {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLe 0 Φ) : ∀ x : V, Φ x = Φ 0 := by
  intro x
  have h := hΦ (fun _ => x) 0
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool] at h
  simp only [hfin, Equiv.coe_fn_symm_mk] at h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero] at h
  exact (zmod2_add_eq_zero_iff (Φ x) (Φ 0)).mp h

theorem anf_comp_addHom {V W : Type*} [AddCommGroup V] [AddCommGroup W] {D : ℕ}
    (T : V →+ W) {Φ : W → ZMod 2} (hΦ : ANFDegreeLe D Φ) : ANFDegreeLe D (Φ ∘ T) := by
  intro ds x
  have h := hΦ (fun i => T (ds i)) (T x)
  have hrew : ∀ ε : Fin (D + 1) → Bool,
      T (x + ∑ i, if ε i then ds i else 0) = T x + ∑ i, if ε i then T (ds i) else 0 := fun ε => by
    rw [map_add, map_sum]
    congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  simpa only [Function.comp_apply, hrew] using h

theorem anf_comp_add_const {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLe D Φ) (c : V) : ANFDegreeLe D (fun x => Φ (x + c)) := by
  intro ds x
  have hrew : ∀ ε : Fin (D + 1) → Bool,
      x + (∑ i, if ε i then ds i else 0) + c = (x + c) + ∑ i, if ε i then ds i else 0 := fun _ => by abel
  simp_rw [hrew]; exact hΦ ds (x + c)

theorem anf_const {V : Type*} [AddCommGroup V] (c : ZMod 2) : ANFDegreeLe 0 (fun _ : V => c) := by
  intro _ _
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool]
  fin_cases c <;> rfl

theorem anf_add {V : Type*} [AddCommGroup V] {D : ℕ} {Φ Ψ : V → ZMod 2}
    (hΦ : ANFDegreeLe D Φ) (hΨ : ANFDegreeLe D Ψ) : ANFDegreeLe D (fun x => Φ x + Ψ x) := by
  intro ds x; rw [Finset.sum_add_distrib, hΦ ds x, hΨ ds x, add_zero]

theorem anf_addHom {V : Type*} [AddCommGroup V] (ℓ : V →+ ZMod 2) : ANFDegreeLe 1 ℓ := by
  intro ds x
  have hstep : ∀ ε : Fin 2 → Bool,
      ℓ (x + ∑ i, if ε i then ds i else 0) =
        ℓ x + (if ε 0 then ℓ (ds 0) else 0) + (if ε 1 then ℓ (ds 1) else 0) := fun ε => by
    rw [map_add, Fin.sum_univ_two, map_add]
    have h0 : ℓ (if ε 0 then ds 0 else 0) = if ε 0 then ℓ (ds 0) else 0 := by split_ifs <;> simp
    have h1 : ℓ (if ε 1 then ds 1 else 0) = if ε 1 then ℓ (ds 1) else 0 := by split_ifs <;> simp
    rw [h0, h1, add_assoc]
  simp_rw [hstep]
  let heq : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f 0, f 1),
      invFun := fun p i => if i = 0 then p.1 else p.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  simp only [heq, Equiv.coe_fn_symm_mk, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Fin.isValue, one_ne_zero, add_zero]
  generalize ℓ x = ha; generalize ℓ (ds 0) = hb; generalize ℓ (ds 1) = hc
  fin_cases ha <;> fin_cases hb <;> fin_cases hc <;> rfl

def binWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + binWeight ((n + 1) / 2)

theorem binWeight_zero : binWeight 0 = 0 := by simp [binWeight]

theorem binWeight_two_mul (k : ℕ) : binWeight (2 * k) = binWeight k := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, binWeight]
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, zero_add]

theorem binWeight_two_mul_add_one (k : ℕ) : binWeight (2 * k + 1) = binWeight k + 1 := by
  rw [binWeight]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, add_comm]

theorem binWeight_le (d : ℕ) : binWeight d ≤ d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [binWeight]
    | succ m =>
      rw [binWeight]
      have hsub := ih ((m + 1) / 2) (by omega)
      omega

private theorem sum_bool_eq_zero_of_indep {R : Type*} [CommRing R] [CharP R 2] {m : ℕ}
    (g : (Fin (m + 1) → Bool) → R) (k : Fin (m + 1))
    (hindep : ∀ ε : Fin (m + 1) → Bool, g (Function.update ε k (!(ε k))) = g ε) :
    (∑ ε : Fin (m + 1) → Bool, g ε) = 0 := by
  set S0 := (Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun ε => ε k = false)
  set S1 := (Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun ε => ε k = true)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr (fun ε h0 h1 => by
    have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2; rw [a] at b; cases b)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext ε; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ε k <;> simp
  have hbij : (∑ ε ∈ S0, g ε) = ∑ ε ∈ S1, g ε := by
    refine Finset.sum_bij (fun ε _ => Function.update ε k true)
      (fun ε _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun ε₁ h1 ε₂ h2 heq => by
        funext j; by_cases hj : j = k
        · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · have := congrFun heq j; simpa [Function.update, hj] using this)
      (fun ε h1 => ⟨Function.update ε k false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
        funext j; by_cases hj : j = k
        · subst hj; simp [(Finset.mem_filter.mp h1).2]
        · simp [Function.update, hj]⟩)
      (fun ε h0 => by
        have hk := (Finset.mem_filter.mp h0).2
        have hfl : Function.update ε k (!(ε k)) = Function.update ε k true := by rw [hk]; rfl
        rw [← hfl, hindep ε])
  rw [← hunion, Finset.sum_union hdisj, hbij]
  exact CharTwo.add_self_eq_zero _

private theorem prod_addHom_diff_eq_zero {V R : Type*} [AddCommGroup V] [CommRing R] [CharP R 2]
    {m : ℕ} (fs : Fin m → V →+ R) (ds : Fin (m + 1) → V) (x : V) :
    (∑ ε : Fin (m + 1) → Bool, ∏ j : Fin m, fs j (x + ∑ i, if ε i then ds i else 0)) = 0 := by
  let term : (Fin (m + 1) → Bool) → Fin m → Option (Fin (m + 1)) → R := fun ε j o =>
    match o with
    | none => fs j x
    | some i => if ε i then fs j (ds i) else 0
  have hexp : ∀ ε : Fin (m + 1) → Bool,
      (∏ j : Fin m, fs j (x + ∑ i, if ε i then ds i else 0)) =
        ∑ c : Fin m → Option (Fin (m + 1)), ∏ j : Fin m, term ε j (c j) := fun ε => by
    have hfac : ∀ j : Fin m, fs j (x + ∑ i, if ε i then ds i else 0) =
        ∑ o : Option (Fin (m + 1)), term ε j o := fun j => by
      rw [Fintype.sum_option, map_add, map_sum]
      congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [term]; split_ifs <;> simp
    simp_rw [hfac]; exact Fintype.prod_sum (fun j o => term ε j o)
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  have hex_k : ∃ k : Fin (m + 1), ∀ j : Fin m, c j ≠ some k := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun k : Fin (m + 1) => Classical.choose (hall k)) := by
      intro k₁ k₂ heq
      dsimp only at heq
      have h1 := Classical.choose_spec (hall k₁); have h2 := Classical.choose_spec (hall k₂)
      rw [heq] at h1; exact Option.some.inj (h1.symm.trans h2)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle; omega
  obtain ⟨k, hk⟩ := hex_k
  refine sum_bool_eq_zero_of_indep _ k (fun ε => Finset.prod_congr rfl (fun j _ => ?_))
  cases hc : c j with
  | none => rfl
  | some i =>
    have hik : i ≠ k := fun h => hk j (by rw [hc, h])
    simp [term, Function.update, hik]

private theorem exists_frob_factors {R : Type*} [CommRing R] [CharP R 2] (d : ℕ) :
    ∃ fs : Fin (binWeight d) → R →+ R, ∀ x : R, x ^ d = ∏ j : Fin (binWeight d), fs j x := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨fun j => Fin.elim0 (Fin.cast binWeight_zero j), fun _ => by
        rw [pow_zero]; symm; exact Finset.prod_eq_one (fun j _ => Fin.elim0 (Fin.cast binWeight_zero j))⟩
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : m + 1 = 2 * k := by omega
        have hklt : k < m + 1 := by omega
        rw [h2k]
        obtain ⟨fs, hfs⟩ := ih k hklt
        have hbw : binWeight (2 * k) = binWeight k := binWeight_two_mul k
        let sqHom : R →+ R :=
          { toFun := fun y => y ^ 2, map_zero' := by simp, map_add' := fun a b => CharTwo.add_sq a b }
        refine ⟨fun j => sqHom.comp (fs (Fin.cast hbw j)), fun x => ?_⟩
        rw [show x ^ (2 * k) = (x ^ k) ^ 2 by rw [← pow_mul, mul_comm], hfs x, ← Finset.prod_pow]
        refine (Equiv.prod_comp (finCongr hbw) (fun j => (fs j x) ^ 2)).symm.trans ?_
        exact Finset.prod_congr rfl (fun _ _ => rfl)
      · have h2k1 : m + 1 = 2 * k + 1 := by omega
        have hklt : k < m + 1 := by omega
        rw [h2k1]
        obtain ⟨fs, hfs⟩ := ih k hklt
        have hbw : binWeight (2 * k + 1) = binWeight k + 1 := binWeight_two_mul_add_one k
        let sqHom : R →+ R :=
          { toFun := fun y => y ^ 2, map_zero' := by simp, map_add' := fun a b => CharTwo.add_sq a b }
        let fs' : Fin (binWeight k + 1) → R →+ R :=
          Fin.snoc (α := fun _ => R →+ R) (fun j => sqHom.comp (fs j)) (AddMonoidHom.id R)
        refine ⟨fun j => fs' (Fin.cast hbw j), fun x => ?_⟩
        rw [show x ^ (2 * k + 1) = (x ^ k) ^ 2 * x by rw [pow_succ, ← pow_mul, mul_comm k 2], hfs x, ← Finset.prod_pow]
        have hstep : (∏ j : Fin (binWeight k), fs j x ^ 2) * x = ∏ j : Fin (binWeight k + 1), fs' j x := by
          rw [Fin.prod_univ_castSucc]
          simp only [fs', Fin.snoc_castSucc, Fin.snoc_last, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, sqHom,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hstep]
        exact (Equiv.prod_comp (finCongr hbw) (fun j => fs' j x)).symm

theorem polyMonomial_anfDegree_le_popcount (d : ℕ) (ℓ : (ZMod 2)[X] →+ ZMod 2) :
    ANFDegreeLe (binWeight d) (fun F => ℓ (F ^ d)) := by
  obtain ⟨fs, hfs⟩ := exists_frob_factors (R := (ZMod 2)[X]) d
  intro ds x
  simp_rw [hfs, ← map_sum]
  rw [prod_addHom_diff_eq_zero fs ds x, map_zero]

end Char2Chowla.Part25b1

end Merged_Part25b1BooleanANFAndDiff
