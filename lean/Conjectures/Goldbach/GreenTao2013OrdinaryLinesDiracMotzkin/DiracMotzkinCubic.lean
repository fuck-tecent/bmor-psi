import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.StrongStructure
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Additive.AlmostGroup
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicGroupLaw

namespace Conjectures.Goldbach.GreenTao2013

open Conjectures.Goldbach.GreenTao2013.Additive
open Classical in

/-- Case (iii) of Strong Structure: if all but `≤ C` points of a non-collinear set `P`
    lie on a single line `l`, and `P.card ≥ 4 * C + 1`, then `P.card ≤ 2 * (ordinaryLines P).card`. -/
theorem dirac_motzkin_line_case {C : ℕ} {P : Finset RP2} {l : RP2}
    (hcard : 4 * C + 1 ≤ P.card)
    (hnoncol : ∀ l' : RP2, linePoints P l' ≠ P)
    (hnear : (P.filter (fun p => ¬ incident p l)).card ≤ C) :
    P.card ≤ 2 * (ordinaryLines P).card := by
  classical
  set S := P.filter (fun p => incident p l)
  set E := P.filter (fun p => ¬ incident p l)
  have hSE : S.card + E.card = P.card := Finset.card_filter_add_card_filter_not _
  have hEne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnoncol l
    ext p; simp only [linePoints, Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    by_contra hni
    have : p ∈ E := Finset.mem_filter.mpr ⟨hp, hni⟩
    rw [h] at this; exact Finset.notMem_empty p this
  obtain ⟨p0, hp0E⟩ := hEne
  have hp0P : p0 ∈ P := (Finset.mem_filter.mp hp0E).1
  have hp0_not : ¬ incident p0 l := (Finset.mem_filter.mp hp0E).2
  have hne_S : ∀ q ∈ S, p0 ≠ q := fun q hq h => hp0_not (h ▸ (Finset.mem_filter.mp hq).2)
  let bad := S.filter (fun q => ∃ r ∈ E.erase p0, incident r (join p0 q))
  have hbad_le : bad.card ≤ (E.erase p0).card := by
    have hsub : bad ⊆ (E.erase p0).biUnion (fun r => S.filter (fun q => incident r (join p0 q))) := by
      intro q hq
      obtain ⟨hqS, r, hrE, hinc⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨r, hrE, Finset.mem_filter.mpr ⟨hqS, hinc⟩⟩
    calc bad.card
      _ ≤ ((E.erase p0).biUnion (fun r => S.filter (fun q => incident r (join p0 q)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ E.erase p0, (S.filter (fun q => incident r (join p0 q))).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ E.erase p0, 1 := Finset.sum_le_sum fun r hr => by
          rw [Finset.card_le_one]
          intro q1 hq1 q2 hq2
          obtain ⟨hq1S, hr1⟩ := Finset.mem_filter.mp hq1
          obtain ⟨hq2S, hr2⟩ := Finset.mem_filter.mp hq2
          have hne_r : p0 ≠ r := (Finset.mem_erase.mp hr).1.symm
          have hl_eq : join p0 q1 = join p0 q2 := by
            have h1 : join p0 q1 = join p0 r :=
              join_unique hne_r (incident_join_left (hne_S q1 hq1S)) hr1
            have h2 : join p0 q2 = join p0 r :=
              join_unique hne_r (incident_join_left (hne_S q2 hq2S)) hr2
            exact h1.trans h2.symm
          by_contra hqne
          have h1 : join p0 q1 = join q1 q2 :=
            join_unique hqne (incident_join_right (hne_S q1 hq1S))
              (hl_eq.symm ▸ incident_join_right (hne_S q2 hq2S))
          have h2 : l = join q1 q2 :=
            join_unique hqne (Finset.mem_filter.mp hq1S).2 (Finset.mem_filter.mp hq2S).2
          have hjl : join p0 q1 = l := h1.trans h2.symm
          exact hp0_not (hjl ▸ incident_join_left (hne_S q1 hq1S))
      _ = (E.erase p0).card := by simp
  let good := S \ bad
  have hgood_ord : ∀ q ∈ good, join p0 q ∈ ordinaryLines P := by
    intro q hq
    have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
    have hqnb : q ∉ bad := (Finset.mem_sdiff.mp hq).2
    have hne : p0 ≠ q := hne_S q hqS
    rw [ordinaryLines, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨(p0, q), Finset.mem_offDiag.mpr ⟨hp0P, (Finset.mem_filter.mp hqS).1, hne⟩, rfl⟩, ?_⟩
    have hlp : linePoints P (join p0 q) = {p0, q} := by
      ext r
      simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hrP, hrinc⟩
        by_cases hrl : incident r l
        · right
          by_contra hrq
          have hjl : join p0 q = l :=
            (join_unique hrq hrinc (incident_join_right hne)).trans
              (join_unique hrq hrl (Finset.mem_filter.mp hqS).2).symm
          exact hp0_not (hjl ▸ incident_join_left hne)
        · left
          by_contra hrp0
          exact hqnb (Finset.mem_filter.mpr ⟨hqS, r, Finset.mem_erase.mpr ⟨hrp0, Finset.mem_filter.mpr ⟨hrP, hrl⟩⟩, hrinc⟩)
      · rintro (rfl | rfl)
        · exact ⟨hp0P, incident_join_left hne⟩
        · exact ⟨(Finset.mem_filter.mp hqS).1, incident_join_right hne⟩
    rw [hlp, Finset.card_pair hne]
  have hgood_inj : Set.InjOn (fun q => join p0 q) (good : Set RP2) := by
    intro q1 hq1 q2 hq2 heq
    have hq1S : q1 ∈ S := (Finset.mem_sdiff.mp hq1).1
    have hq2S : q2 ∈ S := (Finset.mem_sdiff.mp hq2).1
    by_contra hne
    dsimp only at heq
    have hjl : join p0 q1 = l :=
      (join_unique hne (incident_join_right (hne_S q1 hq1S))
        (heq.symm ▸ incident_join_right (hne_S q2 hq2S))).trans
      (join_unique hne (Finset.mem_filter.mp hq1S).2 (Finset.mem_filter.mp hq2S).2).symm
    exact hp0_not (hjl ▸ incident_join_left (hne_S q1 hq1S))
  have hord_ge : good.card ≤ (ordinaryLines P).card :=
    Finset.card_le_card_of_injOn (fun q => join p0 q) (fun q hq => hgood_ord q hq) hgood_inj
  have hgood_card : S.card ≤ good.card + bad.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun q => ∃ r ∈ E.erase p0, incident r (join p0 q)) S)
    change good.card + bad.card = S.card at h1; omega
  have hEerase : (E.erase p0).card ≤ E.card := Finset.card_le_card (Finset.erase_subset _ _)
  omega

/-- Convert a finite subgroup `H : Finset G` (`0 ∈ H`, closed under `-`) into an `AddSubgroup G`. -/
def finsetAddSubgroup {G : Type*} [AddCommGroup G] (H : Finset G)
    (h0 : (0 : G) ∈ H) (hsub : ∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) : AddSubgroup G :=
  ⟨⟨⟨(H : Set G), fun {a b} ha hb => by
    have hnb : -b ∈ H := by simpa using hsub 0 h0 b hb
    simpa [sub_neg_eq_add] using hsub a ha (-b) hnb⟩, h0⟩,
    fun {a} ha => by simpa using hsub 0 h0 a ha⟩

/-- Coset equality when two cosets of a finite subgroup `H` share an element. -/
lemma coset_eq_of_mem_inter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} (h0 : (0 : G) ∈ H) (hsub : ∀ u ∈ H, ∀ v ∈ H, u - v ∈ H)
    {x y z : G} (hx : z ∈ H.image (x + ·)) (hy : z ∈ H.image (y + ·)) :
    H.image (x + ·) = H.image (y + ·) ∧ x - y ∈ H := by
  obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h2, hh2, heq⟩ := Finset.mem_image.mp hy
  have hxy : x - y ∈ H := by
    have : x - y = h2 - h1 := by
      have h' := sub_eq_zero.mpr heq
      rw [← sub_eq_zero]
      convert neg_eq_zero.mpr h' using 1; abel
    rw [this]; exact hsub h2 hh2 h1 hh1
  refine ⟨?_, hxy⟩
  ext w; simp only [Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hmem : h + (x - y) ∈ H := by
      have hneg : -(x - y) ∈ H := by simpa using hsub 0 h0 (x - y) hxy
      convert hsub h hh (-(x - y)) hneg using 1; abel
    exact ⟨h + (x - y), hmem, by abel⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h - (x - y), hsub h hh (x - y) hxy, by abel⟩

open Classical in
/-- Case (i) of Strong Structure: if all but `≤ C` points of `P` lie on an irreducible cubic `F`,
    and `P` spans `≤ P.card` ordinary lines, then for large `P.card`, `P.card ≤ 2 * (ordinaryLines P).card`. -/
theorem dirac_motzkin_cubic_case (C : ℕ) :
    ∃ N0 : ℕ, ∀ (P : Finset RP2) (F : CubicForm),
      N0 ≤ P.card → IsIrredCubic F →
      (P.filter (fun p => ¬ vanishesCubic F p)).card ≤ C →
      (ordinaryLines P).card ≤ P.card →
      P.card ≤ 2 * (ordinaryLines P).card := by
  classical
  let K' : ℕ := 2 * C + 7
  refine ⟨100000 * K' + 100, fun P F hcard hF hnear hord => ?_⟩
  set n := P.card
  obtain ⟨G, _, φ, hcol, hbranch⟩ := irreducible_cubic_group_law F hF
  -- Smooth points of P on F
  set Psm := P.filter (fun p => vanishesCubic F p ∧ ¬ IsSingularCubic F p)
  have hPsm_sdiff : (P \ Psm).card ≤ C + 1 := by
    have hsub : P \ Psm ⊆ P.filter (fun p => ¬ vanishesCubic F p) ∪ P.filter (fun p => IsSingularCubic F p) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hv : vanishesCubic F p
      · right; refine ⟨hp.1, ?_⟩
        by_contra hns; exact hp.2 (Finset.mem_filter.mpr ⟨hp.1, hv, hns⟩)
      · left; exact ⟨hp.1, hv⟩
    have hsing : (P.filter (fun p => IsSingularCubic F p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      exact at_most_one_singular_point F hF (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    calc (P \ Psm).card
      _ ≤ (P.filter (fun p => ¬ vanishesCubic F p) ∪ P.filter (fun p => IsSingularCubic F p)).card :=
          Finset.card_le_card hsub
      _ ≤ (P.filter (fun p => ¬ vanishesCubic F p)).card + (P.filter (fun p => IsSingularCubic F p)).card :=
          Finset.card_union_le _ _
      _ ≤ C + 1 := by omega
  have hPsm_sub : Psm ⊆ P := Finset.filter_subset _ _
  have hPsm_add : (P \ Psm).card + Psm.card = n := Finset.card_sdiff_add_card_eq_card hPsm_sub
  -- Pull back Psm to A ⊆ G
  let A : Finset G := Psm.attach.image (fun p => φ.symm ⟨p.1, (Finset.mem_filter.mp p.2).2.1, (Finset.mem_filter.mp p.2).2.2⟩)
  have hA_mem : ∀ u : G, u ∈ A ↔ (φ u).1 ∈ Psm := by
    intro u; simp only [A, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, rfl⟩; simp [hp]
    · intro h; exact ⟨(φ u).1, h, by simp⟩
  have hA_card : A.card = Psm.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro p1 p2 h; exact Subtype.ext (congrArg (fun q : SmoothCubicPoints F => q.1) (φ.symm.injective h))
  let Cneg : Finset G := A.image (fun u => -u)
  have hCneg_card : Cneg.card = A.card := Finset.card_image_of_injective A neg_injective
  have hCneg_mem : ∀ w : G, w ∈ Cneg ↔ -w ∈ A := by
    intro w; simp only [Cneg, Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, neg_neg]; exact hu, fun h => ⟨-w, h, neg_neg w⟩⟩
  -- Bound bad pairs (u, v) ∈ A × A with u + v ∉ Cneg
  let badPairs := (A ×ˢ A).filter (fun uv => uv.1 + uv.2 ∉ Cneg)
  have hbad_le : badPairs.card ≤ K' * n := by
    let B1 := (A ×ˢ A).filter (fun uv => uv.1 = uv.2)
    let B2 := (A ×ˢ A).filter (fun uv => uv.2 = -(2 • uv.1))
    let B3 := (A ×ˢ A).filter (fun uv => uv.1 = -(2 • uv.2))
    let B4 := badPairs.filter (fun uv => uv.1 ≠ uv.2 ∧ uv.2 ≠ -(2 • uv.1) ∧ uv.1 ≠ -(2 • uv.2))
    have hB1 : B1.card ≤ A.card := Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p1 hp1 p2 hp2 h => Prod.ext h ((Finset.mem_filter.mp hp1).2.symm.trans (h.trans (Finset.mem_filter.mp hp2).2)))
    have hB2 : B2.card ≤ A.card := Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p1 hp1 p2 hp2 h => Prod.ext h (by rw [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2, h]))
    have hB3 : B3.card ≤ A.card := Finset.card_le_card_of_injOn Prod.snd
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      (fun p1 hp1 p2 hp2 h => Prod.ext (by rw [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2, h]) h)
    -- Every (u, v) ∈ B4 gives an ordinary line of Psm
    have hB4_ord : ∀ uv ∈ B4, join (φ uv.1).1 (φ uv.2).1 ∈ ordinaryLines Psm := by
      intro uv huv
      obtain ⟨hbp, hne, hne2, hne3⟩ := Finset.mem_filter.mp huv
      obtain ⟨hprod, hnot⟩ := Finset.mem_filter.mp hbp
      obtain ⟨huA, hvA⟩ := Finset.mem_product.mp hprod
      have hne_pt : (φ uv.1).1 ≠ (φ uv.2).1 := fun h => hne (φ.injective (Subtype.ext h))
      rw [ordinaryLines, Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨((φ uv.1).1, (φ uv.2).1),
        Finset.mem_offDiag.mpr ⟨(hA_mem _).mp huA, (hA_mem _).mp hvA, hne_pt⟩, rfl⟩, ?_⟩
      have hlp : linePoints Psm (join (φ uv.1).1 (φ uv.2).1) = {(φ uv.1).1, (φ uv.2).1} := by
        ext q; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hqPsm, hqinc⟩
          by_contra hqne
          push Not at hqne
          set w : G := φ.symm ⟨q, (Finset.mem_filter.mp hqPsm).2⟩
          have hφw : (φ w).1 = q := by simp [w]
          have hwu : w ≠ uv.1 := fun h => hqne.1 (by rw [← hφw, h])
          have hwv : w ≠ uv.2 := fun h => hqne.2 (by rw [← hφw, h])
          have hcol3 : collinear3 (φ uv.1).1 (φ uv.2).1 (φ w).1 :=
            ⟨join (φ uv.1).1 (φ uv.2).1, incident_join_left hne_pt, incident_join_right hne_pt, hφw ▸ hqinc⟩
          have hsum0 : uv.1 + uv.2 + w = 0 := (hcol uv.1 uv.2 w hne hwu.symm hwv.symm).mp hcol3
          have hw_eq : w = -(uv.1 + uv.2) := eq_neg_of_add_eq_zero_right hsum0
          have hwA : w ∈ A := (hA_mem w).mpr (hφw ▸ hqPsm)
          exact hnot ((hCneg_mem _).mpr (hw_eq ▸ hwA))
        · rintro (rfl | rfl)
          · exact ⟨(hA_mem _).mp huA, incident_join_left hne_pt⟩
          · exact ⟨(hA_mem _).mp hvA, incident_join_right hne_pt⟩
      rw [hlp, Finset.card_pair hne_pt]
    have hB4_le : B4.card ≤ 2 * (ordinaryLines Psm).card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter B4 (ordinaryLines Psm) (fun uv => join (φ uv.1).1 (φ uv.2).1)
      rw [Finset.filter_true_of_mem hB4_ord] at hfib
      rw [← hfib]
      calc ∑ l ∈ ordinaryLines Psm, (B4.filter (fun uv => join (φ uv.1).1 (φ uv.2).1 = l)).card
        _ ≤ ∑ _l ∈ ordinaryLines Psm, 2 := Finset.sum_le_sum fun l hl => by
            have hlp2 : (linePoints Psm l).card = 2 := (Finset.mem_filter.mp hl).2
            have hinj : Set.InjOn (fun uv : G × G => ((φ uv.1).1, (φ uv.2).1))
                ((B4.filter (fun uv => join (φ uv.1).1 (φ uv.2).1 = l) : Finset (G × G)) : Set (G × G)) := by
              intro a _ b _ h
              exact Prod.ext (φ.injective (Subtype.ext (Prod.mk.inj h).1)) (φ.injective (Subtype.ext (Prod.mk.inj h).2))
            have hmaps : ∀ uv ∈ B4.filter (fun uv => join (φ uv.1).1 (φ uv.2).1 = l),
                ((φ uv.1).1, (φ uv.2).1) ∈ (linePoints Psm l).offDiag := by
              intro uv huv
              obtain ⟨huvB4, hjl⟩ := Finset.mem_filter.mp huv
              obtain ⟨hbp, hne, _, _⟩ := Finset.mem_filter.mp huvB4
              obtain ⟨huA, hvA⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hbp).1
              have hne_pt : (φ uv.1).1 ≠ (φ uv.2).1 := fun h => hne (φ.injective (Subtype.ext h))
              exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨(hA_mem _).mp huA, hjl ▸ incident_join_left hne_pt⟩,
                Finset.mem_filter.mpr ⟨(hA_mem _).mp hvA, hjl ▸ incident_join_right hne_pt⟩, hne_pt⟩
            have hle := Finset.card_le_card_of_injOn _ hmaps hinj
            rw [Finset.offDiag_card, hlp2] at hle; omega
        _ = 2 * (ordinaryLines Psm).card := by simp [mul_comm]
    have hcov : badPairs ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
      intro uv huv
      by_cases h1 : uv.1 = uv.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huv).1, h1⟩)))
      · by_cases h2 : uv.2 = -(2 • uv.1)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huv).1, h2⟩)))
        · by_cases h3 : uv.1 = -(2 • uv.2)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huv).1, h3⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huv, h1, h2, h3⟩)
    have hord_sm := ordinaryLines_subset_le hPsm_sub
    have hord_sm' : (ordinaryLines Psm).card ≤ n + (C + 1) * n := by
      have h1 : (P \ Psm).card * Psm.card ≤ (C + 1) * n :=
        Nat.mul_le_mul hPsm_sdiff (Finset.card_le_card hPsm_sub)
      omega
    have hsum := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
    have hAn : A.card ≤ n := by omega
    have : badPairs.card ≤ 3 * n + 2 * (n + (C + 1) * n) := by omega
    have hK'eq : 3 * n + 2 * (n + (C + 1) * n) = K' * n := by dsimp only [K']; ring
    omega
  -- Apply almost_group_triples to (A, A, Cneg)
  have hK'1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (by dsimp only [K']; omega : 1 ≤ K')
  have hK'n : (K' : ℝ) ≤ (1 / 10000 : ℝ) * (n : ℝ) := by
    have : 10000 * K' ≤ n := by omega
    have hR : (10000 : ℝ) * (K' : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith only [hR]
  have hAlo : (n : ℝ) - (K' : ℝ) ≤ A.card := by
    have : n ≤ A.card + K' := by dsimp only [K']; omega
    have hR : (n : ℝ) ≤ (A.card : ℝ) + (K' : ℝ) := by exact_mod_cast this
    linarith only [hR]
  have hAhi : (A.card : ℝ) ≤ (n : ℝ) + (K' : ℝ) := by
    have : A.card ≤ n + K' := by omega
    exact_mod_cast this
  have hClo : (n : ℝ) - (K' : ℝ) ≤ Cneg.card := by rw [hCneg_card]; exact hAlo
  have hChi : (Cneg.card : ℝ) ≤ (n : ℝ) + (K' : ℝ) := by rw [hCneg_card]; exact hAhi
  have hbadR : (badPairs.card : ℝ) ≤ (K' : ℝ) * (n : ℝ) := by exact_mod_cast hbad_le
  obtain ⟨H, x, y, hH0, hHsub, hsdA, hsdB, hsdC⟩ :=
    almost_group_triples hK'1 hK'n hAlo hAhi hAlo hAhi hClo hChi hbadR
  -- Convert symmDiff bounds to Nat
  have hsdA_nat : (symmDiff A (H.image (x + ·))).card ≤ 4000 * K' := by
    exact_mod_cast hsdA
  have hsdB_nat : (symmDiff A (H.image (y + ·))).card ≤ 4000 * K' := by
    exact_mod_cast hsdB
  have hsdC_nat : (symmDiff Cneg (H.image (x + y + ·))).card ≤ 4000 * K' := by
    exact_mod_cast hsdC
  have hH_card_ge : n ≤ H.card + 4001 * K' := by
    have h1 : A.card ≤ (H.image (x + ·)).card + (symmDiff A (H.image (x + ·))).card := by
      have hs : A ⊆ H.image (x + ·) ∪ symmDiff A (H.image (x + ·)) := fun a ha => by
        by_cases h : a ∈ H.image (x + ·)
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, h⟩))
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective H (add_right_injective x)] at h1
    dsimp only [K'] at *; omega
  -- Rule out branch (a): H.card > 2
  rcases hbranch with hfin2 | ⟨h3tor, hdual⟩
  · exfalso
    let Hsub := finsetAddSubgroup H hH0 hHsub
    letI : Fintype Hsub := Finset.fintypeCoeSort H
    have hcard_eq : Fintype.card Hsub = H.card := Fintype.card_coe H
    have hle2 := @hfin2 Hsub _
    omega
  -- Show H + x = H + y and 3 • x ∈ H
  have hxy_inter : (H.image (x + ·) ∩ H.image (y + ·)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : A ⊆ symmDiff A (H.image (x + ·)) ∪ symmDiff A (H.image (y + ·)) := fun a ha => by
      by_cases hx : a ∈ H.image (x + ·)
      · have hy : a ∉ H.image (y + ·) := fun hy => by
          have : a ∈ H.image (x + ·) ∩ H.image (y + ·) := Finset.mem_inter.mpr ⟨hx, hy⟩
          rw [hemp] at this; exact Finset.notMem_empty a this
        exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hy⟩))
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hx⟩))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    dsimp only [K'] at *; omega
  obtain ⟨z1, hz1⟩ := hxy_inter
  obtain ⟨hcos_xy, hxy_H⟩ := coset_eq_of_mem_inter hH0 hHsub (Finset.mem_inter.mp hz1).1 (Finset.mem_inter.mp hz1).2
  have h3x_inter : ∃ a ∈ A, a ∈ H.image (x + ·) ∧ -a ∈ H.image (x + y + ·) := by
    by_contra hnone
    push Not at hnone
    have hsub : A ⊆ symmDiff A (H.image (x + ·)) ∪ (symmDiff Cneg (H.image (x + y + ·))).image (-·) := fun a ha => by
      by_cases hx : a ∈ H.image (x + ·)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-a,
          Finset.mem_symmDiff.mpr (Or.inl ⟨(hCneg_mem _).mpr (by simpa using ha), hnone a ha hx⟩), neg_neg a⟩)
      · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hx⟩))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ neg_injective] at hle
    dsimp only [K'] at *; omega
  obtain ⟨a0, _, ha0_1, ha0_2⟩ := h3x_inter
  obtain ⟨h1, hh1, h1eq⟩ := Finset.mem_image.mp ha0_1
  obtain ⟨h2, hh2, h2eq⟩ := Finset.mem_image.mp ha0_2
  have h3x_H : 3 • x ∈ H := by
    have hsum_neg : (x + h1) + (x + y + h2) = 0 := by rw [h1eq, h2eq, add_neg_cancel]
    have hneg_h1 : -h1 ∈ H := by simpa using hHsub 0 hH0 h1 hh1
    have hneg_h2 : -h2 ∈ H := by simpa using hHsub 0 hH0 h2 hh2
    have h2xy : 2 • x + y ∈ H := by
      have : 2 • x + y = -h1 - h2 := by
        have h' := sub_eq_zero.mpr hsum_neg
        rw [← sub_eq_zero]; convert h' using 1; abel
      rw [this]; exact hHsub (-h1) hneg_h1 h2 hh2
    have h3eq : 3 • x = (2 • x + y) + (x - y) := by abel
    rw [h3eq]
    have hneg_xy : -(x - y) ∈ H := by simpa using hHsub 0 hH0 (x - y) hxy_H
    convert hHsub (2 • x + y) h2xy (-(x - y)) hneg_xy using 1; abel
  -- Lemma 8.1: count tangent ordinary lines from Good ⊆ H + x
  let Hx := H.image (x + ·)
  have hHx_closed : ∀ u ∈ Hx, -(2 • u) ∈ Hx := by
    intro u hu
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_image.mpr ⟨-(2 • h) - 3 • x, ?_, by abel⟩
    have hnh : -h ∈ H := by simpa using hHsub 0 hH0 h hh
    have h2h : -(2 • h) ∈ H := by
      have : -(2 • h) = -h - h := by abel
      rw [this]; exact hHsub (-h) hnh h hh
    exact hHsub (-(2 • h)) h2h (3 • x) h3x_H
  let M := Hx \ A
  have hM_card : M.card ≤ 4000 * K' :=
    (Finset.card_le_card fun u hu => Finset.mem_symmDiff.mpr (Or.inr ⟨(Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩)).trans hsdA_nat
  let Bad1 := M
  let Bad2 := Hx.filter (fun u => u = -(2 • u))
  let Bad3 := Hx.filter (fun u => u ≠ -(2 • u) ∧ -(2 • u) ∈ M)
  let Bad4 := Hx.filter (fun u => u ≠ -(2 • u) ∧ ∃ p ∈ P \ Psm, incident p (join (φ u).1 (φ (-(2 • u))).1))
  have hBad2 : Bad2.card ≤ 9 := by
    let S2 := H.filter (fun h => 3 • h + 3 • x = 0)
    have hle : Bad2.card ≤ S2.card := Finset.card_le_card_of_injOn (fun u => u - x)
      (fun u hu => by
        obtain ⟨huHx, hueq⟩ := Finset.mem_filter.mp hu
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp huHx
        refine Finset.mem_filter.mpr ⟨by simpa using hh, ?_⟩
        have h3u : 3 • (x + h) = 0 := by
          have : 3 • (x + h) = (x + h) - (-(2 • (x + h))) := by abel
          rw [this, ← hueq, sub_self]
        have heq : 3 • (x + h - x) + 3 • x = 3 • (x + h) := by abel
        rw [heq, h3u])
      (fun u1 _ u2 _ h => sub_left_injective h)
    exact hle.trans (h3tor (3 • x) S2 (fun h hh => (Finset.mem_filter.mp hh).2))
  have hBad3 : Bad3.card ≤ 6 * M.card := by
    have hsub : Bad3 ⊆ M.biUnion (fun m => Hx.filter (fun u => u ≠ -(2 • u) ∧ incident (φ m).1 (join (φ u).1 (φ (-(2 • u))).1))) := by
      intro u hu
      obtain ⟨huHx, hne, hm⟩ := Finset.mem_filter.mp hu
      have hne_pt : (φ u).1 ≠ (φ (-(2 • u))).1 := fun h => hne (φ.injective (Subtype.ext h))
      exact Finset.mem_biUnion.mpr ⟨-(2 • u), hm, Finset.mem_filter.mpr ⟨huHx, hne, incident_join_right hne_pt⟩⟩
    calc Bad3.card
      _ ≤ (M.biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ M, (Hx.filter (fun u => u ≠ -(2 • u) ∧ incident (φ m).1 (join (φ u).1 (φ (-(2 • u))).1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ M, 6 := Finset.sum_le_sum fun m _ =>
          hdual (φ m).1 _ (fun u hu => (Finset.mem_filter.mp hu).2)
      _ = 6 * M.card := by simp [mul_comm]
  have hBad4 : Bad4.card ≤ 6 * (P \ Psm).card := by
    have hsub : Bad4 ⊆ (P \ Psm).biUnion (fun p => Hx.filter (fun u => u ≠ -(2 • u) ∧ incident p (join (φ u).1 (φ (-(2 • u))).1))) := by
      intro u hu
      obtain ⟨huHx, hne, p, hp, hinc⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨huHx, hne, hinc⟩⟩
    calc Bad4.card
      _ ≤ ((P \ Psm).biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P \ Psm, (Hx.filter (fun u => u ≠ -(2 • u) ∧ incident p (join (φ u).1 (φ (-(2 • u))).1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P \ Psm, 6 := Finset.sum_le_sum fun p _ =>
          hdual p _ (fun u hu => (Finset.mem_filter.mp hu).2)
      _ = 6 * (P \ Psm).card := by simp [mul_comm]
  let Good := Hx \ (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4)
  have hGood_props : ∀ u ∈ Good, u ∈ A ∧ -(2 • u) ∈ A ∧ u ≠ -(2 • u) ∧
      ∀ p ∈ P \ Psm, ¬ incident p (join (φ u).1 (φ (-(2 • u))).1) := by
    intro u hu
    obtain ⟨huHx, hunb⟩ := Finset.mem_sdiff.mp hu
    have h1 : u ∉ Bad1 := fun h => hunb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have h2 : u ∉ Bad2 := fun h => hunb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h3 : u ∉ Bad3 := fun h => hunb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have h4 : u ∉ Bad4 := fun h => hunb (Finset.mem_union_right _ h)
    have huA : u ∈ A := by by_contra h; exact h1 (Finset.mem_sdiff.mpr ⟨huHx, h⟩)
    have hne : u ≠ -(2 • u) := fun h => h2 (Finset.mem_filter.mpr ⟨huHx, h⟩)
    have h2uA : -(2 • u) ∈ A := by
      by_contra h
      exact h3 (Finset.mem_filter.mpr ⟨huHx, hne, Finset.mem_sdiff.mpr ⟨hHx_closed u huHx, h⟩⟩)
    have hnoP : ∀ p ∈ P \ Psm, ¬ incident p (join (φ u).1 (φ (-(2 • u))).1) := fun p hp hinc =>
      h4 (Finset.mem_filter.mpr ⟨huHx, hne, p, hp, hinc⟩)
    exact ⟨huA, h2uA, hne, hnoP⟩
  have hGood_ord : ∀ u ∈ Good, join (φ u).1 (φ (-(2 • u))).1 ∈ ordinaryLines P := by
    intro u hu
    obtain ⟨huA, h2uA, hne, hnoP⟩ := hGood_props u hu
    have hne_pt : (φ u).1 ≠ (φ (-(2 • u))).1 := fun h => hne (φ.injective (Subtype.ext h))
    rw [ordinaryLines, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨((φ u).1, (φ (-(2 • u))).1),
      Finset.mem_offDiag.mpr ⟨hPsm_sub ((hA_mem _).mp huA), hPsm_sub ((hA_mem _).mp h2uA), hne_pt⟩, rfl⟩, ?_⟩
    have hlp : linePoints P (join (φ u).1 (φ (-(2 • u))).1) = {(φ u).1, (φ (-(2 • u))).1} := by
      ext q; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hqP, hqinc⟩
        have hqPsm : q ∈ Psm := by
          by_contra hnsm; exact hnoP q (Finset.mem_sdiff.mpr ⟨hqP, hnsm⟩) hqinc
        by_contra hqne; push Not at hqne
        set w : G := φ.symm ⟨q, (Finset.mem_filter.mp hqPsm).2⟩
        have hφw : (φ w).1 = q := by simp [w]
        have hwu : w ≠ u := fun h => hqne.1 (by rw [← hφw, h])
        have hw2u : w ≠ -(2 • u) := fun h => hqne.2 (by rw [← hφw, h])
        have hcol3 : collinear3 (φ u).1 (φ (-(2 • u))).1 (φ w).1 :=
          ⟨join (φ u).1 (φ (-(2 • u))).1, incident_join_left hne_pt, incident_join_right hne_pt, hφw ▸ hqinc⟩
        have hsum0 : u + -(2 • u) + w = 0 := (hcol u (-(2 • u)) w hne hwu.symm hw2u.symm).mp hcol3
        apply hwu
        have : w - u = u + -(2 • u) + w := by abel
        exact sub_eq_zero.mp (this.trans hsum0)
      · rintro (rfl | rfl)
        · exact ⟨hPsm_sub ((hA_mem _).mp huA), incident_join_left hne_pt⟩
        · exact ⟨hPsm_sub ((hA_mem _).mp h2uA), incident_join_right hne_pt⟩
    rw [hlp, Finset.card_pair hne_pt]
  have hGood_inj : Set.InjOn (fun u => join (φ u).1 (φ (-(2 • u))).1) (Good : Set G) := by
    intro u hu v hv heq
    obtain ⟨_, _, hneu, _⟩ := hGood_props u hu
    obtain ⟨_, _, hnev, _⟩ := hGood_props v hv
    have hneu_pt : (φ u).1 ≠ (φ (-(2 • u))).1 := fun h => hneu (φ.injective (Subtype.ext h))
    have hnev_pt : (φ v).1 ≠ (φ (-(2 • v))).1 := fun h => hnev (φ.injective (Subtype.ext h))
    dsimp only at heq
    by_contra huv
    have hv_in : v = -(2 • u) := by
      by_contra hv2u
      have hcol3 : collinear3 (φ u).1 (φ (-(2 • u))).1 (φ v).1 :=
        ⟨join (φ u).1 (φ (-(2 • u))).1, incident_join_left hneu_pt, incident_join_right hneu_pt,
          heq.symm ▸ incident_join_left hnev_pt⟩
      have hsum0 : u + -(2 • u) + v = 0 := (hcol u (-(2 • u)) v hneu huv (Ne.symm hv2u)).mp hcol3
      apply huv
      have : v - u = u + -(2 • u) + v := by abel
      exact (sub_eq_zero.mp (this.trans hsum0)).symm
    have h2v_in : -(2 • v) = u := by
      by_contra h2vu
      have hcol3 : collinear3 (φ u).1 (φ (-(2 • u))).1 (φ (-(2 • v))).1 :=
        ⟨join (φ u).1 (φ (-(2 • u))).1, incident_join_left hneu_pt, incident_join_right hneu_pt,
          heq.symm ▸ incident_join_right hnev_pt⟩
      have hsum0 : u + -(2 • u) + -(2 • v) = 0 := (hcol u (-(2 • u)) (-(2 • v)) hneu (Ne.symm h2vu) (hv_in ▸ hnev)).mp hcol3
      apply h2vu
      have : -(2 • v) - u = u + -(2 • u) + -(2 • v) := by abel
      exact sub_eq_zero.mp (this.trans hsum0)
    apply hneu
    have hstep : u - -(2 • u) = -(2 • v) - u := by rw [hv_in]; abel
    rw [h2v_in, sub_self] at hstep
    exact sub_eq_zero.mp hstep
  have hord_ge : Good.card ≤ (ordinaryLines P).card :=
    Finset.card_le_card_of_injOn _ (fun u hu => hGood_ord u hu) hGood_inj
  have hHx_card : Hx.card = H.card := Finset.card_image_of_injective H (add_right_injective x)
  have hGood_ge : Hx.card ≤ Good.card + (Bad1.card + Bad2.card + Bad3.card + Bad4.card) := by
    have hsub : Hx ⊆ Good ∪ (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4) := fun u hu => by
      by_cases h : u ∈ Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4).card ≤ Bad1.card + Bad2.card + Bad3.card + Bad4.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl)
    omega
  have hBad1 : Bad1.card = M.card := rfl
  dsimp only [K'] at *
  omega

end Conjectures.Goldbach.GreenTao2013
