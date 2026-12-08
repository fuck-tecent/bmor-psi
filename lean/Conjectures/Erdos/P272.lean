import Mathlib
import Conjectures.Erdos.P272.Part1
import Conjectures.Erdos.P272.Part2

/-
Task L-erdos-p272 (Erdos Problem 272, Szabo strong variant) - Proof.
Adapted from lefttosolve2/open-math-agents (https://lefttosolve.com),
PR #215818 (arxiv-2111.07595),
commit 85a445020096ff592160599bdf7f614c51004156,
file proofs/Erdos272.erdos_272.variants.szabo_strong.lean,
Copyright 2026 Guillaume Baud and the Left to Solve contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement adapted from google-deepmind/formal-conjectures,
file FormalConjectures/ErdosProblems/272.lean, commit b95b16ced8e2afdb809f0f4ce26f54d78ed680e5,
Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0.

Modifications notice (Apache-2.0 Section 4(b)):
Removed FormalConjectures dependency; split into three modules under
Conjectures.Erdos.P272; inlined Goldbach IsAP, IsArithInterSet, and
maxArithInterCard definitions matching the target statement; replaced
type-of shorthand; adapted to compiler 4.36.0; and proved the verbatim
target theorem Conjectures.Erdos.P272.
-/

namespace OMA.E272
open Finset Filter ArithmeticFunction

lemma card_gcd_shifted_intervals {N c d a1 a2 b1 b2 : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) (hd1 : 1 <= d) (hdN : d <= N) {H : Finset (Finset ℕ)} (f1 f2 : Finset ℕ -> ℕ) (hinj : Set.InjOn (fun S => (f1 S, f2 S)) (H : Set (Finset ℕ))) (h1_side : (∀ S ∈ H, a1 <= f1 S /\ f1 S <= a2 /\ a2 < c) \/ (∀ S ∈ H, c < a1 /\ a1 <= f1 S /\ f1 S <= a2)) (h2_side : ∀ S ∈ H, c < b1 /\ b1 <= f2 S /\ f2 S <= b2 /\ b2 <= N) (ha_sub : 1 <= a1 /\ a2 <= N) (hgcd : ∀ S ∈ H, Nat.gcd (distNat c (f1 S)) (distNat c (f2 S)) = d) : (H.card : ℝ) <=
     (moebius2Sum N / (d : ℝ) ^ 2) * ((Icc a1 a2).card : ℝ) * ((Icc b1 b2).card : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 2 := by
 rcases H.eq_empty_or_nonempty with rfl | ⟨S0, hS0⟩
 . simp
   have hM0 : 0 <= moebius2Sum N := by linarith [(moebius2Sum_bounds hN).1]
   have hlog : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN);positivity
 have h20 := h2_side S0 hS0;have hb12 : b1 <= b2 := le_trans h20.2.1 h20.2.2.1;have hcb1 : c < b1 := h20.1;have hb2N : b2 <= N := h20.2.2.2;have hcI := mem_Icc.mp hc
 rcases h1_side with hleft | hright
 . have h10 := hleft S0 hS0
   have ha12 : a1 <= a2 := le_trans h10.1 h10.2.1;have ha2c : a2 < c := h10.2.2
   have hle : H.card <= ((Icc (c - a2) (c - a1) ×ˢ Icc (b1 - c) (b2 - c)).filter (fun p => Nat.gcd p.1 p.2 = d)).card := by
     refine card_le_card_of_injOn (fun S => (c - f1 S, f2 S - c)) ?_ ?_
     . intro S hS
       have hSm := mem_coe.mp hS;have h1 := hleft S hSm; have h2 := h2_side S hSm
       refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩)
       dsimp only;have hg := hgcd S hSm;rw [distNat_eq_sub' (by omega), distNat_eq_sub (by omega)] at hg; exact hg
     . intro S1 hS1 S2 hS2 heq; dsimp only at heq
       have h11 := hleft S1 (mem_coe.mp hS1); have h12 := hleft S2 (mem_coe.mp hS2);have h21 := h2_side S1 (mem_coe.mp hS1); have h22 := h2_side S2 (mem_coe.mp hS2);have hf1 : c - f1 S1 = c - f1 S2 := congrArg Prod.fst heq;have hf2 : f2 S1 - c = f2 S2 - c := congrArg Prod.snd heq;exact hinj hS1 hS2 (by dsimp only; exact Prod.ext (by omega) (by omega))
   have hbd := card_gcd_rect_one_side (N := N) (d := d) hd1 hdN (a1 := c - a2) (a2 := c - a1) (b1 := b1 - c) (b2 := b2 - c) (by omega) (by have := ha_sub.1; omega) (by omega) (by omega);have hca : (Icc (c - a2) (c - a1)).card = (Icc a1 a2).card := by rw [Nat.card_Icc, Nat.card_Icc]; omega
   have hcb : (Icc (b1 - c) (b2 - c)).card = (Icc b1 b2).card := by rw [Nat.card_Icc, Nat.card_Icc]; omega
   rw [hca, hcb] at hbd;exact le_trans (by exact_mod_cast hle) hbd
 . have h10 := hright S0 hS0
   have ha12 : a1 <= a2 := le_trans h10.2.1 h10.2.2;have hca1 : c < a1 := h10.1
   have hle : H.card <= ((Icc (a1 - c) (a2 - c) ×ˢ Icc (b1 - c) (b2 - c)).filter (fun p => Nat.gcd p.1 p.2 = d)).card := by
     refine card_le_card_of_injOn (fun S => (f1 S - c, f2 S - c)) ?_ ?_
     . intro S hS
       have hSm := mem_coe.mp hS;have h1 := hright S hSm; have h2 := h2_side S hSm
       refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩)
       dsimp only;have hg := hgcd S hSm;rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega)] at hg; exact hg
     . intro S1 hS1 S2 hS2 heq; dsimp only at heq
       have h11 := hright S1 (mem_coe.mp hS1); have h12 := hright S2 (mem_coe.mp hS2);have h21 := h2_side S1 (mem_coe.mp hS1); have h22 := h2_side S2 (mem_coe.mp hS2);have hf1 : f1 S1 - c = f1 S2 - c := congrArg Prod.fst heq;have hf2 : f2 S1 - c = f2 S2 - c := congrArg Prod.snd heq;exact hinj hS1 hS2 (by dsimp only; exact Prod.ext (by omega) (by omega))
   have hbd := card_gcd_rect_one_side (N := N) (d := d) hd1 hdN (a1 := a1 - c) (a2 := a2 - c) (b1 := b1 - c) (b2 := b2 - c) (by omega) (by have := ha_sub.2; omega) (by omega) (by omega);have hca : (Icc (a1 - c) (a2 - c)).card = (Icc a1 a2).card := by rw [Nat.card_Icc, Nat.card_Icc]; omega
   have hcb : (Icc (b1 - c) (b2 - c)).card = (Icc b1 b2).card := by rw [Nat.card_Icc, Nat.card_Icc]; omega
   rw [hca, hcb] at hbd;exact le_trans (by exact_mod_cast hle) hbd
lemma card_gcd_self_interval {N c d u v : ℕ} (hN : 1 <= N) (hd1 : 1 <= d) (hdN : d <= N) (hcu : c < u) (hvN : v <= N) {F A : Finset (Finset ℕ)} (hA_sub : A ⊆ F) (pH xH : Finset ℕ -> ℕ) (hA : ∀ S ∈ A, IsDeltaTriplet F S c (pH S) (xH S) /\ Nat.gcd (distNat c (pH S)) (distNat c (xH S)) = d /\ pH S ∈ Icc u v /\ xH S ∈ Icc u v) : (A.card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * ((Icc u v).card : ℝ) ^ 2 / 2 + 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 1 := by
 classical
 have hM_nn : 0 <= moebius2Sum N := (moebius2Sum_bounds hN).1;have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN);have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
 rcases A.eq_empty_or_nonempty with rfl | ⟨S0, hS0⟩
 . simp; positivity
 have huv : u <= v := le_trans (mem_Icc.mp (hA S0 hS0).2.2.1).1 (mem_Icc.mp (hA S0 hS0).2.2.1).2
 have hinj_xp : Set.InjOn (fun S => (xH S, pH S)) (A : Set (Finset ℕ)) := fun S1 h1 S2 h2 heq => by
   dsimp only at heq; by_contra hne;have hdt1 := (hA S1 (mem_coe.mp h1)).1; have hdt2 := (hA S2 (mem_coe.mp h2)).1
   rcases Prod.mk.inj heq with ⟨hx_eq, hp_eq⟩
   exact hdt1.2.2.2.2.2.2 S2 (hA_sub (mem_coe.mp h2)) (Ne.symm hne) ⟨hdt2.1, hp_eq ▸ hdt2.2.1, hx_eq ▸ hdt2.2.2.1⟩
 let Img1 := A.image (fun S => (pH S - c, xH S - c))
 let Img2 := A.image (fun S => (xH S - c, pH S - c))
 have hdisj : Disjoint Img1 Img2 := by
   rw [Finset.disjoint_left]; intro q h1 h2;obtain ⟨S1, hS1, rfl⟩ := mem_image.mp h1;obtain ⟨S2, hS2, heq⟩ := mem_image.mp h2;have h1I := mem_Icc.mp (hA S1 hS1).2.2.1; have h1I' := mem_Icc.mp (hA S1 hS1).2.2.2;have h2I := mem_Icc.mp (hA S2 hS2).2.2.1; have h2I' := mem_Icc.mp (hA S2 hS2).2.2.2;have he1 : xH S2 = pH S1 := by have := congrArg Prod.fst heq; omega
   have he2 : pH S2 = xH S1 := by have := congrArg Prod.snd heq; omega
   by_cases h12 : S1 = S2
   . subst h12; exact (hA S1 hS1).1.2.2.2.2.2.1 he1.symm
   . have hdt1 := (hA S1 hS1).1; have hdt2 := (hA S2 hS2).1
     exact hdt1.2.2.2.2.2.2 S2 (hA_sub hS2) (Ne.symm h12) ⟨hdt2.1, he1 ▸ hdt2.2.2.1, he2 ▸ hdt2.2.1⟩
 have hinj1 : Set.InjOn (fun S => (pH S - c, xH S - c)) (A : Set (Finset ℕ)) := fun S1 h1 S2 h2 heq => by
   dsimp only at heq;have h1I := (hA S1 (mem_coe.mp h1)).2.2; have h2I := (hA S2 (mem_coe.mp h2)).2.2;have hp : pH S1 = pH S2 := by have := congrArg Prod.fst heq; have := (mem_Icc.mp h1I.1).1; have := (mem_Icc.mp h2I.1).1; omega
   have hx : xH S1 = xH S2 := by have := congrArg Prod.snd heq; have := (mem_Icc.mp h1I.2).1; have := (mem_Icc.mp h2I.2).1; omega
   exact hinj_xp h1 h2 (Prod.ext hx hp)
 have hinj2 : Set.InjOn (fun S => (xH S - c, pH S - c)) (A : Set (Finset ℕ)) := fun S1 h1 S2 h2 heq => by
   dsimp only at heq;have h1I := (hA S1 (mem_coe.mp h1)).2.2; have h2I := (hA S2 (mem_coe.mp h2)).2.2;have hx : xH S1 = xH S2 := by have := congrArg Prod.fst heq; have := (mem_Icc.mp h1I.2).1; have := (mem_Icc.mp h2I.2).1; omega
   have hp : pH S1 = pH S2 := by have := congrArg Prod.snd heq; have := (mem_Icc.mp h1I.1).1; have := (mem_Icc.mp h2I.1).1; omega
   exact hinj_xp h1 h2 (Prod.ext hx hp)
 have hsub : Img1 ∪ Img2 ⊆ (Icc (u - c) (v - c) ×ˢ Icc (u - c) (v - c)).filter (fun p => Nat.gcd p.1 p.2 = d) := by
   intro q hq
   rcases mem_union.mp hq with h1 | h2
   . obtain ⟨S, hS, rfl⟩ := mem_image.mp h1
     have h1I := mem_Icc.mp (hA S hS).2.2.1; have h2I := mem_Icc.mp (hA S hS).2.2.2;have hg := (hA S hS).2.1; rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega)] at hg;exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hg⟩
   . obtain ⟨S, hS, rfl⟩ := mem_image.mp h2
     have h1I := mem_Icc.mp (hA S hS).2.2.1; have h2I := mem_Icc.mp (hA S hS).2.2.2;have hg := (hA S hS).2.1; rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega), Nat.gcd_comm] at hg;exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hg⟩
 have hc2 := card_le_card hsub;rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2] at hc2;have hbd := card_gcd_rect_one_side (N := N) (d := d) hd1 hdN (a1 := u - c) (a2 := v - c) (b1 := u - c) (b2 := v - c) (by omega) (by omega) (by omega) (by omega);have hceq : (Icc (u - c) (v - c)).card = (Icc u v).card := by rw [Nat.card_Icc, Nat.card_Icc]; omega
 rw [hceq] at hbd
 have hc2R : 2 * (A.card : ℝ) <= (((Icc (u - c) (v - c) ×ˢ Icc (u - c) (v - c)).filter (fun p => Nat.gcd p.1 p.2 = d)).card : ℝ) := by
   have : 2 * A.card = A.card + A.card := by omega
   rw [<- this] at hc2; exact_mod_cast hc2
 linarith [hbd, hc2R, show (moebius2Sum N / (d : ℝ) ^ 2) * ((Icc u v).card : ℝ) * ((Icc u v).card : ℝ) = 2 * ((moebius2Sum N / (d : ℝ) ^ 2) * ((Icc u v).card : ℝ) ^ 2 / 2) by ring, show 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 2 * (4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ)) by ring]
lemma thm41_step_vi_d_empty {N c q r d : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) (hcqr : c + q + r <= N) (hd1 : 1 <= d) (hdN : d <= N) {F HdR : Finset (Finset ℕ)} (hHdR_sub : HdR ⊆ F) (pH xH : Finset ℕ -> ℕ) (hHdR : ∀ S ∈ HdR, IsDeltaTriplet F S c (pH S) (xH S) /\ Nat.gcd (distNat c (pH S)) (distNat c (xH S)) = d /\ pH S ∈ Icc (c + q + 1) (c + q + r - 1) /\ xH S ∈ (Icc 1 (c + q + r - 1)).erase c) : (HdR.card : ℝ) <= (moebius2Sum N * ((r : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (r : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 + 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 12 := by
 classical
 have hM_nn : 0 <= moebius2Sum N := (moebius2Sum_bounds hN).1;have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN);have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
 by_cases hr2 : r <= 1
 . have hHdR_e : HdR = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
     have := mem_Icc.mp (hHdR S hS).2.2.1; omega
   rw [hHdR_e]; simp
   have h1 : 0 <= moebius2Sum N * ((r : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (r : ℝ) ^ 2 / 2) / (d : ℝ) ^ 2 := by
     have h2 : 0 <= (r : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (r : ℝ) ^ 2 / 2 := by
       have : (r : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (r : ℝ) ^ 2 / 2 = (r : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) ^ 2 / 2 := by ring
       rw [this]; positivity
     positivity
   have h3 : 0 <= 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by positivity
   linarith
 push Not at hr2
 have hinj_xp : ∀ A ⊆ HdR, Set.InjOn (fun S => (xH S, pH S)) (A : Set (Finset ℕ)) := by
   intro A hA S1 h1 S2 h2 heq; dsimp only at heq; by_contra hne;have hdt1 := (hHdR S1 (hA (mem_coe.mp h1))).1; have hdt2 := (hHdR S2 (hA (mem_coe.mp h2))).1
   rcases Prod.mk.inj heq with ⟨hx_eq, hp_eq⟩
   exact hdt1.2.2.2.2.2.2 S2 (hHdR_sub (hA (mem_coe.mp h2))) (Ne.symm hne) ⟨hdt2.1, hp_eq ▸ hdt2.2.1, hx_eq ▸ hdt2.2.2.1⟩
 let HC := HdR.filter (fun S => xH S < c)
 let HQ := HdR.filter (fun S => c < xH S /\ xH S <= c + q)
 let HR := HdR.filter (fun S => c + q < xH S)
 have hcov : HdR ⊆ HC ∪ (HQ ∪ HR) := fun S hS => by
   have hxe := Finset.mem_erase.mp (hHdR S hS).2.2.2
   by_cases h1 : xH S < c
   . exact mem_union_left _ (mem_filter.mpr ⟨hS, h1⟩)
   by_cases h2 : xH S <= c + q
   . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, h2⟩))
   . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega⟩))
 have hHC := card_gcd_shifted_intervals hN hc hd1 hdN (a1 := 1) (a2 := c - 1) (b1 := c + q + 1) (b2 := c + q + r - 1) xH pH (hinj_xp HC (filter_subset _ _)) (Or.inl fun S hS => ⟨(mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2).2).1,
     by have := (mem_filter.mp hS).2; omega, by have := (mem_filter.mp hS).2; omega⟩)
   (fun S hS => have h := mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.1; ⟨by omega, h.1, h.2, by omega⟩)
   ⟨le_rfl, by have := (mem_Icc.mp hc).2; omega⟩
   (fun S hS => by rw [Nat.gcd_comm]; exact (hHdR S (mem_filter.mp hS).1).2.1)
 have hHQ := card_gcd_shifted_intervals hN hc hd1 hdN (a1 := c + 1) (a2 := c + q) (b1 := c + q + 1) (b2 := c + q + r - 1) xH pH (hinj_xp HQ (filter_subset _ _)) (Or.inr fun S hS => have h := (mem_filter.mp hS).2; ⟨by omega, by omega, h.2⟩) (fun S hS => have h := mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.1; ⟨by omega, h.1, h.2, by omega⟩) ⟨by omega, by omega⟩ (fun S hS => by rw [Nat.gcd_comm]; exact (hHdR S (mem_filter.mp hS).1).2.1)
 have hHR := card_gcd_self_interval (A := HR) hN hd1 hdN (u := c + q + 1) (v := c + q + r - 1) (by omega) (by omega) ((filter_subset _ _).trans hHdR_sub) pH xH (fun S hS => ⟨(hHdR S (mem_filter.mp hS).1).1, (hHdR S (mem_filter.mp hS).1).2.1, (hHdR S (mem_filter.mp hS).1).2.2.1, mem_Icc.mpr ⟨by have := (mem_filter.mp hS).2; omega, (mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2).2).2⟩⟩);have hc1 : ((Icc 1 (c - 1)).card : ℝ) <= (c : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c - 1 + 1 - 1 <= c)
 have hc2 : ((Icc (c + 1) (c + q)).card : ℝ) <= (q : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c + q + 1 - (c + 1) <= q)
 have hc3 : ((Icc (c + q + 1) (c + q + r - 1)).card : ℝ) <= (r : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c + q + r - 1 + 1 - (c + q + 1) <= r)
 have hHdR_le : (HdR.card : ℝ) <= (HC.card : ℝ) + (HQ.card : ℝ) + (HR.card : ℝ) := by
   have h1 : HdR.card <= HC.card + HQ.card + HR.card := by
     have := le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _));omega
   exact_mod_cast h1
 have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hc1 (show 0 <= moebius2Sum N / (d : ℝ) ^ 2 by positivity)) hc3 (Nat.cast_nonneg _) (by positivity);have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hc2 (show 0 <= moebius2Sum N / (d : ℝ) ^ 2 by positivity)) hc3 (Nat.cast_nonneg _) (by positivity)
 have hm3 : (moebius2Sum N / (d : ℝ) ^ 2) * ((Icc (c + q + 1) (c + q + r - 1)).card : ℝ) ^ 2 / 2 <= (moebius2Sum N / (d : ℝ) ^ 2) * (r : ℝ) ^ 2 / 2 := by
   have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hc3 2;have := mul_le_mul_of_nonneg_left hsq (show 0 <= moebius2Sum N / (d : ℝ) ^ 2 by positivity);linarith
 have hrew : (moebius2Sum N / (d : ℝ) ^ 2) * (c : ℝ) * (r : ℝ) + (moebius2Sum N / (d : ℝ) ^ 2) * (q : ℝ) * (r : ℝ) + (moebius2Sum N / (d : ℝ) ^ 2) * (r : ℝ) ^ 2 / 2 = (moebius2Sum N * ((r : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (r : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 := by ring
 have herr : 0 <= 20 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by positivity
 linarith [hHdR_le, hHC, hHQ, hHR, hm1, hm2, hm3, hrew, herr, show 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 20 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) by ring]
lemma thm41_step_vi_d {N c q r d : ℕ} (hN : 1 <= N) (hN1000 : 1000 <= N) (hc : c ∈ Icc 1 N) (hq1 : 1 <= q) (hcqr : c + q + r <= N) (hd1 : 1 <= d) (hdN : d <= N) {F EdR HdR : Finset (Finset ℕ)} (_hF : IsWellInter N F) (hEdR_sub : EdR ⊆ F) (hHdR_sub : HdR ⊆ F) (hEdR : ∀ E0 ∈ EdR, c ∈ E0 /\ (∀ x ∈ E0, x % d = c % d) /\ (∀ x ∈ E0, ∀ y ∈ E0, ∀ z, min x y <= z -> z <= max x y -> z % d = c % d -> z ∈ E0) /\ (∃ hne : E0.Nonempty, E0.min' hne ∈ Icc 1 c /\ E0.max' hne ∈ Icc (c + q + 1) (c + q + r - 1))) (pH xH : Finset ℕ -> ℕ) (hHdR : ∀ S ∈ HdR, S ∉ EdR /\ IsDeltaTriplet F S c (pH S) (xH S) /\
     Nat.gcd (distNat c (pH S)) (distNat c (xH S)) = d /\
     pH S ∈ Icc (c + q + 1) (c + q + r - 1) /\
     xH S ∈ (Icc 1 (c + q + r - 1)).erase c) :
   ∃ sd : ℕ, sd <= r /\ (EdR.card : ℝ) + (HdR.card : ℝ) <= ((c : ℝ) * ((r : ℝ) - (sd : ℝ)) + moebius2Sum N * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 + 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 12 := by
 classical
 have hM_nn : 0 <= moebius2Sum N := (moebius2Sum_bounds hN).1
 have hM_le1 : moebius2Sum N <= 1 := by
   have hZ := (zeta2Sum_bounds (by omega : 100 <= N)).1;have hMZ := (abs_le.mp (moebius2Sum_mul_zeta2Sum_approx hN)).2
   have hsq : (20 : ℝ) <= Real.sqrt N := by
     rw [<- Real.sqrt_sq (by norm_num : (0 : ℝ) <= 20)];exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 400 <= N))
   have hdiv : 7 / Real.sqrt N <= 7 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq;nlinarith
 have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN);have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hinj_xp : ∀ A ⊆ HdR, Set.InjOn (fun S => (xH S, pH S)) (A : Set (Finset ℕ)) := by
   intro A hA S1 h1 S2 h2 heq; dsimp only at heq;by_contra hne;have hdt1 := (hHdR S1 (hA (mem_coe.mp h1))).2.1;have hdt2 := (hHdR S2 (hA (mem_coe.mp h2))).2.1;have hp_eq : pH S1 = pH S2 := congrArg Prod.snd heq;have hx_eq : xH S1 = xH S2 := congrArg Prod.fst heq;exact hdt1.2.2.2.2.2.2 S2 (hHdR_sub (hA (mem_coe.mp h2))) (Ne.symm hne) ⟨hdt2.1, hp_eq ▸ hdt2.2.1, hx_eq ▸ hdt2.2.2.1⟩
 have hmod_d : ∀ S ∈ HdR, pH S % d = c % d /\ xH S % d = c % d := by
   intro S hS;have hg := (hHdR S hS).2.2.1;have h1 : d ∣ distNat c (pH S) := hg ▸ Nat.gcd_dvd_left _ _;have h2 : d ∣ distNat c (xH S) := hg ▸ Nat.gcd_dvd_right _ _
   have hof : ∀ a : ℕ, d ∣ distNat c a -> a % d = c % d := fun a hdvd => by
     unfold distNat at hdvd
     rcases le_total c a with hle | hle
     . rw [max_eq_right hle, min_eq_left hle] at hdvd; exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
     . rw [max_eq_left hle, min_eq_right hle] at hdvd; exact (Nat.modEq_iff_dvd' hle).mpr hdvd
   exact ⟨hof _ h1, hof _ h2⟩
 have hself_half : ∀ (A : Finset (Finset ℕ)) (u v : ℕ), A ⊆ HdR -> c < u -> v <= N -> (∀ S ∈ A, pH S ∈ Icc u v /\ xH S ∈ Icc u v) -> (A.card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * ((Icc u v).card : ℝ) ^ 2 / 2 + 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 1 := fun A u v hA hcu hvN hmem =>
   card_gcd_self_interval hN hd1 hdN hcu hvN (hA.trans hHdR_sub) pH xH (fun S hS => ⟨(hHdR S (hA hS)).2.1, (hHdR S (hA hS)).2.2.1, (hmem S hS).1, (hmem S hS).2⟩)
 rcases EdR.eq_empty_or_nonempty with rfl | hEdR_ne
 . refine ⟨r, le_rfl, ?_⟩
   simp only [card_empty, Nat.cast_zero, zero_add, sub_self, mul_zero];exact thm41_step_vi_d_empty hN hc hcqr hd1 hdN hHdR_sub pH xH (fun S hS => (hHdR S hS).2)
 ·
   let minOf : Finset ℕ -> ℕ := fun E0 => if h : E0.Nonempty then E0.min' h else c
   let maxOf : Finset ℕ -> ℕ := fun E0 => if h : E0.Nonempty then E0.max' h else c
   obtain ⟨Emin, hEmin, hEmin_le⟩ := exists_min_image EdR minOf hEdR_ne;obtain ⟨Emax, hEmax, hEmax_ge⟩ := exists_max_image EdR maxOf hEdR_ne;obtain ⟨-, -, -, hne_min, hmin_I, -⟩ := hEdR Emin hEmin
   obtain ⟨-, -, -, hne_max, -, hmax_I⟩ := hEdR Emax hEmax
   set ymin := Emin.min' hne_min
   set rmax := Emax.max' hne_max
   have hymin_I := mem_Icc.mp hmin_I;have hrmax_I := mem_Icc.mp hmax_I;have hr2 : 2 <= r := by omega
   set yd := c - ymin
   set sd := c + q + r - rmax
   have hsd_le : sd <= r := by omega
   refine ⟨sd, hsd_le, ?_⟩
   let H_Y_RS := HdR.filter (fun S => pH S <= rmax /\ ymin <= xH S /\ xH S < c)
   let H_CY_RS := HdR.filter (fun S => pH S <= rmax /\ xH S < ymin)
   let H_C_S := HdR.filter (fun S => rmax < pH S /\ xH S < c)
   let H_QRS_S := HdR.filter (fun S => c < min (pH S) (xH S) /\ min (pH S) (xH S) <= rmax /\ rmax < max (pH S) (xH S))
   let H_S_S := HdR.filter (fun S => rmax < pH S /\ rmax < xH S)
   have hcov : HdR ⊆ H_Y_RS ∪ (H_CY_RS ∪ (H_C_S ∪ (H_QRS_S ∪ H_S_S))) := by
     intro S hS;have hxe := Finset.mem_erase.mp (hHdR S hS).2.2.2.2;have hpI := mem_Icc.mp (hHdR S hS).2.2.2.1
     by_cases hp : pH S <= rmax
     . by_cases hx : xH S < c
       . by_cases hxy : ymin <= xH S
         . exact mem_union_left _ (mem_filter.mpr ⟨hS, hp, hxy, hx⟩)
         . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, hp, by omega⟩))
       . by_cases hxr : xH S <= rmax
         . exfalso
           obtain ⟨hcE, -, hfillE, -, -, -⟩ := hEdR Emax hEmax;have hdt := (hHdR S hS).2.1; have hmd := hmod_d S hS;have hneE : Emax ≠ S := fun h => (hHdR S hS).1 (h ▸ hEmax)
           have hpE : pH S ∈ Emax := hfillE c hcE rmax (max'_mem Emax hne_max) (pH S) (by omega) (by omega) hmd.1;have hxE : xH S ∈ Emax := hfillE c hcE rmax (max'_mem Emax hne_max) (xH S) (by omega) (by omega) hmd.2;exact hdt.2.2.2.2.2.2 Emax (hEdR_sub hEmax) hneE ⟨hcE, hpE, hxE⟩
         . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, by omega, by omega⟩))))
     . by_cases hx : xH S < c
       . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hx⟩)))
       . by_cases hxr : xH S <= rmax
         . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, by omega, by omega⟩))))
         . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega, by omega⟩))))
   have hB1 : (EdR.card : ℝ) + (H_Y_RS.card : ℝ) <= ((yd : ℝ) + 1) * ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2 + 2 * (N : ℝ) / (d : ℝ) + 1 := by
     have hcor := szabo_cor_3_3 (_N := N) (c := c) (d := d) (a1 := ymin) (a2 := c) (b1 := c + q + 1) (b2 := rmax) (E := EdR) (H := H_Y_RS) hd1 (fun E0 hE0 => by
         obtain ⟨hcE, hmodE, hfillE, hne0, hmin0, hmax0⟩ := hEdR E0 hE0;have h1 : ymin <= E0.min' hne0 := by have := hEmin_le E0 hE0; dsimp only [minOf] at this; rwa [dif_pos hne_min, dif_pos hne0] at this
         have h2 : E0.max' hne0 <= rmax := by have := hEmax_ge E0 hE0; dsimp only [maxOf] at this; rwa [dif_pos hne0, dif_pos hne_max] at this
         exact ⟨hcE, hmodE, hfillE, hne0, mem_Icc.mpr ⟨h1, (mem_Icc.mp hmin0).2⟩, mem_Icc.mpr ⟨(mem_Icc.mp hmax0).1, h2⟩⟩)
       pH xH (fun S hS => by
         obtain ⟨hSH, hp, hxy, hxc⟩ := mem_filter.mp hS;have hmd := hmod_d S hSH; have hdt := (hHdR S hSH).2.1;have hpI := mem_Icc.mp (hHdR S hSH).2.2.2.1
         exact ⟨mem_Icc.mpr ⟨hxy, by omega⟩, mem_Icc.mpr ⟨hpI.1, hp⟩, hmd.2, hmd.1, fun T hTE ⟨hxT, hpT⟩ => hdt.2.2.2.2.2.2 T (hEdR_sub hTE) (fun h => (hHdR S hSH).1 (h ▸ hTE)) ⟨(hEdR T hTE).1, hpT, hxT⟩, fun T hTH hTS ⟨hxT, hpT⟩ => hdt.2.2.2.2.2.2 T (hHdR_sub (mem_filter.mp hTH).1) hTS ⟨(hHdR T (mem_filter.mp hTH).1).2.1.1, hpT, hxT⟩, hdt.2.2.1, hdt.2.1⟩)
     have hcA : ((Icc ymin c).card : ℝ) = (yd : ℝ) + 1 := by
       rw [Nat.card_Icc]; have : c + 1 - ymin = yd + 1 := by omega
       rw [this]; push_cast; ring
     have hcB : ((Icc (c + q + 1) rmax).card : ℝ) <= (r : ℝ) - (sd : ℝ) := by
       rw [Nat.card_Icc];have hnat : rmax + 1 - (c + q + 1) <= r - sd := by omega
       have hR : ((rmax + 1 - (c + q + 1) : ℕ) : ℝ) <= ((r - sd : ℕ) : ℝ) := by exact_mod_cast hnat
       rw [Nat.cast_sub hsd_le] at hR; exact hR
     have hAN : (yd : ℝ) + 1 <= (N : ℝ) := by exact_mod_cast (by omega : yd + 1 <= N)
     have hBN : (r : ℝ) - (sd : ℝ) <= (N : ℝ) := by
       have : ((r - sd : ℕ) : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : r - sd <= N)
       rwa [Nat.cast_sub hsd_le] at this
     have hprod : (((Icc ymin c).card : ℝ) / (d : ℝ) + 1) * (((Icc (c + q + 1) rmax).card : ℝ) / (d : ℝ) + 1) <= (((yd : ℝ) + 1) / (d : ℝ) + 1) * (((r : ℝ) - (sd : ℝ)) / (d : ℝ) + 1) := mul_le_mul (by rw [hcA]) (by linarith [div_le_div_of_nonneg_right hcB (le_of_lt hdpos)]) (by positivity) (by positivity);have hexp : (((yd : ℝ) + 1) / (d : ℝ) + 1) * (((r : ℝ) - (sd : ℝ)) / (d : ℝ) + 1) = ((yd : ℝ) + 1) * ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2 + (((yd : ℝ) + 1) + ((r : ℝ) - (sd : ℝ))) / (d : ℝ) + 1 := by field_simp; ring
     have hlin : (((yd : ℝ) + 1) + ((r : ℝ) - (sd : ℝ))) / (d : ℝ) <= 2 * (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hdpos);linarith [hcor, hprod, hexp, hlin]
   have hB2 : (H_CY_RS.card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * ((c : ℝ) - (yd : ℝ) - 1) * ((r : ℝ) - (sd : ℝ)) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 2 := by
     by_cases hy1 : ymin <= 1
     . have hE : H_CY_RS = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
         have := (mem_filter.mp hS).2.2;have := (mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2.2).2).1;omega
       rw [hE]; simp
       have h1 : (c : ℝ) - (yd : ℝ) - 1 = 0 := by
         have : c = yd + 1 := by omega
         have hR : (c : ℝ) = (yd : ℝ) + 1 := by exact_mod_cast this
         linarith
       rw [h1]; simp; positivity
     push Not at hy1
     have hbd := card_gcd_shifted_intervals hN hc hd1 hdN (a1 := 1) (a2 := ymin - 1) (b1 := c + q + 1) (b2 := rmax) xH pH (hinj_xp H_CY_RS (filter_subset _ _)) (Or.inl fun S hS => ⟨(mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2.2).2).1,
         by have := (mem_filter.mp hS).2.2; omega, by omega⟩)
       (fun S hS => ⟨by omega, (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).1, (mem_filter.mp hS).2.1, by omega⟩)
       ⟨le_rfl, by omega⟩ (fun S hS => by rw [Nat.gcd_comm]; exact (hHdR S (mem_filter.mp hS).1).2.2.1)
     have hcA : ((Icc 1 (ymin - 1)).card : ℝ) = (c : ℝ) - (yd : ℝ) - 1 := by
       rw [Nat.card_Icc]; have hnat : ymin - 1 + 1 - 1 + yd + 1 = c := by omega
       have hR : ((ymin - 1 + 1 - 1 : ℕ) : ℝ) + (yd : ℝ) + 1 = (c : ℝ) := by exact_mod_cast hnat
       linarith
     have hcB : ((Icc (c + q + 1) rmax).card : ℝ) <= (r : ℝ) - (sd : ℝ) := by
       rw [Nat.card_Icc]; have hnat : rmax + 1 - (c + q + 1) <= r - sd := by omega
       have hR : ((rmax + 1 - (c + q + 1) : ℕ) : ℝ) <= ((r - sd : ℕ) : ℝ) := by exact_mod_cast hnat
       rwa [Nat.cast_sub hsd_le] at hR
     rw [hcA] at hbd;have hnnA : 0 <= (c : ℝ) - (yd : ℝ) - 1 := by rw [<- hcA]; exact Nat.cast_nonneg _
     have hmul := mul_le_mul_of_nonneg_left hcB (show 0 <= (moebius2Sum N / (d : ℝ) ^ 2) * ((c : ℝ) - (yd : ℝ) - 1) by positivity);linarith
   have hB3 : (H_C_S.card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * (c : ℝ) * (sd : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 2 := by
     by_cases hsd2 : sd <= 1
     . have hE : H_C_S = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
         have := (mem_filter.mp hS).2.1;have := (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).2; omega
       rw [hE]; simp; positivity
     push Not at hsd2
     have hbd := card_gcd_shifted_intervals hN hc hd1 hdN (a1 := 1) (a2 := c - 1) (b1 := rmax + 1) (b2 := c + q + r - 1) xH pH (hinj_xp H_C_S (filter_subset _ _)) (Or.inl fun S hS => ⟨(mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2.2).2).1,
         by have := (mem_filter.mp hS).2.2; omega, by have := (mem_filter.mp hS).2.2; omega⟩)
       (fun S hS => ⟨by omega, by have := (mem_filter.mp hS).2.1; omega, (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).2, by omega⟩)
       ⟨le_rfl, by have := (mem_Icc.mp hc).2; omega⟩
       (fun S hS => by rw [Nat.gcd_comm]; exact (hHdR S (mem_filter.mp hS).1).2.2.1)
     have hcA : ((Icc 1 (c - 1)).card : ℝ) <= (c : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c - 1 + 1 - 1 <= c)
     have hcB : ((Icc (rmax + 1) (c + q + r - 1)).card : ℝ) <= (sd : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c + q + r - 1 + 1 - (rmax + 1) <= sd)
     have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hcA (show 0 <= moebius2Sum N / (d : ℝ) ^ 2 by positivity))
       hcB (Nat.cast_nonneg _) (by positivity)
     linarith
   have hB4 : (H_QRS_S.card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * ((q : ℝ) + (r : ℝ) - (sd : ℝ)) * (sd : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 2 := by
     by_cases hsd2 : sd <= 1
     . have hE : H_QRS_S = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
         have := (mem_filter.mp hS).2.2.2;have h1 := (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).2;have h2 := (mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2.2).2).2;omega
       rw [hE]; simp
       have hqrs : 0 <= (q : ℝ) + (r : ℝ) - (sd : ℝ) := by
         have : (sd : ℝ) <= (r : ℝ) := by exact_mod_cast hsd_le
         have : (0 : ℝ) <= (q : ℝ) := Nat.cast_nonneg _; linarith
       positivity
     push Not at hsd2
     have hinj_mm : Set.InjOn (fun S => (min (pH S) (xH S), max (pH S) (xH S))) (H_QRS_S : Set (Finset ℕ)) := by
       intro S1 h1 S2 h2 heq; dsimp only at heq;by_contra hne;have hdt1 := (hHdR S1 (mem_filter.mp (mem_coe.mp h1)).1).2.1;have hdt2 := (hHdR S2 (mem_filter.mp (mem_coe.mp h2)).1).2.1;have hmin_eq : min (pH S1) (xH S1) = min (pH S2) (xH S2) := congrArg Prod.fst heq;have hmax_eq : max (pH S1) (xH S1) = max (pH S2) (xH S2) := congrArg Prod.snd heq
       have hm2 : ∀ w, w = min (pH S2) (xH S2) \/ w = max (pH S2) (xH S2) -> w ∈ S2 := fun w hw => by
         rcases hw with rfl | rfl
         . rcases min_choice (pH S2) (xH S2) with h | h <;> rw [h]; exact hdt2.2.1; exact hdt2.2.2.1
         . rcases max_choice (pH S2) (xH S2) with h | h <;> rw [h]; exact hdt2.2.1; exact hdt2.2.2.1
       have hp1 : pH S1 ∈ S2 := hm2 _ (by
         rcases le_total (pH S1) (xH S1) with h | h
         . left; rw [<- hmin_eq, min_eq_left h]
         . right; rw [<- hmax_eq, max_eq_left h])
       have hx1 : xH S1 ∈ S2 := hm2 _ (by
         rcases le_total (pH S1) (xH S1) with h | h
         . right; rw [<- hmax_eq, max_eq_right h]
         . left; rw [<- hmin_eq, min_eq_right h])
       exact hdt1.2.2.2.2.2.2 S2 (hHdR_sub (mem_filter.mp (mem_coe.mp h2)).1) (Ne.symm hne) ⟨hdt2.1, hp1, hx1⟩
     have hbd := card_gcd_shifted_intervals hN hc hd1 hdN (a1 := c + 1) (a2 := rmax) (b1 := rmax + 1) (b2 := c + q + r - 1) (fun S => min (pH S) (xH S)) (fun S => max (pH S) (xH S)) hinj_mm (Or.inr fun S hS => ⟨by omega, by have := (mem_filter.mp hS).2.1; omega, (mem_filter.mp hS).2.2.1⟩) (fun S hS => ⟨by omega, by have := (mem_filter.mp hS).2.2.2; omega,
         by have h1 := (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).2
            have h2 := (mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2.2).2).2
            omega, by omega⟩)
       ⟨by omega, by omega⟩
       (fun S hS => by
         have hg := (hHdR S (mem_filter.mp hS).1).2.2.1
         rcases le_total (pH S) (xH S) with h | h
         . rwa [min_eq_left h, max_eq_right h]
         . rw [min_eq_right h, max_eq_left h, Nat.gcd_comm]; exact hg)
     have hcA : ((Icc (c + 1) rmax).card : ℝ) = (q : ℝ) + (r : ℝ) - (sd : ℝ) := by
       rw [Nat.card_Icc]; have hnat : rmax + 1 - (c + 1) + sd = q + r := by omega
       have hR : ((rmax + 1 - (c + 1) : ℕ) : ℝ) + (sd : ℝ) = (q : ℝ) + (r : ℝ) := by exact_mod_cast hnat
       linarith
     have hcB : ((Icc (rmax + 1) (c + q + r - 1)).card : ℝ) <= (sd : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c + q + r - 1 + 1 - (rmax + 1) <= sd)
     rw [hcA] at hbd;have hqrs : 0 <= (q : ℝ) + (r : ℝ) - (sd : ℝ) := by rw [<- hcA]; exact Nat.cast_nonneg _
     have hmul := mul_le_mul_of_nonneg_left hcB (show 0 <= (moebius2Sum N / (d : ℝ) ^ 2) * ((q : ℝ) + (r : ℝ) - (sd : ℝ)) by positivity);linarith
   have hB5 : (H_S_S.card : ℝ) <= (moebius2Sum N / (d : ℝ) ^ 2) * (sd : ℝ) ^ 2 / 2 + 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 1 := by
     by_cases hsd2 : sd <= 1
     . have hE : H_S_S = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
         have := (mem_filter.mp hS).2.1;have := (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).2; omega
       rw [hE]; simp; positivity
     push Not at hsd2;have hbd := hself_half H_S_S (rmax + 1) (c + q + r - 1) (filter_subset _ _) (by omega) (by omega) (fun S hS => ⟨mem_Icc.mpr ⟨by have := (mem_filter.mp hS).2.1; omega, (mem_Icc.mp (hHdR S (mem_filter.mp hS).1).2.2.2.1).2⟩, mem_Icc.mpr ⟨by have := (mem_filter.mp hS).2.2; omega, (mem_Icc.mp (Finset.mem_erase.mp (hHdR S (mem_filter.mp hS).1).2.2.2.2).2).2⟩⟩);have hcB : ((Icc (rmax + 1) (c + q + r - 1)).card : ℝ) <= (sd : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : c + q + r - 1 + 1 - (rmax + 1) <= sd)
     have hsq : ((Icc (rmax + 1) (c + q + r - 1)).card : ℝ) ^ 2 <= (sd : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcB 2;have hmul := mul_le_mul_of_nonneg_left hsq (show 0 <= moebius2Sum N / (d : ℝ) ^ 2 by positivity);linarith
   have hHdR_le : (HdR.card : ℝ) <= (H_Y_RS.card : ℝ) + (H_CY_RS.card : ℝ) + (H_C_S.card : ℝ) + (H_QRS_S.card : ℝ) + (H_S_S.card : ℝ) := by
     have h1 := le_trans (card_le_card hcov) (card_union_le _ _);have h2 := card_union_le H_CY_RS (H_C_S ∪ (H_QRS_S ∪ H_S_S));have h3 := card_union_le H_C_S (H_QRS_S ∪ H_S_S);have h4 := card_union_le H_QRS_S H_S_S;exact_mod_cast (by omega : HdR.card <= H_Y_RS.card + H_CY_RS.card + H_C_S.card + H_QRS_S.card + H_S_S.card)
   have hM_yd : ((yd : ℝ) + 1) + moebius2Sum N * ((c : ℝ) - (yd : ℝ) - 1) <= (c : ℝ) + 1 := by
     have hcy0 : 0 <= (c : ℝ) - (yd : ℝ) - 1 := by
       have h1 : 1 <= ymin := hymin_I.1; have h2 : ymin <= c := hymin_I.2;have h3 : ymin - 1 + yd + 1 = c := by omega
       have h4 : ((ymin - 1 : ℕ) : ℝ) + (yd : ℝ) + 1 = (c : ℝ) := by exact_mod_cast h3
       linarith [Nat.cast_nonneg (α := ℝ) (ymin - 1)]
     have h1 := mul_le_mul_of_nonneg_right hM_le1 hcy0;linarith [h1]
   have hrs0 : 0 <= (r : ℝ) - (sd : ℝ) := by
     have : (sd : ℝ) <= (r : ℝ) := by exact_mod_cast hsd_le
     linarith
   have hrsN : (r : ℝ) - (sd : ℝ) <= (N : ℝ) := by
     have : ((r - sd : ℕ) : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : r - sd <= N)
     rwa [Nat.cast_sub hsd_le] at this
   have hd2_ge : (d : ℝ) <= (d : ℝ) ^ 2 := by
     have h1 : (1 : ℝ) <= (d : ℝ) := by exact_mod_cast hd1
     have h2 : (1 : ℝ) * (d : ℝ) <= (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity);linarith [h2, show (d : ℝ) ^ 2 = (d : ℝ) * (d : ℝ) by ring]
   have h1_over_d2 : ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2 <= (N : ℝ) / (d : ℝ) := by
     calc ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2 <= (N : ℝ) / (d : ℝ) ^ 2 := div_le_div_of_nonneg_right hrsN (by positivity)
       _ <= (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hdpos hd2_ge
   have hcomb1 : (((yd : ℝ) + 1) * ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2) + (moebius2Sum N / (d : ℝ) ^ 2) * ((c : ℝ) - (yd : ℝ) - 1) * ((r : ℝ) - (sd : ℝ)) <= ((c : ℝ) * ((r : ℝ) - (sd : ℝ))) / (d : ℝ) ^ 2 + (N : ℝ) / (d : ℝ) := by
     have h1 : (((yd : ℝ) + 1) + moebius2Sum N * ((c : ℝ) - (yd : ℝ) - 1)) * (((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2) <= ((c : ℝ) + 1) * (((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hM_yd (by positivity)
     linarith [h1, h1_over_d2, show (((yd : ℝ) + 1) * ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2) + (moebius2Sum N / (d : ℝ) ^ 2) * ((c : ℝ) - (yd : ℝ) - 1) * ((r : ℝ) - (sd : ℝ)) = (((yd : ℝ) + 1) + moebius2Sum N * ((c : ℝ) - (yd : ℝ) - 1)) * (((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2) by ring, show ((c : ℝ) + 1) * (((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2) = (c : ℝ) * ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2 + ((r : ℝ) - (sd : ℝ)) / (d : ℝ) ^ 2 by ring]
   have hcomb2 : (moebius2Sum N / (d : ℝ) ^ 2) * (c : ℝ) * (sd : ℝ) + (moebius2Sum N / (d : ℝ) ^ 2) * ((q : ℝ) + (r : ℝ) - (sd : ℝ)) * (sd : ℝ) + (moebius2Sum N / (d : ℝ) ^ 2) * (sd : ℝ) ^ 2 / 2 = (moebius2Sum N * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 := by ring
   have hcomb3 : ((c : ℝ) * ((r : ℝ) - (sd : ℝ))) / (d : ℝ) ^ 2 + (moebius2Sum N * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 = ((c : ℝ) * ((r : ℝ) - (sd : ℝ)) + moebius2Sum N * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 := by ring
   have herr : 3 * (N : ℝ) / (d : ℝ) + 28 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) <= 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by
     have h1 : 3 * (N : ℝ) / (d : ℝ) <= 12 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) := by
       apply div_le_div_of_nonneg_right _ (le_of_lt hdpos);have h12 := mul_le_mul_of_nonneg_left (show (1 : ℝ) <= 1 + Real.log N by linarith) (show (0 : ℝ) <= 12 * (N : ℝ) by positivity);linarith [h12, Nat.cast_nonneg (α := ℝ) N]
     linarith [h1, show 12 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 28 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) by ring]
   linarith only [hB1, hB2, hB3, hB4, hB5, hHdR_le, hcomb1, hcomb2, hcomb3, herr, show 2 * (N : ℝ) / (d : ℝ) + (N : ℝ) / (d : ℝ) = 3 * (N : ℝ) / (d : ℝ) by ring, show 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 8 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 4 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) = 28 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) by ring]
lemma thm41_step_ii {N c q r : ℕ} (hcqr : c + q + r <= N) {F Sfam P1 HXQ : Finset (Finset ℕ)} (hF : IsWellInter N F) (hSfam_sub : Sfam ⊆ F) (hP1_sub : P1 ⊆ F) (hHXQ_sub : HXQ ⊆ Sfam) (hP1 : ∀ I ∈ P1, ∃ i f, i ∈ Icc (c + 1) (c + q - 1) /\ f ∈ Icc (c + q + r + 1) N /\ I = Icc i f) (pH xH : Finset ℕ -> ℕ) (hHXQ : ∀ S ∈ HXQ, xH S ∈ Icc (c + 1) (c + q - 1) /\ pH S ∈ Icc (c + q + r + 1) N /\ IsDeltaTriplet F S c (pH S) (xH S) /\ ¬ (∀ w, min c (min (pH S) (xH S)) <= w -> w <= max c (max (pH S) (xH S)) ->
       w % Nat.gcd (distNat c (pH S)) (distNat c (xH S)) = c % Nat.gcd (distNat c (pH S)) (distNat c (xH S)) -> w ∈ S) /\
     ∀ a ∈ S, ∀ b ∈ S, c + q + r < a -> b <= c + q + r -> distNat a b < distNat (pH S) (xH S) -> ¬ IsDeltaTriplet Sfam S c a b) :
   (P1.card : ℝ) + (HXQ.card : ℝ) <= (q : ℝ) * ((N - (c + q + r) : ℕ) : ℝ) + 4 * (N : ℝ) := by
 classical
 let Q := Icc (c + 1) (c + q - 1)
 let X := Icc (c + q + r + 1) N
 let Jof : Finset ℕ -> Finset ℕ := fun S => S.filter (fun w => xH S <= w /\ w <= pH S)
 let Hhat := HXQ.filter (fun S => (Jof S).card <= 2)
 let Hbar := HXQ.filter (fun S => ¬ APSet (Jof S))
 have hcovH : HXQ ⊆ Hhat ∪ Hbar := by
   intro S hS
   by_cases h2 : (Jof S).card <= 2
   . exact mem_union_left _ (mem_filter.mpr ⟨hS, h2⟩)
   by_cases hnot : ¬ APSet (Jof S)
   . exact mem_union_right _ (mem_filter.mpr ⟨hS, hnot⟩)
   push Not at hnot h2; exfalso;obtain ⟨hxQ, hpX, hdt, hnofill, hopt⟩ := hHXQ S hS;have hxI := mem_Icc.mp hxQ; have hpI := mem_Icc.mp hpX;have hxJ : xH S ∈ Jof S := mem_filter.mpr ⟨hdt.2.2.1, le_rfl, by omega⟩;have hpJ : pH S ∈ Jof S := mem_filter.mpr ⟨hdt.2.1, by omega, le_rfl⟩
   let JX := (Jof S).filter (fun w => c + q + r < w)
   let JQR := (Jof S).filter (fun w => w <= c + q + r)
   have hJX_ne : JX.Nonempty := ⟨pH S, mem_filter.mpr ⟨hpJ, by omega⟩⟩;have hJQR_ne : JQR.Nonempty := ⟨xH S, mem_filter.mpr ⟨hxJ, by omega⟩⟩
   set a := JX.min' hJX_ne; set b := JQR.max' hJQR_ne
   have haJX := min'_mem JX hJX_ne; have hbJQR := max'_mem JQR hJQR_ne;have haJ := (mem_filter.mp haJX).1; have ha_gt := (mem_filter.mp haJX).2;have hbJ := (mem_filter.mp hbJQR).1; have hb_le := (mem_filter.mp hbJQR).2;have haS := (mem_filter.mp haJ).1; have haB := (mem_filter.mp haJ).2;have hbS := (mem_filter.mp hbJ).1; have hbB := (mem_filter.mp hbJ).2
   have hno_btw : ∀ w ∈ S, ¬ (b < w /\ w < a) := by
     intro w hw ⟨h1, h2⟩;have hwJ : w ∈ Jof S := mem_filter.mpr ⟨hw, by omega, by omega⟩
     by_cases hwr : w <= c + q + r
     . have := le_max' JQR w (mem_filter.mpr ⟨hwJ, hwr⟩); omega
     . have := min'_le JX w (mem_filter.mpr ⟨hwJ, by omega⟩); omega
   have hlt_dist : distNat a b < distNat (pH S) (xH S) := by
     rw [distNat_eq_sub' (by omega), distNat_eq_sub' (by omega)];by_contra hge;have ha_eq : a = pH S := by omega
     have hb_eq : b = xH S := by omega
     have hsub2 : Jof S ⊆ {xH S, pH S} := fun w hw => by
       have hwB := (mem_filter.mp hw).2; have hwS := (mem_filter.mp hw).1
       by_cases h1 : w = xH S; · simp [h1]
       by_cases h2 : w = pH S; · simp [h2]
       exact absurd ⟨by omega, by omega⟩ (hno_btw w hwS)
     have := le_trans (card_le_card hsub2) card_le_two; omega
   have hnotdt : ¬ IsDeltaTriplet Sfam S c a b := hopt a haS b hbS ha_gt hb_le hlt_dist;have hnu := nu_triplet_fill (isWellInter_subset hF hSfam_sub) (hHXQ_sub hS) hdt.1 haS hbS (by omega) (by omega) (by omega) hnotdt
   set g := Nat.gcd (distNat c a) (distNat c b)
   have hg_pos : 1 <= g := hnu.1
   have hg_dvd_ab : g ∣ a - b := by
     have h1 : g ∣ a - c := by rw [<- distNat_eq_sub (by omega)]; exact Nat.gcd_dvd_left _ _
     have h2 : g ∣ b - c := by rw [<- distNat_eq_sub (by omega)]; exact Nat.gcd_dvd_right _ _
     have : a - b = (a - c) - (b - c) := by omega
     rw [this]; exact Nat.dvd_sub h1 h2
   have hg_eq : g = a - b := by
     have hle := Nat.le_of_dvd (by omega) hg_dvd_ab;by_contra hne
     have hbg_mod : (b + g) % g = c % g := by
       have h2 : g ∣ b - c := by rw [<- distNat_eq_sub (by omega)]; exact Nat.gcd_dvd_right _ _
       obtain ⟨t, ht⟩ := h2; have : b + g = c + g * (t + 1) := by rw [mul_add, mul_one]; omega
       rw [this, Nat.add_mul_mod_self_left]
     have hbgS : b + g ∈ S := hnu.2.2.2 (b + g) (by omega) (by omega) hbg_mod;exact hno_btw (b + g) hbgS ⟨by omega, by omega⟩
   obtain ⟨dJ, hdJ1, -, -, hJmem, -⟩ := apSet_canonical hnot (by omega);have haJm := (hJmem a).mp haJ; have hbJm := (hJmem b).mp hbJ;have hdJ_dvd : dJ ∣ a - b := (Nat.modEq_iff_dvd' (by omega)).mp (haJm.2.2.trans hbJm.2.2.symm).symm
   have hdJ_eq : dJ = g := by
     have hle := Nat.le_of_dvd (by omega) hdJ_dvd;by_contra hne;have hbdJ : b + dJ ∈ Jof S := (hJmem (b + dJ)).mpr ⟨by omega, by omega, by rw [Nat.add_mod_right]; exact hbJm.2.2⟩;exact hno_btw (b + dJ) (mem_filter.mp hbdJ).1 ⟨by omega, by omega⟩
   rw [hdJ_eq] at hJmem haJm hbJm
   have hcm_a : a % g = c % g := by
     have h1 : g ∣ a - c := by rw [<- distNat_eq_sub (by omega)]; exact Nat.gcd_dvd_left _ _
     exact ((Nat.modEq_iff_dvd' (by omega)).mpr h1).symm
   have hJg : ∀ w, xH S <= w -> w <= pH S -> w % g = c % g -> w ∈ S := fun w hw1 hw2 hwm =>
     (mem_filter.mp ((hJmem w).mpr ⟨le_trans ((hJmem _).mp hxJ).1 hw1, le_trans hw2 ((hJmem _).mp hpJ).2.1, hwm.trans (hcm_a.symm.trans haJm.2.2)⟩)).1
   have hgx : g ∣ distNat c (xH S) := by
     rw [distNat_eq_sub (by omega)];exact (Nat.modEq_iff_dvd' (by omega)).mp ((((hJmem _).mp hxJ).2.2.trans haJm.2.2.symm).trans hcm_a).symm
   have hgp : g ∣ distNat c (pH S) := by
     rw [distNat_eq_sub (by omega)];exact (Nat.modEq_iff_dvd' (by omega)).mp ((((hJmem _).mp hpJ).2.2.trans haJm.2.2.symm).trans hcm_a).symm
   have hg_dvd_gcd : g ∣ Nat.gcd (distNat c (pH S)) (distNat c (xH S)) := Nat.dvd_gcd hgp hgx;apply hnofill; intro w hw1 hw2 hwm
   have hwm_g : w % g = c % g := by
     obtain ⟨t, ht⟩ := hg_dvd_gcd; rw [ht] at hwm;have := congrArg (· % g) hwm; rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at this
   by_cases hwa : w <= a
   . exact hnu.2.2.2 w (by omega) (by omega) hwm_g
   . exact hJg w (by omega) (by omega) hwm_g
 let P1i : ℕ -> Finset (Finset ℕ) := fun i => P1.filter (fun I => ∃ f, I = Icc i f)
 let Hhati : ℕ -> Finset (Finset ℕ) := fun i => Hhat.filter (fun S => xH S = i)
 let Hbari : ℕ -> Finset (Finset ℕ) := fun i => Hbar.filter (fun S => xH S = i)
 have hpH_inj : ∀ i, Set.InjOn pH ((Hhati i ∪ Hbari i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
   intro i S1 h1 S2 h2 heq; by_contra hne;have hS1 : S1 ∈ HXQ /\ xH S1 = i := by rcases mem_union.mp (mem_coe.mp h1) with h | h <;> exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
   have hS2 : S2 ∈ HXQ /\ xH S2 = i := by rcases mem_union.mp (mem_coe.mp h2) with h | h <;> exact ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
   have hdt1 := (hHXQ S1 hS1.1).2.2.1; have hdt2 := (hHXQ S2 hS2.1).2.2.1;exact hdt1.2.2.2.2.2.2 S2 (hSfam_sub (hHXQ_sub hS2.1)) (Ne.symm hne) ⟨hdt2.1, heq ▸ hdt2.2.1, (hS1.2.trans hS2.2.symm) ▸ hdt2.2.2.1⟩
 have hP1i_inj : ∀ i, Set.InjOn (fun I : Finset ℕ => if h : I.Nonempty then I.max' h else 0) (P1i i : Set (Finset ℕ)) := by
   intro i I1 h1 I2 h2 heq; dsimp only at heq;obtain ⟨hI1P, f1, h1eq⟩ := mem_filter.mp (mem_coe.mp h1);obtain ⟨hI2P, f2, h2eq⟩ := mem_filter.mp (mem_coe.mp h2);obtain ⟨i1, f1', hi1, hf1, h1'⟩ := hP1 I1 hI1P;obtain ⟨i2, f2', hi2, hf2, h2'⟩ := hP1 I2 hI2P;have hne1 : I1.Nonempty := ⟨i1, h1'.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hi1; have := mem_Icc.mp hf1; omega⟩⟩;have hne2 : I2.Nonempty := ⟨i2, h2'.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hi2; have := mem_Icc.mp hf2; omega⟩⟩
   have hif1 : i <= f1 := by
     have hm : i1 ∈ Icc i f1 := h1eq ▸ h1'.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hi1; have := mem_Icc.mp hf1; omega⟩;have := mem_Icc.mp hm; omega
   have hif2 : i <= f2 := by
     have hm : i2 ∈ Icc i f2 := h2eq ▸ h2'.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hi2; have := mem_Icc.mp hf2; omega⟩;have := mem_Icc.mp hm; omega
   have hmax1 : I1.max' hne1 = f1 := le_antisymm (mem_Icc.mp (show I1.max' hne1 ∈ Icc i f1 from h1eq ▸ max'_mem I1 hne1)).2 (le_max' I1 f1 (h1eq.symm ▸ mem_Icc.mpr ⟨hif1, le_rfl⟩));have hmax2 : I2.max' hne2 = f2 := le_antisymm (mem_Icc.mp (show I2.max' hne2 ∈ Icc i f2 from h2eq ▸ max'_mem I2 hne2)).2 (le_max' I2 f2 (h2eq.symm ▸ mem_Icc.mpr ⟨hif2, le_rfl⟩));rw [dif_pos hne1, dif_pos hne2, hmax1, hmax2] at heq; rw [h1eq, h2eq, heq]
 have htriple : ∀ i' i, i' ∈ Q -> i ∈ Q -> i' < i -> (P1i i).Nonempty -> (Hhati i').card + (P1i i).card + (Hbari i).card <= N - (c + q + r) + 1 := by
   intro i' i hi'Q hiQ hlt hPne
   let maxOf : Finset ℕ -> ℕ := fun I => if h : I.Nonempty then I.max' h else 0
   obtain ⟨Imin, hImin, hImin_le⟩ := exists_min_image (P1i i) maxOf hPne;obtain ⟨hIminP, lmin, hImin_eq⟩ := mem_filter.mp hImin
   obtain ⟨i0, f0, hi0, hf0, h0eq⟩ := hP1 Imin hIminP
   have hlmin_eq : lmin = f0 /\ i = i0 := by
     have hi0f0 : i0 <= f0 := by have := mem_Icc.mp hi0; have := mem_Icc.mp hf0; omega
     have h1 : i0 ∈ Icc i lmin := hImin_eq ▸ h0eq.symm ▸ mem_Icc.mpr ⟨le_rfl, hi0f0⟩;have h2 : f0 ∈ Icc i lmin := hImin_eq ▸ h0eq.symm ▸ mem_Icc.mpr ⟨hi0f0, le_rfl⟩;have h3 : i ∈ Icc i0 f0 := h0eq ▸ hImin_eq.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega⟩;have h4 : lmin ∈ Icc i0 f0 := h0eq ▸ hImin_eq.symm ▸ mem_Icc.mpr ⟨by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega, le_rfl⟩;have := mem_Icc.mp h1; have := mem_Icc.mp h2; have := mem_Icc.mp h3; have := mem_Icc.mp h4; omega
   have hlminX : lmin ∈ X := hlmin_eq.1 ▸ hf0;have hlminI := mem_Icc.mp hlminX
   have hpK_ex : ∃ pK, lmin < pK /\ pK <= N + 1 /\ (∀ I ∈ P1i i, ∀ f, I = Icc i f -> lmin <= f /\ f < pK) /\ (∀ S ∈ Hbari i, pK <= pH S /\ pH S <= N) := by
     have hmax_I : ∀ I ∈ P1i i, ∀ f, I = Icc i f -> lmin <= f := fun I hI f hIeq => by
       obtain ⟨hIP, -⟩ := mem_filter.mp hI;obtain ⟨ia, fa, hia, hfa, haeq⟩ := hP1 I hIP;have hneI : I.Nonempty := ⟨ia, haeq.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hia; have := mem_Icc.mp hfa; omega⟩⟩;have hneM : Imin.Nonempty := ⟨i, hImin_eq.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hiQ; omega⟩⟩;have hif : i <= f := by have hm : ia ∈ Icc i f := hIeq ▸ haeq.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hia; have := mem_Icc.mp hfa; omega⟩; have := mem_Icc.mp hm; omega
       have hm1 : I.max' hneI = f := le_antisymm (mem_Icc.mp (show I.max' hneI ∈ Icc i f from hIeq ▸ max'_mem I hneI)).2 (le_max' I f (hIeq.symm ▸ mem_Icc.mpr ⟨hif, le_rfl⟩));have hm2 : Imin.max' hneM = lmin := le_antisymm (mem_Icc.mp (show Imin.max' hneM ∈ Icc i lmin from hImin_eq ▸ max'_mem Imin hneM)).2 (le_max' Imin lmin (hImin_eq.symm ▸ mem_Icc.mpr ⟨by have := mem_Icc.mp hiQ; omega, le_rfl⟩));have := hImin_le I hI; dsimp only [maxOf] at this; rwa [dif_pos hneM, dif_pos hneI, hm1, hm2] at this
     have hAP_trunc : ∀ (I K : Finset ℕ) (f : ℕ), I ∈ P1i i -> I = Icc i f -> K ∈ Hbari i -> f < pH K := by
       intro I K f hI hIeq hK; by_contra hge; push Not at hge;obtain ⟨hKbar, hxK⟩ := mem_filter.mp hK; obtain ⟨hKHXQ, hnotAP⟩ := mem_filter.mp hKbar
       have hIK_ne : I ≠ K := fun h => by
         have hcK := (hHXQ K hKHXQ).2.2.1.1; rw [<- h, hIeq, mem_Icc] at hcK; have := mem_Icc.mp hiQ; omega
       have hAP := hF.2 I (hP1_sub (mem_filter.mp hI).1) K (hSfam_sub (hHXQ_sub hKHXQ)) hIK_ne;obtain ⟨a, d, P, hP, hP0, hmem⟩ := hAP;apply hnotAP
       refine ⟨a, d, fun n => P n /\ a + n * d <= pH K, fun n m ⟨hn, hle⟩ hmn =>
         ⟨hP n m hn hmn, by have := Nat.mul_le_mul_right d hmn; omega⟩, ?_, fun w => ?_⟩
       . refine ⟨hP0, ?_⟩
         have ha_mem : a ∈ I ∩ K := (hmem a).mpr ⟨0, hP0, by simp⟩;have haI := mem_Icc.mp (hIeq ▸ mem_of_mem_inter_left ha_mem);have hK_x : xH K ∈ I ∩ K := mem_inter.mpr ⟨hIeq.symm ▸ mem_Icc.mpr ⟨by omega, by have := mem_Icc.mp (hHXQ K hKHXQ).2.1; omega⟩, (hHXQ K hKHXQ).2.2.1.2.2.1⟩;obtain ⟨nx, hnx, hxeq⟩ := (hmem (xH K)).mp hK_x;have : a <= xH K := by omega
         have := mem_Icc.mp (hHXQ K hKHXQ).1; have := mem_Icc.mp (hHXQ K hKHXQ).2.1; omega
       . simp only [Jof, mem_filter]
         constructor
         . rintro ⟨hwK, hw1, hw2⟩
           have hwIK : w ∈ I ∩ K := mem_inter.mpr ⟨hIeq.symm ▸ mem_Icc.mpr ⟨by omega, by omega⟩, hwK⟩;obtain ⟨n, hn, rfl⟩ := (hmem w).mp hwIK; exact ⟨n, ⟨hn, hw2⟩, rfl⟩
         . rintro ⟨n, ⟨hn, hle⟩, rfl⟩
           have hwIK : a + n * d ∈ I ∩ K := (hmem _).mpr ⟨n, hn, rfl⟩;have hwI := mem_Icc.mp (hIeq ▸ mem_of_mem_inter_left hwIK);exact ⟨mem_of_mem_inter_right hwIK, by omega, hle⟩
     rcases (Hbari i).eq_empty_or_nonempty with hE | hHne
     . refine ⟨N + 1, by omega, le_rfl, fun I hI f hIeq => ⟨hmax_I I hI f hIeq, ?_⟩, fun S hS => by rw [hE] at hS; exact absurd hS (notMem_empty _)⟩
       obtain ⟨ia, fa, -, hfa, haeq⟩ := hP1 I (mem_filter.mp hI).1
       have hleN : f <= N := by
         have hm : f ∈ I := hIeq.symm ▸ mem_Icc.mpr ⟨by have := hmax_I I hI f hIeq; have := mem_Icc.mp hiQ; omega, le_rfl⟩;exact (mem_Icc.mp (hF.1 I (hP1_sub (mem_filter.mp hI).1) hm)).2
       omega
     . obtain ⟨K, hK, hKmin⟩ := exists_min_image (Hbari i) pH hHne
       have hpK_I := mem_Icc.mp (hHXQ K (mem_filter.mp (mem_filter.mp hK).1).1).2.1;exact ⟨pH K, hAP_trunc Imin K lmin hImin hImin_eq hK, by omega, fun I hI f hIeq => ⟨hmax_I I hI f hIeq, hAP_trunc I K f hI hIeq hK⟩, fun S hS => ⟨hKmin S hS, (mem_Icc.mp (hHXQ S (mem_filter.mp (mem_filter.mp hS).1).1).2.1).2⟩⟩
   obtain ⟨pK, hlmin_lt, hpK_N, hP1_rng, hHbar_rng⟩ := hpK_ex
   have hc1 : (Hhati i').card <= lmin - (c + q + r) := by
     have hle : (Hhati i').card <= (Icc (c + q + r + 1) lmin).card := by
       refine card_le_card_of_injOn pH (fun S hS => ?_) (fun S1 h1 S2 h2 heq =>
         hpH_inj i' (mem_coe.mpr (mem_union_left _ (mem_coe.mp h1))) (mem_coe.mpr (mem_union_left _ (mem_coe.mp h2))) heq)
       obtain ⟨hShat, hxS⟩ := mem_filter.mp (mem_coe.mp hS);obtain ⟨hSHXQ, hJ2⟩ := mem_filter.mp hShat;have hpI := mem_Icc.mp (hHXQ S hSHXQ).2.1
       refine mem_coe.mpr (mem_Icc.mpr ⟨hpI.1, ?_⟩)
       by_contra hgt; push Not at hgt
       have hSI : S ≠ Imin := fun h => by
         have hcS := (hHXQ S hSHXQ).2.2.1.1; rw [h, hImin_eq, mem_Icc] at hcS; have := mem_Icc.mp hiQ; omega
       obtain ⟨w, hw⟩ := wellInter_meet hF (hSfam_sub (hHXQ_sub hSHXQ)) (hP1_sub hIminP) hSI;have hwI := mem_Icc.mp (hImin_eq ▸ mem_of_mem_inter_right hw);have hwJ : w ∈ Jof S := mem_filter.mpr ⟨mem_of_mem_inter_left hw, by omega, by omega⟩;have hdt := (hHXQ S hSHXQ).2.2.1
       have hsub3 : ({xH S, w, pH S} : Finset ℕ) ⊆ Jof S := fun z hz => by
         simp only [mem_insert, mem_singleton] at hz
         rcases hz with rfl | rfl | rfl
         . exact mem_filter.mpr ⟨hdt.2.2.1, le_rfl, by omega⟩
         . exact hwJ
         . exact mem_filter.mpr ⟨hdt.2.1, by omega, le_rfl⟩
       have hc3 : ({xH S, w, pH S} : Finset ℕ).card = 3 := by rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
       have := card_le_card hsub3; omega
     rw [Nat.card_Icc] at hle; omega
   have hc2 : (P1i i).card <= pK - lmin := by
     have hle : (P1i i).card <= (Icc lmin (pK - 1)).card := by
       refine card_le_card_of_injOn (fun I : Finset ℕ => if h : I.Nonempty then I.max' h else 0) (fun I hI => ?_) (hP1i_inj i)
       obtain ⟨hIP, f, hIeq⟩ := mem_filter.mp (mem_coe.mp hI);obtain ⟨hl1, hl2⟩ := hP1_rng I (mem_coe.mp hI) f hIeq;have hneI : I.Nonempty := ⟨i, hIeq.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hiQ; omega⟩⟩;have hmaxI : I.max' hneI = f := le_antisymm (mem_Icc.mp (show I.max' hneI ∈ Icc i f from hIeq ▸ max'_mem I hneI)).2 (le_max' I f (hIeq.symm ▸ mem_Icc.mpr ⟨by have := mem_Icc.mp hiQ; omega, le_rfl⟩));exact mem_coe.mpr (by dsimp only; rw [dif_pos hneI, hmaxI]; exact mem_Icc.mpr ⟨hl1, by omega⟩)
     rw [Nat.card_Icc] at hle; omega
   have hc3 : (Hbari i).card <= N + 1 - pK := by
     have hle : (Hbari i).card <= (Icc pK N).card := by refine card_le_card_of_injOn pH (fun S hS => mem_coe.mpr (mem_Icc.mpr (hHbar_rng S (mem_coe.mp hS)))) (fun S1 h1 S2 h2 heq => hpH_inj i (mem_coe.mpr (mem_union_right _ (mem_coe.mp h1))) (mem_coe.mpr (mem_union_right _ (mem_coe.mp h2))) heq)
     rw [Nat.card_Icc] at hle; exact hle
   omega
 let Qne := Q.filter (fun i => (P1i i).Nonempty)
 let Qemp := Q.filter (fun i => ¬ (P1i i).Nonempty)
 have hP1_cov : P1 ⊆ Qne.biUnion P1i := fun I hI => by
   obtain ⟨i, f, hiQ, -, hIeq⟩ := hP1 I hI;exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hiQ, ⟨I, mem_filter.mpr ⟨hI, f, hIeq⟩⟩⟩, mem_filter.mpr ⟨hI, f, hIeq⟩⟩
 have hH_cov_i : Hhat ∪ Hbar ⊆ Q.biUnion (fun i => Hhati i ∪ Hbari i) := fun S hS => by
   rcases mem_union.mp hS with h1 | h2
   . exact mem_biUnion.mpr ⟨xH S, (hHXQ S (mem_filter.mp h1).1).1, mem_union_left _ (mem_filter.mpr ⟨h1, rfl⟩)⟩
   . exact mem_biUnion.mpr ⟨xH S, (hHXQ S (mem_filter.mp h2).1).1, mem_union_right _ (mem_filter.mpr ⟨h2, rfl⟩)⟩
 have hQemp_bd : ∀ i ∈ Qemp, (Hhati i ∪ Hbari i).card <= N - (c + q + r) := fun i _ => by
   have hle : (Hhati i ∪ Hbari i).card <= X.card := card_le_card_of_injOn pH (fun S hS => by
     rcases mem_union.mp (mem_coe.mp hS) with h | h <;>
       exact mem_coe.mpr (hHXQ S (mem_filter.mp (mem_filter.mp h).1).1).2.1) (hpH_inj i)
   rwa [Nat.card_Icc, show N + 1 - (c + q + r + 1) = N - (c + q + r) by omega] at hle
 have hQne_bd : ∑ i ∈ Qne, ((P1i i).card + (Hhati i).card + (Hbari i).card) <= Qne.card * (N - (c + q + r) + 1) + 3 * N := by
   let sl := Qne.sort (· <= ·)
   have hsl_len : sl.length = Qne.card := length_sort _;have hsl_nd : sl.Nodup := Qne.sort_nodup (· <= ·);have hsl_lt : sl.Pairwise (· < ·) := ((Qne.pairwise_sort (· <= ·)).and hsl_nd).imp fun p => lt_of_le_of_ne p.1 p.2
   have hsum_eq : ∀ f : ℕ -> ℕ, ∑ i ∈ Qne, f i = ∑ j ∈ range sl.length, f (if h : j < sl.length then sl.get ⟨j, h⟩ else 0) := fun f => by
     have h1 : Qne = (range sl.length).image (fun j => if h : j < sl.length then sl.get ⟨j, h⟩ else 0) := by
       ext x; simp only [mem_image, mem_range]
       constructor
       . intro hx; obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.mp ((mem_sort (· <= ·)).mpr hx)
         exact ⟨j, hj, dif_pos hj⟩
       . rintro ⟨j, hj, rfl⟩; rw [dif_pos hj]; exact (mem_sort (· <= ·)).mp (List.get_mem sl ⟨j, hj⟩)
     have hinj : Set.InjOn (fun j => if h : j < sl.length then sl.get ⟨j, h⟩ else 0) (range sl.length : Set ℕ) := by
       intro j1 h1 j2 h2 heq; dsimp only at heq;have hj1 := mem_range.mp (mem_coe.mp h1); have hj2 := mem_range.mp (mem_coe.mp h2);rw [dif_pos hj1, dif_pos hj2] at heq;exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hsl_nd) heq)
     conv_lhs => rw [h1, sum_image hinj]
   rcases Nat.eq_zero_or_pos Qne.card with h0 | hpos
   . rw [card_eq_zero.mp h0]; simp
   have hleN_each : ∀ i ∈ Qne, (P1i i).card <= N /\ (Hhati i).card <= N /\ (Hbari i).card <= N := fun i _ => by
     have h1 : (P1i i).card <= (Icc 1 N).card := card_le_card_of_injOn (fun I : Finset ℕ => if h : I.Nonempty then I.max' h else 0) (fun I hI => by
         obtain ⟨hIP, -, -⟩ := mem_filter.mp (mem_coe.mp hI);obtain ⟨ia, fa, hia, hfa, haeq⟩ := hP1 I hIP;have hneI : I.Nonempty := ⟨ia, haeq.symm ▸ mem_Icc.mpr ⟨le_rfl, by have := mem_Icc.mp hia; have := mem_Icc.mp hfa; omega⟩⟩
         exact mem_coe.mpr (by dsimp only; rw [dif_pos hneI]; exact hF.1 I (hP1_sub hIP) (max'_mem I hneI))) (hP1i_inj i)
     have h2 : (Hhati i).card <= X.card := card_le_card_of_injOn pH (fun S hS => mem_coe.mpr (hHXQ S (mem_filter.mp (mem_filter.mp (mem_coe.mp hS)).1).1).2.1) (fun S1 h1 S2 h2 heq => hpH_inj i (mem_coe.mpr (mem_union_left _ (mem_coe.mp h1))) (mem_coe.mpr (mem_union_left _ (mem_coe.mp h2))) heq);have h3 : (Hbari i).card <= X.card := card_le_card_of_injOn pH (fun S hS => mem_coe.mpr (hHXQ S (mem_filter.mp (mem_filter.mp (mem_coe.mp hS)).1).1).2.1) (fun S1 h1 S2 h2 heq => hpH_inj i (mem_coe.mpr (mem_union_right _ (mem_coe.mp h1))) (mem_coe.mpr (mem_union_right _ (mem_coe.mp h2))) heq)
     rw [Nat.card_Icc, Nat.add_sub_cancel] at h1; rw [Nat.card_Icc] at h2 h3; omega
   let k := sl.length
   let idx : ℕ -> ℕ := fun j => if h : j < k then sl.get ⟨j, h⟩ else 0
   have hidx_Qne : ∀ j < k, idx j ∈ Qne := fun j hj => by
     dsimp only [idx]; rw [dif_pos hj]; exact (mem_sort (· <= ·)).mp (List.get_mem sl ⟨j, hj⟩)
   have hsum_P : ∑ i ∈ Qne, (P1i i).card = ∑ j ∈ range k, (P1i (idx j)).card := hsum_eq _;have hsum_Hh : ∑ i ∈ Qne, (Hhati i).card = ∑ j ∈ range k, (Hhati (idx j)).card := hsum_eq _;have hsum_Hb : ∑ i ∈ Qne, (Hbari i).card = ∑ j ∈ range k, (Hbari (idx j)).card := hsum_eq _
   have hshift : ∑ j ∈ range k, ((P1i (idx j)).card + (Hhati (idx j)).card + (Hbari (idx j)).card) = (P1i (idx 0)).card + (Hbari (idx 0)).card + (Hhati (idx (k - 1))).card + ∑ j ∈ range (k - 1), ((Hhati (idx j)).card + (P1i (idx (j + 1))).card + (Hbari (idx (j + 1))).card) := by
     have hk1 : k = (k - 1) + 1 := by omega
     have hP_s : ∑ j ∈ range k, (P1i (idx j)).card = (P1i (idx 0)).card + ∑ j ∈ range (k - 1), (P1i (idx (j + 1))).card := by
       conv_lhs => rw [hk1, sum_range_succ']
       omega
     have hHb_s : ∑ j ∈ range k, (Hbari (idx j)).card = (Hbari (idx 0)).card + ∑ j ∈ range (k - 1), (Hbari (idx (j + 1))).card := by
       conv_lhs => rw [hk1, sum_range_succ']
       omega
     have hHh_s : ∑ j ∈ range k, (Hhati (idx j)).card = (∑ j ∈ range (k - 1), (Hhati (idx j)).card) + (Hhati (idx (k - 1))).card := by
       conv_lhs => rw [hk1, sum_range_succ]
     simp only [sum_add_distrib] at hP_s hHb_s hHh_s ⊢; omega
   have hpair_le : ∑ j ∈ range (k - 1), ((Hhati (idx j)).card + (P1i (idx (j + 1))).card + (Hbari (idx (j + 1))).card) <= (k - 1) * (N - (c + q + r) + 1) := by
     calc ∑ j ∈ range (k - 1), ((Hhati (idx j)).card + (P1i (idx (j + 1))).card + (Hbari (idx (j + 1))).card)
         <= ∑ _j ∈ range (k - 1), (N - (c + q + r) + 1) := sum_le_sum fun j hj => by
           have hjlt := mem_range.mp hj;have h1 := mem_filter.mp (hidx_Qne j (by omega));have h2 := mem_filter.mp (hidx_Qne (j + 1) (by omega))
           have hlt' : idx j < idx (j + 1) := by
             dsimp only [idx]; rw [dif_pos (by omega), dif_pos (by omega)];exact List.pairwise_iff_get.mp hsl_lt ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (by simp)
           exact htriple (idx j) (idx (j + 1)) h1.1 h2.1 hlt' h2.2
       _ = (k - 1) * (N - (c + q + r) + 1) := by rw [sum_const, card_range, smul_eq_mul]
   have h0 := hleN_each (idx 0) (hidx_Qne 0 (by omega));have hlast := hleN_each (idx (k - 1)) (hidx_Qne (k - 1) (by omega));rw [sum_add_distrib, sum_add_distrib, hsum_P, hsum_Hh, hsum_Hb, <- sum_add_distrib, <- sum_add_distrib, hshift];have hkl : k = Qne.card := hsl_len;have h1 : (k - 1) * (N - (c + q + r) + 1) <= Qne.card * (N - (c + q + r) + 1) := Nat.mul_le_mul_right _ (by omega);omega
 have hQ_part : Qne.card + Qemp.card = Q.card := by
   have hdisj : Disjoint Qne Qemp := by rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
   have hu : Qne ∪ Qemp = Q := by ext i; simp only [Qne, Qemp, mem_union, mem_filter]; tauto
   rw [<- card_union_of_disjoint hdisj, hu]
 have hQ_le : Q.card <= q := by dsimp only [Q]; rw [Nat.card_Icc]; omega
 have htot_nat : P1.card + HXQ.card <= q * (N - (c + q + r)) + 4 * N := by
   have hP1_le : P1.card <= ∑ i ∈ Qne, (P1i i).card := le_trans (card_le_card hP1_cov) card_biUnion_le
   have hHXQ_le : HXQ.card <= (∑ i ∈ Qne, ((Hhati i).card + (Hbari i).card)) + ∑ i ∈ Qemp, (Hhati i ∪ Hbari i).card := by
     have h1 := le_trans (card_le_card hcovH) (le_trans (card_le_card hH_cov_i) card_biUnion_le);have hdisj : Disjoint Qne Qemp := by rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
     have hu : Q = Qne ∪ Qemp := by ext i; simp only [Qne, Qemp, mem_union, mem_filter]; tauto
     rw [hu, sum_union hdisj] at h1;exact le_trans h1 (Nat.add_le_add_right (sum_le_sum fun i _ => card_union_le _ _) _)
   have hQemp_sum : ∑ i ∈ Qemp, (Hhati i ∪ Hbari i).card <= Qemp.card * (N - (c + q + r)) := by
     calc ∑ i ∈ Qemp, (Hhati i ∪ Hbari i).card <= ∑ _i ∈ Qemp, (N - (c + q + r)) := sum_le_sum hQemp_bd
       _ = Qemp.card * (N - (c + q + r)) := by rw [sum_const, smul_eq_mul]
   have hadd_sum : (∑ i ∈ Qne, (P1i i).card) + ∑ i ∈ Qne, ((Hhati i).card + (Hbari i).card) = ∑ i ∈ Qne, ((P1i i).card + (Hhati i).card + (Hbari i).card) := by simp only [sum_add_distrib]; omega
   have hmul_eq : Qne.card * (N - (c + q + r) + 1) + Qemp.card * (N - (c + q + r)) = Q.card * (N - (c + q + r)) + Qne.card := by
     have : Qne.card * (N - (c + q + r) + 1) = Qne.card * (N - (c + q + r)) + Qne.card := by ring
     rw [this, <- hQ_part]; ring
   have hqmul : Q.card * (N - (c + q + r)) <= q * (N - (c + q + r)) := Nat.mul_le_mul_right _ hQ_le;have hQneN : Qne.card <= N := by omega
   omega
 exact_mod_cast htot_nat
lemma card_AP_rect_endpoints {N d0 a1 a2 b1 b2 : ℕ} (hN : 1 <= N) {F A : Finset (Finset ℕ)} (hF : IsWellInter N F) (hAsub : A ⊆ F) (hd0 : d0 = 1 \/ d0 = 2) (hA : ∀ S ∈ A, 3 <= S.card /\ APSet S /\ (∃ hne : S.Nonempty, S.min' hne ∈ Icc a1 a2 /\ S.max' hne ∈ Icc b1 b2) /\ (d0 = 2 -> ¬ ∃ l r, S = Icc l r)) : (A.card : ℝ) <= ((∑ d ∈ Icc d0 N, (1 : ℝ) / (d : ℝ) ^ 2) * ((a2 + 1 - a1 : ℕ) : ℝ) * ((b2 + 1 - b1 : ℕ) : ℝ)) + (((a2 + 1 - a1 : ℕ) : ℝ) + ((b2 + 1 - b1 : ℕ) : ℝ)) * (1 + Real.log N) + (N : ℝ) := by
 classical
 have hstep_ex : ∀ S : {S // S ∈ A}, ∃ d, d0 <= d /\ d <= N /\ (∀ x ∈ S.1, ∀ y ∈ S.1, x % d = y % d /\ (∀ z, min x y <= z -> z <= max x y -> z % d = x % d -> z ∈ S.1)) := by
   rintro ⟨S, hS⟩; obtain ⟨hS3, hAP, -, hnoI⟩ := hA S hS;obtain ⟨d, hd1, -, -, hmem, hcard_eq⟩ := apSet_canonical hAP (by omega)
   set lo := S.min' (card_pos.mp (by omega)); set hi := S.max' (card_pos.mp (by omega))
   have hd_ge : d0 <= d := by
     rcases hd0 with rfl | rfl
     . omega
     . by_contra hlt; have hd_eq : d = 1 := by omega
       apply hnoI rfl; refine ⟨lo, hi, ?_⟩
       ext z; rw [hmem z, mem_Icc, hd_eq]; simp only [Nat.mod_one, and_true]
   have hhiN : hi <= N := (mem_Icc.mp (hF.1 S (hAsub hS) (max'_mem _ _))).2;have hdN : d <= N := by have : 1 * d <= (S.card - 1) * d := Nat.mul_le_mul_right d (by omega); omega
   refine ⟨d, hd_ge, hdN, fun x hx y hy => ?_⟩
   have hxm := (hmem x).mp hx; have hym := (hmem y).mp hy;exact ⟨hxm.2.2.trans hym.2.2.symm, fun z hz1 hz2 hzm => (hmem z).mpr ⟨by omega, by omega, hzm.trans hxm.2.2⟩⟩
 choose step hstep using hstep_ex
 let Ad : ℕ -> Finset (Finset ℕ) := fun d => (A.attach.filter (fun S => step S = d)).image Subtype.val
 have hcov : A ⊆ (Icc d0 N).biUnion Ad := fun S hS =>
   mem_biUnion.mpr ⟨step ⟨S, hS⟩, mem_Icc.mpr ⟨(hstep ⟨S, hS⟩).1, (hstep ⟨S, hS⟩).2.1⟩, mem_image.mpr ⟨⟨S, hS⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
 have hle : (A.card : ℝ) <= ∑ d ∈ Icc d0 N, ((Ad d).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
 have hterm : ∀ d ∈ Icc d0 N, ((Ad d).card : ℝ) <= (((a2 + 1 - a1 : ℕ) : ℝ) / (d : ℝ) + 1) * (((b2 + 1 - b1 : ℕ) : ℝ) / (d : ℝ) + 1) := by
   intro d hd
   refine card_AP_step_endpoints (by have := (mem_Icc.mp hd).1; rcases hd0 with rfl | rfl <;> omega) (isWellInter_subset hF (fun S hS => by obtain ⟨S', -, rfl⟩ := mem_image.mp hS; exact hAsub S'.2)) (fun S hS => by
       obtain ⟨S', hS'f, rfl⟩ := mem_image.mp hS;have hsp := (hstep S').2.2; rw [(mem_filter.mp hS'f).2] at hsp
       exact ⟨by have := (hA S'.1 S'.2).1; omega, (hA S'.1 S'.2).2.1, hsp⟩)
     (fun S hS => by obtain ⟨S', -, rfl⟩ := mem_image.mp hS; exact (hA S'.1 S'.2).2.2.1)
 refine le_trans hle (le_trans (sum_le_sum hterm) ?_)
 have hexp : ∑ d ∈ Icc d0 N, (((a2 + 1 - a1 : ℕ) : ℝ) / (d : ℝ) + 1) * (((b2 + 1 - b1 : ℕ) : ℝ) / (d : ℝ) + 1) = ((∑ d ∈ Icc d0 N, (1 : ℝ) / (d : ℝ) ^ 2) * ((a2 + 1 - a1 : ℕ) : ℝ) * ((b2 + 1 - b1 : ℕ) : ℝ)) + (((a2 + 1 - a1 : ℕ) : ℝ) + ((b2 + 1 - b1 : ℕ) : ℝ)) * (∑ d ∈ Icc d0 N, (1 : ℝ) / (d : ℝ)) + (∑ _d ∈ Icc d0 N, (1 : ℝ)) := by
   rw [sum_mul, sum_mul, mul_sum, <- sum_add_distrib, <- sum_add_distrib]
   refine sum_congr rfl fun d _ => ?_; ring
 rw [hexp];have hharm : ∑ d ∈ Icc d0 N, (1 : ℝ) / (d : ℝ) <= 1 + Real.log N := le_trans (sum_le_sum_of_subset_of_nonneg (fun d hd => mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; rcases hd0 with rfl | rfl <;> omega, (mem_Icc.mp hd).2⟩) (fun _ _ _ => by positivity)) (harmonic_le_one_add_log N hN)
 have h1s : ∑ _d ∈ Icc d0 N, (1 : ℝ) <= (N : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; exact_mod_cast (by rcases hd0 with rfl | rfl <;> omega : N + 1 - d0 <= N)
 have hnn : 0 <= ((a2 + 1 - a1 : ℕ) : ℝ) + ((b2 + 1 - b1 : ℕ) : ℝ) := by positivity
 have hmul := mul_le_mul_of_nonneg_left hharm hnn;linarith [hmul, h1s]
lemma thm41_step_vi_sum {N c q r x : ℕ} (hN : 100 <= N) (hsum_N : c + q + r + x = N) {a b : ℕ -> ℝ} (ha : ∀ d ∈ Icc 1 N, ∃ sd : ℕ, sd <= r /\ a d + b d <= ((c : ℝ) * ((r : ℝ) - (sd : ℝ)) + moebius2Sum N * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 + 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 12) : (∑ d ∈ Icc 1 N, a d) + (∑ d ∈ Icc 1 N, b d) + zeta2Sum N * (x : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) * (x : ℝ) <= (N : ℝ) ^ 2 / 2 - (((c : ℝ) + (q : ℝ)) ^ 2 + (x : ℝ) ^ 2) / 200 + 14 * (N : ℝ) * Real.sqrt N + 40 * (N : ℝ) * (1 + Real.log N) ^ 2 + 12 * (N : ℝ) := by
 set Z := zeta2Sum N
 set M := moebius2Sum N
 have hZ_bds := zeta2Sum_bounds hN;have hMZ := moebius2Sum_mul_zeta2Sum_approx (by omega : 1 <= N);have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N));have hZpos : 0 < Z := by linarith
 have hM_approx : M <= 1 / Z + 7 / (Z * Real.sqrt N) := by
   have h1 : M * Z - 1 <= 7 / Real.sqrt N := (abs_le.mp hMZ).2;rw [show 1 / Z + 7 / (Z * Real.sqrt N) = (1 + 7 / Real.sqrt N) / Z by field_simp];rw [le_div_iff₀ hZpos]; linarith
 have hterm_comb : ∀ d ∈ Icc 1 N, a d + b d + (1 / (Z * (d : ℝ) ^ 2)) * (Z * (x : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) * (x : ℝ)) <= (1 / (Z * (d : ℝ) ^ 2)) * ((N : ℝ) ^ 2 / 2 - (((c : ℝ) + (q : ℝ)) ^ 2 + (x : ℝ) ^ 2) / 200) + (7 / (Z * Real.sqrt N * (d : ℝ) ^ 2)) * (N : ℝ) ^ 2 + 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 12 := by
   intro d hdI;obtain ⟨sd, hsd_le, hbd⟩ := ha d hdI;have hsdR : (sd : ℝ) <= (r : ℝ) := by exact_mod_cast hsd_le
   have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hdI).1; omega : 0 < d)
   have hquad_pos : 0 <= (sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2 := by
     have : (sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2 = (sd : ℝ) * ((q : ℝ) + (c : ℝ)) + (sd : ℝ) * ((r : ℝ) - (sd : ℝ)) + (sd : ℝ) ^ 2 / 2 := by ring
     rw [this]; positivity
   have hquad_leN2 : (sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2 <= (N : ℝ) ^ 2 := by
     have hsdN : (sd : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : sd <= N)
     have hqcrN : (q : ℝ) + (c : ℝ) + (r : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : q + c + r <= N)
     have hmul := mul_le_mul hsdN hqcrN (by positivity) (Nat.cast_nonneg N);linarith [hmul, sq_nonneg (sd : ℝ), show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
   have hM_term : M * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) <= (1 / Z) * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) + (7 / (Z * Real.sqrt N)) * (N : ℝ) ^ 2 := by
     have h1 := mul_le_mul_of_nonneg_right hM_approx hquad_pos;have h2 := mul_le_mul_of_nonneg_left hquad_leN2 (show 0 <= 7 / (Z * Real.sqrt N) by positivity);linarith [h1, h2, show (1 / Z + 7 / (Z * Real.sqrt N)) * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) = (1 / Z) * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) + (7 / (Z * Real.sqrt N)) * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) by ring]
   have halg := thm41_algebra (N := (N : ℝ)) (c := (c : ℝ)) (q := (q : ℝ)) (r := (r : ℝ)) (x := (x : ℝ)) (s := (sd : ℝ)) (Z := Z) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsdR (by exact_mod_cast le_of_eq hsum_N) (by linarith) hZ_bds.2;have hdiv_alg := mul_le_mul_of_nonneg_left halg (show 0 <= 1 / (Z * (d : ℝ) ^ 2) by positivity);have hdiv_M := div_le_div_of_nonneg_right (add_le_add (le_refl ((c : ℝ) * ((r : ℝ) - (sd : ℝ)))) hM_term) (sq_nonneg (d : ℝ))
   have hrew1 : ((c : ℝ) * ((r : ℝ) - (sd : ℝ)) + ((1 / Z) * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) + (7 / (Z * Real.sqrt N)) * (N : ℝ) ^ 2)) / (d : ℝ) ^ 2 + (1 / (Z * (d : ℝ) ^ 2)) * (Z * (x : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) * (x : ℝ)) = (1 / (Z * (d : ℝ) ^ 2)) * (Z * (x : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) * (x : ℝ) + Z * (c : ℝ) * ((r : ℝ) - (sd : ℝ)) + (sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2) + (7 / (Z * Real.sqrt N * (d : ℝ) ^ 2)) * (N : ℝ) ^ 2 := by field_simp; ring
   linarith [hbd, hdiv_M, hrew1, hdiv_alg]
 have hsum_all := sum_le_sum hterm_comb
 have hZ_norm : ∑ d ∈ Icc 1 N, (1 : ℝ) / (Z * (d : ℝ) ^ 2) = 1 := by
   have h1 : ∑ d ∈ Icc 1 N, (1 : ℝ) / (Z * (d : ℝ) ^ 2) = (1 / Z) * Z := by dsimp only [Z, zeta2Sum]; rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
   rw [h1, one_div_mul_cancel (by linarith)]
 have hZ_sqrt : ∑ d ∈ Icc 1 N, (7 / (Z * Real.sqrt N * (d : ℝ) ^ 2)) * (N : ℝ) ^ 2 = 7 * (N : ℝ) * Real.sqrt N := by
   have h1 : ∑ d ∈ Icc 1 N, (7 / (Z * Real.sqrt N * (d : ℝ) ^ 2)) * (N : ℝ) ^ 2 = (7 * (N : ℝ) ^ 2 / (Z * Real.sqrt N)) * Z := by dsimp only [Z, zeta2Sum]; rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
   rw [h1];have hZne : Z ≠ 0 := by linarith
   have hsqne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N)));have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N);field_simp;linarith [show 7 * (N : ℝ) ^ 2 = 7 * (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by rw [hsq2]; ring]
 have hharm : ∑ d ∈ Icc 1 N, (40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ)) <= 40 * (N : ℝ) * (1 + Real.log N) ^ 2 := by
   have h1 : ∑ d ∈ Icc 1 N, (40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ)) = (40 * (N : ℝ) * (1 + Real.log N)) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) := by rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
   rw [h1];have := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N (by omega)) (show 0 <= 40 * (N : ℝ) * (1 + Real.log N) by positivity);linarith [this, show 40 * (N : ℝ) * (1 + Real.log N) * (1 + Real.log N) = 40 * (N : ℝ) * (1 + Real.log N) ^ 2 by ring]
 have h12s : ∑ _d ∈ Icc 1 N, (12 : ℝ) = 12 * (N : ℝ) := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
 simp only [sum_add_distrib] at hsum_all;rw [<- sum_mul, <- sum_mul, hZ_norm, one_mul, one_mul, hZ_sqrt, h12s] at hsum_all;linarith [hsum_all, hharm, show 0 <= 7 * (N : ℝ) * Real.sqrt N by positivity]
lemma thm41_step_i {N c cq cqr p x : ℕ} (hc_lt_cq : c < cq) (hcq_le_cqr : cq <= cqr) {F Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hS_sub : Sfam ⊆ F) {T0 S : Finset ℕ} (hT0F : T0 ∈ F) (hcT0 : c ∉ T0) (hT0_max : ∀ w ∈ T0, w <= cqr) (hS : S ∈ Sfam) (hdt : IsDeltaTriplet F S c p x) (hnofill : ¬ (∀ w, min c (min p x) <= w -> w <= max c (max p x) -> w % Nat.gcd (distNat c p) (distNat c x) = c % Nat.gcd (distNat c p) (distNat c x) -> w ∈ S)) (hopt : ∀ u ∈ S ∩ Icc cq N, ∀ v ∈ S, (if u <= cqr then 0 else if v <= cqr then 1 else 2) * (N + 1) + distNat u v <
       (if p <= cqr then 0 else if x <= cqr then 1 else 2) * (N + 1) + distNat p x ->
     ¬ IsDeltaTriplet Sfam S c u v) :
   ¬ (cqr < p /\ cqr < x) := by
 classical
 rintro ⟨hp_gt, hx_gt⟩;have hST0 : S ≠ T0 := fun h => hcT0 (h ▸ hdt.1)
 obtain ⟨w0, hw0⟩ := wellInter_meet hF (hS_sub hS) hT0F hST0;have hw0S := mem_of_mem_inter_left hw0; have hw0T := mem_of_mem_inter_right hw0;have hw0_le : w0 <= cqr := hT0_max w0 hw0T;have hw0_ne : w0 ≠ c := fun h => hcT0 (h ▸ hw0T)
 let Low := (S.filter (fun w => w <= cqr)).erase c
 have hLow_ne : Low.Nonempty := ⟨w0, mem_erase.mpr ⟨hw0_ne, mem_filter.mpr ⟨hw0S, hw0_le⟩⟩⟩;obtain ⟨z, hzL, hz_min⟩ := exists_min_image Low (fun w => distNat c w) hLow_ne;obtain ⟨hzc, hzF⟩ := mem_erase.mp hzL;obtain ⟨hzS, hz_le⟩ := mem_filter.mp hzF
 set dz := distNat c z
 have hdz_pos : 1 <= dz := distNat_pos_of_ne hzc.symm
 have hfill_u : ∀ u ∈ S, cqr < u -> dz ∣ distNat c u /\ (∀ w, min c u <= w -> w <= max c u -> w % dz = c % dz -> w ∈ S) := by
   intro u huS hu_gt;have huP : u ∈ S ∩ Icc cq N := mem_inter.mpr ⟨huS, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 S (hS_sub hS) huS)).2⟩⟩
   have hsc_lt : (if u <= cqr then 0 else if z <= cqr then 1 else 2) * (N + 1) + distNat u z < (if p <= cqr then 0 else if x <= cqr then 1 else 2) * (N + 1) + distNat p x := by
     rw [if_neg (by omega), if_pos hz_le, if_neg (by omega), if_neg (by omega)]
     have : distNat u z <= N := by
       have := mem_Icc.mp (hF.1 S (hS_sub hS) huS);have := mem_Icc.mp (hF.1 S (hS_sub hS) hzS);unfold distNat; omega
     omega
   have hnotdt := hopt u huP z hzS hsc_lt;have hnu := nu_triplet_fill (isWellInter_subset hF hS_sub) hS hdt.1 huS hzS (by omega) hzc.symm (by omega) hnotdt
   set g := Nat.gcd (distNat c u) dz
   have hg_pos : 1 <= g := hnu.1;have hg_le : g <= dz := Nat.le_of_dvd hdz_pos (Nat.gcd_dvd_right _ _)
   have hdz_le_g : dz <= g := by
     rcases lt_or_gt_of_ne hzc.symm with hlt | hgt
     . have hcgS : c + g ∈ S := hnu.2.2.2 (c + g) (by omega) (by dsimp only [dz] at hg_le; unfold distNat at hg_le; omega) (by rw [Nat.add_mod_right])
       have hcgL : c + g ∈ Low := mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨hcgS, by dsimp only [dz] at hg_le; unfold distNat at hg_le; omega⟩⟩;have hm : dz <= distNat c (c + g) := hz_min (c + g) hcgL;unfold distNat at hm; omega
     . have hgle_c : g <= c := by dsimp only [dz] at hg_le; unfold distNat at hg_le; omega
       have hcgS : c - g ∈ S := hnu.2.2.2 (c - g) (by dsimp only [dz] at hg_le; unfold distNat at hg_le; omega) (by omega) (by
         have h1 : c - g + g = c := Nat.sub_add_cancel hgle_c
         conv_rhs => rw [<- h1]
         rw [Nat.add_mod_right])
       have hcgL : c - g ∈ Low := mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨hcgS, by omega⟩⟩;have hm : dz <= distNat c (c - g) := hz_min (c - g) hcgL;unfold distNat at hm; omega
   have hgeq : g = dz := by omega
   exact ⟨hgeq ▸ Nat.gcd_dvd_left _ _, fun w hw1 hw2 hwm => hnu.2.2.2 w (by omega) (by omega) (by rwa [hgeq])⟩
 obtain ⟨hd_p, hfp⟩ := hfill_u p hdt.2.1 hp_gt;obtain ⟨hd_x, hfx⟩ := hfill_u x hdt.2.2.1 hx_gt;have hdz_dvd : dz ∣ Nat.gcd (distNat c p) (distNat c x) := Nat.dvd_gcd hd_p hd_x;apply hnofill; intro w hw1 hw2 hwm
 have hwm_dz : w % dz = c % dz := by
   obtain ⟨t, ht⟩ := hdz_dvd; rw [ht] at hwm;have := congrArg (· % dz) hwm; rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at this
 rcases le_total p x with hpx | hpx
 . exact hfx w (by omega) (by omega) hwm_dz
 . exact hfp w (by omega) (by omega) hwm_dz
lemma szabo_theorem_4_1_right {N c : ℕ} (hN : 10000 <= N) (hc : c ∈ Icc 1 N) {F P E Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hP_sub : P ⊆ F) (hE_sub : E ⊆ F) (hS_sub : Sfam ⊆ F) (hP : ∀ S ∈ P, 3 <= S.card /\ c ∉ S /\ APSet S) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) {B0 : Finset ℕ} (hB0 : B0 ∈ F) (hcB0 : c ∉ B0) (hB0_sz : 40 * B0.card < 39 * N) (hP_right : ∃ P0 ∈ P, ∃ hne : P0.Nonempty, c < P0.min' hne) : (P.card : ℝ) + (E.card : ℝ) + (Sfam.card : ℝ) <= (N : ℝ) ^ 2 / 2 - (N : ℝ) ^ 2 / 1000000000 +
       200 * (N : ℝ) * Real.sqrt N + 200 * (N : ℝ) * (2 + Real.log N) ^ 2 + 100 := by
 classical
 have hP_ne : P.Nonempty := by obtain ⟨P0, hP0, -⟩ := hP_right; exact ⟨P0, hP0⟩
 let minOf : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then S.min' h else 0
 let maxOf : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then S.max' h else N
 obtain ⟨P0, hP0, hP0_max⟩ := exists_max_image P minOf hP_ne;obtain ⟨T0, hT0, hT0_min⟩ := exists_min_image P maxOf hP_ne;have hP0_ne : P0.Nonempty := card_pos.mp (by have := (hP P0 hP0).1; omega);have hT0_ne : T0.Nonempty := card_pos.mp (by have := (hP T0 hT0).1; omega)
 set cq := P0.min' hP0_ne
 set cqr := T0.max' hT0_ne
 have hc_lt_cq : c < cq := by
   obtain ⟨P1, hP1, hne1, hlt1⟩ := hP_right;have := hP0_max P1 hP1; dsimp only [minOf] at this; rw [dif_pos hne1, dif_pos hP0_ne] at this; omega
 have hcq_le_cqr : cq <= cqr := by
   by_cases hPT : P0 = T0
   . subst hPT; exact min'_le P0 (P0.max' hP0_ne) (max'_mem P0 hP0_ne)
   . obtain ⟨w, hw⟩ := wellInter_meet hF (hP_sub hP0) (hP_sub hT0) hPT
     exact le_trans (min'_le P0 w (mem_of_mem_inter_left hw)) (le_max' T0 w (mem_of_mem_inter_right hw))
 have hcqr_leN : cqr <= N := (mem_Icc.mp (hF.1 T0 (hP_sub hT0) (max'_mem T0 hT0_ne))).2
 set q := cq - c
 set r := cqr - cq
 set x := N - cqr
 have hq1 : 1 <= q := by omega
 have hcqr_eq : c + q + r = cqr := by omega
 have hsum_N : c + q + r + x = N := by omega
 have hP_end : ∀ S ∈ P, ∃ hne : S.Nonempty, S.min' hne ∈ Icc 1 cq /\ S.max' hne ∈ Icc cqr N := fun S hS => by
   have hne : S.Nonempty := card_pos.mp (by have := (hP S hS).1; omega);have h1 := hP0_max S hS; dsimp only [minOf] at h1; rw [dif_pos hne, dif_pos hP0_ne] at h1;have h2 := hT0_min S hS; dsimp only [maxOf] at h2; rw [dif_pos hT0_ne, dif_pos hne] at h2;exact ⟨hne, mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 S (hP_sub hS) (min'_mem S hne))).1, h1⟩, mem_Icc.mpr ⟨h2, (mem_Icc.mp (hF.1 S (hP_sub hS) (max'_mem S hne))).2⟩⟩
 have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N));have hsq_nn : 0 <= Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
 have hAP_rect : ∀ (A : Finset (Finset ℕ)) (d0 a1 a2 b1 b2 : ℕ), A ⊆ F -> (d0 = 1 \/ d0 = 2) -> (∀ S ∈ A, 3 <= S.card /\ APSet S /\ (∃ hne : S.Nonempty, S.min' hne ∈ Icc a1 a2 /\ S.max' hne ∈ Icc b1 b2) /\ (d0 = 2 -> ¬ ∃ l r, S = Icc l r)) -> (A.card : ℝ) <= ((∑ d ∈ Icc d0 N, (1 : ℝ) / (d : ℝ) ^ 2) * ((a2 + 1 - a1 : ℕ) : ℝ) * ((b2 + 1 - b1 : ℕ) : ℝ)) + (((a2 + 1 - a1 : ℕ) : ℝ) + ((b2 + 1 - b1 : ℕ) : ℝ)) * (1 + Real.log N) + (N : ℝ) := fun A d0 a1 a2 b1 b2 hAsub hd0 hA => card_AP_rect_endpoints (by omega) hF hAsub hd0 hA
 by_cases hsmall : 1000 * (c + q + x) < N
 . have hP_bd := hAP_rect P 1 1 cq cqr N hP_sub (Or.inl rfl) (fun S hS =>
     ⟨(hP S hS).1, (hP S hS).2.2, hP_end S hS, fun h => by omega⟩)
   have hZ_ub : ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 <= 61 / 36 := sum_inv_sq_le_61_36 N;have hmiss := missing_pair_surplus_bound (by omega) hc hF hE_sub hS_sub hE hSfam hB0 hcB0 hB0_sz
   have hc1 : ((cq + 1 - 1 : ℕ) : ℝ) <= (N : ℝ) / 1000 := by
     have : 1000 * (cq + 1 - 1) <= N := by omega
     have hR : 1000 * ((cq + 1 - 1 : ℕ) : ℝ) <= (N : ℝ) := by exact_mod_cast this
     linarith
   have hc2 : ((N + 1 - cqr : ℕ) : ℝ) <= (N : ℝ) / 1000 + 1 := by
     have : 1000 * (N + 1 - cqr) <= N + 1000 := by omega
     have hR : 1000 * ((N + 1 - cqr : ℕ) : ℝ) <= (N : ℝ) + 1000 := by exact_mod_cast this
     linarith
   have hprod : (∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) * ((cq + 1 - 1 : ℕ) : ℝ) * ((N + 1 - cqr : ℕ) : ℝ) <= (61 / 36 : ℝ) * ((N : ℝ) / 1000) * ((N : ℝ) / 1000 + 1) := by exact mul_le_mul (mul_le_mul hZ_ub hc1 (Nat.cast_nonneg _) (by positivity)) hc2 (Nat.cast_nonneg _) (by positivity)
   have hNR : (10000 : ℝ) <= (N : ℝ) := by exact_mod_cast hN
   have hlog2 : (2 + Real.log N) <= (2 + Real.log N) ^ 2 := by nlinarith
   nlinarith
 push Not at hsmall
 let badAP : Finset ℕ -> Prop := fun S => ∃ hne : S.Nonempty, S.min' hne = cq \/ S.min' hne = cqr \/ S.max' hne = cq \/ S.max' hne = cqr
 let P' := P.filter (fun S => ¬ badAP S)
 let E' := E.filter (fun S => ¬ badAP S)
 have hbad_AP_card : ((P.filter badAP).card : ℝ) + ((E.filter badAP).card : ℝ) <= 4 * ((N : ℝ) * (4 + Real.log N) + (N : ℝ)) := by
   have hfix : ∀ (u : ℕ) (isMin : Bool), (((P ∪ E).filter (fun S => ∃ hne : S.Nonempty, (if isMin then S.min' hne else S.max' hne) = u)).card : ℝ) <= (N : ℝ) * (4 + Real.log N) + (N : ℝ) := by
     intro u isMin
     let A := (P ∪ E).filter (fun S => ∃ hne : S.Nonempty, (if isMin then S.min' hne else S.max' hne) = u)
     have hAsub : A ⊆ F := (filter_subset _ _).trans (union_subset hP_sub hE_sub)
     cases isMin
     . have h1 := hAP_rect A 1 1 N u u hAsub (Or.inl rfl) (fun S hS => by
         obtain ⟨hSPE, hne, heq⟩ := mem_filter.mp hS;have h3 : 3 <= S.card /\ APSet S := by rcases mem_union.mp hSPE with h | h; exact ⟨(hP S h).1, (hP S h).2.2⟩; exact ⟨(hE S h).1, (hE S h).2.2⟩
         exact ⟨h3.1, h3.2, ⟨hne, hF.1 S (hAsub hS) (min'_mem S hne), by simp at heq; rw [heq]; exact mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩, fun h => by omega⟩)
       have hZ := sum_inv_sq_le_61_36 N;have hc1 : ((N + 1 - 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 1 = N)
       have hc2 : ((u + 1 - u : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : u + 1 - u = 1)
       have hlogN : Real.log (N : ℝ) <= (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < N));have hZN := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg N);rw [hc1, hc2] at h1;linarith [h1, hZN, hlogN, show ((N : ℝ) + 1) * (1 + Real.log N) = (N : ℝ) + (N : ℝ) * Real.log N + 1 + Real.log N by ring, show (N : ℝ) * (4 + Real.log N) = 4 * (N : ℝ) + (N : ℝ) * Real.log N by ring]
     . have h1 := hAP_rect A 1 u u 1 N hAsub (Or.inl rfl) (fun S hS => by
         obtain ⟨hSPE, hne, heq⟩ := mem_filter.mp hS;have h3 : 3 <= S.card /\ APSet S := by rcases mem_union.mp hSPE with h | h; exact ⟨(hP S h).1, (hP S h).2.2⟩; exact ⟨(hE S h).1, (hE S h).2.2⟩
         exact ⟨h3.1, h3.2, ⟨hne, by simp at heq; rw [heq]; exact mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hF.1 S (hAsub hS) (max'_mem S hne)⟩, fun h => by omega⟩)
       have hZ := sum_inv_sq_le_61_36 N;have hc1 : ((N + 1 - 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 1 = N)
       have hc2 : ((u + 1 - u : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : u + 1 - u = 1)
       have hlogN : Real.log (N : ℝ) <= (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < N));have hZN := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg N);rw [hc1, hc2] at h1;linarith [h1, hZN, hlogN, show (1 + (N : ℝ)) * (1 + Real.log N) = (N : ℝ) + (N : ℝ) * Real.log N + 1 + Real.log N by ring, show (N : ℝ) * (4 + Real.log N) = 4 * (N : ℝ) + (N : ℝ) * Real.log N by ring]
   have hdisjPE : Disjoint (P.filter badAP) (E.filter badAP) := by rw [disjoint_left]; intro S h1 h2; exact (hP S (mem_filter.mp h1).1).2.1 (hE S (mem_filter.mp h2).1).2.1
   let B1 := (P ∪ E).filter (fun S => ∃ hne : S.Nonempty, (if true then S.min' hne else S.max' hne) = cq)
   let B2 := (P ∪ E).filter (fun S => ∃ hne : S.Nonempty, (if true then S.min' hne else S.max' hne) = cqr)
   let B3 := (P ∪ E).filter (fun S => ∃ hne : S.Nonempty, (if false then S.min' hne else S.max' hne) = cq)
   let B4 := (P ∪ E).filter (fun S => ∃ hne : S.Nonempty, (if false then S.min' hne else S.max' hne) = cqr)
   have hcovB : (P.filter badAP) ∪ (E.filter badAP) ⊆ B1 ∪ (B2 ∪ (B3 ∪ B4)) := by
     intro S hS
     have ⟨hSPE, hne, hbad⟩ : S ∈ P ∪ E /\ badAP S := by
       rcases mem_union.mp hS with h | h
       . exact ⟨mem_union_left _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
       . exact ⟨mem_union_right _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
     rcases hbad with h1 | h2 | h3 | h4
     . exact mem_union_left _ (mem_filter.mpr ⟨hSPE, hne, by simp [h1]⟩)
     . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hSPE, hne, by simp [h2]⟩))
     . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hSPE, hne, by simp [h3]⟩)))
     . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hSPE, hne, by simp [h4]⟩)))
   have hcard := card_le_card hcovB;rw [card_union_of_disjoint hdisjPE] at hcard;have hu1 := card_union_le B1 (B2 ∪ (B3 ∪ B4));have hu2 := card_union_le B2 (B3 ∪ B4);have hu3 := card_union_le B3 B4;have hR : ((P.filter badAP).card : ℝ) + ((E.filter badAP).card : ℝ) <= (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by exact_mod_cast (by omega : (P.filter badAP).card + (E.filter badAP).card <= B1.card + B2.card + B3.card + B4.card)
   linarith [hR, hfix cq true, hfix cqr true, hfix cq false, hfix cqr false]
 let score : ℕ × ℕ -> ℕ := fun p =>
   (if p.1 <= cqr then 0 else if p.2 <= cqr then 1 else 2) * (N + 1) + distNat p.1 p.2
 obtain ⟨H0, pH, xH, hH0sub, hH0dt, hSH0_bd⟩ := szabo_delta_extract (by omega) hc hF hS_sub hSfam (P := Icc cq N) (fun z hz => mem_Icc.mpr ⟨by have := mem_Icc.mp hz; omega, (mem_Icc.mp hz).2⟩) (fun hcP => by have := (mem_Icc.mp hcP).1; omega) (fun S hS => by
     obtain ⟨w, hw⟩ := wellInter_meet hF (hS_sub hS) (hP_sub hP0) (fun h => (hP P0 hP0).2.1 (h ▸ (hSfam S hS).1));have hwP0 := mem_of_mem_inter_right hw
     exact ⟨w, mem_inter.mpr ⟨mem_of_mem_inter_left hw, mem_Icc.mpr ⟨min'_le P0 w hwP0, (mem_Icc.mp (hF.1 P0 (hP_sub hP0) hwP0)).2⟩⟩⟩)
   score
 let badH : Finset ℕ -> Prop := fun S => pH S = cq \/ pH S = cqr \/ xH S = cq \/ xH S = cqr
 let H := H0.filter (fun S => ¬ badH S)
 have hbadH_card : (H0.filter badH).card <= 4 * N := by
   have hfixH : ∀ (u : ℕ) (isP : Bool), (H0.filter (fun S => (if isP then pH S else xH S) = u)).card <= N := fun u isP => by
     have hle : (H0.filter (fun S => (if isP then pH S else xH S) = u)).card <= (Icc 1 N).card := by
       refine card_le_card_of_injOn (fun S => if isP then xH S else pH S) (fun S hS => by
         have hSH0 := (mem_filter.mp (mem_coe.mp hS)).1;have hdt := (hH0dt S hSH0).2.2.1
         cases isP <;> exact mem_coe.mpr (hF.1 S (hS_sub (hH0sub hSH0)) (by first | exact hdt.2.2.1 | exact hdt.2.1))) ?_
       intro S1 h1 S2 h2 heq; dsimp only at heq; by_contra hne;have hS1 := mem_filter.mp (mem_coe.mp h1); have hS2 := mem_filter.mp (mem_coe.mp h2);have hdt1 := (hH0dt S1 hS1.1).2.2.1; have hdt2 := (hH0dt S2 hS2.1).2.2.1
       cases isP
       . simp at hS1 hS2 heq
         exact hdt1.2.2.2.2.2.2 S2 (hS_sub (hH0sub hS2.1)) (Ne.symm hne) ⟨hdt2.1, heq ▸ hdt2.2.1, (hS1.2.trans hS2.2.symm) ▸ hdt2.2.2.1⟩
       . simp at hS1 hS2 heq
         exact hdt1.2.2.2.2.2.2 S2 (hS_sub (hH0sub hS2.1)) (Ne.symm hne) ⟨hdt2.1, (hS1.2.trans hS2.2.symm) ▸ hdt2.2.1, heq ▸ hdt2.2.2.1⟩
     rwa [Nat.card_Icc, Nat.add_sub_cancel] at hle
   let H1 := H0.filter (fun S => (if true then pH S else xH S) = cq)
   let H2 := H0.filter (fun S => (if true then pH S else xH S) = cqr)
   let H3 := H0.filter (fun S => (if false then pH S else xH S) = cq)
   let H4 := H0.filter (fun S => (if false then pH S else xH S) = cqr)
   have hcov : H0.filter badH ⊆ H1 ∪ (H2 ∪ (H3 ∪ H4)) := fun S hS => by
     obtain ⟨hSH0, h1 | h2 | h3 | h4⟩ := mem_filter.mp hS
     . exact mem_union_left _ (mem_filter.mpr ⟨hSH0, h1⟩)
     . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hSH0, h2⟩))
     . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hSH0, h3⟩)))
     . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hSH0, h4⟩)))
   have := le_trans (card_le_card hcov) (card_union_le H1 (H2 ∪ (H3 ∪ H4)));have := card_union_le H2 (H3 ∪ H4);have := card_union_le H3 H4;have h1 : H1.card <= N := hfixH cq true;have h2 : H2.card <= N := hfixH cqr true;have h3 : H3.card <= N := hfixH cq false;have h4 : H4.card <= N := hfixH cqr false;omega
 have hH_XX_empty : ∀ S ∈ H, ¬ (cqr < pH S /\ cqr < xH S) := fun S hS => by
   obtain ⟨hSH0, -⟩ := mem_filter.mp hS;obtain ⟨-, -, hdt, hnofill, hopt⟩ := hH0dt S hSH0;exact thm41_step_i hc_lt_cq hcq_le_cqr hF hS_sub (hP_sub hT0) (hP T0 hT0).2.1 (fun w hw => le_max' T0 w hw) (hH0sub hSH0) hdt hnofill hopt
 let P1 := P'.filter (fun S => ∃ l r, S = Icc l r)
 let Pge2 := P'.filter (fun S => ¬ ∃ l r, S = Icc l r)
 let E_X := E'.filter (fun S => ∃ hne : S.Nonempty, cqr < S.max' hne)
 let E1_X := E_X.filter (fun S => ∃ l r, S = Icc l r)
 let Ege2_X := E_X.filter (fun S => ¬ ∃ l r, S = Icc l r)
 let E_R := E'.filter (fun S => ¬ ∃ hne : S.Nonempty, cqr < S.max' hne)
 let HXQ := H.filter (fun S => cqr < pH S /\ c < xH S /\ xH S < cq)
 let HXR := H.filter (fun S => (cqr < pH S /\ cq < xH S /\ xH S < cqr) \/ (pH S < cqr /\ cqr < xH S))
 let HXC := H.filter (fun S => cqr < pH S /\ xH S < c)
 let H_R := H.filter (fun S => pH S < cqr /\ xH S < cqr)
 have hStep2 : (P1.card : ℝ) + (HXQ.card : ℝ) <= (q : ℝ) * (x : ℝ) + 4 * (N : ℝ) := by
   have h1 := thm41_step_ii (N := N) (c := c) (q := q) (r := r) (P1 := P1) (HXQ := HXQ) (by omega) hF hS_sub ((filter_subset _ _).trans ((filter_subset _ _).trans hP_sub)) ((filter_subset _ _).trans ((filter_subset _ _).trans hH0sub)) (fun I hI => by
       obtain ⟨hIP', l, r0, hIeq⟩ := mem_filter.mp hI;obtain ⟨hIP, hnotbad⟩ := mem_filter.mp hIP';obtain ⟨hne, hminI, hmaxI⟩ := hP_end I hIP;have hmin_in : I.min' hne ∈ Icc l r0 := hIeq ▸ min'_mem I hne;have hmax_in : I.max' hne ∈ Icc l r0 := hIeq ▸ max'_mem I hne;have hlr : l <= r0 := le_trans (mem_Icc.mp hmin_in).1 (mem_Icc.mp hmin_in).2;have hmin_eq : I.min' hne = l := le_antisymm (min'_le I l (hIeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩)) (mem_Icc.mp hmin_in).1;have hmax_eq : I.max' hne = r0 := le_antisymm (mem_Icc.mp hmax_in).2 (le_max' I r0 (hIeq.symm ▸ mem_Icc.mpr ⟨hlr, le_rfl⟩))
       have hne_cq : l ≠ cq := fun h => hnotbad ⟨hne, Or.inl (hmin_eq.trans h)⟩
       have hne_cqr : r0 ≠ cqr := fun h => hnotbad ⟨hne, Or.inr (Or.inr (Or.inr (hmax_eq.trans h)))⟩
       have hcl : c < l := by
         by_contra hle; push Not at hle;exact (hP I hIP).2.1 (hIeq.symm ▸ mem_Icc.mpr ⟨hle, by have := (mem_Icc.mp hmaxI).1; omega⟩)
       exact ⟨l, r0, mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hminI).2; omega⟩, mem_Icc.mpr ⟨by have := (mem_Icc.mp hmaxI).1; omega, hmax_eq ▸ (mem_Icc.mp hmaxI).2⟩, hIeq⟩)
     pH xH (fun S hS => by
       obtain ⟨hSH, hp_gt, hx1, hx2⟩ := mem_filter.mp hS;obtain ⟨hSH0, -⟩ := mem_filter.mp hSH;obtain ⟨hpI, -, hdt, hnofill, hopt⟩ := hH0dt S hSH0
       refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (mem_of_mem_inter_right hpI)).2⟩, hdt, hnofill, fun a ha b hb ha_gt hb_le hlt => ?_⟩
       apply hopt a (mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 S (hS_sub (hH0sub hSH0)) ha)).2⟩⟩) b hb
       dsimp only [score]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega)
   have hx_eq : N - (c + q + r) = x := by omega
   rwa [hx_eq] at h1
 have hStep3 : (Pge2.card : ℝ) + (Ege2_X.card : ℝ) <= (zeta2Sum N - 1) * ((c : ℝ) + (q : ℝ)) * (x : ℝ) + 2 * (N : ℝ) * (1 + Real.log N) + (N : ℝ) := by
   have hdisj : Disjoint Pge2 Ege2_X := by
     rw [disjoint_left]; intro S h1 h2;exact (hP S (mem_filter.mp (mem_filter.mp h1).1).1).2.1 (hE S (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1).2.1
   have h1 := hAP_rect (Pge2 ∪ Ege2_X) 2 1 (cq - 1) (cqr + 1) N (union_subset ((filter_subset _ _).trans ((filter_subset _ _).trans hP_sub)) ((filter_subset _ _).trans ((filter_subset _ _).trans ((filter_subset _ _).trans hE_sub)))) (Or.inr rfl) (fun S hS => by
       rcases mem_union.mp hS with h1 | h2
       . obtain ⟨hSP', hnotI⟩ := mem_filter.mp h1; obtain ⟨hSP, hnotbad⟩ := mem_filter.mp hSP'
         obtain ⟨hne, hminI, hmaxI⟩ := hP_end S hSP;have h1' : S.min' hne ≠ cq := fun h => hnotbad ⟨hne, Or.inl h⟩
         have h2' : S.max' hne ≠ cqr := fun h => hnotbad ⟨hne, Or.inr (Or.inr (Or.inr h))⟩
         exact ⟨(hP S hSP).1, (hP S hSP).2.2, ⟨hne, mem_Icc.mpr ⟨(mem_Icc.mp hminI).1, by have := (mem_Icc.mp hminI).2; omega⟩, mem_Icc.mpr ⟨by have := (mem_Icc.mp hmaxI).1; omega, (mem_Icc.mp hmaxI).2⟩⟩, fun _ => hnotI⟩
       . obtain ⟨hSEX, hnotI⟩ := mem_filter.mp h2
         obtain ⟨hSE', hne, hmax_gt⟩ := mem_filter.mp hSEX;obtain ⟨hSE, -⟩ := mem_filter.mp hSE';have hcS := (hE S hSE).2.1
         exact ⟨(hE S hSE).1, (hE S hSE).2.2, ⟨hne, mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 S (hE_sub hSE) (min'_mem S hne))).1,
           by have := min'_le S c hcS; omega⟩, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 S (hE_sub hSE) (max'_mem S hne))).2⟩⟩, fun _ => hnotI⟩)
   rw [card_union_of_disjoint hdisj, Nat.cast_add] at h1
   have hZ_eq : ∑ d ∈ Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 = zeta2Sum N - 1 := by
     dsimp only [zeta2Sum];have hsp : Icc 1 N = insert 1 (Icc 2 N) := by ext d; simp only [mem_Icc, mem_insert]; omega
     rw [hsp, sum_insert (by simp)]; ring
   rw [hZ_eq] at h1;have hZ1 : 0 <= zeta2Sum N - 1 := by linarith [(zeta2Sum_bounds (by omega : 100 <= N)).1]
   have hc1 : ((cq - 1 + 1 - 1 : ℕ) : ℝ) <= (c : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : cq - 1 + 1 - 1 <= c + q)
   have hc2 : ((N + 1 - (cqr + 1) : ℕ) : ℝ) <= (x : ℝ) := by exact_mod_cast (by omega : N + 1 - (cqr + 1) <= x)
   have hc1N : ((cq - 1 + 1 - 1 : ℕ) : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : cq - 1 + 1 - 1 <= N)
   have hc2N : ((N + 1 - (cqr + 1) : ℕ) : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : N + 1 - (cqr + 1) <= N)
   have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hc1 hZ1) hc2 (Nat.cast_nonneg _) (by positivity);have hmul2 := mul_le_mul_of_nonneg_right (show ((cq - 1 + 1 - 1 : ℕ) : ℝ) + ((N + 1 - (cqr + 1) : ℕ) : ℝ) <= 2 * (N : ℝ) by linarith) (show 0 <= 1 + Real.log N by linarith);linarith [h1, hmul, hmul2]
 have hStep4 : (HXR.card : ℝ) <= (r : ℝ) * (x : ℝ) := by
   let fRX : Finset ℕ -> ℕ × ℕ := fun S => if cqr < pH S then (xH S, pH S) else (pH S, xH S)
   have hle : HXR.card <= (Icc (cq + 1) (cqr - 1) ×ˢ Icc (cqr + 1) N).card := by
     refine card_le_card_of_injOn fRX (fun S hS => by
       obtain ⟨hSH, hcond⟩ := mem_filter.mp (mem_coe.mp hS);have hdt := (hH0dt S (mem_filter.mp hSH).1).2.2.1;have hSF := hS_sub (hH0sub (mem_filter.mp hSH).1)
       rcases hcond with ⟨hp_gt, hx1, hx2⟩ | ⟨hp_lt, hx_gt⟩
       . dsimp only [fRX]; rw [if_pos hp_gt]
         exact mem_coe.mpr (mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 S hSF hdt.2.1)).2⟩⟩)
       . dsimp only [fRX]; rw [if_neg (by omega)]
         have hp_ge := (mem_Icc.mp (mem_of_mem_inter_right (hH0dt S (mem_filter.mp hSH).1).1)).1;have hp_ne : pH S ≠ cq := fun h => (mem_filter.mp hSH).2 (Or.inl h)
         exact mem_coe.mpr (mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 S hSF hdt.2.2.1)).2⟩⟩)) ?_
     intro S1 h1 S2 h2 heq; by_contra hne;have hS1 := (mem_filter.mp (mem_coe.mp h1)).1; have hS2 := (mem_filter.mp (mem_coe.mp h2)).1;have hdt1 := (hH0dt S1 (mem_filter.mp hS1).1).2.2.1; have hdt2 := (hH0dt S2 (mem_filter.mp hS2).1).2.2.1
     have hpair : ({pH S1, xH S1} : Finset ℕ) = {pH S2, xH S2} := by
       dsimp only [fRX] at heq;split_ifs at heq with h1' h2' h2'
       . rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb]
       . rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb, pair_comm]
       . rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb, pair_comm]
       . rcases Prod.mk.inj heq with ⟨ha, hb⟩; rw [ha, hb]
     have hsub : ({pH S1, xH S1} : Finset ℕ) ⊆ S2 := by
       rw [hpair]; intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl; exact hdt2.2.1; exact hdt2.2.2.1
     exact hdt1.2.2.2.2.2.2 S2 (hS_sub (hH0sub (mem_filter.mp hS2).1)) (Ne.symm hne) ⟨hdt2.1, hsub (by simp), hsub (by simp)⟩
   rw [card_product, Nat.card_Icc, Nat.card_Icc] at hle;have h1 : (cqr - 1 + 1 - (cq + 1)) * (N + 1 - (cqr + 1)) <= r * x := Nat.mul_le_mul (by omega) (by omega);exact_mod_cast le_trans hle h1
 have hStep5 : (E1_X.card : ℝ) + (HXC.card : ℝ) <= (c : ℝ) * (x : ℝ) + 2 * (N : ℝ) + 1 := by
   have hcor := szabo_cor_3_3 (_N := N) (c := c) (d := 1) (a1 := 1) (a2 := c) (b1 := cqr + 1) (b2 := N) (E := E1_X) (H := HXC) le_rfl (fun E0 hE0 => by
       obtain ⟨hE0X, l, r0, hEq⟩ := mem_filter.mp hE0;obtain ⟨hE0', hne, hmax_gt⟩ := mem_filter.mp hE0X;obtain ⟨hE0E, -⟩ := mem_filter.mp hE0';have hcE := (hE E0 hE0E).2.1
       refine ⟨hcE, fun x _ => by simp [Nat.mod_one], fun a ha b hb z hz1 hz2 _ => ?_, hne, mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 E0 (hE_sub hE0E) (min'_mem E0 hne))).1, min'_le E0 c hcE⟩, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 E0 (hE_sub hE0E) (max'_mem E0 hne))).2⟩⟩
       rw [hEq, mem_Icc] at ha hb ⊢; omega)
     pH xH (fun S hS => by
       obtain ⟨hSH, hp_gt, hx_lt⟩ := mem_filter.mp hS;have hSH0 := (mem_filter.mp hSH).1; have hdt := (hH0dt S hSH0).2.2.1;have hSF := hS_sub (hH0sub hSH0)
       exact ⟨mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 S hSF hdt.2.2.1)).1, by omega⟩, mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hF.1 S hSF hdt.2.1)).2⟩,
         by simp [Nat.mod_one], by simp [Nat.mod_one],
         fun T hTE ⟨hxT, hpT⟩ => hdt.2.2.2.2.2.2 T (hE_sub (mem_filter.mp (mem_filter.mp (mem_filter.mp hTE).1).1).1) (fun h => (hSfam S (hH0sub hSH0)).2 (h ▸ (hE T (mem_filter.mp (mem_filter.mp (mem_filter.mp hTE).1).1).1).2.2)) ⟨(hE T (mem_filter.mp (mem_filter.mp (mem_filter.mp hTE).1).1).1).2.1, hpT, hxT⟩,
         fun T hTH hTS ⟨hxT, hpT⟩ => hdt.2.2.2.2.2.2 T (hS_sub (hH0sub (mem_filter.mp (mem_filter.mp hTH).1).1)) hTS ⟨(hH0dt T (mem_filter.mp (mem_filter.mp hTH).1).1).2.2.1.1, hpT, hxT⟩,
         hdt.2.2.1, hdt.2.1⟩)
   have hcA : ((Icc 1 c).card : ℝ) = (c : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
   have hcB : ((Icc (cqr + 1) N).card : ℝ) = (x : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - (cqr + 1) = x)
   rw [hcA, hcB, Nat.cast_one, div_one, div_one] at hcor;have hcN : (c : ℝ) <= (N : ℝ) := by exact_mod_cast (mem_Icc.mp hc).2
   have hxN : (x : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : x <= N)
   linarith [hcor, show ((c : ℝ) + 1) * ((x : ℝ) + 1) = (c : ℝ) * (x : ℝ) + (c : ℝ) + (x : ℝ) + 1 by ring]
 have hE_R_step : ∀ E0 : {E0 // E0 ∈ E_R}, ∃ d, 1 <= d /\ d <= N /\ (∀ z ∈ E0.1, z % d = c % d) /\ (∀ a ∈ E0.1, ∀ b ∈ E0.1, ∀ z, min a b <= z -> z <= max a b -> z % d = c % d -> z ∈ E0.1) := by
   rintro ⟨E0, hE0⟩;have hE0E := (mem_filter.mp (mem_filter.mp hE0).1).1;obtain ⟨h3, hcE, hAP⟩ := hE E0 hE0E;obtain ⟨d, hd1, -, -, hmem, -⟩ := apSet_canonical hAP (by omega);have hcm := (hmem c).mp hcE;obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hcE]; omega : 0 < (E0.erase c).card);obtain ⟨hwc, hwE⟩ := mem_erase.mp hw;have hwm := (hmem w).mp hwE
   have hdN : d <= N := by
     have hdvd : d ∣ distNat c w := by
       unfold distNat; rcases le_total c w with h | h
       . rw [max_eq_right h, min_eq_left h]; exact (Nat.modEq_iff_dvd' h).mp (hwm.2.2.trans hcm.2.2.symm).symm
       . rw [max_eq_left h, min_eq_right h]; exact (Nat.modEq_iff_dvd' h).mp (hwm.2.2.trans hcm.2.2.symm)
     have hle := Nat.le_of_dvd (distNat_pos_of_ne hwc.symm) hdvd;have := mem_Icc.mp hc; have := mem_Icc.mp (hF.1 E0 (hE_sub hE0E) hwE); unfold distNat at hle; omega
   refine ⟨d, hd1, hdN, fun z hz => ((hmem z).mp hz).2.2.trans hcm.2.2.symm, fun a ha b hb z hz1 hz2 hzm => ?_⟩
   have ham := (hmem a).mp ha; have hbm := (hmem b).mp hb;exact (hmem z).mpr ⟨by omega, by omega, hzm.trans hcm.2.2⟩
 choose dER hdER using hE_R_step
 let EdR : ℕ -> Finset (Finset ℕ) := fun d => (E_R.attach.filter (fun E0 => dER E0 = d)).image Subtype.val
 let HdR : ℕ -> Finset (Finset ℕ) := fun d => H_R.filter (fun S => Nat.gcd (distNat c (pH S)) (distNat c (xH S)) = d)
 have hStep6_d : ∀ d ∈ Icc 1 N, ∃ sd : ℕ, sd <= r /\ ((EdR d).card : ℝ) + ((HdR d).card : ℝ) <= ((c : ℝ) * ((r : ℝ) - (sd : ℝ)) + moebius2Sum N * ((sd : ℝ) * ((q : ℝ) + (c : ℝ) + (r : ℝ)) - (sd : ℝ) ^ 2 / 2)) / (d : ℝ) ^ 2 + 40 * (N : ℝ) * (1 + Real.log N) / (d : ℝ) + 12 := by
   intro d hdI
   refine thm41_step_vi_d (by omega) (by omega) hc hq1 (by omega) (mem_Icc.mp hdI).1 (mem_Icc.mp hdI).2 hF (fun E0 hE0 => by obtain ⟨E0', -, rfl⟩ := mem_image.mp hE0; exact hE_sub (mem_filter.mp (mem_filter.mp E0'.2).1).1) ((filter_subset _ _).trans ((filter_subset _ _).trans ((filter_subset _ _).trans (hH0sub.trans hS_sub)))) (fun E0 hE0 => by
       obtain ⟨E0', hE0'f, rfl⟩ := mem_image.mp hE0;have hE0'R := E0'.2; have hE0'E' := (mem_filter.mp hE0'R).1; have hnotX := (mem_filter.mp hE0'R).2;have hE0E := (mem_filter.mp hE0'E').1; have hnotbad := (mem_filter.mp hE0'E').2;have hcE := (hE E0'.1 hE0E).2.1; have hne : E0'.1.Nonempty := ⟨c, hcE⟩;have hsp := hdER E0'; rw [(mem_filter.mp hE0'f).2] at hsp;have hneP0 : E0'.1 ≠ P0 := fun h => (hP P0 hP0).2.1 (h ▸ hcE)
       obtain ⟨w, hw⟩ := wellInter_meet hF (hE_sub hE0E) (hP_sub hP0) hneP0;have hmax_ge : cq <= E0'.1.max' hne := le_trans (min'_le P0 w (mem_of_mem_inter_right hw)) (le_max' E0'.1 w (mem_of_mem_inter_left hw));have hmax_le : E0'.1.max' hne <= cqr := by by_contra hgt; exact hnotX ⟨hne, by omega⟩
       have hne_cq : E0'.1.max' hne ≠ cq := fun h => hnotbad ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
       have hne_cqr : E0'.1.max' hne ≠ cqr := fun h => hnotbad ⟨hne, Or.inr (Or.inr (Or.inr h))⟩
       exact ⟨hcE, hsp.2.2.1, hsp.2.2.2, hne, mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 E0'.1 (hE_sub hE0E) (min'_mem E0'.1 hne))).1, min'_le E0'.1 c hcE⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
     pH xH (fun S hS => by
       obtain ⟨hSHR, hgcd⟩ := mem_filter.mp hS;obtain ⟨hSH, hp_lt, hx_lt⟩ := mem_filter.mp hSHR;obtain ⟨hSH0, hnotbad⟩ := mem_filter.mp hSH;obtain ⟨hpI, -, hdt, -, -⟩ := hH0dt S hSH0;have hSF := hS_sub (hH0sub hSH0);have hp_ge := (mem_Icc.mp (mem_of_mem_inter_right hpI)).1;have hp_ne_cq : pH S ≠ cq := fun h => hnotbad (Or.inl h)
       exact ⟨fun hmem => by obtain ⟨E0', -, hEq⟩ := mem_image.mp hmem; exact (hSfam S (hH0sub hSH0)).2 (hEq ▸ (hE E0'.1 (mem_filter.mp (mem_filter.mp E0'.2).1).1).2.2), hdt, hgcd, mem_Icc.mpr ⟨by omega, by omega⟩, mem_erase.mpr ⟨hdt.2.2.2.2.1.symm, mem_Icc.mpr ⟨(mem_Icc.mp (hF.1 S hSF hdt.2.2.1)).1, by omega⟩⟩⟩)
 set Z := zeta2Sum N
 have hStep6_sum : (E_R.card : ℝ) + (H_R.card : ℝ) + Z * (x : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) * (x : ℝ) <= (N : ℝ) ^ 2 / 2 - (((c : ℝ) + (q : ℝ)) ^ 2 + (x : ℝ) ^ 2) / 200 + 14 * (N : ℝ) * Real.sqrt N + 40 * (N : ℝ) * (1 + Real.log N) ^ 2 + 12 * (N : ℝ) := by
   have hcovER : E_R ⊆ (Icc 1 N).biUnion EdR := fun E0 hE0 =>
     mem_biUnion.mpr ⟨dER ⟨E0, hE0⟩, mem_Icc.mpr ⟨(hdER ⟨E0, hE0⟩).1, (hdER ⟨E0, hE0⟩).2.1⟩, mem_image.mpr ⟨⟨E0, hE0⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
   have hcovHR : H_R ⊆ (Icc 1 N).biUnion HdR := fun S hS => by
     have hSH0 := (mem_filter.mp (mem_filter.mp hS).1).1; have hdt := (hH0dt S hSH0).2.2.1
     set g := Nat.gcd (distNat c (pH S)) (distNat c (xH S))
     have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hdt.2.2.2.1)
     have hgN : g <= N := by
       have hle : g <= distNat c (pH S) := Nat.le_of_dvd (distNat_pos_of_ne hdt.2.2.2.1) (Nat.gcd_dvd_left _ _);have := mem_Icc.mp hc; have := mem_Icc.mp (hF.1 S (hS_sub (hH0sub hSH0)) hdt.2.1); unfold distNat at hle; omega
     exact mem_biUnion.mpr ⟨g, mem_Icc.mpr ⟨hg1, hgN⟩, mem_filter.mpr ⟨hS, rfl⟩⟩
   have hsum_ER : (E_R.card : ℝ) <= ∑ d ∈ Icc 1 N, ((EdR d).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcovER) card_biUnion_le
   have hsum_HR : (H_R.card : ℝ) <= ∑ d ∈ Icc 1 N, ((HdR d).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcovHR) card_biUnion_le
   have hsum_bd := thm41_step_vi_sum (N := N) (c := c) (q := q) (r := r) (x := x) (by omega) hsum_N (a := fun d => ((EdR d).card : ℝ)) (b := fun d => ((HdR d).card : ℝ)) hStep6_d;linarith [hsum_ER, hsum_HR, hsum_bd]
 have hP'_card : (P'.card : ℝ) <= (P1.card : ℝ) + (Pge2.card : ℝ) := by
   have hcov : P' ⊆ P1 ∪ Pge2 := fun S hS => by
     by_cases hI : ∃ l r, S = Icc l r; exact mem_union_left _ (mem_filter.mpr ⟨hS, hI⟩)
     exact mem_union_right _ (mem_filter.mpr ⟨hS, hI⟩)
   exact_mod_cast le_trans (card_le_card hcov) (card_union_le _ _)
 have hE'_card : (E'.card : ℝ) <= (E1_X.card : ℝ) + (Ege2_X.card : ℝ) + (E_R.card : ℝ) := by
   have hcov : E' ⊆ E1_X ∪ (Ege2_X ∪ E_R) := fun S hS => by
     by_cases hX : ∃ hne : S.Nonempty, cqr < S.max' hne
     . by_cases hI : ∃ l r, S = Icc l r
       . exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS, hX⟩, hI⟩)
       . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS, hX⟩, hI⟩))
     . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, hX⟩))
   have := le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _));rw [<- add_assoc] at this;exact_mod_cast this
 have hH_card : (H.card : ℝ) <= (HXQ.card : ℝ) + (HXR.card : ℝ) + (HXC.card : ℝ) + (H_R.card : ℝ) := by
   have hcov : H ⊆ HXQ ∪ (HXR ∪ (HXC ∪ H_R)) := fun S hS => by
     obtain ⟨hSH0, hnotbad⟩ := mem_filter.mp hS;obtain ⟨hpI, -, hdt, -, -⟩ := hH0dt S hSH0;have hp_ge := (mem_Icc.mp (mem_of_mem_inter_right hpI)).1;have hp_ne_cq : pH S ≠ cq := fun h => hnotbad (Or.inl h)
     have hp_ne_cqr : pH S ≠ cqr := fun h => hnotbad (Or.inr (Or.inl h))
     have hx_ne_cq : xH S ≠ cq := fun h => hnotbad (Or.inr (Or.inr (Or.inl h)))
     have hx_ne_cqr : xH S ≠ cqr := fun h => hnotbad (Or.inr (Or.inr (Or.inr h)))
     have hx_ne_c : xH S ≠ c := hdt.2.2.2.2.1.symm
     by_cases hp_gt : cqr < pH S
     . by_cases hx_lt_c : xH S < c
       . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, hp_gt, hx_lt_c⟩)))
       by_cases hx_lt_cq : xH S < cq
       . exact mem_union_left _ (mem_filter.mpr ⟨hS, hp_gt, by omega, hx_lt_cq⟩)
       by_cases hx_lt_cqr : xH S < cqr
       . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, Or.inl ⟨hp_gt, by omega, hx_lt_cqr⟩⟩))
       . exact absurd ⟨hp_gt, by omega⟩ (hH_XX_empty S hS)
     . by_cases hx_gt : cqr < xH S
       . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, Or.inr ⟨by omega, hx_gt⟩⟩))
       . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega, by omega⟩)))
   have h1 := le_trans (card_le_card hcov) (card_union_le _ _);have h2 := card_union_le HXR (HXC ∪ H_R); have h3 := card_union_le HXC H_R;exact_mod_cast (by omega : H.card <= HXQ.card + HXR.card + HXC.card + H_R.card)
 have hslack : (N : ℝ) ^ 2 / 1000000000 <= (((c : ℝ) + (q : ℝ)) ^ 2 + (x : ℝ) ^ 2) / 200 := by
   have h1 : (N : ℝ) <= 1000 * (((c : ℝ) + (q : ℝ)) + (x : ℝ)) := by exact_mod_cast hsmall
   have hsq := sq_nonneg (((c : ℝ) + (q : ℝ)) - (x : ℝ));have h2 : (N : ℝ) ^ 2 <= (1000 * (((c : ℝ) + (q : ℝ)) + (x : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) h1 2;linarith [h2, hsq, sq_nonneg (N : ℝ), show (1000 * (((c : ℝ) + (q : ℝ)) + (x : ℝ))) ^ 2 + 1000000 * (((c : ℝ) + (q : ℝ)) - (x : ℝ)) ^ 2 = 2000000 * (((c : ℝ) + (q : ℝ)) ^ 2 + (x : ℝ) ^ 2) by ring]
 have hP_sp : (P.card : ℝ) <= (P'.card : ℝ) + ((P.filter badAP).card : ℝ) := by
   have : P ⊆ P' ∪ P.filter badAP := fun S hS => by
     by_cases h : badAP S; exact mem_union_right _ (mem_filter.mpr ⟨hS, h⟩); exact mem_union_left _ (mem_filter.mpr ⟨hS, h⟩)
   exact_mod_cast le_trans (card_le_card this) (card_union_le _ _)
 have hE_sp : (E.card : ℝ) <= (E'.card : ℝ) + ((E.filter badAP).card : ℝ) := by
   have : E ⊆ E' ∪ E.filter badAP := fun S hS => by
     by_cases h : badAP S; exact mem_union_right _ (mem_filter.mpr ⟨hS, h⟩); exact mem_union_left _ (mem_filter.mpr ⟨hS, h⟩)
   exact_mod_cast le_trans (card_le_card this) (card_union_le _ _)
 have hS_sp : (Sfam.card : ℝ) <= (H.card : ℝ) + ((H0.filter badH).card : ℝ) + ((Sfam \ H0).card : ℝ) := by
   have h1 : Sfam ⊆ H ∪ (H0.filter badH ∪ (Sfam \ H0)) := fun S hS => by
     by_cases h0 : S ∈ H0
     . by_cases hb : badH S
       . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h0, hb⟩))
       . exact mem_union_left _ (mem_filter.mpr ⟨h0, hb⟩)
     . exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hS, h0⟩))
   have := le_trans (card_le_card h1) (le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _));rw [<- add_assoc] at this;exact_mod_cast this
 have hbadH_R : ((H0.filter badH).card : ℝ) <= 4 * (N : ℝ) := by exact_mod_cast hbadH_card
 have hPset_leN : ((Icc cq N).card : ℝ) <= (N : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - cq <= N)
 have hSH0_bd' : ((Sfam \ H0).card : ℝ) <= 5 * (N : ℝ) * (2 + Real.log N) + 141 * (N : ℝ) * Real.sqrt N := by
   have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPset_leN (by norm_num : (0 : ℝ) <= 141)) hsq_nn;linarith [hSH0_bd, this]
 have hcomb_main : (q : ℝ) * (x : ℝ) + (Z - 1) * ((c : ℝ) + (q : ℝ)) * (x : ℝ) + (r : ℝ) * (x : ℝ) + (c : ℝ) * (x : ℝ) = Z * (x : ℝ) * ((q : ℝ) + (c : ℝ)) + (r : ℝ) * (x : ℝ) := by ring
 have hN1 : (1 : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : 1 <= N)
 have hlog_sq : (1 + Real.log N) ^ 2 <= (2 + Real.log N) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
 have hlog_lin : 2 + Real.log N <= (2 + Real.log N) ^ 2 := by
   have := mul_le_mul_of_nonneg_right (show (1 : ℝ) <= 2 + Real.log N by linarith) (show 0 <= 2 + Real.log N by linarith);linarith [this, show (2 + Real.log N) * (2 + Real.log N) = (2 + Real.log N) ^ 2 by ring]
 have h1_le_log2 : (1 : ℝ) <= (2 + Real.log N) ^ 2 := by linarith [hlog_lin, hlog_nn]
 have hN_le_log2 : (N : ℝ) <= (N : ℝ) * (2 + Real.log N) ^ 2 := by have := mul_le_mul_of_nonneg_left h1_le_log2 (Nat.cast_nonneg N); linarith
 have h4log : (N : ℝ) * (4 + Real.log N) <= 2 * ((N : ℝ) * (2 + Real.log N) ^ 2) := by
   have h1 : 4 + Real.log N <= 2 * (2 + Real.log N) ^ 2 := by linarith [hlog_lin, hlog_nn]
   have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N); linarith
 have hNlog1 : (N : ℝ) * (1 + Real.log N) <= (N : ℝ) * (2 + Real.log N) ^ 2 := mul_le_mul_of_nonneg_left (by linarith [hlog_lin]) (Nat.cast_nonneg N);have hNlog2 : (N : ℝ) * (2 + Real.log N) <= (N : ℝ) * (2 + Real.log N) ^ 2 := mul_le_mul_of_nonneg_left hlog_lin (Nat.cast_nonneg N);have hNlogsq : (N : ℝ) * (1 + Real.log N) ^ 2 <= (N : ℝ) * (2 + Real.log N) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq (Nat.cast_nonneg N);have hNsq_nn : 0 <= (N : ℝ) * Real.sqrt N := by positivity
 linarith [hP_sp, hE_sp, hS_sp, hP'_card, hE'_card, hH_card, hStep2, hStep3, hStep4, hStep5, hStep6_sum, hbad_AP_card, hbadH_R, hSH0_bd', hslack, hcomb_main, hNlog1, hNlog2, hNlogsq, hN_le_log2, h4log, hNsq_nn]
lemma non_near_kernel_bound {N c : ℕ} (hN : 10000 <= N) (hc : c ∈ Icc 1 N) {F P E Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hP_sub : P ⊆ F) (hE_sub : E ⊆ F) (hS_sub : Sfam ⊆ F) (hP : ∀ S ∈ P, 3 <= S.card /\ c ∉ S /\ APSet S) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) {B0 : Finset ℕ} (hB0 : B0 ∈ F) (hcB0 : c ∉ B0) (hB0_sz : 40 * B0.card < 39 * N) : (P.card : ℝ) + (E.card : ℝ) + (Sfam.card : ℝ) <= (N : ℝ) ^ 2 / 2 - (N : ℝ) ^ 2 / 1000000000 + 200 * (N : ℝ) * Real.sqrt N + 200 * (N : ℝ) * (2 + Real.log N) ^ 2 + 100 := by
 have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N));have hsq_nn : 0 <= Real.sqrt (N : ℝ) := Real.sqrt_nonneg _;have hN0 : (0 : ℝ) <= (N : ℝ) := Nat.cast_nonneg N;have hlog_lin : 2 + Real.log N <= (2 + Real.log N) ^ 2 := by nlinarith
 rcases P.eq_empty_or_nonempty with rfl | hP_ne
 . have h1 := missing_pair_surplus_bound (by omega) hc hF hE_sub hS_sub hE hSfam hB0 hcB0 hB0_sz
   simp only [card_empty, Nat.cast_zero, zero_add];nlinarith [sq_nonneg (N : ℝ)]
 by_cases hright : ∃ P0 ∈ P, ∃ hne : P0.Nonempty, c < P0.min' hne
 . exact szabo_theorem_4_1_right hN hc hF hP_sub hE_sub hS_sub hP hE hSfam hB0 hcB0 hB0_sz hright
 by_cases hleft : ∃ P0 ∈ P, ∃ hne : P0.Nonempty, P0.max' hne < c
 ·
   obtain ⟨hFr, -⟩ := reflectFamily_wellInter hF
   let c' := N + 1 - c
   have hcI := mem_Icc.mp hc;have hc'I : c' ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
   have hcard_ref : ∀ A ⊆ F, (A.image (reflectSet N)).card = A.card := fun A hA =>
     card_image_of_injOn (fun S hS T hT hST => by
       rw [<- reflectSet_involutive (hF.1 S (hA (mem_coe.mp hS))), hST, reflectSet_involutive (hF.1 T (hA (mem_coe.mp hT)))])
   have hcard_set : ∀ S ∈ F, (reflectSet N S).card = S.card := fun S hSF =>
     card_image_of_injOn (fun a ha b hb h => by
       have := mem_Icc.mp (hF.1 S hSF (mem_coe.mp ha)); have := mem_Icc.mp (hF.1 S hSF (mem_coe.mp hb)); omega)
   have hc'_mem : ∀ S ∈ F, c' ∈ reflectSet N S ↔ c ∈ S := fun S hSF => by
     constructor
     . intro h; obtain ⟨w, hw, hweq⟩ := mem_image.mp h
       have := mem_Icc.mp (hF.1 S hSF hw); have hwc : w = c := by omega
       exact hwc ▸ hw
     . intro h; exact mem_image.mpr ⟨c, h, rfl⟩
   have hAP_ref : ∀ S ∈ F, APSet (reflectSet N S) ↔ APSet S := fun S hSF =>
     ⟨fun h => reflectSet_involutive (hF.1 S hSF) ▸ reflectSet_apSet (fun z hz => by
       obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; have := mem_Icc.mp (hF.1 S hSF hw); exact mem_Icc.mpr ⟨by omega, by omega⟩) h,
      reflectSet_apSet (hF.1 S hSF)⟩
   have hbd := szabo_theorem_4_1_right hN hc'I hFr (image_subset_image hP_sub) (image_subset_image hE_sub) (image_subset_image hS_sub)
     (fun S' hS' => by obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'; exact ⟨(hcard_set S (hP_sub hS)).symm ▸ (hP S hS).1, fun h => (hP S hS).2.1 ((hc'_mem S (hP_sub hS)).mp h), (hAP_ref S (hP_sub hS)).mpr (hP S hS).2.2⟩)
     (fun S' hS' => by obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'; exact ⟨(hcard_set S (hE_sub hS)).symm ▸ (hE S hS).1, (hc'_mem S (hE_sub hS)).mpr (hE S hS).2.1, (hAP_ref S (hE_sub hS)).mpr (hE S hS).2.2⟩)
     (fun S' hS' => by obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'; exact ⟨(hc'_mem S (hS_sub hS)).mpr (hSfam S hS).1, fun h => (hSfam S hS).2 ((hAP_ref S (hS_sub hS)).mp h)⟩)
     (mem_image_of_mem _ hB0) (fun h => hcB0 ((hc'_mem B0 hB0).mp h)) ((hcard_set B0 hB0).symm ▸ hB0_sz)
     (by obtain ⟨P0, hP0, hne0, hmax_lt⟩ := hleft
         refine ⟨reflectSet N P0, mem_image_of_mem _ hP0, hne0.image _, ?_⟩
         have hm := min'_mem (reflectSet N P0) (hne0.image _);obtain ⟨w, hw, hweq⟩ := mem_image.mp hm;have hw_le : w <= P0.max' hne0 := le_max' P0 w hw
         have := mem_Icc.mp (hF.1 P0 (hP_sub hP0) hw); omega)
   rwa [hcard_ref P hP_sub, hcard_ref E hE_sub, hcard_ref Sfam hS_sub] at hbd
 push Not at hright hleft
 have hP_jump : ∀ P0 ∈ P, ∃ hne : P0.Nonempty, P0.min' hne < c /\ c < P0.max' hne := fun P0 hP0 => by
   have hne : P0.Nonempty := card_pos.mp (by have := (hP P0 hP0).1; omega);have h1 := hright P0 hP0 hne; have h2 := hleft P0 hP0 hne;have hne1 : P0.min' hne ≠ c := fun h => (hP P0 hP0).2.1 (h ▸ min'_mem P0 hne)
   have hne2 : P0.max' hne ≠ c := fun h => (hP P0 hP0).2.1 (h ▸ max'_mem P0 hne)
   exact ⟨hne, by omega, by omega⟩
 have hP_noI : ∀ P0 ∈ P, ¬ ∃ l r, P0 = Icc l r := fun P0 hP0 ⟨l, r, hEq⟩ => by
   obtain ⟨hne, h1, h2⟩ := hP_jump P0 hP0;have hl : l <= P0.min' hne := (mem_Icc.mp (show P0.min' hne ∈ Icc l r from hEq ▸ min'_mem P0 hne)).1;have hr : P0.max' hne <= r := (mem_Icc.mp (show P0.max' hne ∈ Icc l r from hEq ▸ max'_mem P0 hne)).2;exact (hP P0 hP0).2.1 (hEq.symm ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
 by_cases hk3 : ∃ P0 ∈ P, ∃ k ≥ 3, ∀ x ∈ P0, ∀ y ∈ P0, x % k = y % k /\ (∀ z, min x y <= z -> z <= max x y -> z % k = x % k -> z ∈ P0)
 . obtain ⟨P0, hP0, k, hk, hstep⟩ := hk3
   have h1 := szabo_theorem_4_2 (by omega) hc hF hP_sub hE_sub hS_sub (fun S hS => ⟨(hP S hS).1, (hP S hS).2.1, (hP S hS).2.2, hP_noI S hS⟩) hE hSfam hP0 hk hstep (hP_jump P0 hP0);nlinarith [sq_nonneg (N : ℝ)]
 . push Not at hk3
   have hP_step2 : ∀ S ∈ P, ∀ x ∈ S, ∀ y ∈ S, x % 2 = y % 2 /\ (∀ z, min x y <= z -> z <= max x y -> z % 2 = x % 2 -> z ∈ S) := by
     intro S hS;obtain ⟨d, hd1, -, -, hmem, -⟩ := apSet_canonical (hP S hS).2.2 (by have := (hP S hS).1; omega)
     have hstep_d : ∀ x ∈ S, ∀ y ∈ S, x % d = y % d /\ (∀ z, min x y <= z -> z <= max x y -> z % d = x % d -> z ∈ S) := by
       intro x hx y hy; have hxm := (hmem x).mp hx; have hym := (hmem y).mp hy;exact ⟨hxm.2.2.trans hym.2.2.symm, fun z hz1 hz2 hzm => (hmem z).mpr ⟨by omega, by omega, hzm.trans hxm.2.2⟩⟩
     have hd_ne1 : d ≠ 1 := fun h1 => hP_noI S hS ⟨S.min' (card_pos.mp (by have := (hP S hS).1; omega)), S.max' (card_pos.mp (by have := (hP S hS).1; omega)), by
       ext z; rw [hmem z, mem_Icc, h1]; simp only [Nat.mod_one, and_true]⟩
     have hd_lt3 : d < 3 := by
       by_contra hge; push Not at hge;obtain ⟨x, hx, y, hy, hbad⟩ := hk3 S hS d hge;obtain ⟨z, hz1, hz2, hzm, hznot⟩ := hbad (hstep_d x hx y hy).1;exact hznot ((hstep_d x hx y hy).2 z hz1 hz2 hzm)
     have hd2 : d = 2 := by omega
     rwa [hd2] at hstep_d
   have h1 := even_pair_parity_surplus_bound (by omega) hc hF hP_sub hE_sub hS_sub hP_ne (fun S hS => ⟨(hP S hS).1, (hP S hS).2.1, (hP S hS).2.2, hP_step2 S hS, hP_jump S hS⟩) hE hSfam;nlinarith [sq_nonneg (N : ℝ)]
lemma upper_bound_eventually : ∀ᶠ N : ℕ in atTop, ∀ F : Finset (Finset ℕ), IsWellInter N F -> (F.card : ℝ) <= (N : ℝ) ^ 2 / 2 + 50 * (N : ℝ) := by
 classical
 have hlog_small : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) <= (N : ℝ) ^ (1 / 40 : ℝ) := by
   have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num);have h2 := tendsto_natCast_atTop_atTop.eventually (h1.bound (show (0 : ℝ) < 1 by norm_num))
   filter_upwards [h2, eventually_ge_atTop 2] with N hN hN2
   have hlog0 : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N));have hrp0 : 0 <= (N : ℝ) ^ (1 / 40 : ℝ) := by positivity
   rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hlog0, abs_of_nonneg hrp0] at hN;exact hN
 have hrpow_big : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ^ 20 <= (N : ℝ) ^ (1 / 40 : ℝ) := by
   have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).comp tendsto_natCast_atTop_atTop;exact ht.eventually (eventually_ge_atTop ((10 : ℝ) ^ 20))
 filter_upwards [card_coprime_Ioc_ge_eventually, hlog_small, hrpow_big, eventually_ge_atTop 10000] with
     N hcop_int hlog hbig hN10000
 intro F hF;have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
 have hN1 : (1 : ℝ) <= (N : ℝ) := by exact_mod_cast (by omega : 1 <= N)
 set a := (N : ℝ) ^ (1 / 40 : ℝ)
 have ha_ge : (10 : ℝ) ^ 20 <= a := hbig;have ha_pos : 0 < a := by linarith
 have hpow_mono : ∀ m n : ℕ, m <= n -> a ^ m <= a ^ n := fun m n h => pow_le_pow_right₀ (by linarith) h
 have ha40 : a ^ 40 = (N : ℝ) := by dsimp only [a]; rw [<- Real.rpow_natCast, <- Real.rpow_mul (le_of_lt hNpos)]; norm_num
 have hsqrt_eq : Real.sqrt (N : ℝ) = a ^ 20 := by rw [<- ha40, show a ^ 40 = (a ^ 20) ^ 2 by ring, Real.sqrt_sq (by positivity)]
 have hsqrt4_eq : Real.sqrt (Real.sqrt (N : ℝ)) = a ^ 10 := by rw [hsqrt_eq, show a ^ 20 = (a ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
 have hlog2_le : ((Nat.log 2 N + 1 : ℕ) : ℝ) <= 3 * a := by
   have hpow : (2 : ℝ) ^ (Nat.log 2 N) <= (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
   have hln : (Nat.log 2 N : ℝ) * Real.log 2 <= Real.log (N : ℝ) := by have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
   have hln2 : (1 / 2 : ℝ) <= Real.log 2 := by linarith [Real.log_two_gt_d9]
   push_cast; nlinarith
 set s := Nat.ceil (a ^ 18)
 have hs_lo : a ^ 18 <= (s : ℝ) := Nat.le_ceil _
 have hs_hi : (s : ℝ) <= 2 * a ^ 18 := by
   have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) <= a ^ 18 by positivity);have ha18 : (1 : ℝ) <= a ^ 18 := one_le_pow₀ (by linarith);linarith
 have hs_ge1000 : 1000 <= s := by
   have ha17 : (1 : ℝ) <= a ^ 17 := one_le_pow₀ (by linarith)
   have ha18 : (10 : ℝ) ^ 20 <= a ^ 18 := by
     have := mul_le_mul ha_ge ha17 (by positivity) (by positivity);linarith [this, show a * a ^ 17 = a ^ 18 by ring]
   have hsR : (1000 : ℝ) <= (s : ℝ) := by linarith
   exact_mod_cast hsR
 let F0 := F.filter (fun S => S.card <= 2)
 let FAP := F.filter (fun S => 3 <= S.card /\ APSet S)
 let Bap := F.filter (fun S => 3 <= S.card /\ ¬ APSet S /\ s <= S.card /\ ∃ P : Finset ℕ, P ⊆ S /\ APSet P /\ 24 * S.card <= 25 * P.card)
 let Bnoap := F.filter (fun S => 3 <= S.card /\ ¬ APSet S /\ s <= S.card /\ ∀ P : Finset ℕ, P ⊆ S -> APSet P -> 25 * P.card < 24 * S.card)
 let Sfam := F.filter (fun S => 3 <= S.card /\ ¬ APSet S /\ S.card < s)
 have hF_cov : F ⊆ F0 ∪ (FAP ∪ (Bap ∪ (Bnoap ∪ Sfam))) := fun S hS => by
   by_cases h2 : S.card <= 2; · exact mem_union_left _ (mem_filter.mpr ⟨hS, h2⟩)
   by_cases hap : APSet S; · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hap⟩))
   by_cases hs : s <= S.card
   . by_cases hex : ∃ P : Finset ℕ, P ⊆ S /\ APSet P /\ 24 * S.card <= 25 * P.card
     . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hap, hs, hex⟩)))
     . push Not at hex
       exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hap, hs, hex⟩))))
   . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega, hap, by omega⟩))))
 have hF0_R : (F0.card : ℝ) <= (N : ℝ) + 3 := by exact_mod_cast card_size_le_two hF
 have hBap_R : (Bap.card : ℝ) <= 280 * (N : ℝ) ^ 2 / (s : ℝ) := long_AP_nonAP_bound (by omega) (by omega) (isWellInter_subset hF (filter_subset _ _)) (fun S hS => by obtain ⟨-, -, h1, h2, h3⟩ := mem_filter.mp hS; exact ⟨h1, h2, h3⟩)
 have hBnoap_R : (Bnoap.card : ℝ) <= 20000000 * (N : ℝ) ^ 3 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ) / ((s : ℝ) ^ 3) := by
   have hdiv_lb : a ^ 8 / 40 <= ((98 / 100 : ℝ) * (s : ℝ)) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) := by
     rw [hsqrt4_eq, div_le_div_iff₀ (by norm_num) (by positivity)];have : a ^ 8 * (30 * a ^ 10) = 30 * a ^ 18 := by ring
     nlinarith
   have ha8_big : (10 : ℝ) ^ 20 <= a ^ 8 := le_trans ha_ge (by have : (1 : ℝ) <= a ^ 7 := one_le_pow₀ (by linarith); nlinarith);have hbase : a ^ 8 / 80 <= ((98 / 100 : ℝ) * (s : ℝ)) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) - 2 := by linarith
   refine large_nonAP_noap_bound (by omega) hs_ge1000 hcop_int ?_ (by linarith) (isWellInter_subset hF (filter_subset _ _)) (fun S hS => by obtain ⟨-, -, -, h2, h3⟩ := mem_filter.mp hS; exact ⟨h2, h3⟩)
   calc (N : ℝ) = a ^ 40 := ha40.symm
     _ <= (a ^ 8 / 80) ^ 6 := by
       rw [div_pow, le_div_iff₀ (by norm_num), <- pow_mul];have : a ^ 40 * 80 ^ 6 <= a ^ 40 * a ^ 8 := mul_le_mul_of_nonneg_left (by linarith [show (80 : ℝ) ^ 6 <= (10 : ℝ) ^ 20 by norm_num]) (by positivity);linarith [this, show a ^ 40 * a ^ 8 = a ^ (8 * 6) by ring]
     _ <= _ := pow_le_pow_left₀ (by positivity) hbase 6
 have htail_small : (F0.card : ℝ) + (Bap.card : ℝ) + (Bnoap.card : ℝ) <= (N : ℝ) ^ 2 / 10000000000 := by
   have hBap_a : (Bap.card : ℝ) <= 280 * a ^ 62 := by
     refine le_trans hBap_R ?_; rw [div_le_iff₀ (by positivity)]
     have h1 : 280 * (N : ℝ) ^ 2 = 280 * a ^ 62 * a ^ 18 := by rw [<- ha40]; ring
     rw [h1]; exact mul_le_mul_of_nonneg_left hs_lo (by positivity)
   have hBnoap_a : (Bnoap.card : ℝ) <= 60000000 * a ^ 77 := by
     refine le_trans hBnoap_R ?_; rw [div_le_iff₀ (by positivity)]
     rw [hsqrt4_eq];have h1 : 20000000 * (N : ℝ) ^ 3 * a ^ 10 * ((Nat.log 2 N + 1 : ℕ) : ℝ) <= 20000000 * (N : ℝ) ^ 3 * a ^ 10 * (3 * a) := mul_le_mul_of_nonneg_left hlog2_le (by positivity);have h2 : 20000000 * (N : ℝ) ^ 3 * a ^ 10 * (3 * a) = 60000000 * a ^ 77 * (a ^ 18) ^ 3 := by rw [<- ha40]; ring
     have h3 : (a ^ 18) ^ 3 <= (s : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hs_lo 3;exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
   have hN2_eq : (N : ℝ) ^ 2 = a ^ 80 := by rw [<- ha40]; ring
   have ha3 : (10 : ℝ) ^ 20 <= a ^ 3 := le_trans ha_ge (by simpa using hpow_mono 1 3 (by norm_num))
   have h1 : (F0.card : ℝ) <= a ^ 77 := by
     have h40 : a ^ 40 <= a ^ 76 := hpow_mono 40 76 (by norm_num);have h3le : (3 : ℝ) <= a ^ 76 := le_trans (show (3 : ℝ) <= a by linarith) (by simpa using hpow_mono 1 76 (by norm_num));have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) <= a by linarith) (show (0 : ℝ) <= a ^ 76 by positivity);linarith [hF0_R, ha40, h40, h3le, hmul, show a * a ^ 76 = a ^ 77 by ring]
   have h2 : (Bap.card : ℝ) <= 280 * a ^ 77 := by
     have : a ^ 62 <= a ^ 77 := hpow_mono 62 77 (by norm_num);linarith
   have h3 : 60000300 * a ^ 77 <= a ^ 80 / 10000000000 := by
     have : 60000300 * 10000000000 <= a ^ 3 := by linarith [show (60000300 : ℝ) * 10000000000 <= (10 : ℝ) ^ 20 by norm_num]
     have hmul := mul_le_mul_of_nonneg_right this (show (0 : ℝ) <= a ^ 77 by positivity);linarith [hmul, show a ^ 3 * a ^ 77 = a ^ 80 by ring]
   rw [hN2_eq]; linarith
 by_cases hempty : ∀ x ∈ Icc 1 N, ∃ T ∈ Sfam, x ∉ T
 . have hSfam_bd := empty_kernel_small_bound (s := s) (by omega) (isWellInter_subset hF (filter_subset _ _)) (fun S hS => by obtain ⟨-, h3, hnotAP, hlt⟩ := mem_filter.mp hS; exact ⟨by omega, hnotAP, by omega⟩) hempty
   have hFAP_bd := card_AP_all (FAP := FAP) (by omega) hF (filter_subset _ _) (fun S hS => by obtain ⟨-, h3, hAP⟩ := mem_filter.mp hS; exact ⟨h3, hAP⟩)
   have hSfam_a : (Sfam.card : ℝ) <= a ^ 79 := by
     have hs2 : (s : ℝ) ^ 2 <= 4 * a ^ 36 := by have := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_hi 2; linarith [this, show (2 * a ^ 18) ^ 2 = 4 * a ^ 36 by ring]
     have h1 : (s : ℝ) ^ 2 * (N : ℝ) <= 4 * a ^ 76 := by have := mul_le_mul_of_nonneg_right hs2 (le_of_lt hNpos); linarith [this, show 4 * a ^ 36 * (N : ℝ) = 4 * a ^ 76 by rw [<- ha40]; ring]
     have h2 : 4 * (s : ℝ) * (N : ℝ) * (1 + Real.log N) <= 16 * a ^ 59 := by
       have h1log : 1 + Real.log N <= 2 * a := by linarith
       have ha1 : 4 * (s : ℝ) * (N : ℝ) <= 8 * a ^ 58 := by
         have := mul_le_mul_of_nonneg_right hs_hi (le_of_lt hNpos);linarith [this, show 2 * a ^ 18 * (N : ℝ) = 2 * a ^ 58 by rw [<- ha40]; ring]
       have := mul_le_mul ha1 h1log (by positivity) (by positivity);linarith [this, show 8 * a ^ 58 * (2 * a) = 16 * a ^ 59 by ring]
     have h3 : 141 * (s : ℝ) ^ 2 * Real.sqrt N <= 564 * a ^ 56 := by
       rw [hsqrt_eq]; have := mul_le_mul_of_nonneg_right hs2 (show 0 <= a ^ 20 by positivity);linarith [this, show 4 * a ^ 36 * a ^ 20 = 4 * a ^ 56 by ring]
     have h59 : a ^ 59 <= a ^ 76 := hpow_mono 59 76 (by norm_num);have h56 : a ^ 56 <= a ^ 76 := hpow_mono 56 76 (by norm_num)
     have h76 : 600 * a ^ 76 <= a ^ 79 := by
       have h600 : (600 : ℝ) <= a ^ 3 := le_trans (show (600 : ℝ) <= a by linarith) (by simpa using hpow_mono 1 3 (by norm_num));have := mul_le_mul_of_nonneg_right h600 (show 0 <= a ^ 76 by positivity);linarith [this, show a ^ 3 * a ^ 76 = a ^ 79 by ring]
     linarith [hSfam_bd, h1, h2, h3, h59, h56, h76]
   have hF_le : (F.card : ℝ) <= (F0.card : ℝ) + (FAP.card : ℝ) + (Bap.card : ℝ) + (Bnoap.card : ℝ) + (Sfam.card : ℝ) := by
     have h1 := le_trans (card_le_card hF_cov) (card_union_le _ _);have h2 := card_union_le FAP (Bap ∪ (Bnoap ∪ Sfam));have h3 := card_union_le Bap (Bnoap ∪ Sfam); have h4 := card_union_le Bnoap Sfam;exact_mod_cast (by omega : F.card <= F0.card + FAP.card + Bap.card + Bnoap.card + Sfam.card)
   have hN2_eq : (N : ℝ) ^ 2 = a ^ 80 := by rw [<- ha40]; ring
   have ha79 : a ^ 79 <= (N : ℝ) ^ 2 / 100 := by
     rw [hN2_eq]; have := mul_le_mul_of_nonneg_right (show (100 : ℝ) <= a by linarith) (show 0 <= a ^ 79 by positivity);linarith [this, show a * a ^ 79 = a ^ 80 by ring]
   have hNlog : (N : ℝ) * Real.log N + 2 * (N : ℝ) <= (N : ℝ) ^ 2 / 100 := by
     have : (N : ℝ) * Real.log N + 2 * (N : ℝ) <= 3 * a ^ 41 := by
       have := mul_le_mul_of_nonneg_left hlog (le_of_lt hNpos);have hN41 : (N : ℝ) <= a ^ 41 := by rw [<- ha40]; exact hpow_mono 40 41 (by norm_num)
       linarith [this, show (N : ℝ) * a = a ^ 41 by rw [<- ha40]; ring, hN41]
     have h41 : 3 * a ^ 41 <= a ^ 79 := by
       have h3le : (3 : ℝ) <= a ^ 38 := le_trans (show (3 : ℝ) <= a by linarith) (by simpa using hpow_mono 1 38 (by norm_num));have := mul_le_mul_of_nonneg_right h3le (show 0 <= a ^ 41 by positivity);linarith [this, show a ^ 38 * a ^ 41 = a ^ 79 by ring]
     linarith [this, h41, ha79]
   linarith [hF_le, htail_small, hFAP_bd, hSfam_a, ha79, hNlog, show (0 : ℝ) <= (N : ℝ) by positivity]
 push Not at hempty; obtain ⟨c, hcI, hc_all⟩ := hempty
 by_cases hnear : ∀ B ∈ F, c ∉ B -> 39 * N <= 40 * B.card
 . have hlin := near_kernel_linear_bound (by omega) hcI hF hnear
   have hC2 : (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) <= (N : ℝ) ^ 2 / 2 := by
     have h1 : 2 * ((N - 1) * (N - 2) / 2) <= N * N := le_trans (Nat.mul_div_le _ 2) (Nat.mul_le_mul (Nat.sub_le N 1) (Nat.sub_le N 2));have h1R : 2 * (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) <= (N : ℝ) * (N : ℝ) := by exact_mod_cast h1
     linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
   linarith
 push Not at hnear; obtain ⟨B0, hB0, hcB0, hB0_sz⟩ := hnear
 let P := FAP.filter (fun S => c ∉ S)
 let E := FAP.filter (fun S => c ∈ S)
 have hFAP_sp : (FAP.card : ℝ) <= (P.card : ℝ) + (E.card : ℝ) := by
   have : FAP ⊆ P ∪ E := fun S hS => by
     by_cases hcS : c ∈ S; exact mem_union_right _ (mem_filter.mpr ⟨hS, hcS⟩)
     exact mem_union_left _ (mem_filter.mpr ⟨hS, hcS⟩)
   exact_mod_cast le_trans (card_le_card this) (card_union_le _ _)
 have hnnk := non_near_kernel_bound (P := P) (E := E) (Sfam := Sfam) hN10000 hcI hF ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _) (fun S hS => by obtain ⟨hFAPm, hcnot⟩ := mem_filter.mp hS; obtain ⟨-, h3, hAP⟩ := mem_filter.mp hFAPm; exact ⟨h3, hcnot, hAP⟩) (fun S hS => by obtain ⟨hFAPm, hcS⟩ := mem_filter.mp hS; obtain ⟨-, h3, hAP⟩ := mem_filter.mp hFAPm; exact ⟨h3, hcS, hAP⟩) (fun S hS => ⟨hc_all S hS, (mem_filter.mp hS).2.2.1⟩) hB0 hcB0 hB0_sz
 have hF_le : (F.card : ℝ) <= (F0.card : ℝ) + (Bap.card : ℝ) + (Bnoap.card : ℝ) + ((P.card : ℝ) + (E.card : ℝ) + (Sfam.card : ℝ)) := by
   have h1 := le_trans (card_le_card hF_cov) (card_union_le _ _);have h2 := card_union_le FAP (Bap ∪ (Bnoap ∪ Sfam));have h3 := card_union_le Bap (Bnoap ∪ Sfam); have h4 := card_union_le Bnoap Sfam;have hR : (F.card : ℝ) <= (F0.card : ℝ) + (FAP.card : ℝ) + (Bap.card : ℝ) + (Bnoap.card : ℝ) + (Sfam.card : ℝ) := by exact_mod_cast (by omega : F.card <= F0.card + FAP.card + Bap.card + Bnoap.card + Sfam.card)
   linarith
 have herr_small : 200 * (N : ℝ) * Real.sqrt N + 200 * (N : ℝ) * (2 + Real.log N) ^ 2 + 100 <= (N : ℝ) ^ 2 / 2000000000 := by
   have h1 : 200 * (N : ℝ) * Real.sqrt N = 200 * a ^ 60 := by rw [hsqrt_eq, <- ha40]; ring
   have h2 : 200 * (N : ℝ) * (2 + Real.log N) ^ 2 <= 1800 * a ^ 42 := by
     have hlog3 : 2 + Real.log N <= 3 * a := by linarith
     have hsq3 : (2 + Real.log N) ^ 2 <= 9 * a ^ 2 := by
       have := pow_le_pow_left₀ (by linarith [Real.log_nonneg hN1]) hlog3 2;linarith [this, show (3 * a) ^ 2 = 9 * a ^ 2 by ring]
     have := mul_le_mul_of_nonneg_left hsq3 (show 0 <= 200 * (N : ℝ) by positivity);linarith [this, show 200 * (N : ℝ) * (9 * a ^ 2) = 1800 * a ^ 42 by rw [<- ha40]; ring]
   have h42 : a ^ 42 <= a ^ 60 := hpow_mono 42 60 (by norm_num);have h100 : (100 : ℝ) <= a ^ 60 := le_trans (show (100 : ℝ) <= a by linarith) (by simpa using hpow_mono 1 60 (by norm_num))
   have h60 : 2100 * a ^ 60 <= a ^ 80 / 2000000000 := by
     have h20 : (2100 : ℝ) * 2000000000 <= a ^ 20 := le_trans (show (2100 : ℝ) * 2000000000 <= a by linarith [show (2100 : ℝ) * 2000000000 <= (10 : ℝ) ^ 20 by norm_num]) (by simpa using hpow_mono 1 20 (by norm_num));have := mul_le_mul_of_nonneg_right h20 (show 0 <= a ^ 60 by positivity);linarith [this, show a ^ 20 * a ^ 60 = a ^ 80 by ring]
   have hN2_eq : (N : ℝ) ^ 2 = a ^ 80 := by rw [<- ha40]; ring
   rw [hN2_eq]; linarith [h1, h2, h42, h100, h60]
 linarith [hF_le, htail_small, hnnk, herr_small, show (0 : ℝ) <= (N : ℝ) by positivity, sq_nonneg (N : ℝ)]

lemma szabo_strong_aux :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (maxArithInterCard N : ℝ) - (N : ℝ) ^ 2 / 2) (fun N : ℕ => (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨50, ?_⟩
  filter_upwards [upper_bound_eventually, Filter.eventually_ge_atTop 3] with N hup hN3
  have hlo_nat : (N - 1) * (N - 2) / 2 <= maxArithInterCard N := lower_bound_maxArithInterCard N hN3
  have hlo : (N : ℝ) ^ 2 / 2 - 2 * (N : ℝ) <= (maxArithInterCard N : ℝ) := by
    have h1 : (N - 1) * (N - 2) <= 2 * ((N - 1) * (N - 2) / 2) + 1 := by omega
    have h1R : ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) <= 2 * (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega : 1 <= N), Nat.cast_sub (by omega : 2 <= N)] at h1R
    push_cast at h1R
    have hloR : (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) <= (maxArithInterCard N : ℝ) := by exact_mod_cast hlo_nat
    have hN3R : (3 : ℝ) <= (N : ℝ) := by exact_mod_cast hN3
    linarith [h1R, hloR, show ((N : ℝ) - 1) * ((N : ℝ) - 2) = (N : ℝ) ^ 2 - 3 * (N : ℝ) + 2 by ring]
  have hhi : (maxArithInterCard N : ℝ) <= (N : ℝ) ^ 2 / 2 + 50 * (N : ℝ) := by
    have hle_fl : maxArithInterCard N <= Nat.floor ((N : ℝ) ^ 2 / 2 + 50 * (N : ℝ)) := by
      unfold maxArithInterCard
      refine csSup_le ?_ ?_
      · exact ⟨0, ∅, ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp⟩, rfl⟩
      · rintro n ⟨A, hA, rfl⟩
        exact Nat.le_floor (hup A (isWellInter_of_isArithInterSet hA))
    exact le_trans (by exact_mod_cast hle_fl) (Nat.floor_le (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [hNabs]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]

end OMA.E272

theorem Conjectures.Erdos.P272 : ((
letI := Classical.propDecidable;
let IsAP (S : Finset ℕ) (l : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ S = (Finset.range l).image (fun i => a + i * d);
let IsArithInterSet (N : ℕ) (A : Finset (Finset ℕ)) : Prop :=
  (∀ S ∈ A, S ⊆ Finset.Icc 1 N) ∧
    (A : Set (Finset ℕ)).Pairwise (fun S T => ∃ l : ℕ, 0 < l ∧ IsAP (S ∩ T) l);
let t (N : ℕ) : ℕ := sSup { m : ℕ | ∃ A : Finset (Finset ℕ), IsArithInterSet N A ∧ A.card = m };
Asymptotics.IsBigO Filter.atTop
  (fun N : ℕ => (t N : ℝ) - (N : ℝ) ^ 2 / 2) (fun N : ℕ => (N : ℝ))
)) := by
  dsimp only
  refine (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun N => ?_) Filter.EventuallyEq.rfl).mpr OMA.E272.szabo_strong_aux
  refine congrArg (fun k : ℕ => (k : ℝ) - (N : ℝ) ^ 2 / 2) ?_
  unfold OMA.E272.maxArithInterCard OMA.E272.IsArithInterSet OMA.E272.IsAP
  refine congrArg sSup ?_
  ext m
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun A => and_congr_left' (and_congr_right fun _ => ?_)
  refine forall₅_congr fun S _ T _ _ => exists_congr fun l => and_congr_right fun _ => ?_
  refine exists_congr fun a => exists_congr fun d => and_congr_right fun _ => ?_
  simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_image, Finset.mem_range]
