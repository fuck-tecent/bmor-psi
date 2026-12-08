import Mathlib
import Conjectures.Erdos.P272.Part1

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

lemma empty_kernel_small_bound {N s : ℕ} (hN : 1 <= N) {Sfam : Finset (Finset ℕ)} (hF : IsWellInter N Sfam) (hSfam : ∀ S ∈ Sfam, 1 <= S.card /\ ¬ APSet S /\ S.card <= s) (hempty : ∀ x ∈ Icc 1 N, ∃ T ∈ Sfam, x ∉ T) : (Sfam.card : ℝ) <= (s : ℝ) ^ 2 * (N : ℝ) + 4 * (s : ℝ) * (N : ℝ) * (1 + Real.log N) + 141 * (s : ℝ) ^ 2 * Real.sqrt N := by
 rcases Sfam.eq_empty_or_nonempty with rfl | ⟨S0, hS0⟩
 . simp; positivity
 have hcov : Sfam ⊆ S0.biUnion (fun z => Sfam.filter (fun S => z ∈ S)) := by
   intro S hS
   by_cases hSS0 : S = S0
   . subst hSS0
     obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hSfam S hS).1);exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hS, hz⟩⟩
   . obtain ⟨z, hz⟩ := wellInter_meet hF hS hS0 hSS0
     exact mem_biUnion.mpr ⟨z, mem_of_mem_inter_right hz, mem_filter.mpr ⟨hS, mem_of_mem_inter_left hz⟩⟩
 have hcard_le : (Sfam.card : ℝ) <= ∑ z ∈ S0, ((Sfam.filter (fun S => z ∈ S)).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
 have hterm : ∀ z ∈ S0, ((Sfam.filter (fun S => z ∈ S)).card : ℝ) <= (s : ℝ) * (N : ℝ) + 4 * (N : ℝ) * (1 + Real.log N) + 141 * (s : ℝ) * Real.sqrt N := by
   intro z hz
   let Sz := Sfam.filter (fun S => z ∈ S)
   have hzI : z ∈ Icc 1 N := hF.1 S0 hS0 hz;obtain ⟨Tz, hTzF, hznotT⟩ := hempty z hzI
   have hmeet : ∀ S ∈ Sz, (S ∩ Tz).Nonempty := by
     intro S hS;have hSF := (mem_filter.mp hS).1;have hzS := (mem_filter.mp hS).2;have hSTz : S ≠ Tz := fun h => hznotT (h ▸ hzS)
     exact wellInter_meet hF hSF hTzF hSTz
   obtain ⟨Hz, hHz_sub, hHz_dt, hrem_bd⟩ := szabo_lemma_3_1 hN hzI (isWellInter_subset hF (filter_subset _ _)) (fun S hS => ⟨(mem_filter.mp hS).2, (hSfam S (mem_filter.mp hS).1).2.1⟩) (hF.1 Tz hTzF) hznotT hmeet
   have hHz_le : (Hz.card : ℝ) <= (s : ℝ) * (N : ℝ) := by
     have hch : ∀ S : {S // S ∈ Hz}, ∃ p x, p ∈ Tz /\ x ∈ Icc 1 N /\ IsDeltaTriplet Sz S.1 z p x := by
       rintro ⟨S, hS⟩;obtain ⟨p, hp, x, hx, hdt⟩ := hHz_dt S hS;exact ⟨p, x, mem_of_mem_inter_right hp, hF.1 S (mem_filter.mp (hHz_sub hS)).1 hx, hdt⟩
     choose pH xH hpx using hch
     have hle : Hz.card <= (Tz ×ˢ Icc 1 N).card := by
       rw [<- card_attach]
       refine card_le_card_of_injOn (fun S => (pH S, xH S)) ?_ ?_
       . intro S _
         exact mem_coe.mpr (mem_product.mpr ⟨(hpx S).1, (hpx S).2.1⟩)
       . intro S _ T _ heq
         have hp_eq : pH S = pH T := congrArg Prod.fst heq;have hx_eq : xH S = xH T := congrArg Prod.snd heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
         have hdtS := (hpx S).2.2;have hdtT := (hpx T).2.2;exact hdtS.2.2.2.2.2.2 T.1 (hHz_sub T.2) hST.symm ⟨hdtT.1, hp_eq ▸ hdtT.2.1, hx_eq ▸ hdtT.2.2.1⟩
     rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hle;have hTz_le : Tz.card <= s := (hSfam Tz hTzF).2.2;have hnat : Hz.card <= s * N := le_trans hle (Nat.mul_le_mul_right N hTz_le);exact_mod_cast hnat
   have hTz_R : (Tz.card : ℝ) <= (s : ℝ) := by exact_mod_cast (hSfam Tz hTzF).2.2
   have hsplit : Sz.card = Hz.card + (Sz \ Hz).card := by rw [add_comm]; exact (card_sdiff_add_card_eq_card hHz_sub).symm
   have hsplitR : (Sz.card : ℝ) = (Hz.card : ℝ) + ((Sz \ Hz).card : ℝ) := by exact_mod_cast hsplit
   have h141 : 141 * (Tz.card : ℝ) * Real.sqrt N <= 141 * (s : ℝ) * Real.sqrt N := by
     have : 0 <= 141 * Real.sqrt N := by positivity
     nlinarith
   linarith
 have hS0_le : (S0.card : ℝ) <= (s : ℝ) := by exact_mod_cast (hSfam S0 hS0).2.2
 have hsum : (Sfam.card : ℝ) <= (S0.card : ℝ) * ((s : ℝ) * (N : ℝ) + 4 * (N : ℝ) * (1 + Real.log N) + 141 * (s : ℝ) * Real.sqrt N) := by
   refine le_trans hcard_le (le_trans (sum_le_sum hterm) ?_)
   rw [sum_const, nsmul_eq_mul]
 have hrhs_nn : 0 <= (s : ℝ) * (N : ℝ) + 4 * (N : ℝ) * (1 + Real.log N) + 141 * (s : ℝ) * Real.sqrt N := by
   have : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN);positivity
 have hmul := mul_le_mul_of_nonneg_right hS0_le hrhs_nn;linarith
lemma dyadic_long_AP_bucket {N L : ℕ} (hN : 1 <= N) (hL : 100 <= L) {B : Finset (Finset ℕ)} (hF : IsWellInter N B) (hB : ∀ S ∈ B, ¬ APSet S /\ L <= S.card /\ S.card < 2 * L /\ ∃ P : Finset ℕ, P ⊆ S /\ APSet P /\ 24 * S.card <= 25 * P.card) : (B.card : ℝ) <= 140 * (N : ℝ) ^ 2 / (L : ℝ) := by
 classical
 set b := L / 4
 have hb_ge : 25 <= b := by omega
 have h5b_ge : L <= 5 * b := by omega
 have hdata : ∀ S : {S // S ∈ B}, ∃ (d r k : ℕ) (M : Finset ℕ), 1 <= d /\ d <= 2 * N / L /\ r < d /\ k <= N / (b * d) /\ M ⊆ S.1 /\ (S.1 \ M).Nonempty /\ 25 * (S.1 \ M).card < 2 * L /\ (∀ x ∈ M, x % d = r /\ k * b <= x / d + 2 * L /\ x / d <= k * b + 2 * L) /\ (∀ x ∈ M, M = runPart S.1 x d) /\ (∀ j < b, r + (k * b + j) * d ∈ M) := by
   rintro ⟨S, hS⟩;obtain ⟨hnotAP, hSL, hS2L, P, hPS, hPap, hPcard⟩ := hB S hS;have hP2 : 2 <= P.card := by omega
   obtain ⟨d, hd1, -, -, hPmem, hPcard_d⟩ := apSet_canonical hPap hP2;have hPne : P.Nonempty := card_pos.mp (by omega)
   set a0 := P.min' hPne
   have ha0P : a0 ∈ P := min'_mem P hPne;have ha0S : a0 ∈ S := hPS ha0P
   set M := runPart S a0 d
   have hMS : M ⊆ S := runPart_subset S a0 d
   have hPM : P ⊆ M := by
     intro x hx;rw [mem_runPart];have hxm := (hPmem x).mp hx;have ha0m := (hPmem a0).mp ha0P
     refine ⟨hPS hx, hxm.2.2.trans ha0m.2.2.symm, fun y hy1 hy2 hym => hPS ((hPmem y).mpr ?_)⟩
     exact ⟨by omega, by omega, hym.trans ha0m.2.2⟩
   have hMcard : P.card <= M.card := card_le_card hPM;have hM_ap : APSet M := runPart_isAP ha0S (by omega);have hM2 : 2 <= M.card := by omega
   have hdiff_ne : (S \ M).Nonempty := by
     by_contra hE;rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE;exact hnotAP (Finset.Subset.antisymm hE hMS ▸ hM_ap)
   have hdiff_card : 25 * (S \ M).card < 2 * L := by
     have hadd := card_sdiff_add_card_eq_card hMS;omega
   have hMne : M.Nonempty := card_pos.mp (by omega)
   set lo := M.min' hMne
   set hi := M.max' hMne
   have hloM : lo ∈ M := min'_mem M hMne;have hhiM : hi ∈ M := max'_mem M hMne
   set r := a0 % d
   have hM_mod : ∀ x ∈ M, x % d = r := fun x hx => ((mem_runPart S a0 d x).mp hx).2.1
   have hM_eq_rp : ∀ x ∈ M, M = runPart S x d := fun x hx => (runPart_eq_of_mem (by omega) hx).symm
   have hM_fill : ∀ y, lo <= y -> y <= hi -> y % d = r -> y ∈ M := by
     intro y hy1 hy2 hym;have hlo_rp := (mem_runPart S a0 d lo).mp hloM;have hhi_rp := (mem_runPart S a0 d hi).mp hhiM
     have hyS : y ∈ S := by
       rcases le_total y a0 with hle | hle
       . exact hlo_rp.2.2 y (by omega) (by omega) hym
       . exact hhi_rp.2.2 y (by omega) (by omega) hym
     rw [mem_runPart]
     refine ⟨hyS, hym, fun w hw1 hw2 hwm => ?_⟩
     rcases le_total w a0 with hle | hle
     . exact hlo_rp.2.2 w (by omega) (by omega) hwm
     . exact hhi_rp.2.2 w (by omega) (by omega) hwm
   have hM_card_eq : M.card = hi / d - lo / d + 1 := by
     have hbij : M.card = (Icc (lo / d) (hi / d)).card := by
       refine card_bij (fun x _ => x / d) ?_ ?_ ?_
       . intro x hx
         exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le M x hx), Nat.div_le_div_right (le_max' M x hx)⟩
       . intro x1 hx1 x2 hx2 hq
         have h1 := Nat.div_add_mod x1 d;have h2 := Nat.div_add_mod x2 d;have hm1 := hM_mod x1 hx1;have hm2 := hM_mod x2 hx2;have hq' : x1 / d = x2 / d := hq;rw [hq', hm1] at h1; rw [hm2] at h2; omega
       . intro t ht
         obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht;have hlo_eq := Nat.div_add_mod lo d;have hhi_eq := Nat.div_add_mod hi d;have hlo_m := hM_mod lo hloM;have hhi_m := hM_mod hi hhiM;have hrm : r < d := Nat.mod_lt a0 (by omega)
         refine ⟨d * t + r, hM_fill (d * t + r) ?_ ?_ ?_, ?_⟩
         . have : d * (lo / d) <= d * t := Nat.mul_le_mul_left d ht1
           omega
         . have : d * t <= d * (hi / d) := Nat.mul_le_mul_left d ht2
           omega
         . rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
         . rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrm, add_zero]
     have hlo_le_hi' : lo / d <= hi / d := Nat.div_le_div_right (min'_le M hi hhiM);rw [hbij, Nat.card_Icc]; omega
   have hlo_le_hi : lo <= hi := min'_le M hi hhiM;have hhiN : hi <= N := (mem_Icc.mp (hF.1 S hS (hMS hhiM))).2;have hlo1 : 1 <= lo := (mem_Icc.mp (hF.1 S hS (hMS hloM))).1
   have hd_le : d <= 2 * N / L := by
     have hspan : (M.card - 1) * d <= hi - lo := by
       have h1 := Nat.div_add_mod lo d;have h2 := Nat.div_add_mod hi d;rw [hM_mod lo hloM] at h1; rw [hM_mod hi hhiM] at h2;have hsub : hi / d - lo / d = M.card - 1 := by omega
       have hmul_sub : (M.card - 1) * d = d * (hi / d) - d * (lo / d) := by rw [<- hsub, Nat.sub_mul, Nat.mul_comm _ d, Nat.mul_comm _ d]
       omega
     have hL2 : L * d <= 2 * N := by
       have : L <= 2 * (M.card - 1) := by omega
       have h1 := Nat.mul_le_mul_right d this;have h2 : 2 * (M.card - 1) * d = 2 * ((M.card - 1) * d) := by ring
       omega
     exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hL2)
   set tlo := lo / d
   set thi := hi / d
   set k := (tlo + b - 1) / b
   have hk_ge : tlo <= k * b := by
     have hlt := Nat.lt_div_mul_add (a := tlo + b - 1) (b := b) (by omega);change tlo + b - 1 < k * b + b at hlt;omega
   have hk_le_tlo : k * b <= tlo + b - 1 := Nat.div_mul_le_self (tlo + b - 1) b
   have hk_hi : k * b + (b - 1) <= thi := by
     have hlo_le_hi' : tlo <= thi := Nat.div_le_div_right hlo_le_hi;have hM_ge : 2 * b <= M.card := by have := card_le_card hPM; omega
     have hsub1 : tlo + b - 1 = tlo + (b - 1) := Nat.add_sub_assoc (by omega : 1 <= b) tlo;have h1 : k * b <= tlo + (b - 1) := hsub1 ▸ hk_le_tlo
     have h2 : tlo + (M.card - 1) = thi := by
       have : thi - tlo = M.card - 1 := by omega
       rw [<- this, Nat.add_sub_of_le hlo_le_hi']
     calc k * b + (b - 1) <= (tlo + (b - 1)) + (b - 1) := Nat.add_le_add_right h1 _
       _ <= tlo + (M.card - 1) := by omega
       _ = thi := h2
   have hk_bound : k <= N / (b * d) := by
     have h1 : k * (b * d) <= hi := by
       have h2 : d * (k * b) <= d * thi := Nat.mul_le_mul_left d (by omega);have h3 : d * thi + hi % d = hi := Nat.div_add_mod hi d;have h4 : k * (b * d) = d * (k * b) := by ring
       omega
     exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (le_trans h1 hhiN)
   refine ⟨d, r, k, M, hd1, hd_le, Nat.mod_lt a0 (by omega), hk_bound, hMS, hdiff_ne, hdiff_card, ?_, hM_eq_rp, ?_⟩
   . intro x hx
     have hxd1 : tlo <= x / d := Nat.div_le_div_right (min'_le M x hx);have hxd2 : x / d <= thi := Nat.div_le_div_right (le_max' M x hx);have hMle2L : M.card < 2 * L := lt_of_le_of_lt (card_le_card hMS) hS2L;change M.card = thi - tlo + 1 at hM_card_eq;exact ⟨hM_mod x hx, by omega, by omega⟩
   . intro j hj
     have hlo_eq : d * tlo + lo % d = lo := Nat.div_add_mod lo d;have hhi_eq : d * thi + hi % d = hi := Nat.div_add_mod hi d;rw [hM_mod lo hloM] at hlo_eq; rw [hM_mod hi hhiM] at hhi_eq;have hrm : r < d := Nat.mod_lt a0 (by omega)
     refine hM_fill (r + (k * b + j) * d) ?_ ?_ ?_
     . have : tlo * d <= (k * b + j) * d := Nat.mul_le_mul_right d (by omega)
       rw [Nat.mul_comm tlo d] at this; omega
     . have : (k * b + j) * d <= thi * d := Nat.mul_le_mul_right d (by omega)
       rw [Nat.mul_comm thi d] at this; omega
     . rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
 choose dS rS kS MS hSdata using hdata
 have hbucket_disj : ∀ (S T : {S // S ∈ B}), S ≠ T -> dS S = dS T -> rS S = rS T -> kS S = kS T -> Disjoint (S.1 \ MS S) (T.1 \ MS T) := by
   intro S T hST hd_eq hr_eq hk_eq
   set d := dS S; set r := rS S; set k := kS S
   have hST1 : S.1 ≠ T.1 := fun h => hST (Subtype.ext h)
   have hAP_inter := hF.2 S.1 S.2 T.1 T.2 hST1
   have hblk_sub : ∀ j < b, r + (k * b + j) * d ∈ S.1 ∩ T.1 := by
     intro j hj;have h1 := (hSdata S).2.2.2.2.2.2.2.2.2 j hj;have h2 := (hSdata T).2.2.2.2.2.2.2.2.2 j hj;rw [<- hd_eq, <- hr_eq, <- hk_eq] at h2;exact mem_inter.mpr ⟨(hSdata S).2.2.2.2.1 h1, (hSdata T).2.2.2.2.1 h2⟩
   have h0mem : r + k * b * d ∈ S.1 ∩ T.1 := by simpa using hblk_sub 0 (by omega)
   have h1mem : r + (k * b + 1) * d ∈ S.1 ∩ T.1 := hblk_sub 1 (by omega);have hd1 : 1 <= d := (hSdata S).1
   have hinter2 : 2 <= (S.1 ∩ T.1).card := by
     have hne01 : r + k * b * d ≠ r + (k * b + 1) * d := by
       have : (k * b + 1) * d = k * b * d + d := by ring
       omega
     exact one_lt_card.mpr ⟨_, h0mem, _, h1mem, hne01⟩
   obtain ⟨d', hd'1, -, -, hinter_mem, -⟩ := apSet_canonical hAP_inter hinter2;have h0m := (hinter_mem _).mp h0mem;have h1m := (hinter_mem _).mp h1mem
   have hd'_dvd : d' ∣ d := by
     have hmod : (r + (k * b + 1) * d) % d' = (r + k * b * d) % d' := h1m.2.2.trans h0m.2.2.symm
     have hsub : r + (k * b + 1) * d - (r + k * b * d) = d := by
       have : (k * b + 1) * d = k * b * d + d := by ring
       omega
     have hle : r + k * b * d <= r + (k * b + 1) * d := by
       have : (k * b + 1) * d = k * b * d + d := by ring
       omega
     have hdvd := (Nat.modEq_iff_dvd' hle).mp hmod.symm;rwa [hsub] at hdvd
   have hd'_eq : d' = d := by
     by_contra hne;have hd'_lt : d' < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd'_dvd) hne
     have hmaps : ∀ j ∈ range (b - 1), r + (k * b + j) * d + d' ∈ S.1 \ MS S := by
       intro j hj;have hjlt : j < b - 1 := mem_range.mp hj;have hlast := (hinter_mem _).mp (hblk_sub (b - 1) (by omega))
       have hlo_le : r + k * b * d <= r + (k * b + j) * d + d' := by
         have : k * b * d <= (k * b + j) * d := Nat.mul_le_mul_right d (by omega);omega
       have hhi_le : r + (k * b + j) * d + d' <= r + (k * b + (b - 1)) * d := by
         have h1 : (k * b + j + 1) * d <= (k * b + (b - 1)) * d := Nat.mul_le_mul_right d (by omega);have h2 : (k * b + j + 1) * d = (k * b + j) * d + d := by ring
         omega
       have hmod' : (r + (k * b + j) * d + d') % d' = (r + k * b * d) % d' := by
         have hjm := (hinter_mem _).mp (hblk_sub j (by omega));rw [Nat.add_mod_right, hjm.2.2, <- h0m.2.2]
       have hin : r + (k * b + j) * d + d' ∈ S.1 ∩ T.1 := (hinter_mem _).mpr ⟨by omega, by omega, hmod'.trans h0m.2.2⟩
       refine Finset.mem_sdiff.mpr ⟨mem_of_mem_inter_left hin, fun hmemM => ?_⟩
       have hm := ((hSdata S).2.2.2.2.2.2.2.1 _ hmemM).1;have hr_lt : r < d := (hSdata S).2.2.1
       have hmod_d : (r + (k * b + j) * d + d') % d = (r + d') % d := by
         have : r + (k * b + j) * d + d' = (r + d') + (k * b + j) * d := by ring
         rw [this, Nat.add_mul_mod_self_right]
       rw [hmod_d] at hm
       have hd'_mod : d' % d = 0 := by
         have hm' : (r + d') % d = r % d := by rw [Nat.mod_eq_of_lt hr_lt]; exact hm
         have hdvd := (Nat.modEq_iff_dvd' (Nat.le_add_right r d')).mp hm'.symm;rw [Nat.add_sub_cancel_left] at hdvd;exact Nat.mod_eq_zero_of_dvd hdvd
       rw [Nat.mod_eq_of_lt hd'_lt] at hd'_mod;omega
     have hinj : Set.InjOn (fun j => r + (k * b + j) * d + d') (range (b - 1) : Set ℕ) := by
       intro j1 _ j2 _ hjeq;dsimp only at hjeq;have h1 : (k * b + j1) * d = (k * b + j2) * d := by omega
       have h2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h1;omega
     have hcard := card_le_card_of_injOn _ (fun j hj => mem_coe.mpr (hmaps j (mem_coe.mp hj))) hinj;rw [card_range] at hcard;have hdiff_bd := (hSdata S).2.2.2.2.2.2.1;omega
   rw [Finset.disjoint_left];intro w hwS hwT;have hwInter : w ∈ S.1 ∩ T.1 := mem_inter.mpr ⟨(Finset.mem_sdiff.mp hwS).1, (Finset.mem_sdiff.mp hwT).1⟩;have h0inM : r + k * b * d ∈ MS S := by simpa using (hSdata S).2.2.2.2.2.2.2.2.2 0 (by omega)
   have hMeq := (hSdata S).2.2.2.2.2.2.2.2.1 (r + k * b * d) h0inM;apply (Finset.mem_sdiff.mp hwS).2;rw [hMeq, mem_runPart];have hwm := (hinter_mem w).mp hwInter;rw [hd'_eq] at hwm h0m hinter_mem
   refine ⟨(Finset.mem_sdiff.mp hwS).1, hwm.2.2.trans h0m.2.2.symm, fun y hy1 hy2 hym => ?_⟩
   exact mem_of_mem_inter_left ((hinter_mem y).mpr ⟨by omega, by omega, hym.trans h0m.2.2⟩)
 let Triples := (Icc 1 (2 * N / L)).biUnion (fun d =>
   (range d).biUnion (fun r =>
     (range (N / (b * d) + 1)).image (fun k => (d, r, k))))
 let buck : ℕ × ℕ × ℕ -> Finset {S // S ∈ B} := fun t =>
   B.attach.filter (fun S => (dS S, rS S, kS S) = t)
 have hTriples_card : (Triples.card : ℝ) <= 14 * (N : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
   have h1 : Triples.card <= ∑ d ∈ Icc 1 (2 * N / L), d * (N / (b * d) + 1) := by
     refine le_trans card_biUnion_le (sum_le_sum fun d _ => ?_)
     refine le_trans card_biUnion_le ?_
     have h2 : ∑ r ∈ range d, ((range (N / (b * d) + 1)).image (fun k => (d, r, k))).card <= ∑ _r ∈ range d, (N / (b * d) + 1) := sum_le_sum fun r _ => le_trans card_image_le (by rw [card_range])
     refine le_trans h2 ?_
     rw [sum_const, card_range, smul_eq_mul]
   have h2 : ∑ d ∈ Icc 1 (2 * N / L), d * (N / (b * d) + 1) <= ∑ d ∈ Icc 1 (2 * N / L), (N / b + 2 * N / L) := by
     apply sum_le_sum; intro d hd;have hd1 := (mem_Icc.mp hd).1;have hd2 := (mem_Icc.mp hd).2
     have hmul_le : d * (N / (b * d)) <= N / b := by
       have h3 : (d * (N / (b * d))) * b <= N := by
         have : d * (N / (b * d)) * b = (N / (b * d)) * (b * d) := by ring
         rw [this]; exact Nat.div_mul_le_self N (b * d)
       exact (Nat.le_div_iff_mul_le (by omega)).mpr h3
     rw [mul_add, mul_one]; omega
   have h3 : Triples.card <= (2 * N / L) * (N / b + 2 * N / L) := by
     refine le_trans (le_trans h1 h2) ?_
     rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
   have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
   have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
   have h3R : (Triples.card : ℝ) <= ((2 * N / L : ℕ) : ℝ) * (((N / b : ℕ) : ℝ) + ((2 * N / L : ℕ) : ℝ)) := by exact_mod_cast h3
   have hdiv1 : ((2 * N / L : ℕ) : ℝ) <= 2 * (N : ℝ) / (L : ℝ) := by rw [le_div_iff₀ hLpos]; exact_mod_cast Nat.div_mul_le_self (2 * N) L
   have hdiv2 : ((N / b : ℕ) : ℝ) <= 5 * (N : ℝ) / (L : ℝ) := by
     have ha : ((N / b : ℕ) : ℝ) <= (N : ℝ) / (b : ℝ) := by rw [le_div_iff₀ hbpos]; exact_mod_cast Nat.div_mul_le_self N b
     have hb : (N : ℝ) / (b : ℝ) <= 5 * (N : ℝ) / (L : ℝ) := by
       rw [div_le_div_iff₀ hbpos hLpos];have h5R : (L : ℝ) <= 5 * (b : ℝ) := by exact_mod_cast h5b_ge
       nlinarith [Nat.cast_nonneg (α := ℝ) N]
     linarith
   have hprod : (2 * (N : ℝ) / (L : ℝ)) * (5 * (N : ℝ) / (L : ℝ) + 2 * (N : ℝ) / (L : ℝ)) = 14 * (N : ℝ) ^ 2 / (L : ℝ) ^ 2 := by ring
   have hsum_bd : ((N / b : ℕ) : ℝ) + ((2 * N / L : ℕ) : ℝ) <= 5 * (N : ℝ) / (L : ℝ) + 2 * (N : ℝ) / (L : ℝ) := by linarith
   have hmul := mul_le_mul hdiv1 hsum_bd (by positivity) (by positivity);linarith
 have hcovB : B.attach ⊆ Triples.biUnion buck := by
   intro S _;obtain ⟨hd1, hd2, hr, hk, -⟩ := hSdata S
   refine mem_biUnion.mpr ⟨(dS S, rS S, kS S), ?_, mem_filter.mpr ⟨mem_attach _ _, rfl⟩⟩
   exact mem_biUnion.mpr ⟨dS S, mem_Icc.mpr ⟨hd1, hd2⟩, mem_biUnion.mpr ⟨rS S, mem_range.mpr hr, mem_image.mpr ⟨kS S, mem_range.mpr (by omega), rfl⟩⟩⟩
 let Heavy := Triples.filter (fun t => 4 * L < (buck t).card)
 let Light := Triples.filter (fun t => (buck t).card <= 4 * L)
 have hB_split : B.card <= (∑ t ∈ Light, (buck t).card) + (∑ t ∈ Heavy, (buck t).card) := by
   rw [<- card_attach]
   refine le_trans (le_trans (card_le_card hcovB) card_biUnion_le) ?_
   have heq : Triples = Light ∪ Heavy := by
     ext t; simp only [Light, Heavy, mem_union, mem_filter]
     constructor
     . intro ht; rcases le_or_gt (buck t).card (4 * L) with h | h
       . left; exact ⟨ht, h⟩
       . right; exact ⟨ht, h⟩
     . rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
   have hdisj : Disjoint Light Heavy := by
     rw [Finset.disjoint_left]; intro t h1 h2;have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
   conv_lhs => rw [heq, sum_union hdisj]
 have hLight_bd : ((∑ t ∈ Light, (buck t).card : ℕ) : ℝ) <= 56 * (N : ℝ) ^ 2 / (L : ℝ) := by
   have h1 : ∑ t ∈ Light, (buck t).card <= Triples.card * (4 * L) := by
     calc ∑ t ∈ Light, (buck t).card <= ∑ _t ∈ Light, (4 * L) :=
           sum_le_sum fun t ht => (mem_filter.mp ht).2
       _ = Light.card * (4 * L) := by rw [sum_const, smul_eq_mul]
       _ <= Triples.card * (4 * L) := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
   have h1R : ((∑ t ∈ Light, (buck t).card : ℕ) : ℝ) <= (Triples.card : ℝ) * (4 * (L : ℝ)) := by exact_mod_cast h1
   have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
   have h2 := mul_le_mul_of_nonneg_right hTriples_card (show (0 : ℝ) <= 4 * (L : ℝ) by positivity);have h3 : 14 * (N : ℝ) ^ 2 / (L : ℝ) ^ 2 * (4 * (L : ℝ)) = 56 * (N : ℝ) ^ 2 / (L : ℝ) := by field_simp; ring
   linarith
 have hbuck_le_N : ∀ t, (buck t).card <= N := by
   intro t;have hch : ∀ S : {S // S ∈ buck t}, ∃ v, v ∈ S.1.1 \ MS S.1 := fun ⟨S, _⟩ => (hSdata S).2.2.2.2.2.1
   choose vS hvS using hch
   have hle : (buck t).card <= (Icc 1 N).card := by
     rw [<- card_attach]
     refine card_le_card_of_injOn vS ?_ ?_
     . intro S _
       exact mem_coe.mpr (hF.1 S.1.1 S.1.2 (Finset.sdiff_subset (hvS S)))
     . intro S _ T _ heq
       by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
       have htS := (mem_filter.mp S.2).2;have htT := (mem_filter.mp T.2).2;have hd_eq : dS S.1 = dS T.1 := congrArg Prod.fst (htS.trans htT.symm);have hr_eq : rS S.1 = rS T.1 := congrArg (fun p => p.2.1) (htS.trans htT.symm);have hk_eq : kS S.1 = kS T.1 := congrArg (fun p => p.2.2) (htS.trans htT.symm);exact Finset.disjoint_left.mp (hbucket_disj S.1 T.1 hST hd_eq hr_eq hk_eq) (hvS S) (heq ▸ hvS T)
   rwa [Nat.card_Icc, Nat.add_sub_cancel] at hle
 have hHeavy_bd : ((∑ t ∈ Heavy, (buck t).card : ℕ) : ℝ) <= 84 * (N : ℝ) ^ 2 / (L : ℝ) := by
   have hU_card_tight : ∀ t ∈ Triples, ((buck t).biUnion (fun S => MS S)).card <= 4 * L := by
     intro t _
     let d := t.1; let r := t.2.1; let k := t.2.2
     have hsub : (buck t).biUnion (fun S => MS S) ⊆ (Icc (k * b + 1 - 2 * L) (k * b + 2 * L - 1)).image (fun q => q * d + r) := by
       intro x hx;obtain ⟨S, hSb, hxM⟩ := mem_biUnion.mp hx;have hteq := (mem_filter.mp hSb).2;have hd_eq : dS S = d := congrArg Prod.fst hteq;have hr_eq : rS S = r := congrArg (fun p => p.2.1) hteq;have hk_eq : kS S = k := congrArg (fun p => p.2.2) hteq;have ⟨hxm, hx1, hx2⟩ := (hSdata S).2.2.2.2.2.2.2.1 x hxM;have hd1 : 1 <= d := hd_eq ▸ (hSdata S).1
       have hx0M : r + k * b * d ∈ MS S := by
         have := (hSdata S).2.2.2.2.2.2.2.2.2 0 (by omega)
         simpa [hd_eq, hr_eq, hk_eq] using this
       have hMlt : (MS S).card < 2 * L := lt_of_le_of_lt (card_le_card (hSdata S).2.2.2.2.1) (hB S.1 S.2).2.2.1
       have hMeq : MS S = runPart S.1 (r + k * b * d) d := by
         have := (hSdata S).2.2.2.2.2.2.2.2.1 _ hx0M;rwa [hd_eq] at this
       have hrp := (mem_runPart S.1 (r + k * b * d) d x).mp (hMeq ▸ hxM);have hrm : r < d := by rw [<- hd_eq, <- hr_eq]; exact (hSdata S).2.2.1
       rw [hd_eq, hr_eq] at hxm
       have hxdiff : (max (x / d) (k * b) - min (x / d) (k * b)) + 1 <= (MS S).card := by
         set loq := min (x / d) (k * b)
         set hiq := max (x / d) (k * b)
         have hsubI : (Icc loq hiq).image (fun q => q * d + r) ⊆ MS S := by
           intro y hy;obtain ⟨q, hq, rfl⟩ := mem_image.mp hy;have hqI := mem_Icc.mp hq;have hx_eq : d * (x / d) + r = x := by have := Nat.div_add_mod x d; rwa [hxm] at this
           have hmin_eq : min (r + k * b * d) x = loq * d + r := by
             dsimp only [loq]
             rcases le_total (x / d) (k * b) with hle | hle
             . have h2 : x <= r + k * b * d := by
                 have := Nat.mul_le_mul_right d hle; rw [Nat.mul_comm d] at hx_eq; omega
               rw [min_eq_right h2, min_eq_left hle]; rw [Nat.mul_comm d] at hx_eq; omega
             . have h2 : r + k * b * d <= x := by
                 have := Nat.mul_le_mul_right d hle; rw [Nat.mul_comm d] at hx_eq; omega
               rw [min_eq_left h2, min_eq_right hle]; omega
           have hmax_eq : max (r + k * b * d) x = hiq * d + r := by
             dsimp only [hiq]
             rcases le_total (x / d) (k * b) with hle | hle
             . have h2 : x <= r + k * b * d := by
                 have := Nat.mul_le_mul_right d hle; rw [Nat.mul_comm d] at hx_eq; omega
               rw [max_eq_left h2, max_eq_right hle]; omega
             . have h2 : r + k * b * d <= x := by
                 have := Nat.mul_le_mul_right d hle; rw [Nat.mul_comm d] at hx_eq; omega
               rw [max_eq_right h2, max_eq_left hle]; rw [Nat.mul_comm d] at hx_eq; omega
           have hq_lo : loq * d <= q * d := Nat.mul_le_mul_right d hqI.1;have hq_hi : q * d <= hiq * d := Nat.mul_le_mul_right d hqI.2;have hyS : q * d + r ∈ S.1 := hrp.2.2 (q * d + r) (by omega) (by omega) (by rw [Nat.mul_add_mod', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]);rw [hMeq, mem_runPart]
           refine ⟨hyS, by rw [Nat.mul_add_mod', Nat.add_mul_mod_self_right], fun w hw1 hw2 hwm => ?_⟩
           exact hrp.2.2 w (by omega) (by omega) hwm
         have hinjI : Set.InjOn (fun q => q * d + r) (Icc loq hiq : Set ℕ) := by
           intro q1 _ q2 _ heq; dsimp only at heq;exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)
         have hcardI := card_le_card hsubI;rw [card_image_of_injOn hinjI, Nat.card_Icc] at hcardI;have hle_lh : loq <= hiq := by dsimp only [loq, hiq]; exact min_le_max
         change hiq + 1 - loq <= (MS S).card at hcardI;change (hiq - loq) + 1 <= (MS S).card;omega
       have hxd_lo : k * b + 1 - 2 * L <= x / d := by
         rcases le_total (x / d) (k * b) with h | h
         . rw [max_eq_right h, min_eq_left h] at hxdiff
           exact Nat.sub_le_of_le_add (by omega)
         . exact Nat.sub_le_of_le_add (by omega)
       have hxd_hi : x / d <= k * b + 2 * L - 1 := by
         rcases le_total (x / d) (k * b) with h | h
         . omega
         . rw [max_eq_left h, min_eq_right h] at hxdiff; omega
       refine mem_image.mpr ⟨x / d, mem_Icc.mpr ⟨hxd_lo, hxd_hi⟩, ?_⟩
       have hdm := Nat.div_add_mod x d; rw [hxm] at hdm; rw [Nat.mul_comm]; omega
     refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
     rw [Nat.card_Icc]; omega
   have hheavy_close : ∀ t1 ∈ Heavy, ∀ t2 ∈ Heavy, t1.1 = t2.1 -> t1.2.1 = t2.2.1 /\ t1.2.2 <= t2.2.2 + 20 /\ t2.2.2 <= t1.2.2 + 20 := by
     intro t1 ht1 t2 ht2 hd_eq;have ht1T := (mem_filter.mp ht1).1;have ht2T := (mem_filter.mp ht2).1;have hcard1 := (mem_filter.mp ht1).2;have hcard2 := (mem_filter.mp ht2).2
     let U2 := (buck t2).biUnion (fun S => MS S)
     have hU2_le : U2.card <= 4 * L := hU_card_tight t2 ht2T
     have hex_S1 : ∃ S1 ∈ buck t1, Disjoint (S1.1 \ MS S1) U2 := by
       by_contra hall;push Not at hall
       have hch : ∀ S : {S // S ∈ buck t1}, ∃ w, w ∈ S.1.1 \ MS S.1 /\ w ∈ U2 := by
         rintro ⟨S, hS⟩;have hnd := hall S hS;rw [Finset.not_disjoint_iff] at hnd;exact hnd
       choose wS hwS using hch
       have hle : (buck t1).card <= U2.card := by
         rw [<- card_attach]
         refine card_le_card_of_injOn wS (fun S _ => mem_coe.mpr (hwS S).2) ?_
         intro S _ T _ heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
         have hts := (mem_filter.mp S.2).2.trans (mem_filter.mp T.2).2.symm;exact Finset.disjoint_left.mp (hbucket_disj S.1 T.1 hST (congrArg Prod.fst hts) (congrArg (fun p => p.2.1) hts) (congrArg (fun p => p.2.2) hts)) (hwS S).1 (heq ▸ (hwS T).1)
       omega
     obtain ⟨S1, hS1b, hS1_disj⟩ := hex_S1
     have hex_T1 : ∃ T1 ∈ buck t2, Disjoint (T1.1 \ MS T1) S1.1 := by
       by_contra hall;push Not at hall
       have hch : ∀ T : {T // T ∈ buck t2}, ∃ w, w ∈ T.1.1 \ MS T.1 /\ w ∈ S1.1 := by
         rintro ⟨T, hT⟩;exact Finset.not_disjoint_iff.mp (hall T hT)
       choose wT hwT using hch
       have hle : (buck t2).card <= S1.1.card := by
         rw [<- card_attach]
         refine card_le_card_of_injOn wT (fun T _ => mem_coe.mpr (hwT T).2) ?_
         intro T _ U _ heq;by_contra hne;have hTU : T.1 ≠ U.1 := fun h => hne (Subtype.ext h)
         have hts := (mem_filter.mp T.2).2.trans (mem_filter.mp U.2).2.symm;exact Finset.disjoint_left.mp (hbucket_disj T.1 U.1 hTU (congrArg Prod.fst hts) (congrArg (fun p => p.2.1) hts) (congrArg (fun p => p.2.2) hts)) (hwT T).1 (heq ▸ (hwT U).1)
       have hS1lt := (hB S1.1 S1.2).2.2.1;omega
     obtain ⟨T1, hT1b, hT1_disj⟩ := hex_T1
     have hex_w : ∃ w, w ∈ MS S1 /\ w ∈ MS T1 := by
       by_cases hST1 : S1.1 = T1.1
       . have hw := (hSdata S1).2.2.2.2.2.2.2.2.2 0 (by omega)
         have hS1T1 : S1 = T1 := Subtype.ext hST1;exact ⟨_, hw, hS1T1 ▸ hw⟩
       . obtain ⟨w, hw⟩ := wellInter_meet hF S1.2 T1.2 hST1
         have hwS1 := mem_of_mem_inter_left hw;have hwT1 := mem_of_mem_inter_right hw
         have hwMT1 : w ∈ MS T1 := by
           by_contra hnot;exact Finset.disjoint_left.mp hT1_disj (Finset.mem_sdiff.mpr ⟨hwT1, hnot⟩) hwS1
         have hwU2 : w ∈ U2 := mem_biUnion.mpr ⟨T1, hT1b, hwMT1⟩
         have hwMS1 : w ∈ MS S1 := by
           by_contra hnot;exact Finset.disjoint_left.mp hS1_disj (Finset.mem_sdiff.mpr ⟨hwS1, hnot⟩) hwU2
         exact ⟨w, hwMS1, hwMT1⟩
     obtain ⟨w, hw1, hw2⟩ := hex_w;have ht1eq := (mem_filter.mp hS1b).2;have ht2eq := (mem_filter.mp hT1b).2;have h1 := (hSdata S1).2.2.2.2.2.2.2.1 w hw1;have h2 := (hSdata T1).2.2.2.2.2.2.2.1 w hw2;have hd1eq : dS S1 = t1.1 := congrArg Prod.fst ht1eq;have hr1eq : rS S1 = t1.2.1 := congrArg (fun p => p.2.1) ht1eq;have hk1eq : kS S1 = t1.2.2 := congrArg (fun p => p.2.2) ht1eq;have hd2eq : dS T1 = t2.1 := congrArg Prod.fst ht2eq;have hr2eq : rS T1 = t2.2.1 := congrArg (fun p => p.2.1) ht2eq;have hk2eq : kS T1 = t2.2.2 := congrArg (fun p => p.2.2) ht2eq;rw [hd1eq, hr1eq, hk1eq] at h1
     rw [hd2eq, hr2eq, hk2eq, <- hd_eq] at h2
     refine ⟨h1.1.symm.trans h2.1, ?_, ?_⟩
     . have : t1.2.2 * b <= t2.2.2 * b + 4 * L := by omega
       have : t1.2.2 * b <= (t2.2.2 + 20) * b := by
         have h20 : 4 * L <= 20 * b := by omega
         have : (t2.2.2 + 20) * b = t2.2.2 * b + 20 * b := by ring
         omega
       exact Nat.le_of_mul_le_mul_right this (by omega)
     . have : t2.2.2 * b <= t1.2.2 * b + 4 * L := by omega
       have : t2.2.2 * b <= (t1.2.2 + 20) * b := by
         have h20 : 4 * L <= 20 * b := by omega
         have : (t1.2.2 + 20) * b = t1.2.2 * b + 20 * b := by ring
         omega
       exact Nat.le_of_mul_le_mul_right this (by omega)
   have hHeavy_card : Heavy.card <= (2 * N / L) * 41 := by
     have hcovH : Heavy ⊆ (Icc 1 (2 * N / L)).biUnion (fun d => Heavy.filter (fun t => t.1 = d)) := by
       intro t ht;have htT := (mem_filter.mp ht).1;obtain ⟨d, hd, htd⟩ := mem_biUnion.mp htT;obtain ⟨r, -, htr⟩ := mem_biUnion.mp htd;obtain ⟨k, -, htk⟩ := mem_image.mp htr;have ht1 : t.1 = d := by rw [<- htk]
       exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨ht, ht1⟩⟩
     refine le_trans (card_le_card hcovH) (le_trans card_biUnion_le ?_)
     have hper_d : ∀ d ∈ Icc 1 (2 * N / L), (Heavy.filter (fun t => t.1 = d)).card <= 41 := by
       intro d _
       let Hd := Heavy.filter (fun t => t.1 = d)
       rcases Hd.eq_empty_or_nonempty with hE | ⟨t0, ht0⟩
       . change Hd.card <= 41; rw [hE]; simp
       have hsub_d : Hd ⊆ (Icc (t0.2.2 - 20) (t0.2.2 + 20)).image (fun k => (d, t0.2.1, k)) := by
         intro t ht;have htH := (mem_filter.mp ht).1;have ht1 := (mem_filter.mp ht).2;have ht0H := (mem_filter.mp ht0).1;have ht01 := (mem_filter.mp ht0).2;have ⟨hreq, hk1, hk2⟩ := hheavy_close t htH t0 ht0H (ht1.trans ht01.symm)
         refine mem_image.mpr ⟨t.2.2, mem_Icc.mpr ⟨by omega, hk1⟩, ?_⟩
         exact Prod.ext ht1.symm (Prod.ext hreq.symm rfl)
       refine le_trans (card_le_card hsub_d) (le_trans card_image_le ?_)
       rw [Nat.card_Icc]; omega
     refine le_trans (sum_le_sum hper_d) ?_
     rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
   have hsumH : ∑ t ∈ Heavy, (buck t).card <= (2 * N / L) * 41 * N := by
     calc ∑ t ∈ Heavy, (buck t).card <= ∑ _t ∈ Heavy, N := sum_le_sum fun t _ => hbuck_le_N t
       _ = Heavy.card * N := by rw [sum_const, smul_eq_mul]
       _ <= (2 * N / L) * 41 * N := Nat.mul_le_mul_right N hHeavy_card
   have hsumH_R : ((∑ t ∈ Heavy, (buck t).card : ℕ) : ℝ) <= ((2 * N / L : ℕ) : ℝ) * 41 * (N : ℝ) := by exact_mod_cast hsumH
   have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
   have hdiv : ((2 * N / L : ℕ) : ℝ) <= 2 * (N : ℝ) / (L : ℝ) := by rw [le_div_iff₀ hLpos]; exact_mod_cast Nat.div_mul_le_self (2 * N) L
   have hmul : ((2 * N / L : ℕ) : ℝ) * 41 * (N : ℝ) <= (2 * (N : ℝ) / (L : ℝ)) * 41 * (N : ℝ) := by
     have : 0 <= 41 * (N : ℝ) := by positivity
     nlinarith
   have hrew : (2 * (N : ℝ) / (L : ℝ)) * 41 * (N : ℝ) = 82 * (N : ℝ) ^ 2 / (L : ℝ) := by ring
   have hnn : 0 <= 2 * (N : ℝ) ^ 2 / (L : ℝ) := by positivity
   have h84 : 84 * (N : ℝ) ^ 2 / (L : ℝ) = 82 * (N : ℝ) ^ 2 / (L : ℝ) + 2 * (N : ℝ) ^ 2 / (L : ℝ) := by ring
   linarith
 have hB_R : (B.card : ℝ) <= ((∑ t ∈ Light, (buck t).card : ℕ) : ℝ) + ((∑ t ∈ Heavy, (buck t).card : ℕ) : ℝ) := by exact_mod_cast hB_split
 have h140 : 140 * (N : ℝ) ^ 2 / (L : ℝ) = 56 * (N : ℝ) ^ 2 / (L : ℝ) + 84 * (N : ℝ) ^ 2 / (L : ℝ) := by ring
 linarith
lemma long_AP_nonAP_bound {N s : ℕ} (hN : 1 <= N) (hs : 100 <= s) {B : Finset (Finset ℕ)} (hF : IsWellInter N B) (hB : ∀ S ∈ B, ¬ APSet S /\ s <= S.card /\ ∃ P : Finset ℕ, P ⊆ S /\ APSet P /\ 24 * S.card <= 25 * P.card) : (B.card : ℝ) <= 280 * (N : ℝ) ^ 2 / (s : ℝ) := by
 let K := Nat.log 2 N + 1
 have hcov : B ⊆ (range K).biUnion (fun j =>
     B.filter (fun S => s * 2 ^ j <= S.card /\ S.card < 2 * (s * 2 ^ j))) := by
   intro S hS
   have hScard_le : S.card <= N := by
     have := card_le_card (hF.1 S hS);rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
   have hSs := (hB S hS).2.1
   set j := Nat.log 2 (S.card / s)
   have hq_pos : 1 <= S.card / s := (Nat.one_le_div_iff (by omega)).mpr hSs
   have hj_lt : j < K := by
     have h1 : S.card / s <= N := le_trans (Nat.div_le_self _ _) hScard_le;have h2 := Nat.log_mono_right (b := 2) h1;omega
   have hpow1 : 2 ^ j <= S.card / s := Nat.pow_log_le_self 2 (by omega);have hpow2 : S.card / s < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
   have hmul1 : s * 2 ^ j <= S.card := by
     calc s * 2 ^ j <= s * (S.card / s) := Nat.mul_le_mul_left s hpow1
       _ <= S.card := Nat.mul_div_le S.card s
   have hmul2 : S.card < 2 * (s * 2 ^ j) := by
     have hlt := Nat.lt_div_mul_add (a := S.card) (b := s) (by omega);have h1 : (S.card / s + 1) * s <= 2 ^ (j + 1) * s := Nat.mul_le_mul_right s hpow2;have h2 : 2 ^ (j + 1) * s = 2 * (s * 2 ^ j) := by rw [pow_succ]; ring
     rw [add_mul, one_mul] at h1; omega
   exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨hS, hmul1, hmul2⟩⟩
 have hle : (B.card : ℝ) <= ∑ j ∈ range K, ((B.filter (fun S => s * 2 ^ j <= S.card /\ S.card < 2 * (s * 2 ^ j))).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
 have hterm : ∀ j ∈ range K, ((B.filter (fun S => s * 2 ^ j <= S.card /\ S.card < 2 * (s * 2 ^ j))).card : ℝ) <= 140 * (N : ℝ) ^ 2 / ((s * 2 ^ j : ℕ) : ℝ) := by
   intro j _
   have hL100 : 100 <= s * 2 ^ j := by
     have : 1 <= 2 ^ j := Nat.one_le_pow j 2 (by norm_num);nlinarith
   refine dyadic_long_AP_bucket hN hL100 (isWellInter_subset hF (filter_subset _ _)) ?_
   intro S hS;obtain ⟨hSB, h1, h2⟩ := mem_filter.mp hS;obtain ⟨hnotAP, -, hP⟩ := hB S hSB;exact ⟨hnotAP, h1, h2, hP⟩
 refine le_trans hle (le_trans (sum_le_sum hterm) ?_)
 have hgeom : ∑ j ∈ range K, (140 * (N : ℝ) ^ 2 / ((s * 2 ^ j : ℕ) : ℝ)) = (140 * (N : ℝ) ^ 2 / (s : ℝ)) * ∑ j ∈ range K, ((1 / 2 : ℝ) ^ j) := by
   rw [mul_sum];apply sum_congr rfl; intro j _;push_cast; rw [one_div_pow]; ring
 rw [hgeom]
 have hsum2 : ∑ j ∈ range K, ((1 / 2 : ℝ) ^ j) <= 2 := by
   have hgp := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) K;rw [hgp];have hnn : (0 : ℝ) <= (1 / 2 : ℝ) ^ K := by positivity
   have hrew : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
   linarith
 have hfac : 0 <= 140 * (N : ℝ) ^ 2 / (s : ℝ) := by positivity
 have hmul := mul_le_mul_of_nonneg_left hsum2 hfac;have h280 : 140 * (N : ℝ) ^ 2 / (s : ℝ) * 2 = 280 * (N : ℝ) ^ 2 / (s : ℝ) := by ring
 linarith
lemma simonovits_sos_one_side {N m : ℕ} (hN : 1 <= N) (hm : 200 <= m) (hcop_int : ∀ (b U V : ℕ), 1 <= b -> b <= N -> U < V -> N <= (V - U) ^ 6 -> ((V - U : ℕ) : ℝ) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (((Ioc U V).filter (fun q => Nat.Coprime q b)).card : ℝ)) (hm_large : (N : ℝ) <= (((m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) - 2) ^ 6)) (hm_pos : 4 <= (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ)))) {T : Finset ℕ} (hTsub : T ⊆ Icc 1 N) (hTcard : T.card = m) (hnoAP : ∀ P : Finset ℕ, P ⊆ T -> APSet P -> 49 * P.card < 48 * m) :
   (m : ℝ) ^ 2 / (100000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (((T ×ˢ T).filter (fun p => p.1 < p.2 /\ ¬ (∀ w, 1 <= w -> w <= p.2 -> w % Nat.gcd p.1 p.2 = 0 -> w ∈ T))).card : ℝ) := by
 classical
 let Bad := (T ×ˢ T).filter (fun p => p.1 < p.2 /\ ¬ (∀ w, 1 <= w -> w <= p.2 -> w % Nat.gcd p.1 p.2 = 0 -> w ∈ T))
 let BadSym := (T ×ˢ T).filter (fun p => p.1 ≠ p.2 /\ ¬ (∀ w, 1 <= w -> w <= max p.1 p.2 -> w % Nat.gcd p.1 p.2 = 0 -> w ∈ T))
 have hBad_sym : BadSym.card = 2 * Bad.card := by
   let B1 := BadSym.filter (fun p => p.1 < p.2)
   let B2 := BadSym.filter (fun p => p.2 < p.1)
   have hdisj : Disjoint B1 B2 := by
     rw [Finset.disjoint_left]; intro p h1 h2;have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
   have hunion : BadSym = B1 ∪ B2 := by
     ext p; simp only [B1, B2, BadSym, mem_union, mem_filter]
     constructor
     . rintro ⟨h1, hne, h3⟩
       rcases lt_or_gt_of_ne hne with hlt | hgt
       . left; exact ⟨⟨h1, hne, h3⟩, hlt⟩
       . right; exact ⟨⟨h1, hne, h3⟩, hgt⟩
     . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
   have hB1_eq : B1 = Bad := by
     ext p; simp only [B1, BadSym, Bad, mem_filter]
     constructor
     . rintro ⟨⟨h1, _, h3⟩, hlt⟩
       rw [max_eq_right (le_of_lt hlt)] at h3; exact ⟨h1, hlt, h3⟩
     . rintro ⟨h1, hlt, h3⟩
       refine ⟨⟨h1, ne_of_lt hlt, ?_⟩, hlt⟩
       rwa [max_eq_right (le_of_lt hlt)]
   have hB2_eq : B2.card = B1.card := by
     refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
     . intro p hp
       obtain ⟨hpS, hlt⟩ := mem_filter.mp hp;obtain ⟨hpP, hne, h3⟩ := mem_filter.mp hpS;obtain ⟨h1, h2⟩ := mem_product.mp hpP
       refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, ?_⟩, hlt⟩
       rwa [max_comm, Nat.gcd_comm]
     . intro p1 _ p2 _ heq
       exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
     . intro p hp
       obtain ⟨hpS, hlt⟩ := mem_filter.mp hp;obtain ⟨hpP, hne, h3⟩ := mem_filter.mp hpS;obtain ⟨h1, h2⟩ := mem_product.mp hpP
       refine ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, ?_⟩, hlt⟩, rfl⟩
       rwa [max_comm, Nat.gcd_comm]
   rw [hunion, card_union_of_disjoint hdisj, hB2_eq, hB1_eq]; ring
 by_cases hbig : (m : ℝ) ^ 2 / 40000 <= (Bad.card : ℝ)
 . refine le_trans ?_ hbig
   apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
   have hsq1 : (1 : ℝ) <= Real.sqrt (Real.sqrt (N : ℝ)) := by
     have h1 : (1 : ℝ) <= Real.sqrt (N : ℝ) := by rw [<- Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
     rw [<- Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
   have hlog1 : (1 : ℝ) <= ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 <= Nat.log 2 N + 1)
   nlinarith
 push Not at hbig
 let GoodV := T.filter (fun v => (T.filter (fun u => (u, v) ∈ BadSym)).card * 100 < m)
 have hGoodV_card : 199 * m <= 200 * GoodV.card := by
   let BadV := T.filter (fun v => m <= (T.filter (fun u => (u, v) ∈ BadSym)).card * 100)
   have hpart : GoodV.card + BadV.card = T.card := by
     have h1 : GoodV ∪ BadV = T := by
       ext v; simp only [GoodV, BadV, mem_union, mem_filter]
       constructor
       . rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
       . intro hv; rcases lt_or_ge ((T.filter (fun u => (u, v) ∈ BadSym)).card * 100) m with h | h
         . left; exact ⟨hv, h⟩
         . right; exact ⟨hv, h⟩
     have h2 : Disjoint GoodV BadV := by
       rw [Finset.disjoint_left]; intro v h1 h2;have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     rw [<- card_union_of_disjoint h2, h1]
   have hsum_bad : BadV.card * m <= BadSym.card * 100 := by
     have h1 : BadV.card * m <= ∑ v ∈ BadV, (T.filter (fun u => (u, v) ∈ BadSym)).card * 100 := by
       calc BadV.card * m = ∑ _v ∈ BadV, m := by rw [sum_const, smul_eq_mul]
         _ <= ∑ v ∈ BadV, (T.filter (fun u => (u, v) ∈ BadSym)).card * 100 := sum_le_sum fun v hv => (mem_filter.mp hv).2
     rw [<- sum_mul] at h1
     have h2 : ∑ v ∈ BadV, (T.filter (fun u => (u, v) ∈ BadSym)).card <= BadSym.card := by
       have hsub : BadV.biUnion (fun v => (T.filter (fun u => (u, v) ∈ BadSym)).image (fun u => (u, v))) ⊆ BadSym := by
         intro p hp;obtain ⟨v, -, hpv⟩ := mem_biUnion.mp hp;obtain ⟨u, hu, rfl⟩ := mem_image.mp hpv;exact (mem_filter.mp hu).2
       have hdisj_v : Set.PairwiseDisjoint (BadV : Set ℕ) (fun v => (T.filter (fun u => (u, v) ∈ BadSym)).image (fun u => (u, v))) := by
         intro v1 _ v2 _ hne;change Disjoint _ _;rw [Finset.disjoint_left]; intro p h1 h2;obtain ⟨u1, -, rfl⟩ := mem_image.mp h1;obtain ⟨u2, -, heq⟩ := mem_image.mp h2;exact hne (congrArg Prod.snd heq).symm
       have hcard_u := card_le_card hsub;rw [card_biUnion hdisj_v] at hcard_u
       refine le_trans ?_ hcard_u
       apply sum_le_sum; intro v _;rw [card_image_of_injective _ (fun u1 u2 h => congrArg Prod.fst h)]
     exact le_trans h1 (Nat.mul_le_mul_right 100 h2)
   have hBadV_le : 200 * BadV.card <= m := by
     have hR : (BadSym.card : ℝ) * 100 < (m : ℝ) ^ 2 / 200 := by
       have hsymR : (BadSym.card : ℝ) = 2 * (Bad.card : ℝ) := by exact_mod_cast hBad_sym
       linarith
     have h1R : (BadV.card : ℝ) * (m : ℝ) <= (BadSym.card : ℝ) * 100 := by exact_mod_cast hsum_bad
     have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
     have : (200 : ℝ) * (BadV.card : ℝ) < (m : ℝ) := by nlinarith
     have hnat : 200 * BadV.card < m := by exact_mod_cast this
     omega
   omega
 have hGoodV_ne : GoodV.Nonempty := card_pos.mp (by omega)
 set v0 := GoodV.max' hGoodV_ne
 have hv0_mem : v0 ∈ GoodV := max'_mem GoodV hGoodV_ne;have hv0T : v0 ∈ T := (mem_filter.mp hv0_mem).1;have hv0I := mem_Icc.mp (hTsub hv0T)
 let Tv := (T.filter (fun u => u <= v0)).filter (fun u => (u, v0) ∉ BadSym)
 have hTv_card : 98 * m <= 100 * Tv.card := by
   have hle_v0 : GoodV ⊆ T.filter (fun u => u <= v0) := fun u hu =>
     mem_filter.mpr ⟨(mem_filter.mp hu).1, le_max' GoodV u hu⟩
   have hcard_le_v0 : GoodV.card <= (T.filter (fun u => u <= v0)).card := card_le_card hle_v0
   have hsub_cov : T.filter (fun u => u <= v0) ⊆ Tv ∪ T.filter (fun u => (u, v0) ∈ BadSym) := by
     intro u hu
     by_cases hb : (u, v0) ∈ BadSym
     . exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hu).1, hb⟩)
     . exact mem_union_left _ (mem_filter.mpr ⟨hu, hb⟩)
   have hcard_u := le_trans (card_le_card hsub_cov) (card_union_le _ _);have hbad_v0 := (mem_filter.mp hv0_mem).2;omega
 let runLenSet : ℕ -> Finset ℕ := fun d =>
   (range (N / d + 1)).filter (fun L => ∀ j ∈ Icc 1 L, j * d ∈ T)
 have hrunLenSet_ne : ∀ d, (runLenSet d).Nonempty := fun d =>
   ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _), fun j hj => by
     have := mem_Icc.mp hj; omega⟩⟩
 let runLen : ℕ -> ℕ := fun d =>
   if hd : 1 <= d then (runLenSet d).max' (hrunLenSet_ne d) else 0
 have hrunLen_spec : ∀ d, 1 <= d -> (∀ j ∈ Icc 1 (runLen d), j * d ∈ T) /\ (∀ L, (∀ j ∈ Icc 1 L, j * d ∈ T) -> L <= runLen d) := by
   intro d hd;dsimp only [runLen]; rw [dif_pos hd]
   constructor
   . exact (mem_filter.mp (max'_mem (runLenSet d) (hrunLenSet_ne d))).2
   . intro L hL
     have hLN : L <= N / d := by
       by_cases hL0 : L = 0
       . rw [hL0]; exact Nat.zero_le _
       . have hmem := hL L (mem_Icc.mpr ⟨by omega, le_rfl⟩)
         have hleN := (mem_Icc.mp (hTsub hmem)).2;exact (Nat.le_div_iff_mul_le (by omega)).mpr hleN
     exact le_max' (runLenSet d) L (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hLN), hL⟩)
 have hTv_cov : Tv ⊆ v0.divisors.biUnion (fun d => (Icc 1 (runLen d)).image (fun j => j * d)) := by
   intro u hu;obtain ⟨hu1, huNotBad⟩ := mem_filter.mp hu;obtain ⟨huT, huv0⟩ := mem_filter.mp hu1;have huI := mem_Icc.mp (hTsub huT)
   set g := Nat.gcd u v0
   have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left v0 (by omega);have hgv0 : g ∣ v0 := Nat.gcd_dvd_right u v0;have hgu : g ∣ u := Nat.gcd_dvd_left u v0
   have hfill_uv : ∀ w, 1 <= w -> w <= v0 -> w % g = 0 -> w ∈ T := by
     by_cases huv_eq : u = v0
     . intro w hw1 hw2 hwm
       have hg_eq : g = v0 := by dsimp only [g]; rw [huv_eq, Nat.gcd_self]
       rw [hg_eq] at hwm;have hdvd : v0 ∣ w := Nat.dvd_of_mod_eq_zero hwm;have hle := Nat.le_of_dvd (by omega) hdvd;have : w = v0 := by omega
       rwa [this]
     . by_contra hnot
       apply huNotBad
       refine mem_filter.mpr ⟨mem_product.mpr ⟨huT, hv0T⟩, huv_eq, ?_⟩
       rwa [max_eq_right huv0]
   have hv0_div_le : v0 / g <= runLen g := (hrunLen_spec g hg1).2 (v0 / g) (fun j hj => by
     have hjI := mem_Icc.mp hj;have hjg : j * g <= v0 := le_trans (Nat.mul_le_mul_right g hjI.2) (Nat.div_mul_le_self v0 g)
     exact hfill_uv (j * g) (Nat.mul_pos hjI.1 hg1) hjg (Nat.mul_mod_left j g))
   refine mem_biUnion.mpr ⟨g, Nat.mem_divisors.mpr ⟨hgv0, by omega⟩, mem_image.mpr ⟨u / g, mem_Icc.mpr ⟨?_, le_trans (Nat.div_le_div_right huv0) hv0_div_le⟩, Nat.div_mul_cancel hgu⟩⟩
   exact (Nat.one_le_div_iff hg1).mpr (Nat.le_of_dvd (by omega) hgu)
 have hIcc_ne : (Icc 1 N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩;obtain ⟨d0, hd0I, hd0_max⟩ := exists_max_image (Icc 1 N) runLen hIcc_ne
 set L0 := runLen d0
 have hd0_1 : 1 <= d0 := (mem_Icc.mp hd0I).1
 have hL0_lb : (m : ℝ) / (15 * Real.sqrt (Real.sqrt (N : ℝ))) <= (L0 : ℝ) := by
   have hTv_le : Tv.card <= v0.divisors.card * L0 := by
     calc Tv.card <= ∑ d ∈ v0.divisors, ((Icc 1 (runLen d)).image (fun j => j * d)).card :=
           le_trans (card_le_card hTv_cov) card_biUnion_le
       _ <= ∑ d ∈ v0.divisors, L0 := sum_le_sum fun d hd => by
           refine le_trans card_image_le ?_
           rw [Nat.card_Icc, Nat.add_sub_cancel];have hd_pos : 1 <= d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega);have hd_leN : d <= N := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hv0I.2;exact hd0_max d (mem_Icc.mpr ⟨hd_pos, hd_leN⟩)
       _ = v0.divisors.card * L0 := by rw [sum_const, smul_eq_mul]
   have hdv : (v0.divisors.card : ℝ) <= 12 * Real.sqrt (Real.sqrt (N : ℝ)) := by
     have h4 := card_divisors_pow_four_le hv0I.1
     have h4R : ((v0.divisors.card : ℝ)) ^ 4 <= (12 * Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 := by
       have hsq : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 = (N : ℝ) := by
         have h1 : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
         calc (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 = ((Real.sqrt (Real.sqrt (N : ℝ))) ^ 2) ^ 2 := by ring
           _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [h1]
           _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
       have h12 : (12 * Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 = 20736 * (N : ℝ) := by
         calc (12 * Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 = 12 ^ 4 * (Real.sqrt (Real.sqrt (N : ℝ))) ^ 4 := by ring
           _ = 20736 * (N : ℝ) := by rw [hsq]; norm_num
       rw [h12];have h4R' : ((v0.divisors.card : ℝ)) ^ 4 <= 19680 * (v0 : ℝ) := by exact_mod_cast h4
       have hv0N : (v0 : ℝ) <= (N : ℝ) := by exact_mod_cast hv0I.2
       linarith
     by_contra hlt; push Not at hlt;have hpow := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0);linarith
   have hTv_R : (98 / 100 : ℝ) * (m : ℝ) <= (Tv.card : ℝ) := by
     have : (98 : ℝ) * (m : ℝ) <= 100 * (Tv.card : ℝ) := by exact_mod_cast hTv_card
     linarith
   have hTv_leR : (Tv.card : ℝ) <= (v0.divisors.card : ℝ) * (L0 : ℝ) := by exact_mod_cast hTv_le
   have hprod : (v0.divisors.card : ℝ) * (L0 : ℝ) <= (12 * Real.sqrt (Real.sqrt (N : ℝ))) * (L0 : ℝ) := mul_le_mul_of_nonneg_right hdv (Nat.cast_nonneg _)
   have hden_pos : 0 < 15 * Real.sqrt (Real.sqrt (N : ℝ)) := by
     have : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN));positivity
   rw [div_le_iff₀ hden_pos];nlinarith
 let A0 := (Icc 1 L0).image (fun j => j * d0)
 have hA0_sub : A0 ⊆ T := by
   intro x hx;obtain ⟨j, hj, rfl⟩ := mem_image.mp hx;exact (hrunLen_spec d0 hd0_1).1 j hj
 have hA0_card : A0.card = L0 := by rw [card_image_of_injective _ (fun j1 j2 h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < d0) h), Nat.card_Icc, Nat.add_sub_cancel]
 have hA0_ap : APSet A0 := by
   have hL0_pos : 1 <= L0 := by
     have hpos : (0 : ℝ) < (m : ℝ) / (15 * Real.sqrt (Real.sqrt (N : ℝ))) := by
       have : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN));positivity
     have h0 : (0 : ℝ) < (L0 : ℝ) := lt_of_lt_of_le hpos hL0_lb;exact_mod_cast h0
   refine ⟨d0, d0, fun n => n < L0, fun _ _ hn hmn => lt_of_le_of_lt hmn hn, hL0_pos, fun x => ?_⟩
   simp only [A0, mem_image, mem_Icc]
   constructor
   . rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
     refine ⟨j - 1, by omega, ?_⟩
     have : j = 1 + (j - 1) := by omega
     conv_lhs => rw [this]; rw [add_mul, one_mul]
   . rintro ⟨n, hn, rfl⟩
     exact ⟨n + 1, ⟨by omega, by omega⟩, by ring⟩
 have hL0_ub : 49 * L0 < 48 * m := by
   have := hnoAP A0 hA0_sub hA0_ap;rwa [hA0_card] at this
 have hU_V : N <= (L0 - L0 / 2) ^ 6 /\ L0 / 2 < L0 := by
   have hhalf : (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) - 2 <= ((L0 - L0 / 2 : ℕ) : ℝ) := by
     have h1 : (L0 : ℝ) / 2 - 1 <= ((L0 - L0 / 2 : ℕ) : ℝ) := by
       have hnat : L0 <= 2 * (L0 - L0 / 2) + 1 := by omega
       have hR : (L0 : ℝ) <= 2 * ((L0 - L0 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
       linarith
     linarith [hL0_lb, show (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) = ((m : ℝ) / (15 * Real.sqrt (Real.sqrt (N : ℝ)))) / 2 by ring]
   have hpow : (N : ℝ) <= (((L0 - L0 / 2 : ℕ) : ℝ)) ^ 6 := le_trans hm_large (pow_le_pow_left₀ (by linarith) hhalf 6);have hNle : N <= (L0 - L0 / 2) ^ 6 := by exact_mod_cast hpow
   have hL0_ge4 : 4 <= L0 := by
     have h2x : (m : ℝ) / (15 * Real.sqrt (Real.sqrt (N : ℝ))) = 2 * ((m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ)))) := by ring
     have : (4 : ℝ) <= (L0 : ℝ) := by linarith
     exact_mod_cast this
   exact ⟨hNle, by omega⟩
 have hpair_bad : ∀ w ∈ T \ A0,
     let bw := if d0 ∣ w then w / d0 else w
     ∀ k ∈ (Ioc (L0 / 2) L0).filter (fun k => Nat.Coprime k bw), (k * d0, w) ∈ BadSym := by
   intro w hw bw k hk;obtain ⟨hwT, hwNotA0⟩ := Finset.mem_sdiff.mp hw;obtain ⟨hkI, hkcop⟩ := mem_filter.mp hk;obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hkI;have hkdT : k * d0 ∈ T := (hrunLen_spec d0 hd0_1).1 k (mem_Icc.mpr ⟨by omega, hk2⟩);have hne : k * d0 ≠ w := fun h => hwNotA0 (h ▸ mem_image.mpr ⟨k, mem_Icc.mpr ⟨by omega, hk2⟩, rfl⟩)
   refine mem_filter.mpr ⟨mem_product.mpr ⟨hkdT, hwT⟩, hne, ?_⟩
   intro hfill
   by_cases hdvd : d0 ∣ w
   ·
     have hbw : bw = w / d0 := if_pos hdvd;rw [hbw] at hkcop
     have hgcd : Nat.gcd (k * d0) w = d0 := by
       have hw_eq : w / d0 * d0 = w := Nat.div_mul_cancel hdvd
       conv_lhs => rw [<- hw_eq]
       rw [Nat.gcd_mul_right, hkcop.gcd_eq_one, one_mul]
     have hw_gt : (L0 + 1) * d0 <= w := by
       by_contra hlt
       have hqle : w / d0 <= L0 := by
         have hw_eq : w / d0 * d0 = w := Nat.div_mul_cancel hdvd;have : (L0 + 1) * d0 = L0 * d0 + d0 := by ring
         by_contra hgt;have : (L0 + 1) * d0 <= w / d0 * d0 := Nat.mul_le_mul_right d0 (by omega);omega
       have hqpos : 1 <= w / d0 := (Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (mem_Icc.mp (hTsub hwT)).1 hdvd);exact hwNotA0 (mem_image.mpr ⟨w / d0, mem_Icc.mpr ⟨hqpos, hqle⟩, Nat.div_mul_cancel hdvd⟩)
     have hL01_mem : (L0 + 1) * d0 ∈ T := hfill ((L0 + 1) * d0) (by nlinarith) (le_trans hw_gt (le_max_right _ _)) (by rw [hgcd, Nat.mul_mod_left])
     have hL01_le := (hrunLen_spec d0 hd0_1).2 (L0 + 1) (fun j hj => by
       have hjI := mem_Icc.mp hj
       by_cases hjL : j <= L0
       . exact (hrunLen_spec d0 hd0_1).1 j (mem_Icc.mpr ⟨hjI.1, hjL⟩)
       . have : j = L0 + 1 := by omega
         subst this; exact hL01_mem)
     omega
   ·
     have hbw : bw = w := if_neg hdvd;rw [hbw] at hkcop
     set g := Nat.gcd d0 w
     have hgcd : Nat.gcd (k * d0) w = g := by
       dsimp only [g];rw [Nat.mul_comm k d0];exact hkcop.gcd_mul_right_cancel d0
     have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left w (by omega);have hgd0 : g ∣ d0 := Nat.gcd_dvd_left d0 w;have hg_lt : g < d0 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hgd0) (fun h => hdvd (h ▸ Nat.gcd_dvd_right d0 w))
     have hq_ge2 : 2 <= d0 / g := by
       have hmul := Nat.div_mul_cancel hgd0;by_contra hlt;have hq1 : d0 / g <= 1 := by omega
       have : d0 / g * g <= 1 * g := Nat.mul_le_mul_right g hq1;omega
     have hkd_div : k * (d0 / g) * g = k * d0 := by
       calc k * (d0 / g) * g = k * (d0 / g * g) := by ring
         _ = k * d0 := by rw [Nat.div_mul_cancel hgd0]
     have hrun_g : k * (d0 / g) <= runLen g := (hrunLen_spec g hg1).2 (k * (d0 / g)) (fun j hj => by
       have hjI := mem_Icc.mp hj
       have hjle : j * g <= k * d0 := by
         calc j * g <= k * (d0 / g) * g := Nat.mul_le_mul_right g hjI.2
           _ = k * d0 := hkd_div
       exact hfill (j * g) (Nat.mul_pos hjI.1 hg1) (le_trans hjle (le_max_left _ _)) (by rw [hgcd, Nat.mul_mod_left]))
     have hgN : g <= N := le_trans (le_of_lt hg_lt) (mem_Icc.mp hd0I).2;have hmax_g := hd0_max g (mem_Icc.mpr ⟨hg1, hgN⟩);have h2k : L0 < k * (d0 / g) := lt_of_lt_of_le (by omega : L0 < k * 2) (Nat.mul_le_mul_left k hq_ge2);omega
 have hBadSym_lb : ((T \ A0).card : ℝ) * (((L0 - L0 / 2 : ℕ) : ℝ) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ))) <= (BadSym.card : ℝ) := by
   let Img := (T \ A0).biUnion (fun w =>
     ((Ioc (L0 / 2) L0).filter (fun k => Nat.Coprime k (if d0 ∣ w then w / d0 else w))).image (fun k => (k * d0, w)))
   have hImg_sub : Img ⊆ BadSym := by
     intro p hp;obtain ⟨w, hw, hpw⟩ := mem_biUnion.mp hp;obtain ⟨k, hk, rfl⟩ := mem_image.mp hpw;exact hpair_bad w hw k hk
   have hdisj_w : Set.PairwiseDisjoint ((T \ A0 : Finset ℕ) : Set ℕ) (fun w =>
       ((Ioc (L0 / 2) L0).filter (fun k => Nat.Coprime k (if d0 ∣ w then w / d0 else w))).image (fun k => (k * d0, w))) := by
     intro w1 _ w2 _ hne;change Disjoint _ _;rw [Finset.disjoint_left]; intro p h1 h2;obtain ⟨k1, -, rfl⟩ := mem_image.mp h1;obtain ⟨k2, -, heq⟩ := mem_image.mp h2;exact hne (congrArg Prod.snd heq).symm
   have hcard_img : (Img.card : ℝ) = ∑ w ∈ T \ A0, (((Ioc (L0 / 2) L0).filter (fun k => Nat.Coprime k (if d0 ∣ w then w / d0 else w))).card : ℝ) := by
     have hnat : Img.card = ∑ w ∈ T \ A0, ((Ioc (L0 / 2) L0).filter (fun k => Nat.Coprime k (if d0 ∣ w then w / d0 else w))).card := by
       rw [card_biUnion hdisj_w];apply sum_congr rfl; intro w _
       exact card_image_of_injective _ (fun k1 k2 h =>
         Nat.eq_of_mul_eq_mul_right (by omega : 0 < d0) (congrArg Prod.fst h))
     exact_mod_cast hnat
   have hterm_w : ∀ w ∈ T \ A0, ((L0 - L0 / 2 : ℕ) : ℝ) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (((Ioc (L0 / 2) L0).filter (fun k => Nat.Coprime k (if d0 ∣ w then w / d0 else w))).card : ℝ) := by
     intro w hw;have hwI := mem_Icc.mp (hTsub (Finset.mem_sdiff.mp hw).1)
     set bw := if d0 ∣ w then w / d0 else w
     have hbw1 : 1 <= bw := by
       dsimp only [bw]; split_ifs with hdvd
       . exact (Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd hwI.1 hdvd)
       . exact hwI.1
     have hbwN : bw <= N := by
       dsimp only [bw]; split_ifs
       . exact le_trans (Nat.div_le_self w d0) hwI.2
       . exact hwI.2
     exact hcop_int bw (L0 / 2) L0 hbw1 hbwN hU_V.2 hU_V.1
   have hle : (Img.card : ℝ) <= (BadSym.card : ℝ) := by exact_mod_cast card_le_card hImg_sub
   refine le_trans ?_ hle
   rw [hcard_img]
   refine le_trans ?_ (sum_le_sum hterm_w)
   rw [sum_const, nsmul_eq_mul]
 have hTA0 : (m : ℝ) / 49 <= ((T \ A0).card : ℝ) := by
   have hadd := card_sdiff_add_card_eq_card hA0_sub;rw [hA0_card, hTcard] at hadd;have h1 : m <= 49 * (T \ A0).card := by omega
   have h1R : (m : ℝ) <= 49 * ((T \ A0).card : ℝ) := by exact_mod_cast h1
   linarith
 have hhalf_L0 : (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) <= ((L0 - L0 / 2 : ℕ) : ℝ) := by
   have hnat : L0 <= 2 * (L0 - L0 / 2) := by omega
   have hR : (L0 : ℝ) <= 2 * ((L0 - L0 / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
   linarith [hL0_lb, show (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) = ((m : ℝ) / (15 * Real.sqrt (Real.sqrt (N : ℝ)))) / 2 by ring]
 have hlogpos : (0 : ℝ) < 4 * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
 have hsqpos : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))
 have hfrac : (m : ℝ) / (120 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= ((L0 - L0 / 2 : ℕ) : ℝ) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by
   have h1 := div_le_div_of_nonneg_right hhalf_L0 (le_of_lt hlogpos);have h2 : (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) = (m : ℝ) / (120 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by ring
   linarith
 have hprod := mul_le_mul hTA0 hfrac (by positivity) (Nat.cast_nonneg _);have hprod_eq : (m : ℝ) / 49 * ((m : ℝ) / (120 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) = (m : ℝ) ^ 2 / (5880 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by ring
 have hsymR : (BadSym.card : ℝ) = 2 * (Bad.card : ℝ) := by exact_mod_cast hBad_sym
 have h2_le : (m : ℝ) ^ 2 / (100000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= ((m : ℝ) ^ 2 / (5880 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) / 2 := by
   have h1 : ((m : ℝ) ^ 2 / (5880 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) / 2 = (m : ℝ) ^ 2 / (11760 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by ring
   rw [h1];apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity);have hlog1 : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
   nlinarith [mul_pos hsqpos hlog1]
 linarith
lemma large_nonAP_noap_bound {N s : ℕ} (hN : 1 <= N) (hs : 1000 <= s) (hcop_int : ∀ (b U V : ℕ), 1 <= b -> b <= N -> U < V -> N <= (V - U) ^ 6 -> ((V - U : ℕ) : ℝ) / (4 * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (((Ioc U V).filter (fun q => Nat.Coprime q b)).card : ℝ)) (hs_large : (N : ℝ) <= ((((98 / 100 : ℝ) * (s : ℝ)) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) - 2) ^ 6)) (hs_pos : 4 <= ((98 / 100 : ℝ) * (s : ℝ)) / (30 * Real.sqrt (Real.sqrt (N : ℝ)))) {B : Finset (Finset ℕ)} (hF : IsWellInter N B) (hB : ∀ S ∈ B, s <= S.card /\ ∀ P : Finset ℕ, P ⊆ S -> APSet P -> 25 * P.card < 24 * S.card) :
   (B.card : ℝ) <= 20000000 * (N : ℝ) ^ 3 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ) / ((s : ℝ) ^ 3) := by
 classical
 let Tri : Finset ℕ -> Finset (ℕ × ℕ × ℕ) := fun S =>
   (S ×ˢ (S ×ˢ S)).filter (fun t => t.1 < t.2.1 /\ t.2.1 < t.2.2 /\ ¬ (∀ w, t.1 <= w -> w <= t.2.2 -> w % Nat.gcd (t.2.1 - t.1) (t.2.2 - t.1) = t.1 % Nat.gcd (t.2.1 - t.1) (t.2.2 - t.1) -> w ∈ S))
 have hTri_disj : Set.PairwiseDisjoint (B : Set (Finset ℕ)) Tri := by
   intro S hS T hT hST;change Disjoint (Tri S) (Tri T);rw [Finset.disjoint_left];intro t htS htT;obtain ⟨htSP, hlt1, hlt2, hnotfill⟩ := mem_filter.mp htS;obtain ⟨hxS, hyzS⟩ := mem_product.mp htSP;obtain ⟨hyS, hzS⟩ := mem_product.mp hyzS;obtain ⟨htTP, -⟩ := mem_filter.mp htT;obtain ⟨hxT, hyzT⟩ := mem_product.mp htTP;obtain ⟨hyT, hzT⟩ := mem_product.mp hyzT
   have hnotdt : ¬ IsDeltaTriplet B S t.1 t.2.1 t.2.2 := fun hdt =>
     hdt.2.2.2.2.2.2 T (mem_coe.mp hT) hST.symm ⟨hxT, hyT, hzT⟩
   have hnu := nu_triplet_fill hF (mem_coe.mp hS) hxS hyS hzS (ne_of_lt hlt1) (ne_of_lt (lt_trans hlt1 hlt2)) (ne_of_lt hlt2) hnotdt;apply hnotfill;intro w hw1 hw2 hwm;have hd1 : distNat t.1 t.2.1 = t.2.1 - t.1 := distNat_eq_sub (le_of_lt hlt1);have hd2 : distNat t.1 t.2.2 = t.2.2 - t.1 := distNat_eq_sub (le_of_lt (lt_trans hlt1 hlt2));rw [hd1, hd2] at hnu;exact hnu.2.2.2 w (by omega) (by omega) hwm
 have hTri_lb : ∀ S ∈ B, (s : ℝ) ^ 3 / (20000000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= ((Tri S).card : ℝ) := by
   intro S hS;obtain ⟨hSs, hnoAP⟩ := hB S hS
   set h := S.card
   let sl := S.sort (· <= ·)
   have hsl_len : sl.length = h := length_sort _;have hsl_nodup : sl.Nodup := S.sort_nodup (· <= ·);have hsl_sorted : sl.Pairwise (· < ·) := ((S.pairwise_sort (· <= ·)).and hsl_nodup).imp (fun p => lt_of_le_of_ne p.1 p.2)
   set k := h / 50
   let SmallX := (sl.take k).toFinset
   have hSmallX_card : SmallX.card = k := by
     rw [List.toFinset_card_of_nodup hsl_nodup.take, List.length_take, hsl_len];exact min_eq_left (by omega)
   have hSmallX_sub : SmallX ⊆ S := fun x hx =>
     (mem_sort (· <= ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
   have hSmallX_gt : ∀ x ∈ SmallX, h - k <= (S.filter (fun a => x < a)).card := by
     intro x hx;obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx);have hidx_lt : idx.1 < k := by have hlen := List.length_take_le k sl; have := idx.2; omega
     have hxeq : x = sl.get ⟨idx.1, by omega⟩ := by rw [<- hidx_eq]; simp [List.get_eq_getElem]
     have hdrop_sub : (sl.drop k).toFinset ⊆ S.filter (fun a => x < a) := by
       intro a ha;have ham := List.mem_toFinset.mp ha;have haS : a ∈ S := (mem_sort (· <= ·)).mp (List.mem_of_mem_drop ham);obtain ⟨jdx, hjdx_eq⟩ := List.mem_iff_get.mp ham;have haeq : a = sl.get ⟨k + jdx.1, by have := jdx.2; simp at this; omega⟩ := by rw [<- hjdx_eq]; simp [List.get_eq_getElem]
       refine mem_filter.mpr ⟨haS, ?_⟩
       rw [hxeq, haeq];exact List.pairwise_iff_get.mp hsl_sorted ⟨idx.1, by omega⟩ ⟨k + jdx.1, by have := jdx.2; simp at this; omega⟩ (by simp; omega)
     have hdrop_card : (sl.drop k).toFinset.card = h - k := by rw [List.toFinset_card_of_nodup hsl_nodup.drop, List.length_drop, hsl_len]
     rw [<- hdrop_card];exact card_le_card hdrop_sub
   have hper_x : ∀ x ∈ SmallX, (s : ℝ) ^ 2 / (200000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (((Tri S).filter (fun t => t.1 = x)).card : ℝ) := by
     intro x hx
     let Sx := S.filter (fun a => x < a)
     let Tx := Sx.image (fun a => a - x)
     set m := Tx.card
     have hm_eq : m = Sx.card := card_image_of_injOn (fun a ha b hb hab => by
       have := (mem_filter.mp (mem_coe.mp ha)).2;have := (mem_filter.mp (mem_coe.mp hb)).2
       omega)
     have hm_ge : h - k <= m := by rw [hm_eq]; exact hSmallX_gt x hx
     have hm_ge_98 : 98 * s <= 100 * m := by omega
     have hm200 : 200 <= m := by omega
     have hTx_sub : Tx ⊆ Icc 1 N := by
       intro u hu;obtain ⟨a, ha, rfl⟩ := mem_image.mp hu;have haS := (mem_filter.mp ha).1;have hxa := (mem_filter.mp ha).2;have haI := mem_Icc.mp (hF.1 S hS haS);exact mem_Icc.mpr ⟨by omega, by omega⟩
     have hTx_noAP : ∀ P : Finset ℕ, P ⊆ Tx -> APSet P -> 49 * P.card < 48 * m := by
       intro P hPsub hPap
       let P' := P.image (fun u => x + u)
       have hP'_sub : P' ⊆ S := by
         intro y hy;obtain ⟨u, hu, rfl⟩ := mem_image.mp hy;obtain ⟨a, ha, hax⟩ := mem_image.mp (hPsub hu);have hxa := (mem_filter.mp ha).2;have : x + (a - x) = a := by omega
         rw [<- hax, this]; exact (mem_filter.mp ha).1
       have hP'_card : P'.card = P.card := card_image_of_injective _ (fun u1 u2 h => by omega)
       have hP'_ap : APSet P' := by
         obtain ⟨a, d, I, hI, hI0, hX⟩ := hPap
         refine ⟨x + a, d, I, hI, hI0, fun y => ?_⟩
         simp only [P', mem_image]
         constructor
         . rintro ⟨u, hu, rfl⟩
           obtain ⟨n, hn, rfl⟩ := (hX u).mp hu;exact ⟨n, hn, by omega⟩
         . rintro ⟨n, hn, rfl⟩
           exact ⟨a + n * d, (hX _).mpr ⟨n, hn, rfl⟩, by omega⟩
       have h1 := hnoAP P' hP'_sub hP'_ap;rw [hP'_card] at h1;have : 49 * h <= 50 * m := by omega
       omega
     have hm_R : (98 / 100 : ℝ) * (s : ℝ) <= (m : ℝ) := by
       have : (98 : ℝ) * (s : ℝ) <= 100 * (m : ℝ) := by exact_mod_cast hm_ge_98
       linarith
     have hden_pos : (0 : ℝ) < 30 * Real.sqrt (Real.sqrt (N : ℝ)) := by
       have : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN));positivity
     have hm_div : ((98 / 100 : ℝ) * (s : ℝ)) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) <= (m : ℝ) / (30 * Real.sqrt (Real.sqrt (N : ℝ))) := div_le_div_of_nonneg_right hm_R (le_of_lt hden_pos);have h1side := simonovits_sos_one_side hN hm200 hcop_int (le_trans hs_large (pow_le_pow_left₀ (by linarith) (by linarith) 6)) (le_trans hs_pos hm_div) hTx_sub rfl hTx_noAP
     have hmap_tri : ((Tx ×ˢ Tx).filter (fun p => p.1 < p.2 /\ ¬ (∀ w, 1 <= w -> w <= p.2 -> w % Nat.gcd p.1 p.2 = 0 -> w ∈ Tx))).card <= ((Tri S).filter (fun t => t.1 = x)).card := by
       refine card_le_card_of_injOn (fun p => (x, x + p.1, x + p.2)) ?_ ?_
       . intro p hp
         obtain ⟨hpP, hlt, hnotfill⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨hp1, hp2⟩ := mem_product.mp hpP;obtain ⟨a1, ha1, hax1⟩ := mem_image.mp hp1;obtain ⟨a2, ha2, hax2⟩ := mem_image.mp hp2;have hxa1 := (mem_filter.mp ha1).2;have hxa2 := (mem_filter.mp ha2).2;have hp1pos : 1 <= p.1 := by omega
         have heq1 : x + p.1 = a1 := by omega
         have heq2 : x + p.2 = a2 := by omega
         have hmem1 : x + p.1 ∈ S := by rw [heq1]; exact (mem_filter.mp ha1).1
         have hmem2 : x + p.2 ∈ S := by rw [heq2]; exact (mem_filter.mp ha2).1
         refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hSmallX_sub hx, mem_product.mpr ⟨hmem1, hmem2⟩⟩,
            by dsimp only; omega, by dsimp only; omega, ?_⟩, rfl⟩)
         dsimp only;intro hfillS;apply hnotfill;intro w hw1 hw2 hwm
         have hxwS : x + w ∈ S := hfillS (x + w) (by omega) (by omega) (by
           have hsub1 : x + p.1 - x = p.1 := Nat.add_sub_cancel_left x p.1;have hsub2 : x + p.2 - x = p.2 := Nat.add_sub_cancel_left x p.2
           rw [hsub1, hsub2, Nat.add_mod, hwm, add_zero, Nat.mod_mod])
         exact mem_image.mpr ⟨x + w, mem_filter.mpr ⟨hxwS, by omega⟩, Nat.add_sub_cancel_left x w⟩
       . intro p1 _ p2 _ heq
         have h1 : x + p1.1 = x + p2.1 := congrArg (fun t => t.2.1) heq;have h2 : x + p1.2 = x + p2.2 := congrArg (fun t => t.2.2) heq;exact Prod.ext (by omega) (by omega)
     have hmapR : (((Tx ×ˢ Tx).filter (fun p => p.1 < p.2 /\ ¬ (∀ w, 1 <= w -> w <= p.2 -> w % Nat.gcd p.1 p.2 = 0 -> w ∈ Tx))).card : ℝ) <= (((Tri S).filter (fun t => t.1 = x)).card : ℝ) := by exact_mod_cast hmap_tri
     have hm2 : (s : ℝ) ^ 2 / 2 <= (m : ℝ) ^ 2 := by
       have hs0 : (0 : ℝ) <= (s : ℝ) := Nat.cast_nonneg s;nlinarith [sq_nonneg ((s : ℝ))]
     have hsq_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN));have hden2 : (0 : ℝ) < 100000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
     have hcmp : (s : ℝ) ^ 2 / (200000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) <= (m : ℝ) ^ 2 / (100000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by
       have h1 := div_le_div_of_nonneg_right hm2 (le_of_lt hden2);have h2 : (s : ℝ) ^ 2 / 2 / (100000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) = (s : ℝ) ^ 2 / (200000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by ring
       linarith
     linarith
   have hdisj_x : Set.PairwiseDisjoint (SmallX : Set ℕ) (fun x => (Tri S).filter (fun t => t.1 = x)) := by
     intro x1 _ x2 _ hne;change Disjoint _ _;rw [Finset.disjoint_left]; intro t h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   have hsub_tri : SmallX.biUnion (fun x => (Tri S).filter (fun t => t.1 = x)) ⊆ Tri S := by intro t ht; obtain ⟨_, -, h2⟩ := mem_biUnion.mp ht; exact (mem_filter.mp h2).1
   have hsum_tri : ∑ x ∈ SmallX, (((Tri S).filter (fun t => t.1 = x)).card : ℝ) <= ((Tri S).card : ℝ) := by
     have h1 := card_le_card hsub_tri;rw [card_biUnion hdisj_x] at h1;exact_mod_cast h1
   have hlb_sum : (SmallX.card : ℝ) * ((s : ℝ) ^ 2 / (200000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) <= ((Tri S).card : ℝ) := by
     refine le_trans ?_ hsum_tri
     refine le_trans ?_ (sum_le_sum hper_x)
     rw [sum_const, nsmul_eq_mul]
   have hk_ge : (s : ℝ) / 100 <= (SmallX.card : ℝ) := by
     rw [hSmallX_card];have h1 : s <= 100 * k := by omega
     have h1R : (s : ℝ) <= 100 * (k : ℝ) := by exact_mod_cast h1
     linarith
   have hsq_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN));have hmul := mul_le_mul_of_nonneg_right hk_ge (show (0 : ℝ) <= (s : ℝ) ^ 2 / (200000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) by positivity);have hrew : (s : ℝ) / 100 * ((s : ℝ) ^ 2 / (200000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) = (s : ℝ) ^ 3 / (20000000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by ring
   linarith
 have htot_le : (∑ S ∈ B, ((Tri S).card : ℝ)) <= (N : ℝ) ^ 3 := by
   have hsub : B.biUnion Tri ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
     intro t ht;obtain ⟨S, hSB, htS⟩ := mem_biUnion.mp ht;obtain ⟨htP, -⟩ := mem_filter.mp htS;obtain ⟨h1, h23⟩ := mem_product.mp htP;obtain ⟨h2, h3⟩ := mem_product.mp h23;exact mem_product.mpr ⟨hF.1 S hSB h1, mem_product.mpr ⟨hF.1 S hSB h2, hF.1 S hSB h3⟩⟩
   have hcard := card_le_card hsub;rw [card_biUnion hTri_disj, card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard;have hR : (∑ S ∈ B, ((Tri S).card : ℝ)) <= (N : ℝ) * ((N : ℝ) * (N : ℝ)) := by exact_mod_cast hcard
   linarith [show (N : ℝ) * ((N : ℝ) * (N : ℝ)) = (N : ℝ) ^ 3 by ring]
 have hB_mul : (B.card : ℝ) * ((s : ℝ) ^ 3 / (20000000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) <= (N : ℝ) ^ 3 := by
   refine le_trans ?_ htot_le
   refine le_trans ?_ (sum_le_sum hTri_lb)
   rw [sum_const, nsmul_eq_mul]
 have hsq_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN));have hs3_pos : (0 : ℝ) < (s : ℝ) ^ 3 := by positivity
 have hden_pos : (0 : ℝ) < 20000000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
 rw [le_div_iff₀ hs3_pos];have h1 := mul_le_mul_of_nonneg_right hB_mul (le_of_lt hden_pos);have h2 : (B.card : ℝ) * ((s : ℝ) ^ 3 / (20000000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ))) * (20000000 * Real.sqrt (Real.sqrt (N : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) = (B.card : ℝ) * (s : ℝ) ^ 3 := by field_simp
 linarith
lemma apSet_of_all_fill {W : Finset ℕ} {c : ℕ} (hcW : c ∈ W) (hfill : ∀ x ∈ W, ∀ y ∈ W, x ≠ c -> y ≠ c -> x ≠ y -> ∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ W) : APSet W /\ (2 <= W.card -> ∃ d ≥ 1, W = runPart W c d /\ ∀ x ∈ W, d ∣ distNat c x) := by
 by_cases h2 : 2 <= W.card
 . have hne_er : (W.erase c).Nonempty := by
     have : 1 <= (W.erase c).card := by rw [card_erase_of_mem hcW]; omega
     exact card_pos.mp this
   obtain ⟨u, hu_mem, hu_min⟩ := exists_min_image (W.erase c) (fun x => distNat c x) hne_er;obtain ⟨huc, huW⟩ := Finset.mem_erase.mp hu_mem
   set d := distNat c u
   have hd_pos : 1 <= d := distNat_pos_of_ne huc.symm
   have hd_dvd : ∀ x ∈ W, d ∣ distNat c x := by
     intro x hx
     by_cases hxc : x = c
     . subst hxc; simp [distNat]
     by_cases hxu : x = u
     . subst hxu; exact dvd_refl _
     set g := Nat.gcd d (distNat c x)
     have hg_pos : 1 <= g := Nat.gcd_pos_of_pos_left _ hd_pos;have hg_le : g <= d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)
     have hd_le_g : d <= g := by
       rcases lt_or_gt_of_ne huc.symm with hlt | hgt
       . have hu_eq : u = c + d := by dsimp only [d]; unfold distNat; omega
         have hcgW : c + g ∈ W := hfill u huW x hx huc hxc (Ne.symm hxu) (c + g) (by omega) (by omega) (by rw [Nat.add_mod_right])
         have hmin : d <= distNat c (c + g) := hu_min (c + g) (Finset.mem_erase.mpr ⟨by omega, hcgW⟩);unfold distNat at hmin; omega
       . have hle_g : g <= c := by dsimp only [d] at hg_le; unfold distNat at hg_le; omega
         have hu_eq : u + d = c := by dsimp only [d]; unfold distNat; omega
         have hcgW : c - g ∈ W := hfill u huW x hx huc hxc (Ne.symm hxu) (c - g) (by omega) (by omega) (by
             change (c - g) % g = c % g;have h1 : c - g + g = c := Nat.sub_add_cancel hle_g
             conv_rhs => rw [<- h1]
             rw [Nat.add_mod_right])
         have hmin : d <= distNat c (c - g) := hu_min (c - g) (Finset.mem_erase.mpr ⟨by omega, hcgW⟩);unfold distNat at hmin; omega
     have hgeq : g = d := by omega
     exact hgeq ▸ Nat.gcd_dvd_right d (distNat c x)
   have hW_eq : W = runPart W c d := by
     refine Finset.Subset.antisymm (fun x hx => ?_) (runPart_subset W c d)
     rw [mem_runPart];have hdvd := hd_dvd x hx
     have hmod : x % d = c % d := by
       unfold distNat at hdvd
       rcases le_total c x with hle | hle
       . rw [max_eq_right hle, min_eq_left hle] at hdvd; exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
       . rw [max_eq_left hle, min_eq_right hle] at hdvd; exact (Nat.modEq_iff_dvd' hle).mpr hdvd
     refine ⟨hx, hmod, fun w hw1 hw2 hwm => ?_⟩
     by_cases hxc : x = c
     . rw [hxc] at hw1 hw2
       have : w = c := by omega
       rwa [this]
     by_cases hxu : x = u
     . rw [hxu] at hw1 hw2
       rcases le_total c u with hle | hle
       . by_cases hwc : w = c
         . rwa [hwc]
         . have hdw : d ∣ w - c := (Nat.modEq_iff_dvd' (by omega)).mp hwm.symm
           have hle_w := Nat.le_of_dvd (by omega) hdw;have : w = u := by dsimp only [d] at hle_w; unfold distNat at hle_w; omega
           rwa [this]
       . by_cases hwc : w = c
         . rwa [hwc]
         . have hdw : d ∣ c - w := (Nat.modEq_iff_dvd' (by omega)).mp hwm
           have hle_w := Nat.le_of_dvd (by omega) hdw;have : w = u := by dsimp only [d] at hle_w; unfold distNat at hle_w; omega
           rwa [this]
     . have hg_eq : Nat.gcd d (distNat c x) = d := Nat.gcd_eq_left hdvd
       exact hfill u huW x hx huc hxc (Ne.symm hxu) w (by omega) (by omega) (by rwa [hg_eq])
   exact ⟨hW_eq ▸ runPart_isAP hcW hd_pos, fun _ => ⟨d, hd_pos, hW_eq, hd_dvd⟩⟩
 . obtain ⟨l, hl, hAP⟩ := isAP_of_card_le_two W ⟨c, hcW⟩ (by omega)
   exact ⟨apSet_of_isAP W l hl hAP, fun h => absurd h h2⟩
lemma ap_forb_step {N c d : ℕ} (_hN : 1 <= N) (_hc : c ∈ Icc 1 N) (hd1 : 1 <= d) {Ed : Finset (Finset ℕ)} (hEd : ∀ S ∈ Ed, S ⊆ Icc 1 N /\ 3 <= S.card /\ c ∈ S /\ (∀ x ∈ S, x % d = c % d) /\ (∀ x ∈ S, ∀ y ∈ S, ∀ z, min x y <= z -> z <= max x y -> z % d = c % d -> z ∈ S)) : ∃ Fd : Finset (Finset ℕ), Fd ⊆ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ e ∈ Fd, ∀ x ∈ e, ∀ y ∈ e, x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d) /\ (∀ e ∈ Fd, ∃ E0 ∈ Ed, e ⊆ E0) /\ (Ed.card : ℝ) <= (99 / 100 : ℝ) * (Fd.card : ℝ) + 55 /\ (Ed.card : ℝ) <= (Fd.card : ℝ) + 40 /\
     (∀ X0 : Finset (Finset ℕ), 400 <= N -> 40 * c <= N -> (∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N) -> (Ed.card : ℝ) <= ((Fd \ X0).card : ℝ) + 42) := by
 classical
 rcases Ed.eq_empty_or_nonempty with rfl | hEd_ne
 . refine ⟨∅, Finset.empty_subset _, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), ?_, ?_, fun _ _ _ _ => ?_⟩ <;> simp
 let leftOff : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then (c - S.min' h) / d else 0
 let rightOff : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then (S.max' h - c) / d else 0
 have hoff_eq : ∀ S ∈ Ed, (∃ hne : S.Nonempty, S.min' hne = c - leftOff S * d /\ S.max' hne = c + rightOff S * d) /\
     leftOff S * d <= c /\ c + rightOff S * d <= N /\
     (∀ x, x ∈ S ↔ c - leftOff S * d <= x /\ x <= c + rightOff S * d /\ x % d = c % d) := by
   intro S hS;obtain ⟨hSsub, hS3, hcS, hmod, hfill⟩ := hEd S hS;have hne : S.Nonempty := ⟨c, hcS⟩;have hl_def : leftOff S = (c - S.min' hne) / d := dif_pos hne;have hr_def : rightOff S = (S.max' hne - c) / d := dif_pos hne;have hmin_mem := min'_mem S hne;have hmax_mem := max'_mem S hne;have hmin_le : S.min' hne <= c := min'_le S c hcS;have hc_le_max : c <= S.max' hne := le_max' S c hcS;have hdl : d ∣ c - S.min' hne := (Nat.modEq_iff_dvd' hmin_le).mp (hmod _ hmin_mem);have hdr : d ∣ S.max' hne - c := (Nat.modEq_iff_dvd' hc_le_max).mp (hmod _ hmax_mem).symm
   have hl_mul : leftOff S * d = c - S.min' hne := hl_def ▸ Nat.div_mul_cancel hdl;have hr_mul : rightOff S * d = S.max' hne - c := hr_def ▸ Nat.div_mul_cancel hdr;have hmax_leN : S.max' hne <= N := (mem_Icc.mp (hSsub hmax_mem)).2
   refine ⟨⟨hne, by omega, by omega⟩, by omega, by omega, fun x => ?_⟩
   constructor
   . intro hx; exact ⟨by have := min'_le S x hx; omega, by have := le_max' S x hx; omega, hmod x hx⟩
   . rintro ⟨hx1, hx2, hxm⟩; exact hfill _ hmin_mem _ hmax_mem x (by omega) (by omega) hxm
 obtain ⟨SL, hSL_mem, hSL_max⟩ := exists_max_image Ed leftOff hEd_ne;obtain ⟨SR, hSR_mem, hSR_max⟩ := exists_max_image Ed rightOff hEd_ne
 let Ld := leftOff SL
 let Rd := rightOff SR
 have hLd_lt : ∀ i, 1 <= i -> i <= Ld -> i * d < c := by
   intro i hi1 hiL;obtain ⟨⟨hneL, hminL, -⟩, -, -, -⟩ := hoff_eq SL hSL_mem;have hmin1 : 1 <= SL.min' hneL := (mem_Icc.mp ((hEd SL hSL_mem).1 (min'_mem SL hneL))).1;have hmul : i * d <= Ld * d := Nat.mul_le_mul_right d hiL;change i * d <= leftOff SL * d at hmul;omega
 have hRd_le : c + Rd * d <= N := (hoff_eq SR hSR_mem).2.2.1
 let Td := (Icc 1 Ld ×ˢ Icc 1 Rd).filter (fun p =>
   ∃ S ∈ Ed, c - p.1 * d ∈ S /\ c + p.2 * d ∈ S)
 have hTd_down : ∀ i j i' j', (i, j) ∈ Td -> 1 <= i' -> i' <= i -> 1 <= j' -> j' <= j -> (i', j') ∈ Td := by
   intro i j i' j' hij hi1 hi2 hj1 hj2;obtain ⟨hijP, S, hSE, hiS, hjS⟩ := mem_filter.mp hij;obtain ⟨hiI, hjI⟩ := mem_product.mp hijP;have hspec := (hoff_eq S hSE).2.2.2;have hid : i * d < c := hLd_lt i (mem_Icc.mp hiI).1 (mem_Icc.mp hiI).2;have hi'd : i' * d <= i * d := Nat.mul_le_mul_right d hi2;have hj'd : j' * d <= j * d := Nat.mul_le_mul_right d hj2;have hi_mem := (hspec (c - i * d)).mp hiS;have hj_mem := (hspec (c + j * d)).mp hjS
   refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi1, le_trans hi2 (mem_Icc.mp hiI).2⟩, mem_Icc.mpr ⟨hj1, le_trans hj2 (mem_Icc.mp hjI).2⟩⟩, S, hSE, ?_, ?_⟩
   . refine (hspec (c - i' * d)).mpr ⟨by omega, by omega, ?_⟩
     have h1 : c - i' * d + i' * d = c := Nat.sub_add_cancel (by omega)
     conv_rhs => rw [<- h1]
     rw [Nat.add_mul_mod_self_right]
   . exact (hspec (c + j' * d)).mpr ⟨by omega, by omega, by rw [Nat.add_mul_mod_self_right]⟩
 have hEd_le : Ed.card <= Td.card + Ld + Rd := by
   let Eboth := Ed.filter (fun S => 1 <= leftOff S /\ 1 <= rightOff S)
   let Eleft := Ed.filter (fun S => rightOff S = 0)
   let Eright := Ed.filter (fun S => leftOff S = 0)
   have hcov : Ed ⊆ Eboth ∪ (Eleft ∪ Eright) := by
     intro S hS
     by_cases hl0 : leftOff S = 0
     . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, hl0⟩))
     by_cases hr0 : rightOff S = 0
     . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, hr0⟩))
     . exact mem_union_left _ (mem_filter.mpr ⟨hS, by omega, by omega⟩)
   have huniq : ∀ S ∈ Ed, ∀ T ∈ Ed, leftOff S = leftOff T -> rightOff S = rightOff T -> S = T := by
     intro S hS T hT hl hr; ext x;rw [(hoff_eq S hS).2.2.2 x, (hoff_eq T hT).2.2.2 x, hl, hr]
   have hboth : Eboth.card <= Td.card := by
     refine card_le_card_of_injOn (fun S => (leftOff S, rightOff S)) ?_ ?_
     . intro S hS
       obtain ⟨hSE, hl1, hr1⟩ := mem_filter.mp (mem_coe.mp hS);obtain ⟨⟨hne, hmin, hmax⟩, -, -, -⟩ := hoff_eq S hSE
       refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hl1, hSL_max S hSE⟩, mem_Icc.mpr ⟨hr1, hSR_max S hSE⟩⟩, S, hSE, hmin ▸ min'_mem S hne, hmax ▸ max'_mem S hne⟩)
     . intro S hS T hT heq
       exact huniq S (mem_filter.mp (mem_coe.mp hS)).1
         T (mem_filter.mp (mem_coe.mp hT)).1 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
   have hleft : Eleft.card <= Ld := by
     have h1 : Eleft.card <= (Icc 1 Ld).card := by
       refine card_le_card_of_injOn leftOff ?_ ?_
       . intro S hS
         obtain ⟨hSE, hr0⟩ := mem_filter.mp (mem_coe.mp hS)
         have hl1 : 1 <= leftOff S := by
           by_contra h0; have hl0 : leftOff S = 0 := by omega
           have hS1 : S ⊆ {c} := fun x hx => by
             have := ((hoff_eq S hSE).2.2.2 x).mp hx; rw [hl0, hr0] at this; simp at this;exact mem_singleton.mpr (by omega)
           have := card_le_card hS1; have := (hEd S hSE).2.1; simp at *; omega
         exact mem_coe.mpr (mem_Icc.mpr ⟨hl1, hSL_max S hSE⟩)
       . intro S hS T hT heq
         exact huniq S (mem_filter.mp (mem_coe.mp hS)).1
           T (mem_filter.mp (mem_coe.mp hT)).1 heq
           ((mem_filter.mp (mem_coe.mp hS)).2.trans (mem_filter.mp (mem_coe.mp hT)).2.symm)
     rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
   have hright : Eright.card <= Rd := by
     have h1 : Eright.card <= (Icc 1 Rd).card := by
       refine card_le_card_of_injOn rightOff ?_ ?_
       . intro S hS
         obtain ⟨hSE, hl0⟩ := mem_filter.mp (mem_coe.mp hS)
         have hr1 : 1 <= rightOff S := by
           by_contra h0; have hr0 : rightOff S = 0 := by omega
           have hS1 : S ⊆ {c} := fun x hx => by
             have := ((hoff_eq S hSE).2.2.2 x).mp hx; rw [hl0, hr0] at this; simp at this;exact mem_singleton.mpr (by omega)
           have := card_le_card hS1; have := (hEd S hSE).2.1; simp at *; omega
         exact mem_coe.mpr (mem_Icc.mpr ⟨hr1, hSR_max S hSE⟩)
       . intro S hS T hT heq
         exact huniq S (mem_filter.mp (mem_coe.mp hS)).1
           T (mem_filter.mp (mem_coe.mp hT)).1
           ((mem_filter.mp (mem_coe.mp hS)).2.trans (mem_filter.mp (mem_coe.mp hT)).2.symm) heq
     rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
   have hc1 := le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _));omega
 let FLR := (Td.filter (fun p => Nat.Coprime p.1 p.2)).image (fun p => ({c - p.1 * d, c + p.2 * d} : Finset ℕ))
 let FLL := ((Icc 1 Ld ×ˢ Icc 1 Ld).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).image (fun p => ({c - p.1 * d, c - p.2 * d} : Finset ℕ))
 let FRR := ((Icc 1 Rd ×ˢ Icc 1 Rd).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2)).image (fun p => ({c + p.1 * d, c + p.2 * d} : Finset ℕ))
 let Fd := FLR ∪ (FLL ∪ FRR)
 have hFLR_card : (52 / 100 : ℝ) * (Td.card : ℝ) <= (FLR.card : ℝ) := by
   have hinj : Set.InjOn (fun p : ℕ × ℕ => ({c - p.1 * d, c + p.2 * d} : Finset ℕ)) ((Td.filter (fun p => Nat.Coprime p.1 p.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
     intro p hp q hq heq; dsimp only at heq;have hpI := mem_product.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hp)).1).1;have hqI := mem_product.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hq)).1).1;have hp1d : p.1 * d < c := hLd_lt p.1 (mem_Icc.mp hpI.1).1 (mem_Icc.mp hpI.1).2;have hq1d : q.1 * d < c := hLd_lt q.1 (mem_Icc.mp hqI.1).1 (mem_Icc.mp hqI.1).2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos (mem_Icc.mp hpI.1).1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos (mem_Icc.mp hpI.2).1 hd1;have hq1pos : 1 <= q.1 * d := Nat.mul_pos (mem_Icc.mp hqI.1).1 hd1
     have hq2pos : 1 <= q.2 * d := Nat.mul_pos (mem_Icc.mp hqI.2).1 hd1;have h1m : c - p.1 * d ∈ ({c - q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
     have h2m : c + p.2 * d ∈ ({c - q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
     simp only [mem_insert, mem_singleton] at h1m h2m;exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
   rw [card_image_of_injOn hinj];exact downward_closed_coprime_rect (filter_subset _ _) hTd_down
 have hFLL_card : (52 / 100 : ℝ) * ((Ld * (Ld - 1) / 2 : ℕ) : ℝ) <= (FLL.card : ℝ) := by
   have hinj : Set.InjOn (fun p : ℕ × ℕ => ({c - p.1 * d, c - p.2 * d} : Finset ℕ)) (((Icc 1 Ld ×ˢ Icc 1 Ld).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
     intro p hp q hq heq; dsimp only at heq;obtain ⟨hpP, hplt, -⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨hqP, hqlt, -⟩ := mem_filter.mp (mem_coe.mp hq);have hp2d : p.2 * d < c := hLd_lt p.2 (mem_Icc.mp (mem_product.mp hpP).2).1 (mem_Icc.mp (mem_product.mp hpP).2).2;have hq2d : q.2 * d < c := hLd_lt q.2 (mem_Icc.mp (mem_product.mp hqP).2).1 (mem_Icc.mp (mem_product.mp hqP).2).2;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hq12 : q.1 * d < q.2 * d := Nat.mul_lt_mul_of_pos_right hqlt (by omega)
     have h1m : c - p.1 * d ∈ ({c - q.1 * d, c - q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
     have h2m : c - p.2 * d ∈ ({c - q.1 * d, c - q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
     have h3m : c - q.1 * d ∈ ({c - p.1 * d, c - p.2 * d} : Finset ℕ) := by rw [heq]; simp
     simp only [mem_insert, mem_singleton] at h1m h2m h3m;exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
   rw [card_image_of_injOn hinj];exact coprime_pairs_triangle_ge Ld
 have hFRR_card : (52 / 100 : ℝ) * ((Rd * (Rd - 1) / 2 : ℕ) : ℝ) <= (FRR.card : ℝ) := by
   have hinj : Set.InjOn (fun p : ℕ × ℕ => ({c + p.1 * d, c + p.2 * d} : Finset ℕ)) (((Icc 1 Rd ×ˢ Icc 1 Rd).filter (fun p => p.1 < p.2 /\ Nat.Coprime p.1 p.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
     intro p hp q hq heq; dsimp only at heq;obtain ⟨-, hplt, -⟩ := mem_filter.mp (mem_coe.mp hp);obtain ⟨-, hqlt, -⟩ := mem_filter.mp (mem_coe.mp hq);have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hq12 : q.1 * d < q.2 * d := Nat.mul_lt_mul_of_pos_right hqlt (by omega);have h1m : c + p.1 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
     have h2m : c + p.2 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [<- heq]; simp
     have h3m : c + q.1 * d ∈ ({c + p.1 * d, c + p.2 * d} : Finset ℕ) := by rw [heq]; simp
     simp only [mem_insert, mem_singleton] at h1m h2m h3m;exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
   rw [card_image_of_injOn hinj];exact coprime_pairs_triangle_ge Rd
 have hdisj_LR_LL : Disjoint FLR FLL := by
   rw [Finset.disjoint_left]; intro e h1 h2;obtain ⟨p, hp, rfl⟩ := mem_image.mp h1;obtain ⟨q, hq, heq⟩ := mem_image.mp h2;have hp2pos : 1 <= p.2 * d := Nat.mul_pos (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).1 hd1;have hmem : c + p.2 * d ∈ ({c - q.1 * d, c - q.2 * d} : Finset ℕ) := by rw [heq]; simp
   simp only [mem_insert, mem_singleton] at hmem
   rcases hmem with h | h <;> omega
 have hdisj_LR_RR : Disjoint FLR FRR := by
   rw [Finset.disjoint_left]; intro e h1 h2;obtain ⟨p, hp, rfl⟩ := mem_image.mp h1;obtain ⟨q, hq, heq⟩ := mem_image.mp h2;have hp1I := mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp1d : p.1 * d < c := hLd_lt p.1 hp1I.1 hp1I.2;have hmem : c - p.1 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [heq]; simp
   simp only [mem_insert, mem_singleton] at hmem
   rcases hmem with h | h <;> omega
 have hdisj_LL_RR : Disjoint FLL FRR := by
   rw [Finset.disjoint_left]; intro e h1 h2;obtain ⟨p, hp, rfl⟩ := mem_image.mp h1;obtain ⟨q, hq, heq⟩ := mem_image.mp h2;have hp1I := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp1d : p.1 * d < c := hLd_lt p.1 hp1I.1 hp1I.2;have hmem : c - p.1 * d ∈ ({c + q.1 * d, c + q.2 * d} : Finset ℕ) := by rw [heq]; simp
   simp only [mem_insert, mem_singleton] at hmem
   rcases hmem with h | h <;> omega
 have hFd_card : Fd.card = FLR.card + FLL.card + FRR.card := by
   dsimp only [Fd];rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_LR_LL, hdisj_LR_RR⟩), card_union_of_disjoint hdisj_LL_RR]; omega
 have hgcd_pair : ∀ (a b : ℕ), a ≠ b -> Nat.gcd (distNat c a) (distNat c b) = d -> ∀ x ∈ ({a, b} : Finset ℕ), ∀ y ∈ ({a, b} : Finset ℕ), x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d := by
   intro a b hab hg x hx y hy hxy;simp only [mem_insert, mem_singleton] at hx hy
   rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
   . exact absurd rfl hxy
   . exact hg
   . rw [Nat.gcd_comm]; exact hg
   . exact absurd rfl hxy
 have hsub_each : ∀ e ∈ Fd, e ∈ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ x ∈ e, ∀ y ∈ e, x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d) /\ (∃ E0 ∈ Ed, e ⊆ E0) := by
   intro e he
   rcases mem_union.mp he with h1 | h23
   . obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
     obtain ⟨hpT, hcop⟩ := mem_filter.mp hp;obtain ⟨hpP, S, hSE, hiS, hjS⟩ := mem_filter.mp hpT;have hp1I := mem_Icc.mp (mem_product.mp hpP).1;have hp2I := mem_Icc.mp (mem_product.mp hpP).2;have hp1d : p.1 * d < c := hLd_lt p.1 hp1I.1 hp1I.2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos hp2I.1 hd1;have hne : c - p.1 * d ≠ c + p.2 * d := by omega
     have hgd : Nat.gcd (distNat c (c - p.1 * d)) (distNat c (c + p.2 * d)) = d := by
       rw [distNat_eq_sub' (by omega), distNat_eq_sub (by omega)];have h1 : c - (c - p.1 * d) = p.1 * d := by omega
       rw [h1, Nat.add_sub_cancel_left, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
     refine ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair hne⟩, hgcd_pair _ _ hne hgd, ⟨S, hSE, fun z hz => by
         simp only [mem_insert, mem_singleton] at hz
         rcases hz with rfl | rfl <;> assumption⟩⟩
     simp only [mem_insert, mem_singleton] at hz
     rcases hz with rfl | rfl
     . exact Finset.mem_erase.mpr ⟨by omega, (hEd S hSE).1 hiS⟩
     . exact Finset.mem_erase.mpr ⟨by omega, (hEd S hSE).1 hjS⟩
   . rcases mem_union.mp h23 with h2 | h3
     . obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
       obtain ⟨hpP, hplt, hcop⟩ := mem_filter.mp hp;have hp1I := mem_Icc.mp (mem_product.mp hpP).1;have hp2I := mem_Icc.mp (mem_product.mp hpP).2;have hp2d : p.2 * d < c := hLd_lt p.2 hp2I.1 hp2I.2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos hp2I.1 hd1;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hne : c - p.1 * d ≠ c - p.2 * d := by omega
       have hSL_spec := (hoff_eq SL hSL_mem).2.2.2
       have hiSL : c - p.1 * d ∈ SL := (hSL_spec _).mpr ⟨by
         have : p.1 * d <= leftOff SL * d := Nat.mul_le_mul_right d hp1I.2; omega, by omega, by
         have h1 : c - p.1 * d + p.1 * d = c := Nat.sub_add_cancel (by omega)
         conv_rhs => rw [<- h1]; rw [Nat.add_mul_mod_self_right]⟩
       have hjSL : c - p.2 * d ∈ SL := (hSL_spec _).mpr ⟨by
         have : p.2 * d <= leftOff SL * d := Nat.mul_le_mul_right d hp2I.2; omega, by omega, by
         have h1 : c - p.2 * d + p.2 * d = c := Nat.sub_add_cancel (by omega)
         conv_rhs => rw [<- h1]; rw [Nat.add_mul_mod_self_right]⟩
       have hgd : Nat.gcd (distNat c (c - p.1 * d)) (distNat c (c - p.2 * d)) = d := by
         rw [distNat_eq_sub' (by omega), distNat_eq_sub' (by omega)];have h1 : c - (c - p.1 * d) = p.1 * d := by omega
         have h2 : c - (c - p.2 * d) = p.2 * d := by omega
         rw [h1, h2, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
       refine ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair hne⟩, hgcd_pair _ _ hne hgd, ⟨SL, hSL_mem, fun z hz => by
           simp only [mem_insert, mem_singleton] at hz
           rcases hz with rfl | rfl <;> assumption⟩⟩
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨by omega, (hEd SL hSL_mem).1 hiSL⟩
       . exact Finset.mem_erase.mpr ⟨by omega, (hEd SL hSL_mem).1 hjSL⟩
     . obtain ⟨p, hp, rfl⟩ := mem_image.mp h3
       obtain ⟨hpP, hplt, hcop⟩ := mem_filter.mp hp;have hp1I := mem_Icc.mp (mem_product.mp hpP).1;have hp2I := mem_Icc.mp (mem_product.mp hpP).2;have hp1pos : 1 <= p.1 * d := Nat.mul_pos hp1I.1 hd1;have hp2pos : 1 <= p.2 * d := Nat.mul_pos hp2I.1 hd1;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have hne : c + p.1 * d ≠ c + p.2 * d := by omega
       have hSR_spec := (hoff_eq SR hSR_mem).2.2.2
       have hiSR : c + p.1 * d ∈ SR := (hSR_spec _).mpr ⟨by omega, by
         have : p.1 * d <= rightOff SR * d := Nat.mul_le_mul_right d hp1I.2; omega,
         by rw [Nat.add_mul_mod_self_right]⟩
       have hjSR : c + p.2 * d ∈ SR := (hSR_spec _).mpr ⟨by omega, by
         have : p.2 * d <= rightOff SR * d := Nat.mul_le_mul_right d hp2I.2; omega,
         by rw [Nat.add_mul_mod_self_right]⟩
       have hgd : Nat.gcd (distNat c (c + p.1 * d)) (distNat c (c + p.2 * d)) = d := by rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
       refine ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair hne⟩, hgcd_pair _ _ hne hgd, ⟨SR, hSR_mem, fun z hz => by
           simp only [mem_insert, mem_singleton] at hz
           rcases hz with rfl | rfl <;> assumption⟩⟩
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨by omega, (hEd SR hSR_mem).1 hiSR⟩
       . exact Finset.mem_erase.mpr ⟨by omega, (hEd SR hSR_mem).1 hjSR⟩
 have htri_cast : ∀ n : ℕ, ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
   intro n; rcases n with _ | k
   . simp
   . have hdiv : 2 ∣ (k + 1) * k := by
       rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
       . exact ⟨(k + 1) * m, by rw [hm]; ring⟩
       . exact ⟨(m + 1) * k, by rw [hm]; ring⟩
     have h1 : (((k + 1) * k / 2 : ℕ) : ℝ) * 2 = (((k + 1) * k : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
     simp only [Nat.add_sub_cancel] at h1 ⊢; push_cast at h1 ⊢; linarith
 have hTd_le_LR : (Td.card : ℝ) <= (Ld : ℝ) * (Rd : ℝ) := by
   have h1 : Td.card <= (Icc 1 Ld ×ˢ Icc 1 Rd).card := card_le_card (filter_subset _ _);rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at h1;exact_mod_cast h1
 have hFd_lb : (52 / 100 : ℝ) * ((Td.card : ℝ) + ((Ld : ℝ) ^ 2 / 2 - (Ld : ℝ) / 2) + ((Rd : ℝ) ^ 2 / 2 - (Rd : ℝ) / 2)) <= (Fd.card : ℝ) := by
   have hFdR : (Fd.card : ℝ) = (FLR.card : ℝ) + (FLL.card : ℝ) + (FRR.card : ℝ) := by exact_mod_cast hFd_card
   have hexp : ∀ x : ℝ, x * (x - 1) / 2 = x ^ 2 / 2 - x / 2 := fun x => by ring
   rw [htri_cast Ld, hexp] at hFLL_card; rw [htri_cast Rd, hexp] at hFRR_card; linarith
 have hEd_R : (Ed.card : ℝ) <= (Td.card : ℝ) + (Ld : ℝ) + (Rd : ℝ) := by exact_mod_cast hEd_le
 have hLR_amgm : (Td.card : ℝ) <= ((Ld : ℝ) ^ 2 + (Rd : ℝ) ^ 2) / 2 := by
   have hsq : 0 <= ((Ld : ℝ) - (Rd : ℝ)) ^ 2 := sq_nonneg _;linarith [hTd_le_LR, show ((Ld : ℝ) - (Rd : ℝ)) ^ 2 = (Ld : ℝ) ^ 2 - 2 * ((Ld : ℝ) * (Rd : ℝ)) + (Rd : ℝ) ^ 2 by ring]
 refine ⟨Fd, fun e he => (hsub_each e he).1, fun e he => (hsub_each e he).2.1, fun e he => (hsub_each e he).2.2, ?_, ?_, ?_⟩
 . have h1 : 0 <= ((Ld : ℝ) - 43) ^ 2 := sq_nonneg _
   have h2 : 0 <= ((Rd : ℝ) - 43) ^ 2 := sq_nonneg _;linarith [hFd_lb, hEd_R, hLR_amgm, show ((Ld : ℝ) - 43) ^ 2 = (Ld : ℝ) ^ 2 - 86 * (Ld : ℝ) + 1849 by ring, show ((Rd : ℝ) - 43) ^ 2 = (Rd : ℝ) ^ 2 - 86 * (Rd : ℝ) + 1849 by ring]
 . have h1 : 0 <= ((Ld : ℝ) - 63 / 2) ^ 2 := sq_nonneg _
   have h2 : 0 <= ((Rd : ℝ) - 63 / 2) ^ 2 := sq_nonneg _;linarith [hFd_lb, hEd_R, hLR_amgm, show ((Ld : ℝ) - 63 / 2) ^ 2 = (Ld : ℝ) ^ 2 - 63 * (Ld : ℝ) + 3969 / 4 by ring, show ((Rd : ℝ) - 63 / 2) ^ 2 = (Rd : ℝ) ^ 2 - 63 * (Rd : ℝ) + 3969 / 4 by ring]
 . intro X0 hN400 hc40 hX0
   have hX0_sub : Fd ∩ X0 ⊆ ((Icc 1 (Rd / 38)) ×ˢ (Icc (Rd - Rd / 38) Rd)).image (fun p => ({c + p.1 * d, c + p.2 * d} : Finset ℕ)) := by
     intro e he;obtain ⟨heF, heX⟩ := mem_inter.mp he;obtain ⟨x, y, he_eq, hcx, hx40, hy39, hyN⟩ := hX0 e heX;have hxy : x < y := by omega
     have heRR : e ∈ FRR := by
       rcases mem_union.mp heF with h1 | h23
       . exfalso; obtain ⟨p, hp, hpeq⟩ := mem_image.mp h1
         have hmem : c - p.1 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
         simp only [mem_insert, mem_singleton] at hmem; rcases hmem with h | h <;> omega
       . rcases mem_union.mp h23 with h2 | h3
         . exfalso; obtain ⟨p, hp, hpeq⟩ := mem_image.mp h2
           have hmem : c - p.1 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
           simp only [mem_insert, mem_singleton] at hmem; rcases hmem with h | h <;> omega
         . exact h3
     obtain ⟨p, hp, hpeq⟩ := mem_image.mp heRR;obtain ⟨hpP, hplt, -⟩ := mem_filter.mp hp;have hp1 := mem_Icc.mp (mem_product.mp hpP).1;have hp2 := mem_Icc.mp (mem_product.mp hpP).2;have hp12 : p.1 * d < p.2 * d := Nat.mul_lt_mul_of_pos_right hplt (by omega);have h1m : c + p.1 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
     have h2m : c + p.2 * d ∈ ({x, y} : Finset ℕ) := by rw [<- he_eq, <- hpeq]; simp
     have h3m : x ∈ ({c + p.1 * d, c + p.2 * d} : Finset ℕ) := by rw [hpeq, he_eq]; simp
     simp only [mem_insert, mem_singleton] at h1m h2m h3m;have hx_eq : x = c + p.1 * d := by omega
     have hy_eq : y = c + p.2 * d := by omega
     have hRd_lb : 38 * N <= 40 * (Rd * d) := by have : p.2 * d <= Rd * d := Nat.mul_le_mul_right d hp2.2; omega
     have hi_le : p.1 <= Rd / 38 := by
       have h1 : 38 * (p.1 * d) <= Rd * d := by omega
       have h2 : (38 * p.1) * d <= Rd * d := by rw [mul_assoc]; exact h1
       have h3 : 38 * p.1 <= Rd := Nat.le_of_mul_le_mul_right h2 (by omega);exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
     have hj_ge : Rd - Rd / 38 <= p.2 := by
       have hsub : (Rd - p.2) * d = Rd * d - p.2 * d := Nat.sub_mul Rd p.2 d;have h1 : 40 * ((Rd - p.2) * d) <= N := by have : p.2 * d <= Rd * d := Nat.mul_le_mul_right d hp2.2; omega
       have h2 : (38 * (Rd - p.2)) * d <= Rd * d := by rw [mul_assoc]; omega
       have h3 : 38 * (Rd - p.2) <= Rd := Nat.le_of_mul_le_mul_right h2 (by omega);have h4 : Rd - p.2 <= Rd / 38 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega);omega
     exact mem_image.mpr ⟨p, mem_product.mpr ⟨mem_Icc.mpr ⟨hp1.1, hi_le⟩, mem_Icc.mpr ⟨hj_ge, hp2.2⟩⟩, hpeq⟩
   have hX0_card : ((Fd ∩ X0).card : ℝ) <= (Rd : ℝ) ^ 2 / 1444 + (Rd : ℝ) / 38 := by
     have h1 := le_trans (card_le_card hX0_sub) card_image_le;rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel] at h1;have h2 : Rd + 1 - (Rd - Rd / 38) <= Rd / 38 + 1 := by omega
     have h3 : (Fd ∩ X0).card <= (Rd / 38) * (Rd / 38 + 1) := le_trans h1 (Nat.mul_le_mul_left _ h2);have h3R : ((Fd ∩ X0).card : ℝ) <= ((Rd / 38 : ℕ) : ℝ) * (((Rd / 38 : ℕ) : ℝ) + 1) := by exact_mod_cast h3
     have hdiv : ((Rd / 38 : ℕ) : ℝ) <= (Rd : ℝ) / 38 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self Rd 38
     have hnn : (0 : ℝ) <= ((Rd / 38 : ℕ) : ℝ) := Nat.cast_nonneg _;have hmul : ((Rd / 38 : ℕ) : ℝ) * (((Rd / 38 : ℕ) : ℝ) + 1) <= ((Rd : ℝ) / 38) * ((Rd : ℝ) / 38 + 1) := mul_le_mul hdiv (by linarith) (by positivity) (by positivity);linarith [h3R, hmul, show ((Rd : ℝ) / 38) * ((Rd : ℝ) / 38 + 1) = (Rd : ℝ) ^ 2 / 1444 + (Rd : ℝ) / 38 by ring]
   have hsdiffR : ((Fd \ X0).card : ℝ) + ((Fd ∩ X0).card : ℝ) = (Fd.card : ℝ) := by exact_mod_cast card_sdiff_add_card_inter Fd X0
   have h1 : 0 <= ((Ld : ℝ) - 63 / 2) ^ 2 := sq_nonneg _;have h2 : 0 <= ((Rd : ℝ) - 3332 / 100) ^ 2 := sq_nonneg _;have hR0 : (0 : ℝ) <= (Rd : ℝ) := Nat.cast_nonneg Rd;linarith [hFd_lb, hEd_R, hLR_amgm, hX0_card, hsdiffR, hR0, show ((Ld : ℝ) - 63 / 2) ^ 2 = (Ld : ℝ) ^ 2 - 63 * (Ld : ℝ) + 3969 / 4 by ring, show ((Rd : ℝ) - 3332 / 100) ^ 2 = (Rd : ℝ) ^ 2 - 6664 / 100 * (Rd : ℝ) + (3332 / 100) ^ 2 by ring]
lemma ap_forb_surplus {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {F E : Finset (Finset ℕ)} (hF : IsWellInter N F) (hE_sub : E ⊆ F) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) : ∃ Forb : Finset (Finset ℕ), Forb ⊆ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ e ∈ Forb, ∃ E0 ∈ E, e ⊆ E0 /\ ∀ x ∈ e, ∀ y ∈ e, x ≠ y -> (∀ a ∈ E0, a % 2 = c % 2) \/ (x % 2 ≠ c % 2 \/ y % 2 ≠ c % 2)) /\ (E.card : ℝ) <= (99 / 100 : ℝ) * (Forb.card : ℝ) + 55 * (N : ℝ) /\ (E.card : ℝ) <= (Forb.card : ℝ) + 40 * (N : ℝ) /\ (∀ X0 : Finset (Finset ℕ), 400 <= N -> 40 * c <= N ->
       (∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N) ->
       (E.card : ℝ) <= ((Forb \ X0).card : ℝ) + 42 * (N : ℝ)) := by
 classical
 have hstep_ex : ∀ S : {S // S ∈ E}, ∃ d, 1 <= d /\ d <= N /\ (∀ x ∈ S.1, x % d = c % d) /\ (∀ x ∈ S.1, ∀ y ∈ S.1, ∀ z, min x y <= z -> z <= max x y -> z % d = c % d -> z ∈ S.1) := by
   rintro ⟨S, hS⟩;obtain ⟨hS3, hcS, hAP⟩ := hE S hS;obtain ⟨d, hd1, -, -, hmem, -⟩ := apSet_canonical hAP (by omega);have hcm := (hmem c).mp hcS;have hne_er : (S.erase c).Nonempty := card_pos.mp (by rw [card_erase_of_mem hcS]; omega);obtain ⟨w, hw⟩ := hne_er;obtain ⟨hwc, hwS⟩ := Finset.mem_erase.mp hw;have hwm := (hmem w).mp hwS
   have hdvd : d ∣ distNat c w := by
     unfold distNat
     rcases le_total c w with hle | hle
     . rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp (hwm.2.2.trans hcm.2.2.symm).symm
     . rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp (hwm.2.2.trans hcm.2.2.symm)
   have hdN : d <= N := by
     have hle := Nat.le_of_dvd (distNat_pos_of_ne hwc.symm) hdvd;have hcI := mem_Icc.mp hc;have hwI := mem_Icc.mp (hF.1 S (hE_sub hS) hwS);unfold distNat at hle; omega
   refine ⟨d, hd1, hdN, fun x hx => ((hmem x).mp hx).2.2.trans hcm.2.2.symm, fun x hx y hy z hz1 hz2 hzm => ?_⟩
   have hxm := (hmem x).mp hx; have hym := (hmem y).mp hy;exact (hmem z).mpr ⟨by omega, by omega, hzm.trans hcm.2.2⟩
 choose step hstep using hstep_ex
 let Ed : ℕ -> Finset (Finset ℕ) := fun d => (E.attach.filter (fun S => step S = d)).image Subtype.val
 have hEd_card_att : ∀ d, (Ed d).card = (E.attach.filter (fun S => step S = d)).card := fun d =>
   card_image_of_injective _ Subtype.val_injective
 have hper_d : ∀ d ∈ Icc 1 N, ∃ Fd : Finset (Finset ℕ), Fd ⊆ ((Icc 1 N).erase c).powersetCard 2 /\ (∀ e ∈ Fd, ∀ x ∈ e, ∀ y ∈ e, x ≠ y -> Nat.gcd (distNat c x) (distNat c y) = d) /\ (∀ e ∈ Fd, ∃ E0 ∈ Ed d, e ⊆ E0) /\ ((Ed d).card : ℝ) <= (99 / 100 : ℝ) * (Fd.card : ℝ) + 55 /\ ((Ed d).card : ℝ) <= (Fd.card : ℝ) + 40 /\ (∀ X0 : Finset (Finset ℕ), 400 <= N -> 40 * c <= N -> (∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N) -> ((Ed d).card : ℝ) <= ((Fd \ X0).card : ℝ) + 42) := by
   intro d hdI
   refine ap_forb_step hN hc (mem_Icc.mp hdI).1 (fun S hS => ?_)
   obtain ⟨S', hS'f, rfl⟩ := mem_image.mp hS;have hsd := (mem_filter.mp hS'f).2;have hsp := hstep S'; rw [hsd] at hsp;exact ⟨hF.1 S'.1 (hE_sub S'.2), (hE S'.1 S'.2).1, (hE S'.1 S'.2).2.1, hsp.2.2.1, hsp.2.2.2⟩
 choose Forbd hForbd using hper_d
 let Forb := (Icc 1 N).attach.biUnion (fun d => Forbd d.1 d.2)
 have hForb_disj : Set.PairwiseDisjoint ((Icc 1 N).attach : Set {d // d ∈ Icc 1 N}) (fun d => Forbd d.1 d.2) := by
   intro d1 _ d2 _ hne;change Disjoint (Forbd d1.1 d1.2) (Forbd d2.1 d2.2);rw [Finset.disjoint_left]; intro e h1 h2;have hcard2 := (mem_powersetCard.mp ((hForbd d1.1 d1.2).1 h1)).2;obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard2;have hg1 := (hForbd d1.1 d1.2).2.1 {x, y} h1 x (by simp) y (by simp) hxy;have hg2 := (hForbd d2.1 d2.2).2.1 {x, y} h2 x (by simp) y (by simp) hxy;exact hne (Subtype.ext (hg1.symm.trans hg2))
 have hE_part : E.card = ∑ d ∈ (Icc 1 N).attach, (Ed d.1).card := by
   have hcov : E.attach = (Icc 1 N).attach.biUnion (fun d => E.attach.filter (fun S => step S = d.1)) := by
     ext S; simp only [mem_attach, true_iff, mem_biUnion, mem_filter, true_and]
     exact ⟨⟨step S, mem_Icc.mpr ⟨(hstep S).1, (hstep S).2.1⟩⟩, rfl⟩
   have hdisjE : Set.PairwiseDisjoint ((Icc 1 N).attach : Set {d // d ∈ Icc 1 N}) (fun d => E.attach.filter (fun S => step S = d.1)) := by
     intro d1 _ d2 _ hne;change Disjoint _ _;rw [Finset.disjoint_left]; intro S h1 h2;exact hne (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
   rw [<- card_attach, hcov, card_biUnion hdisjE];exact sum_congr rfl fun d _ => (hEd_card_att d.1).symm
 have hForb_card : Forb.card = ∑ d ∈ (Icc 1 N).attach, (Forbd d.1 d.2).card := card_biUnion hForb_disj;have hatt_card : (Icc 1 N).attach.card = N := by rw [card_attach, Nat.card_Icc, Nat.add_sub_cancel]
 refine ⟨Forb, ?_, ?_, ?_, ?_, ?_⟩
 . intro e he; obtain ⟨d, -, hed⟩ := mem_biUnion.mp he; exact (hForbd d.1 d.2).1 hed
 . intro e he
   obtain ⟨d, -, hed⟩ := mem_biUnion.mp he;obtain ⟨E0, hE0d, heE0⟩ := (hForbd d.1 d.2).2.2.1 e hed;obtain ⟨E0', hE0'f, rfl⟩ := mem_image.mp hE0d
   refine ⟨E0'.1, E0'.2, heE0, fun x hx y hy hxy => ?_⟩
   by_cases hpar : x % 2 = c % 2 /\ y % 2 = c % 2
   . left
     have hg_eq := (hForbd d.1 d.2).2.1 e hed x hx y hy hxy
     have h2x : 2 ∣ distNat c x := by
       unfold distNat
       rcases le_total c x with hle | hle
       . rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp hpar.1.symm
       . rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp hpar.1
     have h2y : 2 ∣ distNat c y := by
       unfold distNat
       rcases le_total c y with hle | hle
       . rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp hpar.2.symm
       . rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp hpar.2
     have h2d : 2 ∣ d.1 := hg_eq ▸ Nat.dvd_gcd h2x h2y;intro a ha;have ha_mod := (hstep E0').2.2.1 a ha;rw [(mem_filter.mp hE0'f).2] at ha_mod;obtain ⟨k, hk⟩ := h2d;rw [hk] at ha_mod;have h1 := congrArg (· % 2) ha_mod;rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h1
   . right; push Not at hpar; by_cases hx2 : x % 2 = c % 2
     . right; exact hpar hx2
     . left; exact hx2
 . have hsum : (E.card : ℝ) <= ∑ d ∈ (Icc 1 N).attach, ((99 / 100 : ℝ) * ((Forbd d.1 d.2).card : ℝ) + 55) := by
     have hER : (E.card : ℝ) = ∑ d ∈ (Icc 1 N).attach, ((Ed d.1).card : ℝ) := by exact_mod_cast hE_part
     rw [hER]; exact sum_le_sum fun d _ => (hForbd d.1 d.2).2.2.2.1
   rw [sum_add_distrib, <- mul_sum, sum_const, nsmul_eq_mul, hatt_card] at hsum;have hFR : (Forb.card : ℝ) = ∑ d ∈ (Icc 1 N).attach, ((Forbd d.1 d.2).card : ℝ) := by exact_mod_cast hForb_card
   linarith
 . have hsum : (E.card : ℝ) <= ∑ d ∈ (Icc 1 N).attach, (((Forbd d.1 d.2).card : ℝ) + 40) := by
     have hER : (E.card : ℝ) = ∑ d ∈ (Icc 1 N).attach, ((Ed d.1).card : ℝ) := by exact_mod_cast hE_part
     rw [hER]; exact sum_le_sum fun d _ => (hForbd d.1 d.2).2.2.2.2.1
   rw [sum_add_distrib, sum_const, nsmul_eq_mul, hatt_card] at hsum;have hFR : (Forb.card : ℝ) = ∑ d ∈ (Icc 1 N).attach, ((Forbd d.1 d.2).card : ℝ) := by exact_mod_cast hForb_card
   linarith
 . intro X0 hN400 hc40 hX0
   have hsdiff_eq : Forb \ X0 = (Icc 1 N).attach.biUnion (fun d => Forbd d.1 d.2 \ X0) := by
     ext e; simp [Forb, Finset.mem_sdiff, mem_biUnion]
   have hdisj_sd : Set.PairwiseDisjoint ((Icc 1 N).attach : Set {d // d ∈ Icc 1 N}) (fun d => Forbd d.1 d.2 \ X0) := fun d1 h1 d2 h2 hne =>
     (hForb_disj h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
   have hcard_sd : (Forb \ X0).card = ∑ d ∈ (Icc 1 N).attach, (Forbd d.1 d.2 \ X0).card := by rw [hsdiff_eq, card_biUnion hdisj_sd]
   have hsum : (E.card : ℝ) <= ∑ d ∈ (Icc 1 N).attach, (((Forbd d.1 d.2 \ X0).card : ℝ) + 42) := by
     have hER : (E.card : ℝ) = ∑ d ∈ (Icc 1 N).attach, ((Ed d.1).card : ℝ) := by exact_mod_cast hE_part
     rw [hER]; exact sum_le_sum fun d _ => (hForbd d.1 d.2).2.2.2.2.2 X0 hN400 hc40 hX0
   rw [sum_add_distrib, sum_const, nsmul_eq_mul, hatt_card] at hsum;have hFR : ((Forb \ X0).card : ℝ) = ∑ d ∈ (Icc 1 N).attach, ((Forbd d.1 d.2 \ X0).card : ℝ) := by exact_mod_cast hcard_sd
   linarith
lemma near_kernel_pair_avoidance {N c : ℕ} (hN : 400 <= N) (hc1 : 1 <= c) (hc40 : 40 * c <= N) {S : Finset ℕ} (hSsub : S ⊆ Icc 1 N) (hcS : c ∈ S) (hnotAP : ¬ APSet S) {X0 : Finset (Finset ℕ)} (hX0 : ∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N /\ (S ∩ Icc (x + 1) (y - 1)).Nonempty) : ∃ x ∈ S, ∃ y ∈ S, x ≠ c /\ y ≠ c /\ x ≠ y /\ ({x, y} : Finset ℕ) ∉ X0 /\ ¬ (∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ S) := by
 by_contra hno;push Not at hno
 have hnot_in_X0 : ∀ x y, ¬ (c < min x y /\ 40 * min x y <= N /\ 39 * N <= 40 * max x y) -> ({x, y} : Finset ℕ) ∉ X0 := by
   intro x y hcond hmem;obtain ⟨a, b, heq, hca, ha40, hb39, -, -⟩ := hX0 _ hmem;have hab : a < b := by omega
   have h1 : a ∈ ({x, y} : Finset ℕ) := by rw [heq]; simp
   have h2 : b ∈ ({x, y} : Finset ℕ) := by rw [heq]; simp
   have h3 : x ∈ ({a, b} : Finset ℕ) := by rw [<- heq]; simp
   simp only [mem_insert, mem_singleton] at h1 h2 h3;apply hcond
   rcases le_total x y with hle | hle
   . rw [min_eq_left hle, max_eq_right hle]; omega
   . rw [min_eq_right hle, max_eq_left hle]; omega
 set Ahi := N / 40
 set Clo := (39 * N + 39) / 40
 have hAhi_spec : ∀ x, x <= Ahi ↔ 40 * x <= N := fun x =>
   ⟨fun h => le_trans (Nat.mul_le_mul_left 40 h) (Nat.mul_div_le N 40), fun h => (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
 have hClo_spec : ∀ y, Clo <= y ↔ 39 * N <= 40 * y := fun y =>
   ⟨fun h => by have := Nat.lt_div_mul_add (a := 39 * N + 39) (b := 40) (by norm_num); omega, fun h => (Nat.div_le_iff_le_mul_add_pred (by norm_num)).mpr (by omega)⟩
 let SL := S.filter (fun w => w ≠ c /\ w <= Ahi)
 let SM := S.filter (fun w => Ahi < w /\ w < Clo)
 let SR := S.filter (fun w => Clo <= w)
 have hmid_hit : ∀ g, 1 <= g -> 40 * g <= N -> ∀ z, Clo <= z -> (∀ w, c <= w -> w <= z -> w % g = c % g -> w ∈ S) -> SM.Nonempty := by
   intro g hg1 hg40 z hz hfill
   set q := (Ahi - c) / g + 1
   set w := c + q * g
   have hw_gt : Ahi < w := by
     have h1 := Nat.lt_div_mul_add (a := Ahi - c) (b := g) (by omega);have h2 : q * g = ((Ahi - c) / g) * g + g := by dsimp only [q]; ring
     omega
   have hw_lt : w < Clo := by
     have h1 : ((Ahi - c) / g) * g <= Ahi - c := Nat.div_mul_le_self (Ahi - c) g;have h2 : q * g = ((Ahi - c) / g) * g + g := by dsimp only [q]; ring
     have hcA : c <= Ahi := (hAhi_spec c).mpr hc40;have hClo_ge : 39 * N <= 40 * Clo := (hClo_spec Clo).mp le_rfl;have hAhi_le : 40 * Ahi <= N := (hAhi_spec Ahi).mp le_rfl;omega
   have hwS : w ∈ S := hfill w (by omega) (by omega) (by dsimp only [w]; rw [Nat.add_mul_mod_self_right]);exact ⟨w, mem_filter.mpr ⟨hwS, hw_gt, hw_lt⟩⟩
 rcases SM.eq_empty_or_nonempty with hSM_empty | hSM_ne
 ·
   have hSR_card : SR.card <= 1 := by
     by_contra hgt;obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp (by omega : 1 < SR.card);obtain ⟨hz1S, hz1C⟩ := mem_filter.mp hz1;obtain ⟨hz2S, hz2C⟩ := mem_filter.mp hz2;have hz1N := (mem_Icc.mp (hSsub hz1S)).2;have hz2N := (mem_Icc.mp (hSsub hz2S)).2
     have hnotX : ({z1, z2} : Finset ℕ) ∉ X0 := hnot_in_X0 z1 z2 (by
       have h1 : 39 * N <= 40 * z1 := (hClo_spec z1).mp hz1C;have h2 : 39 * N <= 40 * z2 := (hClo_spec z2).mp hz2C
       omega)
     have hfill := hno z1 hz1S z2 hz2S (by have := (hClo_spec z1).mp hz1C; omega) (by have := (hClo_spec z2).mp hz2C; omega) hne hnotX
     set g := Nat.gcd (distNat c z1) (distNat c z2)
     have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne (by have := (hClo_spec z1).mp hz1C; omega))
     have hgdvd : g ∣ distNat z1 z2 := by
       have h1 : g ∣ z1 - c := by
         rw [<- distNat_eq_sub (by have := (hClo_spec z1).mp hz1C; omega)];exact Nat.gcd_dvd_left _ _
       have h2 : g ∣ z2 - c := by
         rw [<- distNat_eq_sub (by have := (hClo_spec z2).mp hz2C; omega)];exact Nat.gcd_dvd_right _ _
       rcases le_total z1 z2 with hle | hle
       . rw [distNat_eq_sub hle]
         have : z2 - z1 = (z2 - c) - (z1 - c) := by have := (hClo_spec z1).mp hz1C; omega
         rw [this]; exact Nat.dvd_sub h2 h1
       . rw [distNat_eq_sub' hle]
         have : z1 - z2 = (z1 - c) - (z2 - c) := by have := (hClo_spec z2).mp hz2C; omega
         rw [this]; exact Nat.dvd_sub h1 h2
     have hg40 : 40 * g <= N := by
       have hle := Nat.le_of_dvd (distNat_pos_of_ne hne) hgdvd;have h1 := (hClo_spec z1).mp hz1C; have h2 := (hClo_spec z2).mp hz2C;unfold distNat at hle; omega
     have hne_SM := hmid_hit g hg1 hg40 (max z1 z2) (le_trans hz1C (le_max_left _ _)) (fun w hw1 hw2 hwm =>
       hfill w (by have := (hClo_spec z1).mp hz1C; have := (hClo_spec z2).mp hz2C; omega) (by omega) hwm)
     rw [hSM_empty] at hne_SM; exact Finset.not_nonempty_empty hne_SM
   rcases SR.eq_empty_or_nonempty with hSR_empty | hSR_ne
   ·
     apply hnotAP
     refine (apSet_of_all_fill hcS (fun x hx y hy hxc hyc hxy => ?_)).1
     have hnotX : ({x, y} : Finset ℕ) ∉ X0 := hnot_in_X0 x y (by
       have hxlt : x < Clo := by
         by_contra hge; push Not at hge;have : x ∈ SR := mem_filter.mpr ⟨hx, hge⟩;rw [hSR_empty] at this; exact notMem_empty _ this
       have hylt : y < Clo := by
         by_contra hge; push Not at hge;have : y ∈ SR := mem_filter.mpr ⟨hy, hge⟩;rw [hSR_empty] at this; exact notMem_empty _ this
       have h1 : ¬ 39 * N <= 40 * x := by rw [<- hClo_spec]; omega
       have h2 : ¬ 39 * N <= 40 * y := by rw [<- hClo_spec]; omega
       omega)
     exact hno x hx y hy hxc hyc hxy hnotX
   . obtain ⟨z, hz_eq⟩ := card_eq_one.mp (le_antisymm hSR_card (card_pos.mpr hSR_ne))
     have hzR : z ∈ SR := by rw [hz_eq]; simp
     obtain ⟨hzS, hzC⟩ := mem_filter.mp hzR
     rcases SL.eq_empty_or_nonempty with hSL_empty | hSL_ne
     . apply hnotAP
       have hS2 : S.card <= 2 := by
         have hsub : S ⊆ {c, z} := by
           intro w hw
           by_cases hwc : w = c
           . simp [hwc]
           by_cases hwA : w <= Ahi
           . exfalso; have : w ∈ SL := mem_filter.mpr ⟨hw, hwc, hwA⟩
             rw [hSL_empty] at this; exact notMem_empty _ this
           by_cases hwC : Clo <= w
           . have : w ∈ SR := mem_filter.mpr ⟨hw, hwC⟩
             rw [hz_eq, mem_singleton] at this; simp [this]
           . exfalso; have : w ∈ SM := mem_filter.mpr ⟨hw, by omega, by omega⟩
             rw [hSM_empty] at this; exact notMem_empty _ this
         exact le_trans (card_le_card hsub) (card_le_two)
       obtain ⟨l, hl, hAP⟩ := isAP_of_card_le_two S ⟨c, hcS⟩ hS2;exact apSet_of_isAP S l hl hAP
     . set x := SL.max' hSL_ne
       have hxL : x ∈ SL := max'_mem SL hSL_ne;obtain ⟨hxS, hxc, hxA⟩ := mem_filter.mp hxL;have hcz : c < z := by have := (hClo_spec z).mp hzC; omega
       have hxz : x ≠ z := by have := (hAhi_spec x).mp hxA; have := (hClo_spec z).mp hzC; omega
       by_cases hcx : c < x
       ·
         by_cases hxzX : ({x, z} : Finset ℕ) ∈ X0
         . obtain ⟨a, b, heq, hca, ha40, hb39, -, ⟨w, hw⟩⟩ := hX0 _ hxzX
           have hab : a < b := by omega
           have h1 : a ∈ ({x, z} : Finset ℕ) := by rw [heq]; simp
           have h2 : b ∈ ({x, z} : Finset ℕ) := by rw [heq]; simp
           have h3 : x ∈ ({a, b} : Finset ℕ) := by rw [<- heq]; simp
           simp only [mem_insert, mem_singleton] at h1 h2 h3;have hax : a = x := by omega
           have hbz : b = z := by omega
           rw [hax, hbz] at hw;obtain ⟨hwS, hwI⟩ := mem_inter.mp hw;obtain ⟨hw1, hw2⟩ := mem_Icc.mp hwI
           have hwSM : w ∈ SM := by
             refine mem_filter.mpr ⟨hwS, ?_, ?_⟩
             . by_contra hle; push Not at hle
               have hwL : w ∈ SL := mem_filter.mpr ⟨hwS, by omega, hle⟩;have := le_max' SL w hwL; omega
             . by_contra hge; push Not at hge
               have hwR : w ∈ SR := mem_filter.mpr ⟨hwS, hge⟩;rw [hz_eq, mem_singleton] at hwR; omega
           rw [hSM_empty] at hwSM; exact notMem_empty _ hwSM
         . have hfill := hno x hxS z hzS hxc (by omega) hxz hxzX
           set g := Nat.gcd (distNat c x) (distNat c z)
           have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hxc.symm)
           have hg40 : 40 * g <= N := by
             have hle : g <= distNat c x := Nat.le_of_dvd (distNat_pos_of_ne hxc.symm) (Nat.gcd_dvd_left _ _);have := (hAhi_spec x).mp hxA; unfold distNat at hle; omega
           have hne_SM := hmid_hit g hg1 hg40 z hzC (fun w hw1 hw2 hwm =>
             hfill w (by omega) (by omega) hwm)
           rw [hSM_empty] at hne_SM; exact Finset.not_nonempty_empty hne_SM
       ·
         have hnotX : ({x, z} : Finset ℕ) ∉ X0 := hnot_in_X0 x z (by omega);have hfill := hno x hxS z hzS hxc (by omega) hxz hnotX
         set g := Nat.gcd (distNat c x) (distNat c z)
         have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (distNat_pos_of_ne hxc.symm)
         have hg40 : 40 * g <= N := by
           have hle : g <= distNat c x := Nat.le_of_dvd (distNat_pos_of_ne hxc.symm) (Nat.gcd_dvd_left _ _);unfold distNat at hle; omega
         have hne_SM := hmid_hit g hg1 hg40 z hzC (fun w hw1 hw2 hwm =>
           hfill w (by omega) (by omega) hwm)
         rw [hSM_empty] at hne_SM; exact Finset.not_nonempty_empty hne_SM
 ·
   let W := S.filter (fun w => w < Clo)
   have hcW : c ∈ W := mem_filter.mpr ⟨hcS, by
     by_contra hge; push Not at hge; have := (hClo_spec c).mp hge; omega⟩
   have hW_fill : ∀ x ∈ W, ∀ y ∈ W, x ≠ c -> y ≠ c -> x ≠ y -> ∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ W := by
     intro x hx y hy hxc hyc hxy w hw1 hw2 hwm;obtain ⟨hxS, hxC⟩ := mem_filter.mp hx;obtain ⟨hyS, hyC⟩ := mem_filter.mp hy
     have hnotX : ({x, y} : Finset ℕ) ∉ X0 := hnot_in_X0 x y (by
       have h1 : ¬ 39 * N <= 40 * x := by rw [<- hClo_spec]; omega
       have h2 : ¬ 39 * N <= 40 * y := by rw [<- hClo_spec]; omega
       omega)
     have hwS := hno x hxS y hyS hxc hyc hxy hnotX w hw1 hw2 hwm;have hcC : c < Clo := (mem_filter.mp hcW).2;exact mem_filter.mpr ⟨hwS, by omega⟩
   obtain ⟨m0, hm0⟩ := hSM_ne;have hm0W : m0 ∈ W := mem_filter.mpr ⟨(mem_filter.mp hm0).1, (mem_filter.mp hm0).2.2⟩;have hm0c : m0 ≠ c := by have := (mem_filter.mp hm0).2.1; have := (hAhi_spec c).mpr hc40; omega
   have hW2 : 2 <= W.card := one_lt_card.mpr ⟨c, hcW, m0, hm0W, hm0c.symm⟩;obtain ⟨-, hW_ap⟩ := apSet_of_all_fill hcW hW_fill;obtain ⟨d, hd1, hW_eq, hd_dvdW⟩ := hW_ap hW2
   set wmax := W.max' ⟨c, hcW⟩
   have hwmaxW : wmax ∈ W := max'_mem W ⟨c, hcW⟩;obtain ⟨hwmaxS, hwmaxC⟩ := mem_filter.mp hwmaxW;have hwmax_gtA : Ahi < wmax := lt_of_lt_of_le (mem_filter.mp hm0).2.1 (le_max' W m0 hm0W);have hc_lt_wmax : c < wmax := by have := (hAhi_spec c).mpr hc40; omega
   have hd_wmax : d ∣ wmax - c := by have := hd_dvdW wmax hwmaxW; rwa [distNat_eq_sub (le_of_lt hc_lt_wmax)] at this
   set M := (wmax - c) / d
   have hMd : M * d = wmax - c := Nat.div_mul_cancel hd_wmax;have hM1 : 1 <= M := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hMd; omega)
   have hrunW : ∀ k ≤ M, c + k * d ∈ W := by
     intro k hk;have hrp := (mem_runPart W c d wmax).mp (hW_eq ▸ hwmaxW);have hkd : k * d <= M * d := Nat.mul_le_mul_right d hk;exact hrp.2.2 (c + k * d) (by omega) (by omega) (by rw [Nat.add_mul_mod_self_right])
   have hSR_props : ∀ z ∈ SR, d ∣ z - c /\ 19 * N <= 40 * (M * d) := by
     intro z hz;obtain ⟨hzS, hzC⟩ := mem_filter.mp hz;have hwmax_lt_z : wmax < z := by omega
     have hnotX : ({wmax, z} : Finset ℕ) ∉ X0 := hnot_in_X0 wmax z (by
       have h1 : ¬ 40 * wmax <= N := by rw [<- hAhi_spec]; omega
       omega)
     have hfill := hno wmax hwmaxS z hzS (by omega) (by omega) (by omega) hnotX
     set g := Nat.gcd (wmax - c) (z - c)
     have hg_eq : Nat.gcd (distNat c wmax) (distNat c z) = g := by rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega)]
     have hg1 : 1 <= g := Nat.gcd_pos_of_pos_left _ (by omega)
     have hgd : d ∣ g := by
       by_contra hndvd;have hg_lt : g < wmax - c := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) (fun h => hndvd (h ▸ hd_wmax));have hcgS : c + g ∈ S := hfill (c + g) (by omega) (by omega) (by rw [hg_eq, Nat.add_mod_right]);have hcgW : c + g ∈ W := mem_filter.mpr ⟨hcgS, by omega⟩;have hdg' := hd_dvdW (c + g) hcgW;rw [distNat_eq_sub (by omega), Nat.add_sub_cancel_left] at hdg';exact hndvd hdg'
     have hdz : d ∣ z - c := dvd_trans hgd (Nat.gcd_dvd_right _ _)
     have hwg_ge : Clo <= wmax + g := by
       by_contra hlt; push Not at hlt
       have hg_dvd_diff : g ∣ z - wmax := by
         have : z - wmax = (z - c) - (wmax - c) := by omega
         rw [this]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
       have hwg_le_z : wmax + g <= z := by have := Nat.le_of_dvd (by omega) hg_dvd_diff; omega
       have hwg_mod : (wmax + g) % g = c % g := by
         have h1 : wmax + g = c + ((wmax - c) + g) := by omega
         have h2 : g ∣ (wmax - c) + g := dvd_add (Nat.gcd_dvd_left _ _) (dvd_refl g);obtain ⟨t, ht⟩ := h2;rw [h1, ht, Nat.add_mul_mod_self_left]
       have hwgS : wmax + g ∈ S := hfill (wmax + g) (by omega) (by omega) (by rw [hg_eq]; exact hwg_mod);have hwgW : wmax + g ∈ W := mem_filter.mpr ⟨hwgS, hlt⟩;have := le_max' W (wmax + g) hwgW; omega
     have hg_le : g <= M * d := hMd ▸ Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _);have hClo39 := (hClo_spec Clo).mp le_rfl;exact ⟨hdz, by omega⟩
   have hex_z : ∃ z ∈ SR, z ∉ runPart S c d := by
     by_contra hall; push Not at hall;apply hnotAP
     have hS_eq : S = runPart S c d := by
       refine Finset.Subset.antisymm (fun w hw => ?_) (runPart_subset S c d)
       by_cases hwC : w < Clo
       . have hwW : w ∈ W := mem_filter.mpr ⟨hw, hwC⟩
         have hrp := (mem_runPart W c d w).mp (hW_eq ▸ hwW)
         exact (mem_runPart S c d w).mpr ⟨hw, hrp.2.1, fun y hy1 hy2 hym =>
           (mem_filter.mp (hrp.2.2 y hy1 hy2 hym)).1⟩
       . exact hall w (mem_filter.mpr ⟨hw, by omega⟩)
     exact hS_eq ▸ runPart_isAP hcS hd1
   obtain ⟨z, hzR, hz_notR⟩ := hex_z;obtain ⟨hzS, hzC⟩ := mem_filter.mp hzR;obtain ⟨hdz, hMd19⟩ := hSR_props z hzR
   set K := (z - c) / d
   have hKd : K * d = z - c := Nat.div_mul_cancel hdz;have hzN : z <= N := (mem_Icc.mp (hSsub hzS)).2;have hK_pos : 1 <= K := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hKd; omega)
   have hK_ub : 19 * K <= 40 * M := by
     have h1 : 19 * (K * d) <= 40 * (M * d) := by omega
     have h2 : (19 * K) * d <= (40 * M) * d := by nlinarith
     exact Nat.le_of_mul_le_mul_right h2 (by omega)
   set K0 := (Ahi - c) / d
   have hK0_le : 19 * K0 <= M := by
     have h1 : K0 * d <= Ahi := le_trans (Nat.div_mul_le_self (Ahi - c) d) (Nat.sub_le _ _);have hAhi40 := (hAhi_spec Ahi).mp le_rfl
     have h2 : (19 * K0) * d <= M * d := by
       have h3 : 40 * ((19 * K0) * d) = 19 * (40 * (K0 * d)) := by ring
       have h4 : 40 * (K0 * d) <= N := by omega
       have h5 : 19 * (40 * (K0 * d)) <= 19 * N := Nat.mul_le_mul_left 19 h4;omega
     exact Nat.le_of_mul_le_mul_right h2 (by omega)
   have hno_cop : ∀ k, K0 < k -> k <= M -> ¬ Nat.Coprime k K := by
     intro k hk1 hk2 hcop;have hckW : c + k * d ∈ W := hrunW k hk2;have hckS : c + k * d ∈ S := (mem_filter.mp hckW).1
     have hck_gtA : Ahi < c + k * d := by
       have h1 : Ahi - c < K0 * d + d := Nat.lt_div_mul_add (a := Ahi - c) (b := d) (by omega);have h2 : (K0 + 1) * d <= k * d := Nat.mul_le_mul_right d hk1;have h3 : (K0 + 1) * d = K0 * d + d := by ring
       have hcA : c <= Ahi := (hAhi_spec c).mpr hc40;omega
     have hck_ltC : c + k * d < Clo := (mem_filter.mp hckW).2
     have hnotX : ({c + k * d, z} : Finset ℕ) ∉ X0 := hnot_in_X0 (c + k * d) z (by
       have h1 : ¬ 40 * (c + k * d) <= N := by rw [<- hAhi_spec]; omega
       omega)
     have hfill := hno (c + k * d) hckS z hzS (by nlinarith) (by omega) (by omega) hnotX;have hgcd_d : Nat.gcd (distNat c (c + k * d)) (distNat c z) = d := by rw [distNat_eq_sub (by omega), distNat_eq_sub (by omega), Nat.add_sub_cancel_left, <- hKd, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
     apply hz_notR;rw [mem_runPart]
     refine ⟨hzS, ?_, fun w hw1 hw2 hwm => hfill w (by omega) (by omega) (by rwa [hgcd_d])⟩
     have : z = c + K * d := by omega
     rw [this, Nat.add_mul_mod_self_right]
   rcases Nat.eq_zero_or_pos K0 with hK0_0 | hK0_pos
   . exact hno_cop 1 (by omega) hM1 (Nat.coprime_one_left K)
   . have hM19 : 19 <= M := by omega
     by_cases hM24 : M < 24
     . have hK0_1 : K0 = 1 := by omega
       have h11 : 11 ∣ K := by
         have hnc := hno_cop 11 (by omega) (by omega);exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).not_left.mp hnc
       have h13 : 13 ∣ K := by
         have hnc := hno_cop 13 (by omega) (by omega);exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).not_left.mp hnc
       have h143 : 11 * 13 ∣ K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h11 h13;have := Nat.le_of_dvd hK_pos h143;omega
     . push Not at hM24
       obtain ⟨p1, hp1_pr, hp1_lo, hp1_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega);obtain ⟨p2, hp2_pr, hp2_lo, hp2_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 4) (by omega);have hp1_leM : p1 <= M := by omega
       have hp2_lt_p1 : p2 < p1 := by omega
       have hK0_lt_p2 : K0 < p2 := by omega
       have hp1_dvd : p1 ∣ K := (hp1_pr.coprime_iff_not_dvd).not_left.mp (hno_cop p1 (by omega) hp1_leM);have hp2_dvd : p2 ∣ K := (hp2_pr.coprime_iff_not_dvd).not_left.mp (hno_cop p2 hK0_lt_p2 (by omega));have hcop_p : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1_pr hp2_pr).mpr (ne_of_gt hp2_lt_p1);have hmul_dvd : p1 * p2 ∣ K := hcop_p.mul_dvd_of_dvd_of_dvd hp1_dvd hp2_dvd;have hmul_le : p1 * p2 <= K := Nat.le_of_dvd hK_pos hmul_dvd;have h2p1 : M + 1 <= 2 * p1 := by omega
       have h4p2 : M + 1 <= 4 * p2 := by omega
       nlinarith
lemma near_kernel_linear_bound_left {N c : ℕ} (hN : 400 <= N) (hc : c ∈ Icc 1 N) {F : Finset (Finset ℕ)} (hF : IsWellInter N F) (hnear : ∀ B ∈ F, c ∉ B -> 39 * N <= 40 * B.card) (hc40 : (∃ B ∈ F, c ∉ B /\ ∃ l r, B = Icc l r) -> 40 * c <= N) : (F.card : ℝ) <= (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) + 46 * (N : ℝ) + 3 := by
 classical
 let F0 := F.filter (fun S => S.card <= 2)
 let Fcbar := F.filter (fun S => 3 <= S.card /\ c ∉ S)
 let E := F.filter (fun S => 3 <= S.card /\ c ∈ S /\ APSet S)
 let H := F.filter (fun S => 3 <= S.card /\ c ∈ S /\ ¬ APSet S)
 have hF_cov : F ⊆ F0 ∪ (Fcbar ∪ (E ∪ H)) := by
   intro S hS
   by_cases h2 : S.card <= 2
   . exact mem_union_left _ (mem_filter.mpr ⟨hS, h2⟩)
   by_cases hcS : c ∈ S
   . by_cases hap : APSet S
     . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hcS, hap⟩)))
     . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega, hcS, hap⟩)))
   . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, by omega, hcS⟩))
 have hF_card : F.card <= F0.card + Fcbar.card + E.card + H.card := by
   have h1 := le_trans (card_le_card hF_cov) (card_union_le _ _);have h2 := card_union_le Fcbar (E ∪ H);have h3 := card_union_le E H;omega
 have hF0_card : F0.card <= N + 3 := card_size_le_two hF
 let Ifam := Fcbar.filter (fun B => ∃ l r, B = Icc l r)
 let Fcbar_nonI := Fcbar.filter (fun B => ¬ ∃ l r, B = Icc l r)
 have hFcbar_split : Fcbar.card <= Ifam.card + Fcbar_nonI.card := by
   refine le_trans (card_le_card ?_) (card_union_le _ _)
   intro B hB
   by_cases hI : ∃ l r, B = Icc l r
   . exact mem_union_left _ (mem_filter.mpr ⟨hB, hI⟩)
   . exact mem_union_right _ (mem_filter.mpr ⟨hB, hI⟩)
 have hnonI_le : Fcbar_nonI.card <= N := by
   by_cases h1 : Fcbar_nonI.card <= 1
   . omega
   set mid := N / 2
   have hinter_int : ∀ B1 ∈ Fcbar, ∀ B2 ∈ Fcbar, B1 ≠ B2 -> mid ∈ B1 ∩ B2 /\ ∃ l r, B1 ∩ B2 = Icc l r := by
     intro B1 hB1 B2 hB2 hne;have hB1F := (mem_filter.mp hB1).1;have hB2F := (mem_filter.mp hB2).1;have hc1 := hnear B1 hB1F (mem_filter.mp hB1).2.2;have hc2 := hnear B2 hB2F (mem_filter.mp hB2).2.2
     have hu_le : (B1 ∪ B2).card <= N := by
       have := card_le_card (Finset.union_subset (hF.1 B1 hB1F) (hF.1 B2 hB2F));rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
     have hiu := card_union_add_card_inter B1 B2;have hinter_sz : 38 * N <= 40 * (B1 ∩ B2).card := by omega
     have hAP := hF.2 B1 hB1F B2 hB2F hne;obtain ⟨d, hd1, hab, -, hmem, hcard_eq⟩ := apSet_canonical hAP (by omega)
     set a := (B1 ∩ B2).min' (card_pos.mp (by omega))
     set b := (B1 ∩ B2).max' (card_pos.mp (by omega))
     have ha1 : 1 <= a := (mem_Icc.mp (hF.1 B1 hB1F (mem_of_mem_inter_left (min'_mem _ _)))).1;have hbN : b <= N := (mem_Icc.mp (hF.1 B1 hB1F (mem_of_mem_inter_left (max'_mem _ _)))).2
     have hd_eq1 : d = 1 := by
       by_contra hne1;have hd2 : 2 <= d := by omega
       have hmul : ((B1 ∩ B2).card - 1) * 2 <= ((B1 ∩ B2).card - 1) * d := Nat.mul_le_mul_left _ hd2;omega
     rw [hd_eq1] at hmem hcard_eq
     have hIcc : B1 ∩ B2 = Icc a b := by
       ext x; rw [hmem x, mem_Icc]; simp only [Nat.mod_one, and_true]
     have hmid_mem : mid ∈ B1 ∩ B2 := by rw [hIcc, mem_Icc]; omega
     exact ⟨hmid_mem, a, b, hIcc⟩
   have hmid_in : ∀ B ∈ Fcbar_nonI, mid ∈ B := by
     intro B hB;obtain ⟨A1, hA1, A2, hA2, hA12⟩ := one_lt_card.mp (by omega : 1 < Fcbar_nonI.card)
     by_cases hBA1 : B = A1
     . exact mem_of_mem_inter_left (hinter_int B (mem_filter.mp hB).1
         A2 (mem_filter.mp hA2).1 (hBA1 ▸ hA12)).1
     . exact mem_of_mem_inter_left (hinter_int B (mem_filter.mp hB).1
         A1 (mem_filter.mp hA1).1 hBA1).1
   have hdiff_ne : ∀ B : {B // B ∈ Fcbar_nonI}, (B.1 \ runPart B.1 mid 1).Nonempty := by
     rintro ⟨B, hB⟩;by_contra hE;rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE;have hBeq : B = runPart B mid 1 := Finset.Subset.antisymm hE (runPart_subset B mid 1);have hmidB := hmid_in B hB;have hneB : B.Nonempty := ⟨mid, hmidB⟩;apply (mem_filter.mp hB).2
     refine ⟨B.min' hneB, B.max' hneB, ?_⟩
     ext x; rw [mem_Icc]
     constructor
     . intro hx; exact ⟨min'_le B x hx, le_max' B x hx⟩
     . rintro ⟨hx1, hx2⟩
       have hmin_rp := (mem_runPart B mid 1 (B.min' hneB)).mp (hBeq ▸ min'_mem B hneB);have hmax_rp := (mem_runPart B mid 1 (B.max' hneB)).mp (hBeq ▸ max'_mem B hneB);have hmin_le : B.min' hneB <= mid := min'_le B mid hmidB;have hmid_le : mid <= B.max' hneB := le_max' B mid hmidB
       rcases le_total x mid with hle | hle
       . exact hmin_rp.2.2 x (by omega) (by omega) (by simp [Nat.mod_one])
       . exact hmax_rp.2.2 x (by omega) (by omega) (by simp [Nat.mod_one])
   choose wB hwB using hdiff_ne
   have hcard_le : Fcbar_nonI.card <= (Icc 1 N).card := by
     rw [<- card_attach]
     refine card_le_card_of_injOn wB ?_ ?_
     . intro B _
       exact mem_coe.mpr (hF.1 B.1 (mem_filter.mp (mem_filter.mp B.2).1).1 (Finset.sdiff_subset (hwB B)))
     . intro B1 _ B2 _ heq
       by_contra hne;have hB12 : B1.1 ≠ B2.1 := fun h => hne (Subtype.ext h)
       obtain ⟨hmid_in12, l, r, hIcc⟩ := hinter_int B1.1 (mem_filter.mp B1.2).1
         B2.1 (mem_filter.mp B2.2).1 hB12
       have hw1 := Finset.mem_sdiff.mp (hwB B1);have hw2 := Finset.mem_sdiff.mp (heq ▸ hwB B2);have hw12 : wB B1 ∈ B1.1 ∩ B2.1 := mem_inter.mpr ⟨hw1.1, hw2.1⟩;apply hw1.2;rw [mem_runPart]
       refine ⟨hw1.1, by simp [Nat.mod_one], fun y hy1 hy2 _ => ?_⟩
       rw [hIcc, mem_Icc] at hmid_in12 hw12;have hy12 : y ∈ B1.1 ∩ B2.1 := by rw [hIcc, mem_Icc]; omega
       exact mem_of_mem_inter_left hy12
   rwa [Nat.card_Icc, Nat.add_sub_cancel] at hcard_le
 let U := ((Icc 1 N).erase c).powersetCard 2
 have hU_card : U.card = (N - 1) * (N - 2) / 2 := by
   dsimp only [U];rw [card_powersetCard, card_erase_of_mem hc, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right];have : N - 1 - 1 = N - 2 := by omega
   rw [this]
 obtain ⟨Forb, hForb_sub, hForb_inE, -, hE_forb, hE_forb_X0⟩ := ap_forb_surplus (by omega) hc hF (fun S hS => (mem_filter.mp hS).1) (fun S hS => (mem_filter.mp hS).2)
 have hpair_to_U : ∀ S ∈ H, ∀ x y, x ∈ S -> y ∈ S -> x ≠ c -> y ≠ c -> x ≠ y -> ¬ (∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ S) -> ({x, y} : Finset ℕ) ∈ U \ Forb /\ IsDeltaTriplet F S c x y := by
   intro S hS x y hxS hyS hxc hyc hxy hnofill;have hSF := (mem_filter.mp hS).1;have hcS := (mem_filter.mp hS).2.2.1;have hnotAP := (mem_filter.mp hS).2.2.2
   have hdt : IsDeltaTriplet F S c x y := by
     by_contra hnot;have hnu := nu_triplet_fill hF hSF hcS hxS hyS hxc.symm hyc.symm hxy hnot;exact hnofill hnu.2.2.2
   have hmemU : ({x, y} : Finset ℕ) ∈ U := mem_powersetCard.mpr ⟨fun z hz => by
     simp only [mem_insert, mem_singleton] at hz
     rcases hz with rfl | rfl
     . exact Finset.mem_erase.mpr ⟨hxc, hF.1 S hSF hxS⟩
     . exact Finset.mem_erase.mpr ⟨hyc, hF.1 S hSF hyS⟩, card_pair hxy⟩
   have hnotForb : ({x, y} : Finset ℕ) ∉ Forb := by
     intro hmemF;obtain ⟨E0, hE0, heE0, -⟩ := hForb_inE _ hmemF;have hE0F := (mem_filter.mp hE0).1;have hE0AP := (mem_filter.mp hE0).2.2.2;have hE0c := (mem_filter.mp hE0).2.2.1;have hSE0 : E0 ≠ S := fun h => hnotAP (h ▸ hE0AP)
     exact hdt.2.2.2.2.2.2 E0 hE0F hSE0 ⟨hE0c, heE0 (by simp), heE0 (by simp)⟩
   exact ⟨Finset.mem_sdiff.mpr ⟨hmemU, hnotForb⟩, hdt⟩
 rcases Ifam.eq_empty_or_nonempty with hIfam_empty | hIfam_ne
 ·
   have hH_pair : ∀ S : {S // S ∈ H}, ∃ e : Finset ℕ, e ∈ U \ Forb /\ ∃ x y, e = {x, y} /\ IsDeltaTriplet F S.1 c x y := by
     rintro ⟨S, hS⟩;have hcS := (mem_filter.mp hS).2.2.1;have hnotAP := (mem_filter.mp hS).2.2.2
     have hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ c /\ y ≠ c /\ x ≠ y /\ ¬ (∀ w, min c (min x y) <= w -> w <= max c (max x y) -> w % Nat.gcd (distNat c x) (distNat c y) = c % Nat.gcd (distNat c x) (distNat c y) -> w ∈ S) := by
       by_contra hall; push Not at hall;exact hnotAP (apSet_of_all_fill hcS hall).1
     obtain ⟨x, hxS, y, hyS, hxc, hyc, hxy, hnofill⟩ := hex;obtain ⟨he, hdt⟩ := hpair_to_U S hS x y hxS hyS hxc hyc hxy hnofill;exact ⟨{x, y}, he, x, y, rfl, hdt⟩
   choose eH heH using hH_pair
   have hH_le : H.card <= (U \ Forb).card := by
     rw [<- card_attach]
     refine card_le_card_of_injOn eH (fun S _ => mem_coe.mpr (heH S).1) ?_
     intro S _ T _ heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
     obtain ⟨x, y, hSe, hdtS⟩ := (heH S).2;obtain ⟨a, b, hTe, hdtT⟩ := (heH T).2
     have hxy_sub : ({x, y} : Finset ℕ) ⊆ T.1 := by
       rw [<- hSe, heq, hTe];intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
     exact hdtS.2.2.2.2.2.2 T.1 (mem_filter.mp T.2).1 hST.symm ⟨hdtT.1, hxy_sub (by simp), hxy_sub (by simp)⟩
   have hUF : (U \ Forb).card + Forb.card = U.card := card_sdiff_add_card_eq_card hForb_sub;have hFcbar_le : Fcbar.card <= N := by rw [hIfam_empty, card_empty] at hFcbar_split; omega
   have hF_R : (F.card : ℝ) <= (F0.card : ℝ) + (Fcbar.card : ℝ) + (E.card : ℝ) + (H.card : ℝ) := by exact_mod_cast hF_card
   have hF0_R : (F0.card : ℝ) <= (N : ℝ) + 3 := by exact_mod_cast hF0_card
   have hFc_R : (Fcbar.card : ℝ) <= (N : ℝ) := by exact_mod_cast hFcbar_le
   have hH_R : (H.card : ℝ) + (Forb.card : ℝ) <= (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) := by
     have : H.card + Forb.card <= (N - 1) * (N - 2) / 2 := by rw [<- hU_card, <- hUF]; omega
     exact_mod_cast this
   linarith
 ·
   have hc40_val : 40 * c <= N := by
     obtain ⟨B0, hB0⟩ := hIfam_ne;obtain ⟨hB0c, l, r, hB0eq⟩ := mem_filter.mp hB0;exact hc40 ⟨B0, (mem_filter.mp hB0c).1, (mem_filter.mp hB0c).2.2, l, r, hB0eq⟩
   have hIfam_lr : ∀ B ∈ Ifam, ∃ l r, B = Icc l r /\ c < l /\ l <= r /\ r <= N /\ 40 * (l - 1) <= N /\ 39 * N <= 40 * r := by
     intro B hB;obtain ⟨hBc, l, r, hBeq⟩ := mem_filter.mp hB;have hBF := (mem_filter.mp hBc).1;have hcnotB := (mem_filter.mp hBc).2.2;have hBsz := hnear B hBF hcnotB;have hBne : B.Nonempty := card_pos.mp (by omega)
     have hlr : l <= r := by
       rw [hBeq] at hBne; obtain ⟨w, hw⟩ := hBne;have := mem_Icc.mp hw; omega
     have hl1 : 1 <= l := (mem_Icc.mp (hF.1 B hBF (hBeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩))).1;have hrN : r <= N := (mem_Icc.mp (hF.1 B hBF (hBeq.symm ▸ mem_Icc.mpr ⟨hlr, le_rfl⟩))).2;have hBcard : B.card = r + 1 - l := by rw [hBeq, Nat.card_Icc]
     have hcl : c < l := by
       by_contra hle; push Not at hle
       have hrc : r < c := by
         by_contra hge; push Not at hge;exact hcnotB (hBeq.symm ▸ mem_Icc.mpr ⟨hle, hge⟩)
       omega
     exact ⟨l, r, hBeq, hcl, hlr, hrN, by omega, by omega⟩
   let Ifam_l := Ifam.filter (fun B => c + 1 ∈ B)
   let Ifam_r := Ifam.filter (fun B => N ∈ B)
   let Ifam_int := Ifam.filter (fun B => c + 1 ∉ B /\ N ∉ B)
   have hIfam_cov : Ifam ⊆ Ifam_l ∪ (Ifam_r ∪ Ifam_int) := by
     intro B hB
     by_cases h1 : c + 1 ∈ B
     . exact mem_union_left _ (mem_filter.mpr ⟨hB, h1⟩)
     by_cases h2 : N ∈ B
     . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hB, h2⟩))
     . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hB, h1, h2⟩))
   have hIl_le : Ifam_l.card <= N := by
     have h1 : Ifam_l.card <= (Icc 1 N).card := by
       refine card_le_card_of_injOn (fun B => B.card) ?_ ?_
       . intro B hB
         have hBF := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).1;have hB3 := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).2.1;have hleN := card_le_card (hF.1 B hBF); rw [Nat.card_Icc, Nat.add_sub_cancel] at hleN;exact mem_coe.mpr (mem_Icc.mpr ⟨by dsimp only; omega, hleN⟩)
       . intro B1 hB1 B2 hB2 heq
         dsimp only at heq;obtain ⟨hB1I, hc1_1⟩ := mem_filter.mp (mem_coe.mp hB1);obtain ⟨hB2I, hc1_2⟩ := mem_filter.mp (mem_coe.mp hB2);obtain ⟨l1, r1, h1eq, hcl1, hlr1, -, -, -⟩ := hIfam_lr B1 hB1I;obtain ⟨l2, r2, h2eq, hcl2, hlr2, -, -, -⟩ := hIfam_lr B2 hB2I;rw [h1eq, mem_Icc] at hc1_1;rw [h2eq, mem_Icc] at hc1_2;have hl1 : l1 = c + 1 := by omega
         have hl2 : l2 = c + 1 := by omega
         rw [h1eq, h2eq, Nat.card_Icc, Nat.card_Icc] at heq;have hr : r1 = r2 := by omega
         rw [h1eq, h2eq, hl1, hl2, hr]
     rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
   have hIr_le : Ifam_r.card <= N := by
     have h1 : Ifam_r.card <= (Icc 1 N).card := by
       refine card_le_card_of_injOn (fun B => B.card) ?_ ?_
       . intro B hB
         have hBF := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).1;have hB3 := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hB)).1).1).2.1;have hleN := card_le_card (hF.1 B hBF); rw [Nat.card_Icc, Nat.add_sub_cancel] at hleN;exact mem_coe.mpr (mem_Icc.mpr ⟨by dsimp only; omega, hleN⟩)
       . intro B1 hB1 B2 hB2 heq
         dsimp only at heq;obtain ⟨hB1I, hN1⟩ := mem_filter.mp (mem_coe.mp hB1);obtain ⟨hB2I, hN2⟩ := mem_filter.mp (mem_coe.mp hB2);obtain ⟨l1, r1, h1eq, -, hlr1, hrN1, -, -⟩ := hIfam_lr B1 hB1I;obtain ⟨l2, r2, h2eq, -, hlr2, hrN2, -, -⟩ := hIfam_lr B2 hB2I;rw [h1eq, mem_Icc] at hN1;rw [h2eq, mem_Icc] at hN2;have hr1 : r1 = N := by omega
         have hr2 : r2 = N := by omega
         rw [h1eq, h2eq, Nat.card_Icc, Nat.card_Icc] at heq;have hl : l1 = l2 := by omega
         rw [h1eq, h2eq, hl, hr1, hr2]
     rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
   let pairOf : Finset ℕ -> Finset ℕ := fun B =>
     if hne : B.Nonempty then ({B.min' hne - 1, B.max' hne + 1} : Finset ℕ) else ∅
   let X0 := Ifam_int.image pairOf
   have hX0_props : X0.card = Ifam_int.card /\ X0 ⊆ U /\ ∀ e ∈ X0, ∃ x y, e = {x, y} /\ c < x /\ 40 * x <= N /\ 39 * N <= 40 * y /\ y <= N /\ Icc (x + 1) (y - 1) ∈ F /\ c ∉ Icc (x + 1) (y - 1) := by
     have hpair_eq : ∀ B ∈ Ifam_int, ∃ l r, B = Icc l r /\ pairOf B = {l - 1, r + 1} /\ c < l - 1 /\ 40 * (l - 1) <= N /\ 39 * N <= 40 * (r + 1) /\ r + 1 <= N := by
       intro B hB;obtain ⟨hBI, hc1not, hNnot⟩ := mem_filter.mp hB;obtain ⟨l, r, hBeq, hcl, hlr, hrN, hl40, hr39⟩ := hIfam_lr B hBI;have hBne : B.Nonempty := ⟨l, hBeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩⟩
       have hmin_eq : B.min' hBne = l := by
         apply le_antisymm
         . exact min'_le B l (hBeq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩)
         . have hm : B.min' hBne ∈ Icc l r := hBeq ▸ min'_mem B hBne
           exact (mem_Icc.mp hm).1
       have hmax_eq : B.max' hBne = r := by
         apply le_antisymm
         . have hm : B.max' hBne ∈ Icc l r := hBeq ▸ max'_mem B hBne
           exact (mem_Icc.mp hm).2
         . exact le_max' B r (hBeq.symm ▸ mem_Icc.mpr ⟨hlr, le_rfl⟩)
       have hpeq : pairOf B = {l - 1, r + 1} := by dsimp only [pairOf]; rw [dif_pos hBne, hmin_eq, hmax_eq]
       have hl_gt : c + 1 < l := by
         by_contra hle; push Not at hle;exact hc1not (hBeq.symm ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
       have hr_lt : r < N := by
         by_contra hge; push Not at hge;exact hNnot (hBeq.symm ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
       exact ⟨l, r, hBeq, hpeq, by omega, hl40, by omega, by omega⟩
     have hinj : Set.InjOn pairOf (Ifam_int : Set (Finset ℕ)) := by
       intro B1 hB1 B2 hB2 heq;obtain ⟨l1, r1, h1eq, hp1, hc1, hl1, hr1, hrN1⟩ := hpair_eq B1 (mem_coe.mp hB1);obtain ⟨l2, r2, h2eq, hp2, hc2, hl2, hr2, hrN2⟩ := hpair_eq B2 (mem_coe.mp hB2);rw [hp1, hp2] at heq;have h1m : l1 - 1 ∈ ({l2 - 1, r2 + 1} : Finset ℕ) := by rw [<- heq]; simp
       have h2m : r1 + 1 ∈ ({l2 - 1, r2 + 1} : Finset ℕ) := by rw [<- heq]; simp
       simp only [mem_insert, mem_singleton] at h1m h2m;have hl_eq : l1 = l2 := by omega
       have hr_eq : r1 = r2 := by omega
       rw [h1eq, h2eq, hl_eq, hr_eq]
     refine ⟨card_image_of_injOn hinj, ?_, ?_⟩
     . intro e he
       obtain ⟨B, hB, rfl⟩ := mem_image.mp he;obtain ⟨l, r, -, hpeq, hcl, hl40, hr39, hrN⟩ := hpair_eq B hB;rw [hpeq]
       refine mem_powersetCard.mpr ⟨fun z hz => ?_, card_pair (by omega)⟩
       simp only [mem_insert, mem_singleton] at hz;have hcI := mem_Icc.mp hc
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
       . exact Finset.mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
     . intro e he
       obtain ⟨B, hB, rfl⟩ := mem_image.mp he;obtain ⟨l, r, hBeq, hpeq, hcl, hl40, hr39, hrN⟩ := hpair_eq B hB;have hBF := (mem_filter.mp (mem_filter.mp (mem_filter.mp hB).1).1).1;have hcnotB := (mem_filter.mp (mem_filter.mp (mem_filter.mp hB).1).1).2.2;have hIcc_eq : Icc (l - 1 + 1) (r + 1 - 1) = B := by rw [hBeq]; congr 1; omega
       exact ⟨l - 1, r + 1, hpeq, hcl, hl40, hr39, hrN, hIcc_eq ▸ hBF, hIcc_eq ▸ hcnotB⟩
   have hH_pair : ∀ S : {S // S ∈ H}, ∃ e : Finset ℕ, e ∈ U \ (Forb ∪ X0) /\ ∃ x y, e = {x, y} /\ IsDeltaTriplet F S.1 c x y := by
     rintro ⟨S, hS⟩;have hSF := (mem_filter.mp hS).1;have hcS := (mem_filter.mp hS).2.2.1;have hnotAP := (mem_filter.mp hS).2.2.2
     obtain ⟨x, hxS, y, hyS, hxc, hyc, hxy, hnotX0, hnofill⟩ := near_kernel_pair_avoidance hN (mem_Icc.mp hc).1 hc40_val (hF.1 S hSF) hcS hnotAP (fun e he => by
           obtain ⟨a, b, heq, hca, ha40, hb39, hbN, hBF, hcnotB⟩ := hX0_props.2.2 e he
           exact ⟨a, b, heq, hca, ha40, hb39, hbN, wellInter_meet hF hSF hBF (fun h => hcnotB (h ▸ hcS))⟩)
     obtain ⟨heUF, hdt⟩ := hpair_to_U S hS x y hxS hyS hxc hyc hxy hnofill;obtain ⟨heU, heNotF⟩ := Finset.mem_sdiff.mp heUF
     exact ⟨{x, y}, Finset.mem_sdiff.mpr ⟨heU, fun h => by
       rcases mem_union.mp h with h1 | h2
       . exact heNotF h1
       . exact hnotX0 h2⟩, x, y, rfl, hdt⟩
   choose eH heH using hH_pair
   have hH_le : H.card <= (U \ (Forb ∪ X0)).card := by
     rw [<- card_attach]
     refine card_le_card_of_injOn eH (fun S _ => mem_coe.mpr (heH S).1) ?_
     intro S _ T _ heq;by_contra hne;have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
     obtain ⟨x, y, hSe, hdtS⟩ := (heH S).2;obtain ⟨a, b, hTe, hdtT⟩ := (heH T).2
     have hxy_sub : ({x, y} : Finset ℕ) ⊆ T.1 := by
       rw [<- hSe, heq, hTe];intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
     exact hdtS.2.2.2.2.2.2 T.1 (mem_filter.mp T.2).1 hST.symm ⟨hdtT.1, hxy_sub (by simp), hxy_sub (by simp)⟩
   have hFX_sub : Forb ∪ X0 ⊆ U := Finset.union_subset hForb_sub hX0_props.2.1;have hUFX : (U \ (Forb ∪ X0)).card + (Forb ∪ X0).card = U.card := card_sdiff_add_card_eq_card hFX_sub;have hFX_eq : (Forb ∪ X0).card = (Forb \ X0).card + X0.card := by rw [<- card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
   have hE_bd : (E.card : ℝ) <= ((Forb \ X0).card : ℝ) + 42 * (N : ℝ) := hE_forb_X0 X0 hN hc40_val (fun e he => by
       obtain ⟨a, b, h1, h2, h3, h4, h5, -, -⟩ := hX0_props.2.2 e he
       exact ⟨a, b, h1, h2, h3, h4, h5⟩)
   have hIfam_le : Ifam.card <= X0.card + 2 * N := by
     have h1 := le_trans (card_le_card hIfam_cov) (card_union_le _ _);have h2 := card_union_le Ifam_r Ifam_int;omega
   have hFcbar_le : Fcbar.card <= X0.card + 3 * N := by omega
   have hF_R : (F.card : ℝ) <= (F0.card : ℝ) + (Fcbar.card : ℝ) + (E.card : ℝ) + (H.card : ℝ) := by exact_mod_cast hF_card
   have hF0_R : (F0.card : ℝ) <= (N : ℝ) + 3 := by exact_mod_cast hF0_card
   have hFc_R : (Fcbar.card : ℝ) <= (X0.card : ℝ) + 3 * (N : ℝ) := by exact_mod_cast hFcbar_le
   have hH_R : (H.card : ℝ) + ((Forb \ X0).card : ℝ) + (X0.card : ℝ) <= (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) := by
     have : H.card + (Forb \ X0).card + X0.card <= (N - 1) * (N - 2) / 2 := by rw [<- hU_card, <- hUFX, hFX_eq]; omega
     exact_mod_cast this
   linarith
lemma near_kernel_linear_bound {N c : ℕ} (hN : 400 <= N) (hc : c ∈ Icc 1 N) {F : Finset (Finset ℕ)} (hF : IsWellInter N F) (hnear : ∀ B ∈ F, c ∉ B -> 39 * N <= 40 * B.card) : (F.card : ℝ) <= (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) + 46 * (N : ℝ) + 3 := by
 by_cases hI : ∃ B ∈ F, c ∉ B /\ ∃ l r, B = Icc l r
 . obtain ⟨B0, hB0F, hcnotB0, l0, r0, hB0eq⟩ := hI
   have hB0sz := hnear B0 hB0F hcnotB0;have hB0ne : B0.Nonempty := card_pos.mp (by omega);have hl0r0 : l0 <= r0 := by rw [hB0eq] at hB0ne; obtain ⟨w, hw⟩ := hB0ne; exact le_trans (mem_Icc.mp hw).1 (mem_Icc.mp hw).2
   have hl0_1 : 1 <= l0 := (mem_Icc.mp (hF.1 B0 hB0F (hB0eq.symm ▸ mem_Icc.mpr ⟨le_rfl, hl0r0⟩))).1;have hr0_N : r0 <= N := (mem_Icc.mp (hF.1 B0 hB0F (hB0eq.symm ▸ mem_Icc.mpr ⟨hl0r0, le_rfl⟩))).2;have hB0card : B0.card = r0 + 1 - l0 := by rw [hB0eq, Nat.card_Icc]
   have hside : c < l0 \/ r0 < c := by
     by_contra h; push Not at h;exact hcnotB0 (hB0eq.symm ▸ mem_Icc.mpr ⟨h.1, h.2⟩)
   rcases hside with hcl | hrc
   . exact near_kernel_linear_bound_left hN hc hF hnear (fun _ => by omega)
   ·
     obtain ⟨hFr, hcard_eq⟩ := reflectFamily_wellInter hF
     let c' := N + 1 - c
     have hcI := mem_Icc.mp hc;have hc'I : c' ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
     have hnear' : ∀ B' ∈ F.image (reflectSet N), c' ∉ B' -> 39 * N <= 40 * B'.card := by
       intro B' hB' hc'not;obtain ⟨B, hBF, rfl⟩ := mem_image.mp hB';have hcnotB : c ∉ B := fun hcB => hc'not (mem_image.mpr ⟨c, hcB, rfl⟩)
       have hcardB : (reflectSet N B).card = B.card := card_image_of_injOn (fun x hx y hy hxy => by
           have hxI := mem_Icc.mp (hF.1 B hBF (mem_coe.mp hx));have hyI := mem_Icc.mp (hF.1 B hBF (mem_coe.mp hy))
           omega)
       rw [hcardB]; exact hnear B hBF hcnotB
     have hbd := near_kernel_linear_bound_left hN hc'I hFr hnear' (fun _ => by omega);rwa [hcard_eq] at hbd
 . exact near_kernel_linear_bound_left hN hc hF hnear (fun h => absurd h hI)
lemma szabo_delta_extract {N c : ℕ} (hN : 1 <= N) (hc : c ∈ Icc 1 N) {F Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hSsub : Sfam ⊆ F) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) {P : Finset ℕ} (hPsub : P ⊆ Icc 1 N) (hcP : c ∉ P) (hmeetP : ∀ S ∈ Sfam, (S ∩ P).Nonempty) (score : ℕ × ℕ -> ℕ) : ∃ (H : Finset (Finset ℕ)) (pH xH : Finset ℕ -> ℕ), H ⊆ Sfam /\ (∀ S ∈ H, pH S ∈ S ∩ P /\ xH S ∈ S /\ IsDeltaTriplet F S c (pH S) (xH S) /\ ¬ (∀ w, min c (min (pH S) (xH S)) <= w -> w <= max c (max (pH S) (xH S)) -> w % Nat.gcd (distNat c (pH S)) (distNat c (xH S)) =
           c % Nat.gcd (distNat c (pH S)) (distNat c (xH S)) -> w ∈ S) /\
       ∀ p ∈ S ∩ P, ∀ x ∈ S, score (p, x) < score (pH S, xH S) -> ¬ IsDeltaTriplet Sfam S c p x) /\
     (((Sfam \ H).card : ℝ) <= 5 * (N : ℝ) * (2 + Real.log N) + 141 * (P.card : ℝ) * Real.sqrt N) := by
 classical
 obtain ⟨K, hKsub, hKdt, hSK_bd⟩ := szabo_lemma_3_1 hN hc (isWellInter_subset hF hSsub) hSfam hPsub hcP hmeetP
 have hpick : ∀ S : {S // S ∈ K}, ∃ q : ℕ × ℕ, q.1 ∈ S.1 ∩ P /\ q.2 ∈ S.1 /\ IsDeltaTriplet Sfam S.1 c q.1 q.2 /\ ∀ p ∈ S.1 ∩ P, ∀ x ∈ S.1, score (p, x) < score q -> ¬ IsDeltaTriplet Sfam S.1 c p x := by
   rintro ⟨S, hS⟩
   let Cands := ((S ∩ P) ×ˢ S).filter (fun q => IsDeltaTriplet Sfam S c q.1 q.2)
   have hne : Cands.Nonempty := by
     obtain ⟨p, hp, x, hx, hdt⟩ := hKdt S hS;exact ⟨(p, x), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hx⟩, hdt⟩⟩
   obtain ⟨q, hq, hqmin⟩ := exists_min_image Cands score hne;obtain ⟨hqP, hqdt⟩ := mem_filter.mp hq;obtain ⟨h1, h2⟩ := mem_product.mp hqP
   refine ⟨q, h1, h2, hqdt, fun p hp x hx hlt hdt => ?_⟩
   have := hqmin (p, x) (mem_filter.mpr ⟨mem_product.mpr ⟨hp, hx⟩, hdt⟩);omega
 choose qK hqK using hpick
 let pH : Finset ℕ -> ℕ := fun S => if h : S ∈ K then (qK ⟨S, h⟩).1 else 0
 let xH : Finset ℕ -> ℕ := fun S => if h : S ∈ K then (qK ⟨S, h⟩).2 else 0
 let fillPred : Finset ℕ -> Prop := fun S =>
   ∀ w, min c (min (pH S) (xH S)) <= w -> w <= max c (max (pH S) (xH S)) -> w % Nat.gcd (distNat c (pH S)) (distNat c (xH S)) = c % Nat.gcd (distNat c (pH S)) (distNat c (xH S)) -> w ∈ S
 let Kstar := K.filter fillPred
 let H := K.filter (fun S => ¬ fillPred S)
 have hHsub : H ⊆ Sfam := (filter_subset _ _).trans hKsub
 have hKstar_bd : (Kstar.card : ℝ) <= (N : ℝ) * (2 + Real.log N) := by
   refine szabo_lemma_3_2 hN hc (fun S hS => hF.1 S (hSsub (hKsub (mem_filter.mp hS).1))) pH xH ?_ ?_
   . intro S hS
     have hSK := (mem_filter.mp hS).1;have hdt := (hqK ⟨S, hSK⟩).2.2.1;have hp : pH S = (qK ⟨S, hSK⟩).1 := dif_pos hSK;have hx : xH S = (qK ⟨S, hSK⟩).2 := dif_pos hSK;rw [hp, hx]
     refine ⟨hdt.1, hdt.2.1, hdt.2.2.1, hdt.2.2.2.1, hdt.2.2.2.2.1, hdt.2.2.2.2.2.1, fun T hT hTS => ?_⟩
     exact hdt.2.2.2.2.2.2 T (hKsub (mem_filter.mp hT).1) hTS
   . intro S hS; exact (mem_filter.mp hS).2
 refine ⟨H, pH, xH, hHsub, ?_, ?_⟩
 . intro S hS
   obtain ⟨hSK, hnofill⟩ := mem_filter.mp hS;have hp : pH S = (qK ⟨S, hSK⟩).1 := dif_pos hSK;have hx : xH S = (qK ⟨S, hSK⟩).2 := dif_pos hSK;obtain ⟨h1, h2, hdtS, hmin⟩ := hqK ⟨S, hSK⟩
   have hdtF : IsDeltaTriplet F S c (pH S) (xH S) := by
     by_contra hnot;have hnu := nu_triplet_fill hF (hSsub (hKsub hSK)) hdtS.1 (hp ▸ hdtS.2.1) (hx ▸ hdtS.2.2.1) (hp ▸ hdtS.2.2.2.1) (hx ▸ hdtS.2.2.2.2.1) (hp ▸ hx ▸ hdtS.2.2.2.2.2.1) hnot;exact hnofill hnu.2.2.2
   refine ⟨hp ▸ h1, hx ▸ h2, hdtF, hnofill, fun p hp' x hx' hlt => hmin p hp' x hx' ?_⟩
   have hqeq : (pH S, xH S) = qK ⟨S, hSK⟩ := Prod.ext hp hx;rwa [<- hqeq]
 . have hcov : Sfam \ H ⊆ (Sfam \ K) ∪ Kstar := by
     intro S hS;obtain ⟨hSF, hnotH⟩ := Finset.mem_sdiff.mp hS
     by_cases hSK : S ∈ K
     . refine mem_union_right _ (mem_filter.mpr ⟨hSK, ?_⟩)
       by_contra hnf; exact hnotH (mem_filter.mpr ⟨hSK, hnf⟩)
     . exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hSF, hSK⟩)
   have hcard := le_trans (card_le_card hcov) (card_union_le _ _);have hcardR : ((Sfam \ H).card : ℝ) <= ((Sfam \ K).card : ℝ) + (Kstar.card : ℝ) := by exact_mod_cast hcard
   have hN0 : (0 : ℝ) <= (N : ℝ) := Nat.cast_nonneg N;linarith
lemma szabo_cor_3_3 {_N c d a1 a2 b1 b2 : ℕ} (hd1 : 1 <= d) {E H : Finset (Finset ℕ)} (hE : ∀ S ∈ E, c ∈ S /\ (∀ x ∈ S, x % d = c % d) /\ (∀ x ∈ S, ∀ y ∈ S, ∀ z, min x y <= z -> z <= max x y -> z % d = c % d -> z ∈ S) /\ (∃ hne : S.Nonempty, S.min' hne ∈ Icc a1 a2 /\ S.max' hne ∈ Icc b1 b2)) (pH xH : Finset ℕ -> ℕ) (hH : ∀ S ∈ H, xH S ∈ Icc a1 a2 /\ pH S ∈ Icc b1 b2 /\ xH S % d = c % d /\ pH S % d = c % d /\ (∀ T ∈ E, ¬ (xH S ∈ T /\ pH S ∈ T)) /\ (∀ T ∈ H, T ≠ S -> ¬ (xH S ∈ T /\ pH S ∈ T)) /\ xH S ∈ S /\ pH S ∈ S) : (E.card : ℝ) + (H.card : ℝ) <=
     (((Icc a1 a2).card : ℝ) / (d : ℝ) + 1) * (((Icc b1 b2).card : ℝ) / (d : ℝ) + 1) := by
 classical
 let A := (Icc a1 a2).filter (fun x => x % d = c % d)
 let B := (Icc b1 b2).filter (fun x => x % d = c % d)
 let fE : Finset ℕ -> ℕ × ℕ := fun S => if h : S.Nonempty then (S.min' h, S.max' h) else (0, 0)
 let fH : Finset ℕ -> ℕ × ℕ := fun S => (xH S, pH S)
 let ImE := E.image fE
 let ImH := H.image fH
 have hImE_sub : ImE ⊆ A ×ˢ B := by
   intro q hq;obtain ⟨S, hSE, rfl⟩ := mem_image.mp hq;obtain ⟨hcS, hmod, -, hne, hmin, hmax⟩ := hE S hSE;dsimp only [fE]; rw [dif_pos hne];exact mem_product.mpr ⟨mem_filter.mpr ⟨hmin, hmod _ (min'_mem S hne)⟩, mem_filter.mpr ⟨hmax, hmod _ (max'_mem S hne)⟩⟩
 have hImH_sub : ImH ⊆ A ×ˢ B := by
   intro q hq;obtain ⟨S, hSH, rfl⟩ := mem_image.mp hq;obtain ⟨hxI, hpI, hxm, hpm, -⟩ := hH S hSH;exact mem_product.mpr ⟨mem_filter.mpr ⟨hxI, hxm⟩, mem_filter.mpr ⟨hpI, hpm⟩⟩
 have hdisj : Disjoint ImE ImH := by
   rw [Finset.disjoint_left]; intro q h1 h2;obtain ⟨E0, hE0, rfl⟩ := mem_image.mp h1;obtain ⟨S, hSH, heq⟩ := mem_image.mp h2;obtain ⟨-, -, -, hne, -, -⟩ := hE E0 hE0;dsimp only [fE, fH] at heq; rw [dif_pos hne] at heq;have hx_eq : xH S = E0.min' hne := congrArg Prod.fst heq;have hp_eq : pH S = E0.max' hne := congrArg Prod.snd heq;exact (hH S hSH).2.2.2.2.1 E0 hE0 ⟨hx_eq ▸ min'_mem E0 hne, hp_eq ▸ max'_mem E0 hne⟩
 have hE_inj : Set.InjOn fE (E : Set (Finset ℕ)) := by
   intro S1 hS1 S2 hS2 heq;have h1 := hE S1 (mem_coe.mp hS1);have h2 := hE S2 (mem_coe.mp hS2);obtain ⟨hne1, -, -⟩ := h1.2.2.2;obtain ⟨hne2, -, -⟩ := h2.2.2.2;dsimp only [fE] at heq; rw [dif_pos hne1, dif_pos hne2] at heq;have hmin_eq : S1.min' hne1 = S2.min' hne2 := congrArg Prod.fst heq;have hmax_eq : S1.max' hne1 = S2.max' hne2 := congrArg Prod.snd heq
   ext x; constructor <;> intro hx
   . have hlo := min'_le S1 x hx; have hhi := le_max' S1 x hx
     rw [hmin_eq] at hlo; rw [hmax_eq] at hhi;exact h2.2.2.1 _ (min'_mem S2 hne2) _ (max'_mem S2 hne2) x (by omega) (by omega) (h1.2.1 x hx)
   . have hlo := min'_le S2 x hx; have hhi := le_max' S2 x hx
     rw [<- hmin_eq] at hlo; rw [<- hmax_eq] at hhi;exact h1.2.2.1 _ (min'_mem S1 hne1) _ (max'_mem S1 hne1) x (by omega) (by omega) (h2.2.1 x hx)
 have hH_inj : Set.InjOn fH (H : Set (Finset ℕ)) := by
   intro S1 hS1 S2 hS2 heq;by_contra hne;have h1 := hH S1 (mem_coe.mp hS1);have h2 := hH S2 (mem_coe.mp hS2);have hx_eq : xH S1 = xH S2 := congrArg Prod.fst heq;have hp_eq : pH S1 = pH S2 := congrArg Prod.snd heq;exact h1.2.2.2.2.2.1 S2 (mem_coe.mp hS2) (Ne.symm hne) ⟨hx_eq ▸ h2.2.2.2.2.2.2.1, hp_eq ▸ h2.2.2.2.2.2.2.2⟩
 have htot : E.card + H.card <= A.card * B.card := by
   have h1 := card_le_card (Finset.union_subset hImE_sub hImH_sub);rw [card_union_of_disjoint hdisj, card_image_of_injOn hE_inj, card_image_of_injOn hH_inj, card_product] at h1;exact h1
 have hcls : ∀ u v : ℕ, (((Icc u v).filter (fun x => x % d = c % d)).card : ℝ) <= ((Icc u v).card : ℝ) / (d : ℝ) + 1 := by
   intro u v
   by_cases huv : v < u
   . have hE : Icc u v = ∅ := Finset.Icc_eq_empty (by omega)
     rw [hE]; simp
   . push Not at huv
     have hle : ((Icc u v).filter (fun x => x % d = c % d)).card <= (v - u) / d + 1 := by
       rw [<- card_range ((v - u) / d + 1)]
       refine card_le_card_of_injOn (fun x => (x - u) / d) ?_ ?_
       . intro x hx
         have hxI := mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1;exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
       . intro x1 hx1 x2 hx2 heq; dsimp only at heq
         have h1 := mem_filter.mp (mem_coe.mp hx1);have h2 := mem_filter.mp (mem_coe.mp hx2);have hx1I := mem_Icc.mp h1.1; have hx2I := mem_Icc.mp h2.1;have hmod12 : x1 % d = x2 % d := h1.2.trans h2.2.symm;have h1q := Nat.div_add_mod (x1 - u) d;have h2q := Nat.div_add_mod (x2 - u) d
         have hmr : (x1 - u) % d = (x2 - u) % d := by
           rcases le_total x1 x2 with hle | hle
           . have hdvd : d ∣ x2 - x1 := (Nat.modEq_iff_dvd' hle).mp hmod12
             have hsub : x2 - u = (x1 - u) + (x2 - x1) := by omega
             obtain ⟨t, ht⟩ := hdvd; rw [hsub, ht, Nat.add_mul_mod_self_left]
           . have hdvd : d ∣ x1 - x2 := (Nat.modEq_iff_dvd' hle).mp hmod12.symm
             have hsub : x1 - u = (x2 - u) + (x1 - x2) := by omega
             obtain ⟨t, ht⟩ := hdvd; rw [hsub, ht, Nat.add_mul_mod_self_left]
         rw [heq] at h1q; omega
     have hleR : (((Icc u v).filter (fun x => x % d = c % d)).card : ℝ) <= (((v - u) / d : ℕ) : ℝ) + 1 := by exact_mod_cast hle
     have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
     have hdiv : (((v - u) / d : ℕ) : ℝ) <= ((Icc u v).card : ℝ) / (d : ℝ) := by
       rw [le_div_iff₀ hdpos, Nat.card_Icc];exact_mod_cast le_trans (Nat.div_mul_le_self (v - u) d) (by omega)
     linarith
 have htotR : (E.card : ℝ) + (H.card : ℝ) <= (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast htot
 refine le_trans htotR (mul_le_mul (hcls a1 a2) (hcls b1 b2) (Nat.cast_nonneg _) (by positivity))
lemma card_AP_step_ge_two {N : ℕ} (hN : 2 <= N) {F FAP : Finset (Finset ℕ)} (hF : IsWellInter N F) (hFAP_sub : FAP ⊆ F) (hFAP : ∀ S ∈ FAP, 3 <= S.card /\ APSet S /\ ¬ (∃ l r, S = Icc l r)) : (FAP.card : ℝ) <= (25 / 144 : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * (1 + Real.log N) + (N : ℝ) := by
 classical
 have hstep_ex : ∀ S : {S // S ∈ FAP}, ∃ d, 2 <= d /\ d <= N /\ (∀ x ∈ S.1, ∀ y ∈ S.1, x % d = y % d /\ (∀ z, min x y <= z -> z <= max x y -> z % d = x % d -> z ∈ S.1)) := by
   rintro ⟨S, hS⟩;obtain ⟨hS3, hAP, hnotI⟩ := hFAP S hS;obtain ⟨d, hd1, hab, -, hmem, hcard_eq⟩ := apSet_canonical hAP (by omega)
   set a := S.min' (card_pos.mp (by omega))
   set b := S.max' (card_pos.mp (by omega))
   have hd2 : 2 <= d := by
     by_contra hlt; have hd_eq : d = 1 := by omega
     apply hnotI; refine ⟨a, b, ?_⟩
     ext x; rw [hmem x, mem_Icc, hd_eq]; simp only [Nat.mod_one, and_true]
   have ha1 : 1 <= a := (mem_Icc.mp (hF.1 S (hFAP_sub hS) (min'_mem _ _))).1;have hbN : b <= N := (mem_Icc.mp (hF.1 S (hFAP_sub hS) (max'_mem _ _))).2;have hdN : d <= N := by have : 1 * d <= (S.card - 1) * d := Nat.mul_le_mul_right d (by omega); omega
   refine ⟨d, hd2, hdN, fun x hx y hy => ?_⟩
   have hxm := (hmem x).mp hx; have hym := (hmem y).mp hy;exact ⟨hxm.2.2.trans hym.2.2.symm, fun z hz1 hz2 hzm => (hmem z).mpr ⟨by omega, by omega, hzm.trans hxm.2.2⟩⟩
 choose step hstep using hstep_ex
 let Bd : ℕ -> Finset (Finset ℕ) := fun d => (FAP.attach.filter (fun S => step S = d)).image Subtype.val
 have hcov : FAP ⊆ (Icc 2 N).biUnion Bd := by
   intro S hS;exact mem_biUnion.mpr ⟨step ⟨S, hS⟩, mem_Icc.mpr ⟨(hstep ⟨S, hS⟩).1, (hstep ⟨S, hS⟩).2.1⟩, mem_image.mpr ⟨⟨S, hS⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
 have hle : (FAP.card : ℝ) <= ∑ d ∈ Icc 2 N, ((Bd d).card : ℝ) := by exact_mod_cast le_trans (card_le_card hcov) card_biUnion_le
 have hterm : ∀ d ∈ Icc 2 N, ((Bd d).card : ℝ) <= ((N : ℝ) / (2 * (d : ℝ)) + 1) ^ 2 := by
   intro d hd;have hd1 : 1 <= d := by have := (mem_Icc.mp hd).1; omega
   refine card_AP_fixed_step hd1 (isWellInter_subset hF (fun S hS => by
     obtain ⟨S', -, rfl⟩ := mem_image.mp hS; exact hFAP_sub S'.2)) (fun S hS => ?_)
   obtain ⟨S', hS'f, rfl⟩ := mem_image.mp hS;have hsd := (mem_filter.mp hS'f).2;have hsp := (hstep S').2.2; rw [hsd] at hsp;exact ⟨by have := (hFAP S'.1 S'.2).1; omega, (hFAP S'.1 S'.2).2.1, hsp⟩
 refine le_trans hle (le_trans (sum_le_sum hterm) ?_)
 have hexp : ∑ d ∈ Icc 2 N, ((N : ℝ) / (2 * (d : ℝ)) + 1) ^ 2 = ((N : ℝ) ^ 2 / 4) * (∑ d ∈ Icc 2 N, 1 / (d : ℝ) ^ 2) + (N : ℝ) * (∑ d ∈ Icc 2 N, 1 / (d : ℝ)) + (∑ _d ∈ Icc 2 N, (1 : ℝ)) := by
   rw [mul_sum, mul_sum, <- sum_add_distrib, <- sum_add_distrib];apply sum_congr rfl; intro d _; ring
 rw [hexp];have h1 : ∑ d ∈ Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 <= 25 / 36 := sum_inv_sq_from_two N;have h2 : ∑ d ∈ Icc 2 N, (1 : ℝ) / (d : ℝ) <= 1 + Real.log N := le_trans (sum_le_sum_of_subset_of_nonneg (fun d hd => mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega, (mem_Icc.mp hd).2⟩) (fun _ _ _ => by positivity)) (harmonic_le_one_add_log N (by omega));have h3 : ∑ _d ∈ Icc 2 N, (1 : ℝ) <= (N : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 2 <= N)
 have hN2 : 0 <= (N : ℝ) ^ 2 / 4 := by positivity
 have hN0 : 0 <= (N : ℝ) := Nat.cast_nonneg N;nlinarith
lemma missing_pair_surplus_bound {N c : ℕ} (hN : 1000 <= N) (hc : c ∈ Icc 1 N) {F E Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hE_sub : E ⊆ F) (hS_sub : Sfam ⊆ F) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) {B0 : Finset ℕ} (hB0 : B0 ∈ F) (hcB0 : c ∉ B0) (hB0_sz : 40 * B0.card < 39 * N) : (E.card : ℝ) + (Sfam.card : ℝ) <= (N : ℝ) ^ 2 / 2 - (N : ℝ) ^ 2 / 400000 + 141 * (N : ℝ) * Real.sqrt N + 60 * (N : ℝ) * (2 + Real.log N) := by
 classical
 let U := ((Icc 1 N).erase c).powersetCard 2
 have hU_le : (U.card : ℝ) <= (N : ℝ) ^ 2 / 2 := by
   have h1 : U.card = (N - 1) * (N - 2) / 2 := by
     dsimp only [U];rw [card_powersetCard, card_erase_of_mem hc, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right];have : N - 1 - 1 = N - 2 := by omega
     rw [this]
   have h2 : 2 * U.card <= N * N := by rw [h1]; exact le_trans (Nat.mul_div_le _ 2) (Nat.mul_le_mul (Nat.sub_le N 1) (Nat.sub_le N 2))
   have h2R : 2 * (U.card : ℝ) <= (N : ℝ) * (N : ℝ) := by exact_mod_cast h2
   linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
 let M0 := ((Icc 1 N).erase c) \ B0
 let U0 := M0.powersetCard 2
 have hU0_sub : U0 ⊆ U := powersetCard_mono Finset.sdiff_subset
 have hU0_lb : (N : ℝ) ^ 2 / 4000 <= (U0.card : ℝ) := by
   have hM0_card : N <= 40 * M0.card + 80 := by
     have h1 : ((Icc 1 N).erase c).card <= M0.card + B0.card := by
       have := card_le_card (show (Icc 1 N).erase c ⊆ M0 ∪ B0 from
         fun x hx => by by_cases h : x ∈ B0; · exact mem_union_right _ h
                        . exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
       exact le_trans this (card_union_le _ _)
     rw [card_erase_of_mem hc, Nat.card_Icc, Nat.add_sub_cancel] at h1;omega
   have hU0_eq : U0.card = M0.card * (M0.card - 1) / 2 := by dsimp only [U0]; rw [card_powersetCard, Nat.choose_two_right]
   have hM0_ge20 : 20 <= M0.card := by omega
   have hdiv2 : 2 ∣ M0.card * (M0.card - 1) := by
     rcases Nat.even_or_odd M0.card with ⟨k, hk⟩ | ⟨k, hk⟩
     . exact ⟨k * (M0.card - 1), by rw [hk]; ring⟩
     . refine ⟨M0.card * k, ?_⟩
       have h1 : M0.card - 1 = 2 * k := by omega
       rw [h1]; ring
   have hU0_2 : 2 * U0.card = M0.card * (M0.card - 1) := by rw [hU0_eq, Nat.mul_div_cancel' hdiv2]
   have hU0_2R : 2 * (U0.card : ℝ) = (M0.card : ℝ) * ((M0.card : ℝ) - 1) := by
     have h2 : ((2 * U0.card : ℕ) : ℝ) = ((M0.card * (M0.card - 1) : ℕ) : ℝ) := by exact_mod_cast hU0_2
     rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 <= M0.card)] at h2; push_cast at h2; exact h2
   have hM0R : (N : ℝ) <= 40 * (M0.card : ℝ) + 80 := by exact_mod_cast hM0_card
   have hNR : (1000 : ℝ) <= (N : ℝ) := by exact_mod_cast hN
   nlinarith
 obtain ⟨H, pH, xH, hHsub, hHdt, hSH_bd⟩ := szabo_delta_extract (by omega) hc hF hS_sub hSfam (hF.1 B0 hB0) hcB0 (fun S hS => wellInter_meet hF (hS_sub hS) hB0 (fun h => hcB0 (h ▸ (hSfam S hS).1))) (fun _ => 0);obtain ⟨Forb, hForb_sub, hForb_inE, hE_99, -, -⟩ := ap_forb_surplus (by omega) hc hF hE_sub hE
 have hH_le : H.card <= (U \ (Forb ∪ U0)).card := by
   refine card_le_card_of_injOn (fun S => ({pH S, xH S} : Finset ℕ)) ?_ ?_
   . intro S hS
     have hSH := mem_coe.mp hS;obtain ⟨hpP, hxS, hdt, -, -⟩ := hHdt S hSH;have hSF := hS_sub (hHsub hSH)
     have hmemU : ({pH S, xH S} : Finset ℕ) ∈ U := mem_powersetCard.mpr ⟨fun z hz => by
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨hdt.2.2.2.1.symm, hF.1 S hSF hdt.2.1⟩
       . exact Finset.mem_erase.mpr ⟨hdt.2.2.2.2.1.symm, hF.1 S hSF hdt.2.2.1⟩,
       card_pair hdt.2.2.2.2.2.1⟩
     refine mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmemU, fun hmem => ?_⟩)
     rcases mem_union.mp hmem with hF0 | hU0m
     . obtain ⟨E0, hE0, heE0, -⟩ := hForb_inE _ hF0
       have hE0ne : E0 ≠ S := fun h => (hSfam S (hHsub hSH)).2 (h ▸ (hE E0 hE0).2.2)
       exact hdt.2.2.2.2.2.2 E0 (hE_sub hE0) hE0ne ⟨(hE E0 hE0).2.1, heE0 (by simp), heE0 (by simp)⟩
     . have hpM0 : pH S ∈ M0 := (mem_powersetCard.mp hU0m).1 (Finset.mem_insert_self _ _)
       exact (Finset.mem_sdiff.mp hpM0).2 (mem_of_mem_inter_right hpP)
   . intro S hS T hT heq; dsimp only at heq
     by_contra hne;have hdtS := (hHdt S (mem_coe.mp hS)).2.2.1;have hdtT := (hHdt T (mem_coe.mp hT)).2.2.1
     have hsub : ({pH S, xH S} : Finset ℕ) ⊆ T := by
       rw [heq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
     exact hdtS.2.2.2.2.2.2 T (hS_sub (hHsub (mem_coe.mp hT))) (Ne.symm hne) ⟨hdtT.1, hsub (by simp), hsub (by simp)⟩
 have hUFU : (U \ (Forb ∪ U0)).card + (Forb \ U0).card + U0.card = U.card := by
   have h1 : (U \ (Forb ∪ U0)).card + (Forb ∪ U0).card = U.card := card_sdiff_add_card_eq_card (Finset.union_subset hForb_sub hU0_sub);have h2 : (Forb ∪ U0).card = (Forb \ U0).card + U0.card := by rw [<- card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
   omega
 have hForb_split : Forb.card <= (Forb \ U0).card + U0.card := by
   have h1 := card_sdiff_add_card_inter Forb U0;have h2 : (Forb ∩ U0).card <= U0.card := card_le_card Finset.inter_subset_right;omega
 have hH_R : (H.card : ℝ) + ((Forb \ U0).card : ℝ) + (U0.card : ℝ) <= (U.card : ℝ) := by exact_mod_cast (by omega : H.card + (Forb \ U0).card + U0.card <= U.card)
 have hForb_R : (Forb.card : ℝ) <= ((Forb \ U0).card : ℝ) + (U0.card : ℝ) := by exact_mod_cast hForb_split
 have hS_split : (Sfam.card : ℝ) = (H.card : ℝ) + ((Sfam \ H).card : ℝ) := by exact_mod_cast (by rw [add_comm]; exact (card_sdiff_add_card_eq_card hHsub).symm)
 have hB0_leN : (B0.card : ℝ) <= (N : ℝ) := by
   have := card_le_card (hF.1 B0 hB0); rw [Nat.card_Icc, Nat.add_sub_cancel] at this;exact_mod_cast this
 have hsq_nn : 0 <= Real.sqrt (N : ℝ) := Real.sqrt_nonneg _;have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N));nlinarith
lemma even_pair_parity_surplus_bound {N c : ℕ} (hN : 1000 <= N) (hc : c ∈ Icc 1 N) {F P E Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hP_sub : P ⊆ F) (hE_sub : E ⊆ F) (hS_sub : Sfam ⊆ F) (hP_ne : P.Nonempty) (hP : ∀ S ∈ P, 3 <= S.card /\ c ∉ S /\ APSet S /\ (∀ x ∈ S, ∀ y ∈ S, x % 2 = y % 2 /\ (∀ z, min x y <= z -> z <= max x y -> z % 2 = x % 2 -> z ∈ S)) /\ (∃ hne : S.Nonempty, S.min' hne < c /\ c < S.max' hne)) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) : (P.card : ℝ) + (E.card : ℝ) + (Sfam.card : ℝ) <=
     (7 / 16 : ℝ) * (N : ℝ) ^ 2 + 141 * (N : ℝ) * Real.sqrt N + 50 * (N : ℝ) * (2 + Real.log N) + 10 := by
 classical
 obtain ⟨P0, hP0⟩ := hP_ne
 have hP0_par : ∀ p ∈ P0, p % 2 ≠ c % 2 := by
   intro p hp hmod;obtain ⟨-, hcnot, -, hstep2, hne0, hmin_lt, hc_lt_max⟩ := hP P0 hP0;apply hcnot;have hmin_mem := min'_mem P0 hne0;have hmax_mem := max'_mem P0 hne0;have hpm := (hstep2 p hp _ hmin_mem).1;exact (hstep2 _ hmin_mem _ hmax_mem).2 c (by omega) (by omega) (hmod.symm.trans hpm)
 have hP_card : (P.card : ℝ) <= (N : ℝ) ^ 2 / 16 + (N : ℝ) + 1 := by
   have h1 := card_AP_step_endpoints (N := N) (d := 2) (by norm_num) (isWellInter_subset hF hP_sub) (fun S hS => ⟨by have := (hP S hS).1; omega, (hP S hS).2.2.1, (hP S hS).2.2.2.1⟩) (a1 := 1) (a2 := c) (b1 := c) (b2 := N) (fun S hS => by
       obtain ⟨-, -, -, -, hne, h1, h2⟩ := hP S hS;have hmin1 := (mem_Icc.mp (hF.1 S (hP_sub hS) (min'_mem S hne))).1;have hmaxN := (mem_Icc.mp (hF.1 S (hP_sub hS) (max'_mem S hne))).2
       exact ⟨hne, mem_Icc.mpr ⟨hmin1, by omega⟩, mem_Icc.mpr ⟨by omega, hmaxN⟩⟩)
   have hcI := mem_Icc.mp hc;have hc_eq : (c + 1 - 1 : ℕ) = c := by omega
   have hNc_eq : (N + 1 - c : ℕ) = N + 1 - c := rfl;rw [hc_eq] at h1
   have hcast : ((N + 1 - c : ℕ) : ℝ) = (N : ℝ) + 1 - (c : ℝ) := by
     have : c <= N + 1 := by omega
     rw [Nat.cast_sub this]; push_cast; ring
   rw [hcast] at h1;have hsq : 0 <= ((c : ℝ) - ((N : ℝ) + 1) / 2) ^ 2 := sq_nonneg _;have hNR : (1000 : ℝ) <= (N : ℝ) := by exact_mod_cast hN
   nlinarith
 obtain ⟨H, pH, xH, hHsub, hHdt, hSH_bd⟩ := szabo_delta_extract (by omega) hc hF hS_sub hSfam (hF.1 P0 (hP_sub hP0)) (hP P0 hP0).2.1 (fun S hS => wellInter_meet hF (hS_sub hS) (hP_sub hP0) (fun h => (hP P0 hP0).2.1 (h ▸ (hSfam S hS).1))) (fun _ => 0);obtain ⟨Forb, hForb_sub, hForb_inE, -, hE_forb, -⟩ := ap_forb_surplus (by omega) hc hF hE_sub hE
 let U := ((Icc 1 N).erase c).powersetCard 2
 let EvenPts := ((Icc 1 N).erase c).filter (fun x => x % 2 = c % 2)
 let Ueven := EvenPts.powersetCard 2
 have hUeven_sub : Ueven ⊆ U := powersetCard_mono (filter_subset _ _)
 have hForb_disj_even : Disjoint Forb Ueven := by
   rw [Finset.disjoint_left]; intro e heF heE;obtain ⟨E0, hE0, heE0, hpar⟩ := hForb_inE e heF;have hcard2 := (mem_powersetCard.mp heE).2;obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard2;have hxE := (mem_filter.mp ((mem_powersetCard.mp heE).1 (Finset.mem_insert_self x {y}))).2;have hyE := (mem_filter.mp ((mem_powersetCard.mp heE).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
   rcases hpar x (by simp) y (by simp) hxy with hall_even | hnot_even
   ·
     have hE0ne : E0 ≠ P0 := fun h => (hP P0 hP0).2.1 (h ▸ (hE E0 hE0).2.1)
     obtain ⟨w, hw⟩ := wellInter_meet hF (hE_sub hE0) (hP_sub hP0) hE0ne;exact hP0_par w (mem_of_mem_inter_right hw) (hall_even w (mem_of_mem_inter_left hw))
   . rcases hnot_even with h | h; exact h hxE; exact h hyE
 have hH_le : H.card <= (U \ (Forb ∪ Ueven)).card := by
   refine card_le_card_of_injOn (fun S => ({pH S, xH S} : Finset ℕ)) ?_ ?_
   . intro S hS
     have hSH := mem_coe.mp hS;obtain ⟨hpP, -, hdt, -, -⟩ := hHdt S hSH;have hSF := hS_sub (hHsub hSH)
     have hmemU : ({pH S, xH S} : Finset ℕ) ∈ U := mem_powersetCard.mpr ⟨fun z hz => by
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl
       . exact Finset.mem_erase.mpr ⟨hdt.2.2.2.1.symm, hF.1 S hSF hdt.2.1⟩
       . exact Finset.mem_erase.mpr ⟨hdt.2.2.2.2.1.symm, hF.1 S hSF hdt.2.2.1⟩,
       card_pair hdt.2.2.2.2.2.1⟩
     refine mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmemU, fun hmem => ?_⟩)
     rcases mem_union.mp hmem with hF0 | hEv
     . obtain ⟨E0, hE0, heE0, -⟩ := hForb_inE _ hF0
       have hE0ne : E0 ≠ S := fun h => (hSfam S (hHsub hSH)).2 (h ▸ (hE E0 hE0).2.2)
       exact hdt.2.2.2.2.2.2 E0 (hE_sub hE0) hE0ne ⟨(hE E0 hE0).2.1, heE0 (by simp), heE0 (by simp)⟩
     . have hpEv := (mem_filter.mp ((mem_powersetCard.mp hEv).1 (Finset.mem_insert_self _ _))).2
       exact hP0_par (pH S) (mem_of_mem_inter_right hpP) hpEv
   . intro S hS T hT heq; dsimp only at heq
     by_contra hne;have hdtS := (hHdt S (mem_coe.mp hS)).2.2.1;have hdtT := (hHdt T (mem_coe.mp hT)).2.2.1
     have hsub : ({pH S, xH S} : Finset ℕ) ⊆ T := by
       rw [heq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
     exact hdtS.2.2.2.2.2.2 T (hS_sub (hHsub (mem_coe.mp hT))) (Ne.symm hne) ⟨hdtT.1, hsub (by simp), hsub (by simp)⟩
 have hUeven_lb : (N : ℝ) ^ 2 / 8 - 2 * (N : ℝ) <= (Ueven.card : ℝ) := by
   have hEv_lb : N <= 2 * EvenPts.card + 4 := by
     have hsub : (range ((N - 1) / 2)).image (fun k => 2 * k + 1 + (1 - c % 2)) ⊆ (Icc 1 N).filter (fun x => x % 2 = c % 2) := by
       intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx;have hklt := mem_range.mp hk;exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
     have hinj : Function.Injective (fun k => 2 * k + 1 + (1 - c % 2)) := fun a b h => by dsimp only at h; omega
     have hc1 := card_le_card hsub;rw [card_image_of_injective _ hinj, card_range] at hc1
     have hc2 : ((Icc 1 N).filter (fun x => x % 2 = c % 2)).card <= EvenPts.card + 1 := by
       have hsub2 : (Icc 1 N).filter (fun x => x % 2 = c % 2) ⊆ insert c EvenPts := by
         intro x hx; by_cases hxc : x = c
         . subst hxc; exact Finset.mem_insert_self _ _
         . exact Finset.mem_insert_of_mem (mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxc, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩)
       exact le_trans (card_le_card hsub2) (card_insert_le _ _)
     omega
   have hUev_eq : Ueven.card = EvenPts.card * (EvenPts.card - 1) / 2 := by dsimp only [Ueven]; rw [card_powersetCard, Nat.choose_two_right]
   have hdiv2 : 2 ∣ EvenPts.card * (EvenPts.card - 1) := by
     rcases Nat.even_or_odd EvenPts.card with ⟨k, hk⟩ | ⟨k, hk⟩
     . exact ⟨k * (EvenPts.card - 1), by rw [hk]; ring⟩
     . refine ⟨EvenPts.card * k, ?_⟩
       have h1 : EvenPts.card - 1 = 2 * k := by omega
       rw [h1]; ring
   have h2R : 2 * (Ueven.card : ℝ) = (EvenPts.card : ℝ) * ((EvenPts.card : ℝ) - 1) := by
     have h1 : 2 * Ueven.card = EvenPts.card * (EvenPts.card - 1) := by rw [hUev_eq, Nat.mul_div_cancel' hdiv2]
     have h2 : ((2 * Ueven.card : ℕ) : ℝ) = ((EvenPts.card * (EvenPts.card - 1) : ℕ) : ℝ) := by exact_mod_cast h1
     rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 <= EvenPts.card)] at h2; push_cast at h2; exact h2
   have hEvR : (N : ℝ) <= 2 * (EvenPts.card : ℝ) + 4 := by exact_mod_cast hEv_lb
   have hNR : (1000 : ℝ) <= (N : ℝ) := by exact_mod_cast hN
   nlinarith
 have hU_le : (U.card : ℝ) <= (N : ℝ) ^ 2 / 2 := by
   have h1 : U.card = (N - 1) * (N - 2) / 2 := by
     dsimp only [U];rw [card_powersetCard, card_erase_of_mem hc, Nat.card_Icc, Nat.add_sub_cancel, Nat.choose_two_right];have : N - 1 - 1 = N - 2 := by omega
     rw [this]
   have h2 : 2 * U.card <= N * N := by rw [h1]; exact le_trans (Nat.mul_div_le _ 2) (Nat.mul_le_mul (Nat.sub_le N 1) (Nat.sub_le N 2))
   have h2R : 2 * (U.card : ℝ) <= (N : ℝ) * (N : ℝ) := by exact_mod_cast h2
   linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
 have hsum_nat : H.card + Forb.card + Ueven.card <= U.card := by
   have h1 : (U \ (Forb ∪ Ueven)).card + (Forb ∪ Ueven).card = U.card := card_sdiff_add_card_eq_card (Finset.union_subset hForb_sub hUeven_sub);rw [card_union_of_disjoint hForb_disj_even] at h1; omega
 have hsumR : (H.card : ℝ) + (Forb.card : ℝ) + (Ueven.card : ℝ) <= (U.card : ℝ) := by exact_mod_cast hsum_nat
 have hS_split : (Sfam.card : ℝ) = (H.card : ℝ) + ((Sfam \ H).card : ℝ) := by exact_mod_cast (by rw [add_comm]; exact (card_sdiff_add_card_eq_card hHsub).symm)
 have hP0_leN : (P0.card : ℝ) <= (N : ℝ) := by
   have := card_le_card (hF.1 P0 (hP_sub hP0)); rw [Nat.card_Icc, Nat.add_sub_cancel] at this;exact_mod_cast this
 have hsq_nn : 0 <= Real.sqrt (N : ℝ) := Real.sqrt_nonneg _;have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N));nlinarith
lemma szabo_theorem_4_2 {N c : ℕ} (hN : 1000 <= N) (hc : c ∈ Icc 1 N) {F P E Sfam : Finset (Finset ℕ)} (hF : IsWellInter N F) (hP_sub : P ⊆ F) (hE_sub : E ⊆ F) (hS_sub : Sfam ⊆ F) (hP : ∀ S ∈ P, 3 <= S.card /\ c ∉ S /\ APSet S /\ ¬ (∃ l r, S = Icc l r)) (hE : ∀ S ∈ E, 3 <= S.card /\ c ∈ S /\ APSet S) (hSfam : ∀ S ∈ Sfam, c ∈ S /\ ¬ APSet S) {P0 : Finset ℕ} {k : ℕ} (hP0 : P0 ∈ P) (hk : 3 <= k) (hP0_step : ∀ x ∈ P0, ∀ y ∈ P0, x % k = y % k /\ (∀ z, min x y <= z -> z <= max x y -> z % k = x % k -> z ∈ P0)) (hP0_jump : ∃ hne : P0.Nonempty, P0.min' hne < c /\ c < P0.max' hne) :
   (P.card : ℝ) + (E.card : ℝ) + (Sfam.card : ℝ) <= (65 / 144 : ℝ) * (N : ℝ) ^ 2 + 141 * (N : ℝ) * Real.sqrt N + 25 * (N : ℝ) * (2 + Real.log N) + 20 := by
 classical
 let E1 := E.filter (fun S => ∃ l r, S = Icc l r)
 let Ege2 := E.filter (fun S => ¬ ∃ l r, S = Icc l r)
 have hE_split : E.card = E1.card + Ege2.card := by
   have hdisj : Disjoint E1 Ege2 := by rw [Finset.disjoint_left]; intro S h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
   have hu : E1 ∪ Ege2 = E := by
     ext S; simp only [E1, Ege2, mem_union, mem_filter]
     constructor
     . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
     . intro h; by_cases hI : ∃ l r, S = Icc l r; exact Or.inl ⟨h, hI⟩; exact Or.inr ⟨h, hI⟩
   rw [<- card_union_of_disjoint hdisj, hu]
 have hPEge2_bd : (P.card : ℝ) + (Ege2.card : ℝ) <= (25 / 144 : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * (1 + Real.log N) + (N : ℝ) := by
   have hdisj : Disjoint P Ege2 := by
     rw [Finset.disjoint_left]; intro S h1 h2;exact (hP S h1).2.1 (hE S (mem_filter.mp h2).1).2.1
   have h1 := card_AP_step_ge_two (by omega) hF (Finset.union_subset hP_sub ((filter_subset (fun S => ¬ ∃ l r, S = Icc l r) E).trans hE_sub)) (fun S hS => by
       rcases mem_union.mp hS with h1 | h2
       . exact ⟨(hP S h1).1, (hP S h1).2.2.1, (hP S h1).2.2.2⟩
       . obtain ⟨hSE, hnotI⟩ := mem_filter.mp h2
         exact ⟨(hE S hSE).1, (hE S hSE).2.2, hnotI⟩)
   rw [card_union_of_disjoint hdisj, Nat.cast_add] at h1;exact h1
 obtain ⟨hne0, hmin_lt, hc_lt_max⟩ := hP0_jump
 set r0 := P0.min' hne0 % k
 let Pext := (Icc 1 N).filter (fun x => x % k = r0)
 have hP0_sub_ext : P0 ⊆ Pext := fun x hx =>
   mem_filter.mpr ⟨hF.1 P0 (hP_sub hP0) hx, (hP0_step x hx _ (min'_mem P0 hne0)).1⟩
 have hc_not_ext : c ∉ Pext := by
   intro hcP;have hcm := (mem_filter.mp hcP).2
   have hmem : c ∈ P0 := (hP0_step _ (min'_mem P0 hne0) _ (max'_mem P0 hne0)).2
     c (by omega) (by omega) hcm
   exact (hP P0 hP0).2.1 hmem
 obtain ⟨H, pH, xH, hHsub, hHdt, hSH_bd⟩ := szabo_delta_extract (by omega) hc hF hS_sub hSfam (filter_subset _ _) hc_not_ext (fun S hS => by
     obtain ⟨w, hw⟩ := wellInter_meet hF (hS_sub hS) (hP_sub hP0) (fun h => (hP P0 hP0).2.1 (h ▸ (hSfam S hS).1))
     exact ⟨w, mem_inter.mpr ⟨mem_of_mem_inter_left hw, hP0_sub_ext (mem_of_mem_inter_right hw)⟩⟩)
   (fun _ => 0)
 have hE1_Icc : ∀ E0 ∈ E1, ∃ hne : E0.Nonempty, E0 = Icc (E0.min' hne) (E0.max' hne) /\ E0.min' hne <= c /\ c <= E0.max' hne := by
   intro E0 hE0;obtain ⟨hE0E, l, r, hEq⟩ := mem_filter.mp hE0;have hcE0 := (hE E0 hE0E).2.1;have hne : E0.Nonempty := ⟨c, hcE0⟩;have hlr : l <= r := by rw [hEq, mem_Icc] at hcE0; omega
   have hmin_eq : E0.min' hne = l := le_antisymm (min'_le E0 l (hEq.symm ▸ mem_Icc.mpr ⟨le_rfl, hlr⟩)) (mem_Icc.mp (show E0.min' hne ∈ Icc l r from hEq ▸ min'_mem E0 hne)).1;have hmax_eq : E0.max' hne = r := le_antisymm (mem_Icc.mp (show E0.max' hne ∈ Icc l r from hEq ▸ max'_mem E0 hne)).2 (le_max' E0 r (hEq.symm ▸ mem_Icc.mpr ⟨hlr, le_rfl⟩));exact ⟨hne, by rw [hmin_eq, hmax_eq]; exact hEq, min'_le E0 c hcE0, le_max' E0 c hcE0⟩
 have hloE_ex : ∃ loE hiE, 1 <= loE /\ loE <= c /\ c <= hiE /\ hiE <= N /\ (∀ E0 ∈ E1, E0 ⊆ Icc loE hiE) /\ (loE < c -> ∃ EL ∈ E1, Icc loE c ⊆ EL) /\ (c < hiE -> ∃ ER ∈ E1, Icc c hiE ⊆ ER) := by
   rcases E1.eq_empty_or_nonempty with hE1_e | hE1_ne
   . have hcI := mem_Icc.mp hc
     exact ⟨c, c, hcI.1, le_rfl, le_rfl, hcI.2, fun _ h => absurd h (hE1_e.symm ▸ notMem_empty _), fun h => by omega, fun h => by omega⟩
   . let minOf : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then S.min' h else c
     let maxOf : Finset ℕ -> ℕ := fun S => if h : S.Nonempty then S.max' h else c
     obtain ⟨EL, hEL, hEL_min⟩ := exists_min_image E1 minOf hE1_ne;obtain ⟨ER, hER, hER_max⟩ := exists_max_image E1 maxOf hE1_ne;obtain ⟨hneL, hEL_eq, hL_le, hc_leL⟩ := hE1_Icc EL hEL;obtain ⟨hneR, hER_eq, hR_le, hc_leR⟩ := hE1_Icc ER hER
     refine ⟨EL.min' hneL, ER.max' hneR, (mem_Icc.mp (hF.1 EL (hE_sub (mem_filter.mp hEL).1) (min'_mem EL hneL))).1, hL_le, hc_leR, (mem_Icc.mp (hF.1 ER (hE_sub (mem_filter.mp hER).1) (max'_mem ER hneR))).2, fun E0 hE0 x hx => ?_, fun _ => ⟨EL, hEL, fun x hx => ?_⟩, fun _ => ⟨ER, hER, fun x hx => ?_⟩⟩
     . obtain ⟨hne0, -, -, -⟩ := hE1_Icc E0 hE0
       have h1 : EL.min' hneL <= E0.min' hne0 := by have := hEL_min E0 hE0; dsimp only [minOf] at this; rwa [dif_pos hneL, dif_pos hne0] at this
       have h2 : E0.max' hne0 <= ER.max' hneR := by have := hER_max E0 hE0; dsimp only [maxOf] at this; rwa [dif_pos hne0, dif_pos hneR] at this
       exact mem_Icc.mpr ⟨le_trans h1 (min'_le E0 x hx), le_trans (le_max' E0 x hx) h2⟩
     . rw [hEL_eq, mem_Icc]; have := mem_Icc.mp hx; omega
     . rw [hER_eq, mem_Icc]; have := mem_Icc.mp hx; omega
 obtain ⟨loE, hiE, hlo1, hlo_c, hc_hi, hhiN, hE1_sub, hEL_cov, hER_cov⟩ := hloE_ex
 let X := Icc loE (c - 1)
 let Y := Icc (c + 1) hiE
 let A := X ∪ Y
 let B := ((Icc 1 N).erase c) \ A
 let H_XY := H.filter (fun S => (pH S ∈ X /\ xH S ∈ Y) \/ (pH S ∈ Y /\ xH S ∈ X))
 let H_rem := H.filter (fun S => pH S ∈ B \/ xH S ∈ B)
 have hH_cov : H ⊆ H_XY ∪ H_rem := by
   intro S hS;obtain ⟨-, -, hdt, -, -⟩ := hHdt S hS;have hSF := hS_sub (hHsub hS);have hpU : pH S ∈ (Icc 1 N).erase c := Finset.mem_erase.mpr ⟨hdt.2.2.2.1.symm, hF.1 S hSF hdt.2.1⟩;have hxU : xH S ∈ (Icc 1 N).erase c := Finset.mem_erase.mpr ⟨hdt.2.2.2.2.1.symm, hF.1 S hSF hdt.2.2.1⟩
   by_cases hpB : pH S ∈ B
   . exact mem_union_right _ (mem_filter.mpr ⟨hS, Or.inl hpB⟩)
   by_cases hxB : xH S ∈ B
   . exact mem_union_right _ (mem_filter.mpr ⟨hS, Or.inr hxB⟩)
   have hpA : pH S ∈ A := by by_contra h; exact hpB (Finset.mem_sdiff.mpr ⟨hpU, h⟩)
   have hxA : xH S ∈ A := by by_contra h; exact hxB (Finset.mem_sdiff.mpr ⟨hxU, h⟩)
   rcases mem_union.mp hpA with hpX | hpY <;> rcases mem_union.mp hxA with hxX | hxY
   ·
     exfalso
     have hpI := mem_Icc.mp hpX; have hxI := mem_Icc.mp hxX;obtain ⟨EL, hEL, hELsub⟩ := hEL_cov (by omega);have hELne : EL ≠ S := fun h => (hSfam S (hHsub hS)).2 (h ▸ (hE EL (mem_filter.mp hEL).1).2.2)
     exact hdt.2.2.2.2.2.2 EL (hE_sub (mem_filter.mp hEL).1) hELne ⟨hELsub (mem_Icc.mpr ⟨hlo_c, le_rfl⟩), hELsub (mem_Icc.mpr ⟨hpI.1, by omega⟩), hELsub (mem_Icc.mpr ⟨hxI.1, by omega⟩)⟩
   . exact mem_union_left _ (mem_filter.mpr ⟨hS, Or.inl ⟨hpX, hxY⟩⟩)
   . exact mem_union_left _ (mem_filter.mpr ⟨hS, Or.inr ⟨hpY, hxX⟩⟩)
   ·
     exfalso
     have hpI := mem_Icc.mp hpY; have hxI := mem_Icc.mp hxY;obtain ⟨ER, hER, hERsub⟩ := hER_cov (by omega);have hERne : ER ≠ S := fun h => (hSfam S (hHsub hS)).2 (h ▸ (hE ER (mem_filter.mp hER).1).2.2)
     exact hdt.2.2.2.2.2.2 ER (hE_sub (mem_filter.mp hER).1) hERne ⟨hERsub (mem_Icc.mpr ⟨le_rfl, hc_hi⟩), hERsub (mem_Icc.mpr ⟨by omega, hpI.2⟩), hERsub (mem_Icc.mpr ⟨by omega, hxI.2⟩)⟩
 have hE1_HXY : (E1.card : ℝ) + (H_XY.card : ℝ) <= (A.card : ℝ) ^ 2 / 4 + 2 * (N : ℝ) + 1 := by
   let X' := Icc loE c
   let Y' := Icc c hiE
   let f1 : Finset ℕ -> ℕ × ℕ := fun E0 => if h : E0.Nonempty then (E0.min' h, E0.max' h) else (0, 0)
   let f2 : Finset ℕ -> ℕ × ℕ := fun S => (min (pH S) (xH S), max (pH S) (xH S))
   have hIm1 : E1.image f1 ⊆ X' ×ˢ Y' := by
     intro q hq; obtain ⟨E0, hE0, rfl⟩ := mem_image.mp hq;obtain ⟨hne, -, hmin_c, hc_max⟩ := hE1_Icc E0 hE0;have hmin_lo := (mem_Icc.mp (hE1_sub E0 hE0 (min'_mem E0 hne))).1;have hmax_hi := (mem_Icc.mp (hE1_sub E0 hE0 (max'_mem E0 hne))).2;dsimp only [f1]; rw [dif_pos hne];exact mem_product.mpr ⟨mem_Icc.mpr ⟨hmin_lo, hmin_c⟩, mem_Icc.mpr ⟨hc_max, hmax_hi⟩⟩
   have hIm2 : H_XY.image f2 ⊆ X' ×ˢ Y' := by
     intro q hq; obtain ⟨S, hS, rfl⟩ := mem_image.mp hq;have hxy := (mem_filter.mp hS).2;dsimp only [f2]
     rcases hxy with ⟨hpX, hxY⟩ | ⟨hpY, hxX⟩
     . have hpI := mem_Icc.mp hpX; have hxI := mem_Icc.mp hxY
       rw [min_eq_left (by omega), max_eq_right (by omega)];exact mem_product.mpr ⟨mem_Icc.mpr ⟨hpI.1, by omega⟩, mem_Icc.mpr ⟨by omega, hxI.2⟩⟩
     . have hpI := mem_Icc.mp hpY; have hxI := mem_Icc.mp hxX
       rw [min_eq_right (by omega), max_eq_left (by omega)];exact mem_product.mpr ⟨mem_Icc.mpr ⟨hxI.1, by omega⟩, mem_Icc.mpr ⟨by omega, hpI.2⟩⟩
   have hdisj : Disjoint (E1.image f1) (H_XY.image f2) := by
     rw [Finset.disjoint_left]; intro q h1 h2;obtain ⟨E0, hE0, rfl⟩ := mem_image.mp h1;obtain ⟨S, hSH, heq⟩ := mem_image.mp h2;obtain ⟨hne, -, -, -⟩ := hE1_Icc E0 hE0;dsimp only [f1, f2] at heq; rw [dif_pos hne] at heq;have hmin_eq : min (pH S) (xH S) = E0.min' hne := congrArg Prod.fst heq;have hmax_eq : max (pH S) (xH S) = E0.max' hne := congrArg Prod.snd heq;have hdt := (hHdt S (mem_filter.mp hSH).1).2.2.1;have hE0ne : E0 ≠ S := fun h => (hSfam S (hHsub (mem_filter.mp hSH).1)).2 (h ▸ (hE E0 (mem_filter.mp hE0).1).2.2)
     have hpE0 : pH S ∈ E0 := by
       rcases le_total (pH S) (xH S) with hle | hle
       . rw [min_eq_left hle] at hmin_eq; exact hmin_eq ▸ min'_mem E0 hne
       . rw [max_eq_left hle] at hmax_eq; exact hmax_eq ▸ max'_mem E0 hne
     have hxE0 : xH S ∈ E0 := by
       rcases le_total (pH S) (xH S) with hle | hle
       . rw [max_eq_right hle] at hmax_eq; exact hmax_eq ▸ max'_mem E0 hne
       . rw [min_eq_right hle] at hmin_eq; exact hmin_eq ▸ min'_mem E0 hne
     exact hdt.2.2.2.2.2.2 E0 (hE_sub (mem_filter.mp hE0).1) hE0ne ⟨(hE E0 (mem_filter.mp hE0).1).2.1, hpE0, hxE0⟩
   have hinj1 : Set.InjOn f1 (E1 : Set (Finset ℕ)) := by
     intro E1a h1 E1b h2 heq;obtain ⟨hne1, heq1, -, -⟩ := hE1_Icc E1a (mem_coe.mp h1);obtain ⟨hne2, heq2, -, -⟩ := hE1_Icc E1b (mem_coe.mp h2);dsimp only [f1] at heq; rw [dif_pos hne1, dif_pos hne2] at heq;have hf : E1a.min' hne1 = E1b.min' hne2 := congrArg Prod.fst heq;have hs : E1a.max' hne1 = E1b.max' hne2 := congrArg Prod.snd heq;rw [heq1, heq2, hf, hs]
   have hinj2 : Set.InjOn f2 (H_XY : Set (Finset ℕ)) := by
     intro S1 h1 S2 h2 heq; dsimp only [f2] at heq;by_contra hne;have hdt1 := (hHdt S1 (mem_filter.mp (mem_coe.mp h1)).1).2.2.1;have hdt2 := (hHdt S2 (mem_filter.mp (mem_coe.mp h2)).1).2.2.1;have hmin_eq : min (pH S1) (xH S1) = min (pH S2) (xH S2) := congrArg Prod.fst heq;have hmax_eq : max (pH S1) (xH S1) = max (pH S2) (xH S2) := congrArg Prod.snd heq
     have hmem2 : ∀ w, w = min (pH S2) (xH S2) \/ w = max (pH S2) (xH S2) -> w ∈ S2 := by
       intro w hw; rcases hw with rfl | rfl
       . rcases min_choice (pH S2) (xH S2) with h | h <;> rw [h]; exact hdt2.2.1; exact hdt2.2.2.1
       . rcases max_choice (pH S2) (xH S2) with h | h <;> rw [h]; exact hdt2.2.1; exact hdt2.2.2.1
     have hp1 : pH S1 ∈ S2 := hmem2 (pH S1) (by
       rcases le_total (pH S1) (xH S1) with hle | hle
       . left; rw [<- hmin_eq, min_eq_left hle]
       . right; rw [<- hmax_eq, max_eq_left hle])
     have hx1 : xH S1 ∈ S2 := hmem2 (xH S1) (by
       rcases le_total (pH S1) (xH S1) with hle | hle
       . right; rw [<- hmax_eq, max_eq_right hle]
       . left; rw [<- hmin_eq, min_eq_right hle])
     exact hdt1.2.2.2.2.2.2 S2 (hS_sub (hHsub (mem_filter.mp (mem_coe.mp h2)).1)) (Ne.symm hne) ⟨hdt2.1, hp1, hx1⟩
   have hcard := card_le_card (Finset.union_subset hIm1 hIm2);rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2, card_product] at hcard;have hX'_card : X'.card = X.card + 1 := by dsimp only [X', X]; rw [Nat.card_Icc, Nat.card_Icc]; omega
   have hY'_card : Y'.card = Y.card + 1 := by dsimp only [Y', Y]; rw [Nat.card_Icc, Nat.card_Icc]; omega
   have hA_card : A.card = X.card + Y.card := by
     refine card_union_of_disjoint ?_
     rw [Finset.disjoint_left]; intro z h1 h2;have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
   have hA_leN : A.card <= N := by
     have hsubA : A ⊆ Icc 1 N := Finset.union_subset (fun z hz => mem_Icc.mpr ⟨by have := mem_Icc.mp hz; omega,
         by have := mem_Icc.mp hz; have := mem_Icc.mp hc; omega⟩)
       (fun z hz => mem_Icc.mpr ⟨by have := mem_Icc.mp hz; omega,
         by have := mem_Icc.mp hz; omega⟩)
     have := card_le_card hsubA; rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
   have hcardR : (E1.card : ℝ) + (H_XY.card : ℝ) <= ((X.card : ℝ) + 1) * ((Y.card : ℝ) + 1) := by rw [hX'_card, hY'_card] at hcard; exact_mod_cast hcard
   have hAR : (A.card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast hA_card
   have hANR : (A.card : ℝ) <= (N : ℝ) := by exact_mod_cast hA_leN
   nlinarith [sq_nonneg ((X.card : ℝ) - (Y.card : ℝ))]
 let PA := A ∩ Pext
 let PB := B ∩ Pext
 have hHrem_card : (H_rem.card : ℝ) <= (PA.card : ℝ) * ((B.card : ℝ) - (PB.card : ℝ)) + (PB.card : ℝ) * (A.card : ℝ) + (PB.card : ℝ) * (B.card : ℝ) - (PB.card : ℝ) ^ 2 / 2 := by
   let P1 := (PA ×ˢ (B \ PB)).image (fun q => ({q.1, q.2} : Finset ℕ))
   let P2 := (PB ×ˢ A).image (fun q => ({q.1, q.2} : Finset ℕ))
   let P3 := (PB ×ˢ (B \ PB)).image (fun q => ({q.1, q.2} : Finset ℕ))
   let P4 := PB.powersetCard 2
   have hmaps : ∀ S ∈ H_rem, ({pH S, xH S} : Finset ℕ) ∈ P1 ∪ (P2 ∪ (P3 ∪ P4)) := by
     intro S hS;obtain ⟨hSH, hB_or⟩ := mem_filter.mp hS;obtain ⟨hpP, -, hdt, -, -⟩ := hHdt S hSH;have hSF := hS_sub (hHsub hSH);have hpExt : pH S ∈ Pext := mem_of_mem_inter_right hpP;have hpU : pH S ∈ (Icc 1 N).erase c := Finset.mem_erase.mpr ⟨hdt.2.2.2.1.symm, hF.1 S hSF hdt.2.1⟩;have hxU : xH S ∈ (Icc 1 N).erase c := Finset.mem_erase.mpr ⟨hdt.2.2.2.2.1.symm, hF.1 S hSF hdt.2.2.1⟩
     by_cases hpB : pH S ∈ B
     . have hpPB : pH S ∈ PB := mem_inter.mpr ⟨hpB, hpExt⟩
       by_cases hxA : xH S ∈ A
       . exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(pH S, xH S), mem_product.mpr ⟨hpPB, hxA⟩, rfl⟩))
       . have hxB : xH S ∈ B := Finset.mem_sdiff.mpr ⟨hxU, hxA⟩
         by_cases hxPB : xH S ∈ PB
         . exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_powersetCard.mpr ⟨fun z hz => by
               simp only [mem_insert, mem_singleton] at hz
               rcases hz with rfl | rfl; exact hpPB; exact hxPB, card_pair hdt.2.2.2.2.2.1⟩)))
         . exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(pH S, xH S), mem_product.mpr ⟨hpPB, Finset.mem_sdiff.mpr ⟨hxB, hxPB⟩⟩, rfl⟩)))
     . have hpA : pH S ∈ A := by by_contra h; exact hpB (Finset.mem_sdiff.mpr ⟨hpU, h⟩)
       have hpPA : pH S ∈ PA := mem_inter.mpr ⟨hpA, hpExt⟩;have hxB : xH S ∈ B := hB_or.resolve_left hpB
       by_cases hxPB : xH S ∈ PB
       . exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(xH S, pH S), mem_product.mpr ⟨hxPB, hpA⟩, pair_comm _ _⟩))
       . exact mem_union_left _ (mem_image.mpr ⟨(pH S, xH S), mem_product.mpr ⟨hpPA, Finset.mem_sdiff.mpr ⟨hxB, hxPB⟩⟩, rfl⟩)
   have hinj : Set.InjOn (fun S => ({pH S, xH S} : Finset ℕ)) (H_rem : Set (Finset ℕ)) := by
     intro S hS T hT heq; dsimp only at heq;by_contra hne;have hdtS := (hHdt S (mem_filter.mp (mem_coe.mp hS)).1).2.2.1;have hdtT := (hHdt T (mem_filter.mp (mem_coe.mp hT)).1).2.2.1
     have hsub : ({pH S, xH S} : Finset ℕ) ⊆ T := by
       rw [heq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl; exact hdtT.2.1; exact hdtT.2.2.1
     exact hdtS.2.2.2.2.2.2 T (hS_sub (hHsub (mem_filter.mp (mem_coe.mp hT)).1)) (Ne.symm hne) ⟨hdtT.1, hsub (by simp), hsub (by simp)⟩
   have hcard := card_le_card_of_injOn _ (fun S hS => mem_coe.mpr (hmaps S (mem_coe.mp hS))) hinj;have hu1 := card_union_le P1 (P2 ∪ (P3 ∪ P4));have hu2 := card_union_le P2 (P3 ∪ P4);have hu3 := card_union_le P3 P4;have hc1 : P1.card <= PA.card * (B \ PB).card := le_trans card_image_le (by rw [card_product]);have hc2 : P2.card <= PB.card * A.card := le_trans card_image_le (by rw [card_product]);have hc3 : P3.card <= PB.card * (B \ PB).card := le_trans card_image_le (by rw [card_product])
   have hc4 : (P4.card : ℝ) <= (PB.card : ℝ) ^ 2 / 2 := by
     have h1 : P4.card = PB.card * (PB.card - 1) / 2 := by dsimp only [P4]; rw [card_powersetCard, Nat.choose_two_right]
     have h2 : 2 * P4.card <= PB.card * PB.card := by rw [h1]; exact le_trans (Nat.mul_div_le _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
     have h2R : 2 * (P4.card : ℝ) <= (PB.card : ℝ) * (PB.card : ℝ) := by exact_mod_cast h2
     linarith [show (PB.card : ℝ) * (PB.card : ℝ) = (PB.card : ℝ) ^ 2 by ring]
   have hBsdiff : ((B \ PB).card : ℝ) = (B.card : ℝ) - (PB.card : ℝ) := by
     have hsub : PB ⊆ B := Finset.inter_subset_left;have hadd := card_sdiff_add_card_eq_card hsub;have hR : ((B \ PB).card : ℝ) + (PB.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hadd
     linarith
   have htotR : (H_rem.card : ℝ) <= (PA.card : ℝ) * ((B \ PB).card : ℝ) + (PB.card : ℝ) * (A.card : ℝ) + (PB.card : ℝ) * ((B \ PB).card : ℝ) + (P4.card : ℝ) := by
     have hnat : H_rem.card <= PA.card * (B \ PB).card + PB.card * A.card + PB.card * (B \ PB).card + P4.card := by omega
     exact_mod_cast hnat
   rw [hBsdiff] at htotR; nlinarith
 have hint_ext : ∀ u v : ℕ, (((Icc u v) ∩ Pext).card : ℝ) <= ((Icc u v).card : ℝ) / 3 + 1 := by
   intro u v
   by_cases huv : v < u
   . rw [Finset.Icc_eq_empty (by omega)]; simp
   . push Not at huv
     have hle : ((Icc u v) ∩ Pext).card <= (v - u) / k + 1 := by
       rw [<- card_range ((v - u) / k + 1)]
       refine card_le_card_of_injOn (fun x => (x - u) / k) ?_ ?_
       . intro x hx
         have hxI := mem_Icc.mp (mem_inter.mp (mem_coe.mp hx)).1;exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
       . intro x1 hx1 x2 hx2 heq; dsimp only at heq
         have h1 := mem_inter.mp (mem_coe.mp hx1);have h2 := mem_inter.mp (mem_coe.mp hx2);have hx1I := mem_Icc.mp h1.1; have hx2I := mem_Icc.mp h2.1;have hmod12 : x1 % k = x2 % k := (mem_filter.mp h1.2).2.trans (mem_filter.mp h2.2).2.symm;have h1q := Nat.div_add_mod (x1 - u) k; have h2q := Nat.div_add_mod (x2 - u) k
         have hmr : (x1 - u) % k = (x2 - u) % k := by
           rcases le_total x1 x2 with hle | hle
           . have hdvd : k ∣ x2 - x1 := (Nat.modEq_iff_dvd' hle).mp hmod12
             obtain ⟨t, ht⟩ := hdvd;have : x2 - u = (x1 - u) + k * t := by omega
             rw [this, Nat.add_mul_mod_self_left]
           . have hdvd : k ∣ x1 - x2 := (Nat.modEq_iff_dvd' hle).mp hmod12.symm
             obtain ⟨t, ht⟩ := hdvd;have : x1 - u = (x2 - u) + k * t := by omega
             rw [this, Nat.add_mul_mod_self_left]
         rw [heq] at h1q; omega
     have hleR : (((Icc u v) ∩ Pext).card : ℝ) <= (((v - u) / k : ℕ) : ℝ) + 1 := by exact_mod_cast hle
     have hk3 : (3 : ℝ) <= (k : ℝ) := by exact_mod_cast hk
     have hdiv : (((v - u) / k : ℕ) : ℝ) <= ((Icc u v).card : ℝ) / 3 := by
       rw [le_div_iff₀ (by norm_num), Nat.card_Icc];have h1 : ((v - u) / k) * 3 <= ((v - u) / k) * k := Nat.mul_le_mul_left _ hk;have h2 : ((v - u) / k) * k <= v + 1 - u := le_trans (Nat.div_mul_le_self (v - u) k) (by omega);exact_mod_cast le_trans h1 h2
     linarith
 have hPA_ub : (PA.card : ℝ) <= (A.card : ℝ) / 3 + 2 := by
   have hcov : PA ⊆ (X ∩ Pext) ∪ (Y ∩ Pext) := fun z hz => by
     obtain ⟨hzA, hzP⟩ := mem_inter.mp hz
     rcases mem_union.mp hzA with h1 | h2
     . exact mem_union_left _ (mem_inter.mpr ⟨h1, hzP⟩)
     . exact mem_union_right _ (mem_inter.mpr ⟨h2, hzP⟩)
   have hc := le_trans (card_le_card hcov) (card_union_le _ _);have hcR : (PA.card : ℝ) <= ((X ∩ Pext).card : ℝ) + ((Y ∩ Pext).card : ℝ) := by exact_mod_cast hc
   have hA_eq : (A.card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
     have hdisj : Disjoint X Y := by
       rw [Finset.disjoint_left]; intro z h1 h2;have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
     exact_mod_cast card_union_of_disjoint hdisj
   linarith [hint_ext loE (c - 1), hint_ext (c + 1) hiE]
 have hPB_ub : (PB.card : ℝ) <= (B.card : ℝ) / 3 + 2 := by
   let U1 := Icc 1 (loE - 1)
   let V1 := Icc (hiE + 1) N
   have hB_eq : B = U1 ∪ V1 := by
     ext z; simp only [B, A, X, Y, U1, V1, Finset.mem_sdiff, Finset.mem_erase, mem_union, mem_Icc]
     omega
   have hdisjUV : Disjoint U1 V1 := by
     rw [Finset.disjoint_left]; intro z h1 h2;have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
   have hcov : PB ⊆ (U1 ∩ Pext) ∪ (V1 ∩ Pext) := fun z hz => by
     obtain ⟨hzB, hzP⟩ := mem_inter.mp hz;rw [hB_eq] at hzB
     rcases mem_union.mp hzB with h1 | h2
     . exact mem_union_left _ (mem_inter.mpr ⟨h1, hzP⟩)
     . exact mem_union_right _ (mem_inter.mpr ⟨h2, hzP⟩)
   have hc := le_trans (card_le_card hcov) (card_union_le _ _);have hcR : (PB.card : ℝ) <= ((U1 ∩ Pext).card : ℝ) + ((V1 ∩ Pext).card : ℝ) := by exact_mod_cast hc
   have hB_card : (B.card : ℝ) = (U1.card : ℝ) + (V1.card : ℝ) := by rw [hB_eq]; exact_mod_cast card_union_of_disjoint hdisjUV
   linarith [hint_ext 1 (loE - 1), hint_ext (hiE + 1) N]
 have hAB_leN : (A.card : ℝ) + (B.card : ℝ) <= (N : ℝ) := by
   have hdisj : Disjoint A B := Finset.disjoint_sdiff
   have hsub : A ∪ B ⊆ Icc 1 N := Finset.union_subset (Finset.union_subset (fun z hz => mem_Icc.mpr ⟨by have := mem_Icc.mp hz; omega,
         by have := mem_Icc.mp hz; have := mem_Icc.mp hc; omega⟩)
       (fun z hz => mem_Icc.mpr ⟨by have := mem_Icc.mp hz; omega,
         by have := mem_Icc.mp hz; omega⟩))
     (Finset.sdiff_subset.trans (erase_subset _ _))
   have hc := card_le_card hsub;rw [card_union_of_disjoint hdisj, Nat.card_Icc, Nat.add_sub_cancel] at hc;exact_mod_cast hc
 have hPA_leA : (PA.card : ℝ) <= (A.card : ℝ) := by exact_mod_cast card_le_card Finset.inter_subset_left
 have hPB_leB : (PB.card : ℝ) <= (B.card : ℝ) := by exact_mod_cast card_le_card Finset.inter_subset_left
 have hHrem_quad : (H_rem.card : ℝ) <= (5 / 9 : ℝ) * (A.card : ℝ) * (B.card : ℝ) + (5 / 18 : ℝ) * (B.card : ℝ) ^ 2 + 6 * (N : ℝ) + 4 := by
   set a := (A.card : ℝ); set b := (B.card : ℝ)
   set pa := (PA.card : ℝ); set pb := (PB.card : ℝ)
   have hstep1 : pa * (b - pb) <= (a / 3 + 2) * (b - pb) := mul_le_mul_of_nonneg_right hPA_ub (by linarith)
   have hquad_pb : pb * (2 * a / 3 + b) - pb ^ 2 / 2 <= (b / 3 + 2) * (2 * a / 3 + b) - (b / 3 + 2) ^ 2 / 2 + 2 * (b / 3 + 2) := by
     have hfac2 : 0 <= 2 * a / 3 + b - (b / 3 + 2 + pb) / 2 + 2 := by
       have ha0 : 0 <= a := Nat.cast_nonneg _; have hb0 : 0 <= b := Nat.cast_nonneg _;linarith
     have hpb0 : 0 <= pb := Nat.cast_nonneg _;have h1 : 0 <= (b / 3 + 2 - pb) * (2 * a / 3 + b - (b / 3 + 2 + pb) / 2 + 2) := mul_nonneg (by linarith) hfac2;linarith [h1, hpb0, show ((b / 3 + 2) * (2 * a / 3 + b) - (b / 3 + 2) ^ 2 / 2 + 2 * (b / 3 + 2)) - (pb * (2 * a / 3 + b) - pb ^ 2 / 2) = (b / 3 + 2 - pb) * (2 * a / 3 + b - (b / 3 + 2 + pb) / 2 + 2) + 2 * pb by ring]
   have ha0 : 0 <= a := Nat.cast_nonneg _; have hb0 : 0 <= b := Nat.cast_nonneg _;have hpb0 : 0 <= pb := Nat.cast_nonneg _;linarith [hHrem_card, hstep1, hquad_pb, hAB_leN, ha0, hb0, hpb0, show (a / 3 + 2) * (b - pb) + pb * a + pb * b - pb ^ 2 / 2 = (a / 3 + 2) * b + (pb * (2 * a / 3 + b) - pb ^ 2 / 2) - 2 * pb by ring, show (a / 3 + 2) * b + ((b / 3 + 2) * (2 * a / 3 + b) - (b / 3 + 2) ^ 2 / 2 + 2 * (b / 3 + 2)) = (5 / 9 : ℝ) * a * b + (5 / 18 : ℝ) * b ^ 2 + (4 / 3 : ℝ) * a + 4 * b + 2 by ring]
 have hH_le : (H.card : ℝ) <= (H_XY.card : ℝ) + (H_rem.card : ℝ) := by exact_mod_cast le_trans (card_le_card hH_cov) (card_union_le _ _)
 have hS_split : (Sfam.card : ℝ) = (H.card : ℝ) + ((Sfam \ H).card : ℝ) := by exact_mod_cast (by rw [add_comm]; exact (card_sdiff_add_card_eq_card hHsub).symm)
 have hE_R : (E.card : ℝ) = (E1.card : ℝ) + (Ege2.card : ℝ) := by exact_mod_cast hE_split
 have hPext_leN : (Pext.card : ℝ) <= (N : ℝ) := by
   have := card_le_card (filter_subset (fun x => x % k = r0) (Icc 1 N));rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
 have hA0 : 0 <= (A.card : ℝ) := Nat.cast_nonneg _;have hB0 : 0 <= (B.card : ℝ) := Nat.cast_nonneg _;have hsq_nn : 0 <= Real.sqrt (N : ℝ) := Real.sqrt_nonneg _;have hlog_nn : 0 <= Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= N))
 have hquad_AB : (A.card : ℝ) ^ 2 / 4 + (5 / 9 : ℝ) * (A.card : ℝ) * (B.card : ℝ) + (5 / 18 : ℝ) * (B.card : ℝ) ^ 2 <= (5 / 18 : ℝ) * (N : ℝ) ^ 2 := by
   have hsum_sq : ((A.card : ℝ) + (B.card : ℝ)) ^ 2 <= (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hAB_leN 2;have hA2 : 0 <= (A.card : ℝ) ^ 2 := sq_nonneg _;linarith [hsum_sq, hA2, show ((A.card : ℝ) + (B.card : ℝ)) ^ 2 = (A.card : ℝ) ^ 2 + 2 * ((A.card : ℝ) * (B.card : ℝ)) + (B.card : ℝ) ^ 2 by ring]
 have hSH_bd' : ((Sfam \ H).card : ℝ) <= 5 * (N : ℝ) * (2 + Real.log N) + 141 * (N : ℝ) * Real.sqrt N := by
   have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPext_leN (by norm_num : (0 : ℝ) <= 141)) hsq_nn;linarith [hSH_bd, this]
 linarith [hPEge2_bd, hE1_HXY, hHrem_quad, hH_le, hS_split, hE_R, hquad_AB, hSH_bd', hlog_nn, show (0 : ℝ) <= (N : ℝ) * Real.log N by positivity, show (N : ℝ) * (1 + Real.log N) = (N : ℝ) + (N : ℝ) * Real.log N by ring, show (N : ℝ) * (2 + Real.log N) = 2 * (N : ℝ) + (N : ℝ) * Real.log N by ring]
lemma thm41_algebra {N c q r x s Z : ℝ} (hc : 0 <= c) (hq : 0 <= q) (hr : 0 <= r) (hx : 0 <= x) (_hs0 : 0 <= s) (hsr : s <= r) (hsum : c + q + r + x <= N) (hZ1 : 1 <= Z) (hZ2 : Z <= 165 / 100) : Z * x * (q + c) + r * x + Z * c * (r - s) + s * (q + c + r) - s ^ 2 / 2 <= N ^ 2 / 2 - ((c + q) ^ 2 + x ^ 2) / 200 := by
 set z := r - s
 set c' := c + q
 set X := x + z
 have hz0 : 0 <= z := by linarith
 have hc'0 : 0 <= c' := by linarith
 have hX0 : 0 <= X := by linarith
 have hN_ge : c' + X + s <= N := by linarith
 have hN_sq : (c' + X + s) ^ 2 <= N ^ 2 := pow_le_pow_left₀ (by linarith) hN_ge 2
 have h1 : Z * c * z <= Z * c' * z := by
   have : 0 <= Z * q * z := by positivity
   linarith [show Z * c' * z = Z * c * z + Z * q * z by ring]
 have h2 : x * z <= X ^ 2 / 4 := by
   have : 0 <= (x - z) ^ 2 := sq_nonneg _;linarith [show X ^ 2 - 4 * (x * z) = (x - z) ^ 2 by ring]
 have h3 : x ^ 2 <= X ^ 2 := pow_le_pow_left₀ hx (by linarith) 2;have hsq : 0 <= ((49 / 100 : ℝ) * X - (Z - 1) * (50 / 49) * c') ^ 2 := sq_nonneg _;have hZsq : (Z - 1) ^ 2 <= (65 / 100 : ℝ) ^ 2 := by nlinarith
 have hc'2 : 0 <= c' ^ 2 := sq_nonneg c';have hX2 : 0 <= X ^ 2 := sq_nonneg X
 have hcoeff : ((Z - 1) * (50 / 49 : ℝ)) ^ 2 * c' ^ 2 <= (495 / 1000 : ℝ) * c' ^ 2 := by
   have : ((Z - 1) * (50 / 49 : ℝ)) ^ 2 <= 495 / 1000 := by
     have : ((Z - 1) * (50 / 49 : ℝ)) ^ 2 = (Z - 1) ^ 2 * (2500 / 2401) := by ring
     linarith
   exact mul_le_mul_of_nonneg_right this hc'2
 have hexp1 : ((49 / 100 : ℝ) * X - (Z - 1) * (50 / 49) * c') ^ 2 = (2401 / 10000 : ℝ) * X ^ 2 - (Z - 1) * (c' * X) + ((Z - 1) * (50 / 49 : ℝ)) ^ 2 * c' ^ 2 := by ring
 have hexp2 : (c' + X + s) ^ 2 / 2 - (Z * c' * X + s * (c' + X) + s ^ 2 / 2 + X ^ 2 / 4) = X ^ 2 / 4 + c' ^ 2 / 2 - (Z - 1) * (c' * X) := by ring
 have hmain : Z * x * (q + c) + r * x + Z * c * z + s * (q + c + r) - s ^ 2 / 2 <= Z * c' * X + s * (c' + X) + s ^ 2 / 2 + X ^ 2 / 4 := by linarith [h1, h2, show Z * x * (q + c) + r * x + Z * c' * z + s * (q + c + r) - s ^ 2 / 2 = Z * c' * X + s * (c' + X) + s ^ 2 / 2 + x * z by dsimp only [c', X, z]; ring]
 linarith

end OMA.E272
