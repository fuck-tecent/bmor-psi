import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.BezoutSylvester

namespace Conjectures.Goldbach.GreenTao2013

open Polynomial

private lemma natDegree_sum_le_of_forall' {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n) : (∑ i ∈ s, f i).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

-- On any line l, there are infinitely many points; hence if a predicate holds on at most N points
-- of l, there exists a point on l where it fails.
lemma exists_point_on_line_not_pred (l : RP2) (bad : RP2 → Prop) (N : ℕ)
    (hbad : ∀ S : Finset RP2, (∀ p ∈ S, incident p l ∧ bad p) → S.card ≤ N) :
    ∃ p : RP2, incident p l ∧ ¬ bad p := by
  classical
  obtain ⟨g, hg⟩ := exists_gl3_line_to_z0 l
  -- Points mkRP2 (1, k, 0) for k = 0..N are N+1 distinct points on lineZ0
  let pts : Finset RP2 := (Finset.range (N + 1)).image (fun k : ℕ =>
    actRP2 g.inv (mkRP2 (1, (k : ℝ), 0) (fun h => one_ne_zero (congrArg Prod.fst h))))
  have hpts_inc : ∀ p ∈ pts, incident p l := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    rw [← incident_actRP2 g, actRP2_inv_right, hg, lineZ0, incident_mkRP2]
    simp [dot3]
  have hpts_card : pts.card = N + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (N + 1)
    · intro k1 k2 heq
      have h1 := actRP2_injective g.inv heq
      rcases (mkRP2_eq_iff _ _).mp h1 with ⟨c, hc, hv⟩
      have hfst : (1 : ℝ) = c * 1 := congrArg Prod.fst hv
      have hsnd : (k2 : ℝ) = c * (k1 : ℝ) := congrArg (fun v => v.2.1) hv
      have hc1 : c = 1 := by linarith
      rw [hc1, one_mul] at hsnd
      exact (Nat.cast_injective hsnd).symm
  by_contra hall
  push Not at hall
  have hle := hbad pts (fun p hp => ⟨hpts_inc p hp, hall p (hpts_inc p hp)⟩)
  omega

-- Given a finite set of lines L and a predicate bad that holds on at most N points of every line,
-- there exists a point O not on any line in L and not satisfying bad.
lemma exists_point_avoiding_lines_and_pred (L : Finset RP2) (bad : RP2 → Prop) (N : ℕ)
    (hbad : ∀ l : RP2, ∀ S : Finset RP2, (∀ p ∈ S, incident p l ∧ bad p) → S.card ≤ N) :
    ∃ O : RP2, (∀ l ∈ L, ¬ incident O l) ∧ ¬ bad O := by
  classical
  -- Pick a line l0 ∉ L (lines mkRP2 (1, k, 0) for k = 0..L.card are distinct)
  let cands : Finset RP2 := (Finset.range (L.card + 1)).image (fun k : ℕ =>
    mkRP2 (1, (k : ℝ), 0) (fun h => one_ne_zero (congrArg Prod.fst h)))
  have hcands_card : cands.card = L.card + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro k1 k2 heq
      rcases (mkRP2_eq_iff _ _).mp heq with ⟨c, _, hv⟩
      have hfst : (1 : ℝ) = c * 1 := congrArg Prod.fst hv
      have hsnd : (k2 : ℝ) = c * (k1 : ℝ) := congrArg (fun v => v.2.1) hv
      have hc1 : c = 1 := by linarith
      rw [hc1, one_mul] at hsnd
      exact (Nat.cast_injective hsnd).symm
  have hex_l0 : ∃ l0 ∈ cands, l0 ∉ L := by
    by_contra hsub
    push Not at hsub
    have := Finset.card_le_card (Finset.subset_iff.mpr hsub)
    omega
  obtain ⟨l0, _, hl0_not⟩ := hex_l0
  -- On l0, the predicate (bad p ∨ ∃ l ∈ L, incident p l) holds on at most N + L.card points
  have hbad2 : ∀ S : Finset RP2,
      (∀ p ∈ S, incident p l0 ∧ (bad p ∨ ∃ l ∈ L, incident p l)) → S.card ≤ N + L.card := by
    intro S hS
    let S1 := S.filter (fun p => bad p)
    let S2 := S.filter (fun p => ¬ bad p)
    have hcard : S.card = S1.card + S2.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have h1 : S1.card ≤ N := hbad l0 S1 (fun p hp => by
      have hm := Finset.mem_filter.mp hp
      exact ⟨(hS p hm.1).1, hm.2⟩)
    have h2 : S2.card ≤ L.card := by
      -- Every p ∈ S2 is meet l0 l for some l ∈ L
      have hsub : S2 ⊆ L.image (fun l => meet l0 l) := by
        intro p hp
        have hm := Finset.mem_filter.mp hp
        have hdisj := (hS p hm.1).2
        rcases hdisj with hb | ⟨l, hlL, hpl⟩
        · exact (hm.2 hb).elim
        · have hne : l0 ≠ l := fun h => hl0_not (h ▸ hlL)
          have hpeq : p = meet l0 l :=
            meet_unique hne (hS p hm.1).1 hpl
          exact Finset.mem_image.mpr ⟨l, hlL, hpeq.symm⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  obtain ⟨O, _, hO⟩ := exists_point_on_line_not_pred l0 (fun p => bad p ∨ ∃ l ∈ L, incident p l)
    (N + L.card) hbad2
  push Not at hO
  exact ⟨O, hO.2, hO.1⟩

-- Build a GL3 frame mapping [0:0:1] to O and {x = 0} to a line through O avoiding S.
lemma exists_gl3_good_frame (O : RP2) (S : Finset RP2) (hO_not : O ∉ S)
    (hO_lines : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ incident O (join p q)) :
    ∃ g : GL3,
      actRP2 g (mkRP2 (0, 0, 1) (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))) = O ∧
      (∀ p ∈ S, (repVec (actRP2 g.inv p)).1 ≠ 0) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (repVec (actRP2 g.inv p)).2.1 / (repVec (actRP2 g.inv p)).1 ≠
        (repVec (actRP2 g.inv q)).2.1 / (repVec (actRP2 g.inv q)).1) := by
  classical
  -- Dual: pick a line L0 incident with O (i.e. incident L0 O) avoiding all p ∈ S
  -- Since O ∉ S, for each p ∈ S, p ≠ O, so the line join O p is the unique line through O and p.
  -- In dual RP2, incident p L0 for L0 on dual-line O holds for at most S.card lines L0.
  have hbad_L : ∀ T : Finset RP2,
      (∀ L0 ∈ T, incident L0 O ∧ ∃ p ∈ S, incident p L0) → T.card ≤ S.card := by
    intro T hT
    have hsub : T ⊆ S.image (fun p => join O p) := by
      intro L0 hL0
      obtain ⟨hL0O, p, hpS, hpL0⟩ := hT L0 hL0
      have hpne : O ≠ p := fun h => hO_not (h ▸ hpS)
      have hOL0 : incident O L0 := by
        rw [← mkRP2_repVec O, ← mkRP2_repVec L0, incident_mkRP2]
        rw [← mkRP2_repVec L0, ← mkRP2_repVec O, incident_mkRP2] at hL0O
        simp only [dot3] at hL0O ⊢; linarith
      have hEq : L0 = join O p := join_unique hpne hOL0 hpL0
      exact Finset.mem_image.mpr ⟨p, hpS, hEq.symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨L0, hL0O, hL0_avoid⟩ :=
    exists_point_on_line_not_pred O (fun L0 => ∃ p ∈ S, incident p L0) S.card hbad_L
  push Not at hL0_avoid
  have hOL0 : incident O L0 := by
        rw [← mkRP2_repVec O, ← mkRP2_repVec L0, incident_mkRP2]
        rw [← mkRP2_repVec L0, ← mkRP2_repVec O, incident_mkRP2] at hL0O
        simp only [dot3] at hL0O ⊢; linarith
  -- Pick a second point P2 on L0 distinct from O
  obtain ⟨P2, hP2L0, hP2ne⟩ :=
    exists_point_on_line_not_pred L0 (fun p => p = O) 1 (fun T hT => by
      have hsub : T ⊆ {O} := fun p hp => Finset.mem_singleton.mpr (hT p hp).2
      exact (Finset.card_le_card hsub).trans (by simp))
  -- Pick a point P1 not on L0
  obtain ⟨P1, hP1_not, _⟩ :=
    exists_point_avoiding_lines_and_pred {L0} (fun _ => False) 0 (fun _ T hT => by
      have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem (fun p hp => (hT p hp).2)
      simp [h0])
  have hP1L0 : ¬ incident P1 L0 := hP1_not L0 (Finset.mem_singleton_self L0)
  -- Build matrix M with columns v1 = repVec P1, v2 = repVec P2, v0 = repVec O
  let v1 := repVec P1
  let v2 := repVec P2
  let v0 := repVec O
  let M : Mat3 := Matrix.of fun r c =>
    match c with
    | 0 => toFin3 v1 r
    | 1 => toFin3 v2 r
    | 2 => toFin3 v0 r
  -- det M ≠ 0 because v2 × v0 is proportional to repVec L0, and dot3 v1 (repVec L0) ≠ 0
  have hcross_ne : cross3 v2 v0 ≠ (0, 0, 0) := by
    intro h0
    apply hP2ne
    rw [← mkRP2_repVec P2, ← mkRP2_repVec O]
    exact (mkRP2_eq_iff _ _).mpr ((cross3_eq_zero_iff (repVec_ne_zero P2) (repVec_ne_zero O)).mp h0)
  have hcross_eq : mkRP2 (cross3 v2 v0) hcross_ne = L0 := by
    have hP2neO : P2 ≠ O := hP2ne
    have hjoin1 : mkRP2 (cross3 v2 v0) hcross_ne = join P2 O := by
      refine join_unique hP2neO ?_ ?_
      · rw [← mkRP2_repVec P2, incident_mkRP2]; simp [dot3, cross3]; ring
      · rw [← mkRP2_repVec O, incident_mkRP2]; simp [dot3, cross3]; ring
    have hjoin2 : L0 = join P2 O := join_unique hP2neO hP2L0 hOL0
    exact hjoin1.trans hjoin2.symm
  have hdet_eq : M.det = dot3 v1 (cross3 v2 v0) := by
    simp only [M, Matrix.det_fin_three, Matrix.of_apply, toFin3, dot3, cross3]
    ring
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet_eq]
    intro h0
    apply hP1L0
    rw [← mkRP2_repVec P1, ← hcross_eq, incident_mkRP2]
    exact h0
  let g : GL3 := ⟨M, hdet_ne⟩
  have hact_e3 : actRP2 g (mkRP2 (0, 0, 1) (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))) = O := by
    rw [actRP2_mkRP2]
    have hact : actVec g.mat (0, 0, 1) = v0 := by
      simp only [g, M, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, mul_zero, mul_one, zero_add]
    rw [← mkRP2_repVec O]
    exact (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hact, smul3_one]⟩
  have hfst_ne : ∀ p ∈ S, (repVec (actRP2 g.inv p)).1 ≠ 0 := by
    intro p hp hfst
    apply hL0_avoid p hp
    let q := actRP2 g.inv p
    change (repVec q).1 = 0 at hfst
    have hpq : p = actRP2 g q := (actRP2_inv_right g p).symm
    have hactq : actVec g.mat (repVec q) =
        ((repVec q).2.1 * v2.1 + (repVec q).2.2 * v0.1,
         (repVec q).2.1 * v2.2.1 + (repVec q).2.2 * v0.2.1,
         (repVec q).2.1 * v2.2.2 + (repVec q).2.2 * v0.2.2) := by
      simp only [g, M, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, hfst, mul_zero, zero_add]
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hdot_v2 : dot3 v2 (repVec L0) = 0 := by
      have h := hP2L0; rw [← mkRP2_repVec P2, ← mkRP2_repVec L0, incident_mkRP2] at h; exact h
    have hdot_v0 : dot3 v0 (repVec L0) = 0 := by
      have h := hOL0; rw [← mkRP2_repVec O, ← mkRP2_repVec L0, incident_mkRP2] at h; exact h
    rw [hpq, ← mkRP2_repVec q, actRP2_mkRP2, ← mkRP2_repVec L0, incident_mkRP2, hactq]
    simp only [dot3] at hdot_v2 hdot_v0 ⊢
    linear_combination (repVec q).2.1 * hdot_v2 + (repVec q).2.2 * hdot_v0
  refine ⟨g, hact_e3, hfst_ne, ?_⟩
  · -- distinct t = y/x coordinates
    intro p hp q hq hpq hratio
    let p' := actRP2 g.inv p
    let q' := actRP2 g.inv q
    have hp1 : (repVec p').1 ≠ 0 := hfst_ne p hp
    have hq1 : (repVec q').1 ≠ 0 := hfst_ne q hq
    -- Then [0:0:1] is incident with join p' q', so O = actRP2 g [0:0:1] is incident with join p q
    have hcross_z : (cross3 (repVec p') (repVec q')).2.2 = 0 := by
      simp only [cross3]
      have hmul : (repVec p').2.1 * (repVec q').1 = (repVec q').2.1 * (repVec p').1 := by
        have h := (div_eq_div_iff hp1 hq1).mp hratio
        linarith
      linarith
    have hpq' : p' ≠ q' := fun h => hpq (actRP2_injective g.inv h)
    have hinc' : incident (mkRP2 (0, 0, 1) (fun h => one_ne_zero (congrArg (fun v => v.2.2) h)))
        (join p' q') := by
      have hcr_ne : cross3 (repVec p') (repVec q') ≠ (0, 0, 0) := fun h0 => hpq' (by
        rw [← mkRP2_repVec p', ← mkRP2_repVec q']
        exact (mkRP2_eq_iff _ _).mpr
          ((cross3_eq_zero_iff (repVec_ne_zero p') (repVec_ne_zero q')).mp h0))
      have hjoin_eq : mkRP2 (cross3 (repVec p') (repVec q')) hcr_ne = join p' q' := by
        refine join_unique hpq' ?_ ?_
        · conv_lhs => rw [← mkRP2_repVec p']
          rw [incident_mkRP2]; simp [dot3, cross3]; ring
        · conv_lhs => rw [← mkRP2_repVec q']
          rw [incident_mkRP2]; simp [dot3, cross3]; ring
      rw [← hjoin_eq, incident_mkRP2]
      simp only [dot3, zero_mul, zero_add, one_mul]
      exact hcross_z
    apply hO_lines p hp q hq hpq
    have hO_eq : O = actRP2 g (mkRP2 (0, 0, 1) (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))) := by
      rw [actRP2_mkRP2]
      have hact : actVec g.mat (0, 0, 1) = v0 := by
        simp only [g, M, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, mul_zero, mul_one, zero_add]
      rw [← mkRP2_repVec O]
      exact (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hact, smul3_one]⟩
    have hjoin_act : join p q = actLine g (join p' q') := by
      symm; refine join_unique hpq ?_ ?_
      · rw [← actRP2_inv_right g p, incident_actRP2]; exact incident_join_left hpq'
      · rw [← actRP2_inv_right g q, incident_actRP2]; exact incident_join_right hpq' 
    rw [hO_eq, hjoin_act, incident_actRP2]
    exact hinc'

-- Total-degree property for bivariate polynomial factorization in ℝ[t][z]:
-- If f = a * b has natDegree = d, leading coeff C c0 (c0 ≠ 0), and deg_t (f.coeff (d - k)) ≤ k,
-- then a and b also satisfy deg_t (a.coeff (a.natDegree - k)) ≤ k and same for b.
lemma bivariate_factor_deg_bound (a b : Polynomial (Polynomial ℝ)) (d : ℕ) (c0 : ℝ) (hc0 : c0 ≠ 0)
    (hf_deg : (a * b).natDegree = d)
    (hf_lead : (a * b).coeff d = Polynomial.C c0)
    (hf_tot : ∀ k ≤ d, ((a * b).coeff (d - k)).natDegree ≤ k) :
    a.natDegree + b.natDegree = d ∧
    (∀ k ≤ a.natDegree, (a.coeff (a.natDegree - k)).natDegree ≤ k) ∧
    (∀ k ≤ b.natDegree, (b.coeff (b.natDegree - k)).natDegree ≤ k) := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h, zero_mul, Polynomial.coeff_zero] at hf_lead
    exact hc0 (Polynomial.C_eq_zero.mp hf_lead.symm)
  have hb0 : b ≠ 0 := by
    intro h; rw [h, mul_zero, Polynomial.coeff_zero] at hf_lead
    exact hc0 (Polynomial.C_eq_zero.mp hf_lead.symm)
  have hsum_deg : a.natDegree + b.natDegree = d := by
    rw [← hf_deg]
    exact (Polynomial.natDegree_mul ha0 hb0).symm
  -- Define total degree bound M_a = max_{i ∈ a.support} (i + (a.coeff i).natDegree)
  have ha_supp : a.support.Nonempty := Polynomial.support_nonempty.mpr ha0
  have hb_supp : b.support.Nonempty := Polynomial.support_nonempty.mpr hb0
  let Ma := a.support.sup' ha_supp (fun i => i + (a.coeff i).natDegree)
  let Mb := b.support.sup' hb_supp (fun j => j + (b.coeff j).natDegree)
  have hMa_ge : a.natDegree ≤ Ma := by
    have hmem : a.natDegree ∈ a.support := Polynomial.natDegree_mem_support_of_ne_zero ha0
    exact (Nat.le_add_right _ _).trans (Finset.le_sup' (fun i => i + (a.coeff i).natDegree) hmem)
  have hMb_ge : b.natDegree ≤ Mb := by
    have hmem : b.natDegree ∈ b.support := Polynomial.natDegree_mem_support_of_ne_zero hb0
    exact (Nat.le_add_right _ _).trans (Finset.le_sup' (fun j => j + (b.coeff j).natDegree) hmem)
  -- Pick largest i0 ∈ a.support attaining Ma, and largest j0 ∈ b.support attaining Mb
  let Sa := a.support.filter (fun i => i + (a.coeff i).natDegree = Ma)
  let Sb := b.support.filter (fun j => j + (b.coeff j).natDegree = Mb)
  have hSa_ne : Sa.Nonempty := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' ha_supp (fun i => i + (a.coeff i).natDegree)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  have hSb_ne : Sb.Nonempty := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hb_supp (fun j => j + (b.coeff j).natDegree)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
  let i0 := Sa.max' hSa_ne
  let j0 := Sb.max' hSb_ne
  have hi0_mem : i0 ∈ Sa := Finset.max'_mem Sa hSa_ne
  have hj0_mem : j0 ∈ Sb := Finset.max'_mem Sb hSb_ne
  have hi0_supp : i0 ∈ a.support := (Finset.mem_filter.mp hi0_mem).1
  have hi0_eq : i0 + (a.coeff i0).natDegree = Ma := (Finset.mem_filter.mp hi0_mem).2
  have hj0_supp : j0 ∈ b.support := (Finset.mem_filter.mp hj0_mem).1
  have hj0_eq : j0 + (b.coeff j0).natDegree = Mb := (Finset.mem_filter.mp hj0_mem).2
  -- Show ((a * b).coeff (i0 + j0)).natDegree = (Ma - i0) + (Mb - j0)
  have hmain_deg : (a.coeff i0 * b.coeff j0).natDegree = (Ma - i0) + (Mb - j0) := by
    rw [Polynomial.natDegree_mul (Polynomial.mem_support_iff.mp hi0_supp)
      (Polynomial.mem_support_iff.mp hj0_supp)]
    omega
  have hother_lt : ∀ x ∈ (Finset.range (i0 + j0 + 1)).erase i0,
      (a.coeff x * b.coeff (i0 + j0 - x)).natDegree < (Ma - i0) + (Mb - j0) ∨
      a.coeff x * b.coeff (i0 + j0 - x) = 0 := by
    intro x hx
    have hmem : x < i0 + j0 + 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
    have hne : x ≠ i0 := Finset.ne_of_mem_erase hx
    let y := i0 + j0 - x
    by_cases h0 : a.coeff x * b.coeff y = 0
    · exact Or.inr h0
    · left
      have ha_p : a.coeff x ≠ 0 := left_ne_zero_of_mul h0
      have hb_p : b.coeff y ≠ 0 := right_ne_zero_of_mul h0
      have h1 : x + (a.coeff x).natDegree ≤ Ma :=
        Finset.le_sup' (fun i => i + (a.coeff i).natDegree) (Polynomial.mem_support_iff.mpr ha_p)
      have h2 : y + (b.coeff y).natDegree ≤ Mb :=
        Finset.le_sup' (fun j => j + (b.coeff j).natDegree) (Polynomial.mem_support_iff.mpr hb_p)
      have hstrict : x + (a.coeff x).natDegree < Ma ∨ y + (b.coeff y).natDegree < Mb := by
        by_cases hlt1 : i0 < x
        · left
          by_contra hge
          have heq : x + (a.coeff x).natDegree = Ma := by omega
          have hle := Finset.le_max' Sa x (Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ha_p, heq⟩)
          omega
        · have hlt2 : j0 < y := by omega
          right
          by_contra hge
          have heq : y + (b.coeff y).natDegree = Mb := by omega
          have hle := Finset.le_max' Sb y (Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hb_p, heq⟩)
          omega
      rw [Polynomial.natDegree_mul ha_p hb_p]
      omega
  have hrest_lt : (∑ x ∈ (Finset.range (i0 + j0 + 1)).erase i0, a.coeff x * b.coeff (i0 + j0 - x)).natDegree <
      (a.coeff i0 * b.coeff j0).natDegree ∨
      ∑ x ∈ (Finset.range (i0 + j0 + 1)).erase i0, a.coeff x * b.coeff (i0 + j0 - x) = 0 := by
    by_cases hsum0 : ∑ x ∈ (Finset.range (i0 + j0 + 1)).erase i0, a.coeff x * b.coeff (i0 + j0 - x) = 0
    · exact Or.inr hsum0
    · left
      rw [hmain_deg]
      have hpos : 0 < (Ma - i0) + (Mb - j0) := by
        by_contra h0
        have hzero_all : ∀ x ∈ (Finset.range (i0 + j0 + 1)).erase i0, a.coeff x * b.coeff (i0 + j0 - x) = 0 := by
          intro x hx
          rcases hother_lt x hx with hlt | hz
          · omega
          · exact hz
        exact hsum0 (Finset.sum_eq_zero hzero_all)
      have hle : (∑ x ∈ (Finset.range (i0 + j0 + 1)).erase i0, a.coeff x * b.coeff (i0 + j0 - x)).natDegree ≤
          (Ma - i0) + (Mb - j0) - 1 := by
        refine natDegree_sum_le_of_forall' _ _ _ (fun x hx => ?_)
        rcases hother_lt x hx with hlt | hz
        · omega
        · rw [hz, Polynomial.natDegree_zero]; omega
      omega
  have hcoeff_deg : ((a * b).coeff (i0 + j0)).natDegree = (Ma - i0) + (Mb - j0) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => a.coeff x * b.coeff y)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : i0 < i0 + j0 + 1))]
    have hsub : i0 + j0 - i0 = j0 := by omega
    rw [hsub]
    rcases hrest_lt with hlt | hz
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmain_deg]
    · rw [hz, add_zero, hmain_deg]
  have hij_le : i0 + j0 ≤ d := by
    have hi_le : i0 ≤ a.natDegree := Polynomial.le_natDegree_of_mem_supp i0 hi0_supp
    have hj_le : j0 ≤ b.natDegree := Polynomial.le_natDegree_of_mem_supp j0 hj0_supp
    omega
  have htot_ij := hf_tot (d - (i0 + j0)) (by omega)
  have hsub_eq : d - (d - (i0 + j0)) = i0 + j0 := by omega
  rw [hsub_eq, hcoeff_deg] at htot_ij
  have hMa_eq : Ma = a.natDegree := by omega
  have hMb_eq : Mb = b.natDegree := by omega
  refine ⟨hsum_deg, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases h0 : a.coeff (a.natDegree - k) = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hle := Finset.le_sup' (fun i => i + (a.coeff i).natDegree)
        (Polynomial.mem_support_iff.mpr h0)
      change (a.natDegree - k) + (a.coeff (a.natDegree - k)).natDegree ≤ Ma at hle
      omega
  · by_cases h0 : b.coeff (b.natDegree - k) = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hle := Finset.le_sup' (fun j => j + (b.coeff j).natDegree)
        (Polynomial.mem_support_iff.mpr h0)
      change (b.natDegree - k) + (b.coeff (b.natDegree - k)).natDegree ≤ Mb at hle
      omega

end Conjectures.Goldbach.GreenTao2013
