import Conjectures.Erdos.P100.Part016

section
namespace OAI
section
open scoped BigOperators Pointwise
namespace Erdos3.FreimanModel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def badMultipliers (q M : ℕ) [NeZero q] (x : ℤ) : Finset (ZMod q) :=
  Finset.univ.filter fun lam => M ∣ (lam * (x : ZMod q)).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_badMultipliers {q M : ℕ} [NeZero q] {x : ℤ} {lam : ZMod q} :
    lam ∈ badMultipliers q M x ↔ M ∣ (lam * (x : ZMod q)).val := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, badMultipliers]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_badMultipliers_le {q M : ℕ} [NeZero q] [Fact q.Prime]
    (_hM : 0 < M) {x : ℤ} (hx : (x : ZMod q) ≠ 0) :
    (badMultipliers q M x).card ≤ q / M + 1 := by
  let f : ZMod q → ℕ := fun lam => (lam * (x : ZMod q)).val / M
  rw [← Finset.card_range (q / M + 1)]
  apply Finset.card_le_card_of_injOn f
      (s := badMultipliers q M x) (t := Finset.range (q / M + 1))
  · intro lam hlam
    dsimp only [f]
    have hval := (lam * (x : ZMod q)).val_lt
    have hdiv : (lam * (x : ZMod q)).val / M ≤ q / M :=
      Nat.div_le_div_right hval.le
    simpa only [Finset.mem_coe, Finset.mem_range, Nat.succ_eq_add_one] using
      Nat.lt_succ_of_le hdiv
  · intro lam hlam mu hmu heq
    have hlamDiv : M ∣ (lam * (x : ZMod q)).val :=
      mem_badMultipliers.mp hlam
    have hmuDiv : M ∣ (mu * (x : ZMod q)).val :=
      mem_badMultipliers.mp hmu
    dsimp only [f] at heq
    have hval : (lam * (x : ZMod q)).val = (mu * (x : ZMod q)).val := by
      calc
        (lam * (x : ZMod q)).val =
            M * ((lam * (x : ZMod q)).val / M) :=
              (Nat.mul_div_cancel' hlamDiv).symm
        _ = M * ((mu * (x : ZMod q)).val / M) := by rw [heq]
        _ = (mu * (x : ZMod q)).val := Nat.mul_div_cancel' hmuDiv
    have hprod : lam * (x : ZMod q) = mu * (x : ZMod q) := by
      rw [← ZMod.natCast_zmod_val (lam * (x : ZMod q)),
        ← ZMod.natCast_zmod_val (mu * (x : ZMod q)), hval]
    exact mul_right_cancel₀ hx hprod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intCast_zmod_ne_zero_of_natAbs_lt {q : ℕ} [NeZero q]
    {x : ℤ} (hx0 : x ≠ 0) (hxq : x.natAbs < q) :
    (x : ZMod q) ≠ 0 := by
  intro hx
  have hdiv : (q : ℤ) ∣ x :=
    (CharP.intCast_eq_zero_iff (ZMod q) q x).mp hx
  have hqle : q ≤ x.natAbs := by
    exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hdiv hx0
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_biUnion_badMultipliers_le {q M : ℕ} [NeZero q] [Fact q.Prime]
    (hM : 0 < M) {D : Finset ℤ}
    (hx : ∀ x ∈ D, (x : ZMod q) ≠ 0) :
    (D.biUnion (badMultipliers q M)).card ≤ D.card * (q / M + 1) := by
  calc
    (D.biUnion (badMultipliers q M)).card ≤
        ∑ x ∈ D, (badMultipliers q M x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ D, (q / M + 1) := by
      gcongr with x hxD
      exact card_badMultipliers_le hM (hx x hxD)
    _ = D.card * (q / M + 1) := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiplier_union_card_lt {N q : ℕ} (hN : 0 < N)
    (hq : 4 * N < q) :
    N * (q / (2 * N) + 1) < q := by
  have hden : 0 < 2 * N := by omega
  have hdiv := Nat.mul_div_le q (2 * N)
  have hmul : 2 * (N * (q / (2 * N))) ≤ q := by
    calc
      2 * (N * (q / (2 * N))) = (2 * N) * (q / (2 * N)) := by ring
      _ ≤ q := hdiv
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_good_multiplier {D : Finset ℤ} {N q : ℕ}
    [NeZero q] [Fact q.Prime] (hN : 0 < N) (hcard : D.card ≤ N)
    (habs : ∀ x ∈ D, x.natAbs < q) (hq : 4 * N < q) :
    ∃ lam : ZMod q, lam ≠ 0 ∧
      ∀ x ∈ D, x ≠ 0 → ¬ (2 * N ∣ (lam * (x : ZMod q)).val) := by
  classical
  let D₀ := D.erase 0
  by_cases hD₀ : D₀.Nonempty
  · let U : Finset (ZMod q) := D₀.biUnion (badMultipliers q (2 * N))
    have hxcast : ∀ x ∈ D₀, (x : ZMod q) ≠ 0 := by
      intro x hxD
      have hxD' := Finset.mem_erase.mp hxD
      exact intCast_zmod_ne_zero_of_natAbs_lt hxD'.1 (habs x hxD'.2)
    have hUcard : U.card < q := by
      calc
        U.card ≤ D₀.card * (q / (2 * N) + 1) :=
          card_biUnion_badMultipliers_le (by omega) hxcast
        _ ≤ N * (q / (2 * N) + 1) := by
          gcongr
          exact Finset.card_erase_le.trans hcard
        _ < q := multiplier_union_card_lt hN hq
    have hUne : U ≠ Finset.univ := by
      intro hEq
      have : U.card = q := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.FreimanModel.mem_badMultipliers, hEq]
      omega
    have hex : ∃ lam : ZMod q, lam ∉ U := by
      by_contra h
      push Not at h
      apply hUne
      ext lam
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.FreimanModel.mem_badMultipliers, h lam]
    obtain ⟨lam, hlamU⟩ := hex
    refine ⟨lam, ?_, ?_⟩
    · intro hlam0
      have hxU : (0 : ZMod q) ∈ U := by
        obtain ⟨x, hxD₀⟩ := hD₀
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hxD₀, ?_⟩
        simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.FreimanModel.mem_badMultipliers]
      exact hlamU (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.FreimanModel.mem_badMultipliers, hlam0] using hxU)
    · intro x hxD hx0 hbad
      apply hlamU
      apply Finset.mem_biUnion.mpr
      exact ⟨x, Finset.mem_erase.mpr ⟨hx0, hxD⟩,
        mem_badMultipliers.mpr hbad⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    intro x hxD hx0
    exfalso
    apply hD₀
    exact ⟨x, Finset.mem_erase.mpr ⟨hx0, hxD⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiset_sum_mem_nsmul (A : Finset ℤ) {T : Multiset ℤ}
    (hT : ∀ x ∈ T, x ∈ A) : T.sum ∈ T.card • A := by
  induction T using Multiset.induction_on with
  | empty => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  | @cons a T ih =>
      rw [Multiset.card_cons, succ_nsmul, Finset.mem_add]
      refine ⟨T.sum, ih ?_, a, hT a (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]), ?_⟩
      · intro x hx
        exact hT x (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hx])
      · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ruzsaRepresentative (q : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) : ℕ :=
  (lam * (a : ZMod q)).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ruzsaColor (q s : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) : ℕ :=
  ruzsaRepresentative q lam a / (q / (2 * s) + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ruzsaModelMap (q M : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) : ZMod M :=
  ruzsaRepresentative q lam a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentative_lt (q : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) :
    ruzsaRepresentative q lam a < q := by
  exact (lam * (a : ZMod q)).val_lt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentative_cast (q : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) :
    (ruzsaRepresentative q lam a : ZMod q) = lam * (a : ZMod q) := by
  exact ZMod.natCast_zmod_val _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaColor_lt {q s : ℕ} [NeZero q] (lam : ZMod q)
    (hs : 0 < s) (_hq : 2 * s < q) (a : ℤ) :
    ruzsaColor q s lam a < 2 * s := by
  let L := q / (2 * s) + 1
  have hden : 0 < 2 * s := by omega
  have hqL : q < (2 * s) * L := by
    simp only [L]
    exact Nat.lt_mul_div_succ q hden
  have hrep : ruzsaRepresentative q lam a < q := ruzsaRepresentative_lt q lam a
  dsimp [ruzsaColor]
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  simpa only [L] using hrep.trans hqL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentative_bounds_of_color_eq {q s c : ℕ} [NeZero q]
    (lam : ZMod q) {a : ℤ} (hcolor : ruzsaColor q s lam a = c) :
    c * (q / (2 * s) + 1) ≤ ruzsaRepresentative q lam a ∧
      ruzsaRepresentative q lam a < (c + 1) * (q / (2 * s) + 1) := by
  have hL : 0 < q / (2 * s) + 1 := Nat.succ_pos _
  have hdiv : ruzsaRepresentative q lam a / (q / (2 * s) + 1) = c := by
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ruzsaColor] using hcolor
  constructor
  · rw [← hdiv]
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, mul_comm] using Nat.div_mul_le_self
      (ruzsaRepresentative q lam a) (q / (2 * s) + 1)
  · rw [← hdiv]
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, mul_comm] using Nat.lt_mul_div_succ (ruzsaRepresentative q lam a) hL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ruzsaRepresentativeSum (q : ℕ) [NeZero q] (lam : ZMod q)
    (T : Multiset ℤ) : ℕ :=
  (T.map (ruzsaRepresentative q lam)).sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentativeSum_bounds {q s c : ℕ} [NeZero q]
    (lam : ZMod q) {T : Multiset ℤ} (hcard : T.card = s) (hs : 0 < s)
    (hcolor : ∀ x ∈ T, ruzsaColor q s lam x = c) :
    s * (c * (q / (2 * s) + 1)) ≤ ruzsaRepresentativeSum q lam T ∧
      ruzsaRepresentativeSum q lam T < s * ((c + 1) * (q / (2 * s) + 1)) := by
  let L := q / (2 * s) + 1
  have hlo : T.card • (c * L) ≤ ruzsaRepresentativeSum q lam T := by
    have hlo' := Multiset.card_nsmul_le_sum
      (s := T.map (ruzsaRepresentative q lam)) (a := c * L) (by
        intro y hy
        rw [Multiset.mem_map] at hy
        obtain ⟨x, hxT, rfl⟩ := hy
        simpa only [L] using
          (ruzsaRepresentative_bounds_of_color_eq lam (hcolor x hxT)).1)
    simpa only [ruzsaRepresentativeSum, Multiset.card_map] using hlo'
  have hTne : T ≠ 0 := by
    intro hT
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hT] at hcard
    omega
  have hhi : ruzsaRepresentativeSum q lam T < T.card • ((c + 1) * L) := by
    have hhi' := Multiset.sum_lt_sum_of_nonempty hTne fun x hxT =>
      (ruzsaRepresentative_bounds_of_color_eq lam (hcolor x hxT)).2
    simpa only [ruzsaRepresentativeSum, Multiset.map_const',
      Multiset.sum_replicate, L] using hhi'
  simpa only [hcard, L, Nat.nsmul_eq_mul] using And.intro hlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentativeSum_sub_abs_lt {q s c : ℕ} [NeZero q]
    (lam : ZMod q) {T U : Multiset ℤ}
    (hTcard : T.card = s) (hUcard : U.card = s) (hs : 0 < s)
    (hTcolor : ∀ x ∈ T, ruzsaColor q s lam x = c)
    (hUcolor : ∀ x ∈ U, ruzsaColor q s lam x = c) :
    (ruzsaRepresentativeSum q lam T : ℤ) - ruzsaRepresentativeSum q lam U <
        s * (q / (2 * s) + 1) ∧
      -((s * (q / (2 * s) + 1) : ℕ) : ℤ) <
        (ruzsaRepresentativeSum q lam T : ℤ) - ruzsaRepresentativeSum q lam U := by
  obtain ⟨hTlo, hThi⟩ :=
    ruzsaRepresentativeSum_bounds lam hTcard hs hTcolor
  obtain ⟨hUlo, hUhi⟩ :=
    ruzsaRepresentativeSum_bounds lam hUcard hs hUcolor
  have hTU : ruzsaRepresentativeSum q lam T <
      ruzsaRepresentativeSum q lam U + s * (q / (2 * s) + 1) := by
    nlinarith
  have hUT : ruzsaRepresentativeSum q lam U <
      ruzsaRepresentativeSum q lam T + s * (q / (2 * s) + 1) := by
    nlinarith
  have hTU' : (ruzsaRepresentativeSum q lam T : ℤ) <
      (ruzsaRepresentativeSum q lam U : ℤ) + s * (q / (2 * s) + 1) := by
    exact_mod_cast hTU
  have hUT' : (ruzsaRepresentativeSum q lam U : ℤ) <
      (ruzsaRepresentativeSum q lam T : ℤ) + s * (q / (2 * s) + 1) := by
    exact_mod_cast hUT
  constructor <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentativeSum_cast (q : ℕ) [NeZero q] (lam : ZMod q)
    (T : Multiset ℤ) :
    (ruzsaRepresentativeSum q lam T : ZMod q) = lam * (T.sum : ZMod q) := by
  induction T using Multiset.induction_on with
  | empty => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ruzsaRepresentativeSum]
  | @cons a T ih =>
      rw [show ruzsaRepresentativeSum q lam (a ::ₘ T) =
        ruzsaRepresentative q lam a + ruzsaRepresentativeSum q lam T by
          simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ruzsaRepresentativeSum]]
      rw [Nat.cast_add, ruzsaRepresentative_cast, ih, Multiset.sum_cons,
        Int.cast_add]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaModelMap_sum (q M : ℕ) [NeZero q] [NeZero M]
    (lam : ZMod q) (T : Multiset ℤ) :
    (T.map (ruzsaModelMap q M lam)).sum =
      (ruzsaRepresentativeSum q lam T : ZMod M) := by
  induction T using Multiset.induction_on with
  | empty => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, ruzsaRepresentativeSum]
  | @cons a T ih =>
      simp only [ruzsaModelMap, ruzsaRepresentativeSum, Multiset.map_cons,
        Multiset.sum_cons, Nat.cast_add, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaBlockWidth_lt {q s : ℕ} (_hs : 0 < s) (hq : 2 * s < q) :
    s * (q / (2 * s) + 1) < q := by
  have hdiv := Nat.mul_div_le q (2 * s)
  have hhalf : 2 * (s * (q / (2 * s))) ≤ q := by
    simpa only [mul_assoc] using hdiv
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaRepresentativeSum_sub_cast (q : ℕ) [NeZero q]
    (lam : ZMod q) (T U : Multiset ℤ) :
    (((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U : ℤ) : ZMod q) =
      lam * ((T.sum - U.sum : ℤ) : ZMod q) := by
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    ruzsaRepresentativeSum_cast, ruzsaRepresentativeSum_cast, Int.cast_sub]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaModelMap_sum_eq_iff_dvd (q M : ℕ) [NeZero q] [NeZero M]
    (lam : ZMod q) (T U : Multiset ℤ) :
    (T.map (ruzsaModelMap q M lam)).sum =
        (U.map (ruzsaModelMap q M lam)).sum ↔
      (M : ℤ) ∣ ((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U) := by
  rw [ruzsaModelMap_sum, ruzsaModelMap_sum]
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h, sub_self]
  · intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr h
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zmod_val_eq_natAbs_of_nonneg {q : ℕ} [NeZero q]
    {y : ℤ} {z : ZMod q} (hy : 0 ≤ y) (hyq : y.natAbs < q)
    (hcast : (y : ZMod q) = z) : z.val = y.natAbs := by
  have hycoe : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
  have hcastNat : (y.natAbs : ZMod q) = z := by
    rw [← hcast]
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using congrArg (fun t : ℤ => (t : ZMod q)) hycoe
  rw [← hcastNat, ZMod.val_natCast_of_lt hyq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma int_natAbs_lt_of_neg_lt_and_lt {y : ℤ} {B : ℕ}
    (hlo : -(B : ℤ) < y) (hhi : y < B) : y.natAbs < B := by
  by_cases hy : 0 ≤ y
  · have hcast : (y.natAbs : ℤ) < B := by
      rw [Int.natAbs_of_nonneg hy]
      exact hhi
    exact_mod_cast hcast
  · have hyneg : 0 ≤ -y := by omega
    have hcast : ((-y).natAbs : ℤ) < B := by
      rw [Int.natAbs_of_nonneg hyneg]
      omega
    rw [Int.natAbs_neg] at hcast
    exact_mod_cast hcast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsaModelMap_multiset_sum_eq_iff
    {A : Finset ℤ} {s M q c : ℕ} [NeZero q] [NeZero M]
    (lam : ZMod q) (hs : 0 < s) (hq : 2 * s < q)
    (hmono : ∀ a ∈ A, ruzsaColor q s lam a = c)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (M ∣ (lam * (x : ZMod q)).val))
    {T U : Multiset ℤ}
    (hTA : ∀ x ∈ T, x ∈ A) (hUA : ∀ x ∈ U, x ∈ A)
    (hTcard : T.card = s) (hUcard : U.card = s) :
    (T.map (ruzsaModelMap q M lam)).sum =
        (U.map (ruzsaModelMap q M lam)).sum ↔ T.sum = U.sum := by
  have hTsum : T.sum ∈ s • A := by
    simpa only [hTcard] using multiset_sum_mem_nsmul A hTA
  have hUsum : U.sum ∈ s • A := by
    simpa only [hUcard] using multiset_sum_mem_nsmul A hUA
  have hTUmem : T.sum - U.sum ∈ s • A - s • A :=
    Finset.mem_sub.mpr ⟨T.sum, hTsum, U.sum, hUsum, rfl⟩
  have hUTmem : U.sum - T.sum ∈ s • A - s • A :=
    Finset.mem_sub.mpr ⟨U.sum, hUsum, T.sum, hTsum, rfl⟩
  have hshort := ruzsaRepresentativeSum_sub_abs_lt lam hTcard hUcard hs
    (fun x hx => hmono x (hTA x hx)) (fun x hx => hmono x (hUA x hx))
  have hwidth := ruzsaBlockWidth_lt hs hq
  have hsmall :
      (((ruzsaRepresentativeSum q lam T : ℤ) -
          ruzsaRepresentativeSum q lam U : ℤ)).natAbs < q := by
    have hwidthZ : ((s * (q / (2 * s) + 1) : ℕ) : ℤ) < q := by
      exact_mod_cast hwidth
    apply int_natAbs_lt_of_neg_lt_and_lt
    · exact (by omega : -(q : ℤ) <
        -((s * (q / (2 * s) + 1) : ℕ) : ℤ)).trans hshort.2
    · exact hshort.1.trans hwidthZ
  constructor
  · intro hmap
    by_contra hsum
    have hx : T.sum - U.sum ≠ 0 := sub_ne_zero.mpr hsum
    by_cases hy : 0 ≤ (ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U
    · have hdiv : (M : ℤ) ∣
          ((ruzsaRepresentativeSum q lam T : ℤ) -
            ruzsaRepresentativeSum q lam U) :=
        (ruzsaModelMap_sum_eq_iff_dvd q M lam T U).mp hmap
      have hdivNat : M ∣ (((ruzsaRepresentativeSum q lam T : ℤ) -
          ruzsaRepresentativeSum q lam U : ℤ)).natAbs :=
        Int.natCast_dvd.mp hdiv
      have hval : (lam * ((T.sum - U.sum : ℤ) : ZMod q)).val =
          (((ruzsaRepresentativeSum q lam T : ℤ) -
            ruzsaRepresentativeSum q lam U : ℤ)).natAbs := by
        apply zmod_val_eq_natAbs_of_nonneg hy hsmall
        exact ruzsaRepresentativeSum_sub_cast q lam T U
      exact hgood (T.sum - U.sum) hTUmem hx (by rwa [hval])
    · have hswapNonneg : 0 ≤ (ruzsaRepresentativeSum q lam U : ℤ) -
          ruzsaRepresentativeSum q lam T := by omega
      have hswapShort := ruzsaRepresentativeSum_sub_abs_lt lam hUcard hTcard hs
        (fun x hx => hmono x (hUA x hx)) (fun x hx => hmono x (hTA x hx))
      have hswapSmall :
          (((ruzsaRepresentativeSum q lam U : ℤ) -
            ruzsaRepresentativeSum q lam T : ℤ)).natAbs < q := by
        have hwidthZ : ((s * (q / (2 * s) + 1) : ℕ) : ℤ) < q := by
          exact_mod_cast hwidth
        apply int_natAbs_lt_of_neg_lt_and_lt
        · exact (by omega : -(q : ℤ) <
            -((s * (q / (2 * s) + 1) : ℕ) : ℤ)).trans hswapShort.2
        · exact hswapShort.1.trans hwidthZ
      have hdiv : (M : ℤ) ∣
          ((ruzsaRepresentativeSum q lam U : ℤ) -
            ruzsaRepresentativeSum q lam T) :=
        (ruzsaModelMap_sum_eq_iff_dvd q M lam U T).mp hmap.symm
      have hdivNat : M ∣ (((ruzsaRepresentativeSum q lam U : ℤ) -
          ruzsaRepresentativeSum q lam T : ℤ)).natAbs :=
        Int.natCast_dvd.mp hdiv
      have hval : (lam * ((U.sum - T.sum : ℤ) : ZMod q)).val =
          (((ruzsaRepresentativeSum q lam U : ℤ) -
            ruzsaRepresentativeSum q lam T : ℤ)).natAbs := by
        apply zmod_val_eq_natAbs_of_nonneg hswapNonneg hswapSmall
        exact ruzsaRepresentativeSum_sub_cast q lam U T
      have hx' : U.sum - T.sum ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
      exact hgood (U.sum - T.sum) hUTmem hx' (by rwa [hval])
  · intro hsum
    have hcast : ((((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U : ℤ) : ZMod q)) = 0 := by
      rw [ruzsaRepresentativeSum_sub_cast, hsum, sub_self, Int.cast_zero, mul_zero]
    have hdiv : (q : ℤ) ∣ ((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have hzero : (ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      simpa only [Int.natAbs_natCast] using hsmall
    have hrepeq : ruzsaRepresentativeSum q lam T =
        ruzsaRepresentativeSum q lam U := by omega
    rw [ruzsaModelMap_sum, ruzsaModelMap_sum, hrepeq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAddFreimanIso_ruzsaModelMap
    {A : Finset ℤ} {s M q c : ℕ} [NeZero q] [NeZero M]
    (lam : ZMod q) (hs : 0 < s) (hq : 2 * s < q)
    (hmono : ∀ a ∈ A, ruzsaColor q s lam a = c)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (M ∣ (lam * (x : ZMod q)).val)) :
    IsAddFreimanIso s (A : Set ℤ)
      (A.image (ruzsaModelMap q M lam) : Set (ZMod M))
      (ruzsaModelMap q M lam) := by
  let f := ruzsaModelMap q M lam
  have hrel {T U : Multiset ℤ}
      (hTA : ∀ x ∈ T, x ∈ A) (hUA : ∀ x ∈ U, x ∈ A)
      (hTcard : T.card = s) (hUcard : U.card = s) :
      (T.map f).sum = (U.map f).sum ↔ T.sum = U.sum :=
    ruzsaModelMap_multiset_sum_eq_iff lam hs hq hmono hgood
      hTA hUA hTcard hUcard
  have hinj : Set.InjOn f (A : Set ℤ) := by
    intro a ha b hb hab
    have hrepl := hrel
      (T := Multiset.replicate s a) (U := Multiset.replicate s b)
      (by intro x hx; simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Multiset.eq_of_mem_replicate hx] using ha)
      (by intro x hx; simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Multiset.eq_of_mem_replicate hx] using hb)
      (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
    have hsum := hrepl.mp (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, f, hab])
    simp only [Multiset.sum_replicate, nsmul_eq_mul] at hsum
    have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
    nlinarith
  refine ⟨⟨?_, hinj, ?_⟩, ?_⟩
  · intro a ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_coe.mp ha, rfl⟩)
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro T U hTA hUA hTcard hUcard
    apply hrel
    · intro x hx
      exact Finset.mem_coe.mp (hTA hx)
    · intro x hx
      exact Finset.mem_coe.mp (hUA hx)
    · exact hTcard
    · exact hUcard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_nonempty_large_color_fiber_mul {A : Finset ℤ} {k : ℕ}
    (hA : A.Nonempty) (hk : 0 < k) (f : ℤ → ℕ)
    (hf : ∀ a ∈ A, f a < k) :
    ∃ c < k, let B := A.filter fun a => f a = c
      B.Nonempty ∧ A.card ≤ k * B.card := by
  classical
  let n := (A.card - 1) / k
  have hApos : 0 < A.card := Finset.card_pos.mpr hA
  have hkn : k * n < A.card := by
    have hle : k * n ≤ A.card - 1 := by
      simpa only [n] using Nat.mul_div_le (A.card - 1) k
    omega
  obtain ⟨c, hc, hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := A) (t := Finset.range k) (f := f)
      (fun a ha => Finset.mem_range.mpr (hf a ha)) (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using hkn)
  refine ⟨c, Finset.mem_range.mp hc, ?_⟩
  dsimp
  have hceil : A.card - 1 < k * (n + 1) := by
    simpa only [n] using Nat.lt_mul_div_succ (A.card - 1) hk
  have hmul : k * (n + 1) ≤
      k * (A.filter fun a => f a = c).card := by
    exact Nat.mul_le_mul_left k (by omega)
  constructor
  · exact Finset.card_pos.mp ((Nat.zero_le n).trans_lt hcard)
  · have hpred : A.card - 1 + 1 = A.card :=
      Nat.sub_one_add_one hApos.ne'
    have hlt : A.card - 1 <
        k * (A.filter fun a => f a = c).card := hceil.trans_le hmul
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_large_cyclic_freiman_model (A : Finset ℤ) (s : ℕ)
    (hA : A.Nonempty) (hs : 0 < s) :
    let D := s • A - s • A
    ∃ (A' : Finset ℤ) (B : Finset (ZMod (2 * D.card)))
      (f : ℤ → ZMod (2 * D.card)),
      A'.Nonempty ∧ A' ⊆ A ∧ A.card ≤ (2 * s) * A'.card ∧
        B = A'.image f ∧ IsAddFreimanIso s (A' : Set ℤ) (B : Set _) f := by
  classical
  let D := s • A - s • A
  have hD : D.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    have hsum : (Multiset.replicate s a).sum ∈ s • A := by
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using multiset_sum_mem_nsmul A (T := Multiset.replicate s a)
        (by intro x hx; simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Multiset.eq_of_mem_replicate hx] using ha)
    exact ⟨0, Finset.mem_sub.mpr ⟨_, hsum, _, hsum, sub_self _⟩⟩
  have hDcard : 0 < D.card := Finset.card_pos.mpr hD
  let R := D.sup Int.natAbs
  let K := max (max (4 * D.card) (2 * s)) R + 1
  obtain ⟨q, hKq, hqPrime⟩ := Nat.exists_infinite_primes K
  have h4q : 4 * D.card < q := by
    dsimp [K] at hKq
    omega
  have h2sq : 2 * s < q := by
    dsimp [K] at hKq
    omega
  have hRq : R < q := by
    dsimp [K] at hKq
    omega
  let : Fact q.Prime := ⟨hqPrime⟩
  let : NeZero q := ⟨hqPrime.ne_zero⟩
  obtain ⟨lam, hlam, hgood⟩ := exists_good_multiplier
    (D := D) (N := D.card) (q := q) hDcard le_rfl
    (fun x hx => (Finset.le_sup hx).trans_lt hRq) h4q
  obtain ⟨c, hc, hfiber⟩ :=
    exists_nonempty_large_color_fiber_mul hA (by omega)
      (ruzsaColor q s lam) (fun a _ha => ruzsaColor_lt lam hs h2sq a)
  let A' := A.filter fun a => ruzsaColor q s lam a = c
  have hA'ne : A'.Nonempty := hfiber.1
  have hA'card : A.card ≤ (2 * s) * A'.card := hfiber.2
  have hA'sub : A' ⊆ A := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hmono : ∀ a ∈ A', ruzsaColor q s lam a = c := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  have hsumSub : s • A' ⊆ s • A := by
    exact nsmul_le_nsmul_right hA'sub s
  have hdiffSub : s • A' - s • A' ⊆ D := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
    exact Finset.mem_sub.mpr ⟨u, hsumSub hu, v, hsumSub hv, rfl⟩
  have hgood' : ∀ x ∈ s • A' - s • A', x ≠ 0 →
      ¬ (2 * D.card ∣ (lam * (x : ZMod q)).val) := by
    intro x hx hx0
    exact hgood x (hdiffSub hx) hx0
  have hM : 0 < 2 * D.card := by omega
  let : NeZero (2 * D.card) := ⟨hM.ne'⟩
  let f : ℤ → ZMod (2 * D.card) := ruzsaModelMap q (2 * D.card) lam
  let B := A'.image f
  refine ⟨A', B, f, hA'ne, hA'sub, hA'card, rfl, ?_⟩
  exact isAddFreimanIso_ruzsaModelMap lam hs h2sq hmono hgood'
end Erdos3.FreimanModel
end
section
open scoped BigOperators Pointwise
namespace Erdos3.FreimanModel
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure FourfoldPresentation (β : Type*) where
  pos₁ : β
  pos₂ : β
  neg₁ : β
  neg₂ : β
namespace FourfoldPresentation
variable {β : Type*} [AddCommGroup β]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eval (p : FourfoldPresentation β) : β :=
  p.pos₁ + p.pos₂ - p.neg₁ - p.neg₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Mem (B : Finset β) (p : FourfoldPresentation β) : Prop :=
  p.pos₁ ∈ B ∧ p.pos₂ ∈ B ∧ p.neg₁ ∈ B ∧ p.neg₂ ∈ B
end FourfoldPresentation
variable {α β : Type*} [AddCommGroup α] [AddCommGroup β]
  [DecidableEq β]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_two_nsmul_sub_two_nsmul_iff
    {B : Finset β} {x : β} :
    x ∈ 2 • B - 2 • B ↔
      ∃ p : FourfoldPresentation β,
        p.Mem B ∧ p.eval = x := by
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_sub.mp hx
    rw [show 2 • B = B + B by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, two_nsmul]] at hu hv
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hu
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_add.mp hv
    refine ⟨⟨a, b, c, d⟩, ⟨ha, hb, hc, hd⟩, ?_⟩
    dsimp only [FourfoldPresentation.eval]
    rw [← huv, ← hab, ← hcd]
    abel
  · rintro ⟨p, hp, rfl⟩
    apply Finset.mem_sub.mpr
    refine ⟨p.pos₁ + p.pos₂, ?_, p.neg₁ + p.neg₂, ?_, ?_⟩
    · rw [show 2 • B = B + B by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, two_nsmul]]
      exact Finset.mem_add.mpr ⟨p.pos₁, hp.1, p.pos₂, hp.2.1, rfl⟩
    · rw [show 2 • B = B + B by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, two_nsmul]]
      exact Finset.mem_add.mpr ⟨p.neg₁, hp.2.2.1, p.neg₂, hp.2.2.2, rfl⟩
    · dsimp only [FourfoldPresentation.eval]
      abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def defaultFourfoldPresentation (B : Finset β)
    (hB : B.Nonempty) : FourfoldPresentation β :=
  let b := Classical.choose hB
  ⟨b, b, b, b⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def selectedFourfoldPresentation (B : Finset β)
    (hB : B.Nonempty) (x : β) : FourfoldPresentation β := by
  classical
  exact if hx : ∃ p : FourfoldPresentation β, p.Mem B ∧ p.eval = x then
      Classical.choose hx
    else defaultFourfoldPresentation B hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma selectedFourfoldPresentation_spec (B : Finset β)
    (hB : B.Nonempty) {x : β} (hx : x ∈ 2 • B - 2 • B) :
    (selectedFourfoldPresentation B hB x).Mem B ∧
      (selectedFourfoldPresentation B hB x).eval = x := by
  have hex := mem_two_nsmul_sub_two_nsmul_iff.mp hx
  simp only [selectedFourfoldPresentation, dite_eq_left hex]
  exact Classical.choose_spec hex
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourfoldMapValue (g : β → α) (p : FourfoldPresentation β) : α :=
  g p.pos₁ + g p.pos₂ - g p.neg₁ - g p.neg₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourfold_sub_eq_iff_cross_add {G : Type*} [AddCommGroup G]
    (a b c d e f g h : G) :
    a + b - c - d = e + f - g - h ↔
      a + b + g + h = e + f + c + d := by
  constructor
  · intro heq
    calc
      a + b + g + h = (a + b - c - d) + (c + d + g + h) := by abel
      _ = (e + f - g - h) + (c + d + g + h) := by rw [heq]
      _ = e + f + c + d := by abel
  · intro heq
    calc
      a + b - c - d =
          (a + b + g + h) - (c + d + g + h) := by abel
      _ = (e + f + c + d) - (c + d + g + h) := by rw [heq]
      _ = e + f - g - h := by abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add_fourfold_sub_eq_iff_cross_add {G : Type*} [AddCommGroup G]
    (a₁ a₂ c₁ c₂ b₁ b₂ d₁ d₂
      e₁ e₂ g₁ g₂ f₁ f₂ h₁ h₂ : G) :
    (a₁ + a₂ - c₁ - c₂) + (b₁ + b₂ - d₁ - d₂) =
        (e₁ + e₂ - g₁ - g₂) + (f₁ + f₂ - h₁ - h₂) ↔
      a₁ + a₂ + b₁ + b₂ + g₁ + g₂ + h₁ + h₂ =
        e₁ + e₂ + f₁ + f₂ + c₁ + c₂ + d₁ + d₂ := by
  constructor
  · intro heq
    calc
      a₁ + a₂ + b₁ + b₂ + g₁ + g₂ + h₁ + h₂ =
          ((a₁ + a₂ - c₁ - c₂) + (b₁ + b₂ - d₁ - d₂)) +
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by abel
      _ = ((e₁ + e₂ - g₁ - g₂) + (f₁ + f₂ - h₁ - h₂)) +
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by rw [heq]
      _ = e₁ + e₂ + f₁ + f₂ + c₁ + c₂ + d₁ + d₂ := by abel
  · intro heq
    calc
      (a₁ + a₂ - c₁ - c₂) + (b₁ + b₂ - d₁ - d₂) =
          (a₁ + a₂ + b₁ + b₂ + g₁ + g₂ + h₁ + h₂) -
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by abel
      _ = (e₁ + e₂ + f₁ + f₂ + c₁ + c₂ + d₁ + d₂) -
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by rw [heq]
      _ = (e₁ + e₂ - g₁ - g₂) + (f₁ + f₂ - h₁ - h₂) := by abel
omit [DecidableEq β] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fourfoldMapValue_eq_iff_eval_eq
    {A : Set α} {B : Finset β} {g : β → α}
    (hg : IsAddFreimanIso 4 (B : Set β) A g)
    {p r : FourfoldPresentation β} (hp : p.Mem B) (hr : r.Mem B) :
    fourfoldMapValue g p = fourfoldMapValue g r ↔ p.eval = r.eval := by
  let s : Multiset β :=
    p.pos₁ ::ₘ p.pos₂ ::ₘ r.neg₁ ::ₘ r.neg₂ ::ₘ 0
  let t : Multiset β :=
    r.pos₁ ::ₘ r.pos₂ ::ₘ p.neg₁ ::ₘ p.neg₂ ::ₘ 0
  have hsB : ∀ ⦃x⦄, x ∈ s → x ∈ (B : Set β) := by
    intro x hx
    simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hr.2.2.1, hr.2.2.2]
  have htB : ∀ ⦃x⦄, x ∈ t → x ∈ (B : Set β) := by
    intro x hx
    simp only [t, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hr.1, hr.2.1, hp.2.2.1, hp.2.2.2]
  have hrel := hg.map_sum_eq_map_sum hsB htB (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, s]) (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, t])
  have hs : s.sum = p.pos₁ + p.pos₂ + r.neg₁ + r.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, s]
    abel
  have ht : t.sum = r.pos₁ + r.pos₂ + p.neg₁ + p.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, t]
    abel
  have hgs : (s.map g).sum =
      g p.pos₁ + g p.pos₂ + g r.neg₁ + g r.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, s]
    abel
  have hgt : (t.map g).sum =
      g r.pos₁ + g r.pos₂ + g p.neg₁ + g p.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, t]
    abel
  rw [hs, ht, hgs, hgt] at hrel
  exact (fourfold_sub_eq_iff_cross_add
    (g p.pos₁) (g p.pos₂) (g p.neg₁) (g p.neg₂)
    (g r.pos₁) (g r.pos₂) (g r.neg₁) (g r.neg₂)).trans
      (hrel.trans (fourfold_sub_eq_iff_cross_add
        p.pos₁ p.pos₂ p.neg₁ p.neg₂ r.pos₁ r.pos₂ r.neg₁ r.neg₂).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def freimanFourfoldLift (B : Finset β) (hB : B.Nonempty)
    (g : β → α) (x : β) : α :=
  fourfoldMapValue g (selectedFourfoldPresentation B hB x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma freimanFourfoldLift_eq_of_presentation
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 4 (B : Set β) A g)
    {x : β} (hx : x ∈ 2 • B - 2 • B)
    {p : FourfoldPresentation β} (hp : p.Mem B) (hpx : p.eval = x) :
    freimanFourfoldLift B hB g x = fourfoldMapValue g p := by
  have hs := selectedFourfoldPresentation_spec B hB hx
  apply (fourfoldMapValue_eq_iff_eval_eq hg hs.1 hp).mpr
  exact hs.2.trans hpx.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma freimanFourfoldLift_mem_two_nsmul_sub_two_nsmul [DecidableEq α]
    {A : Finset α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : Set.MapsTo g (B : Set β) (A : Set α))
    {x : β} (hx : x ∈ 2 • B - 2 • B) :
    freimanFourfoldLift B hB g x ∈ 2 • A - 2 • A := by
  let p := selectedFourfoldPresentation B hB x
  have hp := selectedFourfoldPresentation_spec B hB hx
  rw [mem_two_nsmul_sub_two_nsmul_iff]
  refine ⟨⟨g p.pos₁, g p.pos₂, g p.neg₁, g p.neg₂⟩, ?_, rfl⟩
  exact ⟨hg hp.1.1, hg hp.1.2.1, hg hp.1.2.2.1, hg hp.1.2.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem freimanFourfoldLift_injOn
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 4 (B : Set β) A g) :
    Set.InjOn (freimanFourfoldLift B hB g) (2 • B - 2 • B : Finset β) := by
  intro x hx y hy hxy
  have hsx := selectedFourfoldPresentation_spec B hB hx
  have hsy := selectedFourfoldPresentation_spec B hB hy
  have heval := (fourfoldMapValue_eq_iff_eval_eq hg hsx.1 hsy.1).mp hxy
  rw [hsx.2, hsy.2] at heval
  exact heval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma freimanFourfoldLift_add_eq_add
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 8 (B : Set β) A g)
    {x y z w : β}
    (hx : x ∈ 2 • B - 2 • B) (hy : y ∈ 2 • B - 2 • B)
    (hz : z ∈ 2 • B - 2 • B) (hw : w ∈ 2 • B - 2 • B) :
    freimanFourfoldLift B hB g x + freimanFourfoldLift B hB g y =
        freimanFourfoldLift B hB g z + freimanFourfoldLift B hB g w ↔
      x + y = z + w := by
  let px := selectedFourfoldPresentation B hB x
  let py := selectedFourfoldPresentation B hB y
  let pz := selectedFourfoldPresentation B hB z
  let pw := selectedFourfoldPresentation B hB w
  have hpx := selectedFourfoldPresentation_spec B hB hx
  have hpy := selectedFourfoldPresentation_spec B hB hy
  have hpz := selectedFourfoldPresentation_spec B hB hz
  have hpw := selectedFourfoldPresentation_spec B hB hw
  let s : Multiset β := px.pos₁ ::ₘ px.pos₂ ::ₘ py.pos₁ ::ₘ py.pos₂ ::ₘ
    pz.neg₁ ::ₘ pz.neg₂ ::ₘ pw.neg₁ ::ₘ pw.neg₂ ::ₘ 0
  let t : Multiset β := pz.pos₁ ::ₘ pz.pos₂ ::ₘ pw.pos₁ ::ₘ pw.pos₂ ::ₘ
    px.neg₁ ::ₘ px.neg₂ ::ₘ py.neg₁ ::ₘ py.neg₂ ::ₘ 0
  have hsB : ∀ ⦃a⦄, a ∈ s → a ∈ (B : Set β) := by
    intro a ha
    simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hpx.1.1, hpx.1.2.1, hpy.1.1, hpy.1.2.1,
      hpz.1.2.2.1, hpz.1.2.2.2, hpw.1.2.2.1, hpw.1.2.2.2]
  have htB : ∀ ⦃a⦄, a ∈ t → a ∈ (B : Set β) := by
    intro a ha
    simp only [t, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hpz.1.1, hpz.1.2.1, hpw.1.1, hpw.1.2.1,
      hpx.1.2.2.1, hpx.1.2.2.2, hpy.1.2.2.1, hpy.1.2.2.2]
  have hrel := hg.map_sum_eq_map_sum hsB htB (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, s]) (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, t])
  have hs : s.sum = px.pos₁ + px.pos₂ + py.pos₁ + py.pos₂ +
      pz.neg₁ + pz.neg₂ + pw.neg₁ + pw.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, s]
    abel
  have ht : t.sum = pz.pos₁ + pz.pos₂ + pw.pos₁ + pw.pos₂ +
      px.neg₁ + px.neg₂ + py.neg₁ + py.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, t]
    abel
  have hgs : (s.map g).sum =
      g px.pos₁ + g px.pos₂ + g py.pos₁ + g py.pos₂ +
        g pz.neg₁ + g pz.neg₂ + g pw.neg₁ + g pw.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, s]
    abel
  have hgt : (t.map g).sum =
      g pz.pos₁ + g pz.pos₂ + g pw.pos₁ + g pw.pos₂ +
        g px.neg₁ + g px.neg₂ + g py.neg₁ + g py.neg₂ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, t]
    abel
  rw [hs, ht, hgs, hgt] at hrel
  have hmapCross := add_fourfold_sub_eq_iff_cross_add
    (g px.pos₁) (g px.pos₂) (g px.neg₁) (g px.neg₂)
    (g py.pos₁) (g py.pos₂) (g py.neg₁) (g py.neg₂)
    (g pz.pos₁) (g pz.pos₂) (g pz.neg₁) (g pz.neg₂)
    (g pw.pos₁) (g pw.pos₂) (g pw.neg₁) (g pw.neg₂)
  have horiginalCross := add_fourfold_sub_eq_iff_cross_add
    px.pos₁ px.pos₂ px.neg₁ px.neg₂ py.pos₁ py.pos₂ py.neg₁ py.neg₂
    pz.pos₁ pz.pos₂ pz.neg₁ pz.neg₂ pw.pos₁ pw.pos₂ pw.neg₁ pw.neg₂
  have hvalues :
      px.eval + py.eval = pz.eval + pw.eval ↔ x + y = z + w := by
    rw [hpx.2, hpy.2, hpz.2, hpw.2]
  exact hmapCross.trans (hrel.trans (horiginalCross.symm.trans hvalues))
end
end Erdos3.FreimanModel
end
section
namespace Erdos3.FreimanModel
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_fourfold_lift_of_eight_iso {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (A : Finset G) (B : Finset H) (hB : B.Nonempty) (f : G → H)
    (hf : IsAddFreimanIso 8 (A : Set G) (B : Set H) f) :
    ∃ L : H → G,
      Set.MapsTo L (2 • B - 2 • B : Finset H) (2 • A - 2 • A : Finset G) ∧
      Set.InjOn L (2 • B - 2 • B : Finset H) ∧ L 0 = 0 ∧
      ∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B,
        ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
          L x + L y = L z + L w ↔ x + y = z + w := by
  classical
  let g := Function.invFunOn f (A : Set G)
  have hg : IsAddFreimanIso 8 (B : Set H) (A : Set G) g := hf.invFunOn
  have hg4 : IsAddFreimanIso 4 (B : Set H) (A : Set G) g := hg.mono (hmn := by decide)
  let L := freimanFourfoldLift B hB g
  refine ⟨L, ?_, freimanFourfoldLift_injOn hB hg4, ?_, ?_⟩
  · intro x hx
    exact freimanFourfoldLift_mem_two_nsmul_sub_two_nsmul hB hg.bijOn.mapsTo hx
  · obtain ⟨b, hb⟩ := hB.exists_mem
    let p : FourfoldPresentation H := ⟨b, b, b, b⟩
    have hp : p.Mem B := ⟨hb, hb, hb, hb⟩
    have hpx : p.eval = 0 := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, p, FourfoldPresentation.eval]
    have hz : (0 : H) ∈ 2 • B - 2 • B :=
      mem_two_nsmul_sub_two_nsmul_iff.mpr ⟨p, hp, hpx⟩
    change freimanFourfoldLift B hB g 0 = 0
    rw [freimanFourfoldLift_eq_of_presentation hB hg4 hz hp hpx]
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, fourfoldMapValue, p]
  · intro x hx y hy z hz w hw
    exact freimanFourfoldLift_add_eq_add hB hg hx hy hz hw
end Erdos3.FreimanModel
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem higher_difference_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ}
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) (m n : ℕ) :
    ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * A.card := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A m n
  have hreal : ((m • A - n • A).card : ℝ) ≤
      (((A - A).card : ℝ) / A.card) ^ (m + n) * A.card := by
    have hc := (NNRat.cast_le (K := ℝ)).mpr h
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow,
      NNRat.cast_div] using hc
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hratio : ((A - A).card : ℝ) / A.card ≤ K :=
    (div_le_iff₀ hcard).mpr hsmall
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hratio _) hcard.le)
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.FreimanModel
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dense_cyclic_model (A : Finset ℤ) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 < K) (hsmall : ((A - A).card : ℝ) ≤ K * A.card)
    (s : ℕ) (hs : 0 < s) :
    ∃ (N : ℕ) (A' : Finset ℤ) (B : Finset (ZMod N)) (f : ℤ → ZMod N),
      0 < N ∧ A'.Nonempty ∧ A' ⊆ A ∧ A.card ≤ (2 * s) * A'.card ∧
      B.Nonempty ∧ B = A'.image f ∧ B.card = A'.card ∧
      IsAddFreimanIso s (A' : Set ℤ) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card ∧
      (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  let D := s • A - s • A
  have hD : D.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    have hsum : (Multiset.replicate s a).sum ∈ s • A := by
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using multiset_sum_mem_nsmul A (T := Multiset.replicate s a)
        (by intro x hx; simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Multiset.eq_of_mem_replicate hx] using ha)
    exact ⟨0, Finset.mem_sub.mpr ⟨_, hsum, _, hsum, sub_self _⟩⟩
  have hN : 0 < 2 * D.card := Nat.mul_pos (by decide) hD.card_pos
  obtain ⟨A', B, f, hA'ne, hA'sub, hsize, hB, hf⟩ :=
    exists_large_cyclic_freiman_model A s hA hs
  have hBcard : B.card = A'.card := by
    rw [hB]
    exact Finset.card_image_of_injOn hf.bijOn.injOn
  have hBne : B.Nonempty := Finset.card_pos.mp (hBcard ▸ hA'ne.card_pos)
  have hDsize : (D.card : ℝ) ≤ K ^ (2 * s) * A.card := by
    simpa only [D, two_mul] using Erdos3.higher_difference_card_le A hA hsmall s s
  have hNsize : ((2 * D.card : ℕ) : ℝ) ≤ 2 * K ^ (2 * s) * A.card := by
    push_cast
    calc
      2 * (D.card : ℝ) ≤ 2 * (K ^ (2 * s) * A.card) :=
        mul_le_mul_of_nonneg_left hDsize (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
      _ = _ := by ring
  have hsizeR : (A.card : ℝ) ≤ (2 * (s : ℝ)) * B.card := by
    rw [hBcard]
    exact_mod_cast hsize
  have hmodelSize : ((2 * D.card : ℕ) : ℝ) ≤
      (4 * (s : ℝ) * K ^ (2 * s)) * B.card := by
    calc
      ((2 * D.card : ℕ) : ℝ) ≤ 2 * K ^ (2 * s) * A.card := hNsize
      _ ≤ 2 * K ^ (2 * s) * ((2 * (s : ℝ)) * B.card) :=
        mul_le_mul_of_nonneg_left hsizeR (by positivity)
      _ = _ := by ring
  have hdensity : (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤
      (B.card : ℝ) / (2 * D.card : ℕ) := by
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hmodelSize
  exact ⟨2 * D.card, A', B, f, hN, hA'ne, hA'sub, hsize, hBne, hB,
    hBcard, hf, hNsize, hdensity⟩
end Erdos3.FreimanModel
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.FreimanModel
open scoped BigOperators Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coordinatePolynomial (n : ℕ) : (Fin n → ℤ) →+ Polynomial ℤ where
  toFun x := ∑ i : Fin n, Polynomial.monomial (i : ℕ) (x i)
  map_zero' := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  map_add' x y := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinatePolynomial_coeff {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (coordinatePolynomial n x).coeff (i : ℕ) = x i := by
  change (∑ j : Fin n, Polynomial.monomial (j : ℕ) (x j)).coeff (i : ℕ) = x i
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  · intro j _ hji
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Polynomial.coeff_monomial, Fin.val_inj.ne.mpr hji]
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinatePolynomial_injective (n : ℕ) :
    Function.Injective (coordinatePolynomial n) := by
  intro x y h
  funext i
  simpa only [coordinatePolynomial_coeff] using
    congrArg (fun p : Polynomial ℤ => p.coeff (i : ℕ)) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_fin_integer_embedding {n : ℕ} (A : Finset (Fin n → ℤ)) :
    ∃ f : (Fin n → ℤ) →+ ℤ, Set.InjOn f (A : Set _) := by
  classical
  let P := coordinatePolynomial n
  let R := (A ×ˢ A).biUnion fun xy => (P xy.1 - P xy.2).roots.toFinset
  obtain ⟨t, ht⟩ := R.exists_notMem
  let f := (Polynomial.evalRingHom t).toAddMonoidHom.comp P
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hP : P x - P y ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (coordinatePolynomial_injective n h))
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  change (P x - P y).eval t = 0
  rw [Polynomial.eval_sub, sub_eq_zero]
  exact hxy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_integer_vector_embedding {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) : ∃ f : (I → ℤ) →+ ℤ, Set.InjOn f (A : Set _) := by
  classical
  let e := Fintype.equivFin I
  let r : (I → ℤ) →+ (Fin (Fintype.card I) → ℤ) :=
    { toFun := fun x j => x (e.symm j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    intro x y h
    funext i
    simpa only [r, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] using
      congrFun h (e i)
  obtain ⟨f, hf⟩ := exists_fin_integer_embedding (A.image r)
  refine ⟨f.comp r, ?_⟩
  intro x hx y hy hxy
  exact hr (hf (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (Finset.mem_image.mpr ⟨y, hy, rfl⟩) hxy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiset_sum_mem_iterated_sumset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) {T : Multiset G} (hT : ∀ x ∈ T, x ∈ A) :
    T.sum ∈ T.card • A := by
  induction T using Multiset.induction_on with
  | empty => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  | @cons a T ih =>
      rw [Multiset.card_cons, succ_nsmul, Finset.mem_add]
      refine ⟨T.sum, ih ?_, a, hT a (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]), ?_⟩
      · intro x hx
        exact hT x (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hx])
      · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAddFreimanIso_of_injOn_iterated_sums
    {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] [DecidableEq G] [DecidableEq H]
    (f : G →+ H) (A : Finset G) (s : ℕ) (hinj : Set.InjOn f (A : Set G))
    (hsinj : Set.InjOn f (s • A : Finset G)) :
    IsAddFreimanIso s (A : Set G) (A.image f : Set H) f := by
  refine ⟨⟨?_, hinj, ?_⟩, ?_⟩
  · intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · intro y hy
    exact Finset.mem_image.mp hy
  · intro T U hT hU hTc hUc
    rw [← map_multiset_sum, ← map_multiset_sum]
    have hTs : T.sum ∈ s • A := by
      simpa only [hTc] using multiset_sum_mem_iterated_sumset A (fun x hx => hT hx)
    have hUs : U.sum ∈ s • A := by
      simpa only [hUc] using multiset_sum_mem_iterated_sumset A (fun x hx => hU hx)
    exact ⟨fun h => hsinj hTs hUs h, congrArg f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_integer_freiman_embedding {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) (s : ℕ) :
    ∃ f : (I → ℤ) →+ ℤ, IsAddFreimanIso s (A : Set _)
      (A.image f : Set ℤ) f := by
  classical
  obtain ⟨f, hf⟩ := exists_integer_vector_embedding (A ∪ s • A)
  refine ⟨f, isAddFreimanIso_of_injOn_iterated_sums f A s ?_ ?_⟩
  · exact hf.mono (fun _ hx => Finset.mem_union_left _ hx)
  · exact hf.mono (fun _ hx => Finset.mem_union_right _ hx)
end Erdos3.FreimanModel
end
end OAI
end
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_plane_model (Z : Finset Plane) :
    ∃ (d : ℕ) (L : (Fin d → ℤ) →+ Plane) (X : Finset (Fin d → ℤ)),
      Function.Injective L ∧ X.image L = Z := by
  classical
  let V := Submodule.span ℤ (Z : Set Plane)
  let finiteV : Module.Finite ℤ V := Module.Finite.iff_fg.mpr ⟨Z,rfl⟩
  let torsionFreePlane : Module.IsTorsionFree ℤ Plane := Module.IsTorsionFree.trans ℝ
  let torsionFreeV : Module.IsTorsionFree ℤ V :=
    Subtype.val_injective.moduleIsTorsionFree V.subtype (fun _ _ => rfl)
  obtain ⟨d,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=V)
  let L : (Fin d → ℤ) →+ Plane := (V.subtype.comp b.equivFun.symm.toLinearMap).toAddMonoidHom
  have hL : Function.Injective L := Subtype.val_injective.comp b.equivFun.symm.injective
  let X := Z.attach.image (fun x => b.equivFun (⟨x.val,Submodule.subset_span x.prop⟩ : V))
  refine ⟨d,L,X,hL,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, L]
  intro hx
  let t : {y // y ∈ Z} := ⟨x,hx⟩
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_attach Z t),by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, L,t]⟩
end Diameter100.Scales
namespace OAI.Erdos3.FreimanModel
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dense_cyclic_model_of_integer_vectors {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) (s : ℕ) (hs : 0 < s) :
    ∃ (N : ℕ) (J : Finset (I → ℤ)) (B : Finset (ZMod N)) (f : (I → ℤ) → ZMod N),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧ A.card ≤ (2 * s) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso s (J : Set _) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card ∧
      (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  obtain ⟨e, he⟩ := exists_integer_freiman_embedding A s
  let X := A.image e
  have hX : X.Nonempty := hA.image e
  have hXcard : X.card = A.card := Finset.card_image_of_injOn he.bijOn.injOn
  have hXsmall : ((X - X).card : ℝ) ≤ K * X.card := by
    have hdiff : X - X = (A - A).image e := by
      ext z
      simp only [X, Finset.mem_sub, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, e.map_sub x y⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.map_sub x y).symm⟩
    rw [hdiff, hXcard]
    exact (show (((A - A).image e).card : ℝ) ≤ (A - A).card by
      exact_mod_cast Finset.card_image_le).trans hsmall
  obtain ⟨N, X', B, g, hN, hX'ne, hX'sub, hsize, hBne, hB, hBcard,
      hg, hNsize, hdensity⟩ := exists_dense_cyclic_model X hX hK hXsmall s hs
  let J := A.filter fun x => e x ∈ X'
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · rintro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'sub hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso s (J : Set _) (X' : Set ℤ) e := by
    apply he.subset hJA
    refine ⟨?_, he.bijOn.injOn.mono hJA, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn heJ.bijOn.injOn
  have hJne : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'ne.card_pos
  have hJsize : A.card ≤ (2 * s) * J.card := by
    simpa only [hXcard, hJcard] using hsize
  have hBimage : B = J.image (g ∘ e) := by
    rw [hB, ← hJimage, Finset.image_image]
  have hNsize' : (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card := by
    simpa only [hXcard] using hNsize
  exact ⟨N, J, B, g ∘ e, hN, hJne, hJA, hJsize, hBne, hBimage,
    hBcard.trans hJcard, hg.comp heJ, hNsize', hdensity⟩
end OAI.Erdos3.FreimanModel
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quasipoly_progressions_of_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbridge : ∀ {K : ℝ}, 1 ≤ K → ∀ Z : Finset Plane, Z.Nonempty → ((Z-Z).card:ℝ) ≤ K*Z.card →
      let p := Real.log (32*K^16)
      ∃ (d : ℕ) (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane),
        (d:ℝ) ≤ 2+b*(p+1)^4 ∧ Set.InjOn L (box N 1 : Set (Fin d → ℤ)) ∧ prog L N 1 ⊆ 2 • Z-2 • Z ∧
        Real.exp (-(a*(p+1)^8))*(Z.card:ℝ) ≤ 16*(prog L N 1).card) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ w : ℕ,
      2048 ≤ w ∧ 2*K^5 ≤ (w:ℝ) ∧ Progressions K w ∧ Real.log w ≤ C*(1+Real.log K)^8 := by
  let z := 17+Real.log 32
  let C := (a+b+10)*z^8+(Real.log 32768+Real.log 2+5)
  have hlog₁ : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hlog₂ : 0 ≤ Real.log 32768 := Real.log_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hlog₃ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hC : 1 ≤ C := by
    have hz : 1 ≤ z := by dsimp [z]; linarith
    have hp : 1 ≤ z^8 := one_le_pow₀ hz
    have hh := mul_le_mul (show (1:ℝ) ≤ a+b+10 by linarith) hp (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (by linarith : 0 ≤ a+b+10)
    dsimp only [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro K hK
  let p := Real.log (32*K^16)
  let e := a*(p+1)^8
  let q := (a+b+10)*(p+1)^8+Real.log (32768*K^5)
  let w := ⌈Real.exp q⌉₊
  have hp : 0 ≤ p := Real.log_nonneg (by
    have hh : 1 ≤ K^16 := one_le_pow₀ hK
    linarith only [hh])
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hK₅ : 1 ≤ K^5 := one_le_pow₀ hK
  have hp₁ : 1 ≤ p+1 := by linarith
  have hp₈ : 1 ≤ (p+1)^8 := one_le_pow₀ hp₁
  have hlogs : 0 ≤ Real.log (32768*K^5) := Real.log_nonneg (by linarith only [hK₅])
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq₁ : e+Real.log (32768*K^5) ≤ q := by
    dsimp only [q,e]
    have hab : a ≤ a+b+10 := by linarith only [hb]
    exact add_le_add (mul_le_mul_of_nonneg_right hab (pow_nonneg (by linarith only [hp] : 0 ≤ p+1) 8)) le_rfl
  have hwe : Real.exp q ≤ (w:ℝ) := Nat.le_ceil _
  have hw' : Real.exp e*(32768*K^5) ≤ (w:ℝ) := by
    rw [← Real.exp_log (by positivity : 0 < 32768*K^5),← Real.exp_add]
    exact (Real.exp_le_exp.mpr hq₁).trans hwe
  have he : 0 ≤ e := mul_nonneg ha.le (by positivity)
  have he₁ : 1 ≤ Real.exp e := Real.one_le_exp_iff.mpr he
  have hw₁ : 32768 ≤ (w:ℝ) := calc
    _ ≤ 32768*K^5 := by linarith only [hK₅]
    _ ≤ Real.exp e*(32768*K^5) := le_mul_of_one_le_left (by positivity) he₁
    _ ≤ _ := hw'
  have hw₂ : 2*K^5 ≤ (w:ℝ) := calc
    _ ≤ 32768*K^5 := by nlinarith only [hK₅]
    _ ≤ Real.exp e*(32768*K^5) := le_mul_of_one_le_left (by positivity) he₁
    _ ≤ _ := hw'
  have hw₀ : (0:ℝ) < w := (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0:ℝ) < 32768).trans_le hw₁
  have hqw : q ≤ Real.log w := (Real.le_log_iff_exp_le hw₀).mpr hwe
  refine ⟨w,by exact_mod_cast (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (2048:ℝ) ≤ 32768).trans hw₁,hw₂,?_,?_⟩
  · intro Z hZ hsmall
    obtain ⟨d,N,L,hr,hi,hs,hsize⟩ := hbridge hK Z hZ hsmall
    refine ⟨d,N,L,hr.trans (le_trans ?_ hqw),hi,hs,?_⟩
    · have hp₄ : (p+1)^4 ≤ (p+1)^8 := pow_le_pow_right₀ hp₁ (by decide)
      have h₁ := mul_le_mul_of_nonneg_left hp₄ hb.le
      have h₂ := mul_nonneg (show 0 ≤ a+8 by linarith) (show 0 ≤ (p+1)^8 by positivity)
      dsimp only [q]
      nlinarith only [hlogs,h₁,h₂,hp₈]
    · change Real.exp (-e)*(Z.card:ℝ) ≤ 16*(prog L N 1).card at hsize
      have hZ' : (Z.card:ℝ) ≤ (16*Real.exp e)*(prog L N 1).card := by
        rw [Real.exp_neg] at hsize
        have hh : (Z.card:ℝ)/Real.exp e ≤ 16*(prog L N 1).card := by
          simpa only [div_eq_mul_inv,mul_comm] using hsize
        exact ((div_le_iff₀ (Real.exp_pos e)).mp hh).trans_eq (by ring)
      have hwZ : K^5*(16*Real.exp e) ≤ (w:ℝ) := by
        have h₁ := mul_le_mul_of_nonneg_left
          (show 16*K^5 ≤ 32768*K^5 by nlinarith only [hK₅]) (Real.exp_pos e).le
        exact (show K^5*(16*Real.exp e) = Real.exp e*(16*K^5) by ring).le.trans (h₁.trans hw')
      calc
        _ ≤ K^5*((16*Real.exp e)*(prog L N 1).card) := mul_le_mul_of_nonneg_left hZ' (by positivity)
        _ = (K^5*(16*Real.exp e))*(prog L N 1).card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hwZ (Nat.cast_nonneg _)
  have hwupper : (w:ℝ) ≤ 2*Real.exp q :=
    (Nat.ceil_lt_add_one (Real.exp_pos q).le).le.trans (by linarith only [Real.one_le_exp_iff.mpr hq])
  have hlogw : Real.log w ≤ q+Real.log 2 := by
    refine (Real.log_le_log hw₀ hwupper).trans_eq ?_
    rw [Real.log_mul (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (2:ℝ) ≠ 0) (Real.exp_pos q).ne',Real.log_exp,add_comm]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hKlog : 1 ≤ 1+Real.log K := by linarith
  have hp' : p+1 ≤ z*(1+Real.log K) := by
    dsimp only [p,z]
    rw [Real.log_mul (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (32:ℝ) ≠ 0) (pow_ne_zero _ hK₀.ne'),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hlogK,mul_nonneg hlog₁ hlogK]
  have hp'' := pow_le_pow_left₀ (by linarith : 0 ≤ p+1) hp' 8
  rw [mul_pow] at hp''
  have hq' : q+Real.log 2 ≤ C*(1+Real.log K)^8 := by
    dsimp only [q,C]
    rw [Real.log_mul (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (32768:ℝ) ≠ 0) (pow_ne_zero _ hK₀.ne'),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hs₁ := mul_le_mul_of_nonneg_left hp'' (by positivity : 0 ≤ a+b+10)
    have hs₂ : Real.log 32768+5*Real.log K+Real.log 2 ≤ (Real.log 32768+Real.log 2+5)*(1+Real.log K) := by
      nlinarith only [mul_nonneg hlog₂ hlogK,mul_nonneg hlog₃ hlogK]
    have hs₃ : 1+Real.log K ≤ (1+Real.log K)^8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hKlog (by decide : 1 ≤ (8:ℕ))
    have hs₄ := mul_le_mul_of_nonneg_left hs₃ (show 0 ≤ Real.log 32768+Real.log 2+5 by linarith)
    calc
      _ = (a+b+10)*(p+1)^8+(Real.log 32768+5*Real.log K+Real.log 2) := by ring
      _ ≤ (a+b+10)*(z^8*(1+Real.log K)^8)+
          (Real.log 32768+Real.log 2+5)*(1+Real.log K)^8 := add_le_add hs₁ (hs₂.trans hs₄)
      _ = _ := by ring
  exact hlogw.trans hq'
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Classical Pointwise
open OAI.Erdos3.CyclicCrootSisask OAI.Erdos3.FreimanModel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plane_progression_from_cyclic {K : ℝ} (hK : 1 ≤ K)
    (Z : Finset Plane) (hZ : Z.Nonempty) (hsmall : ((Z-Z).card:ℝ) ≤ K*Z.card) :
    let p := Real.log (32*K^16)
    ∃ (d : ℕ) (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane),
      (d:ℝ) ≤ 2+quarticBogolyubovConstant*(p+1)^4 ∧
      Set.InjOn L (box N 1 : Set (Fin d → ℤ)) ∧ prog L N 1 ⊆ 2 • Z-2 • Z ∧
      Real.exp (-(quarticBogolyubovProgressionConstant*(p+1)^8))*(Z.card:ℝ) ≤ 16*(prog L N 1).card := by
  classical
  obtain ⟨n,T,X,hT,hX⟩ := integer_plane_model Z
  have hXne : X.Nonempty := Finset.image_nonempty.mp (hX.symm ▸ hZ)
  have hcard : X.card = Z.card := (Finset.card_image_of_injective _ hT).symm.trans (congrArg Finset.card hX)
  have hdiff : (X-X).image T = Z-Z := by
    rw [← hX]
    ext a
    simp only [Finset.mem_image,Finset.mem_sub]
    constructor
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨T x,⟨x,hx,rfl⟩,T y,⟨y,hy,rfl⟩,(T.map_sub x y).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x-y,⟨x,hx,y,hy,rfl⟩,T.map_sub x y⟩
  have hsmall' : ((X-X).card:ℝ) ≤ K*X.card := by
    rw [hcard,← Finset.card_image_of_injective (X-X) hT,hdiff]
    exact hsmall
  obtain ⟨q,A,B,f,hq,_hA,hAX,hAcard,hB,_hBeq,hBcard,hIso,_hNsize,hden⟩ :=
    exists_dense_cyclic_model_of_integer_vectors X hXne (lt_of_lt_of_le zero_lt_one hK) hsmall' 8 (by decide)
  let positiveModulus : NeZero q := ⟨hq.ne'⟩
  let p := Real.log (32*K^16)
  have hpos : 0 < 32*K^16 := by positivity
  have hp : 0 ≤ p := Real.log_nonneg (by
    have hk₁ : 1 ≤ K^16 := one_le_pow₀ hK
    linarith only [hk₁])
  have hexp : Real.exp (-p) = (32*K^16)⁻¹ := by dsimp [p]; rw [Real.exp_neg,Real.exp_log hpos]
  have hden' : Real.exp (-p)*q ≤ (B.card:ℝ) := by
    rw [hexp]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hq)).mp (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] at hden ⊢; exact hden)
  obtain ⟨Q,hQr,hQ,hQB,hQsize⟩ := exists_quartic_bogolyubov_progression B hp hden'
  obtain ⟨g,hmap,hinj,hzero,hadd⟩ := exists_fourfold_lift_of_eight_iso A B hB f hIso
  have hpair (x y z t : Q.Param) (h : Q.eval x + Q.eval y = Q.eval z + Q.eval t) :
      g (Q.eval x)+g (Q.eval y) = g (Q.eval z)+g (Q.eval t) :=
    (hadd _ (hQB (Q.eval_mem_carrier x)) _ (hQB (Q.eval_mem_carrier y))
      _ (hQB (Q.eval_mem_carrier z)) _ (hQB (Q.eval_mem_carrier t))).mpr h
  let Φ := Q.freimanHom g
  let L := T.comp Φ
  have hbox : box Q.radius 1 = Q.coefficientBox := by
    ext x
    simp only [mem_box,Q.mem_coefficientBox_iff_abs_le,Int.natCast_one,one_mul]
  have hΦ : Set.InjOn Φ (Q.coefficientBox : Set _) := Q.freimanHom_injOn hQ g (hinj.mono hQB) hzero hpair
  have hL : Set.InjOn L (box Q.radius 1 : Set _) := by
    rw [hbox]
    exact fun _ hx _ hy hxy => hΦ hx hy (hT hxy)
  have hPcard : (prog L Q.radius 1).card = Q.carrier.card := by
    calc
      _ = ((Q.coefficientBox.image Φ).image T).card := by
        simp only [prog,hbox,L,Finset.image_image]
        rfl
      _ = (Q.coefficientBox.image Φ).card := Finset.card_image_of_injective _ hT
      _ = (Q.carrier.image g).card := congrArg Finset.card (Q.image_freimanHom g hzero hpair)
      _ = _ := Finset.card_image_of_injOn (hinj.mono hQB)
  refine ⟨Q.rank,Q.radius,L,hQr,hL,?_,?_⟩
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    rw [hbox] at hk
    obtain ⟨x,rfl⟩ := Q.mem_coefficientBox.mp hk
    have hg := hmap (hQB (Q.eval_mem_carrier x))
    change T (Φ (Q.coeff x)) ∈ 2 • Z-2 • Z
    rw [Q.freimanHom_coeff g hzero hpair]
    obtain ⟨⟨a,b,c,d⟩,⟨ha,hb,hc,hd⟩,he⟩ := mem_two_nsmul_sub_two_nsmul_iff.mp hg
    have hm (k : Fin n → ℤ) (hk : k ∈ A) : T k ∈ Z :=
      hX ▸ Finset.mem_image_of_mem T (hAX hk)
    rw [← he]
    simp only [OAI.Erdos3.FreimanModel.FourfoldPresentation.eval,map_sub,map_add,two_nsmul]
    rw [sub_sub]
    exact Finset.sub_mem_sub (Finset.add_mem_add (hm a ha) (hm b hb)) (Finset.add_mem_add (hm c hc) (hm d hd))
  let m := Real.exp (-(quarticBogolyubovProgressionConstant*(p+1)^8))
  have hqcard : B.card ≤ q := by simpa only [ZMod.card] using Finset.card_le_univ B
  have hm : (Z.card:ℝ) ≤ 16*q := by
    rw [← hcard]
    exact_mod_cast hAcard.trans (Nat.mul_le_mul_left 16 (hBcard ▸ hqcard))
  change m*(Z.card:ℝ) ≤ 16*(prog L Q.radius 1).card
  rw [hPcard]
  calc
    _ ≤ m*(16*q) := mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = 16*(m*q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQsize (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quasipoly_progressions :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ w : ℕ,
      2048 ≤ w ∧ 2*K^5 ≤ (w:ℝ) ∧ Progressions K w ∧ Real.log w ≤ C*(1+Real.log K)^8 :=
  exists_quasipoly_progressions_of_bounds quarticBogolyubovProgressionConstant_pos
    quarticBogolyubovConstant_pos plane_progression_from_cyclic
end Diameter100.Scales
namespace Diameter100.Scales
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_quasipolynomial_scale {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n : ℝ in atTop, Real.exp (C*(1+Real.log (Real.log n))^k) ≤ n^ε := by
  let D := C*(2:ℝ)^k
  have hD : 0 < D := mul_pos hC (by positivity)
  have hlim := (Real.isLittleO_pow_log_id_atTop (n:=k)).def (div_pos hε hD)
  filter_upwards [Real.tendsto_log_atTop.eventually hlim,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
    eventually_gt_atTop (0:ℝ)] with n hn hlarge hn₀
  have hln : 0 < Real.log n := (Real.exp_pos _).trans_le hlarge
  have hlog : 1 ≤ Real.log (Real.log n) := (Real.le_log_iff_exp_le hln).mpr hlarge
  have hl : Real.log (Real.log n)^k ≤ (ε/D)*Real.log n := by
    simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg hln.le,
      abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log (Real.log n)) k)] at hn
    exact hn
  have hp : C*(1+Real.log (Real.log n))^k ≤ ε*Real.log n := calc
    _ ≤ C*(2*Real.log (Real.log n))^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) k) hC.le
    _ = D*Real.log (Real.log n)^k := by rw [mul_pow]; ring
    _ ≤ D*((ε/D)*Real.log n) := mul_le_mul_of_nonneg_left hl hD.le
    _ = _ := by field_simp
  rw [Real.rpow_def_of_pos hn₀,mul_comm (Real.log n) ε]
  exact Real.exp_le_exp.mpr hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_quasipolynomial_uniform {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (r k : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∀ {K w : ℝ}, 1 ≤ K → 0 < w → K ≤ (Real.log n)^r →
      Real.log w ≤ C*(1+Real.log K)^k → w ≤ n^ε := by
  have hc : 0 < C*((r:ℝ)+1)^k := by positivity
  filter_upwards [eventually_quasipolynomial_scale hc hε k,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn hlarge
  intro K w hK hw hbound hlog
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlogB : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlarge
  have hbound' := Real.log_le_log (lt_of_lt_of_le zero_lt_one hK) hbound
  rw [Real.log_pow] at hbound'
  have hs : 1+Real.log K ≤ ((r:ℝ)+1)*(1+Real.log (Real.log n)) := by
    nlinarith only [hbound',hlogB,show (0:ℝ) ≤ r from Nat.cast_nonneg r]
  have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlogK]) hs k) hC.le
  rw [mul_pow] at hs'
  have hw' : Real.log w ≤ (C*((r:ℝ)+1)^k)*(1+Real.log (Real.log n))^k :=
    (hlog.trans hs').trans_eq (by ring)
  exact ((Real.log_le_iff_le_exp hw).mp hw').trans hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem depthStride_lt_of_scale {w i : ℕ} (hw : 0 < w) (hi : 8*(w:ℝ)^3 < (2:ℝ)^i) :
    Directions.depthStride w < i := by
  have hbase : (2:ℝ)^Nat.log 2 w ≤ w := by exact_mod_cast Nat.pow_log_le_self 2 hw.ne'
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*(2:ℝ)^Nat.log 2 w by positivity)
    (mul_le_mul_of_nonneg_left hbase (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0:ℝ) ≤ 2)) 3
  have hu : (2:ℝ)^Directions.depthStride w ≤ 8*(w:ℝ)^3 := calc
    _ = ((2:ℝ)^(Nat.log 2 w+1))^3 := by rw [Directions.depthStride,Nat.mul_comm 3,pow_mul]
    _ = (2*(2:ℝ)^Nat.log 2 w)^3 := by
      rw [pow_succ (2:ℝ) (Nat.log 2 w),mul_comm ((2:ℝ)^Nat.log 2 w) (2:ℝ)]
    _ ≤ (2*(w:ℝ))^3 := h
    _ = _ := by ring
  by_contra! hh
  exact hi.not_ge ((pow_le_pow_right₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (1:ℝ) ≤ 2) hh).trans hu)
end Diameter100.Scales
namespace Diameter100.LocalList
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_le_power {P a b : ℝ} {m n : ℕ} (hP : 0 ≤ P)
    (ha : a ≤ P^m) (hb : b ≤ P^n) (hb₀ : 0 ≤ b) : a*b ≤ P^(m+n) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb₀ (pow_nonneg hP _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem powers_le {P x : ℝ} {m : ℕ} (hx₀ : 0 ≤ x) (hx : x ≤ P^m) (n : ℕ) :
    x^n ≤ P^(m*n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ hx₀ hx n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_le_power_succ {P a b : ℝ} {m : ℕ} (hP : 2 ≤ P)
    (ha : a ≤ P^m) (hb : b ≤ P^m) : a+b ≤ P^(m+1) := by
  rw [pow_succ]
  have hmul := mul_le_mul_of_nonneg_left hP (pow_nonneg (by linarith : 0 ≤ P) m)
  linarith only [ha,hb,hmul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem motion_losses_of_power {P R : ℝ} (hP : 2 ≤ P) (hr : 1 ≤ R) (hR : R ≤ P^7) :
    Direct.captureLoss R ≤ P^510 ∧ Direct.angleLoss R ≤ P^50000 := by
  have hp₀ : 0 ≤ P := by linarith
  have hp₁ : 1 ≤ P := by linarith
  have hr₀ : 0 ≤ R := by linarith
  have hc {x : ℝ} {m : ℕ} (hx : x ≤ (2:ℝ)^m) : x ≤ P^m :=
    hx.trans (pow_le_pow_left₀ (by norm_num) hP m)
  have hq : Direct.quotientLoss R ≤ P^476 := by
    unfold Direct.quotientLoss
    exact mul_le_power (m:=84) (n:=392) hp₀ (hc (by norm_num)) (powers_le hr₀ hR 56) (by positivity)
  have hq₀ : 0 ≤ Direct.quotientLoss R := by unfold Direct.quotientLoss; positivity
  have hcap : Direct.captureLoss R ≤ P^503 := by
    unfold Direct.captureLoss
    have h₁ : 64*R^3 ≤ P^27 := mul_le_power (m:=6) (n:=21) hp₀ (hc (by norm_num))
      (powers_le hr₀ hR 3) (by positivity)
    exact mul_le_power (m:=27) (n:=476) hp₀ h₁ hq hq₀
  have hcap₀ : 0 ≤ Direct.captureLoss R := by unfold Direct.captureLoss; positivity
  have hdir : Direct.dirLoss R ≤ P^44171 := by
    unfold Direct.dirLoss
    have h₁ : 8*Direct.quotientLoss R ≤ P^479 :=
      mul_le_power (m:=3) (n:=476) hp₀ (hc (by norm_num)) hq hq₀
    have h₂ : 256*Direct.quotientLoss R^2 ≤ P^960 := mul_le_power (m:=8) (n:=952) hp₀
      (hc (by norm_num)) (powers_le hq₀ hq 2) (sq_nonneg _)
    have h₃ : 8*Direct.quotientLoss R*(256*Direct.quotientLoss R^2)^11 ≤ P^11039 :=
      mul_le_power (m:=479) (n:=10560) hp₀ h₁ (powers_le (by positivity) h₂ 11) (by positivity)
    exact mul_le_power (m:=15) (n:=44156) hp₀ (hc (by norm_num))
      (powers_le (by positivity) h₃ 4) (by positivity)
  have hdir₀ : 0 ≤ Direct.dirLoss R := by unfold Direct.dirLoss; positivity
  have hdir' : 1+Direct.dirLoss R ≤ P^44172 := add_le_power_succ hP (one_le_pow₀ hp₁) hdir
  have hprod : Direct.captureLoss R*(1+Direct.dirLoss R) ≤ P^44675 :=
    mul_le_power (m:=503) (n:=44172) hp₀ hcap hdir' (by linarith)
  refine ⟨hcap.trans (pow_le_pow_right₀ hp₁ (by decide)), ?_⟩
  unfold Direct.angleLoss
  have h := add_le_power_succ hP (hR.trans (pow_le_pow_right₀ hp₁ (by decide : 7 ≤ 44675))) hprod
  exact h.trans (pow_le_pow_right₀ hp₁ (by decide))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem enlarged_list_parameter {P : ℝ} (hP : 2 ≤ P) :
    1 ≤ 2*P^2 ∧ 2*P^2 ≤ 2*(4*P)^2 ∧ 2*(4*P)^2 ≤ P^7 := by
  have hp₂ : (4:ℝ) ≤ P^2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hP 2
  have hpow : (32:ℝ) ≤ P^5 := by
    simpa only [show (2:ℝ)^5 = 32 by norm_num] using pow_le_pow_left₀ (by norm_num) hP 5
  refine ⟨by linarith, by nlinarith only [sq_nonneg P], ?_⟩
  calc
    _ = 32*P^2 := by ring
    _ ≤ P^5*P^2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = _ := by rw [← pow_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_ratio_le_floor {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊:ℝ) := by
  have hh := Nat.lt_floor_add_one x
  linarith only [hx,hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ceil_le_scale {P : ℝ} (hP : 2 ≤ P) (m : ℕ) : (⌈P^m⌉₊:ℝ) ≤ P^(m+1) := by
  have hp : 1 ≤ P^m := one_le_pow₀ (by linarith)
  have hm := Nat.ceil_lt_add_one (by positivity : 0 ≤ P^m)
  rw [pow_succ]
  exact hm.le.trans (by nlinarith only [hp,hP,mul_nonneg (by linarith : 0 ≤ P^m) (sub_nonneg.mpr hP)])
end Diameter100.LocalList

