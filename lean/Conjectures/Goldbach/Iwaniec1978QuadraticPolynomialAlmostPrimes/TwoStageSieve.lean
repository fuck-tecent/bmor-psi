import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.WellFactorableSieve
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.BilinearDispersionFinal

/-!
# Two-Stage Well-Factorable Sieve for Quadratic Polynomials

Connects `WellFactorableSieve` (`wfSum`, `wfG`, `greedy_split_list`, `sum_profile_eq_div_choose_bilinear`)
with `BilinearDispersionFinal.bilinear_dispersion_bound` and `MertensQuad` to establish:
1. Box rounding UP `boxRoundUp η p` with `p ≤ P_box p < (1 + 2 η) p` and `O(log z)` boxes,
2. Unified profile-dissected error bound `wfSum_bilinear_error_bound` (`O(X^{19999/20000})`),
3. Two-stage combination (`< z₀` fundamental lemma + `[z₀, z)` well-factorable sieve),
   producing `quad_lower_sieve_bound` and `quad_richert_prime_upper_sieve_bound`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Geometric box rounding UP: `boxRoundUp η p = ⌈(1 + η) ^ ⌈log p / log (1 + η)⌉₊⌉₊`. -/
def boxRoundUp (η : ℝ) (p : ℕ) : ℕ :=
  ⌈(1 + η) ^ (⌈Real.log (p : ℝ) / Real.log (1 + η)⌉₊)⌉₊

lemma log_one_add_ge_half {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    η / 2 ≤ Real.log (1 + η) := by
  have h1 : 0 < 1 + η := by linarith
  have hinv : -Real.log (1 + η) = Real.log (1 / (1 + η)) := by
    rw [Real.log_div one_ne_zero h1.ne', Real.log_one, zero_sub]
  have hle := Real.log_le_sub_one_of_pos (div_pos one_pos h1)
  have hsub : 1 / (1 + η) - 1 = -η / (1 + η) := by field_simp; ring
  have hden : η / 2 ≤ η / (1 + η) := by
    rw [div_le_div_iff₀ (by norm_num) h1]; nlinarith
  have hneg : -Real.log (1 + η) ≤ -η / (1 + η) := by linarith [hinv, hle, hsub]
  have hneg2 : -η / (1 + η) = -(η / (1 + η)) := by ring
  linarith

lemma boxRoundUp_ge {η : ℝ} (hη0 : 0 < η) {p : ℕ} (hp : 2 ≤ p) :
    p ≤ boxRoundUp η p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1η : (1 : ℝ) < 1 + η := by linarith
  have hlogη : 0 < Real.log (1 + η) := Real.log_pos h1η
  let k := ⌈Real.log (p : ℝ) / Real.log (1 + η)⌉₊
  have hk : Real.log (p : ℝ) / Real.log (1 + η) ≤ (k : ℝ) := Nat.le_ceil _
  have hmul : Real.log (p : ℝ) ≤ (k : ℝ) * Real.log (1 + η) := (div_le_iff₀ hlogη).mp hk
  have hexp : (p : ℝ) ≤ (1 + η) ^ k := by
    calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log (1 + η)) := Real.exp_le_exp.mpr hmul
      _ = (1 + η) ^ k := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  exact_mod_cast (hexp.trans (Nat.le_ceil _))

lemma boxRoundUp_lt {η : ℝ} (hη0 : 0 < η) {p : ℕ} (hp : 2 ≤ p) (hηp : 1 ≤ η * (p : ℝ)) :
    (boxRoundUp η p : ℝ) < (1 + 2 * η) * (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1η : (1 : ℝ) < 1 + η := by linarith
  have hlogη : 0 < Real.log (1 + η) := Real.log_pos h1η
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  let k := ⌈Real.log (p : ℝ) / Real.log (1 + η)⌉₊
  have hk_lt : (k : ℝ) < Real.log (p : ℝ) / Real.log (1 + η) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogp hlogη.le)
  have hmul : (k : ℝ) * Real.log (1 + η) < Real.log (p : ℝ) + Real.log (1 + η) := by
    have := mul_lt_mul_of_pos_right hk_lt hlogη
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hlogη.ne'] at this
  have hpow : (1 + η) ^ k < (1 + η) * (p : ℝ) := by
    calc (1 + η) ^ k = Real.exp ((k : ℝ) * Real.log (1 + η)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ < Real.exp (Real.log (p : ℝ) + Real.log (1 + η)) := Real.exp_lt_exp.mpr hmul
      _ = Real.exp (Real.log (p : ℝ)) * Real.exp (Real.log (1 + η)) := Real.exp_add _ _
      _ = (p : ℝ) * (1 + η) := by rw [Real.exp_log hp_pos, Real.exp_log (by linarith)]
      _ = (1 + η) * (p : ℝ) := by ring
  have hceil : (boxRoundUp η p : ℝ) < (1 + η) ^ k + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

lemma boxRoundUp_mono {η : ℝ} (hη0 : 0 < η) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    boxRoundUp η p ≤ boxRoundUp η q := by
  have h1η : (1 : ℝ) < 1 + η := by linarith
  have hlogη : 0 < Real.log (1 + η) := Real.log_pos h1η
  have hlog_le : Real.log (p : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpq)
  have hk_le : ⌈Real.log (p : ℝ) / Real.log (1 + η)⌉₊ ≤ ⌈Real.log (q : ℝ) / Real.log (1 + η)⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hlog_le hlogη.le)
  exact Nat.ceil_mono (pow_le_pow_right₀ h1η.le hk_le)

lemma boxRoundUp_image_card_le {η z : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hz : 2 ≤ z)
    (U : Finset ℕ) (hU : ∀ p ∈ U, 2 ≤ p ∧ (p : ℝ) ≤ z) :
    ((U.image (boxRoundUp η)).card : ℝ) ≤ (2 / η) * Real.log z + 2 := by
  have h1η : (1 : ℝ) < 1 + η := by linarith
  have hlogη : 0 < Real.log (1 + η) := Real.log_pos h1η
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  let K_max := ⌈Real.log z / Real.log (1 + η)⌉₊
  have hsub : U.image (boxRoundUp η) ⊆ (Finset.range (K_max + 1)).image (fun k => ⌈(1 + η) ^ k⌉₊) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hpu := hU p hp
    have hlog_le : Real.log (p : ℝ) ≤ Real.log z :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpu.2
    have hk_le : ⌈Real.log (p : ℝ) / Real.log (1 + η)⌉₊ ≤ K_max :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hlog_le hlogη.le)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩
  have hcard : (U.image (boxRoundUp η)).card ≤ K_max + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hK_lt : (K_max : ℝ) < Real.log z / Real.log (1 + η) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogz hlogη.le)
  have hdiv_le : Real.log z / Real.log (1 + η) ≤ (2 / η) * Real.log z := by
    have hlow := log_one_add_ge_half hη0 hη1
    calc Real.log z / Real.log (1 + η) ≤ Real.log z / (η / 2) :=
          div_le_div_of_nonneg_left hlogz (by positivity) hlow
      _ = (2 / η) * Real.log z := by field_simp
  calc ((U.image (boxRoundUp η)).card : ℝ) ≤ ((K_max + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (K_max : ℝ) + 1 := by push_cast; rfl
    _ ≤ (2 / η) * Real.log z + 2 := by linarith

/-- Any finset of multisets of cardinality `≤ L_max` with elements in `B` has size at most
`(B.card + 1) ^ L_max`. -/
lemma card_multisets_le_len {B : Finset ℕ} {L_max : ℕ} (M_set : Finset (Multiset ℕ))
    (hM : ∀ J ∈ M_set, J.card ≤ L_max ∧ ∀ x ∈ J, x ∈ B) :
    M_set.card ≤ (B.card + 1) ^ L_max := by
  let enc : (Fin L_max → Option { x : ℕ // x ∈ B }) → Multiset ℕ :=
    fun f => Multiset.ofList ((List.ofFn f).filterMap (fun o => o.map Subtype.val))
  have hsub : M_set ⊆ Finset.univ.image enc := by
    intro J hJ
    obtain ⟨hcard, hmem⟩ := hM J hJ
    obtain ⟨l, rfl⟩ := Quot.exists_rep J
    have hlen : l.length ≤ L_max := hcard
    let f : Fin L_max → Option { x : ℕ // x ∈ B } := fun i =>
      if hi : i.1 < l.length then
        some ⟨l[i.1], hmem l[i.1] (Multiset.mem_coe.mpr (List.getElem_mem hi))⟩
      else none
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    dsimp only [enc]
    congr 1
    have hflt : (List.ofFn f).filterMap (fun o => o.map Subtype.val) = l := by
      have h1 : List.ofFn f = (List.range L_max).map (fun k =>
          if hk : k < l.length then
            some ⟨l[k], hmem l[k] (Multiset.mem_coe.mpr (List.getElem_mem hk))⟩
          else none) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [f]
      rw [h1, List.filterMap_map]
      have hsplit : List.range L_max = List.range l.length ++ (List.range (L_max - l.length)).map (l.length + ·) := by
        have hsum : l.length + (L_max - l.length) = L_max := by omega
        conv_lhs => rw [← hsum]
        exact List.range_add
      rw [hsplit, List.filterMap_append]
      have hleft : (List.range l.length).filterMap ((fun o : Option { x : ℕ // x ∈ B } => o.map Subtype.val) ∘ fun k =>
          if hk : k < l.length then
            some ⟨l[k], hmem l[k] (Multiset.mem_coe.mpr (List.getElem_mem hk))⟩
          else none) = l := by
        have hmap : (List.range l.length).filterMap ((fun o : Option { x : ℕ // x ∈ B } => o.map Subtype.val) ∘ fun k =>
            if hk : k < l.length then
              some ⟨l[k], hmem l[k] (Multiset.mem_coe.mpr (List.getElem_mem hk))⟩
            else none) =
            (List.range l.length).map (fun k => if hk : k < l.length then l[k] else 0) := by
          have : ∀ k ∈ List.range l.length,
              (((fun o : Option { x : ℕ // x ∈ B } => o.map Subtype.val) ∘ fun k =>
                if hk : k < l.length then
                  some ⟨l[k], hmem l[k] (Multiset.mem_coe.mpr (List.getElem_mem hk))⟩
                else none) k) = some (if hk : k < l.length then l[k] else 0) := by
            intro k hk; have hlt := List.mem_range.mp hk; simp [hlt]
          rw [List.filterMap_congr this]
          induction (List.range l.length) with
          | nil => simp
          | cons a t iht => simp [iht]
        rw [hmap]
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp at hi1; simp [hi1]
      have hright : ((List.range (L_max - l.length)).map (l.length + ·)).filterMap
          ((fun o : Option { x : ℕ // x ∈ B } => o.map Subtype.val) ∘ fun k =>
            if hk : k < l.length then
              some ⟨l[k], hmem l[k] (Multiset.mem_coe.mpr (List.getElem_mem hk))⟩
            else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro k hk
        rcases List.mem_map.mp hk with ⟨r, _, rfl⟩
        have hnot : ¬(l.length + r < l.length) := by omega
        simp [hnot]
      rw [hleft, hright, List.append_nil]
    exact hflt
  calc M_set.card ≤ (Finset.univ.image enc).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin L_max → Option { x : ℕ // x ∈ B })).card := Finset.card_image_le
    _ = Fintype.card (Fin L_max → Option { x : ℕ // x ∈ B }) := Finset.card_univ
    _ = (B.card + 1) ^ L_max := by simp [Fintype.card_pi, Fintype.card_option, Fintype.card_coe]

/-- If a prime divides a finite product of natural numbers, it divides one of the factors. -/
lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (h : p ∣ ∏ q ∈ S, q) :
    ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hpS
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

/-- Unique factorization across disjoint prime-range subsets:
if `a₁, a₂ ≥ 1` have no prime factor in `U` (where `U` consists of primes), and `S₁, S₂ ⊆ U`,
then `a₁ * ∏ S₁ = a₂ * ∏ S₂` implies `a₁ = a₂ ∧ S₁ = S₂`. -/
lemma prod_disjoint_primes_inj {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    {a₁ a₂ : ℕ} {S₁ S₂ : Finset ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hdisj₁ : ∀ p ∈ U, ¬(p ∣ a₁)) (hdisj₂ : ∀ p ∈ U, ¬(p ∣ a₂))
    (hS₁ : S₁ ⊆ U) (hS₂ : S₂ ⊆ U)
    (heq : a₁ * (∏ p ∈ S₁, p) = a₂ * (∏ p ∈ S₂, p)) :
    a₁ = a₂ ∧ S₁ = S₂ := by
  have hS_sub : ∀ {a b : ℕ} {T₁ T₂ : Finset ℕ},
      (∀ p ∈ U, ¬(p ∣ b)) → T₁ ⊆ U → T₂ ⊆ U →
      a * (∏ p ∈ T₁, p) = b * (∏ p ∈ T₂, p) → T₁ ⊆ T₂ := by
    intro a b T₁ T₂ hdb h1 h2 hmul p hp
    have hpr := hU p (h1 hp)
    have hdvd : p ∣ b * (∏ q ∈ T₂, q) := by
      rw [← hmul]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) a
    rcases hpr.dvd_mul.mp hdvd with hpb | hpprod
    · exact False.elim (hdb p (h1 hp) hpb)
    · obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hpr T₂ hpprod
      have hqpr := hU q (h2 hq)
      have heq_pq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
      exact heq_pq ▸ hq
  have hS : S₁ = S₂ := Finset.Subset.antisymm
    (hS_sub hdisj₂ hS₁ hS₂ heq) (hS_sub hdisj₁ hS₂ hS₁ heq.symm)
  rw [hS] at heq
  have hprod_pos : 0 < ∏ p ∈ S₂, p :=
    Finset.prod_pos fun p hp => (hU p (hS₂ hp)).pos
  exact ⟨Nat.eq_of_mul_eq_mul_right hprod_pos heq, hS⟩

/-- Two sublists of a `Nodup` list `L` with the same `toFinset` are identical. -/
lemma sublist_eq_of_toFinset_eq {L S₁ S₂ : List ℕ} (hnd : L.Nodup)
    (h1 : List.Sublist S₁ L) (h2 : List.Sublist S₂ L) (heq : S₁.toFinset = S₂.toFinset) : S₁ = S₂ := by
  induction L generalizing S₁ S₂ with
  | nil =>
    rw [List.sublist_nil.mp h1, List.sublist_nil.mp h2]
  | cons p L ih =>
    have ⟨hpL, hLnd⟩ := List.nodup_cons.mp hnd
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hLnd h1' h2' heq
      | cons_cons _ h2' =>
        exfalso
        have hp2 : p ∈ S₁.toFinset := by rw [heq]; exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        exact hpL (h1'.subset (List.mem_toFinset.mp hp2))
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        exfalso
        have hp1 : p ∈ S₂.toFinset := by rw [← heq]; exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        exact hpL (h2'.subset (List.mem_toFinset.mp hp1))
      | cons_cons _ h2' =>
        congr 1
        refine ih hLnd h1' h2' ?_
        ext x
        simp only [List.mem_toFinset]
        have hmem := Finset.ext_iff.mp heq x
        simp only [List.mem_toFinset, List.mem_cons] at hmem
        constructor
        · intro hx
          have hne : x ≠ p := fun h => hpL (h ▸ h1'.subset hx)
          exact (hmem.mp (Or.inr hx)).resolve_left hne
        · intro hx
          have hne : x ≠ p := fun h => hpL (h ▸ h2'.subset hx)
          exact (hmem.mpr (Or.inr hx)).resolve_left hne

/-- Any non-increasing list of natural numbers equals the descending sort of its multiset. -/
lemma eq_sort_ge_of_pairwise {l : List ℕ} (hsort : l.Pairwise (fun a b => b ≤ a)) :
    l = (Multiset.ofList l).sort (· ≥ ·) := by
  have hperm : l.Perm ((Multiset.ofList l).sort (· ≥ ·)) :=
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList l) (· ≥ ·))).symm
  have hsort' : ((Multiset.ofList l).sort (· ≥ ·)).Pairwise (fun a b => b ≤ a) :=
    Multiset.pairwise_sort (Multiset.ofList l) (· ≥ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsort hsort'

/-- Exact profile expansion of `wfSum`: for a `Nodup` list `L` sorted by non-increasing `P_box`,
`wfSum P_box R b D d L` decomposes by box-value multiset `J = T.val.map P_box`. -/
lemma wfSum_eq_sum_active_profiles (P_box : ℕ → ℕ) (R : ℕ → ℝ) (b : Bool) (D : ℝ) (d : ℕ) (L : List ℕ)
    (hnd : L.Nodup) (hP_pos : ∀ p ∈ L, 1 ≤ P_box p)
    (hsort : L.Pairwise (fun a b => P_box b ≤ P_box a))
    (hhead : b = false → ∀ p ∈ L, (P_box p : ℝ) ^ 2 < D) :
    let U := L.toFinset
    let ActiveProfs := (U.powerset.image (fun T => T.val.map P_box)).filter
      (fun J => wfActive b D (J.sort (· ≥ ·)))
    wfSum P_box R b D d L =
      ∑ J ∈ ActiveProfs, (-1 : ℝ) ^ J.card *
        ∑ T ∈ U.powerset.filter (fun T => T.val.map P_box = J), R (d * ∏ p ∈ T, p) := by
  intro U ActiveProfs
  rw [wfSum_eq_sublists_sum P_box R b D d L hP_pos hsort hhead]
  -- Biject L.sublists onto U.powerset
  have hsub_nd : L.sublists.Nodup := by
    have haux : ∀ l : List ℕ, l.Nodup → l.sublists.Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p l ih =>
        intro hnd'
        have ⟨hpl, hlnd⟩ := List.nodup_cons.mp hnd'
        have hih := ih hlnd
        rw [List.sublists_cons]
        change (l.sublists.flatMap (fun S => [S, p :: S])).Nodup
        rw [List.nodup_flatMap]
        refine ⟨fun S _ => ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          intro h; have := congrArg List.length h; simp at this
        · refine hih.pairwise_of_forall_ne fun S₁ h1 S₂ h2 hne => ?_
          intro x hx1 hx2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
          rcases hx1 with h1x | h1x <;> rcases hx2 with h2x | h2x
          · exact hne (h1x.symm.trans h2x)
          · have hp1 : p ∈ S₁ := (h1x.symm.trans h2x) ▸ List.mem_cons_self ..
            exact hpl ((List.mem_sublists.mp h1).subset hp1)
          · have hp2 : p ∈ S₂ := (h2x.symm.trans h1x) ▸ List.mem_cons_self ..
            exact hpl ((List.mem_sublists.mp h2).subset hp2)
          · exact hne (List.cons.inj (h1x.symm.trans h2x)).2
    exact haux L hnd
  have hsum_pow :
      (L.sublists.map (fun S =>
        if wfActive b D (S.map P_box) then (-1 : ℝ) ^ S.length * R (d * S.prod) else 0)).sum =
      ∑ T ∈ U.powerset,
        if wfActive b D ((T.val.map P_box).sort (· ≥ ·)) then
          (-1 : ℝ) ^ T.card * R (d * ∏ p ∈ T, p)
        else 0 := by
    rw [← List.sum_toFinset _ hsub_nd]
    refine Finset.sum_bij (fun S _ => S.toFinset) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro x hx
      exact List.mem_toFinset.mpr ((List.mem_sublists.mp (List.mem_toFinset.mp hS)).subset (List.mem_toFinset.mp hx))
    · intro S₁ h1 S₂ h2 heq
      exact sublist_eq_of_toFinset_eq hnd (List.mem_sublists.mp (List.mem_toFinset.mp h1))
        (List.mem_sublists.mp (List.mem_toFinset.mp h2)) heq
    · intro T hT
      let S := L.filter (fun x => decide (x ∈ T))
      have hSL : List.Sublist S L := List.filter_sublist
      have hST : S.toFinset = T := by
        ext x; simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (Finset.mem_powerset.mp hT hx), hx⟩⟩
      exact ⟨S, List.mem_toFinset.mpr (List.mem_sublists.mpr hSL), hST⟩
    · intro S hS
      have hSL : List.Sublist S L := List.mem_sublists.mp (List.mem_toFinset.mp hS)
      have hSnd : S.Nodup := hnd.sublist hSL
      have hS_sort : (S.map P_box).Pairwise (fun a b => b ≤ a) := by
        rw [List.pairwise_map]; exact hsort.sublist hSL
      have hval_eq : S.toFinset.val = Multiset.ofList S := by
        rw [List.toFinset_val, List.dedup_eq_self.mpr hSnd]
      have hmap_eq : S.map P_box = (S.toFinset.val.map P_box).sort (· ≥ ·) := by
        rw [hval_eq]; exact eq_sort_ge_of_pairwise hS_sort
      have hlen_eq : S.length = S.toFinset.card := (List.toFinset_card_of_nodup hSnd).symm
      have hprod_eq : S.prod = ∏ p ∈ S.toFinset, p := by
        simpa using (List.prod_toFinset (f := id) hSnd).symm
      rw [hmap_eq, hlen_eq, hprod_eq]
  rw [hsum_pow]
  -- Group by profile J = T.val.map P_box
  have hmaps : ∀ T ∈ U.powerset, T.val.map P_box ∈ U.powerset.image (fun T => T.val.map P_box) :=
    fun T hT => Finset.mem_image_of_mem _ hT
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases ha : wfActive b D (J.sort (· ≥ ·))
  · rw [if_pos ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTJ : T.val.map P_box = J := (Finset.mem_filter.mp hT).2
    have hcard : T.card = J.card := by
      have := congrArg Multiset.card hTJ; simpa using this
    rw [hTJ, if_pos ha, hcard]
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTJ : T.val.map P_box = J := (Finset.mem_filter.mp hT).2
    rw [hTJ, if_neg ha]

/-- Partitioning a `List ℕ` by a `List Bool` of equal length splits its multiset and preserves real products. -/
private lemma zip_bool_split_multiset (xs : List ℕ) (mask : List Bool) (hlen : mask.length = xs.length) :
    let mL := (xs.zip mask).filter (fun p => p.2 = true) |>.map Prod.fst
    let nL := (xs.zip mask).filter (fun p => p.2 = false) |>.map Prod.fst
    Multiset.ofList mL + Multiset.ofList nL = Multiset.ofList xs ∧
    (mL.prod : ℝ) = (((xs.map (fun (P : ℕ) => (P : ℝ))).zip mask).filter (fun p => p.2 = true) |>.map Prod.fst).prod ∧
    (nL.prod : ℝ) = (((xs.map (fun (P : ℕ) => (P : ℝ))).zip mask).filter (fun p => p.2 = false) |>.map Prod.fst).prod := by
  induction xs generalizing mask with
  | nil =>
    cases mask with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨h1, h2, h3⟩ := ih bs hlen
      cases b
      · simp only [List.zip_cons_cons, List.filter_cons, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, Nat.cast_mul]
        refine ⟨?_, h2, by rw [h3]⟩
        calc Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = true) |>.map Prod.fst) +
              (x ::ₘ Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = false) |>.map Prod.fst))
            = x ::ₘ (Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = true) |>.map Prod.fst) +
                Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = false) |>.map Prod.fst)) := by
              rw [Multiset.add_cons]
          _ = x ::ₘ Multiset.ofList xs := by rw [h1]
      · simp only [List.zip_cons_cons, List.filter_cons, decide_false, decide_true,
          Bool.true_eq_false, ↓reduceIte, List.map_cons, List.prod_cons, Nat.cast_mul]
        refine ⟨?_, by rw [h2], h3⟩
        calc (x ::ₘ Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = true) |>.map Prod.fst)) +
              Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = false) |>.map Prod.fst)
            = x ::ₘ (Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = true) |>.map Prod.fst) +
                Multiset.ofList ((xs.zip bs).filter (fun p => p.2 = false) |>.map Prod.fst)) := by
              rw [Multiset.cons_add]
          _ = x ::ₘ Multiset.ofList xs := by rw [h1]

/-- Unified well-factorable bilinear error bound:
for any `b : Bool`, `Q ∈ [1, X^{995/1000}]`, `A_set` of squarefree integers coprime to `g.badMod`
with `a ≤ Q * X^{10/10000}` and NO prime factors in `L_split`, and 1-bounded weights `w_A`,
`|∑ a ∈ A_set, w_A a * wfSum P_box (quadRem g X) b (D₁ / Q) a L_split| ≤ C * X^{19999/20000}`. -/
theorem wfSum_bilinear_error_bound (g : QuadPoly) (hb : Even g.b) :
    ∃ (X₀ : ℕ) (C : ℝ), (10 ^ 8 : ℕ) ≤ X₀ ∧ 0 < C ∧
    ∀ (X : ℕ) (b : Bool) (Q : ℝ) (A_set : Finset ℕ) (w_A : ℕ → ℝ) (L_split : List ℕ),
      X₀ ≤ X →
      1 ≤ Q → Q ≤ (X : ℝ) ^ (995 / 1000 : ℝ) →
      let η : ℝ := 1 / (10 ^ 20 : ℝ)
      let P_box := boxRoundUp η
      let z₀ : ℝ := (X : ℝ) ^ (1 / 20000 : ℝ)
      let z : ℝ := (X : ℝ) ^ (1081 / 4500 : ℝ)
      let D_eff : ℝ := (X : ℝ) ^ (1081 / 1000 : ℝ) / Q
      L_split.Nodup →
      L_split.Pairwise (fun a b => P_box b ≤ P_box a) →
      (∀ p ∈ L_split, p.Prime ∧ Nat.Coprime p g.badMod ∧ z₀ ≤ (p : ℝ) ∧ (p : ℝ) < z) →
      (b = false → ∀ p ∈ L_split, (P_box p : ℝ) ^ 2 < D_eff) →
      (∀ a ∈ A_set, 1 ≤ a ∧ Squarefree a ∧ Nat.Coprime a g.badMod ∧
        (a : ℝ) ≤ Q * (X : ℝ) ^ (10 / 10000 : ℝ) ∧
        (∀ p ∈ L_split, ¬(p ∣ a)) ∧ |w_A a| ≤ 1) →
      |∑ a ∈ A_set, w_A a * wfSum P_box (quadRem g X) b D_eff a L_split| ≤
        C * (X : ℝ) ^ (19999 / 20000 : ℝ) := by
  obtain ⟨C_disp, hCdisp, hdisp⟩ := bilinear_dispersion_bound g hb
  obtain ⟨Clog, hClog, hlog_bd⟩ := log_pow_le_const_rpow (A := 21620) (δ := (1 / 20000 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨X₀, hX₀_ge, hX₀⟩ := exists_nat_rpow_gt (4 : ℝ) (α := (1 / 20000 : ℝ)) (by norm_num)
  let C_box : ℝ := Real.exp ((21620 : ℝ) * Real.log (2 * (10 ^ 20 : ℝ) + 4))
  have hCbox_pos : 0 < C_box := Real.exp_pos _
  have hCbox_eq : C_box = (2 * (10 ^ 20 : ℝ) + 4) ^ (21620 : ℕ) := by
    dsimp only [C_box]
    rw [← Real.rpow_natCast (2 * (10 ^ 20 : ℝ) + 4) 21620,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 * (10 ^ 20 : ℝ) + 4), mul_comm]
    norm_num
  refine ⟨X₀, C_box * Clog * C_disp, hX₀_ge, by positivity, ?_⟩
  intro X b Q A_set w_A L_split hX hQ1 hQ_hi η P_box z₀ z D_eff hnd hsort hL_props hhead hA_props
  have hX_ge8 : (10 ^ 8 : ℕ) ≤ X := le_trans hX₀_ge hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hz₀_gt4 : 4 < z₀ := hX₀ X hX
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; norm_num
  have hlogX1 : 1 ≤ Real.log (X : ℝ) := by
    have hX8 : (10 ^ 8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge8
    have he : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hz_ge2 : 2 ≤ z := by
    have : z₀ ≤ z := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    linarith
  have hP_ge : ∀ p ∈ L_split, p ≤ P_box p := fun p hp =>
    boxRoundUp_ge hη0 (hL_props p hp).1.two_le
  have hP_pos : ∀ p ∈ L_split, 1 ≤ P_box p := fun p hp =>
    le_trans (hL_props p hp).1.pos (hP_ge p hp)
  -- Expand wfSum over ActiveProfs
  let U : Finset ℕ := L_split.toFinset
  let ActiveProfs := (U.powerset.image (fun T => T.val.map P_box)).filter
    (fun J => wfActive b D_eff (J.sort (· ≥ ·)))
  have hU_props : ∀ p ∈ U, p.Prime ∧ Nat.Coprime p g.badMod ∧ z₀ ≤ (p : ℝ) ∧ (p : ℝ) < z :=
    fun p hp => hL_props p (List.mem_toFinset.mp hp)
  have hexpand :
      ∑ a ∈ A_set, w_A a * wfSum P_box (quadRem g X) b D_eff a L_split =
      ∑ J ∈ ActiveProfs, (-1 : ℝ) ^ J.card *
        ∑ a ∈ A_set, w_A a *
          ∑ T ∈ U.powerset.filter (fun T => T.val.map P_box = J), quadRem g X (a * ∏ p ∈ T, p) := by
    have h1 : ∀ a ∈ A_set, w_A a * wfSum P_box (quadRem g X) b D_eff a L_split =
        ∑ J ∈ ActiveProfs, (-1 : ℝ) ^ J.card *
          (w_A a * ∑ T ∈ U.powerset.filter (fun T => T.val.map P_box = J), quadRem g X (a * ∏ p ∈ T, p)) := by
      intro a _
      rw [wfSum_eq_sum_active_profiles P_box (quadRem g X) b D_eff a L_split hnd hP_pos hsort hhead, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => by rw [Finset.mul_sum]
  rw [hexpand]
  -- Bound each active profile J via greedy_split_list + sum_profile_eq_div_choose_bilinear + bilinear_dispersion_bound
  let M_wf : ℝ := (X : ℝ) ^ (9975 / 10000 : ℝ) / Q
  let N_wf : ℝ := (X : ℝ) ^ (835 / 10000 : ℝ)
  have hMN_eq : M_wf * N_wf = D_eff := by
    dsimp only [M_wf, N_wf, D_eff]
    rw [div_mul_eq_mul_div, ← Real.rpow_add hX_pos]; norm_num
  have hM_wf1 : 1 ≤ M_wf := by
    dsimp only [M_wf]
    rw [one_le_div (by linarith)]
    exact hQ_hi.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hN_wf1 : 1 ≤ N_wf := Real.one_le_rpow hX_ge1 (by norm_num)
  have hJ_bound : ∀ J ∈ ActiveProfs,
      |(-1 : ℝ) ^ J.card * ∑ a ∈ A_set, w_A a *
        ∑ T ∈ U.powerset.filter (fun T => T.val.map P_box = J), quadRem g X (a * ∏ p ∈ T, p)| ≤
      C_disp * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
    intro J hJ
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hJ_mem := Finset.mem_filter.mp hJ
    have hJ_act : wfActive b D_eff (J.sort (· ≥ ·)) := hJ_mem.2
    obtain ⟨T₀, hT₀_pow, hT₀_eq⟩ := Finset.mem_image.mp hJ_mem.1
    let xs : List ℕ := J.sort (· ≥ ·)
    have hxs_perm : Multiset.ofList xs = J := Multiset.sort_eq J (· ≥ ·)
    have hxs_pos : ∀ P ∈ xs, 1 ≤ P := by
      intro P hP
      have hPJ : P ∈ J := hxs_perm ▸ Multiset.mem_coe.mpr hP
      rw [← hT₀_eq] at hPJ
      rcases Multiset.mem_map.mp hPJ with ⟨p, hp, rfl⟩
      exact hP_pos p (List.mem_toFinset.mp (Finset.mem_powerset.mp hT₀_pow hp))
    have hgreedy_cond := wfActive_greedy_cond b D_eff xs hxs_pos hJ_act
    have hdo_map : ∀ u : List ℕ,
        (List.map (fun (P : ℝ) => P) (do let a ← u; pure (a : ℝ))) = u.map (fun (P : ℕ) => (P : ℝ)) := by
      intro u; induction u with
      | nil => rfl
      | cons a t ih =>
        change (a : ℝ) :: (List.map (fun (P : ℝ) => P) (do let x ← t; pure (x : ℝ))) =
          (a : ℝ) :: t.map (fun (P : ℕ) => (P : ℝ))
        rw [ih]
    let l : List ℝ := xs.map (fun (P : ℕ) => (P : ℝ))
    have hl_ge : ∀ y ∈ l, (1 : ℝ) ≤ y := by
      intro y hy; rcases List.mem_map.mp hy with ⟨P, hP, rfl⟩; exact_mod_cast hxs_pos P hP
    have hl_cond : ∀ (i : ℕ) (hi : i < l.length), (l.take i).prod * (l.get ⟨i, hi⟩) ^ 2 ≤ M_wf * N_wf := by
      intro i hi
      have hi' : i < xs.length := by simpa [l] using hi
      have h1 := hgreedy_cond i hi'
      rw [hdo_map (xs.take i)] at h1
      rw [hMN_eq]
      have htk : l.take i = (xs.take i).map (fun (P : ℕ) => (P : ℝ)) := (List.map_take ..).symm
      have hgt : l.get ⟨i, hi⟩ = (xs.get ⟨i, hi'⟩ : ℝ) := by simp [l]
      rwa [htk, hgt]
    obtain ⟨mask, hmask_len, hmask_M, hmask_N⟩ := greedy_split_list hM_wf1 hN_wf1 l hl_ge hl_cond
    have hmask_len' : mask.length = xs.length := by simpa [l] using hmask_len
    obtain ⟨hsplit_ms, hprod_M, hprod_N⟩ := zip_bool_split_multiset xs mask hmask_len'
    let M_prof : Multiset ℕ := Multiset.ofList ((xs.zip mask).filter (fun p => p.2 = true) |>.map Prod.fst)
    let N_prof : Multiset ℕ := Multiset.ofList ((xs.zip mask).filter (fun p => p.2 = false) |>.map Prod.fst)
    have hJ_eq : M_prof + N_prof = J := hsplit_ms.trans hxs_perm
    have hM_prof_le : (M_prof.prod : ℝ) ≤ M_wf := by
      dsimp only [M_prof]; rw [Multiset.prod_coe, hprod_M]; exact hmask_M
    have hN_prof_le : (N_prof.prod : ℝ) ≤ N_wf := by
      dsimp only [N_prof]; rw [Multiset.prod_coe, hprod_N]; exact hmask_N
    -- Apply sum_profile_eq_div_choose_bilinear to each a ∈ A_set
    let ProfSet : Multiset ℕ → Finset (Finset ℕ) := fun K => U.powerset.filter (fun T => T.val.map P_box = K)
    let C_prof : ℕ := ∏ P ∈ (M_prof + N_prof).toFinset, Nat.choose (M_prof.count P + N_prof.count P) (M_prof.count P)
    have hfac_a : ∀ a ∈ A_set,
        ∑ T ∈ ProfSet J, quadRem g X (a * ∏ p ∈ T, p) =
        (1 / (C_prof : ℝ)) * ∑ S₁ ∈ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
          if Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) then
            quadRem g X (a * ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p)))
          else 0 := by
      intro a _
      rw [← hJ_eq]
      exact (sum_profile_eq_div_choose_bilinear (fun p hp => (hU_props p hp).1) P_box M_prof N_prof
        (fun d => quadRem g X (a * d))).2
    have hC_pos : 1 ≤ C_prof :=
      (sum_profile_eq_div_choose_bilinear (fun p hp => (hU_props p hp).1) P_box M_prof N_prof
        (fun d => quadRem g X d)).1
    -- Reindex (a, S₁) ↦ m = a * ∏ S₁ and S₂ ↦ n = ∏ S₂
    let M_lim : ℕ := ⌊(X : ℝ) ^ (9985 / 10000 : ℝ)⌋₊
    let N_lim : ℕ := ⌊(X : ℝ) ^ (835 / 10000 : ℝ)⌋₊
    have hS_prod_le : ∀ K : Multiset ℕ, ∀ S ∈ ProfSet K, ∏ p ∈ S, p ≤ K.prod := by
      intro K S hS
      have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hSK := (Finset.mem_filter.mp hS).2
      calc ∏ p ∈ S, p ≤ ∏ p ∈ S, P_box p := Finset.prod_le_prod' fun p hp => hP_ge p (List.mem_toFinset.mp (hSU hp))
        _ = (S.val.map P_box).prod := rfl
        _ = K.prod := by rw [hSK]
    have hS_props : ∀ K : Multiset ℕ, ∀ S ∈ ProfSet K,
        1 ≤ ∏ p ∈ S, p ∧ Squarefree (∏ p ∈ S, p) ∧ Nat.Coprime (∏ p ∈ S, p) g.badMod ∧
        ∀ p ∈ (∏ p ∈ S, p).primeFactors, z₀ ≤ (p : ℝ) := by
      intro K S hS
      have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hpos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp => (hU_props p (hSU hp)).1.pos
      have hsf : Squarefree (∏ p ∈ S, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hq hq2
        have hpr_q : q.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hq)
        have hq_mem : q ∈ S := by
          obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hpr_q S (dvd_of_mul_left_dvd hq2)
          exact ((Nat.prime_dvd_prime_iff_eq hpr_q (hU_props p (hSU hp)).1).mp hqp) ▸ hp
        rw [← Finset.mul_prod_erase _ _ hq_mem] at hq2
        have hq_dvd_rest : q ∣ ∏ p ∈ S.erase q, p := (mul_dvd_mul_iff_left hpr_q.ne_zero).mp hq2
        obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hpr_q (S.erase q) hq_dvd_rest
        have heq := (Nat.prime_dvd_prime_iff_eq hpr_q (hU_props p (hSU (Finset.mem_of_mem_erase hp))).1).mp hqp
        exact (Finset.ne_of_mem_erase hp) heq.symm
      have hcop : Nat.Coprime (∏ p ∈ S, p) g.badMod :=
        Nat.Coprime.prod_left fun p hp => (hU_props p (hSU hp)).2.1
      have hmin : ∀ q ∈ (∏ p ∈ S, p).primeFactors, z₀ ≤ (q : ℝ) := by
        intro q hq
        have hqpr := Nat.prime_of_mem_primeFactors hq
        obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hqpr S (Nat.dvd_of_mem_primeFactors hq)
        have heq := (Nat.prime_dvd_prime_iff_eq hqpr (hU_props p (hSU hp)).1).mp hqp
        exact heq ▸ (hU_props p (hSU hp)).2.2.1
      exact ⟨hpos, hsf, hcop, hmin⟩
    -- Define α on m = a * ∏ S₁ and β on n = ∏ S₂
    let α : ℕ → ℝ := fun m =>
      if h : ∃ a ∈ A_set, ∃ S₁ ∈ ProfSet M_prof, a * (∏ p ∈ S₁, p) = m then w_A h.choose else 0
    let β : ℕ → ℝ := fun n =>
      if ∃ S₂ ∈ ProfSet N_prof, (∏ p ∈ S₂, p) = n then 1 else 0
    have hα_val : ∀ a ∈ A_set, ∀ S₁ ∈ ProfSet M_prof, α (a * ∏ p ∈ S₁, p) = w_A a := by
      intro a ha S₁ hS₁
      have hex : ∃ a' ∈ A_set, ∃ S₁' ∈ ProfSet M_prof, a' * (∏ p ∈ S₁', p) = a * ∏ p ∈ S₁, p :=
        ⟨a, ha, S₁, hS₁, rfl⟩
      dsimp only [α]; rw [dif_pos hex]
      obtain ⟨ha', S₁', hS₁', heq⟩ := hex.choose_spec
      have hinj := prod_disjoint_primes_inj (fun p hp => (hU_props p hp).1)
        (hA_props _ ha').1 (hA_props a ha).1
        (fun p hp => (hA_props _ ha').2.2.2.2.1 p (List.mem_toFinset.mp hp))
        (fun p hp => (hA_props a ha).2.2.2.2.1 p (List.mem_toFinset.mp hp))
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁').1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) heq
      rw [hinj.1]
    have hα_bd : ∀ m, |α m| ≤ 1 := by
      intro m; dsimp only [α]; split_ifs with h
      · exact (hA_props _ h.choose_spec.1).2.2.2.2.2
      · norm_num
    have hβ_bd : ∀ n, |β n| ≤ 1 := fun n => by dsimp only [β]; split_ifs <;> norm_num
    have hα_sf : ∀ m, α m ≠ 0 → Squarefree m ∧ Nat.Coprime m g.badMod := by
      intro m hm
      dsimp only [α] at hm
      split_ifs at hm with h
      · obtain ⟨ha', S₁', hS₁', heq⟩ := h.choose_spec
        rw [← heq]
        have hAp := hA_props _ ha'
        have hSp := hS_props M_prof S₁' hS₁'
        have hcop_aS : Nat.Coprime h.choose (∏ p ∈ S₁', p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hpr := (hU_props p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁').1 hp)).1
          exact (hpr.coprime_iff_not_dvd.mpr
            (hAp.2.2.2.2.1 p (List.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁').1 hp)))).symm
        exact ⟨(Nat.squarefree_mul hcop_aS).mpr ⟨hAp.2.1, hSp.2.1⟩, hAp.2.2.1.mul_left hSp.2.2.1⟩
      · exact absurd rfl hm
    have hβ_sf : ∀ n, β n ≠ 0 → Squarefree n ∧ Nat.Coprime n g.badMod ∧
        ∀ p ∈ n.primeFactors, (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (p : ℝ) := by
      intro n hn
      dsimp only [β] at hn
      split_ifs at hn with h
      · obtain ⟨S₂, hS₂, rfl⟩ := h
        have hSp := hS_props N_prof S₂ hS₂
        exact ⟨hSp.2.1, hSp.2.2.1, hSp.2.2.2⟩
      · exact absurd rfl hn
    -- Rewrite double sum to bilinear form over [1, M_lim] × [1, N_lim]
    have hM_maps : ∀ p ∈ A_set ×ˢ ProfSet M_prof, p.1 * (∏ q ∈ p.2, q) ∈ Finset.Icc 1 M_lim := by
      intro p hp
      have ha := (Finset.mem_product.mp hp).1
      have hS₁ := (Finset.mem_product.mp hp).2
      have hAp := hA_props p.1 ha
      have hSp := hS_props M_prof p.2 hS₁
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hAp.1 hSp.1, Nat.le_floor ?_⟩
      rw [Nat.cast_mul]
      have hS_le : ((∏ q ∈ p.2, q : ℕ) : ℝ) ≤ M_wf :=
        (by exact_mod_cast hS_prod_le M_prof p.2 hS₁ : ((∏ q ∈ p.2, q : ℕ) : ℝ) ≤ (M_prof.prod : ℝ)).trans hM_prof_le
      calc (p.1 : ℝ) * ((∏ q ∈ p.2, q : ℕ) : ℝ)
          ≤ (Q * (X : ℝ) ^ (10 / 10000 : ℝ)) * M_wf :=
            mul_le_mul hAp.2.2.2.1 hS_le (by positivity) (by positivity)
        _ = (X : ℝ) ^ (10 / 10000 : ℝ) * (X : ℝ) ^ (9975 / 10000 : ℝ) := by
            dsimp only [M_wf]; field_simp [show Q ≠ 0 by linarith]
        _ = (X : ℝ) ^ (9985 / 10000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hN_maps : ∀ S₂ ∈ ProfSet N_prof, (∏ q ∈ S₂, q) ∈ Finset.Icc 1 N_lim := by
      intro S₂ hS₂
      have hSp := hS_props N_prof S₂ hS₂
      refine Finset.mem_Icc.mpr ⟨hSp.1, Nat.le_floor ?_⟩
      exact (by exact_mod_cast hS_prod_le N_prof S₂ hS₂ : ((∏ q ∈ S₂, q : ℕ) : ℝ) ≤ (N_prof.prod : ℝ)).trans hN_prof_le
    have hbilin_eq :
        ∑ a ∈ A_set, w_A a * ∑ T ∈ ProfSet J, quadRem g X (a * ∏ p ∈ T, p) =
        (1 / (C_prof : ℝ)) * ∑ m ∈ Finset.Icc 1 M_lim, ∑ n ∈ Finset.Icc 1 N_lim,
          if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0 := by
      have h1 : ∑ a ∈ A_set, w_A a * ∑ T ∈ ProfSet J, quadRem g X (a * ∏ p ∈ T, p) =
          (1 / (C_prof : ℝ)) * ∑ p ∈ A_set ×ˢ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
            if Nat.Coprime (p.1 * ∏ q ∈ p.2, q) (∏ q ∈ S₂, q) then
              α (p.1 * ∏ q ∈ p.2, q) * β (∏ q ∈ S₂, q) * quadRem g X ((p.1 * ∏ q ∈ p.2, q) * (∏ q ∈ S₂, q))
            else 0 := by
        rw [Finset.sum_congr rfl (fun a ha => by rw [hfac_a a ha])]
        have hrew : ∑ a ∈ A_set, w_A a * ((1 / (C_prof : ℝ)) * ∑ S₁ ∈ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
            if Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) then
              quadRem g X (a * ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p))) else 0) =
            (1 / (C_prof : ℝ)) * ∑ a ∈ A_set, ∑ S₁ ∈ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
              if Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) then
                w_A a * quadRem g X (a * ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p))) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun S₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ _ => ?_
          split_ifs <;> ring
        rw [hrew, Finset.mul_sum]
        -- Compare via sum_product'
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun S₁ hS₁ => Finset.sum_congr rfl fun S₂ hS₂ => ?_
        have hcop_aS2 : Nat.Coprime a (∏ q ∈ S₂, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hqU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 hq
          exact ((hU_props q hqU).1.coprime_iff_not_dvd.mpr
            ((hA_props a ha).2.2.2.2.1 q (List.mem_toFinset.mp hqU))).symm
        have hcop_iff : Nat.Coprime (a * ∏ q ∈ S₁, q) (∏ q ∈ S₂, q) ↔ Nat.Coprime (∏ q ∈ S₁, q) (∏ q ∈ S₂, q) := by
          rw [Nat.coprime_mul_iff_left]; exact and_iff_right hcop_aS2
        have hβ1 : β (∏ q ∈ S₂, q) = 1 := by dsimp only [β]; rw [if_pos ⟨S₂, hS₂, rfl⟩]
        by_cases hc : Nat.Coprime (∏ q ∈ S₁, q) (∏ q ∈ S₂, q)
        · rw [if_pos hc, if_pos (hcop_iff.mpr hc), hα_val a ha S₁ hS₁, hβ1, mul_one, mul_assoc]
        · rw [if_neg hc, if_neg (mt hcop_iff.mp hc)]
      rw [h1]; congr 1
      -- Reindex inner sum over S₂ ↦ n = ∏ S₂, then outer sum over (a, S₁) ↦ m = a * ∏ S₁
      have hinner : ∀ m : ℕ,
          ∑ S₂ ∈ ProfSet N_prof,
            (if Nat.Coprime m (∏ q ∈ S₂, q) then α m * β (∏ q ∈ S₂, q) * quadRem g X (m * (∏ q ∈ S₂, q)) else 0) =
          ∑ n ∈ Finset.Icc 1 N_lim,
            if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0 := by
        intro m
        have hinjN : Set.InjOn (fun S₂ : Finset ℕ => ∏ q ∈ S₂, q) ↑(ProfSet N_prof) := by
          intro T₁ h1 T₂ h2 heq
          have h := prod_disjoint_primes_inj (fun p hp => (hU_props p hp).1) (le_refl 1) (le_refl 1)
            (fun p hp h1 => (hU_props p hp).1.not_dvd_one h1) (fun p hp h1 => (hU_props p hp).1.not_dvd_one h1)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1) (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1)
            (by simpa using heq)
          exact h.2
        rw [← Finset.sum_image (f := fun n => if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) hinjN]
        refine Finset.sum_subset (Finset.image_subset_iff.mpr hN_maps) fun n _ hnot => ?_
        have hβ0 : β n = 0 := by
          dsimp only [β]; rw [if_neg]; rintro ⟨S₂, hS₂, rfl⟩
          exact hnot (Finset.mem_image_of_mem _ hS₂)
        rw [hβ0]; simp
      simp_rw [hinner]
      have hinjM : Set.InjOn (fun p : ℕ × Finset ℕ => p.1 * ∏ q ∈ p.2, q) ↑(A_set ×ˢ ProfSet M_prof) := by
        intro p₁ h1 p₂ h2 heq
        have ha1 := (Finset.mem_product.mp h1).1; have hS1 := (Finset.mem_product.mp h1).2
        have ha2 := (Finset.mem_product.mp h2).1; have hS2 := (Finset.mem_product.mp h2).2
        have h := prod_disjoint_primes_inj (fun p hp => (hU_props p hp).1)
          (hA_props p₁.1 ha1).1 (hA_props p₂.1 ha2).1
          (fun p hp => (hA_props p₁.1 ha1).2.2.2.2.1 p (List.mem_toFinset.mp hp))
          (fun p hp => (hA_props p₂.1 ha2).2.2.2.2.1 p (List.mem_toFinset.mp hp))
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1) heq
        exact Prod.ext h.1 h.2
      rw [← Finset.sum_image (f := fun m => ∑ n ∈ Finset.Icc 1 N_lim,
        if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0) hinjM]
      refine Finset.sum_subset (Finset.image_subset_iff.mpr hM_maps) fun m _ hnot => ?_
      have hα0 : α m = 0 := by
        dsimp only [α]; rw [dif_neg]; rintro ⟨a, ha, S₁, hS₁, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨(a, S₁), Finset.mem_product.mpr ⟨ha, hS₁⟩, rfl⟩)
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [hα0]; simp
    rw [hbilin_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (C_prof : ℝ))]
    have hdisp_bd := hdisp X M_lim N_lim α β (by omega)
      (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) hα_bd hβ_bd hα_sf hβ_sf
    have hinv_le : (1 : ℝ) / (C_prof : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hC_pos)]; exact_mod_cast hC_pos
    calc (1 / (C_prof : ℝ)) * |∑ m ∈ Finset.Icc 1 M_lim, ∑ n ∈ Finset.Icc 1 N_lim, _|
        ≤ 1 * (C_disp * (X : ℝ) ^ (9999 / 10000 : ℝ)) :=
          mul_le_mul hinv_le hdisp_bd (abs_nonneg _) zero_le_one
      _ = C_disp * (X : ℝ) ^ (9999 / 10000 : ℝ) := one_mul _
  -- Bound ActiveProfs.card ≤ C_box * Clog * X^{1/20000}
  have hActive_card : (ActiveProfs.card : ℝ) ≤ C_box * Clog * (X : ℝ) ^ (1 / 20000 : ℝ) := by
    let B := U.image P_box
    have hJ_len : ∀ J ∈ ActiveProfs, J.card ≤ 21620 ∧ ∀ P ∈ J, P ∈ B := by
      intro J hJ
      have hJ_mem := Finset.mem_filter.mp hJ
      obtain ⟨T₀, hT₀_pow, hT₀_eq⟩ := Finset.mem_image.mp hJ_mem.1
      have hmemB : ∀ P ∈ J, P ∈ B := by
        intro P hP; rw [← hT₀_eq] at hP
        rcases Multiset.mem_map.mp hP with ⟨p, hp, rfl⟩
        exact Finset.mem_image_of_mem P_box (Finset.mem_powerset.mp hT₀_pow hp)
      refine ⟨?_, hmemB⟩
      -- Bound J.card ≤ 21620 via prod(J) ≤ D_eff ≤ X^{1081/1000} and every P ∈ J ≥ z₀ = X^{1/20000}
      let xs := J.sort (· ≥ ·)
      have hxs_perm : Multiset.ofList xs = J := Multiset.sort_eq J (· ≥ ·)
      have hxs_ge : ∀ P ∈ xs, z₀ ≤ (P : ℝ) := by
        intro P hP
        have hPJ : P ∈ J := hxs_perm ▸ Multiset.mem_coe.mpr hP
        rw [← hT₀_eq] at hPJ
        rcases Multiset.mem_map.mp hPJ with ⟨p, hp, rfl⟩
        have hpU := Finset.mem_powerset.mp hT₀_pow hp
        exact (hU_props p hpU).2.2.1.trans (by exact_mod_cast hP_ge p (List.mem_toFinset.mp hpU))
      have hxs_prod_le : (xs.prod : ℝ) ≤ (X : ℝ) ^ (1081 / 1000 : ℝ) := by
        cases hxs : xs with
        | nil => simp; exact Real.one_le_rpow hX_ge1 (by norm_num)
        | cons _ _ =>
          have hpos_len : 0 < xs.length := by rw [hxs]; simp
          have hi : xs.length - 1 < xs.length := by omega
          have hpos_all : ∀ P ∈ xs, 1 ≤ P := fun P hP => by
            have := hxs_ge P hP; exact_mod_cast (by linarith : (1 : ℝ) ≤ (P : ℝ))
          have hcond := wfActive_greedy_cond b D_eff xs hpos_all hJ_mem.2 (xs.length - 1) hi
          have hlast_ge1 : (1 : ℝ) ≤ (xs.get ⟨xs.length - 1, hi⟩ : ℝ) := by
            exact_mod_cast hpos_all _ (List.get_mem ..)
          have hprod_eq : ((xs.take (xs.length - 1)).map (fun (P : ℕ) => (P : ℝ))).prod * (xs.get ⟨xs.length - 1, hi⟩ : ℝ) = (xs.prod : ℝ) := by
            have hdrop : xs.take (xs.length - 1) ++ [xs.get ⟨xs.length - 1, hi⟩] = xs := by
              have h1 := List.take_append_drop (xs.length - 1) xs
              have h2 : xs.drop (xs.length - 1) = [xs.get ⟨xs.length - 1, hi⟩] := by
                apply List.ext_getElem
                · simp; omega
                · intro k hk1 hk2
                  have hk0 : k = 0 := by simp at hk2; omega
                  subst hk0; simp
              rwa [h2] at h1
            conv_rhs => rw [← hdrop]
            rw [List.prod_append, List.prod_singleton, Nat.cast_mul]
            congr 1; induction (xs.take (xs.length - 1)) with
            | nil => simp
            | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, Nat.cast_mul, ih]
          have hleD : (xs.prod : ℝ) ≤ D_eff := by
            rw [← hprod_eq]
            have hdo_map2 : ∀ u : List ℕ,
                (List.map (fun (P : ℝ) => P) (do let a ← u; pure (a : ℝ))) = u.map (fun (P : ℕ) => (P : ℝ)) := by
              intro u; induction u with
              | nil => rfl
              | cons a t ih =>
                change (a : ℝ) :: (List.map (fun (P : ℝ) => P) (do let x ← t; pure (x : ℝ))) =
                  (a : ℝ) :: t.map (fun (P : ℕ) => (P : ℝ))
                rw [ih]
            rw [hdo_map2 (xs.take (xs.length - 1))] at hcond
            have hsq : (xs.get ⟨xs.length - 1, hi⟩ : ℝ) ≤ (xs.get ⟨xs.length - 1, hi⟩ : ℝ) ^ 2 := by nlinarith only [hlast_ge1]
            have hnn : 0 ≤ ((xs.take (xs.length - 1)).map (fun (P : ℕ) => (P : ℝ))).prod :=
              List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨P, _, rfl⟩; exact Nat.cast_nonneg P
            exact (mul_le_mul_of_nonneg_left hsq hnn).trans hcond
          rw [← hxs]
          exact hleD.trans (div_le_self (Real.rpow_nonneg hX_pos.le _) hQ1)
      have hz0_pow : z₀ ^ xs.length ≤ (xs.prod : ℝ) := by
        have h1 : ∀ l : List ℕ, (∀ P ∈ l, z₀ ≤ (P : ℝ)) → z₀ ^ l.length ≤ (l.prod : ℝ) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a l ihl =>
            intro h
            rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
            exact mul_le_mul (h a (List.mem_cons_self ..))
              (ihl fun P hP => h P (List.mem_cons_of_mem a hP)) (by positivity) (by linarith [h a (List.mem_cons_self ..)])
        exact h1 xs hxs_ge
      have hlog_bd' : (xs.length : ℝ) * ((1 / 20000 : ℝ) * Real.log (X : ℝ)) ≤ (1081 / 1000 : ℝ) * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by positivity) (hz0_pow.trans hxs_prod_le)
        rw [Real.log_pow, Real.log_rpow hX_pos, Real.log_rpow hX_pos] at h
        exact h
      have hlen_R : (xs.length : ℝ) ≤ 21620 := by
        have hmul : (xs.length : ℝ) * ((1 / 20000 : ℝ) * Real.log (X : ℝ)) ≤
            21620 * ((1 / 20000 : ℝ) * Real.log (X : ℝ)) := by linarith
        exact le_of_mul_le_mul_right hmul (by positivity)
      have hcard_eq : J.card = xs.length := by rw [← hxs_perm, Multiset.coe_card]
      rw [hcard_eq]; exact_mod_cast hlen_R
    have hcard_nat : ActiveProfs.card ≤ (B.card + 1) ^ 21620 := card_multisets_le_len ActiveProfs hJ_len
    have hB_le : (B.card : ℝ) ≤ (2 / η) * Real.log z + 2 :=
      boxRoundUp_image_card_le hη0 hη1 hz_ge2 U fun p hp => ⟨(hU_props p hp).1.two_le, (hU_props p hp).2.2.2.le⟩
    have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by
      dsimp only [z]; rw [Real.log_rpow hX_pos]; linarith only [hlogX1]
    have hB1_le : (B.card : ℝ) + 1 ≤ (2 * (10 ^ 20 : ℝ) + 4) * Real.log (X : ℝ) := by
      have h2η : 2 / η = 2 * (10 ^ 20 : ℝ) := by dsimp only [η]; norm_num
      rw [h2η] at hB_le
      have hmul : 2 * (10 ^ 20 : ℝ) * Real.log z ≤ 2 * (10 ^ 20 : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_left hlogz_le (by norm_num)
      linarith only [hB_le, hmul, hlogX1]
    have hlogpow : (Real.log (X : ℝ)) ^ (21620 : ℕ) ≤ Clog * (X : ℝ) ^ (1 / 20000 : ℝ) := by
      have h := hlog_bd (X : ℝ) hX_ge1
      rwa [show (21620 : ℝ) = ((21620 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    calc (ActiveProfs.card : ℝ) ≤ (((B.card + 1) ^ 21620 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = ((B.card : ℝ) + 1) ^ (21620 : ℕ) := by push_cast; rfl
      _ ≤ ((2 * (10 ^ 20 : ℝ) + 4) * Real.log (X : ℝ)) ^ (21620 : ℕ) :=
          pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hB1_le 21620
      _ = C_box * (Real.log (X : ℝ)) ^ (21620 : ℕ) := by rw [mul_pow, ← hCbox_eq]
      _ ≤ C_box * (Clog * (X : ℝ) ^ (1 / 20000 : ℝ)) := mul_le_mul_of_nonneg_left hlogpow hCbox_pos.le
      _ = C_box * Clog * (X : ℝ) ^ (1 / 20000 : ℝ) := by ring
  calc |∑ J ∈ ActiveProfs, (-1 : ℝ) ^ J.card * _|
      ≤ ∑ J ∈ ActiveProfs, |(-1 : ℝ) ^ J.card * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ ActiveProfs, (C_disp * (X : ℝ) ^ (9999 / 10000 : ℝ)) := Finset.sum_le_sum hJ_bound
    _ = (ActiveProfs.card : ℝ) * (C_disp * (X : ℝ) ^ (9999 / 10000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_box * Clog * (X : ℝ) ^ (1 / 20000 : ℝ)) * (C_disp * (X : ℝ) ^ (9999 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hActive_card (mul_nonneg hCdisp.le (Real.rpow_nonneg hX_pos.le _))
    _ = (C_box * Clog * C_disp) * ((X : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (9999 / 10000 : ℝ)) := by ring
    _ = (C_box * Clog * C_disp) * (X : ℝ) ^ (19999 / 20000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num

end Iwaniec1978
