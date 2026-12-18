import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.VanKampen

/-!
# Genus Reduction for Oriented Cone Dart Maps

Given a connected `ConeDartMap Γ` with `dmDefect P.map > 0`, we find a spanning tree `T`,
extract a simple dual cycle `β` in `E \ T`, cut along `β` to introduce two boundary disks
`B_+` and `B_-` (dropping genus defect by 2), and glue in a planar van Kampen capped picture
`D_β` and its mirror `cappedMirror D_β` (keeping the total 2-chain unchanged).
Strong induction on the genus defect yields a planar `ConeDartMap Γ` with the same 2-chain.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section PermHelpers

lemma sameOrbit_swap_mul_diff_mem {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) {a b x : α}
    (hdiff : ¬ SameOrbit π a b) :
    SameOrbit (Equiv.swap a b * π) x a ↔ SameOrbit π x a ∨ SameOrbit π x b := by
  have hne : a ≠ b := fun h => hdiff (h ▸ sameOrbit_refl π a)
  have hsame' := sameOrbit_swap_mul_diff π hdiff
  have hspec := swap_mul_sameOrbit_spec (Equiv.swap a b * π) hne hsame'
  have hid : Equiv.swap a b * (Equiv.swap a b * π) = π := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [hid] at hspec
  exact (hspec.2.1 x).symm

/-- Iterated left product of permutations `f (k - 1) * ... * f 0`. -/
def prefixPerm {α : Type*} (f : ℕ → Equiv.Perm α) : ℕ → Equiv.Perm α
  | 0 => 1
  | k + 1 => f k * prefixPerm f k

lemma prefixPerm_apply_of_fixed {α : Type*} (f : ℕ → Equiv.Perm α) (x : α) :
    ∀ n : ℕ, (∀ k < n, f k x = x) → prefixPerm f n x = x
  | 0, _ => rfl
  | n + 1, h => by
    change f n (prefixPerm f n x) = x
    rw [prefixPerm_apply_of_fixed f x n (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    exact h n (Nat.lt_succ_self n)

lemma prefixPerm_apply_of_disjoint {α : Type*} (f : ℕ → Equiv.Perm α) (n i : ℕ) (hi : i < n)
    (x : α) (hpre : ∀ k < i, f k x = x) (hpost : ∀ k, i < k → k < n → f k (f i x) = f i x) :
    prefixPerm f n x = f i x := by
  induction n with
  | zero => omega
  | succ m ih =>
    change f m (prefixPerm f m x) = f i x
    by_cases hlt : i < m
    · rw [ih hlt (fun k hk1 hk2 => hpost k hk1 (Nat.lt_succ_of_lt hk2))]
      exact hpost m hlt (Nat.lt_succ_self m)
    · have him : i = m := by omega
      subst him
      rw [prefixPerm_apply_of_fixed f x i hpre]

lemma sameOrbit_sumCongr_inl {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) (x y : α) :
    SameOrbit (Equiv.Perm.sumCongr π₁ π₂) (Sum.inl x) (Sum.inl y) ↔ SameOrbit π₁ x y := by
  have hpow : ∀ k : ℕ, ((Equiv.Perm.sumCongr π₁ π₂) ^ k) (Sum.inl x) = Sum.inl ((π₁ ^ k) x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        pow_succ', Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; rw [hpow] at hk; exact ⟨k, Sum.inl.inj hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hpow, hk]⟩

lemma not_sameOrbit_sumCongr_inl_inr {α β : Type*}
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) (x : α) (y : β) :
    ¬ SameOrbit (Equiv.Perm.sumCongr π₁ π₂) (Sum.inl x) (Sum.inr y) := by
  have hpow : ∀ k : ℕ, ((Equiv.Perm.sumCongr π₁ π₂) ^ k) (Sum.inl x) = Sum.inl ((π₁ ^ k) x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        pow_succ', Equiv.Perm.mul_apply]
  rintro ⟨k, hk⟩
  rw [hpow] at hk
  cases hk

end PermHelpers

section SpanningTreeAndDualCycle

lemma dmSameComp_of_conn (M : DartMap) (hconn : M.numComponents = 1) (u v : M.V) :
    M.SameComp u v := by
  have : Finite (Quot M.SameComp) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot M.SameComp)
  have h1 : Fintype.card (Quot M.SameComp) = 1 := by
    unfold DartMap.numComponents at hconn
    rwa [Nat.card_eq_fintype_card] at hconn
  have hsub : Subsingleton (Quot M.SameComp) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  exact (dmQuotSameCompIff M).mp (Subsingleton.elim _ _)

lemma dmNonemptyV_of_conn (M : DartMap) (hconn : M.numComponents = 1) : Nonempty M.V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : IsEmpty (Quot M.SameComp) :=
    ⟨fun q => by induction q using Quot.ind with | _ v => exact h.false v⟩
  have : Fintype (Quot M.SameComp) := Fintype.ofIsEmpty
  unfold DartMap.numComponents at hconn
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at hconn
  omega

lemma dmNumIsolated_eq_zero_of_conn (M : DartMap) (hconn : M.numComponents = 1)
    (hD : Nonempty M.D) : M.numIsolated = 0 := by
  rcases hD with ⟨d₀⟩
  unfold DartMap.numIsolated
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  push Not
  have hsc := dmSameComp_of_conn M hconn v (M.src d₀)
  cases hsc using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨d₀, rfl⟩
  | head hadj _ _ =>
    rcases hadj with ⟨d, rfl, _⟩
    exact ⟨d, rfl⟩

lemma dmNonemptyD_of_conn_defect_pos (M : DartMap) (hconn : M.numComponents = 1)
    (hdef : 0 < dmDefect M) : Nonempty M.D := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hV_nonempty := dmNonemptyV_of_conn M hconn
  rcases hV_nonempty with ⟨v₀⟩
  have hV1 : Fintype.card M.V = 1 := by
    have : Unique M.V :=
      ⟨⟨v₀⟩, fun v => by
        have hsc := dmSameComp_of_conn M hconn v v₀
        cases hsc using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hadj _ _ => rcases hadj with ⟨d, _, _⟩; exact (h.false d).elim⟩
    exact Fintype.card_unique
  have hE0 : M.numEdges = 0 := by
    unfold DartMap.numEdges
    rw [Fintype.card_eq_zero]
  have hDF0 : M.numDartFaces = 0 := by
    have : IsEmpty (Quot M.SameFace) :=
      ⟨fun q => by induction q using Quot.ind with | _ d => exact h.false d⟩
    have : Fintype (Quot M.SameFace) := Fintype.ofIsEmpty
    unfold DartMap.numDartFaces
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have hIso1 : M.numIsolated = 1 := by
    unfold DartMap.numIsolated
    have hfilt : Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v) = Finset.univ := by
      ext v; simp
    rw [hfilt, Finset.card_univ, hV1]
  unfold dmDefect DartMap.numFaces at hdef
  omega

/-- Reachability between vertices using only darts in a finset `T`. -/
def SameCompIn (M : DartMap) (T : Finset M.D) : M.V → M.V → Prop :=
  Relation.ReflTransGen (fun a b => ∃ d ∈ T, M.src d = a ∧ M.src (M.α d) = b)

lemma sameCompIn_mono (M : DartMap) {T₁ T₂ : Finset M.D} (hsub : T₁ ⊆ T₂) {u v : M.V}
    (h : SameCompIn M T₁ u v) : SameCompIn M T₂ u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, h1, h2⟩ => ⟨d, hsub hd, h1, h2⟩) _ _ h

lemma exists_crossing_dart (M : DartMap) (S : Finset M.V) {u v : M.V}
    (hu : u ∈ S) (hv : v ∉ S) (hcomp : M.SameComp u v) :
    ∃ d : M.D, M.src d ∈ S ∧ M.src (M.α d) ∉ S := by
  induction hcomp with
  | refl => exact (hv hu).elim
  | @tail b c _ hadj ih =>
    by_cases hb : b ∈ S
    · rcases hadj with ⟨d, rfl, rfl⟩
      exact ⟨d, hb, hv⟩
    · exact ih hb

/-- Every connected `DartMap` admits an `α`-closed spanning tree `T` of `2 * (|V| - 1)` darts. -/
lemma exists_spanning_tree (M : DartMap) (hconn : M.numComponents = 1) :
    ∃ T : Finset M.D,
      (∀ d ∈ T, M.α d ∈ T) ∧
      T.card = 2 * (Fintype.card M.V - 1) ∧
      ∀ u v : M.V, SameCompIn M T u v := by
  rcases dmNonemptyV_of_conn M hconn with ⟨v₀⟩
  suffices hgrow : ∀ (k : ℕ) (S : Finset M.V) (T : Finset M.D),
      Fintype.card M.V - S.card = k →
      S.Nonempty →
      (∀ d ∈ T, M.α d ∈ T) →
      (∀ d ∈ T, M.src d ∈ S) →
      T.card = 2 * (S.card - 1) →
      (∀ u ∈ S, ∀ v ∈ S, SameCompIn M T u v) →
      ∃ T' : Finset M.D,
        (∀ d ∈ T', M.α d ∈ T') ∧
        T'.card = 2 * (Fintype.card M.V - 1) ∧
        ∀ u v : M.V, SameCompIn M T' u v by
    have hcard0 : ({v₀} : Finset M.V).card = 1 := Finset.card_singleton v₀
    exact hgrow (Fintype.card M.V - 1) {v₀} ∅ (by rw [hcard0]) (Finset.singleton_nonempty v₀)
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (by simp)
      (fun u hu v hv => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact Relation.ReflTransGen.refl)
  intro k
  induction k with
  | zero =>
    intro S T hk _ hα _ hTcard hconnS
    have hScard : S.card = Fintype.card M.V := by
      have hle : S.card ≤ Fintype.card M.V := Finset.card_le_univ S
      omega
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
    refine ⟨T, hα, by rw [hTcard, hScard], fun u v => hconnS u ?_ v ?_⟩
    · rw [hSuniv]; exact Finset.mem_univ u
    · rw [hSuniv]; exact Finset.mem_univ v
  | succ k ih =>
    intro S T hk hSne hα hsrcS hTcard hconnS
    have hnot_univ : S ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Nat.sub_self] at hk
      omega
    have hex_out : ∃ w : M.V, w ∉ S := by
      by_contra hall
      push Not at hall
      exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hSne with ⟨u₀, hu₀⟩
    rcases hex_out with ⟨w, hw⟩
    rcases exists_crossing_dart M S hu₀ hw (dmSameComp_of_conn M hconn u₀ w) with ⟨d, hdS, hαd_notS⟩
    have hαd_notT : M.α d ∉ T := fun h => hαd_notS (hsrcS (M.α d) h)
    have hd_notT : d ∉ T := fun h => hαd_notT (hα d h)
    let S' : Finset M.V := insert (M.src (M.α d)) S
    let T' : Finset M.D := insert d (insert (M.α d) T)
    have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hαd_notS
    have hT'_card : T'.card = T.card + 2 := by
      have h1 : d ∉ insert (M.α d) T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨(M.α_ne_self d).symm, hd_notT⟩
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hαd_notT]
    have hsub : T ⊆ T' := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hα' : ∀ x ∈ T', M.α x ∈ T' := by
      intro x hx
      simp only [T', Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hx
      · exact Or.inr (Or.inl rfl)
      · rw [M.α_invol]; exact Or.inl rfl
      · exact Or.inr (Or.inr (hα x hx))
    have hsrcS' : ∀ x ∈ T', M.src x ∈ S' := by
      intro x hx
      simp only [T', Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact Finset.mem_insert_of_mem hdS
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsrcS x hx)
    have hconnS' : ∀ u ∈ S', ∀ v ∈ S', SameCompIn M T' u v := by
      have hstep_fwd : SameCompIn M T' (M.src d) (M.src (M.α d)) :=
        Relation.ReflTransGen.single ⟨d, Finset.mem_insert_self _ _, rfl, rfl⟩
      have hstep_bwd : SameCompIn M T' (M.src (M.α d)) (M.src d) :=
        Relation.ReflTransGen.single
          ⟨M.α d, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, by rw [M.α_invol]⟩
      intro u hu v hv
      simp only [S', Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.trans hstep_bwd
          (sameCompIn_mono M hsub (hconnS (M.src d) hdS v hv))
      · exact Relation.ReflTransGen.trans
          (sameCompIn_mono M hsub (hconnS u hu (M.src d) hdS)) hstep_fwd
      · exact sameCompIn_mono M hsub (hconnS u hu v hv)
    have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    exact ih S' T' (by omega) ⟨M.src (M.α d), Finset.mem_insert_self _ _⟩
      hα' hsrcS' (by omega) hconnS'

/-- Any finite `α`-paired multigraph with at least as many undirected edges as active vertices
    (`2 * A.card ≤ R.card`, `0 < R.card`) contains a simple cycle of distinct vertices and edges. -/
lemma exists_simple_cycle_in_multigraph {Q D : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D]
    (α : Equiv.Perm D) (hα_invol : ∀ d, α (α d) = d) (hα_ne : ∀ d, α d ≠ d)
    (f : D → Q) (A : Finset Q) (R : Finset D)
    (hR_α : ∀ d ∈ R, α d ∈ R) (hR_f : ∀ d ∈ R, f d ∈ A)
    (hcard : 2 * A.card ≤ R.card) (hR_pos : 0 < R.card) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (d : Fin r → D),
      (∀ i, d i ∈ R) ∧
      Function.Injective d ∧
      (∀ i j, d i ≠ α (d j)) ∧
      (∀ i : Fin r, f (α (d i)) = f (d ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
      Function.Injective (fun i => f (d i)) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A R with
  | ind n ih =>
    by_cases hloop : ∃ d₀ ∈ R, f (α d₀) = f d₀
    · rcases hloop with ⟨d₀, hd₀, hfeq⟩
      refine ⟨1, le_refl 1, fun _ => d₀, fun _ => hd₀,
        fun i j _ => Fin.ext (by omega), fun _ _ => (hα_ne d₀).symm,
        fun _ => hfeq, fun i j _ => Fin.ext (by omega)⟩
    · push Not at hloop
      by_cases hdeg0 : ∃ q ∈ A, (R.filter (fun d => f d = q)).card = 0
      · rcases hdeg0 with ⟨q, hqA, hq0⟩
        have hno : ∀ d ∈ R, f d ≠ q := by
          intro d hd heq
          have hmem : d ∈ R.filter (fun d => f d = q) := Finset.mem_filter.mpr ⟨hd, heq⟩
          rw [Finset.card_eq_zero.mp hq0] at hmem
          exact Finset.notMem_empty d hmem
        have hA'card : (A.erase q).card < n := by
          rw [Finset.card_erase_of_mem hqA, hn]
          have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q, hqA⟩
          omega
        exact ih (A.erase q).card hA'card (A.erase q) R hR_α
          (fun d hd => Finset.mem_erase.mpr ⟨hno d hd, hR_f d hd⟩)
          (by rw [Finset.card_erase_of_mem hqA]; omega) hR_pos rfl
      · by_cases hdeg1 : ∃ q ∈ A, (R.filter (fun d => f d = q)).card = 1
        · rcases hdeg1 with ⟨q, hqA, hq1⟩
          rcases Finset.card_eq_one.mp hq1 with ⟨d₀, hd₀_eq⟩
          have hd₀_mem : d₀ ∈ R.filter (fun d => f d = q) := by rw [hd₀_eq]; simp
          have hd₀R : d₀ ∈ R := (Finset.mem_filter.mp hd₀_mem).1
          have hfd₀ : f d₀ = q := (Finset.mem_filter.mp hd₀_mem).2
          have hαd₀R : α d₀ ∈ R := hR_α d₀ hd₀R
          have hαf_ne : f (α d₀) ≠ q := by rw [← hfd₀]; exact hloop d₀ hd₀R
          have hA_ge2 : 2 ≤ A.card := by
            have h1 : f (α d₀) ∈ A.erase q := Finset.mem_erase.mpr ⟨hαf_ne, hR_f (α d₀) hαd₀R⟩
            have hpos := Finset.card_pos.mpr ⟨f (α d₀), h1⟩
            rw [Finset.card_erase_of_mem hqA] at hpos
            omega
          let R' : Finset D := (R.erase d₀).erase (α d₀)
          have hR'card : R'.card = R.card - 2 := by
            have h1 : α d₀ ∈ R.erase d₀ := Finset.mem_erase.mpr ⟨hα_ne d₀, hαd₀R⟩
            rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hd₀R]
            omega
          have hR'_α : ∀ d ∈ R', α d ∈ R' := by
            intro d hd
            simp only [R', Finset.mem_erase] at hd ⊢
            refine ⟨fun h => hd.2.1 (by rw [← hα_invol d, h, hα_invol]),
              fun h => hd.1 (by rw [← hα_invol d, h]), hR_α d hd.2.2⟩
          have hR'_f : ∀ d ∈ R', f d ∈ A.erase q := by
            intro d hd
            simp only [R', Finset.mem_erase] at hd
            refine Finset.mem_erase.mpr ⟨fun hfq => ?_, hR_f d hd.2.2⟩
            have hmem : d ∈ R.filter (fun x => f x = q) := Finset.mem_filter.mpr ⟨hd.2.2, hfq⟩
            rw [hd₀_eq, Finset.mem_singleton] at hmem
            exact hd.2.1 hmem
          have hA'card : (A.erase q).card < n := by
            rw [Finset.card_erase_of_mem hqA, hn]; omega
          rcases ih (A.erase q).card hA'card (A.erase q) R' hR'_α hR'_f
            (by rw [Finset.card_erase_of_mem hqA, hR'card]; omega)
            (by rw [hR'card]; omega) rfl with ⟨r, hr, d, hdR', hinj, hneα, hstep, hfinj⟩
          exact ⟨r, hr, d, fun i => (Finset.mem_erase.mp (Finset.mem_erase.mp (hdR' i)).2).2,
            hinj, hneα, hstep, hfinj⟩
        · have hdeg2 : ∀ q ∈ A, 2 ≤ (R.filter (fun d => f d = q)).card := by
            intro q hq
            have h0 : (R.filter (fun d => f d = q)).card ≠ 0 := fun h => hdeg0 ⟨q, hq, h⟩
            have h1 : (R.filter (fun d => f d = q)).card ≠ 1 := fun h => hdeg1 ⟨q, hq, h⟩
            omega
          -- Consider simple trails `L : List D` with `L ≠ []` and distinct visited vertices
          let IsTrail (L : List D) : Prop :=
            ∃ hne : L ≠ [],
              (∀ d ∈ L, d ∈ R) ∧
              (∀ (i : ℕ) (hi : i + 1 < L.length),
                f (α (L[i]'(Nat.lt_of_succ_lt hi))) = f (L[i + 1]'hi)) ∧
              (L.map f ++ [f (α (L.getLast hne))]).Nodup
          have hlen_le : ∀ L, IsTrail L → L.length ≤ A.card := by
            intro L ⟨hne, hmem, _, hnodup⟩
            have hsub : (L.map f ++ [f (α (L.getLast hne))]).toFinset ⊆ A := by
              intro q hq
              rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_singleton] at hq
              rcases hq with ⟨d, hdL, rfl⟩ | rfl
              · exact hR_f d (hmem d hdL)
              · exact hR_f _ (hR_α _ (hmem _ (List.getLast_mem hne)))
            have hcard_list := List.toFinset_card_of_nodup hnodup
            have hle := Finset.card_le_card hsub
            rw [hcard_list, List.length_append, List.length_map, List.length_singleton] at hle
            omega
          have hex_trail : ∃ m : ℕ, ∃ L : List D, IsTrail L ∧ L.length = m := by
            rcases Finset.card_pos.mp hR_pos with ⟨d₀, hd₀⟩
            refine ⟨1, [d₀], ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, rfl⟩
            · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact hd₀
            · intro i hi; simp at hi
            · simp only [List.map_cons, List.map_nil, List.getLast_singleton, List.cons_append,
                List.nil_append, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
              exact ⟨(hloop d₀ hd₀).symm, by simp⟩
          -- Pick a trail `L` of maximum length
          let P_len : ℕ → Prop := fun m => ∃ L : List D, IsTrail L ∧ L.length = m
          have hbound : ∀ m, P_len m → m ≤ A.card := fun m ⟨L, hL, hm⟩ => hm ▸ hlen_le L hL
          have hmax_ex : ∃ m, P_len m ∧ ∀ m', P_len m' → m' ≤ m := by
            classical
            let S_len : Finset ℕ := (Finset.range (A.card + 1)).filter P_len
            rcases hex_trail with ⟨m₀, hLm₀⟩
            have hneS : S_len.Nonempty :=
              ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound m₀ hLm₀)), hLm₀⟩⟩
            refine ⟨S_len.max' hneS, (Finset.mem_filter.mp (Finset.max'_mem S_len hneS)).2, ?_⟩
            intro m' hm'
            exact Finset.le_max' S_len m'
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound m' hm')), hm'⟩)
          rcases hmax_ex with ⟨m, ⟨L, ⟨hneL, hmemL, hstepL, hnodupL⟩, hLlen⟩, hmax⟩
          let dLast : D := L.getLast hneL
          let qEnd : Q := f (α dLast)
          have hdLastR : dLast ∈ R := hmemL dLast (List.getLast_mem hneL)
          have hqEndA : qEnd ∈ A := hR_f (α dLast) (hR_α dLast hdLastR)
          have hdeg_end : 2 ≤ (R.filter (fun d => f d = qEnd)).card := hdeg2 qEnd hqEndA
          have hαlast_mem : α dLast ∈ R.filter (fun d => f d = qEnd) :=
            Finset.mem_filter.mpr ⟨hR_α dLast hdLastR, rfl⟩
          have hex_e : ∃ e ∈ R.filter (fun d => f d = qEnd), e ≠ α dLast := by
            have hpos : 0 < ((R.filter (fun d => f d = qEnd)).erase (α dLast)).card := by
              rw [Finset.card_erase_of_mem hαlast_mem]; omega
            rcases Finset.card_pos.mp hpos with ⟨e, he⟩
            exact ⟨e, (Finset.mem_erase.mp he).2, (Finset.mem_erase.mp he).1⟩
          rcases hex_e with ⟨e, he_filt, he_ne⟩
          have heR : e ∈ R := (Finset.mem_filter.mp he_filt).1
          have hfe : f e = qEnd := (Finset.mem_filter.mp he_filt).2
          have hfαe_ne_end : f (α e) ≠ qEnd := by rw [← hfe]; exact hloop e heR
          have hfαe_mem : f (α e) ∈ L.map f := by
            by_contra hnotin
            have hne_ext : L ++ [e] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _)
            have hlast_ext : (L ++ [e]).getLast hne_ext = e := List.getLast_append_singleton L
            have hnodup_ext : ((L ++ [e]).map f ++ [f (α ((L ++ [e]).getLast hne_ext))]).Nodup := by
              rw [hlast_ext, List.map_append, List.map_singleton, hfe, List.append_assoc]
              have heq : L.map f ++ ([qEnd] ++ [f (α e)]) = (L.map f ++ [qEnd]) ++ [f (α e)] := by
                simp [List.append_assoc]
              rw [heq, List.nodup_append]
              refine ⟨hnodupL, List.nodup_singleton _, ?_⟩
              intro a ha b hb
              rw [List.mem_singleton] at hb
              subst hb
              rw [List.mem_append, List.mem_singleton] at ha
              rintro rfl
              rcases ha with ha | ha
              · exact hnotin ha
              · exact hfαe_ne_end ha
            have hstep_ext : ∀ (i : ℕ) (hi : i + 1 < (L ++ [e]).length),
                f (α ((L ++ [e])[i]'(Nat.lt_of_succ_lt hi))) = f ((L ++ [e])[i + 1]'hi) := by
              intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hilt : i + 1 < L.length
              · rw [List.getElem_append_left (Nat.lt_of_succ_lt hilt), List.getElem_append_left hilt]
                exact hstepL i hilt
              · have hieq : i = L.length - 1 := by omega
                have hposL : 0 < L.length := List.length_pos_of_ne_nil hneL
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have hsub0 : i + 1 - L.length = 0 := by omega
                simp only [hsub0, List.getElem_cons_zero, hfe]
                have hget : L[i]'(by omega) = dLast := by
                  simp only [dLast, List.getLast_eq_getElem]
                  congr 1
                rw [hget]
            have htrail_ext : IsTrail (L ++ [e]) :=
              ⟨hne_ext, fun d hd => by
                rw [List.mem_append, List.mem_singleton] at hd
                rcases hd with hd | rfl
                · exact hmemL d hd
                · exact heR, hstep_ext, hnodup_ext⟩
            have hle := hmax (L.length + 1) ⟨L ++ [e], htrail_ext, by simp⟩
            omega
          -- Find index `k < L.length` with `f L[k] = f (α e)`
          rcases List.mem_iff_getElem.mp hfαe_mem with ⟨k, hk_lt, hk_eq⟩
          rw [List.length_map] at hk_lt
          rw [List.getElem_map] at hk_eq
          let C : List D := L.drop k ++ [e]
          have hClen : C.length = L.length - k + 1 := by simp [C]
          have hr_ge2 : 2 ≤ C.length := by omega
          have hC_get : ∀ i : Fin C.length,
              C[i.1]'i.2 = if hi : i.1 < L.length - k then L[k + i.1]'(by omega) else e := by
            intro i
            dsimp only [C]
            by_cases hi : i.1 < L.length - k
            · have hlt_drop : i.1 < (L.drop k).length := by simp; omega
              rw [List.getElem_append_left hlt_drop, List.getElem_drop]
              simp only [hi, ↓reduceDIte]
            · have hge_drop : (L.drop k).length ≤ i.1 := by simp; omega
              rw [List.getElem_append_right hge_drop]
              have hsub0 : i.1 - (L.drop k).length = 0 := by simp; omega
              simp only [hsub0, List.getElem_cons_zero, hi, ↓reduceDIte]
          have hC_nodup_f : (C.map f).Nodup := by
            have hdrop_eq : (L.map f ++ [qEnd]).drop k = C.map f := by
              rw [List.drop_append_of_le_length (by rw [List.length_map]; omega),
                ← List.map_drop, List.map_append, List.map_singleton, hfe]
            rw [← hdrop_eq]
            exact hnodupL.drop
          have hfinj : Function.Injective (fun i : Fin C.length => f (C[i.1]'i.2)) := by
            intro i j hij
            have h1 : (C.map f)[i.1]'(by rw [List.length_map]; exact i.2) =
                (C.map f)[j.1]'(by rw [List.length_map]; exact j.2) := by
              rw [List.getElem_map, List.getElem_map]; exact hij
            have hval := (List.Nodup.getElem_inj_iff hC_nodup_f).mp h1
            exact Fin.ext hval
          have hC_step : ∀ i : Fin C.length,
              f (α (C[i.1]'i.2)) = f (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
            intro i
            rw [hC_get i, hC_get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩]
            by_cases hi1 : i.1 + 1 < L.length - k
            · have hi : i.1 < L.length - k := by omega
              have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hi, hmod, hi1, ↓reduceDIte]
              have := hstepL (k + i.1) (by omega)
              simpa [Nat.add_assoc] using this
            · by_cases hi : i.1 < L.length - k
              · have hieq : i.1 = L.length - k - 1 := by omega
                have hmod : (i.1 + 1) % C.length = L.length - k := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hnot : ¬ (i.1 + 1) % C.length < L.length - k := by omega
                simp only [hi, hnot, ↓reduceDIte, hfe]
                have hget : L[k + i.1]'(by omega) = dLast := by
                  simp only [dLast, List.getLast_eq_getElem]
                  congr 1; omega
                rw [hget]
              · have hieq : i.1 = L.length - k := by omega
                have hmod : (i.1 + 1) % C.length = 0 := by
                  have : i.1 + 1 = C.length := by omega
                  rw [this, Nat.mod_self]
                have hpos : (i.1 + 1) % C.length < L.length - k := by omega
                simp only [hi, hpos, ↓reduceDIte]
                simp only [hmod, Nat.add_zero]
                exact hk_eq.symm
          have hC_ne_α : ∀ i j : Fin C.length, C[i.1]'i.2 ≠ α (C[j.1]'j.2) := by
            intro i j hEq
            have hfEq : f (C[i.1]'i.2) =
                f (C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
              rw [hEq, hC_step j]
            have hi_eq := congrArg Fin.val
              (hfinj (a₁ := i) (a₂ := ⟨(j.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩) hfEq)
            dsimp only at hi_eq
            by_cases hj1 : j.1 + 1 < L.length - k
            · have hj : j.1 < L.length - k := by omega
              have hmod : (j.1 + 1) % C.length = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hi_lt : i.1 < L.length - k := by omega
              rw [hC_get i, hC_get j] at hEq
              simp only [hi_lt, hj, ↓reduceDIte] at hEq
              have hki : k + i.1 = k + j.1 + 1 := by omega
              have hL_eq : L[k + j.1 + 1]'(by omega) = L[k + i.1]'(by omega) := by congr 1; omega
              have hfback : f (α (L[k + j.1 + 1]'(by omega))) = f (L[k + j.1]'(by omega)) := by
                rw [hL_eq, hEq, hα_invol]
              have hget_next : f (α (L[k + j.1 + 1]'(by omega))) =
                  (L.map f ++ [qEnd])[k + j.1 + 2]'(by simp; omega) := by
                by_cases hlt2 : k + j.1 + 2 < L.length
                · rw [List.getElem_append_left (by simp; exact hlt2), List.getElem_map]
                  exact hstepL (k + j.1 + 1) hlt2
                · have heq2 : k + j.1 + 2 = L.length := by omega
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub : k + j.1 + 2 - (L.map f).length = 0 := by simp; omega
                  simp only [hsub, List.getElem_cons_zero]
                  have hlast' : L[k + j.1 + 1]'(by omega) = dLast := by
                    simp only [dLast, List.getLast_eq_getElem]; congr 1; omega
                  rw [hlast']
              have hget_curr : f (L[k + j.1]'(by omega)) =
                  (L.map f ++ [qEnd])[k + j.1]'(by simp; omega) := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_map]
              rw [hget_next, hget_curr] at hfback
              have hidx_eq := (List.Nodup.getElem_inj_iff hnodupL).mp hfback
              omega
            · by_cases hj : j.1 < L.length - k
              · have hjeq : j.1 = L.length - k - 1 := by omega
                have hmod : (j.1 + 1) % C.length = L.length - k := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hnot : ¬ i.1 < L.length - k := by omega
                rw [hC_get i, hC_get j] at hEq
                simp only [hnot, hj, ↓reduceDIte] at hEq
                have hlast' : L[k + j.1]'(by omega) = dLast := by
                  simp only [dLast, List.getLast_eq_getElem]; congr 1; omega
                rw [hlast'] at hEq
                exact he_ne hEq
              · have hjeq : j.1 = L.length - k := by omega
                have hmod : (j.1 + 1) % C.length = 0 := by
                  have : j.1 + 1 = C.length := by omega
                  rw [this, Nat.mod_self]
                have hi0 : i.1 = 0 := by omega
                have hi_lt : i.1 < L.length - k := by omega
                rw [hC_get i, hC_get j] at hEq
                simp only [hi_lt, hj, ↓reduceDIte] at hEq
                have hLk_eq : L[k]'hk_lt = L[k + i.1]'(by omega) := by congr 1; omega
                have hfk_next : f (α (L[k]'hk_lt)) = qEnd := by
                  rw [hLk_eq, hEq, hα_invol, hfe]
                have hget_next : f (α (L[k]'hk_lt)) =
                    (L.map f ++ [qEnd])[k + 1]'(by simp; omega) := by
                  by_cases hlt1 : k + 1 < L.length
                  · rw [List.getElem_append_left (by simp; exact hlt1), List.getElem_map]
                    exact hstepL k hlt1
                  · have heq1 : k + 1 = L.length := by omega
                    rw [List.getElem_append_right (by simp; omega)]
                    have hsub : k + 1 - (L.map f).length = 0 := by simp; omega
                    simp only [hsub, List.getElem_cons_zero]
                    have hlast' : L[k]'hk_lt = dLast := by
                      simp only [dLast, List.getLast_eq_getElem]; congr 1; omega
                    rw [hlast']
                have hget_end : qEnd =
                    (L.map f ++ [qEnd])[L.length]'(by simp) := by
                  rw [List.getElem_append_right (by simp)]
                  have hsub : L.length - (L.map f).length = 0 := by simp
                  simp only [hsub, List.getElem_cons_zero]
                have hfk_eq : (L.map f ++ [qEnd])[k + 1]'(by simp; omega) =
                    (L.map f ++ [qEnd])[L.length]'(by simp) :=
                  hget_next.symm.trans (hfk_next.trans hget_end)
                have hidx_eq := (List.Nodup.getElem_inj_iff hnodupL).mp hfk_eq
                have hlast' : L[k + i.1]'(by omega) = dLast := by
                  simp only [dLast, List.getLast_eq_getElem]; congr 1; omega
                rw [hlast'] at hEq
                exact he_ne (by rw [← hα_invol e, ← hEq])
          refine ⟨C.length, by omega, fun i => C[i.1]'i.2, ?_, ?_, hC_ne_α, hC_step, hfinj⟩
          · intro i
            dsimp only
            rw [hC_get i]
            split_ifs with hi
            · exact hmemL _ (List.getElem_mem _)
            · exact heR
          · intro i j hij
            exact hfinj (congrArg f hij)

/-- A connected `DartMap` with positive genus defect has a spanning tree `T` and a
    simple dual cycle `d : Fin r → M.D` disjoint from `T`. -/
lemma exists_dual_simple_cycle (M : DartMap) (hconn : M.numComponents = 1)
    (hdef : 0 < dmDefect M) :
    ∃ (T : Finset M.D) (r : ℕ) (hr : 1 ≤ r) (d : Fin r → M.D),
      (∀ x ∈ T, M.α x ∈ T) ∧
      (∀ u v : M.V, SameCompIn M T u v) ∧
      (∀ i, d i ∉ T) ∧
      (∀ i, M.α (d i) ∉ T) ∧
      Function.Injective d ∧
      (∀ i j, d i ≠ M.α (d j)) ∧
      (∀ i : Fin r, SameOrbit M.φ (M.α (d i)) (d ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i j : Fin r, SameOrbit M.φ (d i) (d j) → i = j) := by
  classical
  rcases exists_spanning_tree M hconn with ⟨T, hT_α, hT_card, hT_conn⟩
  have hD : Nonempty M.D := dmNonemptyD_of_conn_defect_pos M hconn hdef
  have hIso0 : M.numIsolated = 0 := dmNumIsolated_eq_zero_of_conn M hconn hD
  have hVpos : 1 ≤ Fintype.card M.V := Fintype.card_pos_iff.mpr (dmNonemptyV_of_conn M hconn)
  have h2E := dmTwoMulNumEdges M
  have hdef_even := dartMap_defect_nonneg_and_even M
  have hdef_ge2 : 2 ≤ dmDefect M := by
    rcases hdef_even.2 with ⟨k, hk⟩
    omega
  let R : Finset M.D := Finset.univ \ T
  have hR_card : R.card = Fintype.card M.D - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hT_le : T.card ≤ Fintype.card M.D := Finset.card_le_univ T
  have : Finite (Quot (SameOrbit M.φ)) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot (SameOrbit M.φ))
  have hF_card : Fintype.card (Quot (SameOrbit M.φ)) = M.numDartFaces := by
    change Fintype.card (Quot (SameOrbit M.φ)) = Nat.card (Quot (SameOrbit M.φ))
    rw [Nat.card_eq_fintype_card]
  have hF_pos : 0 < M.numDartFaces := by
    rw [← hF_card]
    rcases hD with ⟨d₀⟩
    exact Fintype.card_pos_iff.mpr ⟨Quot.mk (SameOrbit M.φ) d₀⟩
  have hR_ge : 2 * Fintype.card (Quot (SameOrbit M.φ)) ≤ R.card := by
    unfold dmDefect DartMap.numFaces at hdef_ge2
    omega
  have hR_α : ∀ x ∈ R, M.α x ∈ R := by
    intro x hx
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
    intro hmem
    have := hT_α (M.α x) hmem
    rw [M.α_invol] at this
    exact hx this
  rcases exists_simple_cycle_in_multigraph M.α M.α_invol M.α_ne_self
      (Quot.mk (SameOrbit M.φ)) Finset.univ R hR_α (fun _ _ => Finset.mem_univ _)
      (by rw [Finset.card_univ]; exact hR_ge) (by omega) with
    ⟨r, hr, d, hdR, hd_inj, hd_neα, hstep, hfinj⟩
  refine ⟨T, r, hr, d, hT_α, hT_conn, ?_, ?_, hd_inj, hd_neα, ?_, ?_⟩
  · intro i; exact (Finset.mem_sdiff.mp (hdR i)).2
  · intro i; exact (Finset.mem_sdiff.mp (hR_α (d i) (hdR i))).2
  · intro i
    exact (quot_mk_eq_iff_sameOrbit (π := M.φ)).mp (hstep i)
  · intro i j hij
    exact hfinj ((quot_mk_eq_iff_sameOrbit (π := M.φ)).mpr hij)

end SpanningTreeAndDualCycle

section HoledConeMaps

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A cone dart map with a designated finite set of boundary holes whose darts carry
    only signed letters and group elements (no graph edges). -/
structure HoledConeMap {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) where
  map : DartMap
  holes : Finset map.V
  letter : map.D → SignedLetter S
  edge : ∀ d : map.D, map.src d ∉ holes → OrientedEdge Γ
  edge_letter : ∀ d (hd : map.src d ∉ holes), (edge d hd).letter = letter d
  follow_σ : ∀ d (hd : map.src d ∉ holes),
    (edge (map.σ d) (by rw [map.src_σ]; exact hd)).src = (edge d hd).dst
  g : map.D → ConeGroup Γ
  g_σ : ∀ d : map.D, g (map.σ d) = g d * evalLetter Γ (letter d)
  match_α_letter : ∀ d : map.D, letter (map.α d) = invLetter (letter d)
  match_α_g : ∀ d : map.D, g (map.α d) = g d * evalLetter Γ (letter d)

/-- Total 2-chain contributed by all non-hole darts of a `HoledConeMap`. -/
noncomputable def HoledConeMap.innerChain {Γ : LabeledGraph S V} (H : HoledConeMap Γ) : Chain2 Γ :=
  ∑ d : { d : H.map.D // H.map.src d ∉ H.holes }, triChain Γ (H.g d.1) (H.edge d.1 d.2)

/-- Convert a hole-free `HoledConeMap` into a `ConeDartMap`. -/
def HoledConeMap.toConeDartMap {Γ : LabeledGraph S V} (H : HoledConeMap Γ)
    (hEmpty : H.holes = ∅) : ConeDartMap Γ where
  map := H.map
  edge d := H.edge d (by rw [hEmpty]; exact Finset.notMem_empty _)
  g := H.g
  follow_σ d := H.follow_σ d (by rw [hEmpty]; exact Finset.notMem_empty _)
  g_σ d := by rw [H.edge_letter]; exact H.g_σ d
  match_α d := by rw [H.edge_letter, H.edge_letter]; exact H.match_α_letter d
  g_α d := by rw [H.edge_letter]; exact H.match_α_g d

lemma HoledConeMap.toConeDartMap_chain {Γ : LabeledGraph S V} (H : HoledConeMap Γ)
    (hEmpty : H.holes = ∅) :
    (H.toConeDartMap hEmpty).chain = H.innerChain := by
  unfold ConeDartMap.chain HoledConeMap.innerChain HoledConeMap.toConeDartMap
  let e : H.map.D ≃ { d : H.map.D // H.map.src d ∉ H.holes } :=
    { toFun := fun d => ⟨d, by rw [hEmpty]; exact Finset.notMem_empty _⟩
      invFun := fun d => d.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Specification of a boundary hole `B` of length `r ≥ 1` with no internal `α`-pairs and
    pairwise distinct face cycles around its darts. -/
structure BoundaryDisk {Γ : LabeledGraph S V} (H : HoledConeMap Γ) (B : H.map.V) (r : ℕ) where
  hr : 1 ≤ r
  hB : B ∈ H.holes
  b : Fin r → H.map.D
  b_src : ∀ i, H.map.src (b i) = B
  b_inj : Function.Injective b
  b_surj : ∀ d, H.map.src d = B → ∃ i, b i = d
  b_σ : ∀ i : Fin r, H.map.σ (b i) = b ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
  b_no_internal : ∀ i, H.map.src (H.map.α (b i)) ≠ B
  b_distinct_faces : ∀ i j, SameOrbit H.map.φ (b i) (b j) → i = j

noncomputable def BoundaryDisk.find {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r) (d : H.map.D) (hd : H.map.src d = B) : Fin r :=
  Classical.choose (bd.b_surj d hd)

lemma BoundaryDisk.b_find {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r) (d : H.map.D) (hd : H.map.src d = B) :
    bd.b (bd.find d hd) = d :=
  Classical.choose_spec (bd.b_surj d hd)

lemma BoundaryDisk.find_b {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r) (i : Fin r) :
    bd.find (bd.b i) (bd.b_src i) = i :=
  bd.b_inj (bd.b_find (bd.b i) (bd.b_src i))

lemma BoundaryDisk.b_σ_inv {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r) (i : Fin r) :
    H.map.σ⁻¹ (bd.b i) = bd.b ⟨(i.1 + r - 1) % r, Nat.mod_lt _ (by have := bd.hr; omega)⟩ := by
  have hr := bd.hr
  apply H.map.σ.injective
  have hinv : H.map.σ (H.map.σ⁻¹ (bd.b i)) = bd.b i := Equiv.apply_symm_apply _ _
  rw [hinv, bd.b_σ]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.mod_add_mod]
  have h1 : i.1 + r - 1 + 1 = i.1 + r := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

end HoledConeMaps

section CutDualCycle

/-- Cut a `DartMap` `M` along a dual simple cycle `d : Fin r → M.D`, introducing two new
    boundary vertices `Sum.inr false` (`B_+`) and `Sum.inr true` (`B_-`). -/
noncomputable def cutDualα (M : DartMap) (r : ℕ) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) :
    Equiv.Perm (M.D ⊕ (Bool × Fin r)) := by
  classical
  let toFun : M.D ⊕ (Bool × Fin r) → M.D ⊕ (Bool × Fin r) := fun z =>
    match z with
    | Sum.inl x =>
      if hx : ∃ i, x = d i then Sum.inr (false, Classical.choose hx)
      else if hx' : ∃ i, x = M.α (d i) then Sum.inr (true, Classical.choose hx')
      else Sum.inl (M.α x)
    | Sum.inr (false, i) => Sum.inl (d i)
    | Sum.inr (true, i) => Sum.inl (M.α (d i))
  have hinvol : ∀ z, toFun (toFun z) = z := by
    intro z
    cases z with
    | inl x =>
      by_cases hx : ∃ i, x = d i
      · simp only [toFun, hx, ↓reduceDIte]
        exact congrArg Sum.inl (Classical.choose_spec hx).symm
      · by_cases hx' : ∃ i, x = M.α (d i)
        · simp only [toFun, hx, hx', ↓reduceDIte]
          exact congrArg Sum.inl (Classical.choose_spec hx').symm
        · simp only [toFun, hx, hx', ↓reduceDIte]
          have hnot1 : ¬ ∃ i, M.α x = d i := by
            rintro ⟨i, hi⟩
            exact hx' ⟨i, by rw [← M.α_invol x, hi]⟩
          have hnot2 : ¬ ∃ i, M.α x = M.α (d i) := by
            rintro ⟨i, hi⟩
            exact hx ⟨i, M.α.injective hi⟩
          simp only [hnot1, hnot2, ↓reduceDIte, M.α_invol]
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b
      · have hex : ∃ j, d i = d j := ⟨i, rfl⟩
        simp only [toFun, hex, ↓reduceDIte]
        congr 2
        exact hd_inj (Classical.choose_spec hex).symm
      · have hnot : ¬ ∃ j, M.α (d i) = d j := fun ⟨j, hj⟩ => hd_neα j i hj.symm
        have hex : ∃ j, M.α (d i) = M.α (d j) := ⟨i, rfl⟩
        simp only [toFun, hnot, hex, ↓reduceDIte]
        congr 2
        exact hd_inj (M.α.injective (Classical.choose_spec hex).symm)
  exact ⟨toFun, toFun, hinvol, hinvol⟩

lemma cutDualα_inl_d (M : DartMap) (r : ℕ) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) (i : Fin r) :
    cutDualα M r d hd_inj hd_neα (Sum.inl (d i)) = Sum.inr (false, i) := by
  classical
  have hrev : cutDualα M r d hd_inj hd_neα (Sum.inr (false, i)) = Sum.inl (d i) := rfl
  have hinvol : ∀ z, cutDualα M r d hd_inj hd_neα (cutDualα M r d hd_inj hd_neα z) = z := fun z => by
    exact (cutDualα M r d hd_inj hd_neα).left_inv z
  rw [← hrev, hinvol]

lemma cutDualα_inl_c (M : DartMap) (r : ℕ) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) (i : Fin r) :
    cutDualα M r d hd_inj hd_neα (Sum.inl (M.α (d i))) = Sum.inr (true, i) := by
  have hrev : cutDualα M r d hd_inj hd_neα (Sum.inr (true, i)) = Sum.inl (M.α (d i)) := rfl
  have hinvol : ∀ z, cutDualα M r d hd_inj hd_neα (cutDualα M r d hd_inj hd_neα z) = z := fun z =>
    (cutDualα M r d hd_inj hd_neα).left_inv z
  rw [← hrev, hinvol]

lemma cutDualα_inl_other (M : DartMap) (r : ℕ) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j))
    (x : M.D) (h1 : ∀ i, x ≠ d i) (h2 : ∀ i, x ≠ M.α (d i)) :
    cutDualα M r d hd_inj hd_neα (Sum.inl x) = Sum.inl (M.α x) := by
  change (if hx : ∃ i, x = d i then _ else if hx' : ∃ i, x = M.α (d i) then _ else Sum.inl (M.α x)) = _
  have hn1 : ¬ ∃ i, x = d i := fun ⟨i, hi⟩ => h1 i hi
  have hn2 : ¬ ∃ i, x = M.α (d i) := fun ⟨i, hi⟩ => h2 i hi
  simp only [hn1, hn2, ↓reduceDIte]

lemma cutDualα_inr_false (M : DartMap) (r : ℕ) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) (i : Fin r) :
    cutDualα M r d hd_inj hd_neα (Sum.inr (false, i)) = Sum.inl (d i) := rfl

lemma cutDualα_inr_true (M : DartMap) (r : ℕ) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) (i : Fin r) :
    cutDualα M r d hd_inj hd_neα (Sum.inr (true, i)) = Sum.inl (M.α (d i)) := rfl

/-- Boundary rotation on `Bool × Fin r`: decreasing on `false` (`B_+`), increasing on `true` (`B_-`). -/
def cutBoundaryσ (r : ℕ) (hr : 1 ≤ r) : Equiv.Perm (Bool × Fin r) where
  toFun p :=
    if p.1 then (true, finSuccPerm r (by omega) p.2)
    else (false, (finSuccPerm r (by omega))⁻¹ p.2)
  invFun p :=
    if p.1 then (true, (finSuccPerm r (by omega))⁻¹ p.2)
    else (false, finSuccPerm r (by omega) p.2)
  left_inv p := by
    rcases p with ⟨b, i⟩
    cases b <;> simp
  right_inv p := by
    rcases p with ⟨b, i⟩
    cases b <;> simp

/-- The cut `DartMap` obtained by slicing `M` along the dual simple cycle `d : Fin r → M.D`. -/
noncomputable def cutDualMap (M : DartMap) (r : ℕ) (hr : 1 ≤ r) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) : DartMap where
  V := M.V ⊕ Bool
  finV := inferInstance
  decV := inferInstance
  D := M.D ⊕ (Bool × Fin r)
  finD := inferInstance
  decD := inferInstance
  src z := match z with
    | Sum.inl x => Sum.inl (M.src x)
    | Sum.inr p => Sum.inr p.1
  α := cutDualα M r d hd_inj hd_neα
  σ := Equiv.Perm.sumCongr M.σ (cutBoundaryσ r hr)
  α_invol z := (cutDualα M r d hd_inj hd_neα).left_inv z
  α_ne_self z h := by
    cases z with
    | inl x =>
      by_cases h1 : ∃ i, x = d i
      · rcases h1 with ⟨i, rfl⟩
        rw [cutDualα_inl_d] at h; cases h
      · by_cases h2 : ∃ i, x = M.α (d i)
        · rcases h2 with ⟨i, rfl⟩
          rw [cutDualα_inl_c] at h; cases h
        · rw [cutDualα_inl_other M r d hd_inj hd_neα x
              (fun i hi => h1 ⟨i, hi⟩) (fun i hi => h2 ⟨i, hi⟩)] at h
          exact M.α_ne_self x (Sum.inl.inj h)
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b <;> cases h
  src_σ z := by
    cases z with
    | inl x => exact congrArg Sum.inl (M.src_σ x)
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b <;> rfl
  σ_trans z₁ z₂ hz := by
    cases z₁ with
    | inl x₁ =>
      cases z₂ with
      | inr p₂ => cases hz
      | inl x₂ =>
        rcases M.σ_trans x₁ x₂ (Sum.inl.inj hz) with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpow : ∀ n : ℕ, ((Equiv.Perm.sumCongr M.σ (cutBoundaryσ r hr)) ^ n) (Sum.inl x₁) =
            Sum.inl ((M.σ ^ n) x₁) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
              pow_succ', Equiv.Perm.mul_apply]
        rw [hpow, hk]
    | inr p₁ =>
      cases z₂ with
      | inl x₂ => cases hz
      | inr p₂ =>
        rcases p₁ with ⟨b₁, i₁⟩
        rcases p₂ with ⟨b₂, i₂⟩
        have hb : b₁ = b₂ := Sum.inr.inj hz
        subst hb
        have hpow_r : ∀ (n : ℕ) (p : Bool × Fin r),
            ((Equiv.Perm.sumCongr M.σ (cutBoundaryσ r hr)) ^ n) (Sum.inr p) =
              Sum.inr (((cutBoundaryσ r hr) ^ n) p) := by
          intro n p
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inr,
              pow_succ', Equiv.Perm.mul_apply]
        cases b₁
        · have hpow_f : ∀ n : ℕ, ((cutBoundaryσ r hr) ^ n) (false, i₁) =
              (false, ((finSuccPerm r (by omega))⁻¹ ^ n) i₁) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih]
              change (false, (finSuccPerm r (by omega))⁻¹ (((finSuccPerm r (by omega))⁻¹ ^ n) i₁)) = _
              rw [pow_succ', Equiv.Perm.mul_apply]
          have hinv : SameOrbit (finSuccPerm r (by omega))⁻¹ i₁ i₂ :=
            (sameOrbit_inv (finSuccPerm r (by omega)) i₁ i₂).mpr (finSuccPerm_trans r (by omega) i₁ i₂)
          rcases hinv with ⟨m, hm⟩
          exact ⟨m, by rw [hpow_r, hpow_f, hm]⟩
        · have hpow_t : ∀ n : ℕ, ((cutBoundaryσ r hr) ^ n) (true, i₁) =
              (true, ((finSuccPerm r (by omega)) ^ n) i₁) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih]
              change (true, finSuccPerm r (by omega) (((finSuccPerm r (by omega)) ^ n) i₁)) = _
              rw [pow_succ', Equiv.Perm.mul_apply]
          rcases finSuccPerm_trans r (by omega) i₁ i₂ with ⟨k, hk⟩
          exact ⟨k, by rw [hpow_r, hpow_t, hk]⟩

lemma cutDualMap_sameCompAfterDelete (M : DartMap) (T : Finset M.D)
    (hT_conn : ∀ u v : M.V, SameCompIn M T u v)
    (r : ℕ) (hr : 1 ≤ r) (d : Fin r → M.D)
    (hd_notT : ∀ i, d i ∉ T) (hc_notT : ∀ i, M.α (d i) ∉ T)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) :
    let Mc := cutDualMap M r hr d hd_inj hd_neα
    ∀ u v : M.V, Mc.SameCompAfterDelete {Sum.inr false, Sum.inr true} (Sum.inl u) (Sum.inl v) := by
  intro Mc u v
  have hnot_mem : ∀ w : M.V, (Sum.inl w : Mc.V) ∉ ({Sum.inr false, Sum.inr true} : Finset Mc.V) := by
    intro w h
    change (Sum.inl w : M.V ⊕ Bool) ∈ ({Sum.inr false, Sum.inr true} : Finset (M.V ⊕ Bool)) at h
    simp at h
  refine ⟨hnot_mem u, hnot_mem v, ?_⟩
  have hsc := hT_conn u v
  induction hsc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨x, hxT, rfl, rfl⟩
    refine Relation.ReflTransGen.tail ih ⟨hnot_mem _, hnot_mem _, ⟨Sum.inl x, rfl, ?_⟩⟩
    change Mc.src (cutDualα M r d hd_inj hd_neα (Sum.inl x)) = Sum.inl (M.src (M.α x))
    rw [cutDualα_inl_other M r d hd_inj hd_neα x
      (fun i hi => hd_notT i (hi ▸ hxT)) (fun i hi => hc_notT i (hi ▸ hxT))]
    rfl

lemma cutDualMap_conn (M : DartMap) (T : Finset M.D)
    (hT_conn : ∀ u v : M.V, SameCompIn M T u v)
    (r : ℕ) (hr : 1 ≤ r) (d : Fin r → M.D)
    (hd_notT : ∀ i, d i ∉ T) (hc_notT : ∀ i, M.α (d i) ∉ T)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j)) :
    (cutDualMap M r hr d hd_inj hd_neα).numComponents = 1 := by
  let Mc := cutDualMap M r hr d hd_inj hd_neα
  let i0 : Fin r := ⟨0, by omega⟩
  have hbase : ∀ u v : M.V, Mc.SameComp (Sum.inl u) (Sum.inl v) := fun u v => by
    have h := cutDualMap_sameCompAfterDelete M T hT_conn r hr d hd_notT hc_notT hd_inj hd_neα u v
    exact Relation.ReflTransGen.mono (fun _ _ h' => h'.2.2) _ _ h.2.2
  have hpos : Mc.SameComp (Sum.inr false) (Sum.inl (M.src (d i0))) :=
    Relation.ReflTransGen.single ⟨Sum.inr (false, i0), rfl, rfl⟩
  have hneg : Mc.SameComp (Sum.inr true) (Sum.inl (M.src (M.α (d i0)))) :=
    Relation.ReflTransGen.single ⟨Sum.inr (true, i0), rfl, rfl⟩
  unfold DartMap.numComponents
  have : Unique (Quot Mc.SameComp) :=
    ⟨⟨Quot.mk Mc.SameComp (Sum.inl (M.src (d i0)))⟩, fun q => by
      induction q using Quot.ind with
      | _ v =>
        cases v with
        | inl u => exact Quot.sound (hbase u (M.src (d i0)))
        | inr b =>
          cases b
          · exact Quot.sound hpos
          · exact Quot.sound (dmSameCompTrans Mc hneg (hbase _ _))⟩
  exact Nat.card_unique

/-- Face-count and boundary-orbit separation for `cutDualMap`:
    `φ_cut` has `M.numDartFaces + r` orbits and the `2r` boundary darts lie in `2r` distinct orbits. -/
lemma cutDualMap_faces_and_orbits (M : DartMap) (r : ℕ) (hr : 1 ≤ r) (d : Fin r → M.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j))
    (hface_step : ∀ i : Fin r, SameOrbit M.φ (M.α (d i)) (d ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (hface_inj : ∀ i j : Fin r, SameOrbit M.φ (d i) (d j) → i = j) :
    let Mc := cutDualMap M r hr d hd_inj hd_neα
    Mc.numDartFaces = M.numDartFaces + r ∧
    ∀ p₁ p₂ : Bool × Fin r, SameOrbit Mc.φ (Sum.inr p₁) (Sum.inr p₂) → p₁ = p₂ := by
  intro Mc
  let predFin (k : ℕ) (hk : k < r) : Fin r := ⟨(k + r - 1) % r, Nat.mod_lt _ (by omega)⟩
  let Pstep (k : ℕ) : Equiv.Perm (M.D ⊕ (Bool × Fin r)) :=
    if hk : k < r then
      let i : Fin r := ⟨k, hk⟩
      let j : Fin r := predFin k hk
      Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j)) *
        Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i)) *
        Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j)))
    else 1
  let φ0 : Equiv.Perm (M.D ⊕ (Bool × Fin r)) := Equiv.Perm.sumCongr M.φ (1 : Equiv.Perm (Bool × Fin r))
  -- Identify `Mc.φ = prefixPerm Pstep r * φ0`
  have hPstep_eval : ∀ (k : ℕ) (hk : k < r),
      let i : Fin r := ⟨k, hk⟩
      let j : Fin r := predFin k hk
      Pstep k (Sum.inl (M.α (d j))) = Sum.inr (false, j) ∧
      Pstep k (Sum.inr (false, j)) = Sum.inl (d i) ∧
      Pstep k (Sum.inl (d i)) = Sum.inr (true, i) ∧
      Pstep k (Sum.inr (true, i)) = Sum.inl (M.α (d j)) ∧
      ∀ z, z ≠ Sum.inl (d i) → z ≠ Sum.inl (M.α (d j)) →
        z ≠ Sum.inr (false, j) → z ≠ Sum.inr (true, i) → Pstep k z = z := by
    intro k hk
    let i : Fin r := ⟨k, hk⟩
    let j : Fin r := predFin k hk
    have hne_dc : (Sum.inl (d i) : M.D ⊕ (Bool × Fin r)) ≠ Sum.inl (M.α (d j)) :=
      fun h => hd_neα i j (Sum.inl.inj h)
    have hPdef : Pstep k = Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j)) *
        Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i)) *
        Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j))) := by
      dsimp only [Pstep]; simp only [hk, ↓reduceDIte]; rfl
    have hne_ft : (Sum.inr (false, j) : M.D ⊕ (Bool × Fin r)) ≠ Sum.inr (true, i) := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hPdef]
      change Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j))
        (Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i))
          (Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j))) (Sum.inl (M.α (d j))))) = _
      rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hne_dc (by simp),
        Equiv.swap_apply_left]
    · rw [hPdef]
      change Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j))
        (Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i))
          (Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j))) (Sum.inr (false, j)))) = _
      have hs1 : Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j)))
          (Sum.inr (false, j) : M.D ⊕ (Bool × Fin r)) = Sum.inr (false, j) :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      have hs2 : Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i))
          (Sum.inr (false, j) : M.D ⊕ (Bool × Fin r)) = Sum.inr (false, j) :=
        Equiv.swap_apply_of_ne_of_ne (by simp) hne_ft
      rw [hs1, hs2, Equiv.swap_apply_right]
    · rw [hPdef]
      change Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j))
        (Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i))
          (Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j))) (Sum.inl (d i)))) = _
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by simp) hne_ft.symm]
    · rw [hPdef]
      change Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j))
        (Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i))
          (Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j))) (Sum.inr (true, i)))) = _
      have hs1 : Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j)))
          (Sum.inr (true, i) : M.D ⊕ (Bool × Fin r)) = Sum.inr (true, i) :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      rw [hs1, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hne_dc.symm (by simp)]
    · intro z h1 h2 h3 h4
      rw [hPdef]
      change Equiv.swap (Sum.inl (d i)) (Sum.inr (false, j))
        (Equiv.swap (Sum.inl (M.α (d j))) (Sum.inr (true, i))
          (Equiv.swap (Sum.inl (d i)) (Sum.inl (M.α (d j))) z)) = z
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h2 h4,
        Equiv.swap_apply_of_ne_of_ne h1 h3]
  have hpred_inj : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < r) (hk₂ : k₂ < r),
      predFin k₁ hk₁ = predFin k₂ hk₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ hEq
    have hval := congrArg Fin.val hEq
    dsimp only [predFin] at hval
    have h1 : ((k₁ + r - 1) % r + 1) % r = k₁ := by
      rw [Nat.mod_add_mod, show k₁ + r - 1 + 1 = k₁ + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk₁]
    have h2 : ((k₂ + r - 1) % r + 1) % r = k₂ := by
      rw [Nat.mod_add_mod, show k₂ + r - 1 + 1 = k₂ + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk₂]
    rw [← h1, ← h2, hval]
  have hφ_eq : Mc.φ = prefixPerm Pstep r * φ0 := by
    ext z
    cases z with
    | inl x =>
      change cutDualα M r d hd_inj hd_neα (Sum.inl (M.σ⁻¹ x)) = prefixPerm Pstep r (Sum.inl (M.φ x))
      by_cases hx1 : ∃ j : Fin r, M.σ⁻¹ x = d j
      · rcases hx1 with ⟨j, hj⟩
        rw [hj, cutDualα_inl_d]
        have hφx : M.φ x = M.α (d j) := by change M.α (M.σ⁻¹ x) = M.α (d j); rw [hj]
        rw [hφx]
        let k : ℕ := (j.1 + 1) % r
        have hk : k < r := Nat.mod_lt _ (by omega)
        have hpred_k : predFin k hk = j := by
          apply Fin.ext; dsimp only [predFin, k]
          by_cases hlt : j.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + r - 1 = j.1 + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.2]
          · have hjeq : j.1 + 1 = r := by omega
            rw [hjeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have heval := hPstep_eval k hk
        have hstep_k : Pstep k (Sum.inl (M.α (d j))) = Sum.inr (false, j) := by
          rw [← hpred_k]; exact heval.1
        rw [prefixPerm_apply_of_disjoint Pstep r k hk (Sum.inl (M.α (d j))), hstep_k]
        · intro t ht
          have htr : t < r := lt_trans ht hk
          refine (hPstep_eval t htr).2.2.2.2 _ ?_ ?_ (by simp) (by simp)
          · intro h; exact hd_neα ⟨t, htr⟩ j (Sum.inl.inj h).symm
          · intro h
            have htj := hd_inj (M.α.injective (Sum.inl.inj h))
            have htk := hpred_inj htr hk (htj.symm.trans hpred_k.symm)
            omega
        · intro t htk htr
          rw [hstep_k]
          refine (hPstep_eval t htr).2.2.2.2 _ (by simp) (by simp) ?_ (by simp)
          intro h
          have htj : predFin t htr = j := (Prod.mk.inj (Sum.inr.inj h)).2.symm
          have htk' := hpred_inj htr hk (htj.trans hpred_k.symm)
          omega
      · by_cases hx2 : ∃ i : Fin r, M.σ⁻¹ x = M.α (d i)
        · rcases hx2 with ⟨i, hi⟩
          rw [hi, cutDualα_inl_c]
          have hφx : M.φ x = d i := by change M.α (M.σ⁻¹ x) = d i; rw [hi, M.α_invol]
          rw [hφx]
          have heval := hPstep_eval i.1 i.2
          have hstep_i : Pstep i.1 (Sum.inl (d i)) = Sum.inr (true, i) := heval.2.2.1
          rw [prefixPerm_apply_of_disjoint Pstep r i.1 i.2 (Sum.inl (d i)), hstep_i]
          · intro t ht
            have htr : t < r := lt_trans ht i.2
            refine (hPstep_eval t htr).2.2.2.2 _ ?_ ?_ (by simp) (by simp)
            · intro h
              have hti := congrArg Fin.val (hd_inj (Sum.inl.inj h))
              dsimp only at hti; omega
            · intro h; exact hd_neα i (predFin t htr) (Sum.inl.inj h)
          · intro t hti htr
            rw [hstep_i]
            refine (hPstep_eval t htr).2.2.2.2 _ (by simp) (by simp) (by simp) ?_
            intro h
            have hti' := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2
            dsimp only at hti'; omega
        · rw [cutDualα_inl_other M r d hd_inj hd_neα (M.σ⁻¹ x)
              (fun j hj => hx1 ⟨j, hj⟩) (fun i hi => hx2 ⟨i, hi⟩)]
          change Sum.inl (M.φ x) = prefixPerm Pstep r (Sum.inl (M.φ x))
          symm
          apply prefixPerm_apply_of_fixed
          intro t htr
          refine (hPstep_eval t htr).2.2.2.2 _ ?_ ?_ (by simp) (by simp)
          · intro h
            apply hx2
            refine ⟨⟨t, htr⟩, ?_⟩
            have hEq : M.α (M.σ⁻¹ x) = d ⟨t, htr⟩ := Sum.inl.inj h
            rw [← M.α_invol (M.σ⁻¹ x), hEq]
          · intro h
            apply hx1
            refine ⟨predFin t htr, ?_⟩
            have hEq : M.α (M.σ⁻¹ x) = M.α (d (predFin t htr)) := Sum.inl.inj h
            exact M.α.injective hEq
    | inr p =>
      rcases p with ⟨b, idx⟩
      cases b
      · have hσinv : (cutBoundaryσ r hr)⁻¹ (false, idx) =
            (false, ⟨(idx.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := rfl
        change cutDualα M r d hd_inj hd_neα (Sum.inr ((cutBoundaryσ r hr)⁻¹ (false, idx))) =
          prefixPerm Pstep r (Sum.inr (false, idx))
        rw [hσinv, cutDualα_inr_false]
        let k : ℕ := (idx.1 + 1) % r
        have hk : k < r := Nat.mod_lt _ (by omega)
        have hpred_k : predFin k hk = idx := by
          apply Fin.ext; dsimp only [predFin, k]
          by_cases hlt : idx.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hlt, show idx.1 + 1 + r - 1 = idx.1 + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt idx.2]
          · have hjeq : idx.1 + 1 = r := by omega
            rw [hjeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hstep_k : Pstep k (Sum.inr (false, idx)) = Sum.inl (d ⟨k, hk⟩) := by
          rw [← hpred_k]; exact (hPstep_eval k hk).2.1
        symm
        rw [prefixPerm_apply_of_disjoint Pstep r k hk (Sum.inr (false, idx)), hstep_k]
        · intro t ht
          have htr : t < r := lt_trans ht hk
          refine (hPstep_eval t htr).2.2.2.2 _ (by simp) (by simp) ?_ (by simp)
          intro h
          have htj : predFin t htr = idx := (Prod.mk.inj (Sum.inr.inj h)).2.symm
          have := hpred_inj htr hk (htj.trans hpred_k.symm)
          omega
        · intro t htk htr
          rw [hstep_k]
          refine (hPstep_eval t htr).2.2.2.2 _ ?_ ?_ (by simp) (by simp)
          · intro h
            have hEq := congrArg Fin.val (hd_inj (Sum.inl.inj h))
            dsimp only at hEq; omega
          · intro h; exact hd_neα ⟨k, hk⟩ (predFin t htr) (Sum.inl.inj h)
      · have hσinv : (cutBoundaryσ r hr)⁻¹ (true, idx) = (true, predFin idx.1 idx.2) := by
          change (true, (finSuccPerm r (by omega))⁻¹ idx) = _
          rfl
        change cutDualα M r d hd_inj hd_neα (Sum.inr ((cutBoundaryσ r hr)⁻¹ (true, idx))) =
          prefixPerm Pstep r (Sum.inr (true, idx))
        rw [hσinv, cutDualα_inr_true]
        have hstep_i : Pstep idx.1 (Sum.inr (true, idx)) = Sum.inl (M.α (d (predFin idx.1 idx.2))) :=
          (hPstep_eval idx.1 idx.2).2.2.2.1
        symm
        rw [prefixPerm_apply_of_disjoint Pstep r idx.1 idx.2 (Sum.inr (true, idx)), hstep_i]
        · intro t ht
          have htr : t < r := lt_trans ht idx.2
          refine (hPstep_eval t htr).2.2.2.2 _ (by simp) (by simp) (by simp) ?_
          intro h
          have hEq := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2
          dsimp only at hEq; omega
        · intro t hti htr
          rw [hstep_i]
          refine (hPstep_eval t htr).2.2.2.2 _ ?_ ?_ (by simp) (by simp)
          · intro h; exact hd_neα ⟨t, htr⟩ (predFin idx.1 idx.2) (Sum.inl.inj h).symm
          · intro h
            have hEq := hd_inj (M.α.injective (Sum.inl.inj h))
            have := hpred_inj idx.2 htr hEq
            omega
  -- Inductively track orbit counts and boundary separation for `π k := prefixPerm Pstep k * φ0`
  let π (k : ℕ) : Equiv.Perm (M.D ⊕ (Bool × Fin r)) := prefixPerm Pstep k * φ0
  have hinv : ∀ k ≤ r,
      numOrbits (π k) + k = numOrbits M.φ + 2 * r ∧
      (∀ (i : Fin r), k ≤ i.1 →
        ∀ z, SameOrbit (π k) (Sum.inl (d i)) z ↔ SameOrbit φ0 (Sum.inl (d i)) z) ∧
      (∀ (i : Fin r), k ≤ i.1 →
        ∀ z, SameOrbit (π k) (Sum.inr (false, predFin i.1 i.2)) z ↔
          z = Sum.inr (false, predFin i.1 i.2)) ∧
      (∀ (i : Fin r), k ≤ i.1 →
        ∀ z, SameOrbit (π k) (Sum.inr (true, i)) z ↔ z = Sum.inr (true, i)) ∧
      (∀ (i : Fin r) (hi : i.1 < k),
        ¬ SameOrbit (π k) (Sum.inr (false, predFin i.1 i.2)) (Sum.inr (true, i)) ∧
        (∀ z, SameOrbit (π k) (Sum.inr (false, predFin i.1 i.2)) z →
          z = Sum.inr (false, predFin i.1 i.2) ∨ ∃ x : M.D, z = Sum.inl x ∧ SameOrbit M.φ (d i) x) ∧
        (∀ z, SameOrbit (π k) (Sum.inr (true, i)) z →
          z = Sum.inr (true, i) ∨ ∃ x : M.D, z = Sum.inl x ∧ SameOrbit M.φ (d i) x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun _ _ _ => Iff.rfl, ?_, ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
      · change numOrbits (1 * φ0) + 0 = numOrbits M.φ + 2 * r
        rw [one_mul, add_zero]
        dsimp only [φ0]
        rw [numOrbits_sumCongr, numOrbits_one, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      · intro i _ z
        have hfix : ∀ t : ℕ, (φ0 ^ t) (Sum.inr (false, predFin i.1 i.2)) =
            Sum.inr (false, predFin i.1 i.2) := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl
        constructor
        · rintro ⟨t, ht⟩
          have ht' : (φ0 ^ t) (Sum.inr (false, predFin i.1 i.2)) = z := by
            simpa [π, prefixPerm] using ht
          rw [hfix] at ht'; exact ht'.symm
        · rintro rfl; exact sameOrbit_refl _ _
      · intro i _ z
        have hfix : ∀ t : ℕ, (φ0 ^ t) (Sum.inr (true, i)) = Sum.inr (true, i) := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl
        constructor
        · rintro ⟨t, ht⟩
          have ht' : (φ0 ^ t) (Sum.inr (true, i)) = z := by
            simpa [π, prefixPerm] using ht
          rw [hfix] at ht'; exact ht'.symm
        · rintro rfl; exact sameOrbit_refl _ _
    | succ k ih =>
      intro hkr
      have hk_lt : k < r := by omega
      rcases ih (by omega) with ⟨hnum, hd_out, hbf_out, hbt_out, hdone⟩
      let i : Fin r := ⟨k, hk_lt⟩
      let j : Fin r := predFin k hk_lt
      let a := (Sum.inl (d i) : M.D ⊕ (Bool × Fin r))
      let c := (Sum.inl (M.α (d j)) : M.D ⊕ (Bool × Fin r))
      let bp := (Sum.inr (false, j) : M.D ⊕ (Bool × Fin r))
      let bm := (Sum.inr (true, i) : M.D ⊕ (Bool × Fin r))
      let π1 := Equiv.swap a c * π k
      let π2 := Equiv.swap c bm * π1
      let π3 := Equiv.swap a bp * π2
      have hπ_succ : π (k + 1) = π3 := by
        dsimp only [π, π3, π2, π1, prefixPerm, Pstep]
        simp only [hk_lt, ↓reduceDIte, mul_assoc, a, c, bp, bm, i, j]
      have hsame_ac_M : SameOrbit M.φ (d i) (M.α (d j)) := by
        have h := hface_step j
        have hidx : (⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
          apply Fin.ext; dsimp only [j, predFin, i]
          rw [Nat.mod_add_mod, show k + r - 1 + 1 = k + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk_lt]
        rw [hidx] at h
        exact sameOrbit_symm h
      have hsame_ac : SameOrbit (π k) a c :=
        (hd_out i (le_refl k) c).mpr ((sameOrbit_sumCongr_inl M.φ 1 (d i) (M.α (d j))).mpr hsame_ac_M)
      have hne_ac : a ≠ c := fun h => hd_neα i j (Sum.inl.inj h)
      have hnum1 : numOrbits π1 = numOrbits (π k) + 1 := numOrbits_swap_mul_same (π k) hne_ac hsame_ac
      have hnot_ac1 : ¬ SameOrbit π1 a c := not_sameOrbit_swap_mul_same (π k) hne_ac hsame_ac
      have hspec1 := swap_mul_sameOrbit_spec (π k) hne_ac hsame_ac
      have hnot_bm_a : ¬ SameOrbit (π k) bm a := fun h => by
        have := (hbt_out i (le_refl k) a).mp h; simp [a] at this
      have hnot_bm_c : ¬ SameOrbit (π k) bm c := fun h =>
        hnot_bm_a (sameOrbit_trans h (sameOrbit_symm hsame_ac))
      have hbm1 : ∀ z, SameOrbit π1 bm z ↔ z = bm := fun z =>
        (sameOrbit_swap_mul_outside (π k) hnot_bm_a hnot_bm_c).trans (hbt_out i (le_refl k) z)
      have hnot_c_bm1 : ¬ SameOrbit π1 c bm := fun h => by
        have := (hbm1 c).mp (sameOrbit_symm h); simp [c, bm] at this
      have hnum2 : numOrbits π2 + 1 = numOrbits π1 := numOrbits_swap_mul_diff π1 hnot_c_bm1
      have hnot_bp_a : ¬ SameOrbit (π k) bp a := fun h => by
        have := (hbf_out i (le_refl k) a).mp h; simp [a] at this
      have hnot_bp_c : ¬ SameOrbit (π k) bp c := fun h =>
        hnot_bp_a (sameOrbit_trans h (sameOrbit_symm hsame_ac))
      have hbp1 : ∀ z, SameOrbit π1 bp z ↔ z = bp := fun z =>
        (sameOrbit_swap_mul_outside (π k) hnot_bp_a hnot_bp_c).trans (hbf_out i (le_refl k) z)
      have hnot_bp_c1 : ¬ SameOrbit π1 bp c := fun h => by
        have := (hbp1 c).mp h; simp [c, bp] at this
      have hnot_bp_bm1 : ¬ SameOrbit π1 bp bm := fun h => by
        have := (hbp1 bm).mp h; simp [bp, bm] at this
      have hbp2 : ∀ z, SameOrbit π2 bp z ↔ z = bp := fun z =>
        (sameOrbit_swap_mul_outside π1 hnot_bp_c1 hnot_bp_bm1).trans (hbp1 z)
      have hnot_a_bp2 : ¬ SameOrbit π2 a bp := fun h => by
        have := (hbp2 a).mp (sameOrbit_symm h); simp [a, bp] at this
      have hnum3 : numOrbits π3 + 1 = numOrbits π2 := numOrbits_swap_mul_diff π2 hnot_a_bp2
      -- Any `x` outside `a`'s, `bp`'s, `bm`'s `π k`-orbits keeps its exact orbit in `π3`
      have houtside : ∀ x, ¬ SameOrbit (π k) x a → ¬ SameOrbit (π k) x bp → ¬ SameOrbit (π k) x bm →
          ∀ z, SameOrbit π3 x z ↔ SameOrbit (π k) x z := by
        intro x hxa hxbp hxbm z
        have hxc : ¬ SameOrbit (π k) x c := fun h => hxa (sameOrbit_trans h (sameOrbit_symm hsame_ac))
        have h1 : ∀ y, SameOrbit π1 x y ↔ SameOrbit (π k) x y :=
          fun y => sameOrbit_swap_mul_outside (π k) hxa hxc
        have hxc1 : ¬ SameOrbit π1 x c := fun h => hxc ((h1 c).mp h)
        have hxbm1 : ¬ SameOrbit π1 x bm := fun h => hxbm ((h1 bm).mp h)
        have h2 : ∀ y, SameOrbit π2 x y ↔ SameOrbit π1 x y :=
          fun y => sameOrbit_swap_mul_outside π1 hxc1 hxbm1
        have hxa2 : ¬ SameOrbit π2 x a := fun h => hxa ((h1 a).mp ((h2 a).mp h))
        have hxbp2 : ¬ SameOrbit π2 x bp := fun h => hxbp ((h1 bp).mp ((h2 bp).mp h))
        exact (sameOrbit_swap_mul_outside π2 hxa2 hxbp2).trans ((h2 z).trans (h1 z))
      rw [hπ_succ]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro i' hi' z
        have hne_i : i' ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
        have hnot_a : ¬ SameOrbit (π k) (Sum.inl (d i')) a := fun h => by
          have h0 := (hd_out i (le_refl k) (Sum.inl (d i'))).mp (sameOrbit_symm h)
          exact hne_i (hface_inj i' i (sameOrbit_symm ((sameOrbit_sumCongr_inl M.φ 1 _ _).mp h0)))
        have hnot_bp : ¬ SameOrbit (π k) (Sum.inl (d i')) bp := fun h => by
          have := (hbf_out i (le_refl k) (Sum.inl (d i'))).mp (sameOrbit_symm h); cases this
        have hnot_bm : ¬ SameOrbit (π k) (Sum.inl (d i')) bm := fun h => by
          have := (hbt_out i (le_refl k) (Sum.inl (d i'))).mp (sameOrbit_symm h); cases this
        exact (houtside _ hnot_a hnot_bp hnot_bm z).trans (hd_out i' (by omega) z)
      · intro i' hi' z
        have hne_j : predFin i'.1 i'.2 ≠ j := fun h => by
          have := hpred_inj i'.2 hk_lt h; omega
        have hnot_a : ¬ SameOrbit (π k) (Sum.inr (false, predFin i'.1 i'.2)) a := fun h => by
          have := (hbf_out i' (by omega) a).mp h; simp [a] at this
        have hnot_bp : ¬ SameOrbit (π k) (Sum.inr (false, predFin i'.1 i'.2)) bp := fun h => by
          have hEq := (hbf_out i' (by omega) bp).mp h
          exact hne_j (Prod.mk.inj (Sum.inr.inj hEq)).2.symm
        have hnot_bm : ¬ SameOrbit (π k) (Sum.inr (false, predFin i'.1 i'.2)) bm := fun h => by
          have := (hbf_out i' (by omega) bm).mp h; simp [bm] at this
        exact (houtside _ hnot_a hnot_bp hnot_bm z).trans (hbf_out i' (by omega) z)
      · intro i' hi' z
        have hne_i : i' ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
        have hnot_a : ¬ SameOrbit (π k) (Sum.inr (true, i')) a := fun h => by
          have := (hbt_out i' (by omega) a).mp h; simp [a] at this
        have hnot_bp : ¬ SameOrbit (π k) (Sum.inr (true, i')) bp := fun h => by
          have := (hbt_out i' (by omega) bp).mp h; simp [bp] at this
        have hnot_bm : ¬ SameOrbit (π k) (Sum.inr (true, i')) bm := fun h => by
          have hEq := (hbt_out i' (by omega) bm).mp h
          exact hne_i (Prod.mk.inj (Sum.inr.inj hEq)).2.symm
        exact (houtside _ hnot_a hnot_bp hnot_bm z).trans (hbt_out i' (by omega) z)
      · intro i' hi'
        by_cases hlt : i'.1 < k
        · rcases hdone i' hlt with ⟨hsep, hfp_char, hfm_char⟩
          have hne_i : i' ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
          have hnot_p_a : ¬ SameOrbit (π k) (Sum.inr (false, predFin i'.1 i'.2)) a := fun h => by
            rcases hfp_char a h with hEq | ⟨_, hEq, hsame⟩
            · simp [a] at hEq
            · dsimp only [a] at hEq
              exact hne_i (hface_inj i' i (by rw [Sum.inl.inj hEq]; exact hsame))
          have hnot_p_bp : ¬ SameOrbit (π k) (Sum.inr (false, predFin i'.1 i'.2)) bp := fun h => by
            have hEq := (hbf_out i (le_refl k) _).mp (sameOrbit_symm h)
            have := hpred_inj i'.2 hk_lt (Prod.mk.inj (Sum.inr.inj hEq)).2
            omega
          have hnot_p_bm : ¬ SameOrbit (π k) (Sum.inr (false, predFin i'.1 i'.2)) bm := fun h => by
            have := (hbt_out i (le_refl k) _).mp (sameOrbit_symm h); cases this
          have hnot_m_a : ¬ SameOrbit (π k) (Sum.inr (true, i')) a := fun h => by
            rcases hfm_char a h with hEq | ⟨_, hEq, hsame⟩
            · simp [a] at hEq
            · dsimp only [a] at hEq
              exact hne_i (hface_inj i' i (by rw [Sum.inl.inj hEq]; exact hsame))
          have hnot_m_bp : ¬ SameOrbit (π k) (Sum.inr (true, i')) bp := fun h => by
            have := (hbf_out i (le_refl k) _).mp (sameOrbit_symm h); cases this
          have hnot_m_bm : ¬ SameOrbit (π k) (Sum.inr (true, i')) bm := fun h => by
            have hEq := (hbt_out i (le_refl k) _).mp (sameOrbit_symm h)
            exact hne_i (Prod.mk.inj (Sum.inr.inj hEq)).2
          refine ⟨fun h => hsep ((houtside _ hnot_p_a hnot_p_bp hnot_p_bm _).mp h),
            fun z hz => hfp_char z ((houtside _ hnot_p_a hnot_p_bp hnot_p_bm z).mp hz),
            fun z hz => hfm_char z ((houtside _ hnot_m_a hnot_m_bp hnot_m_bm z).mp hz)⟩
        · have hi'_eq : i' = i := Fin.ext (by dsimp only [i]; omega)
          subst hi'_eq
          have hnot_a_c1 : ¬ SameOrbit π1 a c := hnot_ac1
          have hnot_a_bm1 : ¬ SameOrbit π1 a bm := fun h => by
            have := (hbm1 a).mp (sameOrbit_symm h); simp [a, bm] at this
          have ha2 : ∀ z, SameOrbit π2 a z ↔ SameOrbit π1 a z :=
            fun z => sameOrbit_swap_mul_outside π1 hnot_a_c1 hnot_a_bm1
          have hnot_bm_a2 : ¬ SameOrbit π2 bm a := fun h => hnot_a_bm1 ((ha2 bm).mp (sameOrbit_symm h))
          have hnot_bm_bp2 : ¬ SameOrbit π2 bm bp := fun h => by
            have := (hbp2 bm).mp (sameOrbit_symm h); simp [bp, bm] at this
          have hbm3 : ∀ z, SameOrbit π3 bm z ↔ SameOrbit π2 bm z :=
            fun z => sameOrbit_swap_mul_outside π2 hnot_bm_a2 hnot_bm_bp2
          have hbp3 : ∀ z, SameOrbit π3 bp z ↔ SameOrbit π2 z a ∨ SameOrbit π2 z bp := by
            intro z
            have h := sameOrbit_swap_mul_diff_mem π2 hnot_a_bp2 (x := z)
            have hsym : SameOrbit π3 a bp := sameOrbit_swap_mul_diff π2 hnot_a_bp2
            exact ⟨fun hz => h.mp (sameOrbit_trans (sameOrbit_symm hz) (sameOrbit_symm hsym)),
              fun hz => sameOrbit_trans (sameOrbit_symm hsym) (sameOrbit_symm (h.mpr hz))⟩
          have hbm2 : ∀ z, SameOrbit π2 bm z ↔ SameOrbit π1 z c ∨ SameOrbit π1 z bm := by
            intro z
            have h := sameOrbit_swap_mul_diff_mem π1 hnot_c_bm1 (x := z)
            have hsym : SameOrbit π2 c bm := sameOrbit_swap_mul_diff π1 hnot_c_bm1
            exact ⟨fun hz => h.mp (sameOrbit_trans (sameOrbit_symm hz) (sameOrbit_symm hsym)),
              fun hz => sameOrbit_trans (sameOrbit_symm hsym) (sameOrbit_symm (h.mpr hz))⟩
          refine ⟨?_, ?_, ?_⟩
          · intro h
            have h2 := (hbm3 bp).mp (sameOrbit_symm h)
            rcases (hbm2 bp).mp h2 with h1c | h1bm
            · exact hnot_bp_c1 h1c
            · exact hnot_bp_bm1 h1bm
          · intro z hz
            rcases (hbp3 z).mp hz with h2a | h2bp
            · right
              have h1a : SameOrbit π1 z a := sameOrbit_symm ((ha2 z).mp (sameOrbit_symm h2a))
              have hka : SameOrbit (π k) z a := (hspec1.2.1 z).mp (Or.inl h1a)
              have h0a := (hd_out i (le_refl k) z).mp (sameOrbit_symm hka)
              cases z with
              | inr p => exact (not_sameOrbit_sumCongr_inl_inr M.φ 1 (d i) p h0a).elim
              | inl x => exact ⟨x, rfl, (sameOrbit_sumCongr_inl M.φ 1 (d i) x).mp h0a⟩
            · left
              exact (hbp2 z).mp (sameOrbit_symm h2bp)
          · intro z hz
            rcases (hbm2 z).mp ((hbm3 z).mp hz) with h1c | h1bm
            · right
              have hka : SameOrbit (π k) z a := (hspec1.2.1 z).mp (Or.inr h1c)
              have h0a := (hd_out i (le_refl k) z).mp (sameOrbit_symm hka)
              cases z with
              | inr p => exact (not_sameOrbit_sumCongr_inl_inr M.φ 1 (d i) p h0a).elim
              | inl x => exact ⟨x, rfl, (sameOrbit_sumCongr_inl M.φ 1 (d i) x).mp h0a⟩
            · left
              exact (hbm1 z).mp (sameOrbit_symm h1bm)
  rcases hinv r (le_refl r) with ⟨hnum, _, _, _, hdone⟩
  have hMc_eq : Mc.φ = π r := hφ_eq
  constructor
  · change numOrbits (α := M.D ⊕ (Bool × Fin r)) Mc.φ = numOrbits M.φ + r
    rw [hMc_eq]; omega
  · intro p₁ p₂ hp
    rw [hMc_eq] at hp
    rcases p₁ with ⟨b₁, i₁⟩
    rcases p₂ with ⟨b₂, i₂⟩
    cases b₁ <;> cases b₂
    · let k₁ : ℕ := (i₁.1 + 1) % r
      have hk₁ : k₁ < r := Nat.mod_lt _ (by omega)
      have hpk₁ : predFin k₁ hk₁ = i₁ := by
        apply Fin.ext; dsimp only [predFin, k₁]
        by_cases hlt : i₁.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt, show i₁.1 + 1 + r - 1 = i₁.1 + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i₁.2]
        · have heq : i₁.1 + 1 = r := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hpk₁] at hp
      rcases (hdone ⟨k₁, hk₁⟩ hk₁).2.1 _ hp with hEq | ⟨_, hEq, _⟩
      · have hEq' := (Prod.mk.inj (Sum.inr.inj hEq)).2
        rw [hpk₁] at hEq'; exact congrArg (Prod.mk false) hEq'.symm
      · cases hEq
    · let k₁ : ℕ := (i₁.1 + 1) % r
      have hk₁ : k₁ < r := Nat.mod_lt _ (by omega)
      have hpk₁ : predFin k₁ hk₁ = i₁ := by
        apply Fin.ext; dsimp only [predFin, k₁]
        by_cases hlt : i₁.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt, show i₁.1 + 1 + r - 1 = i₁.1 + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i₁.2]
        · have heq : i₁.1 + 1 = r := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hpk₁] at hp
      rcases (hdone ⟨k₁, hk₁⟩ hk₁).2.1 _ hp with hEq | ⟨_, hEq, _⟩ <;> cases hEq
    · rcases (hdone i₁ i₁.2).2.2 _ hp with hEq | ⟨_, hEq, _⟩ <;> cases hEq
    · rcases (hdone i₁ i₁.2).2.2 _ hp with hEq | ⟨_, hEq, _⟩
      · exact congrArg (Prod.mk true) (Prod.mk.inj (Sum.inr.inj hEq)).2.symm
      · cases hEq

lemma cutDualMap_defect (M : DartMap) (hconn : M.numComponents = 1) (hdef : 0 < dmDefect M)
    (T : Finset M.D) (hT_conn : ∀ u v : M.V, SameCompIn M T u v)
    (r : ℕ) (hr : 1 ≤ r) (d : Fin r → M.D)
    (hd_notT : ∀ i, d i ∉ T) (hc_notT : ∀ i, M.α (d i) ∉ T)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ M.α (d j))
    (hface_step : ∀ i : Fin r, SameOrbit M.φ (M.α (d i)) (d ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (hface_inj : ∀ i j : Fin r, SameOrbit M.φ (d i) (d j) → i = j) :
    dmDefect (cutDualMap M r hr d hd_inj hd_neα) = dmDefect M - 2 := by
  let Mc := cutDualMap M r hr d hd_inj hd_neα
  have hMc_conn : Mc.numComponents = 1 :=
    cutDualMap_conn M T hT_conn r hr d hd_notT hc_notT hd_inj hd_neα
  have hM_iso : M.numIsolated = 0 :=
    dmNumIsolated_eq_zero_of_conn M hconn (dmNonemptyD_of_conn_defect_pos M hconn hdef)
  have hMc_iso : Mc.numIsolated = 0 :=
    dmNumIsolated_eq_zero_of_conn Mc hMc_conn ⟨Sum.inr (false, ⟨0, by omega⟩)⟩
  have hF : Mc.numDartFaces = M.numDartFaces + r :=
    (cutDualMap_faces_and_orbits M r hr d hd_inj hd_neα hface_step hface_inj).1
  have hV : Fintype.card Mc.V = Fintype.card M.V + 2 := by
    change Fintype.card (M.V ⊕ Bool) = Fintype.card M.V + 2
    rw [Fintype.card_sum, Fintype.card_bool]
  have hE : Mc.numEdges = M.numEdges + r := by
    have h1 := dmTwoMulNumEdges Mc
    have h2 := dmTwoMulNumEdges M
    have hD : Fintype.card Mc.D = Fintype.card M.D + 2 * r := by
      change Fintype.card (M.D ⊕ (Bool × Fin r)) = Fintype.card M.D + 2 * r
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  unfold dmDefect DartMap.numFaces
  change 2 * (Mc.numComponents : ℤ) -
      ((Fintype.card Mc.V : ℤ) - (Mc.numEdges : ℤ) + ((Mc.numDartFaces + Mc.numIsolated : ℕ) : ℤ)) =
    2 * (M.numComponents : ℤ) -
      ((Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + ((M.numDartFaces + M.numIsolated : ℕ) : ℤ)) - 2
  omega

/-- Equip `cutDualMap` with the cone data of `P` on all old darts and matching boundary data
    on `B_+` and `B_-`. -/
noncomputable def cutDualHoled {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] {Γ : LabeledGraph S V}
    (P : ConeDartMap Γ) (r : ℕ) (hr : 1 ≤ r) (d : Fin r → P.map.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ P.map.α (d j))
    (hface_step : ∀ i : Fin r,
      SameOrbit P.map.φ (P.map.α (d i)) (d ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)) :
    HoledConeMap Γ where
  map := cutDualMap P.map r hr d hd_inj hd_neα
  holes := {Sum.inr false, Sum.inr true}
  letter z := match z with
    | Sum.inl x => (P.edge x).letter
    | Sum.inr (false, i) => invLetter (P.edge (d i)).letter
    | Sum.inr (true, i) => (P.edge (d i)).letter
  edge z hz := match z, hz with
    | Sum.inl x, _ => P.edge x
    | Sum.inr (false, _), hz => (hz (Finset.mem_insert.mpr (Or.inl rfl))).elim
    | Sum.inr (true, _), hz => (hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))).elim
  edge_letter z hz := by
    cases z with
    | inl x => rfl
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b
      · exact (hz (Finset.mem_insert.mpr (Or.inl rfl))).elim
      · exact (hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))).elim
  follow_σ z hz := by
    cases z with
    | inl x => exact P.follow_σ x
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b
      · exact (hz (Finset.mem_insert.mpr (Or.inl rfl))).elim
      · exact (hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))).elim
  g z := match z with
    | Sum.inl x => P.g x
    | Sum.inr (false, i) => P.g (d i) * evalLetter Γ (P.edge (d i)).letter
    | Sum.inr (true, i) => P.g (d i)
  g_σ z := by
    cases z with
    | inl x => exact P.g_σ x
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b
      · change P.g (d ⟨(i.1 + r - 1) % r, _⟩) * evalLetter Γ (P.edge (d ⟨(i.1 + r - 1) % r, _⟩)).letter =
          P.g (d i) * evalLetter Γ (P.edge (d i)).letter *
            evalLetter Γ (invLetter (P.edge (d i)).letter)
        rw [mul_assoc, evalLetter_mul_inv, mul_one, ← P.g_α]
        let j : Fin r := ⟨(i.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
        have hstep := P.g_sameFace (hface_step j)
        have hidx : (⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i := by
          apply Fin.ext; dsimp only [j]
          rw [Nat.mod_add_mod, show i.1 + r - 1 + 1 = i.1 + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2]
        rw [hidx] at hstep
        exact hstep
      · change P.g (d ⟨(i.1 + 1) % r, _⟩) = P.g (d i) * evalLetter Γ (P.edge (d i)).letter
        rw [← P.g_α]
        exact (P.g_sameFace (hface_step i)).symm
  match_α_letter z := by
    cases z with
    | inl x =>
      dsimp only
      by_cases h1 : ∃ i, x = d i
      · rcases h1 with ⟨i, rfl⟩
        have hα : (cutDualMap P.map r hr d hd_inj hd_neα).α (Sum.inl (d i)) = Sum.inr (false, i) :=
          cutDualα_inl_d P.map r d hd_inj hd_neα i
        rw [hα]
      · by_cases h2 : ∃ i, x = P.map.α (d i)
        · rcases h2 with ⟨i, rfl⟩
          have hα : (cutDualMap P.map r hr d hd_inj hd_neα).α (Sum.inl (P.map.α (d i))) =
              Sum.inr (true, i) := cutDualα_inl_c P.map r d hd_inj hd_neα i
          rw [hα]
          dsimp only
          rw [P.match_α, invLetter_invLetter]
        · have hα : (cutDualMap P.map r hr d hd_inj hd_neα).α (Sum.inl x) = Sum.inl (P.map.α x) :=
            cutDualα_inl_other P.map r d hd_inj hd_neα x
              (fun i hi => h1 ⟨i, hi⟩) (fun i hi => h2 ⟨i, hi⟩)
          rw [hα]
          exact P.match_α x
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b
      · change (P.edge (d i)).letter = invLetter (invLetter (P.edge (d i)).letter)
        rw [invLetter_invLetter]
      · change (P.edge (P.map.α (d i))).letter = invLetter (P.edge (d i)).letter
        exact P.match_α (d i)
  match_α_g z := by
    cases z with
    | inl x =>
      dsimp only
      by_cases h1 : ∃ i, x = d i
      · rcases h1 with ⟨i, rfl⟩
        have hα : (cutDualMap P.map r hr d hd_inj hd_neα).α (Sum.inl (d i)) = Sum.inr (false, i) :=
          cutDualα_inl_d P.map r d hd_inj hd_neα i
        rw [hα]
      · by_cases h2 : ∃ i, x = P.map.α (d i)
        · rcases h2 with ⟨i, rfl⟩
          have hα : (cutDualMap P.map r hr d hd_inj hd_neα).α (Sum.inl (P.map.α (d i))) =
              Sum.inr (true, i) := cutDualα_inl_c P.map r d hd_inj hd_neα i
          rw [hα]
          dsimp only
          rw [P.g_α, P.match_α, mul_assoc, evalLetter_mul_inv, mul_one]
        · have hα : (cutDualMap P.map r hr d hd_inj hd_neα).α (Sum.inl x) = Sum.inl (P.map.α x) :=
            cutDualα_inl_other P.map r d hd_inj hd_neα x
              (fun i hi => h1 ⟨i, hi⟩) (fun i hi => h2 ⟨i, hi⟩)
          rw [hα]
          exact P.g_α x
    | inr p =>
      rcases p with ⟨b, i⟩
      cases b
      · change P.g (d i) = P.g (d i) * evalLetter Γ (P.edge (d i)).letter *
          evalLetter Γ (invLetter (P.edge (d i)).letter)
        rw [mul_assoc, evalLetter_mul_inv, mul_one]
      · change P.g (P.map.α (d i)) = P.g (d i) * evalLetter Γ (P.edge (d i)).letter
        exact P.g_α (d i)

lemma cutDualHoled_innerChain {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] {Γ : LabeledGraph S V}
    (P : ConeDartMap Γ) (r : ℕ) (hr : 1 ≤ r) (d : Fin r → P.map.D)
    (hd_inj : Function.Injective d) (hd_neα : ∀ i j, d i ≠ P.map.α (d j))
    (hface_step : ∀ i : Fin r,
      SameOrbit P.map.φ (P.map.α (d i)) (d ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)) :
    (cutDualHoled P r hr d hd_inj hd_neα hface_step).innerChain = P.chain := by
  let H := cutDualHoled P r hr d hd_inj hd_neα hface_step
  have hnot_inl : ∀ x : P.map.D, H.map.src (Sum.inl x) ∉ H.holes := by
    intro x h
    change (Sum.inl (P.map.src x) : P.map.V ⊕ Bool) ∈
      ({Sum.inr false, Sum.inr true} : Finset (P.map.V ⊕ Bool)) at h
    simp at h
  have hmem_f : ∀ i : Fin r, H.map.src (Sum.inr (false, i)) ∈ H.holes := fun _ =>
    Finset.mem_insert.mpr (Or.inl rfl)
  have hmem_t : ∀ i : Fin r, H.map.src (Sum.inr (true, i)) ∈ H.holes := fun _ =>
    Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
  unfold HoledConeMap.innerChain ConeDartMap.chain
  let e : { z : H.map.D // H.map.src z ∉ H.holes } ≃ P.map.D :=
    { toFun := fun z =>
        match z with
        | ⟨Sum.inl x, _⟩ => x
        | ⟨Sum.inr (false, i), hz⟩ => (hz (hmem_f i)).elim
        | ⟨Sum.inr (true, i), hz⟩ => (hz (hmem_t i)).elim
      invFun := fun x => ⟨Sum.inl x, hnot_inl x⟩
      left_inv := fun z => by
        rcases z with ⟨z, hz⟩
        cases z with
        | inl x => rfl
        | inr p => rcases p with ⟨b, i⟩; cases b <;> [exact (hz (hmem_f i)).elim; exact (hz (hmem_t i)).elim]
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ (fun z => ?_)
  rcases z with ⟨z, hz⟩
  cases z with
  | inl x => rfl
  | inr p => rcases p with ⟨b, i⟩; cases b <;> [exact (hz (hmem_f i)).elim; exact (hz (hmem_t i)).elim]

end CutDualCycle

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
