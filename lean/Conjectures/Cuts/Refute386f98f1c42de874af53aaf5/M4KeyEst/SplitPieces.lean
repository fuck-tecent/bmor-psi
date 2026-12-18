import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.ShortClosure
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.PieceMap

/-!
# Constants Inequalities and Disk Splitting / Closing for Reduced Pictures

Provides:
1. Quantitative inequalities for `patD0`, `patU`, `patEta`, `patK0`, `patC`, `patI`, `Csep`.
2. `UnifiedPicture Γ r`, unifying `ReducedSphericalPicture Γ` and `ReducedRootedPicture Γ r`.
3. `SplitPictureData`: splitting every disk longer than `U * L` into balanced segments of
   length in `[L, U * L]`, closing every split segment via `ShortClosure.exists_short_closure`,
   and bounding total piece count `k' * L ≤ 2 * H` and total added length `H_add ≤ (2 D0 / U) H`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ConstantsInequalities

lemma csep_pos : 0 < Csep := by
  dsimp only [Csep]
  have h1 : Real.sqrt (2 / 3 : ℝ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (0 : ℝ) < 1 - Real.sqrt (2 / 3) := by linarith
  have h3 : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  exact div_pos h3 h2

lemma three_le_patU (ε : ℝ) (d : ℕ) (lam : ℝ) : 3 ≤ patU ε d lam :=
  le_max_left 3 _

lemma patD0_pos {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 1 ≤ lam) : 0 < patD0 d lam := by
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 4 * lam + 8 := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h2 : (1 : ℝ) ≤ (patD0 d lam : ℝ) := le_trans h1 (Nat.le_ceil _)
  have h3 : 1 ≤ patD0 d lam := by exact_mod_cast h2
  omega

lemma two_patD0_div_patU_le {ε lam : ℝ} {d : ℕ} (hε : 0 < ε) :
    2 * (patD0 d lam : ℝ) / (patU ε d lam : ℝ) ≤ ε / 32 := by
  have hUpos : (0 : ℝ) < (patU ε d lam : ℝ) := by
    have : 3 ≤ patU ε d lam := three_le_patU ε d lam
    have : (3 : ℝ) ≤ (patU ε d lam : ℝ) := by exact_mod_cast this
    linarith
  have hceil : 96 * (patD0 d lam : ℝ) / ε ≤ (patU ε d lam : ℝ) := by
    have h1 : 96 * (patD0 d lam : ℝ) / ε ≤ (Nat.ceil (96 * (patD0 d lam : ℝ) / ε) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (96 * (patD0 d lam : ℝ) / ε) ≤ patU ε d lam := le_max_right 3 _
    have h2R : (Nat.ceil (96 * (patD0 d lam : ℝ) / ε) : ℝ) ≤ (patU ε d lam : ℝ) := by
      exact_mod_cast h2
    exact le_trans h1 h2R
  have h96 : 96 * (patD0 d lam : ℝ) ≤ (patU ε d lam : ℝ) * ε :=
    (div_le_iff₀ hε).mp hceil
  have hD0 : (0 : ℝ) ≤ (patD0 d lam : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ hUpos (by norm_num : (0 : ℝ) < 32)]
  nlinarith

lemma patEta_pos {ε lam : ℝ} {d : ℕ} (hε : 0 < ε) : 0 < patEta ε d lam := by
  dsimp only [patEta]
  have hUpos : (0 : ℝ) < (patU ε d lam : ℝ) := by
    have : (3 : ℝ) ≤ (patU ε d lam : ℝ) := by exact_mod_cast three_le_patU ε d lam
    linarith
  exact lt_min (by positivity) (by positivity)

lemma two_patEta_mul_patU_le_one_sixteenth (ε : ℝ) (d : ℕ) (lam : ℝ) :
    2 * patEta ε d lam * (patU ε d lam : ℝ) ≤ 1 / 16 := by
  have hUpos : (0 : ℝ) < (patU ε d lam : ℝ) := by
    have : (3 : ℝ) ≤ (patU ε d lam : ℝ) := by exact_mod_cast three_le_patU ε d lam
    linarith
  have hle : patEta ε d lam ≤ 1 / (32 * (patU ε d lam : ℝ)) := min_le_left _ _
  calc 2 * patEta ε d lam * (patU ε d lam : ℝ)
      ≤ 2 * (1 / (32 * (patU ε d lam : ℝ))) * (patU ε d lam : ℝ) := by nlinarith
    _ = 1 / 16 := by field_simp; ring

lemma two_patEta_mul_patU_le_eps (ε : ℝ) (d : ℕ) (lam : ℝ) :
    2 * patEta ε d lam * (patU ε d lam : ℝ) ≤ ε / 32 := by
  have hUpos : (0 : ℝ) < (patU ε d lam : ℝ) := by
    have : (3 : ℝ) ≤ (patU ε d lam : ℝ) := by exact_mod_cast three_le_patU ε d lam
    linarith
  have hle : patEta ε d lam ≤ ε / (64 * (patU ε d lam : ℝ)) := min_le_right _ _
  calc 2 * patEta ε d lam * (patU ε d lam : ℝ)
      ≤ 2 * (ε / (64 * (patU ε d lam : ℝ))) * (patU ε d lam : ℝ) := by nlinarith
    _ = ε / 32 := by field_simp; ring

lemma csep_div_sqrt_patK0_le_patEta {ε lam : ℝ} {d : ℕ} (hε : 0 < ε) :
    Csep / Real.sqrt (patK0 ε d lam : ℝ) ≤ patEta ε d lam := by
  have hη : 0 < patEta ε d lam := patEta_pos hε
  have hc : 0 < Csep := csep_pos
  have hK0_pos : (0 : ℝ) < (patK0 ε d lam : ℝ) := by
    have : (1 : ℝ) ≤ (patK0 ε d lam : ℝ) := by exact_mod_cast one_le_patK0 ε d lam
    linarith
  have hsq : (Csep / patEta ε d lam) ^ 2 ≤ (patK0 ε d lam : ℝ) := by
    have h1 : (Csep / patEta ε d lam) ^ 2 ≤ (Nat.ceil ((Csep / patEta ε d lam) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil ((Csep / patEta ε d lam) ^ 2) ≤ patK0 ε d lam := le_max_right 1 _
    have h2R : (Nat.ceil ((Csep / patEta ε d lam) ^ 2) : ℝ) ≤ (patK0 ε d lam : ℝ) := by
      exact_mod_cast h2
    exact le_trans h1 h2R
  have hsqrt : Csep / patEta ε d lam ≤ Real.sqrt (patK0 ε d lam : ℝ) := by
    have hnn : 0 ≤ Csep / patEta ε d lam := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hspos : 0 < Real.sqrt (patK0 ε d lam : ℝ) := Real.sqrt_pos.mpr hK0_pos
  rw [div_le_iff₀ hspos]
  rw [div_le_iff₀ hη] at hsqrt
  linarith

end ConstantsInequalities

section UnifiedPictureSection

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Unified reduced cone picture covering both spherical (`outerOpt = none`) and rooted
    (`outerOpt = some (outer, breakDart)`) pictures. -/
structure UnifiedPicture (Γ : LabeledGraph S V) (r : V) where
  map : DartMap
  planar : map.IsPlanar
  disk_nonempty : ∀ v : map.V, ∃ d : map.D, map.src d = v
  edge : map.D → OrientedEdge Γ
  outerOpt : Option (map.V × map.D)
  outer_src : ∀ p, outerOpt = some p → map.src p.2 = p.1
  outer_root : ∀ p, outerOpt = some p → (edge p.2).src = r
  has_cone_disk : ∃ v : map.V, ∀ p, outerOpt = some p → v ≠ p.1
  follow_σ : ∀ d : map.D, (∀ p, outerOpt = some p → map.σ d ≠ p.2) →
    (edge (map.σ d)).src = (edge d).dst
  immersed_σ : ∀ d : map.D, (∀ p, outerOpt = some p → map.σ d ≠ p.2) →
    (edge (map.σ d)).letter ≠ invLetter (edge d).letter
  match_α : ∀ d : map.D, (edge (map.α d)).letter = invLetter (edge d).letter
  reduced_α : ∀ d : map.D, ¬ (edge d).sameUndirected (edge (map.α d))

def UnifiedPicture.ofSpherical {Γ : LabeledGraph S V} (r : V)
    (P : ReducedSphericalPicture Γ) : UnifiedPicture Γ r where
  map := P.map
  planar := P.planar
  disk_nonempty := P.disk_nonempty
  edge := P.edge
  outerOpt := none
  outer_src := by intro p h; simp at h
  outer_root := by intro p h; simp at h
  has_cone_disk := let ⟨v⟩ := P.nonempty_disks; ⟨v, fun p h => by simp at h⟩
  follow_σ := fun d _ => P.follow_σ d
  immersed_σ := fun d _ => P.immersed_σ d
  match_α := P.match_α
  reduced_α := P.reduced_α

def UnifiedPicture.ofRooted {Γ : LabeledGraph S V} {r : V}
    (P : ReducedRootedPicture Γ r) : UnifiedPicture Γ r where
  map := P.map
  planar := P.planar
  disk_nonempty := P.disk_nonempty
  edge := P.edge
  outerOpt := some (P.outer, P.breakDart)
  outer_src := by
    intro p h
    have hp := Option.some.inj h
    subst hp
    exact P.breakDart_src
  outer_root := by
    intro p h
    have hp := Option.some.inj h
    subst hp
    exact P.starts_at_root
  has_cone_disk := by
    rcases P.has_cone_disk with ⟨v, hv⟩
    exact ⟨v, fun p h => by have hp := Option.some.inj h; subst hp; exact hv⟩
  follow_σ := fun d h => P.follow_σ d (h (P.outer, P.breakDart) rfl)
  immersed_σ := fun d h => P.immersed_σ d (h (P.outer, P.breakDart) rfl)
  match_α := P.match_α
  reduced_α := P.reduced_α

/-- Chosen base dart on disk `v` (guaranteed to be `breakDart` on the outer disk). -/
noncomputable def baseDart {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r)
    (v : P.map.V) : P.map.D :=
  match P.outerOpt with
  | some p =>
    if v = p.1 then p.2 else Classical.choose (P.disk_nonempty v)
  | none => Classical.choose (P.disk_nonempty v)

lemma baseDart_src {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r) (v : P.map.V) :
    P.map.src (baseDart P v) = v := by
  unfold baseDart
  cases h : P.outerOpt with
  | none => exact Classical.choose_spec (P.disk_nonempty v)
  | some p =>
    dsimp only
    split_ifs with hv
    · rw [P.outer_src p h, hv]
    · exact Classical.choose_spec (P.disk_nonempty v)

lemma baseDart_outer {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r)
    {p : P.map.V × P.map.D} (h : P.outerOpt = some p) :
    baseDart P p.1 = p.2 := by
  unfold baseDart
  rw [h]
  simp

/-- The finset of darts belonging to disk `v`. -/
def diskOrbit (M : DartMap) (v : M.V) : Finset M.D :=
  Finset.univ.filter (fun d => M.src d = v)

/-- Number of darts on disk `v`. -/
def diskLen (M : DartMap) (v : M.V) : ℕ :=
  (diskOrbit M v).card

lemma sum_diskLen (M : DartMap) : ∑ v : M.V, diskLen M v = Fintype.card M.D := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset M.D)
    (Finset.univ : Finset M.V) M.src
  simpa [diskLen, diskOrbit, Finset.card_univ] using h

lemma diskLen_pos (M : DartMap) (hnoIso : ∀ v : M.V, ∃ d : M.D, M.src d = v) (v : M.V) :
    0 < diskLen M v := by
  rcases hnoIso v with ⟨d, hd⟩
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩

/-- Orbit period of any dart `d` equals `diskLen M (M.src d)`. -/
lemma diskOrbit_period (M : DartMap) (d : M.D) :
    (M.σ ^ diskLen M (M.src d)) d = d ∧
    ∀ t : ℕ, 0 < t → t < diskLen M (M.src d) → (M.σ ^ t) d ≠ d := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (M.σ ^ k) d = d :=
    ⟨orderOf M.σ, orderOf_pos M.σ, by rw [pow_orderOf_eq_one]; rfl⟩
  let p := Nat.find hex
  have hp_pos : 0 < p := (Nat.find_spec hex).1
  have hp_eq : (M.σ ^ p) d = d := (Nat.find_spec hex).2
  have hp_min : ∀ t, 0 < t → t < p → (M.σ ^ t) d ≠ d := by
    intro t ht0 htp ht
    exact Nat.find_min hex htp ⟨ht0, ht⟩
  have hbij : (Finset.univ : Finset (Fin p)).card = (diskOrbit M (M.src d)).card := by
    refine Finset.card_bij (fun i _ => (M.σ ^ i.1) d) ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dartMap_src_σ_pow M i.1 d⟩
    · intro i _ j _ hij
      by_contra hne
      have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases hlt_or with hlt | hgt
      · have hdiff : (M.σ ^ (j.1 - i.1)) d = d := by
          have h1 : (M.σ ^ i.1) ((M.σ ^ (j.1 - i.1)) d) = (M.σ ^ i.1) d := by
            rw [← Equiv.Perm.mul_apply, ← pow_add]
            have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
            rw [hadd, hij]
          exact (M.σ ^ i.1).injective h1
        exact hp_min (j.1 - i.1) (by omega) (by omega) hdiff
      · have hdiff : (M.σ ^ (i.1 - j.1)) d = d := by
          have h1 : (M.σ ^ j.1) ((M.σ ^ (i.1 - j.1)) d) = (M.σ ^ j.1) d := by
            rw [← Equiv.Perm.mul_apply, ← pow_add]
            have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
            rw [hadd, hij.symm]
          exact (M.σ ^ j.1).injective h1
        exact hp_min (i.1 - j.1) (by omega) (by omega) hdiff
    · intro x hx
      simp only [diskOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases M.σ_trans d x hx.symm with ⟨t, rfl⟩
      have hloop : ∀ q : ℕ, (M.σ ^ (p * q)) d = d := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hp_eq]
      have hdiv : t % p + p * (t / p) = t := by have := Nat.div_add_mod t p; omega
      refine ⟨⟨t % p, Nat.mod_lt t hp_pos⟩, Finset.mem_univ _, ?_⟩
      calc (M.σ ^ (t % p)) d
          = (M.σ ^ (t % p)) ((M.σ ^ (p * (t / p))) d) := by rw [hloop]
        _ = (M.σ ^ (t % p + p * (t / p))) d := by rw [← Equiv.Perm.mul_apply, ← pow_add]
        _ = (M.σ ^ t) d := by rw [hdiv]
  have hp_len : p = diskLen M (M.src d) := by
    simpa [diskLen] using hbij
  rw [← hp_len]
  exact ⟨hp_eq, hp_min⟩

lemma diskOrbit_pow_inj (M : DartMap) (d : M.D) {i j : ℕ}
    (hi : i < diskLen M (M.src d)) (hj : j < diskLen M (M.src d))
    (heq : (M.σ ^ i) d = (M.σ ^ j) d) : i = j := by
  have hmin := (diskOrbit_period M d).2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (M.σ ^ (j - i)) d = d := by
      have h1 : (M.σ ^ i) ((M.σ ^ (j - i)) d) = (M.σ ^ i) d := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        have hadd : i + (j - i) = j := by omega
        rw [hadd, heq]
      exact (M.σ ^ i).injective h1
    exact hmin (j - i) (by omega) (by omega) hdiff
  · have hdiff : (M.σ ^ (i - j)) d = d := by
      have h1 : (M.σ ^ j) ((M.σ ^ (i - j)) d) = (M.σ ^ j) d := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        have hadd : j + (i - j) = i := by omega
        rw [hadd, heq.symm]
      exact (M.σ ^ j).injective h1
    exact hmin (i - j) (by omega) (by omega) hdiff

/-- Sum of `cutLen` over all cuts in `C` equals total dart count `|M.D|`. -/
lemma sum_cutLen_eq_card_D (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) :
    ∑ c : { c : M.D // c ∈ C }, cutLen M C hC c.1 = Fintype.card M.D := by
  classical
  have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset M.D)
    (Finset.univ : Finset { c : M.D // c ∈ C }) (cutStart M C hC)
  have hcard_fib : ∀ c : { c : M.D // c ∈ C },
      (Finset.univ.filter (fun d => cutStart M C hC d = c)).card = cutLen M C hC c.1 := by
    intro c
    symm
    have h1 : (Finset.univ : Finset (Fin (cutLen M C hC c.1))).card = cutLen M C hC c.1 := by simp
    rw [← h1]
    refine Finset.card_bij (fun t _ => (M.σ ^ t.1) c.1) ?_ ?_ ?_
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Subtype.ext (cutStart_offset_unique M C hC c.2 t.2).1
    · intro t1 _ t2 _ hEq
      have hu1 := (cutStart_offset_unique M C hC c.2 t1.2).2
      have hu2 := (cutStart_offset_unique M C hC c.2 t2.2).2
      rw [hEq] at hu1
      exact Fin.ext (hu1.symm.trans hu2)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨⟨cutOffset M C hC d, by rw [← hd]; exact cutOffset_lt_cutLen M C hC d⟩,
        Finset.mem_univ _, ?_⟩
      change (M.σ ^ cutOffset M C hC d) c.1 = d
      rw [← hd]
      exact cutStart_pow_offset M C hC d
  have hsum : ∑ c : { c : M.D // c ∈ C }, cutLen M C hC c.1 =
      ∑ c : { c : M.D // c ∈ C }, (Finset.univ.filter (fun d => cutStart M C hC d = c)).card :=
    Finset.sum_congr rfl (fun c _ => (hcard_fib c).symm)
  rw [hsum, hfib]
  simp [Finset.card_univ]

/-- Segment path of oriented edges starting at `d0` of length `len`. -/
def segPath {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r) (d0 : P.map.D) (len : ℕ) :
    List (OrientedEdge Γ) :=
  List.ofFn (fun i : Fin len => P.edge ((P.map.σ ^ i.1) d0))

@[simp]
lemma segPath_length {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r)
    (d0 : P.map.D) (len : ℕ) : (segPath P d0 len).length = len := by
  simp [segPath]

lemma segPath_getElem {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r)
    (d0 : P.map.D) (len : ℕ) (i : ℕ) (hi : i < (segPath P d0 len).length) :
    (segPath P d0 len)[i]'hi = P.edge ((P.map.σ ^ i) d0) := by
  simp [segPath]

/-- Any segment along a disk starting at `(σ ^ s) (baseDart P v)` of length `len > 0` with
    `s + len ≤ diskLen P v` is an immersed path in `Γ`. -/
lemma isImmersedPath_segPath {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r)
    (v : P.map.V) {s len : ℕ} (hlen : 0 < len) (hbound : s + len ≤ diskLen P.map v) :
    IsImmersedPath Γ (segPath P ((P.map.σ ^ s) (baseDart P v)) len) := by
  have hne : segPath P ((P.map.σ ^ s) (baseDart P v)) len ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hnoBreak : ∀ i, i + 1 < len → ∀ p, P.outerOpt = some p →
      P.map.σ ((P.map.σ ^ i) ((P.map.σ ^ s) (baseDart P v))) ≠ p.2 := by
    intro i hi p hp heq
    have hv : v = p.1 := by
      have hsrc : P.map.src (P.map.σ ((P.map.σ ^ i) ((P.map.σ ^ s) (baseDart P v)))) = v := by
        rw [P.map.src_σ, dartMap_src_σ_pow, dartMap_src_σ_pow, baseDart_src]
      rw [heq, P.outer_src p hp] at hsrc
      exact hsrc.symm
    subst hv
    have hb : baseDart P p.1 = p.2 := baseDart_outer P hp
    rw [← hb] at heq
    have hpow : P.map.σ ((P.map.σ ^ i) ((P.map.σ ^ s) (baseDart P p.1))) =
        (P.map.σ ^ (i + 1 + s)) (baseDart P p.1) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_add]
    rw [hpow] at heq
    have hmin := (diskOrbit_period P.map (baseDart P p.1)).2
    rw [baseDart_src] at hmin
    exact hmin (i + 1 + s) (by omega) (by omega) heq
  refine ⟨⟨hne, ?_⟩, ?_⟩
  · intro i hi
    simp only [segPath_length] at hi
    rw [segPath_getElem, segPath_getElem]
    have h1 : (P.map.σ ^ (i + 1)) ((P.map.σ ^ s) (baseDart P v)) =
        P.map.σ ((P.map.σ ^ i) ((P.map.σ ^ s) (baseDart P v))) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1]
    exact P.follow_σ _ (hnoBreak i hi)
  · intro i hi
    simp only [segPath_length] at hi
    rw [segPath_getElem, segPath_getElem]
    have h1 : (P.map.σ ^ (i + 1)) ((P.map.σ ^ s) (baseDart P v)) =
        P.map.σ ((P.map.σ ^ i) ((P.map.σ ^ s) (baseDart P v))) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1]
    exact P.immersed_σ _ (hnoBreak i hi)

/-- Any full cone disk `v` (not the outer disk) is cyclically immersed, hence has length ≥ `L`. -/
lemma isCyclicallyImmersed_coneDisk {Γ : LabeledGraph S V} {r : V} (P : UnifiedPicture Γ r)
    (v : P.map.V) (hcone : ∀ p, P.outerOpt = some p → v ≠ p.1) :
    IsCyclicallyImmersed Γ (segPath P (baseDart P v) (diskLen P.map v)) := by
  have hpos : 0 < diskLen P.map v := diskLen_pos P.map P.disk_nonempty v
  have himm : IsImmersedPath Γ (segPath P (baseDart P v) (diskLen P.map v)) := by
    simpa using isImmersedPath_segPath P v hpos (by omega : 0 + diskLen P.map v ≤ diskLen P.map v)
  refine ⟨himm, ?_⟩
  intro hlen
  rw [segPath_getElem, segPath_getElem]
  simp only [segPath_length] at hlen ⊢
  have hwrap : P.map.σ ((P.map.σ ^ (diskLen P.map v - 1)) (baseDart P v)) =
      (P.map.σ ^ 0) (baseDart P v) := by
    have h1 : (diskLen P.map v - 1) + 1 = diskLen P.map v := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_succ', h1, pow_zero, Equiv.Perm.coe_one, id_eq]
    have hper := (diskOrbit_period P.map (baseDart P v)).1
    rwa [baseDart_src] at hper
  have hnb : ∀ p, P.outerOpt = some p →
      P.map.σ ((P.map.σ ^ (diskLen P.map v - 1)) (baseDart P v)) ≠ p.2 := by
    intro p hp heq
    apply hcone p hp
    have hsrc : P.map.src (P.map.σ ((P.map.σ ^ (diskLen P.map v - 1)) (baseDart P v))) = v := by
      rw [P.map.src_σ, dartMap_src_σ_pow, baseDart_src]
    rw [heq, P.outer_src p hp] at hsrc
    exact hsrc.symm
  rw [← hwrap]
  exact ⟨P.follow_σ _ hnb, P.immersed_σ _ hnb⟩

lemma coneDisk_len_ge_L {Γ : LabeledGraph S V} {r : V} {L : ℕ}
    (hgirth : GirthGe Γ L) (P : UnifiedPicture Γ r)
    (v : P.map.V) (hcone : ∀ p, P.outerOpt = some p → v ≠ p.1) :
    L ≤ diskLen P.map v := by
  have hcyc := isCyclicallyImmersed_coneDisk P v hcone
  have hlen := hgirth _ hcyc
  simpa using hlen

end UnifiedPictureSection

section BalancedSplitting

/-- Number of pieces when splitting a length `h` disk with threshold `UL`. -/
def splitCount (UL h : ℕ) : ℕ :=
  if h ≤ UL then 1 else (h + UL - 1) / UL

/-- Start index of piece `j` (`0 ≤ j < splitCount UL h`) in a length `h` disk. -/
def splitStart (UL h j : ℕ) : ℕ :=
  j * (h / splitCount UL h) + min j (h % splitCount UL h)

/-- Length of piece `j` (`0 ≤ j < splitCount UL h`) in a length `h` disk. -/
def splitSegLen (UL h j : ℕ) : ℕ :=
  h / splitCount UL h + if j < h % splitCount UL h then 1 else 0

lemma splitCount_pos (UL h : ℕ) (hUL : 0 < UL) : 0 < splitCount UL h := by
  unfold splitCount
  split_ifs with hle
  · omega
  · have : UL ≤ h + UL - 1 := by omega
    exact Nat.div_pos this hUL

lemma splitCount_ge_two {UL h : ℕ} (hUL : 0 < UL) (hgt : UL < h) :
    2 ≤ splitCount UL h := by
  unfold splitCount
  have hnot : ¬ (h ≤ UL) := by omega
  simp only [hnot, ↓reduceIte]
  have : 2 * UL ≤ h + UL - 1 := by omega
  exact (Nat.le_div_iff_mul_le hUL).mpr this

lemma splitCount_mul_ge {UL h : ℕ} (hUL : 0 < UL) (hgt : UL < h) :
    h ≤ splitCount UL h * UL := by
  unfold splitCount
  have hnot : ¬ (h ≤ UL) := by omega
  simp only [hnot, ↓reduceIte]
  have hdiv := Nat.div_add_mod (h + UL - 1) UL
  have hmod := Nat.mod_lt (h + UL - 1) hUL
  have hcomm : (h + UL - 1) / UL * UL = UL * ((h + UL - 1) / UL) := mul_comm _ _
  omega

lemma splitCount_pred_mul_lt {UL h : ℕ} (hUL : 0 < UL) (hgt : UL < h) :
    (splitCount UL h - 1) * UL < h := by
  unfold splitCount
  have hnot : ¬ (h ≤ UL) := by omega
  simp only [hnot, ↓reduceIte]
  have hge2 : 2 ≤ (h + UL - 1) / UL := by
    have : 2 * UL ≤ h + UL - 1 := by omega
    exact (Nat.le_div_iff_mul_le hUL).mpr this
  have hdiv := Nat.div_add_mod (h + UL - 1) UL
  have hcomm : ((h + UL - 1) / UL) * UL = UL * ((h + UL - 1) / UL) := mul_comm _ _
  have h1 : ((h + UL - 1) / UL - 1) * UL + UL = ((h + UL - 1) / UL) * UL := by
    have : (h + UL - 1) / UL - 1 + 1 = (h + UL - 1) / UL := by omega
    calc ((h + UL - 1) / UL - 1) * UL + UL
        = ((h + UL - 1) / UL - 1 + 1) * UL := by ring
      _ = ((h + UL - 1) / UL) * UL := by rw [this]
  omega

lemma splitCount_mul_le_two_h {UL h : ℕ} (hUL : 0 < UL) (hgt : UL < h) :
    splitCount UL h * UL ≤ 2 * h := by
  have h2 := splitCount_ge_two hUL hgt
  have hlt := splitCount_pred_mul_lt hUL hgt
  have hle : splitCount UL h ≤ 2 * (splitCount UL h - 1) := by omega
  have hmul := Nat.mul_le_mul_right UL hle
  have hassoc : 2 * (splitCount UL h - 1) * UL = 2 * ((splitCount UL h - 1) * UL) := by ring
  omega

lemma splitSegLen_le_UL {UL h j : ℕ} (hUL : 0 < UL) :
    splitSegLen UL h j ≤ UL := by
  by_cases hle : h ≤ UL
  · unfold splitSegLen splitCount
    simp [hle, Nat.mod_one]
  · push Not at hle
    unfold splitSegLen
    set m := splitCount UL h
    have hmpos : 0 < m := splitCount_pos UL h hUL
    have hleM : h ≤ m * UL := splitCount_mul_ge hUL hle
    have hdiv := Nat.div_add_mod h m
    by_cases hrem : j < h % m
    · simp only [hrem, ↓reduceIte]
      have hlt : m * (h / m) < m * UL := by omega
      have hqlt : h / m < UL := (Nat.mul_lt_mul_left hmpos).mp hlt
      omega
    · simp only [hrem, ↓reduceIte, add_zero]
      have hqle : m * (h / m) ≤ m * UL := by omega
      exact Nat.le_of_mul_le_mul_left hqle hmpos

lemma splitSegLen_ge_L {U L h j : ℕ} (hU : 3 ≤ U) (hL : 1 ≤ L) (hgt : U * L < h) :
    L ≤ splitSegLen (U * L) h j := by
  have hUL : 0 < U * L := by positivity
  unfold splitSegLen
  set m := splitCount (U * L) h
  have hmpos : 0 < m := splitCount_pos (U * L) h hUL
  have hm2 : 2 ≤ m := splitCount_ge_two hUL hgt
  have hlt : (m - 1) * (U * L) < h := splitCount_pred_mul_lt hUL hgt
  have hmL : m * L ≤ h := by
    have h1 : m * L ≤ 2 * ((m - 1) * L) := by
      have hmle : m ≤ 2 * (m - 1) := by omega
      calc m * L ≤ (2 * (m - 1)) * L := Nat.mul_le_mul_right L hmle
        _ = 2 * ((m - 1) * L) := by ring
    have h2 : 2 * ((m - 1) * L) ≤ U * ((m - 1) * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : U * ((m - 1) * L) = (m - 1) * (U * L) := by ring
    omega
  have hq : L ≤ h / m := (Nat.le_div_iff_mul_le hmpos).mpr (by rw [mul_comm]; exact hmL)
  omega

lemma splitStart_zero (UL h : ℕ) : splitStart UL h 0 = 0 := by
  simp [splitStart]

lemma splitStart_add_len (UL h j : ℕ) :
    splitStart UL h j + splitSegLen UL h j = splitStart UL h (j + 1) := by
  unfold splitStart splitSegLen
  set m := splitCount UL h
  by_cases hj : j < h % m
  · have hmin1 : min j (h % m) = j := min_eq_left (le_of_lt hj)
    have hmin2 : min (j + 1) (h % m) = j + 1 := min_eq_left hj
    simp only [hj, ↓reduceIte, hmin1, hmin2]
    ring
  · have hmin1 : min j (h % m) = h % m := min_eq_right (by omega)
    have hmin2 : min (j + 1) (h % m) = h % m := min_eq_right (by omega)
    simp only [hj, ↓reduceIte, hmin1, hmin2]
    ring

lemma splitStart_end (UL h : ℕ) (hUL : 0 < UL) :
    splitStart UL h (splitCount UL h) = h := by
  unfold splitStart
  set m := splitCount UL h
  have hmpos : 0 < m := splitCount_pos UL h hUL
  have hmod : h % m < m := Nat.mod_lt h hmpos
  rw [min_eq_right (le_of_lt hmod)]
  exact Nat.div_add_mod h m

lemma splitStart_strictMono (UL h : ℕ) (hUL : 0 < UL) (hh : 0 < h)
    {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2m : j₂ ≤ splitCount UL h) :
    splitStart UL h j₁ < splitStart UL h j₂ := by
  have hseg_pos : ∀ j < splitCount UL h, 0 < splitSegLen UL h j := by
    intro j _
    by_cases hle : h ≤ UL
    · unfold splitSegLen splitCount
      simp [hle, hh]
    · push Not at hle
      have hlt := splitCount_pred_mul_lt hUL hle
      have h2 := splitCount_ge_two hUL hle
      have hmlt : splitCount UL h ≤ h := by
        have h1 : (splitCount UL h - 1) * 1 ≤ (splitCount UL h - 1) * UL :=
          Nat.mul_le_mul_left _ hUL
        omega
      have hq : 1 ≤ h / splitCount UL h :=
        (Nat.le_div_iff_mul_le (splitCount_pos UL h hUL)).mpr (by simpa using hmlt)
      unfold splitSegLen
      omega
  induction j₂ with
  | zero => omega
  | succ k ih =>
    rw [← splitStart_add_len]
    have hpos := hseg_pos k (by omega)
    by_cases hjk : j₁ = k
    · rw [hjk]; omega
    · have := ih (by omega) (by omega)
      omega

end BalancedSplitting

section SplitAndClosePicture

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Full split-and-closed piece data derived from a `UnifiedPicture Γ r`. -/
structure SplitPictureData {Γ : LabeledGraph S V} {r : V}
    (P : UnifiedPicture Γ r) (U D0 L : ℕ) where
  P_cuts : Finset P.map.D
  hP_cuts : ∀ v : P.map.V, ∃ c ∈ P_cuts, P.map.src c = v
  hBreak_mem : ∀ p, P.outerOpt = some p → p.2 ∈ P_cuts
  piecePath : { c : P.map.D // c ∈ P_cuts } → List (OrientedEdge Γ)
  addLen : { c : P.map.D // c ∈ P_cuts } → ℕ
  path_len : ∀ c : { c : P.map.D // c ∈ P_cuts }, (piecePath c).length = cutLen P.map P_cuts hP_cuts c.1 + addLen c
  path_orig_getElem : ∀ (c : { c : P.map.D // c ∈ P_cuts }) (t : ℕ) (ht : t < cutLen P.map P_cuts hP_cuts c.1),
    (piecePath c)[t]'(by rw [path_len c]; omega) = P.edge ((P.map.σ ^ t) c.1)
  orig_le_UL : ∀ c : { c : P.map.D // c ∈ P_cuts }, cutLen P.map P_cuts hP_cuts c.1 ≤ U * L
  tot_le_UDL : ∀ c : { c : P.map.D // c ∈ P_cuts }, (piecePath c).length ≤ (U + D0) * L
  isIntactOuter : { c : P.map.D // c ∈ P_cuts } → Prop
  intactOuter_unique : ∀ c₁ c₂, isIntactOuter c₁ → isIntactOuter c₂ → c₁ = c₂
  intactOuter_spec : ∀ c : { c : P.map.D // c ∈ P_cuts }, isIntactOuter c →
    IsImmersedPath Γ (piecePath c) ∧
    (∀ hpos : 0 < (piecePath c).length, ((piecePath c)[0]'hpos).src = r) ∧
    (piecePath c).length + L ≤ Fintype.card P.map.D
  closed_of_not_intactOuter : ∀ c : { c : P.map.D // c ∈ P_cuts }, ¬ isIntactOuter c →
    IsCyclicallyImmersed Γ (piecePath c) ∧ L ≤ cutLen P.map P_cuts hP_cuts c.1
  cuts_mul_L_le_two_H : P_cuts.card * L ≤ 2 * Fintype.card P.map.D
  sum_addLen_le : ((∑ c : { c : P.map.D // c ∈ P_cuts }, addLen c : ℕ) : ℝ) ≤
    (2 * (D0 : ℝ) / (U : ℝ)) * (Fintype.card P.map.D : ℝ)

/-- Build `SplitPictureData` from any `UnifiedPicture Γ r` over a `PatternFree` graph. -/
theorem exists_splitPictureData {ε lam : ℝ} {d L : ℕ} {Γ : LabeledGraph S V} {r : V}
    (hd : 1 ≤ d) (hlam : 1 ≤ lam) (hL : 3 ≤ L)
    (hPF : PatternFree ε d lam L Γ r) (P : UnifiedPicture Γ r) :
    Nonempty (SplitPictureData P (patU ε d lam) (patD0 d lam) L) := by
  classical
  set U := patU ε d lam
  set D0 := patD0 d lam
  set UL := U * L
  have hU3 : 3 ≤ U := three_le_patU ε d lam
  have hULpos : 0 < UL := by positivity
  let diskCuts : P.map.V → Finset P.map.D := fun v =>
    (Finset.univ : Finset (Fin (splitCount UL (diskLen P.map v)))).image
      (fun j => (P.map.σ ^ splitStart UL (diskLen P.map v) j.1) (baseDart P v))
  let P_cuts : Finset P.map.D := Finset.univ.biUnion diskCuts
  have hbase_mem : ∀ v : P.map.V, baseDart P v ∈ P_cuts := by
    intro v
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨⟨0, splitCount_pos UL (diskLen P.map v) hULpos⟩,
      Finset.mem_univ _, ?_⟩
    simp [splitStart_zero]
  have hP_cuts : ∀ v : P.map.V, ∃ c ∈ P_cuts, P.map.src c = v :=
    fun v => ⟨baseDart P v, hbase_mem v, baseDart_src P v⟩
  have hBreak_mem : ∀ p, P.outerOpt = some p → p.2 ∈ P_cuts := by
    intro p hp
    rw [← baseDart_outer P hp]
    exact hbase_mem p.1
  have hcut_char : ∀ (v : P.map.V) (c : P.map.D),
      c ∈ P_cuts ∧ P.map.src c = v ↔
      ∃ j : Fin (splitCount UL (diskLen P.map v)),
        (P.map.σ ^ splitStart UL (diskLen P.map v) j.1) (baseDart P v) = c := by
    intro v c
    constructor
    · rintro ⟨hc, hsrc⟩
      rcases Finset.mem_biUnion.mp hc with ⟨w, _, hcw⟩
      rcases Finset.mem_image.mp hcw with ⟨j, _, rfl⟩
      have hvw : w = v := by
        rw [dartMap_src_σ_pow, baseDart_src] at hsrc
        exact hsrc
      subst hvw
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      rw [dartMap_src_σ_pow, baseDart_src]
  -- Exact cutLen for every cut c = (σ ^ splitStart v j) (baseDart P v)
  have hcutLen_eq : ∀ (v : P.map.V) (j : Fin (splitCount UL (diskLen P.map v))),
      cutLen P.map P_cuts hP_cuts ((P.map.σ ^ splitStart UL (diskLen P.map v) j.1) (baseDart P v)) =
        splitSegLen UL (diskLen P.map v) j.1 := by
    intro v j
    let h := diskLen P.map v
    let b := baseDart P v
    let s := splitStart UL h j.1
    let len := splitSegLen UL h j.1
    have hhpos : 0 < h := diskLen_pos P.map P.disk_nonempty v
    have hlen_pos : 0 < len := by
      have hlt := splitStart_strictMono UL h hULpos hhpos (show j.1 < j.1 + 1 by omega) j.2
      have hadd := splitStart_add_len UL h j.1
      omega
    have hbound : s + len ≤ h := by
      change splitStart UL h j.1 + splitSegLen UL h j.1 ≤ h
      rw [splitStart_add_len]
      by_cases hlast : j.1 + 1 = splitCount UL h
      · rw [hlast, splitStart_end UL h hULpos]
      · have hjlt : j.1 < splitCount UL h := j.2
        exact le_of_lt (lt_of_lt_of_eq
          (splitStart_strictMono UL h hULpos hhpos (by omega) le_rfl)
          (splitStart_end UL h hULpos))
    have hend_mem : (P.map.σ ^ len) ((P.map.σ ^ s) b) ∈ P_cuts := by
      have hpow : (P.map.σ ^ len) ((P.map.σ ^ s) b) = (P.map.σ ^ (s + len)) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
      rw [hpow]
      by_cases hlast : j.1 + 1 = splitCount UL h
      · have heq_h : s + len = h := by
          change splitStart UL h j.1 + splitSegLen UL h j.1 = h
          rw [splitStart_add_len, hlast, splitStart_end UL h hULpos]
        rw [heq_h]
        have hper := (diskOrbit_period P.map b).1
        rw [baseDart_src] at hper
        rw [hper]
        exact hbase_mem v
      · have hjlt : j.1 < splitCount UL h := j.2
        have hj' : j.1 + 1 < splitCount UL h := by omega
        have heq_next : s + len = splitStart UL h (j.1 + 1) := splitStart_add_len UL h j.1
        rw [heq_next]
        exact ((hcut_char v _).mpr ⟨⟨j.1 + 1, hj'⟩, rfl⟩).1
    apply le_antisymm
    · exact cutLen_le_of_pos_mem P.map P_cuts hP_cuts ((P.map.σ ^ s) b) hlen_pos hend_mem
    · by_contra hlt
      push Not at hlt
      let t := cutLen P.map P_cuts hP_cuts ((P.map.σ ^ s) b)
      have ht0 : 0 < t := cutLen_pos P.map P_cuts hP_cuts _
      have ht_lt : t < len := hlt
      have htmem : (P.map.σ ^ t) ((P.map.σ ^ s) b) ∈ P_cuts := cutLen_mem P.map P_cuts hP_cuts _
      have htsrc : P.map.src ((P.map.σ ^ t) ((P.map.σ ^ s) b)) = v := by
        rw [dartMap_src_σ_pow, dartMap_src_σ_pow, baseDart_src]
      rcases (hcut_char v _).mp ⟨htmem, htsrc⟩ with ⟨j', hj'⟩
      have hpow : (P.map.σ ^ t) ((P.map.σ ^ s) b) = (P.map.σ ^ (s + t)) b := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
      rw [hpow] at hj'
      have hsj' : splitStart UL h j'.1 < h := by
        have hj'lt : j'.1 < splitCount UL h := j'.2
        have := splitStart_strictMono UL h hULpos hhpos hj'lt le_rfl
        rwa [splitStart_end UL h hULpos] at this
      have hid : splitStart UL h j'.1 = s + t :=
        diskOrbit_pow_inj P.map b (by rw [baseDart_src]; exact hsj')
          (by rw [baseDart_src]; omega) hj'
      have hj_lt : j.1 < splitCount UL h := j.2
      have hj'_lt : j'.1 < splitCount UL h := j'.2
      by_cases hcmp : j'.1 ≤ j.1
      · have hle : splitStart UL h j'.1 ≤ s := by
          rcases lt_or_eq_of_le hcmp with h1 | h2
          · exact le_of_lt (splitStart_strictMono UL h hULpos hhpos h1 (le_of_lt hj_lt))
          · change splitStart UL h j'.1 ≤ splitStart UL h j.1
            rw [h2]
        omega
      · have hge : splitStart UL h (j.1 + 1) ≤ splitStart UL h j'.1 := by
          by_cases heq : j.1 + 1 = j'.1
          · rw [heq]
          · exact le_of_lt (splitStart_strictMono UL h hULpos hhpos (by omega) (le_of_lt hj'_lt))
        have hnext : s + len = splitStart UL h (j.1 + 1) := splitStart_add_len UL h j.1
        omega
  -- Define intact outer predicate and piece paths + closures
  let isIntactOuter : { c : P.map.D // c ∈ P_cuts } → Prop :=
    fun c => ∃ p, P.outerOpt = some p ∧ diskLen P.map p.1 ≤ UL ∧ c.1 = p.2
  -- Helper: get (v, j) for any cut c ∈ P_cuts
  have hcut_decomp : ∀ c : { c : P.map.D // c ∈ P_cuts },
      ∃ j : Fin (splitCount UL (diskLen P.map (P.map.src c.1))),
        (P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
          (baseDart P (P.map.src c.1)) = c.1 :=
    fun c => (hcut_char (P.map.src c.1) c.1).mp ⟨c.2, rfl⟩
  have horig_le_UL : ∀ c : { c : P.map.D // c ∈ P_cuts },
      cutLen P.map P_cuts hP_cuts c.1 ≤ UL := by
    intro c
    rcases hcut_decomp c with ⟨j, hj⟩
    rw [← hj, hcutLen_eq]
    exact splitSegLen_le_UL hULpos
  have horig_imm : ∀ c : { c : P.map.D // c ∈ P_cuts },
      IsImmersedPath Γ (segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1)) := by
    intro c
    rcases hcut_decomp c with ⟨j, hj⟩
    let v := P.map.src c.1
    let h := diskLen P.map v
    have hhpos : 0 < h := diskLen_pos P.map P.disk_nonempty v
    have hcl : cutLen P.map P_cuts hP_cuts c.1 = splitSegLen UL h j.1 := by
      calc cutLen P.map P_cuts hP_cuts c.1
          = cutLen P.map P_cuts hP_cuts ((P.map.σ ^ splitStart UL h j.1) (baseDart P v)) := by rw [hj]
        _ = splitSegLen UL h j.1 := hcutLen_eq v j
    have hj_lt : j.1 < splitCount UL h := j.2
    have hbound : splitStart UL h j.1 + splitSegLen UL h j.1 ≤ h := by
      rw [splitStart_add_len]
      by_cases hlast : j.1 + 1 = splitCount UL h
      · rw [hlast, splitStart_end UL h hULpos]
      · exact le_of_lt (lt_of_lt_of_eq
          (splitStart_strictMono UL h hULpos hhpos (by omega) le_rfl)
          (splitStart_end UL h hULpos))
    have hlen_pos : 0 < splitSegLen UL h j.1 := by
      rw [← hcl]; exact cutLen_pos P.map P_cuts hP_cuts c.1
    have hseg_eq : segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1) =
        segPath P ((P.map.σ ^ splitStart UL h j.1) (baseDart P v)) (splitSegLen UL h j.1) := by
      rw [hcl]
      exact congrArg (fun d => segPath P d (splitSegLen UL h j.1)) hj.symm
    rw [hseg_eq]
    exact isImmersedPath_segPath P v hlen_pos hbound
  -- For each c ∈ P_cuts, choose a closure when diskLen > UL (and empty closure when diskLen ≤ UL)
  have hclosure_exists : ∀ c : { c : P.map.D // c ∈ P_cuts },
      ∃ q : List (OrientedEdge Γ),
        (diskLen P.map (P.map.src c.1) ≤ UL → q = []) ∧
        q.length ≤ D0 * L ∧
        (¬ isIntactOuter c → IsCyclicallyImmersed Γ (segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1) ++ q)) := by
    intro c
    by_cases hle : diskLen P.map (P.map.src c.1) ≤ UL
    · refine ⟨[], fun _ => rfl, Nat.zero_le _, ?_⟩
      intro hnotIntact
      rw [List.append_nil]
      have hcone : ∀ p, P.outerOpt = some p → P.map.src c.1 ≠ p.1 := by
        intro p hp hsrc
        apply hnotIntact
        refine ⟨p, hp, hsrc ▸ hle, ?_⟩
        rcases hcut_decomp c with ⟨j, hj⟩
        have hm1 : splitCount UL (diskLen P.map (P.map.src c.1)) = 1 := by
          unfold splitCount; simp [hle]
        have hj0 : j.1 = 0 := by omega
        calc c.1 = (P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
              (baseDart P (P.map.src c.1)) := hj.symm
          _ = baseDart P (P.map.src c.1) := by rw [hj0, splitStart_zero]; rfl
          _ = p.2 := by rw [hsrc]; exact baseDart_outer P hp
      rcases hcut_decomp c with ⟨j, hj⟩
      have hm1 : splitCount UL (diskLen P.map (P.map.src c.1)) = 1 := by
        unfold splitCount; simp [hle]
      have hj0 : j.1 = 0 := by omega
      have hcb : c.1 = baseDart P (P.map.src c.1) := by
        calc c.1 = (P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
              (baseDart P (P.map.src c.1)) := hj.symm
          _ = baseDart P (P.map.src c.1) := by rw [hj0, splitStart_zero]; rfl
      have hcl : cutLen P.map P_cuts hP_cuts c.1 = diskLen P.map (P.map.src c.1) := by
        calc cutLen P.map P_cuts hP_cuts c.1
            = cutLen P.map P_cuts hP_cuts ((P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
                (baseDart P (P.map.src c.1))) := by rw [hj]
          _ = splitSegLen UL (diskLen P.map (P.map.src c.1)) j.1 := hcutLen_eq (P.map.src c.1) j
          _ = diskLen P.map (P.map.src c.1) := by
              rw [hj0]; unfold splitSegLen splitCount; simp [hle, Nat.mod_one]
      have hseg_eq : segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1) =
          segPath P (baseDart P (P.map.src c.1)) (diskLen P.map (P.map.src c.1)) := by
        rw [hcl]
        exact congrArg (fun d => segPath P d (diskLen P.map (P.map.src c.1))) hcb
      rw [hseg_eq]
      exact isCyclicallyImmersed_coneDisk P (P.map.src c.1) hcone
    · rcases exists_short_closure hd hlam hL hPF.min_deg hPF.girth_ge hPF.diam_le hPF.card_log_le
          (segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1)) (horig_imm c) with ⟨q, hqlen, hqcyc⟩
      exact ⟨q, fun h => absurd h hle, hqlen, fun _ => hqcyc⟩
  let closureOf : { c : P.map.D // c ∈ P_cuts } → List (OrientedEdge Γ) :=
    fun c => Classical.choose (hclosure_exists c)
  have hcl_spec := fun c => Classical.choose_spec (hclosure_exists c)
  let piecePath : { c : P.map.D // c ∈ P_cuts } → List (OrientedEdge Γ) :=
    fun c => segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1) ++ closureOf c
  let addLen : { c : P.map.D // c ∈ P_cuts } → ℕ := fun c => (closureOf c).length
  -- Verify all properties
  have hpath_len : ∀ c, (piecePath c).length = cutLen P.map P_cuts hP_cuts c.1 + addLen c := by
    intro c; simp [piecePath, addLen]
  have hpath_orig : ∀ c (t : ℕ) (ht : t < cutLen P.map P_cuts hP_cuts c.1),
      (piecePath c)[t]'(by rw [hpath_len]; omega) = P.edge ((P.map.σ ^ t) c.1) := by
    intro c t ht
    simp only [piecePath]
    rw [List.getElem_append_left (by simp [ht])]
    exact segPath_getElem P c.1 _ t (by simp [ht])
  have htot_le : ∀ c, (piecePath c).length ≤ (U + D0) * L := by
    intro c
    rw [hpath_len]
    have h1 : cutLen P.map P_cuts hP_cuts c.1 ≤ U * L := horig_le_UL c
    have h2 : addLen c ≤ D0 * L := (hcl_spec c).2.1
    calc cutLen P.map P_cuts hP_cuts c.1 + addLen c
        ≤ U * L + D0 * L := Nat.add_le_add h1 h2
      _ = (U + D0) * L := by ring
  have hintact_uniq : ∀ c₁ c₂, isIntactOuter c₁ → isIntactOuter c₂ → c₁ = c₂ := by
    rintro c₁ c₂ ⟨p₁, hp₁, _, hc₁⟩ ⟨p₂, hp₂, _, hc₂⟩
    have hp : p₁ = p₂ := Option.some.inj (hp₁.symm.trans hp₂)
    subst hp
    exact Subtype.ext (hc₁.trans hc₂.symm)
  have hcone_exists : ∃ v0 : P.map.V, (∀ p, P.outerOpt = some p → v0 ≠ p.1) ∧ L ≤ diskLen P.map v0 := by
    rcases P.has_cone_disk with ⟨v0, hv0⟩
    exact ⟨v0, hv0, coneDisk_len_ge_L hPF.girth_ge P v0 hv0⟩
  have hintact_spec : ∀ c, isIntactOuter c →
      IsImmersedPath Γ (piecePath c) ∧
      (∀ hpos : 0 < (piecePath c).length, ((piecePath c)[0]'hpos).src = r) ∧
      (piecePath c).length + L ≤ Fintype.card P.map.D := by
    rintro c ⟨p, hp, hle, hcp⟩
    have hsrc_c : P.map.src c.1 = p.1 := by rw [hcp]; exact P.outer_src p hp
    have hq_nil : closureOf c = [] := (hcl_spec c).1 (hsrc_c.symm ▸ hle)
    have hp_eq : piecePath c = segPath P c.1 (cutLen P.map P_cuts hP_cuts c.1) := by
      simp [piecePath, hq_nil]
    have hcl_eq : cutLen P.map P_cuts hP_cuts c.1 = diskLen P.map p.1 := by
      rcases hcut_decomp c with ⟨j, hj⟩
      have hm1 : splitCount UL (diskLen P.map (P.map.src c.1)) = 1 := by
        unfold splitCount; simp [hsrc_c, hle]
      have hj0 : j.1 = 0 := by omega
      calc cutLen P.map P_cuts hP_cuts c.1
          = cutLen P.map P_cuts hP_cuts ((P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
              (baseDart P (P.map.src c.1))) := by rw [hj]
        _ = splitSegLen UL (diskLen P.map (P.map.src c.1)) j.1 := hcutLen_eq (P.map.src c.1) j
        _ = diskLen P.map p.1 := by
            rw [hj0, hsrc_c]; unfold splitSegLen splitCount; simp [hle, Nat.mod_one]
    refine ⟨by rw [hp_eq]; exact horig_imm c, ?_, ?_⟩
    · intro hpos
      have h0 : (piecePath c)[0]'hpos = P.edge c.1 := by
        have hpos' : 0 < cutLen P.map P_cuts hP_cuts c.1 := cutLen_pos P.map P_cuts hP_cuts c.1
        simpa using hpath_orig c 0 hpos'
      rw [h0, hcp]
      exact P.outer_root p hp
    · rcases hcone_exists with ⟨v0, hv0, hL_v0⟩
      have hv0_ne : v0 ≠ p.1 := hv0 p hp
      have hsum_le : diskLen P.map p.1 + diskLen P.map v0 ≤ Fintype.card P.map.D := by
        rw [← sum_diskLen P.map]
        have hsub : ({p.1, v0} : Finset P.map.V) ⊆ Finset.univ := Finset.subset_univ _
        have h2 := Finset.sum_le_sum_of_subset hsub (f := diskLen P.map)
        rwa [Finset.sum_pair hv0_ne.symm] at h2
      have hplen : (piecePath c).length = diskLen P.map p.1 := by
        rw [hp_eq, segPath_length, hcl_eq]
      omega
  have hclosed_not : ∀ c, ¬ isIntactOuter c →
      IsCyclicallyImmersed Γ (piecePath c) ∧ L ≤ cutLen P.map P_cuts hP_cuts c.1 := by
    intro c hnot
    refine ⟨(hcl_spec c).2.2 hnot, ?_⟩
    by_cases hle : diskLen P.map (P.map.src c.1) ≤ UL
    · have hcone : ∀ p, P.outerOpt = some p → P.map.src c.1 ≠ p.1 := by
        intro p hp hsrc
        apply hnot
        refine ⟨p, hp, hsrc ▸ hle, ?_⟩
        rcases hcut_decomp c with ⟨j, hj⟩
        have hm1 : splitCount UL (diskLen P.map (P.map.src c.1)) = 1 := by
          unfold splitCount; simp [hle]
        have hj0 : j.1 = 0 := by omega
        calc c.1 = (P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
              (baseDart P (P.map.src c.1)) := hj.symm
          _ = baseDart P (P.map.src c.1) := by rw [hj0, splitStart_zero]; rfl
          _ = p.2 := by rw [hsrc]; exact baseDart_outer P hp
      rcases hcut_decomp c with ⟨j, hj⟩
      have hm1 : splitCount UL (diskLen P.map (P.map.src c.1)) = 1 := by
        unfold splitCount; simp [hle]
      have hj0 : j.1 = 0 := by omega
      have hcl : cutLen P.map P_cuts hP_cuts c.1 = diskLen P.map (P.map.src c.1) := by
        calc cutLen P.map P_cuts hP_cuts c.1
            = cutLen P.map P_cuts hP_cuts ((P.map.σ ^ splitStart UL (diskLen P.map (P.map.src c.1)) j.1)
                (baseDart P (P.map.src c.1))) := by rw [hj]
          _ = splitSegLen UL (diskLen P.map (P.map.src c.1)) j.1 := hcutLen_eq (P.map.src c.1) j
          _ = diskLen P.map (P.map.src c.1) := by
              rw [hj0]; unfold splitSegLen splitCount; simp [hle, Nat.mod_one]
      rw [hcl]
      exact coneDisk_len_ge_L hPF.girth_ge P (P.map.src c.1) hcone
    · push Not at hle
      rcases hcut_decomp c with ⟨j, hj⟩
      rw [← hj, hcutLen_eq]
      exact splitSegLen_ge_L hU3 (by omega) hle
  -- Bound P_cuts.card * L ≤ 2 * |D|
  have hcuts_mul_L : P_cuts.card * L ≤ 2 * Fintype.card P.map.D := by
    have hH_ge_L : L ≤ Fintype.card P.map.D := by
      rcases hcone_exists with ⟨v0, _, hL_v0⟩
      rw [← sum_diskLen P.map]
      exact le_trans hL_v0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0))
    let intactSet := (Finset.univ : Finset { c : P.map.D // c ∈ P_cuts }).filter (fun c => isIntactOuter c)
    let closedSet := (Finset.univ : Finset { c : P.map.D // c ∈ P_cuts }).filter (fun c => ¬ isIntactOuter c)
    have hint_le1 : intactSet.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c1 h1 c2 h2
      simp only [intactSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hintact_uniq c1 c2 h1 h2
    have hpart : intactSet.card + closedSet.card = P_cuts.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset { c : P.map.D // c ∈ P_cuts }))
        (p := isIntactOuter)
      simpa [intactSet, closedSet] using h
    have hclosed_sum : closedSet.card * L ≤ Fintype.card P.map.D := by
      rw [← sum_cutLen_eq_card_D P.map P_cuts hP_cuts]
      calc closedSet.card * L = ∑ _c ∈ closedSet, L := by simp
        _ ≤ ∑ c ∈ closedSet, cutLen P.map P_cuts hP_cuts c.1 :=
          Finset.sum_le_sum (fun c hc =>
            (hclosed_not c (Finset.mem_filter.mp hc).2).2)
        _ ≤ ∑ c : { c : P.map.D // c ∈ P_cuts }, cutLen P.map P_cuts hP_cuts c.1 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    nlinarith
  -- Bound ∑ addLen ≤ (2 * D0 / U) * |D|
  have hsum_addLen : ((∑ c : { c : P.map.D // c ∈ P_cuts }, addLen c : ℕ) : ℝ) ≤
      (2 * (D0 : ℝ) / (U : ℝ)) * (Fintype.card P.map.D : ℝ) := by
    -- Fiberwise sum over vertices v : P.map.V
    have hfib_sum : ∑ c : { c : P.map.D // c ∈ P_cuts }, addLen c =
        ∑ v : P.map.V, ∑ c ∈ Finset.univ.filter (fun c : { c : P.map.D // c ∈ P_cuts } => P.map.src c.1 = v),
          addLen c := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hUposR : (0 : ℝ) < (U : ℝ) := by
      have : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU3
      linarith
    have hv_bound : ∀ v : P.map.V,
        ((∑ c ∈ Finset.univ.filter (fun c : { c : P.map.D // c ∈ P_cuts } => P.map.src c.1 = v),
          addLen c : ℕ) : ℝ) ≤ (2 * (D0 : ℝ) / (U : ℝ)) * (diskLen P.map v : ℝ) := by
      intro v
      set Fv := Finset.univ.filter (fun c : { c : P.map.D // c ∈ P_cuts } => P.map.src c.1 = v)
      by_cases hle : diskLen P.map v ≤ UL
      · have hzero : ∑ c ∈ Fv, addLen c = 0 := by
          refine Finset.sum_eq_zero (fun c hc => ?_)
          have hsrc : P.map.src c.1 = v := (Finset.mem_filter.mp hc).2
          have hnil : closureOf c = [] := (hcl_spec c).1 (hsrc.symm ▸ hle)
          simp [addLen, hnil]
        rw [hzero, Nat.cast_zero]
        positivity
      · push Not at hle
        -- Card of Fv equals splitCount UL (diskLen P.map v)
        have hFv_card : Fv.card ≤ splitCount UL (diskLen P.map v) := by
          have hsub : Fv.image Subtype.val ⊆ diskCuts v := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
            have hsrc : P.map.src c.1 = v := (Finset.mem_filter.mp hc).2
            rcases (hcut_char v c.1).mp ⟨c.2, hsrc⟩ with ⟨j, hj⟩
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          have hinj : Set.InjOn Subtype.val (Fv : Set { c : P.map.D // c ∈ P_cuts }) :=
            fun _ _ _ _ h => Subtype.ext h
          calc Fv.card = (Fv.image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (diskCuts v).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin (splitCount UL (diskLen P.map v)))).card := Finset.card_image_le
            _ = splitCount UL (diskLen P.map v) := by simp
        have hsum_le : ∑ c ∈ Fv, addLen c ≤ splitCount UL (diskLen P.map v) * (D0 * L) := by
          calc ∑ c ∈ Fv, addLen c
              ≤ ∑ _c ∈ Fv, (D0 * L) := Finset.sum_le_sum (fun c _ => (hcl_spec c).2.1)
            _ = Fv.card * (D0 * L) := by simp
            _ ≤ splitCount UL (diskLen P.map v) * (D0 * L) := Nat.mul_le_mul_right _ hFv_card
        have hmul2 : splitCount UL (diskLen P.map v) * UL ≤ 2 * diskLen P.map v :=
          splitCount_mul_le_two_h hULpos hle
        have hnat : U * (∑ c ∈ Fv, addLen c) ≤ 2 * D0 * diskLen P.map v := by
          calc U * (∑ c ∈ Fv, addLen c)
              ≤ U * (splitCount UL (diskLen P.map v) * (D0 * L)) := Nat.mul_le_mul_left U hsum_le
            _ = D0 * (splitCount UL (diskLen P.map v) * UL) := by simp only [UL]; ring
            _ ≤ D0 * (2 * diskLen P.map v) := Nat.mul_le_mul_left D0 hmul2
            _ = 2 * D0 * diskLen P.map v := by ring
        have hreal : (U : ℝ) * ((∑ c ∈ Fv, addLen c : ℕ) : ℝ) ≤
            2 * (D0 : ℝ) * (diskLen P.map v : ℝ) := by exact_mod_cast hnat
        rw [div_mul_eq_mul_div, le_div_iff₀ hUposR]
        linarith
    rw [hfib_sum, Nat.cast_sum]
    calc ∑ v : P.map.V, ((∑ c ∈ Finset.univ.filter (fun c : { c : P.map.D // c ∈ P_cuts } => P.map.src c.1 = v),
            addLen c : ℕ) : ℝ)
        ≤ ∑ v : P.map.V, (2 * (D0 : ℝ) / (U : ℝ)) * (diskLen P.map v : ℝ) :=
          Finset.sum_le_sum (fun v _ => hv_bound v)
      _ = (2 * (D0 : ℝ) / (U : ℝ)) * ∑ v : P.map.V, (diskLen P.map v : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (2 * (D0 : ℝ) / (U : ℝ)) * (Fintype.card P.map.D : ℝ) := by
          congr 1
          exact_mod_cast sum_diskLen P.map
  exact ⟨{
    P_cuts := P_cuts
    hP_cuts := hP_cuts
    hBreak_mem := hBreak_mem
    piecePath := piecePath
    addLen := addLen
    path_len := hpath_len
    path_orig_getElem := hpath_orig
    orig_le_UL := horig_le_UL
    tot_le_UDL := htot_le
    isIntactOuter := isIntactOuter
    intactOuter_unique := hintact_uniq
    intactOuter_spec := hintact_spec
    closed_of_not_intactOuter := hclosed_not
    cuts_mul_L_le_two_H := hcuts_mul_L
    sum_addLen_le := hsum_addLen
  }⟩

end SplitAndClosePicture

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst
