import Mathlib.Data.List.GetD
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle003

section
open Finset SmoothPred.D2

noncomputable section

namespace SmoothPred.D5



structure PhysicalPath (n K M : ℕ) where
  start : Point
  data : Record n K M

namespace PhysicalPath

variable {n W K M P : ℕ}

def pos (q : PhysicalPath n K M) : ℕ → Point
  | 0 => q.start
  | j + 1 => if h : j < n then q.data.cols ⟨j, h⟩ else (0, 0)

def labels (q : PhysicalPath n K M) : ℕ → Fin K → Fin M → ℕ
  | 0 => q.data.initial
  | j + 1 => fun i m => if h : j < n then
      if m = (q.data.changes ⟨j, h⟩ i).1 then (q.data.changes ⟨j, h⟩ i).2
      else labels q j i m
    else labels q j i m

def HasRoot (q : PhysicalPath n K M) : Prop :=
  0 < q.start.1 ∧ IsCoprime q.start.1 q.start.2

def complement (q : PhysicalPath n K M) (h : q.HasRoot) : Point :=
  Classical.choose (exists_unique_root h.1 h.2).exists

theorem canonical_complement (q : PhysicalPath n K M) (h : q.HasRoot) :
    canonical q.start (q.complement h) :=
  Classical.choose_spec (exists_unique_root h.1 h.2).exists

def rooted (q : PhysicalPath n K M) (s : Point) : Record n K M :=
  { q.data with cols := fun j => extract q.start s (q.data.cols j) }

abbrev Index (n W K M P : ℕ) := Code n W K M P × Point × Point

def first (p s : Point) : Point := (p.1, s.1)
def second (p s : Point) : Point := (p.2, s.2)
def startOf (a b : Point) : Point := (a.1, b.1)
def complementOf (a b : Point) : Point := (a.2, b.2)

def toIndex (q : PhysicalPath n K M) (h : q.HasRoot)
    (hb : (q.rooted (q.complement h)).Bounded W P) : Index n W K M P :=
  (encodeRecord _ hb, first q.start (q.complement h), second q.start (q.complement h))

def fromIndex (x : Index n W K M P) : PhysicalPath n K M :=
  ⟨startOf x.2.1 x.2.2, { decodeRecord x.1 with
    cols := fun j => place (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2)
      (vertex x.1 (j.val + 1)) }⟩

theorem fromIndex_toIndex (q : PhysicalPath n K M) (h : q.HasRoot)
    (hb : (q.rooted (q.complement h)).Bounded W P) :
    fromIndex (q.toIndex h hb) = q := by
  have hc := (q.canonical_complement h).1
  have heq := decode_encode_record _ hb
  have hcols (j : Fin n) :
      vertex (encodeRecord _ hb) (j.val + 1) =
        extract q.start (q.complement h) (q.data.cols j) :=
    congrArg (fun r : Record n K M => r.cols j) heq
  rcases q with ⟨p, u, a, b⟩
  change PhysicalPath.mk p ⟨_, _, _⟩ = PhysicalPath.mk p ⟨u, a, b⟩
  apply congrArg (PhysicalPath.mk p)
  rw [Record.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext j
    change place p (complement _ h) (vertex (encodeRecord _ hb) (j.val + 1)) = u j
    rw [hcols]
    exact place_extract hc _
  · exact congrArg Record.initial heq
  · exact congrArg Record.changes heq

theorem fromIndex_hasRoot (x : Index n W K M P)
    (hc : canonical (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2)) :
    (fromIndex x).HasRoot := by
  let p := startOf x.2.1 x.2.2
  let s := complementOf x.2.1 x.2.2
  have hdet : p.1 * s.2 - p.2 * s.1 = 1 := hc.1
  refine ⟨hc.2.1.trans_lt hc.2.2, s.2, -s.1, ?_⟩
  change s.2 * p.1 + -s.1 * p.2 = 1
  linear_combination hdet

theorem rooted_fromIndex (x : Index n W K M P)
    (hc : canonical (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2))
    (h : (fromIndex x).HasRoot) :
    (fromIndex x).rooted ((fromIndex x).complement h) = decodeRecord x.1 := by
  have he : (fromIndex x).complement h = complementOf x.2.1 x.2.2 :=
    canonical_unique hc ((fromIndex x).canonical_complement h)
  rw [he]
  have hcols : (fun j : Fin n => extract (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2)
      (place (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2) (vertex x.1 (j.val + 1)))) =
        (decodeRecord x.1).cols := funext fun j => extract_place hc.1 _
  change Record.mk
    (fun j => extract (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2)
      (place (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2) (vertex x.1 (j.val + 1))))
    (decodeRecord x.1).initial (decodeRecord x.1).changes = decodeRecord x.1
  rw [hcols] <;> cases decodeRecord x.1 <;> rfl

theorem toIndex_fromIndex (x : Index n W K M P)
    (hc : canonical (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2))
    (h : (fromIndex x).HasRoot)
    (hb : ((fromIndex x).rooted ((fromIndex x).complement h)).Bounded W P) :
    (fromIndex x).toIndex h hb = x := by
  have he : (fromIndex x).complement h = complementOf x.2.1 x.2.2 :=
    canonical_unique hc ((fromIndex x).canonical_complement h)
  have hcode : encodeRecord _ hb = x.1 := by
    have heq := rooted_fromIndex x hc h
    have : decodeRecord (encodeRecord _ hb) = decodeRecord x.1 :=
      (decode_encode_record _ hb).trans heq
    exact (recordEquiv n W K M P).symm.injective (Subtype.ext this)
  have hs : second (fromIndex x).start (complementOf x.2.1 x.2.2) = x.2.2 := by
    rcases x with ⟨c, ⟨a, b⟩, ⟨u, v⟩⟩
    rfl
  exact Prod.ext hcode (Prod.ext
    (congrArg (first (fromIndex x).start) he)
    ((congrArg (second (fromIndex x).start) he).trans hs))

theorem pos_fromIndex (x : Index n W K M P) {j : ℕ} (hj : j ≤ n) :
    (fromIndex x).pos j =
      place (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2) (vertex x.1 j) := by
  cases j with
  | zero => simp [pos, fromIndex, vertex, place]
  | succ j => simp only [pos, dif_pos (show j < n by omega), fromIndex]

theorem labels_fromIndex (x : Index n W K M P) (j : ℕ) :
    (fromIndex x).labels j = listAt x.1 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i m
    by_cases hj : j < n
    · simp only [labels, listAt, dif_pos hj, ih] <;> rfl
    · simp only [labels, listAt, dif_neg hj, ih]


def Closed (q : PhysicalPath n K M) : Prop := q.pos n = q.start

theorem closed_fromIndex (x : Index n W K M P)
    (hc : canonical (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2)) :
    (fromIndex x).Closed ↔ vertex x.1 n = (1, 0) := by
  unfold Closed
  rw [pos_fromIndex x le_rfl]
  exact path_closes hc.1 _



theorem bounded_rooted (q : PhysicalPath n K M) (h : q.HasRoot) {U H : ℝ}
    (hu : 0 < U) (hH : 0 ≤ H)
    (hbox : ∀ j ≤ n, U ≤ (q.pos j).1 ∧ ((q.pos j).1 : ℝ) ≤ 16 * U)
    (hdet : ∀ j < n, |(crossV (q.pos j) (q.pos (j + 1)) : ℝ)| ≤ H)
    (hinit : ∀ i m, 0 < q.data.initial i m ∧ q.data.initial i m ≤ P)
    (hadd : ∀ j i, 0 < (q.data.changes j i).2 ∧ (q.data.changes j i).2 ≤ P) :
    (q.rooted (q.complement h)).Bounded (coordRadius n H) P := by
  let s := q.complement h
  let z := fun j => extract q.start s (q.pos j)
  have hc : canonical q.start s := q.canonical_complement h
  have hp := hbox 0 (Nat.zero_le n)
  have hz : ∀ j, place q.start s (z j) = q.pos j :=
    fun j => place_extract hc.1 _
  have hz0 : z 0 = (1, 0) := (path_closes hc.1 _).mp (hz 0)
  have hhorizontal : ∀ j ≤ n, U ≤ dotV (first q.start s) (z j) ∧
      dotV (first q.start s) (z j) ≤ 16 * U := by
    intro j hj
    have he : dotV (first q.start s) (z j) = ((q.pos j).1 : ℝ) := by
      rw [← hz j]
      simp only [dotV, first, place, Int.cast_add, Int.cast_mul]
    rw [he]
    exact hbox j hj
  have hcross j (hj : j < n) : |(crossV (z j) (z (j + 1)) : ℝ)| ≤ H := by
    rw [← place_cross hc.1 (z j) (z (j + 1)), hz j, hz (j + 1)]
    exact hdet j hj
  have hW : 16 + 16 ^ 2 * (n : ℝ) * H ≤ (coordRadius n H : ℝ) :=
    Nat.le_ceil _
  have cv (a : ℤ) (ha : |(a : ℝ)| ≤ (coordRadius n H : ℝ)) :
      a.natAbs ≤ coordRadius n H := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact_mod_cast ha
  refine ⟨?_, hinit, hadd⟩
  intro j
  have hheight := column_height (p := first q.start s) (n := n)
    z hu (by norm_num : (1 : ℝ) ≤ 16) hH hp.1 hp.2 hc.2.1 hc.2.2 hz0
      hhorizontal hcross (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  have hej : z (j.val + 1) = (q.rooted s).cols j := by
    simp [z, pos, rooted, j.isLt]
  rw [hej] at hheight
  exact ⟨cv _ (hheight.1.trans hW), cv _ (by linarith [hheight.2])⟩

variable {J : ℕ}

def op (q : PhysicalPath n K (J + 1)) (j : Fin n) : SlotOp (Fin K) J ℕ :=
  SlotOp.ofSrc (fun i => (q.data.changes j i).1) (q.labels j.val)
    (fun i => (q.data.changes j i).2)

def realPoint (p : Point) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

def weight (q : PhysicalPath n K (J + 1)) (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) : ℂ :=
  ((statePrefactor v J : ℝ) : ℂ) * ∏ j : Fin n,
    (q.op j).edgeWeight (realPoint (q.pos j.val)) (realPoint (q.pos (j.val + 1))) α
      (fun a => ((slotPrefactor v (d/a) J : ℝ) : ℂ)) ξ (phaseExp (2 * Real.pi))

theorem weight_fromIndex (x : Index n W K (J + 1) P)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) :
    (fromIndex x).weight v d α ξ =
      physicalWeight v d α ξ x.1 (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2) := by
  unfold weight physicalWeight
  apply congrArg (fun z : ℂ => ((statePrefactor v J : ℝ) : ℂ) * z)
  apply prod_congr rfl
  intro j _
  have hop : (fromIndex x).op j = codeOp x.1 j := by
    unfold op
    rw [labels_fromIndex] <;> rfl
  simp only [hop, pos_fromIndex x j.isLt.le, pos_fromIndex x j.isLt, realPoint, placeR]

open scoped Classical in
def indices (paths : Finset (PhysicalPath n K M))
    (h : ∀ q ∈ paths, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths), (q.rooted (q.complement (h q hq))).Bounded W P) :
    Finset (Index n W K M P) :=
  paths.attach.image fun q => q.val.toIndex (h q.val q.property) (hb q.val q.property)

open scoped Classical in
theorem mem_indices (paths : Finset (PhysicalPath n K M))
    (h : ∀ q ∈ paths, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths), (q.rooted (q.complement (h q hq))).Bounded W P)
    (x : Index n W K M P) :
    x ∈ indices paths h hb ↔
      canonical (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2) ∧
        fromIndex x ∈ paths := by
  rw [indices, mem_image]
  constructor
  · rintro ⟨q, _, rfl⟩
    refine ⟨q.val.canonical_complement (h q.val q.property), ?_⟩
    simpa only [fromIndex_toIndex] using q.property
  · rintro ⟨hc, hq⟩
    exact ⟨⟨fromIndex x, hq⟩, mem_attach _ _, toIndex_fromIndex x hc _ _⟩

end PhysicalPath


namespace PhysicalPath

variable {n W K M P : ℕ}

open scoped Classical in
def codes (T : Finset (Index n W K M P)) : Finset (Code n W K M P) :=
  T.image Prod.fst

open scoped Classical in
def firstRows (T : Finset (Index n W K M P)) (c : Code n W K M P) : Finset Point :=
  (T.filter fun x => x.1 = c).image fun x => x.2.1

open scoped Classical in
def secondRows (T : Finset (Index n W K M P)) (c : Code n W K M P) (a : Point) :
    Finset Point :=
  (T.filter fun x => x.1 = c ∧ x.2.1 = a).image fun x => x.2.2

def rootBox (T : Finset (Index n W K M P)) (c : Code n W K M P) : RootBox :=
  ⟨firstRows T c, secondRows T c, fun _ => 1⟩

theorem mem_secondRows (T : Finset (Index n W K M P)) (c : Code n W K M P) (a b : Point) :
    b ∈ (rootBox T c).R a ↔ (c, a, b) ∈ T := by
  classical
  change b ∈ secondRows T c a ↔ _
  rw [secondRows, mem_image]
  constructor
  · rintro ⟨⟨c', a', b'⟩, hx, hb⟩
    obtain ⟨hm, hc, ha⟩ := mem_filter.mp hx
    change c' = c at hc
    change a' = a at ha
    change b' = b at hb
    simpa only [hc, ha, hb] using hm
  · intro hx
    exact ⟨(c, a, b), mem_filter.mpr ⟨hx, rfl, rfl⟩, rfl⟩

theorem mem_rootBox (paths : Finset (PhysicalPath n K M)) (h : ∀ q ∈ paths, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths), (q.rooted (q.complement (h q hq))).Bounded W P)
    (c : Code n W K M P) (a b : Point) :
    b ∈ (rootBox (indices paths h hb) c).R a ↔
      canonical (startOf a b) (complementOf a b) ∧ fromIndex (c, a, b) ∈ paths := by
  rw [mem_secondRows, mem_indices]

private theorem sum_index (T : Finset (Index n W K M P))
    (F : Index n W K M P → ℂ) :
    ∑ x ∈ T, F x =
      ∑ c ∈ codes T, ∑ a ∈ firstRows T c, ∑ b ∈ secondRows T c a, F (c, a, b) := by
  classical
  let D := (codes T).sigma fun c => (firstRows T c).sigma fun a => secondRows T c a
  calc
    _ = ∑ x ∈ D, F (x.1, x.2.1, x.2.2) := by
      refine sum_bij (fun x _ => ⟨x.1, ⟨x.2.1, x.2.2⟩⟩) ?_ ?_ ?_ ?_
      · intro x hx
        refine mem_sigma.mpr ⟨mem_image_of_mem Prod.fst hx, mem_sigma.mpr ⟨?_, ?_⟩⟩
        · exact mem_image_of_mem _ (mem_filter.mpr ⟨hx, rfl⟩)
        · exact (mem_secondRows T x.1 x.2.1 x.2.2).mpr hx
      · intro x _ y _ hxy
        exact congrArg (fun z : Σ _ : Code n W K M P, Σ _ : Point, Point =>
          (z.1, z.2.1, z.2.2)) hxy
      · rintro ⟨c, a, b⟩ hx
        exact ⟨(c, a, b), (mem_secondRows T c a b).mp (mem_sigma.mp (mem_sigma.mp hx).2).2, rfl⟩
      · intro x _
        rfl
    _ = _ := by simp only [D, sum_sigma]




theorem sum_physical {J : ℕ} (paths : Finset (PhysicalPath n K (J + 1)))
    (h : ∀ q ∈ paths, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths), (q.rooted (q.complement (h q hq))).Bounded W P)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) :
    ∑ q ∈ paths, q.weight v d α ξ =
      ∑ c ∈ codes (indices paths h hb), (rootBox (indices paths h hb) c).physical c v d α ξ := by
  classical
  let f := fun q : {q // q ∈ paths} => q.val.toIndex (h q.val q.property) (hb q.val q.property)
  let T := indices paths h hb
  have hinj : Function.Injective f := by
    intro q r he
    apply Subtype.ext
    simpa only [f, fromIndex_toIndex] using congrArg fromIndex he
  calc
    _ = ∑ q ∈ paths.attach, q.val.weight v d α ξ := (sum_attach _ _).symm
    _ = ∑ x ∈ T, (fromIndex x).weight v d α ξ := by
      change _ = ∑ x ∈ paths.attach.image f, (fromIndex x).weight v d α ξ
      rw [sum_image (fun _ _ _ _ he => hinj he)]
      apply sum_congr rfl
      intro q _
      rw [show fromIndex (f q) = q.val from fromIndex_toIndex _ _ _]
    _ = _ := by
      rw [sum_index]
      simp only [rootBox, RootBox.physical, one_mul]
      refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact weight_fromIndex (c, a, b) v d α ξ

end PhysicalPath

end SmoothPred.D5

namespace SmoothPred.D5

abbrev PhysicalState (K J : ℕ) := Point × (Fin K → Fin (J + 1) → ℕ)
abbrev PhysicalChoice (K J : ℕ) := Fin K → Fin (J + 1) × ℕ

namespace PhysicalWalk

variable {K J n : ℕ}

abbrev Entry (K J : ℕ) := PhysicalState K J × PhysicalChoice K J

private def entry (l : List (Entry K J)) (j : ℕ) : Entry K J :=
  l.getD j (((0, 0), fun _ _ => 0), fun _ => (0, 0))

private def state (s : PhysicalState K J) (l : List (Entry K J)) : ℕ → PhysicalState K J
  | 0 => s
  | j + 1 => (entry l j).1

private theorem state_cons (s : PhysicalState K J) (x : Entry K J)
    (l : List (Entry K J)) (j : ℕ) :
    state s (x :: l) (j + 1) = state x.1 l j := by
  cases j <;> simp only [state, entry, List.getD_cons_zero, List.getD_cons_succ]

variable {states : Finset (PhysicalState K J)}
variable {choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J)}

private theorem step {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) {j : ℕ} (hj : j < l.length) :
    state s l (j + 1) ∈ states ∧ (entry l j).2 ∈ choices (state s l j) (state s l (j + 1)) := by
  induction l generalizing s j with
  | nil => simp at hj
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    obtain ⟨hu, hk, hl⟩ := hl
    cases j with
    | zero => simpa only [state, entry, List.getD_cons_zero] using And.intro hu hk
    | succ j =>
      have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
      simpa only [state_cons, entry, List.getD_cons_succ] using ih hl hj'

private theorem last {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) : state s l l.length = t := by
  induction l generalizing s with
  | nil => exact hl
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    rw [List.length_cons, state_cons]
    exact ih hl.2.2

def path (n : ℕ) (s : PhysicalState K J) (l : List (Entry K J)) :
    PhysicalPath n K (J + 1) :=
  ⟨s.1, ⟨fun j => (entry l j.val).1.1, s.2, fun j => (entry l j.val).2⟩⟩

private theorem pos_path (s : PhysicalState K J) (l : List (Entry K J))
    {j : ℕ} (hj : j ≤ n) : (path n s l).pos j = (state s l j).1 := by
  cases j with
  | zero => rfl
  | succ j => simp only [PhysicalPath.pos, dif_pos (show j < n by omega), path, state]

abbrev RespectsLists (choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J)) :=
  ∀ s t k, k ∈ choices s t →
    ∀ i, t.2 i = Function.update (s.2 i) (k i).1 (k i).2

private theorem labels_path (hupdate : RespectsLists choices)
    {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) (hlen : l.length = n) :
    ∀ j ≤ n, (path n s l).labels j = (state s l j).2 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < n := hj
    have h := hupdate _ _ _ (step hl (show j < l.length by omega)).2
    funext i m
    have hchange :
        (path n s l).data.changes ⟨j, hj'⟩ = (entry l j).2 := rfl
    have hval := congrFun (h i) m
    rw [Function.update_apply] at hval
    simp only [PhysicalPath.labels, dif_pos hj', hchange, ih hj'.le]
    exact hval.symm

def edgeValue (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ)
    (s t : PhysicalState K J) (k : PhysicalChoice K J) : ℂ :=
  (SlotOp.ofSrc (fun i => (k i).1) s.2 (fun i => (k i).2)).edgeWeight
    (PhysicalPath.realPoint s.1) (PhysicalPath.realPoint t.1) α
    (fun a => ((slotPrefactor v (d/a) J : ℝ) : ℂ)) ξ (phaseExp (2 * Real.pi))

private theorem prod_walk (E : PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ)
    (s : PhysicalState K J) (l : List (Entry K J)) :
    Slots.pathProd E s l = ∏ j : Fin l.length,
      E (state s l j.val) (state s l (j.val + 1)) (entry l j.val).2 := by
  induction l generalizing s with
  | nil => simp [Slots.pathProd]
  | cons x l ih =>
    obtain ⟨t, k⟩ := x
    rw [Slots.pathProd, List.length_cons, Fin.prod_univ_succ, ih]
    change E s t k * (∏ j : Fin l.length, _) =
      E s t k * (∏ j : Fin l.length,
        E (state s ((t, k) :: l) (j.val + 1)) (state s ((t, k) :: l) (j.val + 1 + 1))
          (entry ((t, k) :: l) (j.val + 1)).2)
    congr 1
    apply prod_congr rfl
    intro j _
    simp only [state_cons, entry, List.getD_cons_succ]

private theorem weight_path (hupdate : RespectsLists choices)
    {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) (hlen : l.length = n)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) :
    (path n s l).weight v d α ξ =
      ((statePrefactor v J : ℝ) : ℂ) * Slots.pathProd (edgeValue v d α ξ) s l := by
  subst n
  rw [PhysicalPath.weight, prod_walk]
  apply congrArg (fun z : ℂ => ((statePrefactor v J : ℝ) : ℂ) * z)
  apply prod_congr rfl
  intro j _
  rw [pos_path s l j.isLt.le, pos_path s l j.isLt]
  have hop : (path l.length s l).op j =
      SlotOp.ofSrc (fun i => ((entry l j.val).2 i).1) (state s l j.val).2
        (fun i => ((entry l j.val).2 i).2) := by
    unfold PhysicalPath.op
    rw [labels_path hupdate hl rfl j.val j.isLt.le]
    rfl
  rw [hop]
  rfl

abbrev WalkIndex (K J : ℕ) :=
  Σ _ : PhysicalState K J, Σ _ : PhysicalState K J, List (Entry K J)

open scoped Classical in
def closedWalks (states : Finset (PhysicalState K J))
    (choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J))
    (n : ℕ) : Finset (WalkIndex K J) :=
  states.sigma fun s => (states.filter fun t => t.1 = s.1).sigma fun t =>
    Slots.walks states choices n s t

def indexedPath (n : ℕ) (x : WalkIndex K J) : PhysicalPath n K (J + 1) :=
  path n x.1 x.2.2

private theorem mem_closedWalks {x : WalkIndex K J} (hx : x ∈ closedWalks states choices n) :
    x.1 ∈ states ∧ x.2.1 ∈ states ∧ x.2.1.1 = x.1.1 ∧
      x.2.2.length = n ∧ Slots.legal states choices x.1 x.2.1 x.2.2 := by
  classical
  obtain ⟨hs, ht, hl⟩ := (show x.1 ∈ states ∧
    x.2.1 ∈ (states.filter fun t : PhysicalState K J => t.1 = x.1.1) ∧
    x.2.2 ∈ Slots.walks states choices n x.1 x.2.1 by simpa only [closedWalks, mem_sigma] using hx)
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  exact ⟨hs, ht, hp, (Slots.mem_walks states choices n _ _ _).mp hl⟩

private theorem indexedPath_inj (hupdate : RespectsLists choices) :
    Set.InjOn (indexedPath (K := K) (J := J) n) (closedWalks states choices n) := by
  rintro ⟨s, t, l⟩ hx ⟨s', t', l'⟩ hy hq
  obtain ⟨_, _, _, hlen, hlegal⟩ := mem_closedWalks hx
  obtain ⟨_, _, _, hlen', hlegal'⟩ := mem_closedWalks hy
  change l.length = n at hlen
  change l'.length = n at hlen'
  have hs : s = s' := Prod.ext (congrArg PhysicalPath.start hq)
    (congrArg (fun q => q.data.initial) hq)
  subst s'
  have hl : l = l' := by
    refine List.ext_getElem (hlen.trans hlen'.symm) (fun j hj hj' => ?_)
    have hjn : j < n := by omega
    have he : entry l j = entry l' j := by
      apply Prod.ext
      · apply Prod.ext
        · exact congrArg (fun q => q.data.cols ⟨j, hjn⟩) hq
        · have he := congrArg (fun q => q.labels (j + 1)) hq
          change (path n s l).labels (j + 1) = (path n s l').labels (j + 1) at he
          rw [labels_path hupdate hlegal hlen _ hjn, labels_path hupdate hlegal' hlen' _ hjn] at he
          exact he
      · exact congrArg (fun q => q.data.changes ⟨j, hjn⟩) hq
    simpa only [entry, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] using he
  subst l'
  have ht : t = t' := (last hlegal).symm.trans (last hlegal')
  subst t'
  rfl

open scoped Classical in
def paths (states : Finset (PhysicalState K J))
    (choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J))
    (n : ℕ) : Finset (PhysicalPath n K (J + 1)) :=
  (closedWalks states choices n).image (indexedPath n)

theorem path_closed {q : PhysicalPath n K (J + 1)} (hq : q ∈ paths states choices n) :
    q.Closed := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  obtain ⟨_, _, he, hlen, hl⟩ := mem_closedWalks hx
  change (path n x.1 x.2.2).pos n = x.1.1
  rw [pos_path _ _ le_rfl, ← hlen, last hl]
  exact he



theorem sum_matrix (hupdate : RespectsLists choices)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) (n : ℕ) :
    ∑ p ∈ states.image Prod.fst,
      D7.wpair states (fun _ => statePrefactor v J) (D7.positionIndicator Prod.fst p)
        ((D7.applyKernel states (Slots.matrix choices (edgeValue v d α ξ)))^[n]
          (D7.positionIndicator Prod.fst p)) =
      ∑ q ∈ paths states choices n, q.weight v d α ξ := by
  classical
  calc
    _ = ∑ p ∈ states.image Prod.fst, ∑ s ∈ states with s.1 = p,
        ∑ t ∈ states with t.1 = s.1, ∑ l ∈ Slots.walks states choices n s t,
          ((statePrefactor v J : ℝ) : ℂ) * Slots.pathProd (edgeValue v d α ξ) s l := by
      simp only [Slots.position_paths]
      refine sum_congr rfl fun p _ => sum_congr rfl fun s hs => ?_
      rw [(mem_filter.mp hs).2]
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem Prod.fst hs)]
      rw [paths, sum_image (indexedPath_inj hupdate)]
      simp only [closedWalks, sum_sigma]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl fun l hl => ?_
      have hlegal := (Slots.mem_walks states choices n s t l).mp hl
      exact (weight_path hupdate hlegal.2 hlegal.1 v d α ξ).symm

end PhysicalWalk

end SmoothPred.D5

namespace SmoothPred.D5.PhysicalWalk

variable {K J P n : ℕ}
variable {states : Finset (PhysicalState K J)}
variable {choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J)}

private theorem state_mem {s t : PhysicalState K J} {l : List (Entry K J)}
    (hs : s ∈ states) (hl : Slots.legal states choices s t l) {j : ℕ}
    (hj : j ≤ l.length) : state s l j ∈ states := by
  cases j with
  | zero => exact hs
  | succ j => exact (step hl hj).1

structure StateBounds (U : ℝ) (P : ℕ) (s : PhysicalState K J) : Prop where
  horizontal : U ≤ (s.1.1 : ℝ) ∧ (s.1.1 : ℝ) ≤ 16 * U
  primitive : IsCoprime s.1.1 s.1.2
  label : ∀ i m, 0 < s.2 i m ∧ s.2 i m ≤ P

structure StepBounds (H : ℝ) (P : ℕ) (s t : PhysicalState K J) (k : PhysicalChoice K J) :
    Prop where
  det : |(crossV s.1 t.1 : ℝ)| ≤ H
  label : ∀ i, 0 < (k i).2 ∧ (k i).2 ≤ P

theorem hasRoot_path {U : ℝ} (hu : 0 < U) (hS : ∀ s ∈ states, StateBounds U P s)
    {q : PhysicalPath n K (J + 1)} (hq : q ∈ paths states choices n) : q.HasRoot := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  have hb := hS x.1 (mem_closedWalks hx).1
  exact ⟨by exact_mod_cast hu.trans_le hb.horizontal.1, hb.primitive⟩

theorem bounded_path {U H : ℝ} (hu : 0 < U) (hH : 0 ≤ H)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hC : ∀ s t k, k ∈ choices s t → StepBounds H P s t k)
    {q : PhysicalPath n K (J + 1)} (hq : q ∈ paths states choices n) (h : q.HasRoot) :
    (q.rooted (q.complement h)).Bounded (coordRadius n H) P := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  obtain ⟨hs, _, _, hlen, hl⟩ := mem_closedWalks hx
  change ((path n x.1 x.2.2).rooted ((path n x.1 x.2.2).complement h)).Bounded _ _
  apply PhysicalPath.bounded_rooted (path n x.1 x.2.2) h hu hH
  · intro j hj
    have hw := (hS _ (state_mem hs hl (hlen.symm ▸ hj))).horizontal
    simpa only [pos_path x.1 x.2.2 hj] using hw
  · intro j hj
    have he := (hC _ _ _ (step hl (hlen.symm ▸ hj)).2).det
    simpa only [pos_path x.1 x.2.2 hj.le, pos_path x.1 x.2.2 (Nat.succ_le_of_lt hj)] using he
  · exact (hS _ hs).label
  · intro j i
    exact (hC _ _ _ (step hl (show j.val < x.2.2.length by omega)).2).label i




theorem sum_rooted_matrix {U H : ℝ} (hu : 0 < U) (hH : 0 ≤ H)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hC : ∀ s t k, k ∈ choices s t → StepBounds H P s t k)
    (hupdate : RespectsLists choices)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) (n : ℕ) :
    ∃ T : Finset (PhysicalPath.Index n (coordRadius n H) K (J + 1) P),
      (∀ x ∈ T,
        canonical (PhysicalPath.startOf x.2.1 x.2.2) (PhysicalPath.complementOf x.2.1 x.2.2) ∧
          vertex x.1 n = (1, 0)) ∧
      (∑ p ∈ states.image Prod.fst,
        D7.wpair states (fun _ => statePrefactor v J) (D7.positionIndicator Prod.fst p)
          ((D7.applyKernel states (Slots.matrix choices (edgeValue v d α ξ)))^[n]
            (D7.positionIndicator Prod.fst p))) =
        ∑ c ∈ PhysicalPath.codes T, (PhysicalPath.rootBox T c).physical c v d α ξ := by
  let Q := paths states choices n
  have hq (q : PhysicalPath n K (J + 1)) (h : q ∈ Q) : q.HasRoot :=
    hasRoot_path hu hS h
  have hb (q : PhysicalPath n K (J + 1)) (h : q ∈ Q) :
      (q.rooted (q.complement (hq q h))).Bounded (coordRadius n H) P :=
    bounded_path hu hH hS hC h (hq q h)
  refine ⟨PhysicalPath.indices Q hq hb, ?_, ?_⟩
  · intro x hx
    obtain ⟨hc, hpath⟩ := (PhysicalPath.mem_indices Q hq hb x).mp hx
    exact ⟨hc, (PhysicalPath.closed_fromIndex x hc).mp (path_closed hpath)⟩
  · rw [sum_matrix hupdate]
    exact PhysicalPath.sum_physical Q hq hb v d α ξ

end SmoothPred.D5.PhysicalWalk

namespace SmoothPred.D5.PhysicalWalk

variable {K J : ℕ}

private def op (s : PhysicalState K J) (k : PhysicalChoice K J) : SlotOp (Fin K) J ℕ :=
  SlotOp.ofSrc (fun i => (k i).1) s.2 (fun i => (k i).2)

private theorem op_src (s : PhysicalState K J) (k : PhysicalChoice K J) :
    (op s k).src = s.2 := by
  funext i
  exact Fin.insertNth_self_removeNth (k i).1 (s.2 i)

def Allowed (B : Fin K → Set ℕ) (labelBox sharedBox : ℕ → Prop)
    (s t : PhysicalState K J) (k : PhysicalChoice K J) : Prop :=
  let a := op s k
  a.Valid B ∧ a.dst = t.2 ∧ labelBox a.oldProd ∧ labelBox a.newProd ∧ sharedBox a.sharedProd ∧
    crossV s.1 t.1 = (a.srcProd : ℤ) - (a.dstProd : ℤ)

private def decodedChoice {P : ℕ} (c : Fin K → Fin (J + 1) × Fin P) : PhysicalChoice K J :=
  fun i => ((c i).1, (c i).2.val + 1)

open scoped Classical in
def admissibleChoices (P : ℕ) (B : Fin K → Set ℕ) (labelBox sharedBox : ℕ → Prop)
    (s t : PhysicalState K J) : Finset (PhysicalChoice K J) :=
  (Finset.univ.image (decodedChoice (P := P))).filter (Allowed B labelBox sharedBox s t)

theorem mem_admissibleChoices {P : ℕ} {B : Fin K → Set ℕ} {labelBox sharedBox : ℕ → Prop}
    {s t : PhysicalState K J} {k : PhysicalChoice K J} :
    k ∈ admissibleChoices P B labelBox sharedBox s t ↔
      (∀ i, 0 < (k i).2 ∧ (k i).2 ≤ P) ∧ Allowed B labelBox sharedBox s t k := by
  classical
  rw [admissibleChoices, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨c, _, rfl⟩, h⟩
    exact ⟨fun i => ⟨Nat.succ_pos _, (c i).2.isLt⟩, h⟩
  · rintro ⟨hb, hk⟩
    let c : Fin K → Fin (J + 1) × Fin P := fun i => ((k i).1, encodeLabel (k i).2 (hb i))
    refine ⟨⟨c, mem_univ _, ?_⟩, hk⟩
    funext i
    refine Prod.ext ?_ ?_
    · rfl
    · change ((k i).2 - 1) + 1 = (k i).2
      have := (hb i).1
      omega

theorem admissibleChoices_respectsLists (P : ℕ) (B : Fin K → Set ℕ) (labelBox sharedBox : ℕ → Prop) :
    RespectsLists (admissibleChoices (J := J) P B labelBox sharedBox) := by
  intro s t k hk i
  have hd := (mem_admissibleChoices.mp hk).2.2.1
  have he := congrFun hd i
  change (op s k).dst i = t.2 i at he
  rw [SlotOp.dst_eq_update, op_src] at he
  exact he.symm

end SmoothPred.D5.PhysicalWalk

namespace SmoothPred.D5.PhysicalWalk

variable {K J n W P : ℕ}
variable {states : Finset (PhysicalState K J)}
variable {choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J)}

private theorem legal_of_steps (s : PhysicalState K J) (l : List (Entry K J))
    (h : ∀ j < l.length, state s l (j + 1) ∈ states ∧
      (entry l j).2 ∈ choices (state s l j) (state s l (j + 1))) :
    Slots.legal states choices s (state s l l.length) l := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    have h0 := h 0 (by simp)
    rw [List.length_cons, state_cons, Slots.legal]
    refine ⟨h0.1, h0.2, ih u ?_⟩
    intro j hj
    simpa only [state_cons, entry, List.getD_cons_succ] using h (j + 1) (by simpa using hj)

def stateAt (q : PhysicalPath n K (J + 1)) (j : ℕ) : PhysicalState K J :=
  (q.pos j, q.labels j)

theorem mem_paths_iff (hupdate : RespectsLists choices) (q : PhysicalPath n K (J + 1)) :
    q ∈ paths states choices n ↔ q.Closed ∧ (∀ j ≤ n, stateAt q j ∈ states) ∧
      (∀ j : Fin n, q.data.changes j ∈ choices (stateAt q j.val) (stateAt q (j.val + 1))) := by
  classical
  constructor
  · intro hq
    refine ⟨path_closed hq, ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨hs, _, _, hlen, hl⟩ := mem_closedWalks hx
    have he (j : ℕ) (hj : j ≤ n) : stateAt (indexedPath n x) j = state x.1 x.2.2 j :=
      Prod.ext (pos_path _ _ hj) (labels_path hupdate hl hlen j hj)
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [he j hj]
      exact state_mem hs hl (by omega)
    · intro j
      rw [he j.val j.isLt.le, he (j.val + 1) j.isLt]
      exact (step hl (show j.val < x.2.2.length by omega)).2
  · rintro ⟨hc, hS, hC⟩
    let s := stateAt q 0
    let l := List.ofFn fun j : Fin n => (stateAt q (j.val + 1), q.data.changes j)
    have hlen : l.length = n := List.length_ofFn
    have hentry (j : ℕ) (hj : j < n) :
        entry l j = (stateAt q (j + 1), q.data.changes ⟨j, hj⟩) := by
      rw [entry, List.getD_eq_getElem _ _ (show j < l.length by omega)]
      simp only [l, List.getElem_ofFn]
    have hstate (j : ℕ) (hj : j ≤ n) : state s l j = stateAt q j := by
      cases j with
      | zero => rfl
      | succ j => exact congrArg Prod.fst (hentry j hj)
    have hl := legal_of_steps (states := states) (choices := choices) s l (by
      intro j hj
      have hj' : j < n := by omega
      rw [hstate (j + 1) hj', hstate j hj'.le, hentry j hj']
      exact ⟨hS _ hj', hC ⟨j, hj'⟩⟩)
    have hlast : state s l l.length = stateAt q n := by
      rw [hlen, hstate n le_rfl]
    rw [hlast] at hl
    let x : WalkIndex K J := ⟨s, stateAt q n, l⟩
    have hx : x ∈ closedWalks states choices n := by
      refine mem_sigma.mpr ⟨hS 0 (Nat.zero_le n), mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨hS n le_rfl, hc⟩
      · exact (Slots.mem_walks states choices n _ _ _).mpr ⟨hlen, hl⟩
    refine mem_image.mpr ⟨x, hx, ?_⟩
    change PhysicalPath.mk q.start _ = q
    have hp : (path n s l).data = q.data := by
      have hcols : (fun j : Fin n => (entry l j.val).1.1) = q.data.cols := by
        funext j
        rw [hentry _ j.isLt]
        simp only [stateAt, PhysicalPath.pos, dif_pos j.isLt, Fin.eta]
      have hchanges : (fun j : Fin n => (entry l j.val).2) = q.data.changes := by
        funext j
        exact congrArg Prod.snd (hentry _ j.isLt)
      change Record.mk _ q.data.initial _ = q.data
      simp only [hcols, hchanges] <;> rfl
    exact congrArg (PhysicalPath.mk q.start) hp



theorem mem_walkRootBox (hupdate : RespectsLists choices)
    (h : ∀ q ∈ paths states choices n, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths states choices n), (q.rooted (q.complement (h q hq))).Bounded W P)
    (c : Code n W K (J + 1) P) (a b : Point) :
    b ∈ (PhysicalPath.rootBox (PhysicalPath.indices (paths states choices n) h hb) c).R a ↔
      canonical (PhysicalPath.startOf a b) (PhysicalPath.complementOf a b) ∧
        vertex c n = (1, 0) ∧
        (∀ j ≤ n, stateAt (PhysicalPath.fromIndex (c, a, b)) j ∈ states) ∧
        (∀ j : Fin n, (PhysicalPath.fromIndex (c, a, b)).data.changes j ∈
          choices (stateAt (PhysicalPath.fromIndex (c, a, b)) j.val)
            (stateAt (PhysicalPath.fromIndex (c, a, b)) (j.val + 1))) := by
  rw [PhysicalPath.mem_rootBox, mem_paths_iff hupdate]
  refine and_congr_right fun hc => ?_
  rw [PhysicalPath.closed_fromIndex _ hc]

end SmoothPred.D5.PhysicalWalk

namespace SmoothPred.D5.PhysicalWalk

variable {K J n W P : ℕ}



theorem coded_gates
    {states : Finset (PhysicalState K J)} (B : Fin K → Set ℕ)
    (labelBox sharedBox : ℕ → Prop)
    (h : ∀ q ∈ paths states (admissibleChoices P B labelBox sharedBox) n, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths states (admissibleChoices P B labelBox sharedBox) n),
      (q.rooted (q.complement (h q hq))).Bounded W P)
    (c : Code n W K (J + 1) P)
    (hc : c ∈ PhysicalPath.codes
      (PhysicalPath.indices (paths states (admissibleChoices P B labelBox sharedBox) n) h hb))
    (j : Fin n) :
    (codeOp c j).Valid B ∧ labelBox (codeOp c j).oldProd ∧ labelBox (codeOp c j).newProd ∧
      sharedBox (codeOp c j).sharedProd := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  have hp := ((PhysicalPath.mem_indices _ h hb x).mp hx).2
  have hs := ((mem_paths_iff
    (admissibleChoices_respectsLists (J := J) P B labelBox sharedBox) _).mp hp).2.2 j
  have ha := (mem_admissibleChoices.mp hs).2
  have he : op (stateAt (PhysicalPath.fromIndex x) j.val)
      ((PhysicalPath.fromIndex x).data.changes j) = codeOp x.1 j := by
    change SlotOp.ofSrc (fun i => ((PhysicalPath.fromIndex x).data.changes j i).1)
      ((PhysicalPath.fromIndex x).labels j.val)
      (fun i => ((PhysicalPath.fromIndex x).data.changes j i).2) = codeOp x.1 j
    rw [PhysicalPath.labels_fromIndex] <;> rfl
  change (op _ _).Valid B ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at ha
  rw [he] at ha
  exact ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1⟩

end SmoothPred.D5.PhysicalWalk

namespace SmoothPred.D5.PhysicalWalk

variable {K J n W P : ℕ}

def shearPoint (k : ℤ) (p : Point) : Point := (p.1, p.2 + k * p.1)

def shearState (k : ℤ) (s : PhysicalState K J) : PhysicalState K J :=
  (shearPoint k s.1, s.2)

theorem crossV_shear (k : ℤ) (p q : Point) :
    crossV (shearPoint k p) (shearPoint k q) = crossV p q := by
  simp only [crossV, shearPoint]
  ring



theorem canonical_shear {p s : Point} (h : canonical p s) (k : ℤ) :
    canonical (shearPoint k p) (shearPoint k s) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  change crossV (shearPoint k p) (shearPoint k s) = 1
  rw [crossV_shear]
  exact h.1

theorem admissibleChoices_shear (P : ℕ) (B : Fin K → Set ℕ) (labelBox sharedBox : ℕ → Prop)
    (k : ℤ) (s t : PhysicalState K J) :
    admissibleChoices P B labelBox sharedBox (shearState k s) (shearState k t) =
      admissibleChoices P B labelBox sharedBox s t := by
  ext f
  simp only [mem_admissibleChoices, Allowed, op, shearState, crossV_shear]

private theorem unitRow_columns (a t : Point) :
    unitRow (PhysicalPath.startOf a t) (PhysicalPath.complementOf a t) ↔ unitRow a t := by
  change a.1 * t.2 - t.1 * a.2 = 1 ↔ a.1 * t.2 - a.2 * t.1 = 1
  rw [mul_comm t.1 a.2]

private theorem stateAt_shear (c : Code n W K (J + 1) P) (a t : Point)
    (k : ℤ) {j : ℕ} (hj : j ≤ n) :
    stateAt (PhysicalPath.fromIndex (c, a, slide a t k)) j =
      shearState k (stateAt (PhysicalPath.fromIndex (c, a, t)) j) := by
  apply Prod.ext
  · change (PhysicalPath.fromIndex (c, a, slide a t k)).pos j =
      shearPoint k ((PhysicalPath.fromIndex (c, a, t)).pos j)
    rw [PhysicalPath.pos_fromIndex _ hj, PhysicalPath.pos_fromIndex _ hj]
    apply Prod.ext
    · rfl
    · simp only [place, PhysicalPath.startOf, PhysicalPath.complementOf, shearPoint, slide]
      ring
  · change (PhysicalPath.fromIndex (c, a, slide a t k)).labels j =
      (PhysicalPath.fromIndex (c, a, t)).labels j
    simp only [PhysicalPath.labels_fromIndex]

private theorem stateAt_firstRow (c : Code n W K (J + 1) P) (a t : Point) {j : ℕ} (hj : j ≤ n) :
    ((stateAt (PhysicalPath.fromIndex (c, a, t)) j).1.1 : ℝ) = dotV a (vertex c j) := by
  change (((PhysicalPath.fromIndex (c, a, t)).pos j).1 : ℝ) = _
  rw [PhysicalPath.pos_fromIndex _ hj]
  simp only [place, dotV, PhysicalPath.startOf, PhysicalPath.complementOf, Int.cast_add, Int.cast_mul]

private theorem stateAt_secondRow (c : Code n W K (J + 1) P) (a t : Point) {j : ℕ} (hj : j ≤ n) :
    ((stateAt (PhysicalPath.fromIndex (c, a, t)) j).1.2 : ℝ) = dotV t (vertex c j) := by
  change (((PhysicalPath.fromIndex (c, a, t)).pos j).2 : ℝ) = _
  rw [PhysicalPath.pos_fromIndex _ hj]
  simp only [place, dotV, PhysicalPath.startOf, PhysicalPath.complementOf, Int.cast_add, Int.cast_mul]

private theorem vertical_iff_vertices (c : Code n W K (J + 1) P) (t : Point) (V : ℝ) :
    vertical (codedVertices c) V t ↔
      ∀ j ≤ n, V ≤ dotV t (vertex c j) ∧ dotV t (vertex c j) ≤ 2 * V := by
  constructor
  · intro hv j hj
    exact hv.2.2 _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))
  · intro hv
    have hroot : V ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * V := by
      simpa [vertex, dotV] using hv 0 (Nat.zero_le n)
    refine ⟨hroot.1, hroot.2, ?_⟩
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact hv j (Nat.le_of_lt_succ (mem_range.mp hj))




theorem rootBox_valid {states : Finset (PhysicalState K J)}
    (B : Fin K → Set ℕ) (labelBox sharedBox : ℕ → Prop) {U V : ℝ}
    (hU : 0 ≤ U) (hS : ∀ s ∈ states, StateBounds U P s)
    (keep : PhysicalState K J → Prop)
    (hkeep : ∀ (k : ℤ) s, keep (shearState k s) ↔ keep s)
    (hrect : ∀ s, s ∈ states ↔ keep s ∧ V ≤ (s.1.2 : ℝ) ∧ (s.1.2 : ℝ) ≤ 2 * V)
    (h : ∀ q ∈ paths states (admissibleChoices P B labelBox sharedBox) n, q.HasRoot)
    (hb : ∀ q (hq : q ∈ paths states (admissibleChoices P B labelBox sharedBox) n),
      (q.rooted (q.complement (h q hq))).Bounded W P)
    (c : Code n W K (J + 1) P)
    (hne : ∃ p, pathSlope (range n) (codedEdges c) p ≠ 0) :
    (PhysicalPath.rootBox
      (PhysicalPath.indices (paths states (admissibleChoices P B labelBox sharedBox) n) h hb)
      c).Valid c U V := by
  classical
  let choices := admissibleChoices (J := J) P B labelBox sharedBox
  let T := PhysicalPath.indices (paths states choices n) h hb
  let box := PhysicalPath.rootBox T c
  change box.Valid c U V
  have rootData (a t : Point) :
      t ∈ box.R a ↔
        canonical (PhysicalPath.startOf a t) (PhysicalPath.complementOf a t) ∧ vertex c n = (1, 0) ∧
        (∀ j ≤ n, stateAt (PhysicalPath.fromIndex (c, a, t)) j ∈ states) ∧
        (∀ j : Fin n, (PhysicalPath.fromIndex (c, a, t)).data.changes j ∈
          choices (stateAt (PhysicalPath.fromIndex (c, a, t)) j.val)
            (stateAt (PhysicalPath.fromIndex (c, a, t)) (j.val + 1))) :=
    mem_walkRootBox (admissibleChoices_respectsLists (J := J) P B labelBox sharedBox) h hb c a t
  have seed {a : Point} (ha : a ∈ box.S) : ∃ t, t ∈ box.R a := by
    change a ∈ PhysicalPath.firstRows T c at ha
    rw [PhysicalPath.firstRows, mem_image] at ha
    obtain ⟨⟨c', a', t⟩, ht, he⟩ := ha
    obtain ⟨ht, hc⟩ := mem_filter.mp ht
    change c' = c at hc
    change a' = a at he
    subst c'
    subst a'
    exact ⟨t, (PhysicalPath.mem_secondRows T c a t).mpr ht⟩
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, ht⟩ := seed ha
    obtain ⟨hc, _, hs, _⟩ := (rootData a t).mp ht
    have hh := (hS _ (hs 0 (Nat.zero_le n))).horizontal
    exact ⟨hh.1, hh.2, hc.2.1, hc.2.2⟩
  · intro a ha z hz
    obtain ⟨t, ht⟩ := seed ha
    obtain ⟨_, _, hs, _⟩ := (rootData a t).mp ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← stateAt_firstRow c a t hj']
    exact hU.trans (hS _ (hs j hj')).horizontal.1
  · intro a ha t
    constructor
    · intro ht
      obtain ⟨hc, _, hs, _⟩ := (rootData a t).mp ht
      refine ⟨(unitRow_columns a t).mp hc.1, (vertical_iff_vertices c t V).mpr ?_⟩
      intro j hj
      rw [← stateAt_secondRow c a t hj]
      exact ((hrect _).mp (hs j hj)).2
    · rintro ⟨ht, hv⟩
      obtain ⟨t₀, ht₀⟩ := seed ha
      obtain ⟨hc, hclose, hs, he⟩ := (rootData a t₀).mp ht₀
      have hcanonical : canonical (PhysicalPath.startOf a t) (PhysicalPath.complementOf a t) :=
        ⟨(unitRow_columns a t).mpr ht, hc.2.1, hc.2.2⟩
      obtain ⟨k, rfl⟩ := (slide_iff ((unitRow_columns a t₀).mp hc.1)).mp ht
      refine (rootData a (slide a t₀ k)).mpr ⟨hcanonical, hclose, ?_, ?_⟩
      · intro j hj
        apply (hrect _).mpr
        refine ⟨?_, ?_⟩
        · rw [stateAt_shear c a t₀ k hj]
          exact (hkeep k _).mpr ((hrect _).mp (hs j hj)).1
        · rw [stateAt_secondRow c a (slide a t₀ k) hj]
          exact (vertical_iff_vertices _ _ _).mp hv j hj
      · intro j
        have hchange : (PhysicalPath.fromIndex (c, a, slide a t₀ k)).data.changes j =
            (PhysicalPath.fromIndex (c, a, t₀)).data.changes j := rfl
        rw [hchange, stateAt_shear c a t₀ k j.isLt.le, stateAt_shear c a t₀ k j.isLt]
        change _ ∈ admissibleChoices P B labelBox sharedBox (shearState k _) (shearState k _)
        rw [admissibleChoices_shear]
        exact he j
  · intro a _
    simp [box, PhysicalPath.rootBox]

end SmoothPred.D5.PhysicalWalk
end

end
