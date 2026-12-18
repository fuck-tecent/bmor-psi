import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalPhaseBOutput

/- Structural row wiring adapted from the Apache-2.0 baseline at 359608e23.
   The numerical interface below uses exact finite-field compression. -/
noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Grammar Diagonal.Recut
namespace CharPTensorPrice.FpRecut
variable {p : ℕ} [Fact p.Prime] {s : Scale}

structure Stage (p : ℕ) [Fact p.Prime] (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : FpCompression p s recutIndex 10000 S

namespace Stage

theorem obtain_stage (h : FpHasCompression p) :
    ∃ T, ∀ s : Scale, T ≤ s.T → ∀ A : Starter s, Nonempty (Stage p A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩

variable {A : Starter s} (E : Stage p A)
abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.gate
abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)
def cost (q : A.Profile) (v : Jobs.Choices E.State q) :=
  ∑ j : q, (E.kit j.val.index).cost (v j).rows
def Accept (q : A.Profile) (v : Jobs.Choices E.State q) :=
  E.gate.Accept 0 (E.cost q v)
theorem bounds {x : s.Input} {q : A.Profile} (h : A.Allowed x q)
    {v : Jobs.Choices E.State q} (hv : E.Accept q v) :
    ∑ j : q, (v j).rows.card ≤ volume s * s.B 1 :=
  E.C.bounds _ (A.sum_terminals h) _ v hv
theorem slope_bound (d : E.C.D) : |E.gate.slope d| ≤ 1 := by
  simp [gate, E.C.slope_zero]
end Stage

namespace Stage

variable {A : Starter s} (E : Stage p A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]

def Anchor (t : E.Tile) := E.position t = some (first s)

/- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl

theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this

private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl

theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)

/- ## Reading fields off terminal records -/

variable {n : Index s}

private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _

/- Sum restricted to one position, e.g. to anchors. -/
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => ite_eq_right fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)

/- Read sums of anchor quantities, e.g., number of slots, hot exponent,
or net charge at any coordinate. -/
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all

/- ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit.
Subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits. -/

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def vote (z a : Bool) : ℤ := if z = a then 1 else 0

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    simp only [Jobs.total_apply, Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp

/- ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl

theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp

theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal

theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]

/- ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total_apply,
    Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]

theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩

/- Decoding from the decorated rows.

1. Read the worker's records and use root count and socket balance to get a kit execution.
2. Each terminal is present once, so read a unique packet per slot.
3. The exposed bits agree with the packet encoding by the token inequalities. -/
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩

end Stage

private abbrev gradeIndexPhaseBOutput0 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput1 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput2 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput3 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput4 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput5 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput6 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput7 : ℕ :=
    10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput8 : ℕ :=
    20000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput9 : ℕ :=
    30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput10 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput11 : ℕ :=
    200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput12 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput13 : ℕ :=
    1000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput14 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput15 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput16 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput17 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput18 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput19 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev gradeIndexPhaseBOutput20 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput21 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Jobs.total_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [Jobs.total_apply, Multiset.sum_tab, Finset.mul_sum, Finset.sum_add_distrib]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage p A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p' : A.Profile) (v' : Jobs.Choices E.State p')

theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p' v') = A.net p' c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v' j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p' v') = (Capsule.volume p' : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v' j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p' v') = E.cost p' v' := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v' j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p' v') =
      E.cost p' v' d + a * A.temperature p' := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/- ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/- The output rows are the decorated kit records.

The charges preserve the original public coordinates, grammar acceptance,
the volume bound, key uniqueness with threshold one, and per-worker checks
with threshold zero. Exterior offsets implement the constant bounds.

The public charges retain both exponent checks. The numerical exponent is zero. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp _ := 0
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

set_option maxRecDepth 10000 in
theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact (@Nat.le_trans (volume s * s.B 1) (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseBOutput19 0 1)) (s.N * s.B
      (peak - gap / 10)) (@BoundCore.R_mul s true (volume s) (s.B 1) (@BoundCore.G.mk 1 gradeIndexPhaseBOutput18 0 1)
      (@BoundCore.G.mk 0 1 0 1) (@BoundCore.R_mul s true s.N (s.B recutIndex) (@BoundCore.G.mk 1 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput18 0 1) (@BoundCore.R_of_eq true s.N (@BoundCore.v s (@BoundCore.G.mk 1 0 0 1))
      (@BoundCore.v_N s)) (@BoundCore.R_of_eq true (s.B recutIndex) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput18 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput18)))
      (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1))) (@Nat.le_trans
      (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseBOutput19 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseBOutput20 0 1)) (s.N * s.B (peak - gap / 10)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseBOutput19 0 1)) (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseBOutput20 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 1 gradeIndexPhaseBOutput19 0 1)
      (@BoundCore.G.mk 1 gradeIndexPhaseBOutput20 0 1) rfl)) (@BoundCore.R_mul s false s.N (s.B (peak - gap / 10))
      (@BoundCore.G.mk 1 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput20 0 1) (@BoundCore.R_of_eq false s.N (@BoundCore.v s
      (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s)) (@BoundCore.R_of_eq false (s.B (peak - gap / 10)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput20 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput20)))))

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [Jobs.total_apply, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl

private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, Jobs.total_apply, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v', E.emit j v' = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

/- ### Validity of an aggregate -/

theorem worker_checks (hd : Jobs.Distinct A.worker p') (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p' v') ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p', A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]

private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, Jobs.total_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all

theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p' v') ≤ 1) ↔
      Jobs.Distinct Capsule.key p' := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p' v') + E.offset d ≤ 0) ↔
      Capsule.volume p' ≤ quota s ∧ E.Accept p' v' := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  simp [Accept, CostGate.Accept, E.C.slope_zero]

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p') :
    E.ChargesOK x (E.aggregate p' v') ↔ A.Allowed x p' ∧ E.Accept p' v' := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p' v').card = ∑ j : p', (v' j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem exp_zero : ExpZero E.output := fun _ => rfl

theorem exponent_zero (m : Multiset E.Row) : E.output.exponent m = 0 := by
  simp [Soup.exponent, output]

theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p') :
    E.output.Valid x (E.aggregate p' v') ↔ A.Allowed x p' ∧ E.Accept p' v' := by
  refine ⟨fun hv => (E.aggregate_charges p' v' x hd).mp hv.charges, fun h => ?_⟩
  refine ⟨(E.aggregate_size p' v').trans_le (E.bounds h.1 h.2), ?_, ?_,
    (E.aggregate_charges p' v' x hd).mpr h⟩
  · rw [E.exponent_zero]; omega
  · rw [E.exponent_zero]

theorem aggregate_weights :
    E.output.weights (E.aggregate p' v') =
      ∏ j : p', (E.kit j.val.index).weight (v' j).rows := by
  rw [aggregate, Jobs.aggregate, Starter.weights_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

end Stage

namespace Stage
variable {p : ℕ} [Fact p.Prime] {s : Scale} {A : Starter s} (E : Stage p A)

/-- The old pin-zero count is grouped before applying compression. -/
theorem input_count (hz : ExpZero A.toSoup) (x : s.Input) :
    (A.pinCounts x 0 : ZMod p) =
      ∑ᶠ q : {q // A.Allowed x q}, ∏ j : q.val, (A.factor j.val : ZMod p) := by
  have hexp (m : Multiset A.Row) : A.exponent m = 0 := by
    have hz' : ∀ r : A.Row, A.exp r = 0 := hz
    simp [Soup.exponent, hz']
  have hp : A.pinCounts x 0 = ∑ᶠ m : A.Config x, A.weights m.val := by
    simp [Soup.pinCounts, hexp]
  have ht := A.faithful.tally_prod A.weights (A.Valid x) (A.Allowed x)
    (fun _ => (1 : ℤ)) (fun j v => A.weights (A.emit j v))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x)
    (fun q v => by simp only [Jobs.aggregate, Starter.weights_sum, one_mul])
  rw [hp, ht]
  letI := Fintype.ofFinite A.Job
  letI (j : A.Job) := Fintype.ofFinite (A.State j)
  simp [Starter.factor, finsum_eq_sum_of_fintype]

/-- Exactness is used on the complete fiber, allowing modular cancellation. -/
theorem profile_count (x : s.Input) (q : A.Profile) (hq : A.Allowed x q) :
    (∏ j : q, (A.factor j.val : ZMod p)) =
      ∑ᶠ v : {v // E.Accept q v},
        ∏ j : q, ((E.kit j.val.index).weight (v.val j).rows : ZMod p) := by
  letI : DecidableEq q := fun _ _ => Classical.propDecidable _
  have he := E.C.exact_value (fun j : q => j.val.index) (A.sum_terminals hq)
    (fun j => A.bits j.val)
  simp only [E.spec] at he
  rw [he]
  unfold bundleMod
  rw [Starter.sum_mask]
  rfl

theorem output_count (x : s.Input) :
    (E.output.pinCounts x 0 : ZMod p) =
      ∑ᶠ q : {q // A.Allowed x q}, ∑ᶠ v : {v // E.Accept q.val v},
        ∏ j : q.val, ((E.kit j.val.index).weight (v.val j).rows : ZMod p) := by
  have ht := E.faithful.tally (fun m => (E.output.weights m : ZMod p))
    (E.output.Valid x) (A.Allowed x) E.Accept (E.localize x)
    (fun q h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun q hd v => E.aggregate_valid q v x hd)
  have hp : (E.output.pinCounts x 0 : ZMod p) =
      ∑ᶠ m : E.output.Config x, (E.output.weights m.val : ZMod p) := by
    letI : Finite (E.output.Config x) :=
      Multiset.finite_of_cardBound E.output.cap (fun _ h => h.size)
    letI := Fintype.ofFinite (E.output.Config x)
    simp [Soup.pinCounts, E.exponent_zero, finsum_eq_sum_of_fintype]
  rw [hp, ht]
  apply finsum_congr
  intro q
  apply finsum_congr
  intro v
  rw [E.aggregate_weights, Int.cast_prod]

theorem pinCounts_eq (hz : ExpZero A.toSoup) (x : s.Input) :
    (A.pinCounts x 0 : ZMod p) = (E.output.pinCounts x 0 : ZMod p) := by
  rw [input_count hz x, E.output_count x]
  exact finsum_congr fun q => E.profile_count x q.val q.property

/-- An actual old aggregate has zero hot summary. -/
theorem temperature_zero (hz : ExpZero A.toSoup) (q : A.Profile)
    (v : Jobs.Choices A.State q) : A.temperature q = 0 := by
  rw [← A.exponent_aggregate q v]
  have he : ∀ r : A.Row, A.exp r = 0 := hz
  simp [Soup.exponent, he]

/-- A profile with no old execution has zero total compressed contribution. -/
theorem empty_profile_zero (x : s.Input) (q : A.Profile) (hq : A.Allowed x q)
    (hn : ¬ Nonempty (Jobs.Choices A.State q)) :
    (∑ᶠ v : {v // E.Accept q v},
      ∏ j : q, ((E.kit j.val.index).weight (v.val j).rows : ZMod p)) = 0 := by
  rw [← E.profile_count x q hq]
  letI (j : A.Job) := Fintype.ofFinite (A.State j)
  have ht : (∏ j : q, (A.factor j.val : ZMod p)) =
      ∑ c : Jobs.Choices A.State q,
        ∏ j : q, (A.weights (A.emit j.val (c j)) : ZMod p) := by
    simp only [Starter.factor, finsum_eq_sum_of_fintype, Int.cast_sum]
    rw [Fintype.prod_sum]
  rw [ht]
  exact Finset.sum_eq_zero fun c _ => False.elim (hn ⟨c⟩)

end Stage

end CharPTensorPrice.FpRecut


