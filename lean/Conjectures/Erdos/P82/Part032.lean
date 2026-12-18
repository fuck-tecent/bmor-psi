import Conjectures.Erdos.P82.Part031

section SourceTagBoundTarget
namespace Bounty.Regular82.TagBound
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem near_even (x : ℝ) : ∃ D : ℤ, Even D ∧ |(D : ℝ) - x| ≤ 1 := by
  let a := ⌊(x + 1) / 2⌋
  refine ⟨a+a, Even.add_self a, ?_⟩
  rw [Int.cast_add, abs_le]
  unfold a
  constructor <;> linarith [Int.floor_le ((x+1)/2), Int.lt_floor_add_one ((x+1)/2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_full (I : Type) [Fintype I] (D : ℤ) (m : ℕ)
    (hl : (m : ℤ) ≤ D) (hu : D ≤ Fintype.card I + (m : ℤ)) :
    ∃ full : I → Bool, (∑ i, Control.iv (full i = true)) + m = D := by
  have h : (D - m).toNat ≤ (univ : Finset I).card := by rw [card_univ]; omega
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq h
  refine ⟨fun i => decide (i ∈ T), ?_⟩
  simp [Control.iv,ht]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem targets (I : Type) [Fintype I] (p : ℝ) (N H m : ℕ)
    (hl : m + (1 : ℝ) ≤ p * (Fintype.card I + N * (H : ℝ)))
    (hu : p * (Fintype.card I + N * (H : ℝ)) + 1 ≤ Fintype.card I + (m : ℝ)) :
    ∃ (D : ℤ) (full : I → Bool), Even D ∧
      |(D : ℝ) - p * (Fintype.card I + N * (H : ℝ))| ≤ 1 ∧
      (∑ i, Control.iv (full i = true)) + m = D := by
  obtain ⟨D,he,hd⟩ := near_even (p * (Fintype.card I + N * (H : ℝ)))
  have h := abs_le.mp hd
  have hlo : (m : ℝ) ≤ D := by linarith
  have hhi : (D : ℝ) ≤ Fintype.card I + (m : ℝ) := by linarith
  obtain ⟨full,hf⟩ := choose_full I D m (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  exact ⟨D,full,he,hd,hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def target {N : ℕ} (B : ℕ) (D : ℤ) (m : ℕ) (s : Fin N) :=
  if s.val < B then D else D - m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_even {D : ℤ} {m N : ℕ} (hD : Even D) (hm : Even m)
    (B : ℕ) (s : Fin N) : Even (target B D m s) := by
  have hm' : Even (m : ℤ) := by
    obtain ⟨k,hk⟩ := hm
    exact ⟨k, by rw [hk, Nat.cast_add]⟩
  unfold target
  split
  · exact hD
  · exact hD.sub hm'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_bound {p : ℝ} {D : ℤ} {k H N : ℕ} (B m : ℕ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hd : |(D : ℝ) - p * (k + N * (H : ℝ))| ≤ 1) (s : Fin N) :
    |((H * target B D m s : ℤ) : ℝ) -
      p*H * (k + H * (N-1 : ℝ))| ≤ H * (1+(m : ℝ)) + (H : ℝ)^2 := by
  have h₁ : |(target B D m s : ℝ) - p * (k + N * (H : ℝ))| ≤ 1 + m := by
    unfold target
    have hh := abs_le.mp hd
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) H)
  have h₃ : |p * (H : ℝ)^2| ≤ (H : ℝ)^2 := by
    rw [abs_of_nonneg (mul_nonneg hp.1 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hp.2
  rw [Int.cast_mul, Int.cast_natCast,
    show H * (target B D m s : ℝ) - p*H*(k + H*(N-1 : ℝ)) =
      H * ((target B D m s : ℝ) - p * (k + N * (H : ℝ))) + p * (H : ℝ)^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H)]
  exact add_le_add h₂ h₃
end
end Bounty.Regular82.TagBound
end SourceTagBoundTarget
section SourceScheduleReplay
namespace Bounty.Regular82.Schedule
open Finset Update
open scoped Classical
noncomputable section
variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype Z]
  {N B P : ℕ} (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
  (h : Function.Surjective owner) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def decode {H k : ℕ} (M : Fin N → U → Fin (H*k+1)) (s : Fin N) (b : U) : ℤ :=
  (M s b).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def replayPlan (B P : ℕ) (Z : Type) [Fintype Z] (target : Fin N → ℤ) (μ δ K : ℝ)
    (M : Fin N → U → Fin (Fintype.card Z * Fintype.card X + 1)) : Option (Plan N B P Z) :=
  let A := decode (H := Fintype.card Z) (k := Fintype.card X) M
  choosePlan B P Z (fun s => (∑ b, A s b) + ownerTotals G block owner h x full D m A s) target μ δ K
variable [∀ b, Nonempty {i // block i = b}]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def replayRow (H : ℕ) (μ a c : ℝ) (M : Fin N → U → Fin (H * Fintype.card X + 1))
    (v : Fin N → X → ℤ) (s : Fin N) : X → ℤ :=
  announced G block owner x full D m μ a c
    (ownerTotals G block owner h x full D m (decode (H := H) (k := Fintype.card X) M)) v s
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem replayRow_causal (H : ℕ) (μ a c : ℝ) (M : Fin N → U → Fin (H * Fintype.card X + 1))
    (v v' : Fin N → X → ℤ) (s : Fin N) (hv : ∀ j ≤ s, v j = v' j) :
    replayRow G block owner h x full D m H μ a c M v s =
    replayRow G block owner h x full D m H μ a c M v' s :=
  announced_causal G block owner x full D m μ a c _ v v' s hv
end
end Bounty.Regular82.Schedule
end SourceScheduleReplay
section SourceScheduleProfile
namespace Bounty.Regular82.Schedule
open Finset Update
open scoped Classical
noncomputable section
variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype Z]
  {N B P : ℕ} (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
  (h : Function.Surjective owner) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ)
variable [∀ b, Nonempty {i // block i = b}]
variable {T J : Type} [Fintype J] {color : T → Bool} {q E : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem profile (v : Fin N → X → ℤ) (target : Fin N → ℤ) (μ δ K e f g d : ℝ)
    (hd : ∀ i, |(need G x full D m i : ℝ) - N * μ| ≤ e)
    (hv : ∀ s b, |(message block owner v s b : ℝ) -
      (if owner s = b then 0 else Fintype.card {i // block i = b} * μ)| ≤ f)
    (hw : ∀ s, |(exterior block owner v s : ℝ) -
      ((Fintype.card X : ℝ) - Fintype.card {i // block i = owner s}) * μ| ≤ g)
    (ht : ∀ s, |((Fintype.card Z * target s : ℤ) : ℝ) -
      μ * (Fintype.card X + Fintype.card Z * (N-1 : ℝ))| ≤ d)
    (hD : Even D) (ht' : ∀ s, Even (target s))
    (hnum : ∀ b, d + g + ((Fintype.card {i // block i = b} * e + N * f) /
      Fintype.card {j // owner j = b} + 1) ≤ N)
    (hn : 3 ≤ N) (hwin : 73 ≤ δ * Fintype.card Z)
    (groups : B + 2 * P ≤ N) (pos : 0 < P) (margin : 3 ≤ δ)
    (lower : 2 * δ ≤ μ) (upper : μ + 2 * δ ≤ Fintype.card Z)
    (slack : K + Fintype.card Z ≤ δ * (↑(N - B) : ℝ))
    (small : ((Fintype.card Z : ℝ)^2 / 2) / P + 1 ≤ δ * Fintype.card Z)
    (hbulk : ∀ s : Fin N, s.val < B → target s = D)
    (htail : ∀ s : Fin N, B ≤ s.val → target s = D - m)
    (a c : ℝ) (tail : U → Finset ℕ)
    (hlate : ∀ b j, j ∈ tail b → B ≤ j)
    (ha : 2 * a + 4 ≤ 4 * δ)
    (hcnt : ∀ s i, 0 ≤ v s i ∧ v s i ≤ Fintype.card Z)
    (hs : ∀ b, (blockInput G block owner x full D m μ a c
      (ownerTotals G block owner h x full D m (message block owner v)) v b).Scheduled N (tail b))
    (W : Set V) (L : ℕ → (Fin N → Z → V) → Prop)
    (bank : Control.Bank T J color q m E) (emb : J × Control.Variant ↪ V)
    (hgraph : ∀ u v, G.Adj (emb u) (emb v) ↔ bank.graph.Adj u v)
    (hrange : ∀ u, emb u ∈ W)
    (hfull : (∑ i, Control.iv (full i = true)) + m = D)
    (herr : K + (tails N B).card * (Fintype.card Z : ℝ) ≤ E)
    (hlab : ∀ w, L N w → Placed G x w B bank emb full ∧ ∀ i, Update.labels B x w i ∈ W) :
    let M := encode (H := Fintype.card Z) (k := Fintype.card X) (message block owner v)
    ∃ (p : Plan N B P Z) (r : Fin N → X → ℤ),
      replayPlan G block owner h x full D m B P Z target μ δ K M = some p ∧
      p.μ = μ ∧ p.δ = δ ∧ p.K = K ∧
      Profile G W (Fintype.card X) x p r L bank emb full D ∧
      (∀ s : Fin N, s.val < B → ∀ v' : Fin N → X → ℤ, (∀ j ≤ s, v j = v' j) →
        r s = replayRow G block owner h x full D m (Fintype.card Z) μ a c M v' s) ∧
      (∀ s i, block i ≠ owner s → r s i = v s i) ∧
      ∀ s i, block i = owner s → |(r s i : ℝ) - p.μ| ≤ 4 * p.δ := by
  intro M
  let u := ownerTotals G block owner h x full D m (message block owner v)
  have hM : decode (H := Fintype.card Z) (k := Fintype.card X) M = message block owner v := by
    funext s b
    exact recover_message block owner v hcnt s b
  obtain ⟨p, hp, hb, htarget, hμ, hδ, hK⟩ :=
    planned G block owner h x full D m v target μ δ K e f g d hd hv hw ht hD ht'
      hnum hn hwin groups pos margin lower upper slack small
  have hb' (s) : p.base s = exterior block owner v s + u s := by
    rw [hb, announcedBase_eq]
  obtain ⟨r, hr, he, hsum, horig, hbound⟩ :=
    assemble G block owner x full D m a c u v p tail hlate (by rw [hδ]; exact ha)
      hb' (by rw [hμ]; exact hs)
  refine ⟨p, r, ?_, hμ, hδ, hK, ?_, ?_, he, hbound⟩
  · unfold replayPlan
    rw [hM]
    exact hp
  · refine ⟨le_rfl, hsum, hgraph, hrange, hD, hfull, ?_, ?_, ?_, ?_, hlab⟩
    · intro i
      rw [add_comm (count G (x i) x)]
      exact horig i
    · rw [htarget]
      exact hbulk
    · rw [htarget]
      exact htail
    · rw [hK]
      exact herr
  · intro s hs' v' hv'
    rw [hr s hs', ← replayRow_causal G block owner h x full D m (Fintype.card Z) μ a c M v v' s hv']
    unfold replayRow
    rw [hM, hμ]
end
end Bounty.Regular82.Schedule
end SourceScheduleProfile
section SourceTagBoundProfile
namespace Bounty.Regular82.TagBound
open Finset Selection Update
open scoped Classical
noncomputable section
variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype Z] [Fintype V]
  {N B P : ℕ} {G : SimpleGraph V} {block : X → U} {owner : Fin N → U}
  {h : Function.Surjective owner} {x : X → V} {full : X → Bool} {D : ℤ} {m : ℕ}
  [∀ b, Nonempty {i // block i = b}]
  {T J : Type} [Fintype J] {color : T → Bool} {q E : ℕ}
  {p u a η : ℝ} {tailSet : U → Finset ℕ} {ν : Fin N → Law V}
  {R : Fin N → Z → U → ℤ} {v : Fin N → X → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scheduled.profile
    (hs : Scheduled G block owner h x full D m p u a tailSet R v)
    (hg : GoodOriginal G (blocks block) ν p u η x)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (hnear : |(D : ℝ) - p * (Fintype.card X + N * (Fintype.card Z : ℝ))| ≤ 1)
    (hD : Even D) (hm : Even m) (δ K : ℝ)
    (hnum : ∀ b, Fintype.card Z * (1 + (m : ℝ)) + (Fintype.card Z : ℝ)^2 +
      Fintype.card Z * u + ((Fintype.card {i // block i = b} * (u + 1 + 1 + 2 * m) +
      N * (Fintype.card Z * u)) / Fintype.card {j // owner j = b} + 1) ≤ N)
    (hn : 3 ≤ N) (hwin : 73 ≤ δ * Fintype.card Z)
    (groups : B + 2 * P ≤ N) (pos : 0 < P) (margin : 3 ≤ δ)
    (lower : 2 * δ ≤ p * Fintype.card Z)
    (upper : p * Fintype.card Z + 2 * δ ≤ Fintype.card Z)
    (slack : K + Fintype.card Z ≤ δ * (↑(N - B) : ℝ))
    (small : ((Fintype.card Z : ℝ)^2 / 2) / P + 1 ≤ δ * Fintype.card Z)
    (hlate : ∀ b j, j ∈ tailSet b → B ≤ j)
    (ha : 2 * a + 4 ≤ 4 * δ)
    (hcnt : ∀ s i, 0 ≤ v s i ∧ v s i ≤ Fintype.card Z)
    (W : Set V) (L : ℕ → (Fin N → Z → V) → Prop)
    (bank : Control.Bank T J color q m E) (emb : J × Control.Variant ↪ V)
    (hgraph : ∀ u v, G.Adj (emb u) (emb v) ↔ bank.graph.Adj u v)
    (hrange : ∀ u, emb u ∈ W)
    (hfull : (∑ i, Control.iv (full i = true)) + m = D)
    (herr : K + (tails N B).card * (Fintype.card Z : ℝ) ≤ E)
    (hlab : ∀ w, L N w → Placed G x w B bank emb full ∧ ∀ i, Update.labels B x w i ∈ W) :
    let M := Schedule.encode (H := Fintype.card Z) (k := Fintype.card X)
      (Schedule.message block owner v)
    let μ := p * Fintype.card Z
    ∃ (plan : Plan N B P Z) (r : Fin N → X → ℤ),
      Schedule.replayPlan G block owner h x full D m B P Z (target B D m) μ δ K M =
        some plan ∧
      plan.μ = μ ∧ plan.δ = δ ∧ plan.K = K ∧
      Profile G W (Fintype.card X) x plan r L bank emb full D ∧
      (∀ s : Fin N, s.val < B → ∀ v' : Fin N → X → ℤ, (∀ j ≤ s, v j = v' j) →
        r s = Schedule.replayRow G block owner h x full D m (Fintype.card Z) μ a
          (-(N*μ)) M v' s) ∧
      (∀ s i, block i ≠ owner s → r s i = v s i) ∧
      ∀ s i, block i = owner s → |(r s i : ℝ) - plan.μ| ≤ 4 * plan.δ := by
  obtain ⟨hscore,hlink,hrows⟩ := hs
  exact Schedule.profile G block owner h x full D m v (target B D m) (p * Fintype.card Z)
    δ K _ _ _ _ (hg.need full D m _ hnear) (hscore.message hlink hu)
    (hscore.exterior hlink) (target_bound B m hp hnear) hD (target_even hD hm B)
    hnum hn hwin groups pos margin lower upper slack small
    (fun s h => by simp [target,h]) (fun s h => by simp [target,not_lt.mpr h])
    a (-(N*(p * Fintype.card Z))) tailSet hlate ha hcnt hrows W L bank emb hgraph hrange
    hfull herr hlab
end
end Bounty.Regular82.TagBound
end SourceTagBoundProfile
section SourceRoundReplayProgram
namespace Bounty.Regular82.RoundReplay
open Update Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bundle (Z V : Type) where
  P : Type
  J : Type
  I : J → Type
  pool : Fintype P
  index : Fintype J
  slots : ∀ j, Fintype (I j)
  φ : P ↪ V
  e : Z ≃ (Σ j, I j)
  μ : letI := pool
      letI := slots
      ∀ j, Law (I j → P)
  priority : J → ℕ
  reserve : J → ℕ
  tag : J → ℕ
  γ : ℝ
  order : ℕ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Program (N B P : ℕ) (X U V Z A Q : Type) [Fintype X] [Fintype U] [Fintype Z] where
  G : SimpleGraph V
  block : X → U
  owner : Fin N → U
  surj : Function.Surjective owner
  populated : ∀ b, Nonempty {i // block i = b}
  full : X → Bool
  initial : V
  D : ℤ
  m : ℕ
  p : ℝ
  θ : ℝ
  K : ℝ
  a : ℝ
  pools : LabelPools N B Q V
  record : Fin N → A → X → ℤ
  R : Fin N → A → Z → U → ℤ
  data : Fin N → A → Bundle Z V
  enabled : Fin N → A → Prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Message (N : ℕ) (U Z X : Type) [Fintype Z] [Fintype X] :=
  Fin N → U → Fin (Fintype.card Z * Fintype.card X + 1)
namespace Program
variable {N B P : ℕ} {X U V Z A Q : Type} [Fintype X] [Fintype U] [Fintype Z]
  (d : Program N B P X U V Z A Q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def msg (α : Fin N → A) : Message N U Z X :=
  Schedule.encode (H := Fintype.card Z) (k := Fintype.card X)
    (Schedule.message d.block d.owner (fun i => d.record i (α i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def owners (s : Fin N) := TagBound.blocks d.block (d.owner s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Check := Σ s : Fin N, ↥(d.owners s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def num (s : Fin N) : ℕ := Fintype.card (Marks B Z (d.owners s) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def listing (s : Fin N) : Fin (d.num s) ≃ Marks B Z (d.owners s) s :=
  (exists_timeOrder (Fintype.equivFin (Marks B Z (d.owners s) s)).symm).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chronological (s : Fin N) : timeOrder (d.listing s) :=
  (exists_timeOrder (Fintype.equivFin (Marks B Z (d.owners s) s)).symm).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base [Fintype V] (s : Fin N) (a : A) : Law (Z → V) :=
  let h := d.data s a
  letI := h.pool
  letI := h.index
  letI := h.slots
  MatrixPass.baseOn h.φ h.e h.μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def failed (j : d.Check) (x : X → V) (a : A) : Prop :=
  let h := d.data j.1 a
  letI := h.pool
  letI := h.slots
  d.enabled j.1 a ∧ ownerFailed (fun v k => d.G.Adj v (h.φ k))
    h.μ h.priority h.reserve h.tag h.γ h.order (d.listing j.1) x j.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tested (x : X → V) (i s : Fin N) (w : Fin N → Z → V) (a : A)
    (z : Z) (t : Z → V) : Prop :=
  let h := d.data s a
  letI := h.pool
  letI := h.slots
  d.enabled s a ∧ bulkFailed (fun v k => d.G.Adj v (h.φ k))
    h.μ h.priority h.reserve h.tag h.γ h.order (d.listing s) x i w z t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tested_past (x : X → V) (i s : Fin N) (w w' : Fin N → Z → V)
    (hw : ∀ k, k < i → w k = w' k) : d.tested x i s w = d.tested x i s w' := by
  funext a z t
  letI := (d.data s a).pool
  letI := (d.data s a).slots
  dsimp only [tested]
  rw [bulkFailed_past _ _ _ _ _ _ _ _ _ i hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def visit (x : X → V) (s : Fin N) (a : A) (w : Fin N → Z → V) : Visit B Z s X :=
  let h := d.data s a
  letI := h.pool
  letI := h.index
  letI := h.slots
  MatrixPass.visitOn h.φ d.G x w (d.listing s) h.e
    (TagBound.exterior (d.owner s) (d.R s a)) h.μ h.γ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def engine (x : X → V) : Engine N B P X V Z (Message N U Z X) A :=
  letI := d.populated
  let m := d.p * Fintype.card Z
  { G := d.G
    x := x
    initial := d.initial
    record := d.record
    plan := Schedule.replayPlan d.G d.block d.owner d.surj x d.full d.D d.m B P Z
      (TagBound.target B d.D d.m) m (d.θ * Fintype.card Z) d.K
    row := Schedule.replayRow d.G d.block d.owner d.surj x d.full d.D d.m
      (Fintype.card Z) m d.a (-(N*m))
    visit := d.visit x
    L := PoolPrefix d.pools x
    test := d.tested x
    past := d.tested_past x }
end Program
end
end Bounty.Regular82.RoundReplay
end SourceRoundReplayProgram
section SourcePacketRich
namespace Bounty.Regular82.Packet
open scoped Classical
open Finset
noncomputable section
variable {X Y V : Type} [Fintype X] [Nonempty X] [Fintype V]
omit [Fintype X] [Nonempty X] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_degree (G : SimpleGraph V) (f : X ↪ V) (g : Y ↪ V) (W : Finset Y) (x : X) :
    degIn G (W.map g) (f x) = (W.filter (fun y => G.Adj (g y) (f x))).card := by
  let U := W.filter (fun y => G.Adj (g y) (f x))
  have he : {v | v ∈ (W.map g : Set V) ∧ G.Adj (f x) v} = (U.map g : Set V) := by
    ext v
    simp only [U, mem_coe, Set.mem_ofPred_eq, mem_map, mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hadj⟩
      exact ⟨y, ⟨hy, hadj.symm⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hadj⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hadj.symm⟩
  rw [degIn, he, Set.ncard_coe_finset, card_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_split {G : SimpleGraph V} {R : Set V} {ρ σ L δ : ℝ}
    (h : Rich.IsRich G R ρ σ) (f : X ↪ V) (g : Y ↪ V)
    (hf : ∀ x, f x ∈ R) (hg : ∀ y, g y ∈ R)
    (hL : (R.ncard : ℝ) ^ (1-σ) ≤ L)
    (hδ : (R.ncard : ℝ) ^ (1/8 : ℝ) ≤ δ * Fintype.card X) :
    Split (fun y x => G.Adj (g y) (f x)) ρ L δ := by
  intro W hw b
  have hsub : (W.map g : Set V) ⊆ R := by
    intro v hv
    obtain ⟨y, _, rfl⟩ := mem_map.mp hv
    exact hg y
  have hh := h (W.map g) hsub (by rw [Set.ncard_coe_finset, card_map]; exact hL.trans hw)
  rw [Set.ncard_coe_finset, card_map] at hh
  let A := fun y x => G.Adj (g y) (f x)
  let B := univ.filter (fun x => ((clipped A W x b).card : ℝ) < ρ * W.card)
  have hb : (B.map f : Set V) ⊆ {v | v ∈ R ∧
      ((degIn G (W.map g) v : ℝ) < ρ * W.card ∨
        (W.card : ℝ) - degIn G (W.map g) v < ρ * W.card)} := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    refine ⟨hf x, ?_⟩
    rw [mark_degree G f g W x]
    have hbad := (mem_filter.mp hx).2
    by_cases hc : b
    · left
      simpa [clipped, A, hc] using hbad
    · right
      have he : (clipped A W x b).card + (W.filter (fun y => G.Adj (g y) (f x))).card =
          W.card := by
        simpa [clipped, A, hc, add_comm] using
          card_filter_add_card_filter_not (s := W) (fun y => G.Adj (g y) (f x))
      have he' : ((clipped A W x b).card : ℝ) + (W.filter (fun y => G.Adj (g y) (f x))).card =
          W.card := by exact_mod_cast he
      linarith
  have hcard := Set.ncard_le_ncard hb
  rw [Set.ncard_coe_finset, card_map] at hcard
  rw [Selection.Law.prob_uniform, div_le_iff₀ (by positivity : 0 < (Fintype.card X : ℝ))]
  exact (Nat.cast_le.mpr hcard).trans (hh.trans hδ)
section Marginal
open Selection
variable {I : Type} [Fintype I] {μ : Law (I → X)} {A B : ℝ} {p : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_point (x : X) : (Law.uniform X).prob (fun y => y = x) = 1 / Fintype.card X := by
  rw [Law.prob_uniform]
  congr 1
  exact_mod_cast (show (univ.filter (fun y => y = x)).card = 1 from
    card_eq_one.mpr ⟨x, by ext; simp⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem controlled_single (hc : Controlled μ p A B) (hp : 1 ≤ p) (i : I) (x : X) :
    μ.prob (fun t => t i = x) ≤ A / Fintype.card X := by
  have ho (t u : I → X) (h : ∀ a ∈ ({i} : Finset I), t a = u a) :
      t i = x ↔ u i = x := by rw [h i (by simp)]
  refine (hc.1 {i} (by simpa using hp) (fun t => t i = x) ho).trans_eq ?_
  have he : (productLaw I X).prob (fun t => t i = x) = 1 / Fintype.card X :=
    (Law.marginal (fun _ : I => Law.uniform X) i (fun y => if y = x then (1:ℝ) else 0)).trans
      (uniform_point x)
  rw [he, ← mul_div_assoc, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem controlled_pair (hc : Controlled μ p A B) (hp : 2 ≤ p) (i j : I) (hij : i ≠ j) :
    μ.prob (fun t => t i = t j) ≤ A / Fintype.card X := by
  have hcard : ({i,j} : Finset I).card ≤ p := (card_le_two).trans hp
  have ho (t u : I → X) (h : ∀ a ∈ ({i,j} : Finset I), t a = u a) :
      t i = t j ↔ u i = u j := by rw [h i (by simp), h j (by simp)]
  refine (hc.1 {i,j} hcard (fun t => t i = t j) ho).trans_eq ?_
  have he : (productLaw I X).prob (fun t => t i = t j) = 1 / Fintype.card X := by
    rw [Law.prob, productLaw, Law.resample_one _ i]
    refine Eq.trans ?_ (Law.mean_const (productLaw I X) _)
    refine congrArg (productLaw I X).mean ?_
    funext t
    simp only [Function.update_self, Function.update_of_ne hij.symm]
    exact uniform_point (t j)
  rw [he, ← mul_div_assoc, mul_one]
end Marginal
end
end Bounty.Regular82.Packet
end SourcePacketRich
section SourceShiftPrefixRisk
namespace Bounty.Regular82.Update
open Finset Selection
open scoped Classical
noncomputable section
variable {X Z V Q P J : Type} [Fintype X] [Fintype Z] [Fintype P] [Fintype J]
  {N : ℕ} {I : J → Type} [∀ j, Fintype (I j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def excludedPool (φ : P ↪ V) (S : Finset V) : Finset P :=
  univ.filter (fun y => φ y ∈ S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem excludedPool_card (φ : P ↪ V) (S : Finset V) :
    (excludedPool φ S).card ≤ S.card :=
  card_le_card_of_injOn φ (fun _ hy => (mem_filter.mp hy).2) φ.injective.injOn
omit [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_relabel {R : Type} (φ : P ↪ V) (S : Finset V) (e : Z ≃ R)
    (t : R → P) (hc : Packet.clean (excludedPool φ S) t) :
    Packet.clean S (φ ∘ (t ∘ e)) :=
  ⟨φ.injective.comp (hc.1.comp e.injective),
    fun z hz => hc.2 (e z) (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_risk (B : ℕ) (x : X → V) (i : Fin N) (w : Fin N → Z → V)
    (φ : P ↪ V) (e : Z ≃ (Σ j, I j)) (μ : ∀ j, Law (I j → P)) {b η : ℝ}
    (hb : 0 ≤ b) (hs : ∀ j k y, (μ j).prob (fun t => t k = y) ≤ b)
    (hp : ∀ j (k l : I j), k ≠ l → (μ j).prob (fun t => t k = t l) ≤ b)
    (hr : (Fintype.card Z : ℝ) *
      ((Fintype.card Z + ((Fintype.card X : ℝ) + N * Fintype.card Z)) * b) ≤ η/2) :
    ((Law.bundling μ).relabel e).prob (fun t => ¬Packet.clean (used B x i w) (φ ∘ t)) ≤ η/2 := by
  let S := used B x i w
  let D := excludedPool φ S
  have hd : (D.card : ℝ) ≤ Fintype.card X + (N:ℝ) * Fintype.card Z := by
    exact_mod_cast (excludedPool_card φ S).trans (used_card B x i w)
  have he : (Fintype.card (Σ j, I j) : ℝ) = Fintype.card Z := by
    exact_mod_cast (Fintype.card_congr e).symm
  have hout : ((Law.bundling μ).relabel e).prob
      (fun t => ¬Packet.clean S (φ ∘ t)) ≤
      (Law.bundling μ).prob (fun t => ¬Packet.clean D t) := by
    rw [Law.prob, Law.relabel_mean]
    exact (Law.bundling μ).prob_mono (E := fun t => ¬Packet.clean S (φ ∘ (t ∘ e)))
      (fun t ht hc => ht (clean_relabel φ S e t hc))
  refine hout.trans ((Packet.bundle_excluded D hb hs hp).trans ?_)
  rw [he]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) hb) (by positivity)) hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem controlled_risk [Nonempty P] (B : ℕ) (x : X → V) (i : Fin N) (w : Fin N → Z → V)
    (φ : P ↪ V) (e : Z ≃ (Σ j, I j)) (μ : ∀ j, Law (I j → P))
    {p : J → ℕ} {D : J → ℝ} {A η : ℝ}
    (hc : ∀ j, Packet.Controlled (μ j) (p j) A (D j)) (hp : ∀ j, 2 ≤ p j) (hA : 0 ≤ A)
    (hr : (Fintype.card Z : ℝ) * ((Fintype.card Z +
      ((Fintype.card X : ℝ) + N * Fintype.card Z)) * (A / Fintype.card P)) ≤ η/2) :
    ((Law.bundling μ).relabel e).prob (fun t => ¬Packet.clean (used B x i w) (φ ∘ t)) ≤ η/2 :=
  clean_risk B x i w φ e μ (by positivity : 0 ≤ A / Fintype.card P)
    (fun j => Packet.controlled_single (hc j) (le_trans (by decide) (hp j)))
    (fun j => Packet.controlled_pair (hc j) (hp j)) hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.from_support {B : ℕ} {M : LabelPools N B Q V}
    {x : X → V} {i : Fin N} {w : Fin N → Z → V} (hw : PoolPrefix M x i.val w)
    (φ : P → V) (ν : Law (Z → P))
    (hs : ∀ t, 0 < ν.wt t → InPool M i (φ ∘ t))
    (t : Z → P) (ht : 0 < ν.wt t) (hk : Packet.clean (used B x i w) (φ ∘ t)) :
    PoolPrefix M x (i.val + 1) (Function.update w i (φ ∘ t)) :=
  hw.advance ⟨hs t ht, hk⟩
end
end Bounty.Regular82.Update
end SourceShiftPrefixRisk
section SourceRoundReplayTests
namespace Bounty.Regular82.RoundReplay
open Update Selection
open scoped Classical
noncomputable section
variable {N B P : ℕ} {X U V Z A Q : Type} [Fintype X] [Fintype U] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bundle.Risk [Fintype V] (h : Bundle Z V) (G : SimpleGraph V) (n : ℕ)
    (ν : Law V) (b : ℝ) : Prop :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  ∃ c : h.J → ℝ, Packet.testsCost h.I n c ≤ b ∧ (∀ j, 0 ≤ c j) ∧
    ∀ a : Fin n, ∀ j C, h.γ^a.val ≤ (h.μ j).prob C →
      ν.prob (fun v => ¬Packet.goodBits (fun v y => G.Adj v (h.φ y))
        (h.μ j) h.γ C (h.priority j) (h.reserve j) (h.tag j) h.order v) ≤ c j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bundle.Sound (h : Bundle Z V) (p θ K C : ℝ) (n : ℕ)
    (cost : ℕ) (pools : LabelPools N B Q V) (s : Fin N) : Prop :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  ∃ (β η b : ℝ) (D k : ℕ),
    Packet.Sized h.I β h.priority h.reserve h.tag h.order D k ∧
    0 < h.γ ∧ Packet.budget Z β ≤ K ∧ β ≤ p - 5 * θ ∧ p + 5 * θ ≤ 1 - β ∧
    0 < η ∧ η ≤ h.γ^(n * Fintype.card h.J) ∧ (s.val < B → 2/η ≤ C) ∧
    0 ≤ b ∧
    (∀ j i y, (h.μ j).prob (fun t => t i = y) ≤ b) ∧
    (∀ j (i l : h.I j), i ≠ l → (h.μ j).prob (fun t => t i = t l) ≤ b) ∧
    (Fintype.card Z : ℝ) *
      ((Fintype.card Z + ((cost : ℝ) + N * Fintype.card Z)) * b) ≤ η/2 ∧
    ∀ t, 0 < (MatrixPass.base h.e h.μ).wt t → InPool pools s (h.φ ∘ t)
namespace Program
variable (d : Program N B P X U V Z A Q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Sound (s : Fin N) (α : A) (C : ℝ) : Prop :=
  d.enabled s α ∧ (d.data s α).Sound d.p d.θ d.K C (d.num s)
    (Fintype.card X) d.pools s
variable [Fintype V] {b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Risk (s : Fin N) (α : A) (ν : Law V) (b : ℝ) : Prop :=
  d.enabled s α → (d.data s α).Risk d.G (d.num s) ν b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_marks (ν : Law V) (hb : 0 ≤ b) {j : d.Check} {α : A}
    (h : d.Risk j.1 α ν b) (x : X → V) :
    ν.prob (fun y => d.failed j (Function.update x j.2.val y) α) ≤ b := by
  by_cases he : d.enabled j.1 α
  · let h' := d.data j.1 α
    let _ := h'.pool
    let _ := h'.index
    let _ := h'.slots
    obtain ⟨c,hc,hc',hh⟩ := h he
    refine le_trans (ν.prob_mono ?_) ((ownerFailed_marks
      (fun v y => d.G.Adj v (h'.φ y)) h'.μ h'.priority h'.reserve h'.tag h'.γ
      h'.order (d.listing j.1) x (d.chronological j.1) ν c hc' hh j.2).trans hc)
    exact fun _ hy => hy.2
  · simpa [failed, he, Law.prob, Law.mean_const] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bulk_marks (ν : Law V) (hb : 0 ≤ b) {s : Fin N} {α : A}
    (h : d.Risk s α ν b) (i : Fin N) (hi : i.val < B) (his : i < s)
    (x : X → V) (w : Fin N → Z → V) (z : Z) (t : Z → V) :
    ν.prob (fun y => (d.engine x).test i s w α z (Function.update t z y)) ≤ b := by
  by_cases he : d.enabled s α
  · let h' := d.data s α
    let _ := h'.pool
    let _ := h'.index
    let _ := h'.slots
    obtain ⟨c,hc,hc',hh⟩ := h he
    refine le_trans (ν.prob_mono ?_) ((bulkFailed_marks
      (fun v y => d.G.Adj v (h'.φ y)) h'.μ h'.priority h'.reserve h'.tag h'.γ
      h'.order (d.listing s) x (d.chronological s) ν c hc' hh hi his w z t).trans hc)
    exact fun _ hy => hy.2
  · change ν.prob (fun y => d.tested x i s w α z (Function.update t z y)) ≤ b
    simpa [tested, he, Law.prob, Law.mean_const] using hb
end Program
end
end Bounty.Regular82.RoundReplay
end SourceRoundReplayTests
section SourceUpdateKernel
namespace Bounty.Regular82.RoundReplay
open Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bundle.kernel {Z V : Type} [Fintype V] [Fintype Z] (h : Bundle Z V) : Law (Z → V) :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  MatrixPass.baseOn h.φ h.e h.μ
end
end Bounty.Regular82.RoundReplay
end SourceUpdateKernel
section SourceSchedulePartition
namespace Bounty.Regular82.Schedule
open Finset
variable {k J N T R : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cyclic (hJ : 0 < J) (s : Fin k) : Fin J :=
  ⟨s.val % J, Nat.mod_lt s.val hJ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_surjective (hJ : 0 < J) (hk : J ≤ k) :
    Function.Surjective (cyclic (k := k) hJ) := by
  intro b
  exact ⟨⟨b.val, b.isLt.trans_le hk⟩, Fin.ext (Nat.mod_eq_of_lt b.isLt)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_slot (hJ : 0 < J) (t : ℕ) {i : ℕ} (hi : i < J)
    (s : Fin k) (hs : s.val = t * J + i) (b : Fin J) :
    cyclic hJ s = b ↔ i = b.val := by
  rw [Fin.ext_iff]
  simp [cyclic, hs, Nat.add_mod, Nat.mod_eq_of_lt hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_cycle (hJ : 0 < J) (b : Fin J) (t : ℕ) :
    ∃ j < J, ∀ i < J, ∀ s : Fin k, s.val = t*J + i → (cyclic hJ s = b ↔ i = j) :=
  ⟨b.val, b.isLt, fun _ hi s hs => cyclic_slot hJ t hi s hs b⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_lower (hJ : 0 < J) (h : T * J ≤ k) (b : Fin J) :
    T ≤ Fintype.card {s : Fin k // cyclic hJ s = b} := by
  have hlt (i : Fin T) : i.val * J + b.val < k := by
    have hc := (Nat.mul_le_mul_right J (show i.val + 1 ≤ T from i.isLt)).trans h
    rw [add_mul, one_mul] at hc
    omega
  let f : Fin T → {s : Fin k // cyclic hJ s = b} := fun i =>
    ⟨⟨i.val*J+b.val,hlt i⟩, (cyclic_slot hJ i.val b.isLt _ rfl b).mpr rfl⟩
  have hi : Function.Injective f := by
    intro i j hij
    have he : i.val*J+b.val = j.val*J+b.val := congrArg (fun s => s.val.val) hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hJ (Nat.add_right_cancel he))
  simpa using Fintype.card_le_of_injective f hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_upper (hJ : 0 < J) (h : k ≤ T * J) (b : Fin J) :
    Fintype.card {s : Fin k // cyclic hJ s = b} ≤ T := by
  let f : {s : Fin k // cyclic hJ s = b} → Fin T := fun s =>
    ⟨s.val.val / J, (Nat.div_lt_iff_lt_mul hJ).mpr (s.val.isLt.trans_le h)⟩
  have hi : Function.Injective f := by
    intro i j hij
    have he : i.val.val / J = j.val.val / J := congrArg Fin.val hij
    have hm : i.val.val % J = j.val.val % J := congrArg Fin.val (i.property.trans j.property.symm)
    apply Subtype.ext
    apply Fin.ext
    calc
      _ = _ := (Nat.mod_add_div i.val.val J).symm
      _ = _ := by rw [he, hm]
      _ = _ := Nat.mod_add_div j.val.val J
  simpa using Fintype.card_le_of_injective f hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_exact (hJ : 0 < J) (h : N = T * J) (b : Fin J) :
    Fintype.card {s : Fin N // cyclic hJ s = b} = T :=
  le_antisymm (cyclic_upper hJ h.le b) (cyclic_lower hJ h.ge b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_block (hJ : 0 < J) (k : ℕ) (b : Fin J) :
    |(Fintype.card {s : Fin k // cyclic hJ s = b} : ℝ) - (k : ℝ) / J| ≤ 1 := by
  have h1 : k / J * J ≤ k := Nat.div_mul_le_self _ _
  have h2 : k < (k/J + 1)*J := (Nat.div_lt_iff_lt_mul hJ).mp (Nat.lt_succ_self _)
  let n := Fintype.card {s : Fin k // cyclic hJ s = b}
  have h3 : k/J ≤ n := cyclic_lower hJ h1 b
  have h4 : n ≤ k/J + 1 := cyclic_upper hJ h2.le b
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have h5 : (k/J : ℕ) * (J : ℝ) ≤ k := by exact_mod_cast h1
  have h6 : (k : ℝ) < ((↑(k/J) : ℝ) + 1) * J := by exact_mod_cast h2
  have h7 : (↑(k/J) : ℝ) ≤ n := by exact_mod_cast h3
  have h8 : (n : ℝ) ≤ (↑(k/J) : ℝ) + 1 := by exact_mod_cast h4
  change |(n : ℝ) - k / (J : ℝ)| ≤ 1
  have h9 := (le_div_iff₀ hj).mpr h5
  have h10 := (div_lt_iff₀ hj).mpr h6
  exact abs_le.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailSet (T R : ℕ) (b : Fin J) := (range R).image (fun i => (T-R+i)*J + b.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tailSet_card (hJ : 0 < J) (b : Fin J) :
    (tailSet T R b).card = R := by
  unfold tailSet
  rw [card_image_of_injective, card_range]
  intro i j he
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hJ (Nat.add_right_cancel he))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tailSet_range (hN : N = T * J) (hR : R ≤ T) (b : Fin J) :
    tailSet T R b ⊆ range N := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have h := mem_range.mp hi
  have hc := Nat.mul_le_mul_right J (show T-R+i+1 ≤ T by omega)
  rw [add_mul, one_mul] at hc
  rw [mem_range, hN]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tailSet_owner (hJ : 0 < J) (b : Fin J) (s : Fin N)
    (hs : s.val ∈ tailSet T R b) : cyclic hJ s = b := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hs
  exact (cyclic_slot hJ _ b.isLt s hi.symm b).mpr rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tailSet_late (b : Fin J) (j : ℕ) (hj : j ∈ tailSet T R b) :
    (T-R) * J ≤ j := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  rw [add_mul]
  omega
end Bounty.Regular82.Schedule
end SourceSchedulePartition
section SourceTagBoundWindows
namespace Bounty.Regular82.TagBound
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fiberSize {X U : Type} [Fintype X] (b : X → U) (j : U) :=
  Fintype.card {i // b i = j}
variable {k J H Q R T E m : ℕ} {θ β C U : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_size {Y : Type} (a b : Fintype Y) :
    @Fintype.card Y a = @Fintype.card Y b := by rw [Subsingleton.elim a b]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_size (hj : 0 < J) (k : ℕ) (j : Fin J) :
    fiberSize (Schedule.cyclic (k := k) hj) j =
      Fintype.card {i : Fin k // Schedule.cyclic hj i = j} :=
  same_size _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_size (hj : 0 < J) (T : ℕ) (j : Fin J) :
    fiberSize (Schedule.cyclic (k := T*J) hj) j = T :=
  (cyclic_size hj _ _).trans (Schedule.cyclic_exact hj rfl j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_nonempty (hj : 0 < J) (hk : J ≤ k) :
    ∀ j, Nonempty {i : Fin k // Schedule.cyclic hj i = j} := by
  intro j
  obtain ⟨i,hi⟩ := Schedule.cyclic_surjective hj hk j
  exact ⟨⟨i,hi⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_onto (h : DirectScale.Ready k J H R T (2*m) θ C) :
    Function.Surjective (Schedule.cyclic (k := T*J) h.owners) := by
  have ht : 1 ≤ T := le_trans (by decide) h.groups
  exact Schedule.cyclic_surjective h.owners (by simpa using Nat.mul_le_mul_right J ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_windows (h : DirectScale.Ready k J H R T (2*m) θ C)
    (hu : 0 ≤ U) (hu' : U ≤ DirectScale.score C k) (j : Fin J) :
    let b := (fiberSize (Schedule.cyclic (k := k) h.owners) j : ℝ)
    let t := (fiberSize (Schedule.cyclic (k := T*J) h.owners) j : ℝ)
    let N := (↑(T*J):ℝ)
    let e := U+1+1+2*(m : ℝ)
    let g := H*U
    let d := H*(1+(m : ℝ))+((H:ℝ)^2)
    let l := DirectScale.rate θ J H
    (b*e + N*g)/t + 1 ≤ b ∧
    d + g + ((b*e + N*g)/t + 1) ≤ N ∧
    l*e ≤ T*(l*(θ*H/8)/6) ∧ 2*U ≤ θ*b := by
  have hsize := Schedule.cyclic_block h.owners k j
  have hb : Fintype.card {i : Fin k // Schedule.cyclic h.owners i = j} ≤ k := by
    simpa using Fintype.card_le_of_injective
      (fun i : {i : Fin k // Schedule.cyclic h.owners i = j} => i.val) Subtype.val_injective
  have hj : 1 ≤ (J : ℝ) := by exact_mod_cast h.owners
  have hcharge : 4*(k:ℝ) ≤ J * (4*(k:ℝ)) := le_mul_of_one_le_left (by positivity) hj
  have hh := h.by_block (b := (Fintype.card {i : Fin k // Schedule.cyclic h.owners i = j} : ℝ))
    (by positivity) (by exact_mod_cast hb) hsize hcharge
    hu hu' (Nat.cast_nonneg (α := ℝ) m) (by push_cast; exact le_rfl)
  rw [owner_size,cyclic_size]
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_card_le (N B : ℕ) : (Update.tails N B).card ≤ N-B := by
  let f : ↥(Update.tails N B) → Fin (N-B) := fun i =>
    ⟨i.val.val-B, by have := (mem_filter.mp i.property).2; omega⟩
  have hi : Function.Injective f := by
    intro i j he
    have h : i.val.val-B = j.val.val-B := congrArg Fin.val he
    have h₁ := (mem_filter.mp i.property).2
    have h₂ := (mem_filter.mp j.property).2
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank_even (h : 4 ∣ 2*m) : Even m := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split (h : DirectScale.Ready k J H R T (2*m) θ C) (hm : Even m)
    {ρ p : ℝ} (hθ : θ ≤ ρ) (hl : ρ/2 ≤ p) (hu : p ≤ 1 - ρ/2) :
    ∃ (D : ℤ) (full : Fin k → Bool), Even D ∧
      |(D : ℝ) - p * (k + (↑(T*J) : ℝ) * H)| ≤ 1 ∧
      (∑ i, Control.iv (full i = true)) + m = D := by
  have hd : 4 ∣ 2*m := by obtain ⟨n,hn⟩ := hm; exact ⟨n,by omega⟩
  obtain ⟨D,he,hnear,_,hlo,hhi⟩ := h.split_point hθ hd hl hu
  have hlo' : 0 < D - (↑(2*m) : ℤ)/2 := by exact_mod_cast hlo
  have hhi' : D - (↑(2*m) : ℤ)/2 < k := by exact_mod_cast hhi
  obtain ⟨full,hf⟩ := choose_full (Fin k) D m (by omega)
    (by rw [Fintype.card_fin]; omega)
  exact ⟨D,full,he,hnear,hf⟩
end
end Bounty.Regular82.TagBound
end SourceTagBoundWindows
section SourceDirectScaleLift
namespace Bounty.Regular82.DirectScale
open Filter Real Finset Update
open scoped Classical
noncomputable section
variable {L ρ τ C w U : ℝ} {k H J Q R T E f : ℕ}
namespace Choices
variable (h : Choices L ρ τ C w k H J Q R T E f)
include h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem even_bank : ∃ m : ℕ, Even m ∧ f = 2*m := by
  obtain ⟨i,hi⟩ := h.schedule.divisible
  exact ⟨2*i,even_two_mul _,by omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_bank : Even (f/2) ∧
    Scheduled k H J Q R T E (2*(f/2)) (ρ/100) (ρ/10) C := by
  obtain ⟨m,hm,hf⟩ := h.even_bank
  have h₂ : f/2 = m := by omega
  rw [h₂,← hf]
  exact ⟨hm,h.schedule⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_mark_bounds (hu : 0 ≤ U) (hu' : U ≤ score C k) (j : Fin J) :
    let b := (TagBound.blocks (Schedule.cyclic (k:=k) h.schedule.ready.owners) j).card
    2*U ≤ (ρ/100)*b ∧
      (b:ℝ) + (↑(T*J):ℝ)*H ≤ (denominator (4096*τ⁻¹) H w)⁻¹*L := by
  let hj := h.schedule.ready.owners
  let b := TagBound.blocks (Schedule.cyclic (k:=k) hj) j
  have hb : b.card = Fintype.card {i : Fin k // Schedule.cyclic hj i = j} := by
    rw [show b = _ from rfl,TagBound.block_size]
    exact TagBound.same_size _ _
  have hs : |(b.card:ℝ)-k/(J:ℝ)| ≤ 1 := by
    rw [hb]
    exact Schedule.cyclic_block hj k j
  have hb' : b.card ≤ k := by simpa using b.card_le_univ
  have hw := h.schedule.ready.by_block (b := (b.card:ℝ)) (by positivity)
    (by exact_mod_cast hb') hs h.charge hu hu' (m:=0) le_rfl (by simp)
  exact hw.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_size (hu : 0 ≤ U) (hu' : U ≤ score C k) (s : Fin (T*J)) :
    2*U ≤ (ρ/100) * (TagBound.blocks (Schedule.cyclic (k:=k) h.schedule.ready.owners)
      (Schedule.cyclic h.schedule.ready.owners s)).card :=
  (h.owner_mark_bounds hu hu' _).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_block (j : Fin J) :
    let b := (TagBound.blocks (Schedule.cyclic (k:=k) h.schedule.ready.owners) j).card
    (b:ℝ) + (↑(T*J):ℝ)*H ≤ (denominator (4096*τ⁻¹) H w)⁻¹*L := by
  let hj := h.schedule.ready.owners
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hθ := h.schedule.ready.theta
  have ht := h.schedule.ready.theta_le
  have hT : 1 ≤ (T:ℝ)*J*H := by
    exact_mod_cast (show 1 ≤ T*J*H from
      le_trans (by decide : 1 ≤ 3) (h.schedule.ready.count.trans h.schedule.ready.senders))
  have bs := Schedule.cyclic_block hj k j
  have hb := block_window hj' hθ ht hT h.schedule.ready.capacity h.charge
    (b := (Fintype.card {i : Fin k // Schedule.cyclic hj i = j} : ℝ))
    (by linarith only [(abs_le.mp bs).1]) (by linarith only [(abs_le.mp bs).2])
  have he : (TagBound.blocks (Schedule.cyclic (k:=k) hj) j).card =
      Fintype.card {i : Fin k // Schedule.cyclic hj i = j} :=
    (TagBound.block_size _ _).trans (TagBound.same_size _ _)
  dsimp only
  rw [he,Nat.cast_mul]
  linarith only [hb.2.1,hb.2.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_count {Z : Type} [Fintype Z] (hz : Fintype.card Z = H)
    (s : Fin (T*J)) (B : ℕ) :
    let hj := h.schedule.ready.owners
    let O := TagBound.blocks (Schedule.cyclic (k:=k) hj) (Schedule.cyclic hj s)
    (Fintype.card (Marks B Z O s):ℝ) ≤ (denominator (4096*τ⁻¹) H w)⁻¹*L := by
  intro hj O
  have hp : (prior B s).card ≤ T*J := by simpa using (prior B s).card_le_univ
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,hz,
    Nat.cast_add,Nat.cast_mul]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hp : ((prior B s).card:ℝ) ≤ ↑(T*J)) (by positivity)))
    (h.charge_block (Schedule.cyclic hj s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cardinalities : T*J ≤ k ∧ H ≤ k := by
  have hs := h.schedule.ready
  have hn : 1 ≤ T*J := (show 1 ≤ 3 by decide).trans hs.count
  exact ⟨hs.senders.trans hs.sender_bound, (show H ≤ T*J*H by
    simpa using Nat.mul_le_mul_right H hn).trans hs.sender_bound⟩
end Choices
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleLift
section SourceControlPhysical
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Update Selection
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev TagIndex (J Q R T : ℕ) := ↥(tails (T*J) ((T-R)*J)) × Fin Q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Physical {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V)
    (n k H J Q R T E f : ℕ) (ρ τ : ℝ) (P : Type) [Fintype P] where
  c : TagIndex J Q R T → Bool
  balanced : ∀ tag : ↥(tails (T*J) ((T-R)*J)) → (Fin H ↪ Fin Q),
    Balanced c (zipTags tag) ((R*J)/2*H)
  bank : Bank (TagIndex J Q R T) P c ((R*J)/2*H) (f/2) E
  sampler : TagBound.Sampler G W.toFinset bank.graph (words bank) ρ
    ((n:ℝ) ^ (1-τ/256)) ((k:ℝ)^(-1/32:ℝ))
  D : ℤ
  full : Fin k → Bool
  even : Even D
  near : |(D : ℝ) - sampler.p * (k + (↑(T*J) : ℝ) * H)| ≤ 1
  count : (∑ i, iv (full i = true)) + (↑(f/2) : ℤ) = D
  qpos : 0 < Q
  hpos : 0 < H
  rpos : 0 < ρ
variable {V P : Type} [Fintype V] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f : ℕ} {ρ τ L C w : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical (h : DirectScale.Choices L ρ τ C w k H J Q R T E f)
    (pools : DirectScale.Prepared G W n k H J Q R T E f ρ τ)
    (hn : 0 < n) (hr : 0 < ρ) :
    ∃ (P : Type) (_ : Fintype P), Nonempty (Physical G W n k H J Q R T E f ρ τ P) := by
  obtain ⟨c,hc,P,hP,B,hB⟩ := pools
  obtain ⟨s⟩ := TagBound.from_pools hB (by positivity)
  have hd := h.schedule.divisible
  have he : 2 * (f/2) = f := by omega
  have hm := TagBound.bank_even (m := f/2) (he.symm ▸ hd : 4 ∣ 2 * (f/2))
  have hready : DirectScale.Ready k J H R T (2*(f/2)) (ρ/100) C := by
    rw [he]
    exact h.schedule.ready
  obtain ⟨D,full,hD,hd',hfull⟩ := TagBound.split hready hm (by linarith : ρ/100 ≤ ρ) s.lo s.hi
  exact ⟨P, hP, ⟨⟨c,hc,B,s,D,full,hD,hd',hfull,h.schedule.ready.group_size.trans_le h.tags,
    h.schedule.ready.group_size,hr⟩⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def productWeight {I : Type} [Fintype I] (μ : I → Law V) (x : I → V) : ℝ :=
  (Law.product μ).wt x
namespace Physical
variable [Fintype P] (a : Physical G W n k H J Q R T E f ρ τ P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev p := a.sampler.p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev pools := a.sampler.Q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supports : Supports G W.toFinset a.bank a.sampler.embed a.pools :=
  ⟨a.sampler.embedded, a.sampler.realizes, a.sampler.inside, a.sampler.disjoint, a.sampler.trace⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem p_mem : a.p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold p
  constructor <;> linarith [a.rpos,a.sampler.lo,a.sampler.hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def label (i : Fin k) : TagIndex J Q R T ⊕ Bool := .inr (a.full i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def orig := a.sampler.originals a.label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def originalPool (i : Fin k) := a.pools (.inr (a.full i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tags (_a : Physical G W n k H J Q R T E f ρ τ P) (i : Fin (T*J)) :
    Finset (TagIndex J Q R T ⊕ Bool) :=
  if h : i ∈ tails (T*J) ((T-R)*J) then
    univ.image (fun z : Fin Q => Sum.inl (⟨i,h⟩, z))
  else {.inr false}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tags_bulk (i : Fin (T*J)) (hi : i.val < (T-R)*J) :
    a.tags i = {.inr false} := by
  have h : i ∉ tails (T*J) ((T-R)*J) := fun hi' => (not_le.mpr hi) (mem_filter.mp hi').2
  simp [tags,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tags_tail (i : ↥(tails (T*J) ((T-R)*J))) :
    a.tags i.val = univ.image (fun z => Sum.inl (i,z)) := by
  simp [tags,i.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tags_ne (i : Fin (T*J)) : (a.tags i).Nonempty := by
  by_cases hi : i ∈ tails (T*J) ((T-R)*J)
  · rw [a.tags_tail ⟨i,hi⟩]
    exact ⟨.inl (⟨i,hi⟩,⟨0,a.qpos⟩), mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  · simp [tags,hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def senderPool (i : Fin (T*J)) := (a.tags i).biUnion a.pools
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def send := a.sampler.senders a.tags a.tags_ne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_support (x : Fin k → V) (hx : 0 < productWeight a.orig x) (i : Fin k) :
    x i ∈ a.pools (.inr (a.full i)) := a.sampler.original_support a.label x hx i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_support (s : Fin (T*J)) (y : V) (hy : 0 < (a.send s).wt y) :
    y ∈ a.senderPool s := mem_biUnion.mpr (a.sampler.sender_support a.tags a.tags_ne s y hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_ne (i : Fin k) : (a.originalPool i).Nonempty := a.sampler.ne _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_ne (s : Fin (T*J)) : (a.senderPool s).Nonempty :=
  TagBound.combined_nonempty a.sampler.ne (a.tags_ne s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_large (i : Fin k) : (n:ℝ) ^ (1-τ/256) ≤ ((a.originalPool i).card : ℝ) :=
  a.sampler.large _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_large (s : Fin (T*J)) : (n:ℝ) ^ (1-τ/256) ≤ ((a.senderPool s).card : ℝ) := by
  obtain ⟨t,ht⟩ := a.tags_ne s
  have h : a.pools t ⊆ a.senderPool s := fun x hx => mem_biUnion.mpr ⟨t,ht,hx⟩
  exact (a.sampler.large t).trans (by exact_mod_cast card_le_card h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_mem (i : Fin k) (y : V) (hy : 0 < (a.orig i).wt y) :
    y ∈ a.originalPool i := TagBound.draw_mem _ (a.original_ne i) _ hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_sender (s : Fin (T*J)) (i : Fin k) (y : V) (hy : 0 < (a.orig i).wt y) :
    |(a.send s).prob (G.Adj y) - a.p| ≤ (k:ℝ)^(-1/32:ℝ) := by
  have h := a.sampler.mean_sender a.tags a.tags_ne s (a.label i) y (a.original_mem i y hy)
  rw [TagBound.Sampler.mean_entry] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem concentration (block : Fin k → Fin J) {t η : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 < η)
    (hcost : 1/2 ≤ 1 - TagBound.cost k J (T*J) ((n:ℝ) ^ (1-τ/256))⁻¹ t
      (DirectScale.score C k - k * (k:ℝ)^(-1/32:ℝ)) η) :
    1/2 ≤ TagBound.probability a.orig (TagBound.GoodOriginal G (TagBound.blocks block)
      a.send a.p (DirectScale.score C k) η) := by
  have h := a.sampler.concentration a.label a.tags a.tags_ne (TagBound.blocks block)
    a.rpos.le (by positivity) ht ht' (DirectScale.score C k - k * (k:ℝ)^(-1/32:ℝ)) hη
  simp only [Fintype.card_fin, sub_add_cancel] at h
  exact hcost.trans h
end Physical
end
end Bounty.Regular82.Control
end SourceControlPhysical
section SourceUpdateSingle
namespace Bounty.Regular82.Control.Physical
open Selection RoundReplay Update DirectScale
open scoped Classical
noncomputable section
variable {V P : Type} [Fintype V] [Fintype P] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f : ℕ} {ρ τ F : ℝ}
  (a : Physical G W n k H J Q R T E f ρ τ P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Offers (j : 0 < J) (s : Fin (T*J)) (d : Bundle (Fin H) V) : Prop :=
  let O := TagBound.blocks (Schedule.cyclic (k:=k) j) (Schedule.cyclic j s)
  let m := Fintype.card (Marks ((T-R)*J) (Fin H) O s)
  let L := Real.exp (τ/4096*Real.log n)
  d.Sound a.p (ρ/100) (budget H (ρ/10)) (2*L) m k a.pools s ∧
  (∀ i : Fin k, d.Risk G m (a.orig i) (1/L^50)) ∧
  ∀ i : Fin (T*J), i.val < (T-R)*J → i < s → d.Risk G m (a.send i) (1/L^50)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Local (j : 0 < J) (F : ℝ) (s : Fin (T*J)) (x : Fin k → V) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (π : Law A) (d : A → Bundle (Fin H) V)
      (r : A → Fin H → Fin J → ℤ) (v : A → Fin k → ℤ),
    Spec.Single G a.orig (a.send s) (Schedule.cyclic j) (Schedule.cyclic j s) x
      a.p F (tolerance (ρ/100) J * H) π (fun b => (d b).kernel) r v ∧
    ∀ b, 0 < π.wt b → a.Offers j s (d b)
end
end Bounty.Regular82.Control.Physical
end SourceUpdateSingle
section SourceResidue
namespace Bounty.Regular82.Residue
open scoped Classical
open Finset
variable {m h : ℕ} [NeZero m] {X Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TwoPopular (A : Y → X → ZMod m) (D : Finset (Fin h → X)) (θ : ℝ) (y : Y) : Prop :=
  ∃ a b : ZMod m, a ≠ b ∧
    θ * D.card ≤ ((D.filter (fun t => ∑ i, A y (t i) = a)).card : ℝ) ∧
    θ * D.card ≤ ((D.filter (fun t => ∑ i, A y (t i) = b)).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem modal_of_failure (A : Y → X → ZMod m) (D : Finset (Fin h → X)) (θ : ℝ)
    (y : Y) (hθ₀ : 0 ≤ θ) (hbad : ¬TwoPopular A D θ y) :
    ∃ a : ZMod m,
      (1 - m * θ) * D.card ≤ ((D.filter (fun t => ∑ i, A y (t i) = a)).card : ℝ) := by
  let f : (Fin h → X) → ZMod m := fun t => ∑ i, A y (t i)
  let w : ZMod m → ℝ := fun z => (D.filter fun t => f t = z).card
  obtain ⟨a, -, ha⟩ := univ.exists_max_image w univ_nonempty
  have hb (b : ZMod m) : w b ≤ (if b = a then w a else 0) + θ * D.card := by
    have hθ : 0 ≤ θ * D.card := by positivity
    by_cases h : b = a
    · simp [h, hθ]
    · simp only [if_neg h, zero_add]
      by_contra! hh
      exact hbad ⟨b, a, h, hh.le, hh.le.trans (ha b (mem_univ _))⟩
  have hw : ∑ b, w b = D.card := by
    dsimp [w]
    exact_mod_cast card_eq_sum_card_fiberwise (fun t _ => mem_univ (f t)) |>.symm
  have hs := sum_le_sum (s := univ) (fun b _ => hb b)
  rw [hw, sum_add_distrib] at hs
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul] at hs
  refine ⟨a, ?_⟩
  change (1 - m * θ) * ↑D.card ≤ w a
  linarith
end Bounty.Regular82.Residue
end SourceResidue
section SourceRScaleWord
namespace Bounty.Regular82.Residue
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type} {m h : ℕ} [NeZero m] {θ γ : ℝ}
    {F : Y → X → Prop} {D : Finset (Fin h → X)} {y : Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem word_of_residue {a : ZMod m}
    (ha : θ * D.card ≤ ((D.filter (fun t =>
      ∑ j, (if F y (t j) then 1 else 0 : ZMod m) = a)).card : ℝ))
    (hγ : 0 < γ) (hc : 2^h * γ ≤ θ) (hD : D.Nonempty) :
    ∃ T : Finset (Fin h), (T.card : ZMod m) = a ∧
      γ * D.card ≤ ((D.filter (fun t => ∀ j, F y (t j) ↔ j ∈ T)).card : ℝ) := by
  let w (t : Fin h → X) := univ.filter (fun j => F y (t j))
  let R := D.filter fun t => ∑ j, (if F y (t j) then 1 else 0 : ZMod m) = a
  let fib (T : Finset (Fin h)) := R.filter fun t => w t = T
  have hh : (R.card : ℝ) = ∑ T, ((fib T).card : ℝ) := by
    dsimp [fib]
    exact_mod_cast card_eq_sum_card_fiberwise (s := R) (fun t _ => mem_univ (w t))
  have hp : 0 < γ * D.card := mul_pos hγ (by exact_mod_cast card_pos.mpr hD)
  obtain ⟨T,hT⟩ : ∃ T, γ * D.card ≤ ((fib T).card : ℝ) := by
    by_contra! hb
    have ht := sum_lt_sum_of_nonempty univ_nonempty (fun T _ => hb T)
    rw [← hh] at ht
    simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] at ht
    exact ht.not_ge ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans ha)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (fib T).card by exact_mod_cast hp.trans_le hT)
  obtain ⟨hr,he⟩ := mem_filter.mp ht
  refine ⟨T,?_,hT.trans ?_⟩
  · rw [← he]
    have ha' := (mem_filter.mp hr).2
    rw [← ha']
    simp [w, sum_boole]
  · have hs : fib T ⊆ D.filter (fun t => ∀ j, F y (t j) ↔ j ∈ T) := by
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨(mem_filter.mp hu).1, ?_⟩
      rw [← he]
      simp [w]
    exact_mod_cast card_le_card hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gap_of_counts {P : Finset (Fin h) → Prop} {a b : ℕ}
    (ha : Packet.count P a) (hb : Packet.count P b)
    (hne : (a : ZMod m) ≠ b) (hle : a ≤ b) :
    ∃ g k, ¬ m ∣ g ∧ Packet.count P k ∧ Packet.count P (k+g) := by
  refine ⟨b-a,a,?_,ha,by rwa [Nat.add_sub_of_le hle]⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero]
  exact Ne.symm hne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TwoPopular.gap
    (ht : TwoPopular (m := m) (fun y x => if F y x then 1 else 0) D θ y)
    (hγ : 0 < γ) (hc : 2^h * γ ≤ θ) (hD : D.Nonempty) :
    ∃ g a, ¬ m ∣ g ∧
      Packet.count (fun T => γ * D.card ≤
        ((D.filter (fun t => ∀ j, F y (t j) ↔ j ∈ T)).card : ℝ)) a ∧
      Packet.count (fun T => γ * D.card ≤
        ((D.filter (fun t => ∀ j, F y (t j) ↔ j ∈ T)).card : ℝ)) (a+g) := by
  obtain ⟨a,b,hne,ha,hb⟩ := ht
  obtain ⟨S,hS,hs⟩ := word_of_residue (F := F) ha hγ hc hD
  obtain ⟨T,hT,ht⟩ := word_of_residue (F := F) hb hγ hc hD
  have hh : (S.card : ZMod m) ≠ T.card := by rwa [hS,hT]
  rcases le_total S.card T.card with h | h
  · exact gap_of_counts ⟨S,hs,rfl⟩ ⟨T,ht,rfl⟩ hh h
  · exact gap_of_counts ⟨T,ht,rfl⟩ ⟨S,hs,rfl⟩ (Ne.symm hh) h
end
end Bounty.Regular82.Residue
end SourceRScaleWord
section SourceParityCells
namespace Bounty.Regular82
namespace Packet
open Selection Finset
open scoped Classical
noncomputable section
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
variable {F : Y → X → Prop} {A B t γ ρ δ θ L U ω : ℝ} {p r q M h : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def UniformOn {T : Type} [Fintype T] (μ : Law T) (D : Finset T) : Prop :=
  D.Nonempty ∧ ∀ E : T → Prop, μ.prob E = ((D.filter E).card : ℝ) / (D.card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UniformOn.given {T : Type} [Fintype T] {μ : Law T} {D : Finset T}
    (hd : UniformOn μ D) {C : T → Prop} (hc : 0 < μ.prob C) :
    UniformOn (μ.given C hc) (D.filter C) := by
  have hD : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hd.1
  have hp : 0 < ((D.filter C).card : ℝ) := by
    have hh := hc
    rw [hd.2, lt_div_iff₀ hD, zero_mul] at hh
    exact hh
  refine ⟨card_pos.mp (by exact_mod_cast hp), fun E => ?_⟩
  rw [Law.prob_given, hd.2, hd.2 C, filter_filter]
  field_simp
  congr 3
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem offer_given (F : Y → X → Prop) (μ : Law (I → X)) (γ : ℝ)
    {C : (I → X) → Prop} (hc : 0 < μ.prob C) (y : Y) :
    offer F μ γ C y = popular F (μ.given C hc) γ y := by
  ext W
  unfold popular offer
  rw [Law.prob_given, le_div_iff₀ hc]
  have he : (fun t : I → X => word F y t = W) =
      (fun t => ∀ j, F y (t j) ↔ j ∈ W) := by
    ext t
    simp [Finset.ext_iff, word]
  rw [show (fun t => C t ∧ word F y t = W) =
    (fun t => C t ∧ ∀ j, F y (t j) ↔ j ∈ W) from
      congrArg (fun f t => C t ∧ f t) he]
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UniformOn.popular {D : Finset (I → X)} {μ : Law (I → X)}
    (hd : UniformOn μ D) (F : Y → X → Prop) (γ : ℝ) (y : Y) :
    Packet.popular F μ γ y = (fun W => γ * D.card ≤
      ((D.filter fun t => ∀ j, F y (t j) ↔ j ∈ W).card : ℝ)) := by
  have hD : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hd.1
  ext W
  unfold Packet.popular
  rw [hd.2, le_div_iff₀ hD]
  simp [Finset.ext_iff, word]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_card_bound (ν : Law Y) (hω : ∀ y, ν.wt y ≤ ω) (E : Y → Prop) :
    ν.prob E ≤ ((univ.filter E).card : ℝ) * ω := by
  have hu : ν.prob E = ∑ y ∈ univ.filter E, ν.wt y := by
    simp [Law.prob, Law.mean, sum_filter]
  rw [hu]
  simpa using sum_le_sum (s := univ.filter E) fun y _ => hω y
variable [Nonempty X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Controlled.given {μ : Law (I → X)} (h : Controlled μ p A B)
    {C : (I → X) → Prop} (ht : 0 < t) (hc : t ≤ μ.prob C) :
    Controlled (μ.given C (ht.trans_le hc)) p (A / t) (B / t) := by
  have h' (E : (I → X) → Prop) (a : ℝ) (he : μ.prob E ≤ a * (productLaw I X).prob E) :
      (μ.given C (ht.trans_le hc)).prob E ≤ a / t * (productLaw I X).prob E := by
    refine (μ.given_bound C (ht.trans_le hc) E).trans ?_
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_left (μ.prob_nonneg E) ht hc).trans
      (div_le_div_of_nonneg_right he ht.le)
  exact ⟨fun T hT E hE => h' E A (h.1 T hT E hE), fun E => h' E B (h.2 E)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UniformOn.density {D : Finset (I → X)} {μ : Law (I → X)}
    (hd : UniformOn μ D) (hc : Controlled μ p A B) (hb : 0 < B) :
    (1 / B) * (Fintype.card X : ℝ)^Fintype.card I ≤ (D.card : ℝ) := by
  let E := fun t => t ∈ D
  have hD : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hd.1
  have hE : μ.prob E = 1 := by rw [hd.2]; simp [E, hD.ne']
  have hp : (productLaw I X).prob E =
      (D.card : ℝ) / (Fintype.card X : ℝ)^Fintype.card I := by
    simp only [productLaw, Law.prob, Law.mean, Law.product, Law.uniform, prod_const,
      card_univ, ← mul_sum, ← sum_filter]
    simp [div_eq_mul_inv, mul_comm, inv_pow, E]
    have hfilt : (Finset.univ : Finset (I → X)).filter (fun x => x ∈ D) = D := by
      ext x
      simp
    calc
      _ = ∑ x : I → X, if x ∈ D then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ D
        · simp only [E, hx, ite_true]
        · simp only [E, hx, ite_false]
      _ = _ := (Finset.sum_boole (R := ℝ) (fun x : I → X => x ∈ D) Finset.univ).trans
        (congrArg (fun s : Finset (I → X) => (s.card : ℝ)) hfilt)
  have h := hc.2 E
  rw [hE,hp,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb, mul_comm (D.card : ℝ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ResidueBound (F : Y → X → Prop) (h q M : ℕ) (γ t B θ U : ℝ) : Prop :=
  ∀ hq : Nat.Prime q, q ≤ M →
    letI : NeZero q := ⟨hq.ne_zero⟩
    2^h * γ ≤ θ ∧
    ∀ D : Finset (Fin h → X), D.Nonempty →
      (t/B) * (Fintype.card X : ℝ)^h ≤ D.card →
      ((univ.filter fun y => ¬Residue.TwoPopular (m := q)
        (fun y x => if F y x then 1 else 0) D θ y).card : ℝ) ≤ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ModularBound (F : Y → X → Prop) (I : Type) [Fintype I] (q M : ℕ)
    (γ t B U : ℝ) : Prop :=
  ∀ D : Finset (I → X), D.Nonempty →
    (t/B) * (Fintype.card X : ℝ)^Fintype.card I ≤ D.card →
    ((univ.filter fun y => ¬(Nat.Prime q → q ≤ M →
      ∃ g k, ¬q ∣ g ∧
        count (fun W => γ * D.card ≤
          ((D.filter fun a => ∀ j, F y (a j) ↔ j ∈ W).card : ℝ)) k ∧
        count (fun W => γ * D.card ≤
          ((D.filter fun a => ∀ j, F y (a j) ↔ j ∈ W).card : ℝ)) (k+g))).card : ℝ) ≤ U
end
end Packet
end Bounty.Regular82
end SourceParityCells
section SourcePacketScale
namespace Bounty.Regular82.Packet
open Real
noncomputable section
variable {h r : ℕ} {L B σ ρ γ ζ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_power (h : ℕ) : (2:ℝ)^h = exp ((h:ℝ)*log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_mass (hL : 0 ≤ L) (hr : 2 * (B + 1) + 8 ≤ r)
    (hs : ((h : ℝ) + 2) * log 2 ≤ 3 * L / 8) :
    (2:ℝ)^h * ((exp (L/16)/exp (-(L/16)))*exp (-(L/2)) +
      (exp (B*L)/exp (-(L/16))) * exp (-(L/2))^(r+1)) ≤ 1/2 := by
  have he : exp (-(2 * log 2)) = 1/4 := by
    rw [exp_neg, two_mul, exp_add, exp_log (by norm_num)]
    norm_num
  rw [mul_add, two_power, ← exp_sub, ← exp_sub, ← exp_nat_mul, Nat.cast_succ,
    ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  refine le_trans (b := exp (-(2 * log 2)) + exp (-(2 * log 2))) ?_ (by rw [he]; norm_num)
  apply add_le_add
  · rw [exp_le_exp]
    linarith only [hs]
  · rw [exp_le_exp]
    linarith only [hs, hL, mul_le_mul_of_nonneg_right hr hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_exception (hs : 2*(h:ℝ)*log 2 ≤ σ*L/24) :
    ((2:ℝ)^h)^2 * exp ((1-σ/6)*L) ≤ exp ((1-σ/8)*L) := by
  rw [two_power, sq, ← exp_add, ← exp_add, exp_le_exp]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_gamma (hρ : 0 < ρ) (hg : γ ≤ (ρ/2)^h/4) :
    (2:ℝ)^h*γ < ρ^h/2 := by
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^h)).trans_lt ?_
  rw [← mul_div_assoc, ← mul_pow, show 2 * (ρ/2) = ρ by ring]
  linarith [pow_pos hρ h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_rich_threshold {n : ℕ} (hn : 0 < n) (hρ : 0 < ρ)
    (hL : L = log n) (hsmall : (h:ℝ) * (-log ρ) ≤ 5 * σ * L / 6) :
    (n : ℝ) ^ (1-σ) ≤ ρ^h * exp ((1-σ/6)*L) := by
  have he : ρ^h = exp ((h:ℝ) * log ρ) := by rw [exp_nat_mul,exp_log hρ]
  rw [he, ← exp_add, Real.rpow_def_of_pos (by positivity), ← hL, exp_le_exp]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_sender_pool {n s : ℕ} {τ : ℝ} (hn : 0 < n) (hL : L = log n)
    (hτ : τ ≤ 1) (hs : exp ((1-τ/256)*L) ≤ s) :
    (n:ℝ) ^ (1/8 : ℝ) ≤ exp (-(L/2)) * s := by
  have hpos : 0 ≤ L := by
    rw [hL]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
  rw [← exp_add, Real.rpow_def_of_pos (by positivity), ← hL, exp_le_exp]
  linarith only [hpos, mul_le_mul_of_nonneg_right hτ hpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_terminal {n p : ℕ} (hg : 0 < γ)
    (hc : (n:ℝ)*p*log (1/γ) ≤ ζ*L) :
    exp (-(ζ*L)) ≤ γ^(n*p) := by
  have he : γ^(n*p) = exp (((n*p:ℕ):ℝ)*log γ) := by rw [exp_nat_mul,exp_log hg]
  rw [he, Nat.cast_mul, exp_le_exp]
  rw [one_div, log_inv] at hc
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_restriction (hL : 0 ≤ L) (hζ : ζ ≤ 1/16) :
    exp (-(L/16)) ≤ exp (-(ζ*L)) := by
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hζ hL]
end
end Bounty.Regular82.Packet
end SourcePacketScale
section SourceParityPriority
namespace Bounty.Regular82
namespace Packet
open Selection Finset Real
open scoped Classical
noncomputable section
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
    {F : Y → X → Prop} {A B t γ L U ω : ℝ} {p r q M : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PriorityBound (F : Y → X → Prop) (I : Type) [Fintype I] (p r : ℕ)
    (γ t A B U : ℝ) : Prop :=
  ∀ μ : Law (I → X), Controlled μ p (A/t) (B/t) →
    ((univ.filter fun y => ¬Approx p r (popular F μ γ y)).card : ℝ) ≤ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem modular_exception (μ : Law (I → X)) {D : Finset (I → X)}
    (hd : UniformOn μ D) (hc : Controlled μ p A (B/t)) (ht : 0 < t)
    (hb : 0 < B) (hm : ModularBound F I q M γ t B U) :
    ((univ.filter fun y => ¬ (Nat.Prime q → q ≤ M →
      ∃ g k, ¬q ∣ g ∧ count (popular F μ γ y) k ∧ count (popular F μ γ y) (k+g))).card : ℝ) ≤ U := by
  have hden := hd.density hc (div_pos hb ht)
  rw [one_div, inv_div] at hden
  simp_rw [hd.popular F γ]
  exact hm D hd.1 hden
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_card_bound_dec (ν : Law Y) (hω : ∀ y, ν.wt y ≤ ω)
    (E : Y → Prop) [DecidablePred E] :
    ν.prob E ≤ ((univ.filter E).card : ℝ) * ω := by
  refine (prob_card_bound ν hω E).trans_eq ?_
  congr 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_history (μ : Law (I → X)) {D : Finset (I → X)}
    (hd : UniformOn μ D) (hctrl : Controlled μ p A B) (ht : 0 < t)
    (hb : 0 < B) (hm : ModularBound F I q M γ t B U)
    (hs : PriorityBound F I p r γ t A B U)
    (C : (I → X) → Prop) (hc : t ≤ μ.prob C)
    (ν : Law Y) (hω : 0 ≤ ω) (hw : ∀ y, ν.wt y ≤ ω) :
    ν.prob (fun y => ¬goodBits F μ γ C p r q M y) ≤ 2 * U * ω := by
  let μ' := μ.given C (ht.trans_le hc)
  let a := fun y => ¬Approx p r (popular F μ' γ y)
  let b := fun y => ¬(Nat.Prime q → q ≤ M → ∃ g k,
    ¬q ∣ g ∧ count (popular F μ' γ y) k ∧ count (popular F μ' γ y) (k+g))
  have hnew := hctrl.given ht hc
  have hp : ((univ.filter a).card : ℝ) ≤ U := hs μ' hnew
  have hr : ((univ.filter b).card : ℝ) ≤ U :=
    modular_exception μ' (hd.given (ht.trans_le hc)) hnew ht hb hm
  rw [two_mul, add_mul]
  refine le_trans ?_ ((ν.prob_or a b).trans (add_le_add
    ((prob_card_bound_dec ν hw a).trans (mul_le_mul_of_nonneg_right hp hω))
    ((prob_card_bound_dec ν hw b).trans (mul_le_mul_of_nonneg_right hr hω))))
  refine ν.prob_mono fun y hy => ?_
  unfold goodBits at hy
  rw [offer_given F μ γ (ht.trans_le hc)] at hy
  exact not_and_or.mp hy
variable {n H : ℕ} {τ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cellCost (L τ : ℝ) : ℝ := 2 * exp ((1-τ/32)*L) * exp (-((1-τ/256)*L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cellCost_pos (L τ : ℝ) : 0 < cellCost L τ := by
  unfold cellCost
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Window (n H : ℕ) (L τ γ : ℝ) : Prop where
  nonneg : 0 ≤ L
  tau : τ ≤ 1
  pos : 0 < γ
  one : γ ≤ 1
  width : 0 < H
  cells : (n:ℝ)*H*log 2 ≤ τ/4096*L
  cost : (n:ℝ)*H*log (1/γ) ≤ τ/4096*L
  room : 2 * (H:ℝ) ≤ exp (61*(τ/4096)*L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Window.viable (hw : Window n H L τ γ) (a : Fin n) :
    exp (-(L/16)) ≤ γ^a.val := by
  refine (scaled_restriction hw.nonneg (show τ/4096 ≤ 1/16 by linarith [hw.tau])).trans ?_
  refine (scaled_terminal hw.pos hw.cost).trans ?_
  exact pow_le_pow_of_le_one hw.pos.le hw.one
    (a.isLt.le.trans (Nat.le_mul_of_pos_right n hw.width))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Window.union {P : Type} [Fintype P] {J : P → Type} [∀ i, Fintype (J i)]
    (hw : Window n H L τ γ) (hp : Fintype.card P ≤ H)
    (hj : ∀ i, Fintype.card (J i) ≤ H) :
    testsCost J n (fun _ => cellCost L τ) ≤ exp (-50 * (τ/4096) * L) := by
  have hh : (2:ℝ)^(n*H) ≤ exp (τ/4096*L) := by
    have he : (2:ℝ)^(n*H) = exp (((n*H:ℕ):ℝ)*log 2) := by
      rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
    rw [he, Nat.cast_mul, exp_le_exp]
    exact hw.cells
  have hH : 2 * (Fintype.card P : ℝ) ≤ exp (61*(τ/4096)*L) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by norm_num : (0:ℝ) ≤ 2)).trans hw.room
  refine (cost_bound H hj n (fun _ => cellCost L τ) (cellCost L τ)
    (fun _ => (cellCost_pos _ _).le) (fun _ => le_rfl)).trans ?_
  unfold cellCost
  calc
    _ = (2 * (Fintype.card P : ℝ) * (2:ℝ)^(n*H)) *
        (exp ((1-τ/32)*L) * exp (-((1-τ/256)*L))) := by ring
    _ ≤ (exp (61*(τ/4096)*L) * exp (τ/4096*L)) *
        (exp ((1-τ/32)*L) * exp (-((1-τ/256)*L))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hH hh (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Ready (F : Y → X → Prop) (μ : Law (I → X))
    (p r q M : ℕ) (γ L τ B : ℝ) : Prop where
  family : ∃ D, UniformOn μ D
  control : Controlled μ p (exp (L/16)) (exp (B*L))
  modular : ModularBound F I q M γ (exp (-(L/16))) (exp (B*L)) (exp ((1-τ/32)*L))
  priority : PriorityBound F I p r γ (exp (-(L/16))) (exp (L/16)) (exp (B*L))
    (exp ((1-τ/32)*L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ready.charge {μ : Law (I → X)} (h : Ready F μ p r q M γ L τ B)
    (hw : Window n H L τ γ) (ν : Law Y) (hν : ∀ y, ν.wt y ≤ exp (-((1-τ/256)*L)))
    (a : Fin n) (C : (I → X) → Prop) (hc : γ^a.val ≤ μ.prob C) :
    ν.prob (fun y => ¬goodBits F μ γ C p r q M y) ≤ cellCost L τ := by
  obtain ⟨D,hd⟩ := h.family
  exact one_history μ hd h.control (exp_pos _) (exp_pos _) h.modular h.priority C
    ((hw.viable a).trans hc) ν (exp_pos _).le hν
end
end Packet
end Bounty.Regular82
end SourceParityPriority
section SourceParityGap
namespace Bounty.Regular82
namespace Packet
open Finset
open scoped Classical
noncomputable section
variable {I X Y : Type} {F : Y → X → Prop} {h q M : ℕ} {γ t B θ U : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pullTuple (e : Fin h ≃ I) (X : Type) : (I → X) ↪ (Fin h → X) where
  toFun a k := a (e k)
  inj' := by
    intro a b hab
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun hab k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_of_pull [Fintype I] {y : Y} {D : Finset (I → X)} (e : Fin h ≃ I) {k : ℕ}
    (hc : count (fun W => γ * (D.map (pullTuple e X)).card ≤
      (((D.map (pullTuple e X)).filter fun a => ∀ j, F y (a j) ↔ j ∈ W).card : ℝ)) k) :
    count (fun W => γ * D.card ≤
      ((D.filter fun a => ∀ j, F y (a j) ↔ j ∈ W).card : ℝ)) k := by
  obtain ⟨W,hw,hk⟩ := hc
  refine ⟨W.map e.toEmbedding, ?_, by simpa using hk⟩
  rw [card_map, filter_map, card_map] at hw
  refine hw.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro a ha
  obtain ⟨ha,hall⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha, fun i => ?_⟩
  rw [mem_map_equiv]
  change (∀ j, F y (a (e j)) ↔ j ∈ W) at hall
  simpa only [Equiv.apply_symm_apply] using hall (e.symm i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ResidueBound.modular [Fintype I] [Fintype X] [Fintype Y]
    (hm : ResidueBound F h q M γ t B θ U) (hg : 0 < γ) (hU : 0 ≤ U)
    (e : Fin h ≃ I) : ModularBound F I q M γ t B U := by
  intro D hd hden
  by_cases hq : Nat.Prime q ∧ q ≤ M
  · have : NeZero q := ⟨hq.1.ne_zero⟩
    obtain ⟨hγ,hbound⟩ := hm hq.1 hq.2
    have hd' : (D.map (pullTuple e X)).Nonempty := hd.map
    have hsize : (t/B) * (Fintype.card X : ℝ)^h ≤ (D.map (pullTuple e X)).card := by
      rw [← Fintype.card_congr e, Fintype.card_fin] at hden
      rwa [card_map]
    refine le_trans ?_ (hbound _ hd' hsize)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, fun hy' => ?_⟩
    obtain ⟨g,k,hg',ha,hb⟩ := Residue.TwoPopular.gap (m := q) (F := F)
      (D := D.map (pullTuple e X)) (θ := θ) (y := y) hy' hg hγ hd'
    apply (mem_filter.mp hy).2
    intro _ _
    refine ⟨g,k,hg',?_,?_⟩
    · exact count_of_pull (F := F) (D := D) (y := y) e ha
    · exact count_of_pull (F := F) (D := D) (y := y) e hb
  · have he : ¬Nat.Prime q ∨ ¬q ≤ M := not_and_or.mp hq
    rcases he with he | he <;> simpa [he] using hU
end
end Packet
end Bounty.Regular82
end SourceParityGap
section SourcePacketGamma
namespace Bounty.Regular82.Packet
open Real Filter Finset DirectScale
open scoped Classical
noncomputable section
variable {ρ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_cost {J : Type} [Fintype J] (t : J → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ C : ℝ, 0 ≤ C →
      exp (-(B+C)) ≤ exp (-C) ∧ ∀ i, exp (-(B+C)) ≤ t i := by
  let f := fun i => |log (t i)|
  let B := ∑ i, f i
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B,hb,?_⟩
  intro C hc
  refine ⟨exp_le_exp.mpr (by linarith),?_⟩
  intro i
  have h : -log (t i) ≤ B :=
    (neg_le_abs _).trans (single_le_sum (f := f) (fun _ _ => abs_nonneg _) (mem_univ i))
  exact (exp_le_exp.mpr (show -(B+C) ≤ log (t i) by linarith)).trans_eq (exp_log (ht i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_priority_cost {D σ : ℝ → ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hd : Tiny D) (hs : Tiny fun L => (σ L)⁻¹)
    (hp : ∀ᶠ L in atTop, 0 < σ L) :
    ∀ᶠ L in atTop, ∀ h : ℕ, (h:ℝ) ≤ D L →
      ((h:ℝ) + 2) * log 2 ≤ 3 * L / 8 ∧
      2*(h:ℝ)*log 2 ≤ σ L * L/24 ∧
      (h:ℝ)*(-log ρ) ≤ 5*σ L*L/6 := by
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hn : 0 ≤ -log ρ := neg_nonneg.mpr (log_nonpos hρ.le hρ')
  have ha := (hd.add (Tiny.const (by norm_num : (0:ℝ) ≤ 2))).mul
    (Tiny.const (show 0 ≤ 8*log 2 by positivity))
  have hb := (hd.mul (Tiny.const (show 0 ≤ 48*log 2 by positivity))).mul hs
  have hc := (hd.mul (Tiny.const (show 0 ≤ 6*(-log ρ) by positivity))).mul hs
  filter_upwards [ha 1 one_pos, hb 1 one_pos, hc 1 one_pos, hp,
    eventually_ge_atTop (0:ℝ)] with L a b c sp hl
  intro h hh
  have au := a.2
  have bu := b.2
  have cu := c.2
  rw [rpow_one] at au
  rw [rpow_one, ← div_eq_mul_inv, div_le_iff₀ sp] at bu cu
  have hlog := mul_le_mul_of_nonneg_right hh h2
  refine ⟨by linarith only [hl,au,hlog], by linarith only [bu,hlog], ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hh hn,cu,mul_nonneg sp.le hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_sender_pool5 {n s : ℕ} {L τ : ℝ} (hn : 0 < n) (hL : L = log n)
    (hτ : τ ≤ 1) (hs : exp ((1-τ/256)*L) ≤ s) :
    (n:ℝ) ^ (1/5 : ℝ) ≤ exp (-(L/2)) * s := by
  have hpos : 0 ≤ L := by
    rw [hL]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
  rw [← exp_add, Real.rpow_def_of_pos (by positivity), ← hL, exp_le_exp]
  linarith only [hpos, mul_le_mul_of_nonneg_right hτ hpos]
section Rich5
variable {X Y V : Type} [Fintype X] [Nonempty X] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich5_split {G : SimpleGraph V} {R : Set V} {ρ σ L δ : ℝ}
    (h : Pool.Rich5 G R ρ σ) (f : X ↪ V) (g : Y ↪ V)
    (hf : ∀ x, f x ∈ R) (hg : ∀ y, g y ∈ R)
    (hL : (R.ncard : ℝ) ^ (1-σ) ≤ L)
    (hδ : (R.ncard : ℝ) ^ (1/5 : ℝ) ≤ δ * Fintype.card X) :
    Split (fun y x => G.Adj (g y) (f x)) ρ L δ := by
  intro W hw b
  have hsub : (W.map g : Set V) ⊆ R := by
    intro v hv
    obtain ⟨y, _, rfl⟩ := mem_map.mp hv
    exact hg y
  have hh := h (W.map g) hsub (by rw [Set.ncard_coe_finset, card_map]; exact hL.trans hw)
  rw [Set.ncard_coe_finset, card_map] at hh
  let A := fun y x => G.Adj (g y) (f x)
  let B := univ.filter (fun x => ((clipped A W x b).card : ℝ) < ρ * W.card)
  have hb : (B.map f : Set V) ⊆ {v | v ∈ R ∧
      ((degIn G (W.map g) v : ℝ) < ρ * W.card ∨
        (W.card : ℝ) - degIn G (W.map g) v < ρ * W.card)} := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    refine ⟨hf x, ?_⟩
    rw [mark_degree G f g W x]
    have hbad := (mem_filter.mp hx).2
    by_cases hc : b
    · left
      simpa [clipped, A, hc] using hbad
    · right
      have he : (clipped A W x b).card + (W.filter (fun y => G.Adj (g y) (f x))).card =
          W.card := by
        simpa [clipped, A, hc, add_comm] using
          card_filter_add_card_filter_not (s := W) (fun y => G.Adj (g y) (f x))
      have he' : ((clipped A W x b).card : ℝ) + (W.filter (fun y => G.Adj (g y) (f x))).card =
          W.card := by exact_mod_cast he
      linarith
  have hcard := Set.ncard_le_ncard hb
  rw [Set.ncard_coe_finset, card_map] at hcard
  rw [Selection.Law.prob_uniform, div_le_iff₀ (by positivity : 0 < (Fintype.card X : ℝ))]
  exact (Nat.cast_le.mpr hcard).trans (hh.trans hδ)
end Rich5
open Selection
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_exception {X Y V I : Type} [Fintype X] [Fintype Y] [Fintype V]
    [Fintype I] [Nonempty X]
    {G : SimpleGraph V} {R : Set V} {σ τ L B γ : ℝ} {p r : ℕ}
    (h : Pool.Rich5 G R ρ σ) (f : X ↪ V) (g : Y ↪ V)
    (hf : ∀ x, f x ∈ R) (hg : ∀ y, g y ∈ R)
    (hn : 0 < R.ncard) (hL : L = log R.ncard)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : τ ≤ 1)
    (hpool : exp ((1-τ/256)*L) ≤ Fintype.card X)
    (hr : 2 * (B+1) + 8 ≤ r) (hγ : 0 ≤ γ)
    (hsmall : 2^Fintype.card I * γ < ρ^Fintype.card I / 2)
    (hs : ((Fintype.card I : ℝ) + 2)*log 2 ≤ 3*L/8)
    (he : 2*(Fintype.card I : ℝ)*log 2 ≤ σ*L/24)
    (hw : (Fintype.card I : ℝ) * (-log ρ) ≤ 5*σ*L/6)
    (μ : Law (I → X)) (hc : Controlled μ p
      (exp (L/16)/exp (-(L/16))) (exp (B*L)/exp (-(L/16)))) :
    ((univ.filter fun y =>
      ¬Approx p r (popular (fun y x => G.Adj (f x) (g y)) μ γ y)).card : ℝ) ≤
      exp ((1-σ/8)*L) := by
  have hpos : 0 ≤ L := by
    rw [hL]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ R.ncard from hn))
  have hsplit := rich5_split h f g hf hg (scaled_rich_threshold hn hρ hL hw)
    (scaled_sender_pool5 hn hL hτ hpool)
  have hsymm : (fun y x => G.Adj (g y) (f x)) = (fun y x => G.Adj (f x) (g y)) := by
    funext y x
    exact propext (G.adj_comm _ _)
  rw [hsymm] at hsplit
  have hδ : exp (-(L/2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact (packet_exception μ hc (by positivity) (by positivity) hρ.le hρ'
    (exp_pos _).le hδ hγ hsmall (scaled_mass hpos hr hs) (exp_pos _) hsplit).trans
      (scaled_exception he)
end
end Bounty.Regular82.Packet
end SourcePacketGamma
section SourceParityGraph
namespace Bounty.Regular82
namespace Packet
open Selection Real Finset
open scoped Classical
noncomputable section
variable {X Y V I : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype I]
    {γ B L τ σ ρ θ : ℝ} {p q r M : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ModularBound.of_residue {F : Y → X → Prop} {n : ℕ}
    (hn : 0 < n) (hL : L = log n) (hg : 0 < γ)
    (h : ResidueBound F (Fintype.card I) q M γ
      ((n:ℝ)^(-(1/16:ℝ))) ((n:ℝ)^B) θ ((n:ℝ)^(1-τ/32))) :
    ModularBound F I q M γ (exp (-(L/16))) (exp (B*L)) (exp ((1-τ/32)*L)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ)^(-(1/16:ℝ)) = exp (-(L/16)) := by
    rw [Real.rpow_def_of_pos hn', hL]
    congr 1
    ring
  have hb : (n:ℝ)^B = exp (B*L) := by rw [Real.rpow_def_of_pos hn', hL, mul_comm]
  have hu : (n:ℝ)^(1-τ/32) = exp ((1-τ/32)*L) := by
    rw [Real.rpow_def_of_pos hn', hL, mul_comm]
  rw [ht,hb,hu] at h
  exact h.modular hg (exp_pos _).le (Fintype.equivFin I).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ModularBound.untagged {F : Y → X → Prop} (hq : ¬Nat.Prime q) :
    ModularBound F I q M γ (exp (-(L/16))) (exp (B*L)) (exp ((1-τ/32)*L)) := by
  intro D _ _
  simpa [hq] using (exp_pos ((1-τ/32)*L)).le
variable [Nonempty X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PriorityBound.of_graph {G : SimpleGraph V} {R : Set V}
    (h : Pool.Rich5 G R ρ σ) (f : X ↪ V) (g : Y ↪ V)
    (hf : ∀ x, f x ∈ R) (hg : ∀ y, g y ∈ R)
    (hn : 0 < R.ncard) (hL : L = log R.ncard)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : τ ≤ 1) (hτσ : τ ≤ σ) (hσ : 0 ≤ σ)
    (hpool : exp ((1-τ/256)*L) ≤ Fintype.card X)
    (hr : 2 * (B+1) + 8 ≤ r) (hγ : 0 ≤ γ)
    (hsmall : 2^Fintype.card I * γ < ρ^Fintype.card I / 2)
    (hs : ((Fintype.card I : ℝ) + 2)*log 2 ≤ 3*L/8)
    (he : 2*(Fintype.card I : ℝ)*log 2 ≤ σ*L/24)
    (hw : (Fintype.card I : ℝ) * (-log ρ) ≤ 5*σ*L/6) :
    PriorityBound (fun y x => G.Adj (f x) (g y)) I p r γ (exp (-(L/16)))
      (exp (L/16)) (exp (B*L)) (exp ((1-τ/32)*L)) := by
  intro μ hc
  refine (graph_exception h f g hf hg hn hL hρ hρ' hτ hpool hr hγ hsmall hs he hw μ hc).trans ?_
  have hpos : 0 ≤ L := by
    rw [hL]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ R.ncard from hn))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hpos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Controlled.weaken {μ : Law (I → X)} {A B A' B' : ℝ}
    (hc : Controlled μ p A B) (ha : A ≤ A') (hb : B ≤ B') :
    Controlled μ p A' B' := by
  exact ⟨fun T ht E hE => (hc.1 T ht E hE).trans
      (mul_le_mul_of_nonneg_right ha (Law.prob_nonneg _ _)),
    fun E => (hc.2 E).trans (mul_le_mul_of_nonneg_right hb (Law.prob_nonneg _ _))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ready.of_selection {W Z Q K S : Type} [Fintype W] [Fintype K] [Fintype S]
    {J : K → Type} [∀ l, Fintype (J l)] {F : Y → X → Prop}
    {adj : W → X → Prop} {block : W → Z} {tag : X → Q} {d : ℕ}
    {δ D κ C hit repeatCost : ℝ} {piLaw : Law K} {spec : K → Law S}
    {base : ∀ l, S → Law (J l → X)}
    (h : OnePacket adj block tag d p δ D κ C hit repeatCost piLaw spec base)
    (l : K) (s : S) (hs : 0 < (spec l).wt s)
    (ha : D ≤ exp (L/16)) (hb : 1/δ ≤ exp (B*L))
    (hm : ModularBound F (J l) q M γ (exp (-(L/16))) (exp (B*L)) (exp ((1-τ/32)*L)))
    (hp : PriorityBound F (J l) p r γ (exp (-(L/16))) (exp (L/16)) (exp (B*L))
      (exp ((1-τ/32)*L))) :
    Ready F (base l s) p r q M γ L τ B := by
  obtain ⟨D',hD,hf⟩ := h.flat l s hs
  exact ⟨⟨D',hD,hf⟩, (h.controlled l s hs).weaken ha hb, hm, hp⟩
end
end Packet
end Bounty.Regular82
end SourceParityGraph
section SourceParityCharge
namespace Bounty.Regular82
open Selection Finset Real
open scoped Classical
noncomputable section
namespace Packet
variable {N B n H M : ℕ} {X T V Y P Z : Type}
  [Fintype T] [Nonempty T] [Fintype Y] [Fintype V] [Fintype P]
  {J : P → Type} [∀ i, Fintype (J i)] {L τ γ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Certified (F : V → T → Prop) (g : Y → V) (μ : ∀ i, Law (J i → T))
    (p r tag : P → ℕ) (M n H : ℕ) (γ L τ : ℝ) (b : P → ℝ) : Prop where
  window : Window n H L τ γ
  number : Fintype.card P ≤ H
  lengths : ∀ i, Fintype.card (J i) ≤ H
  ready : ∀ i, Ready (fun y x => F (g y) x) (μ i) (p i) (r i) (tag i) M γ L τ (b i)
variable {F : V → T → Prop} {g : Y → V} {μ : ∀ i, Law (J i → T)}
  {p r tag : P → ℕ} {b : P → ℝ} {O : Finset X} {s : Fin N}
  (h : Certified F g μ p r tag M n H γ L τ b)
include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Certified.cost :
    testsCost J n (fun _ => cellCost L τ) ≤ 1 / exp (τ/4096*L) ^ 50 := by
  refine (h.window.union h.number h.lengths).trans_eq ?_
  rw [one_div, ← exp_nat_mul, ← exp_neg]
  congr 1
  push_cast
  ring
variable (ν : Law Y) (hν : ∀ y, ν.wt y ≤ exp (-((1-τ/256)*L)))
include h hν in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Certified.charge (a : Fin n) (i : P) (C : (J i → T) → Prop)
    (hc : γ^a.val ≤ (μ i).prob C) :
    (ν.map g).prob (fun y => ¬ goodBits F (μ i) γ C (p i) (r i) (tag i) M y) ≤ cellCost L τ := by
  rw [Law.prob_map]
  exact (h.ready i).charge h.window ν hν a C hc
variable (e : Fin n ≃ Update.Marks B Z O s) (he : Update.timeOrder e) (x : X → V)
include h hν he in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Certified.owner (j : ↥O) :
    (ν.map g).prob (fun y =>
      Update.ownerFailed F μ p r tag γ M e (Function.update x j.val y) j) ≤
      1 / exp (τ/4096*L) ^ 50 := by
  refine le_trans ?_ h.cost
  exact Update.ownerFailed_marks F μ p r tag γ M e x he (ν.map g)
    (fun _ => cellCost L τ) (fun _ => (cellCost_pos L τ).le) (h.charge ν hν) j
include h hν he in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Certified.bulk {i : Fin N} (hi : i.val < B) (his : i < s)
    (w : Fin N → Z → V) (z : Z) (t : Z → V) :
    (ν.map g).prob (fun y =>
      Update.bulkFailed F μ p r tag γ M e x i w z (Function.update t z y)) ≤
      1 / exp (τ/4096*L) ^ 50 := by
  refine le_trans ?_ h.cost
  exact Update.bulkFailed_marks F μ p r tag γ M e x he (ν.map g)
    (fun _ => cellCost L τ) (fun _ => (cellCost_pos L τ).le) (h.charge ν hν) hi his w z t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_mark [Nonempty Y] (hY : exp ((1-τ/256)*L) ≤ Fintype.card Y) (y : Y) :
    (Law.uniform Y).wt y ≤ exp (-((1-τ/256)*L)) := by
  rw [exp_neg]
  simpa [Law.uniform, one_div] using one_div_le_one_div_of_le (exp_pos _) hY
end Packet
end
end Bounty.Regular82
end SourceParityCharge
section SourceParityWindow
namespace Bounty.Regular82
namespace Packet
open Selection Real Filter DirectScale
open scoped Classical
noncomputable section
variable {L τ ρ w C : ℝ} {k H J Q R T E f n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_window_room {H : ℝ → ℕ} {τ : ℝ → ℝ}
    (hh : Small H) (ht : Tiny (fun L => (τ L)⁻¹)) (ht' : ∀ᶠ L in atTop, 0 < τ L) :
    ∀ᶠ L in atTop, 2 * (H L : ℝ) ≤ exp (61*(τ L/4096)*L) := by
  have hz := (Tiny.const (show (0:ℝ) ≤ 4096 by norm_num)).mul ht
  have hz' : ∀ᶠ L in atTop, 0 < 4096*(τ L)⁻¹ := by
    filter_upwards [ht'] with L h
    positivity
  have h := (Tiny.const (show (0:ℝ) ≤ 2 by norm_num)).mul hh.tiny
  filter_upwards [tiny_cost h hz hz', ht', eventually_ge_atTop (0:ℝ)] with L hL htL hl
  rw [mul_inv_rev, inv_inv, ← div_eq_mul_inv] at hL
  linarith [Real.add_one_le_exp (61*(τ L/4096)*L), mul_nonneg htL.le hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Window.of_cost (hw : 0 ≤ w) (hl : 0 ≤ L) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hh : 0 < H) (hr : 2 * (H:ℝ) ≤ exp (61*(τ/4096)*L))
    (hn : (n:ℝ) ≤ (denominator (4096*τ⁻¹) H w)⁻¹ * L) :
    Window n H L τ (exp (-w)) := by
  obtain ⟨_,h₁,h₂⟩ := mark_cost (show 0 < 4096*τ⁻¹ by positivity)
    (by positivity : 0 < (H:ℝ)) hw
  rw [mul_inv_rev, inv_inv, ← div_eq_mul_inv] at h₁ h₂
  have he (a : ℝ) (ha : 0 ≤ a)
      (he : H * (denominator (4096*τ⁻¹) H w)⁻¹ * a ≤ τ/4096) :
      (n:ℝ)*H*a ≤ τ/4096*L := by
    have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
      (Nat.cast_nonneg H : (0:ℝ) ≤ H)) ha
    linarith only [he', mul_le_mul_of_nonneg_right he hl]
  refine ⟨hl,ht,exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr hw),hh,
    he _ (log_nonneg (by norm_num)) h₂, ?_, hr⟩
  rw [one_div, ← exp_neg, neg_neg, log_exp]
  exact he _ hw h₁
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Window.of_choices {X Z : Type} [Fintype Z] {B : ℕ}
    {s : Fin (T*J)} {O : Finset X}
    (h : Choices L ρ τ C w k H J Q R T E f)
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hr : 2 * (H:ℝ) ≤ exp (61*(τ/4096)*L))
    (hz : Fintype.card Z = H)
    (ho : |(O.card : ℝ) - k/(J:ℝ)| ≤ 1)
    (e : Fin n ≃ Update.Marks B Z O s) :
    Window n H L τ (exp (-w)) := by
  have hs := h.schedule.ready
  apply Window.of_cost hw hl hτ ht hs.group_size hr
  have h1 : 1 ≤ (T:ℝ)*J*H := by
    exact_mod_cast (show 1 ≤ T*J*H from le_trans (by decide : 1 ≤ 3) (hs.count.trans hs.senders))
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hs.owners
  obtain ⟨_,h₂,h₃⟩ := block_window hj hs.theta hs.theta_le h1 hs.capacity h.charge
    (by linarith only [(abs_le.mp ho).1] : k/(J:ℝ)-1 ≤ O.card)
    (by linarith only [(abs_le.mp ho).2])
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin, Update.Marks, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_coe, hz] at hcard
  have hu : (Update.prior B s).card ≤ T*J := by simpa using (Update.prior B s).card_le_univ
  have hbound : (n:ℝ) ≤ O.card + (T:ℝ)*J*H := by
    exact_mod_cast hcard.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right H hu) O.card)
  linarith only [hbound,h₂,h₃]
end
end Packet
end Bounty.Regular82
end SourceParityWindow
section SourceParityBundle
namespace Bounty.Regular82
namespace RoundReplay
open Packet Selection Real Finset
open scoped Classical
noncomputable section
variable {Z V Y : Type} [Fintype V] [Fintype Y]
    {G : SimpleGraph V} {R : Set V} {g : Y ↪ V} {ρ σ τ L : ℝ} {n H : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull_law (g : Y ↪ V) (ν : Law V)
    (hs : ∀ v, 0 < ν.wt v → v ∈ Set.range g) :
    ∃ ν' : Law Y, ν'.map g = ν ∧ ∀ y, ν'.wt y = ν.wt (g y) := by
  have hz : ∀ v ∉ Set.range g, ν.wt v = 0 := fun v hv =>
    le_antisymm (le_of_not_gt fun h => hv (hs v h)) (ν.nonneg _)
  let ν' : Law Y := ⟨fun y => ν.wt (g y), fun y => ν.nonneg _,
    (Fintype.sum_of_injective g g.injective _ ν.wt hz (fun _ => rfl)).trans ν.total⟩
  refine ⟨ν',?_,fun _ => rfl⟩
  have he : (ν'.map g).wt = ν.wt := by
    funext v
    by_cases hv : v ∈ Set.range g
    · obtain ⟨y,rfl⟩ := hv
      simp [Law.map, Law.prob, Law.mean, g.injective.eq_iff, ν']
    · have hn : ∀ y, g y ≠ v := fun y h => hv ⟨y,h⟩
      simp [Law.map, Law.prob, Law.mean, hn, hz v hv]
  exact (by
    generalize ν'.map g = μ at he ⊢
    cases μ
    cases ν
    congr)
namespace Bundle
variable (h : Bundle Z V) [Nonempty h.P]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Checked (G : SimpleGraph V) (g : Y ↪ V) (n H : ℕ) (L τ : ℝ) : Prop :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  ∃ b : h.J → ℝ, Certified (fun v y => G.Adj v (h.φ y)) g h.μ
    h.priority h.reserve h.tag h.order n H h.γ L τ b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risk_of_checked (hc : h.Checked G g n H L τ) (ν : Law Y)
    (hw : ∀ y, ν.wt y ≤ exp (-((1-τ/256)*L))) :
    h.Risk G n (ν.map g) (1 / exp (τ/4096*L)^50) := by
  let _ := h.pool
  let _ := h.index
  let _ := h.slots
  obtain ⟨b,hb⟩ := hc
  exact ⟨fun _ => cellCost L τ, hb.cost, fun _ => (cellCost_pos _ _).le, hb.charge ν hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risk_of_support (hc : h.Checked G g n H L τ) (ν : Law V)
    (hs : ∀ v, 0 < ν.wt v → v ∈ Set.range g)
    (hw : ∀ v, ν.wt v ≤ exp (-((1-τ/256)*L))) :
    h.Risk G n ν (1 / exp (τ/4096*L)^50) := by
  obtain ⟨ν',he,h'⟩ := pull_law g ν hs
  rw [← he]
  exact h.risk_of_checked hc ν' (fun y => (h' y).trans_le (hw _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risk_of_uniform [Nonempty Y] (hc : h.Checked G g n H L τ)
    (hY : exp ((1-τ/256)*L) ≤ Fintype.card Y) :
    h.Risk G n ((Law.uniform Y).map g) (1 / exp (τ/4096*L)^50) :=
  h.risk_of_checked hc _ (uniform_mark hY)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Data (G : SimpleGraph V) (g : Y ↪ V) (R : Set V) (H : ℕ) (L τ ρ : ℝ)
    (b θ : h.J → ℝ) : Prop :=
  letI := h.pool
  letI := h.index
  letI := h.slots
  Fintype.card h.J ≤ H ∧ exp ((1-τ/256)*L) ≤ Fintype.card h.P ∧
    ∀ j, Fintype.card (h.I j) ≤ H ∧
      (∃ D, UniformOn (h.μ j) D) ∧
      Controlled (h.μ j) (h.priority j) (exp (L/16)) (exp (b j*L)) ∧
      2 * (b j + 1) + 8 ≤ h.reserve j ∧
      2^Fintype.card (h.I j) * h.γ < ρ^Fintype.card (h.I j) / 2 ∧
      ResidueBound (fun y x => G.Adj (h.φ x) (g y)) (Fintype.card (h.I j))
        (h.tag j) h.order h.γ ((R.ncard:ℝ)^(-(1/16:ℝ))) ((R.ncard:ℝ)^(b j))
        (θ j) ((R.ncard:ℝ)^(1-τ/32))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checked_of_data (hwin : Window n H L τ h.γ) (hr : Pool.Rich5 G R ρ σ)
    (hf : ∀ x, h.φ x ∈ R) (hg : ∀ y, g y ∈ R) (hn : 0 < R.ncard) (hL : L = log R.ncard)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτσ : τ ≤ σ) (hσ : 0 ≤ σ)
    (hp : ∀ d : ℕ, d ≤ H →
      ((d:ℝ) + 2)*log 2 ≤ 3*L/8 ∧ 2*(d:ℝ)*log 2 ≤ σ*L/24 ∧
      (d:ℝ) * (-log ρ) ≤ 5*σ*L/6)
    (b θ : h.J → ℝ) (hd : h.Data G g R H L τ ρ b θ) :
    h.Checked G g n H L τ := by
  let _ := h.pool
  let _ := h.index
  let _ := h.slots
  obtain ⟨hj,hpool,hd⟩ := hd
  refine ⟨b,hwin,hj,fun j => (hd j).1,?_⟩
  intro j
  obtain ⟨hlen,hflat,hctrl,hres,hsmall,hmod⟩ := hd j
  obtain ⟨hs,he,hw⟩ := hp _ hlen
  have hF : (fun y x => G.Adj (g y) (h.φ x)) = (fun y x => G.Adj (h.φ x) (g y)) := by
    funext y x
    exact propext (G.adj_comm _ _)
  rw [hF]
  exact ⟨hflat,hctrl,ModularBound.of_residue hn hL hwin.pos hmod,
    PriorityBound.of_graph hr h.φ g hf hg hn hL hρ hρ' hwin.tau hτσ hσ hpool
      hres hwin.pos.le hsmall hs he hw⟩
end Bundle
end
end RoundReplay
end Bounty.Regular82
end SourceParityBundle
section SourceDirectScaleHistory
namespace Bounty.Regular82.DirectScale
open Real Filter Update
open scoped Classical
noncomputable section
variable {L ρ τ C w : ℝ} {k H J Q R T E f : ℕ}
namespace Choices
variable (h : Choices L ρ τ C w k H J Q R T E f)
include h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem history {n a : ℕ} (ht : 0 < τ) (hl : 0 ≤ L) (hw : 0 ≤ w)
    (hm : (n:ℝ) ≤ (denominator (4096*τ⁻¹) H w)⁻¹ * L) (ha : a ≤ H) :
    exp (-(τ/4096*L)) ≤ exp (-w)^(n*a) ∧ (2:ℝ)^(n*a) ≤ exp (τ/4096*L) := by
  have hH : 0 < (H:ℝ) := by exact_mod_cast h.schedule.ready.group_size
  have hb := mass_floor (show 0 < 4096*τ⁻¹ by positivity) hH hw hl hm
    (show (a:ℝ) ≤ H by exact_mod_cast ha)
  rw [Nat.mul_comm a n, mul_inv_rev, inv_inv, ← div_eq_mul_inv] at hb
  exact hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem window {Z : Type} [Fintype Z] (hz : Fintype.card Z = H)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hl : 0 ≤ L) (hw : 0 ≤ w)
    (hr : 2 * (H:ℝ) ≤ exp (61*(τ/4096)*L)) (s : Fin (T*J)) (B : ℕ) :
    let hj := h.schedule.ready.owners
    let O := TagBound.blocks (Schedule.cyclic (k:=k) hj) (Schedule.cyclic hj s)
    Packet.Window (Fintype.card (Marks B Z O s)) H L τ (exp (-w)) :=
  Packet.Window.of_cost hw hl ht ht' h.schedule.ready.group_size hr (h.mark_count hz s B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_size {Z : Type} [Fintype Z] (hz : Fintype.card Z = H)
    (ht : 0 < τ) (hl : 0 ≤ L) (hw : 0 ≤ w)
    (s : Fin (T*J)) (B : ℕ) {a : ℕ} (ha : a ≤ H) :
    let hj := h.schedule.ready.owners
    let O := TagBound.blocks (Schedule.cyclic (k:=k) hj) (Schedule.cyclic hj s)
    let n := Fintype.card (Marks B Z O s)
    let η := exp (-(τ/4096*L))
    0 < η ∧ η ≤ exp (-w)^(n*a) ∧ 2/η ≤ 2 * exp (τ/4096*L) :=
  ⟨exp_pos _,(h.history ht hl hw (h.mark_count hz s B) ha).1,
    by rw [exp_neg,div_inv_eq_mul]⟩
end Choices
end
end Bounty.Regular82.DirectScale
end SourceDirectScaleHistory
