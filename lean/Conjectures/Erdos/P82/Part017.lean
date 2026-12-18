import Conjectures.Erdos.P82.Part016

section SourceUpdateBalance
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {n : ℕ} {Z : Type} [Fintype Z] [Nonempty Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ideal (owner : Finset (Fin n)) (r : Fin n → ℤ) (a : Z → ℤ) (W : ℤ)
    (x : Fin n) (z : Z) : ℝ :=
  (r x : ℝ) / Fintype.card Z +
    if x ∈ owner then ((W : ℝ) / Fintype.card Z - a z) / owner.card else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_row (owner : Finset (Fin n)) (r : Fin n → ℤ) (a : Z → ℤ) (W : ℤ)
    (hW : ∑ z, a z = W) (x : Fin n) : (∑ z, ideal owner r a W x z) = r x := by
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := by positivity
  have hw : ∑ z, (a z : ℝ) = W := by exact_mod_cast hW
  unfold ideal
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hZ]
  by_cases hx : x ∈ owner
  · simp only [hx, ↓reduceIte, ← sum_div, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hZ, hw, sub_self, zero_div, add_zero]
  · simp [hx]
omit [Nonempty Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_col (owner : Finset (Fin n)) (ho : owner.Nonempty)
    (r : Fin n → ℤ) (a : Z → ℤ) (W : ℤ) (z : Z) :
    (a z : ℝ) + ∑ x, ideal owner r a W x z =
      ((W : ℝ) + ∑ x, (r x : ℝ)) / Fintype.card Z := by
  have hb : (owner.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ho).ne'
  unfold ideal
  rw [sum_add_distrib, ← sum_div, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hb]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_error (a : Z → ℤ) (W : ℤ) {C U : ℝ} (hW : ∑ z, a z = W)
    (ha : ∀ z, |(a z : ℝ) - C| ≤ U) (z : Z) :
    |(W : ℝ) / Fintype.card Z - a z| ≤ 2 * U := by
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  have h := (abs_sum_le_sum_abs (fun z => (a z : ℝ) - C) univ).trans
    (sum_le_sum (fun z _ => ha z))
  rw [sum_sub_distrib, ← Int.cast_sum, hW, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at h
  have hm : |(W : ℝ) / Fintype.card Z - C| ≤ U := by
    rw [div_sub' hZ.ne', abs_div, abs_of_pos hZ, div_le_iff₀ hZ, mul_comm U]
    simpa [mul_comm] using h
  have h' := ha z
  rw [abs_le] at hm h' ⊢
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_interval (owner : Finset (Fin n)) (ho : owner.Nonempty)
    (r : Fin n → ℤ) (a : Z → ℤ) (W : ℤ) {β p θ : ℝ} (hθ : 0 ≤ θ)
    (hl : β ≤ p - 5 * θ) (hu : p + 5 * θ ≤ 1 - β)
    (hr : ∀ i, |(r i : ℝ) - p * Fintype.card Z| ≤ 4 * θ * Fintype.card Z)
    (ha : ∀ z, |(W : ℝ) / Fintype.card Z - a z| ≤ θ * owner.card)
    (x : Fin n) (z : Z) :
    β ≤ ideal owner r a W x z ∧ ideal owner r a W x z ≤ 1 - β := by
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  have hb : (0 : ℝ) < owner.card := by exact_mod_cast card_pos.mpr ho
  have hx : |(r x : ℝ) / Fintype.card Z - p| ≤ 4 * θ := by
    rw [div_sub' hZ.ne', abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    simpa [mul_comm] using hr x
  have hz : |((W : ℝ) / Fintype.card Z - a z) / owner.card| ≤ θ := by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
    exact ha z
  rw [abs_le] at hx hz
  unfold ideal
  split <;> constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balance (owner : Finset (Fin n)) (ho : owner.Nonempty)
    (r : Fin n → ℤ) (a : Z → ℤ) (W : ℤ) (hW : ∑ z, a z = W)
    {β p θ : ℝ} (hβ : 0 < β) (hθ : 0 ≤ θ)
    (hl : β ≤ p - 5 * θ) (hu : p + 5 * θ ≤ 1 - β)
    (hr : ∀ i, |(r i : ℝ) - p * Fintype.card Z| ≤ 4 * θ * Fintype.card Z)
    (ha : ∀ z, |(W : ℝ) / Fintype.card Z - a z| ≤ θ * owner.card)
    (ok : ℕ → (Fin n → Z → ℝ) → Prop) (hi : ok 0 0)
    (step : ∀ (i : Fin n) w, ok i.val w →
      Packet.Realizes β (fun v => ok (i.val + 1) (Function.update w i v))) :
    ∃ w, ok n w ∧ (∀ i, Packet.Binary (w i) ∧ ∑ z, w i z = r i) ∧
      (∑ z, ((a z : ℝ) + ∑ i, w i z) = (W : ℝ) + ∑ i, (r i : ℝ)) ∧
      ∀ z, |((a z : ℝ) + ∑ i, w i z) - ((W : ℝ) + ∑ i, (r i : ℝ)) / Fintype.card Z|
        ≤ Packet.budget Z β := by
  obtain ⟨w,hw,hc,he⟩ := Packet.online hβ (ideal owner r a W) r
    (ideal_interval owner ho r a W hθ hl hu hr ha) (ideal_row owner r a W hW) ok hi step
  refine ⟨w,hw,hc,?_,?_⟩
  · rw [sum_add_distrib, ← Int.cast_sum, hW, sum_comm]
    exact congrArg (fun u => (W : ℝ) + u) (sum_congr rfl (fun i _ => (hc i).2))
  · intro z
    rw [← ideal_col owner ho r a W z, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact he z
end
end Bounty.Regular82.Update
end SourceUpdateBalance
section SourceUpdatePacket
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {X Z V : Type} [Fintype X] [Fintype Z] {N B n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Marks (B : ℕ) (Z : Type) (O : Finset X) (s : Fin N) :=
  ↥O ⊕ (↥(prior B s) × Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mark (x : X → V) (w : Fin N → Z → V) {O : Finset X} {s : Fin N} :
    Marks B Z O s → V :=
  Sum.elim (fun i => x i.val) (fun q => w q.1.val q.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ask (r : X → ℤ) (q : Fin N → Z → ℤ) {O : Finset X} {s : Fin N} :
    Marks B Z O s → ℤ :=
  Sum.elim (fun i => r i.val) (fun a => q a.1.val a.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ownerMark {O : Finset X} {s : Fin N} (e : Fin n ≃ Marks B Z O s) :
    Finset (Fin n) := univ.filter (fun i => (e i).isLeft)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ownerMark_size {O : Finset X} {s : Fin N} (e : Fin n ≃ Marks B Z O s) :
    (ownerMark e).card = O.card := by
  let f : ↥O → Fin n := fun i => e.symm (.inl i)
  have hh : ownerMark e = univ.image f := by
    ext i
    rw [mem_image]
    simp only [ownerMark, mem_filter, mem_univ, true_and, f, Equiv.symm_apply_eq]
    cases e i <;> simp
  rw [hh, card_image_of_injective]
  · simp
  · exact fun _ _ h => Sum.inl.inj (e.symm.injective h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def records (G : SimpleGraph V) (x : X → V) (O : Finset X) (r : X → ℤ)
    (a : Z → ℤ) (t : Z → V) : Prop :=
  (∀ i ∉ O, count G (x i) t = r i) ∧
  ∀ z, ∑ i ∈ Oᶜ, Control.iv (G.Adj (t z) (x i)) = a z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def matchesWord (G : SimpleGraph V) (m : Fin n → V) (u : Fin n → Z → ℝ)
    (t : Z → V) : Prop :=
  ∀ i z, (Control.iv (G.Adj (m i) (t z)) : ℝ) = u i z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def received (B : ℕ) (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    (s : Fin N) (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ) (t : Z → V) : Prop :=
  (∀ i, count G (x i) t = r i) ∧
  (∀ j ∈ prior B s, ∀ z, count G (w j z) t = q j z) ∧
  Close K (seen B G x (Function.update w s t) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seen_word (G : SimpleGraph V) (x : X → V) (w : Fin N → Z → V)
    {s : Fin N} {O : Finset X} (e : Fin n ≃ Marks B Z O s) (r : X → ℤ)
    (a : Z → ℤ) (t : Z → V) (u : Fin n → Z → ℝ) (hr : records G x O r a t)
    (hw : matchesWord G (fun i => mark x w (e i)) u t) (z : Z) :
    (seen B G x (Function.update w s t) s z : ℝ) = a z + ∑ i, u i z := by
  have h₁ : (∑ i, u i z) =
      ((∑ i : Marks B Z O s, Control.iv (G.Adj (t z) (mark x w i))) : ℤ) := by
    rw [← Equiv.sum_comp e (fun i => Control.iv (G.Adj (t z) (mark x w i))), Int.cast_sum]
    exact sum_congr rfl fun i _ => by rw [G.adj_comm]; exact (hw i z).symm
  have h₂ :
      ∑ j ∈ prior B s, count G (t z) (Function.update w s t j) =
      ∑ j ∈ prior B s, count G (t z) (w j) := by
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_prior.mp hj).2.ne]
  rw [h₁, seen, Function.update_self, h₂, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (↑(count G (t z) x + ∑ j ∈ prior B s, count G (t z) (w j)) : ℝ) =
    a z + (↑((∑ i : ↥O, Control.iv (G.Adj (t z) (x i.val))) +
      ∑ j : ↥(prior B s), count G (t z) (w j.val)) : ℝ)
  rw [sum_coe_sort O (fun i => Control.iv (G.Adj (t z) (x i))),
    sum_coe_sort (prior B s) (fun j => count G (t z) (w j))]
  have h₃ : count G (t z) x = (∑ i ∈ O, Control.iv (G.Adj (t z) (x i))) + a z := by
    rw [← hr.2 z, sum_add_sum_compl]
    rfl
  rw [h₃]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_words [Nonempty Z] (G : SimpleGraph V) (x : X → V)
    (w : Fin N → Z → V) {s : Fin N} {O : Finset X}
    (e : Fin n ≃ Marks B Z O s) (ho : O.Nonempty)
    (r : X → ℤ) (q : Fin N → Z → ℤ) (a : Z → ℤ)
    {β p θ K : ℝ} (hβ : 0 < β) (hθ : 0 ≤ θ) (hK : Packet.budget Z β ≤ K)
    (hl : β ≤ p - 5 * θ) (hu : p + 5 * θ ≤ 1 - β)
    (hr : ∀ i ∈ O, |(r i : ℝ) - p * Fintype.card Z| ≤ 4 * θ * Fintype.card Z)
    (hq : ∀ j ∈ prior B s, ∀ z,
      |(q j z : ℝ) - p * Fintype.card Z| ≤ 4 * θ * Fintype.card Z)
    (ha : ∀ z, |(∑ u, (a u : ℝ)) / Fintype.card Z - a z| ≤ θ * O.card)
    (ok : ℕ → (Fin n → Z → ℝ) → Prop) (hi : ok 0 0)
    (step : ∀ (i : Fin n) u, ok i.val u →
      Packet.Realizes β (fun v => ok (i.val + 1) (Function.update u i v))) :
    ∃ u, ok n u ∧ ∀ t, records G x O r a t →
      matchesWord G (fun i => mark x w (e i)) u t → received B G x w s r q K t := by
  have hown : (ownerMark e).Nonempty := card_pos.mp (by
    rw [ownerMark_size]; exact card_pos.mpr ho)
  have hu' : ∀ i, |(ask r q (e i) : ℝ) - p * Fintype.card Z| ≤
      4 * θ * Fintype.card Z := by
    intro i
    rcases e i with j | ⟨j,z⟩
    · exact hr j j.property
    · exact hq j j.property z
  obtain ⟨u,hok,hbin,htot,hcol⟩ := balance (ownerMark e) hown
    (fun i => ask r q (e i)) a (∑ z, a z) rfl hβ hθ hl hu hu'
    (fun z => by rw [ownerMark_size, Int.cast_sum]; exact ha z) ok hi step
  refine ⟨u,hok,?_⟩
  intro t hrec hword
  have hm (m : Marks B Z O s) : count G (mark x w m) t = ask r q m := by
    obtain ⟨i,rfl⟩ := e.surjective m
    apply Int.cast_injective (α := ℝ)
    rw [count, Int.cast_sum]
    exact (sum_congr rfl (fun z _ => hword i z)).trans (hbin i).2
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ O
    · exact hm (.inl ⟨i,h⟩)
    · exact hrec.1 i h
  · exact fun j hj z => hm (.inr (⟨j,hj⟩,z))
  · intro z
    simp only [seen_word G x w e r a t u hrec hword, htot]
    exact (hcol z).trans hK
end
end Bounty.Regular82.Update
end SourceUpdatePacket
section SourceUpdateProfile
namespace Bounty.Regular82.Update
open scoped Classical
open Finset
noncomputable section
variable {X Z V T J : Type} [Fintype X] [Fintype Z] [Fintype J]
  {N B P g m E : ℕ} {c : T → Bool}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Profile (G : SimpleGraph V) (W : Set V) (k : ℕ)
    (x : X → V) (p : Plan N B P Z) (r : Fin N → X → ℤ)
    (L : ℕ → (Fin N → Z → V) → Prop)
    (bank : Control.Bank T J c g m E) (a : J × Control.Variant ↪ V)
    (full : X → Bool) (D : ℤ) : Prop where
  size : k ≤ Fintype.card X
  base : ∀ s, ∑ i, r s i = p.base s
  graph : ∀ u v, G.Adj (a u) (a v) ↔ bank.graph.Adj u v
  range : ∀ u, a u ∈ W
  even : Even D
  number : (∑ i, Control.iv (full i = true)) + m = D
  orig : ∀ i, count G (x i) x + (∑ j, r j i) + (if full i then 2 * (m : ℤ) else 0) = D
  bulk : ∀ s : Fin N, s.val < B → p.D s = D
  tail : ∀ s : Fin N, B ≤ s.val → p.D s = D - m
  error : p.K + (tails N B).card * (Fintype.card Z : ℝ) ≤ E
  labels : ∀ w, L N w → Placed G x w B bank a full ∧ ∀ i, Update.labels B x w i ∈ W
variable {G : SimpleGraph V} {W : Set V} {k : ℕ} {x : X → V} {p : Plan N B P Z}
  {r : Fin N → X → ℤ} {L : ℕ → (Fin N → Z → V) → Prop}
  {bank : Control.Bank T J c g m E} {a : J × Control.Variant ↪ V}
  {full : X → Bool} {D : ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem received.accepted {s : Fin N} {w : Fin N → Z → V} {t : Z → V} {u : X → ℤ}
    (h : received B G x w s u (p.request G x w s) p.K t) :
    p.accepted G x u (Function.update w s t) s := by
  refine ⟨?_,?_,h.2.2⟩
  · rw [Function.update_self]
    exact h.1
  intro j hj z
  rw [Function.update_self, Function.update_of_ne (mem_prior.mp hj).2.ne]
  have he : ∀ i, i < s → w i = Function.update w s t i :=
    fun i hi => (Function.update_of_ne hi.ne _ _).symm
  rw [← p.request_eq G x he hj]
  exact h.2.1 j hj z
variable [Nonempty Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Plan.ready.extend {s : Fin N} {w : Fin N → Z → V} {t : Z → V}
    (h : p.ready G x r w s.val) (hb : ∑ i, r s i = p.base s)
    (ht : received B G x w s (r s) (p.request G x w s) p.K t) :
    p.ready G x r (Function.update w s t) (s.val+1) :=
  h.advance hb (fun _ hi => (Function.update_of_ne hi.ne _ _).symm) ht.accepted
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Profile.complete [Fintype V] (h : Profile G W k x p r L bank a full D)
    (w : Fin N → Z → V) (hw : L N w) (hr : p.ready G x r w N) :
    ∃ S ⊆ W, Regular G S ∧ k ≤ S.ncard := by
  obtain ⟨hp,hl⟩ := h.labels w hw
  obtain ⟨S, hsub,hreg,hs⟩ := p.finish G x r w (p.command G x w)
    (fun s => hr s s.isLt) bank a h.graph full D h.even h.number h.orig h.bulk h.tail
    h.error hp hl h.range
  refine ⟨S,hsub,hreg,?_⟩
  rw [hs]
  exact h.size.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
end
end Bounty.Regular82.Update
end SourceUpdateProfile
section SourceUpdateReplay
namespace Bounty.Regular82.Update
open scoped Classical
noncomputable section
variable {X Z V S M A Y T J : Type} [Fintype X] [Fintype Z] [Nonempty Z] [Fintype J]
  {N B P g m E : ℕ} {c : T → Bool}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Offer (G : SimpleGraph V) (x : X → V) (p : Plan N B P Z)
    (r : Fin N → X → ℤ) (i : Fin N) (w : Fin N → Z → V)
    (out : (Z → V) → Prop) : Prop :=
  (∀ j ∈ prior B i, ∀ z, |(p.request G x w i j z : ℝ) - p.μ| ≤ 4 * p.δ) →
    ∃ t, out t ∧ received B G x w i (r i) (p.request G x w i) p.K t
namespace Replay
variable (d : Replay N V Z S M A Y) (b : M) (ω : Fin N → A × Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Provides (G : SimpleGraph V) (x : X → V) (p : Plan N B P Z)
    (r : Fin N → X → ℤ) (L : ℕ → (Fin N → Z → V) → Prop) : Prop where
  initial : L 0 (d.read (d.machine.start b))
  bulk : ∀ i : Fin N, i.val < B → ∀ u, d.machine.trace b ω i.val = some u →
    L i.val (d.read u) → d.valid B ω i (d.read u) →
    Offer G x p r i (d.read u) (fun t =>
      d.machine.emit b i u (ω i).1 (ω i).2 = some t ∧
      L (i.val+1) (Function.update (d.read u) i t))
  tail : ∀ i : Fin N, B ≤ i.val → ∀ w, L i.val w → d.valid B ω i w →
    Offer G x p r i w (fun t => L (i.val+1) (Function.update w i t))
variable {d b ω} {G : SimpleGraph V} {x : X → V} {p : Plan N B P Z}
  {r : Fin N → X → ℤ} {L : ℕ → (Fin N → Z → V) → Prop}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Provides.realize (h : d.Provides b ω G x p r L)
    (hpass : d.machine.Passes B d.failure b ω)
    (hb : ∀ i, ∑ j, r i j = p.base i) :
    ∃ w, L N w ∧ p.ready G x r w N := by
  apply d.play b ω (fun n w => L n w ∧ p.ready G x r w n) hpass
    ⟨h.initial, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · intro i hi u hu hstate hv
    obtain ⟨hl,hr⟩ := hstate
    obtain ⟨t,⟨he,ht⟩,hw⟩ := h.bulk i hi u hu hl hv (Plan.ready.bound (s := i) hr)
    exact ⟨t,he,ht,Plan.ready.extend (s := i) hr (hb i) hw⟩
  · intro i hi w hstate hv
    obtain ⟨hl,hr⟩ := hstate
    obtain ⟨t,ht,hw⟩ := h.tail i hi w hl hv (Plan.ready.bound (s := i) hr)
    exact ⟨t,ht,Plan.ready.extend (s := i) hr (hb i) hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Equipped (d : Replay N V Z S M A Y) (b : M) (ω : Fin N → A × Y)
    (G : SimpleGraph V) (W : Set V) (k B : ℕ) : Prop :=
  ∃ (X T J : Type) (_ : Fintype X) (_ : Fintype J)
      (P g m E : ℕ) (c : T → Bool)
      (x : X → V) (p : Plan N B P Z) (r : Fin N → X → ℤ)
      (L : ℕ → (Fin N → Z → V) → Prop)
      (bank : Control.Bank T J c g m E) (a : J × Control.Variant ↪ V)
      (full : X → Bool) (D : ℤ),
    Profile G W k x p r L bank a full D ∧ d.Provides b ω G x p r L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Equipped.regular [Fintype V] {W : Set V} {k : ℕ}
    (h : d.Equipped b ω G W k B)
    (hpass : d.machine.Passes B d.failure b ω) :
    ∃ U ⊆ W, Regular G U ∧ k ≤ U.ncard := by
  obtain ⟨X',T',J',ix,ij,P',g',m',E',c',x',p',r',L',bank,a,full,D,hprof,ho⟩ := h
  obtain ⟨w,hw,hr⟩ := ho.realize hpass hprof.base
  exact hprof.complete w hw hr
end Replay
end
end Bounty.Regular82.Update
end SourceUpdateReplay
section SourcePath82Law
namespace Bounty.Regular82
namespace Path82
namespace Controller
open Selection
open scoped Classical
noncomputable section
variable {N B : ℕ} {M X Y S H V : Type}
  [Fintype X] [Fintype Y] [Fintype H] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tape {I : Type} [Fintype I] (spec : I → Law X) (seed : I → Law Y) : Law (I → X × Y) :=
  Law.product fun i => (spec i).paired (seed i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tapeProb {I : Type} [Fintype I] (spec : I → Law X) (seed : I → Law Y)
    (E : (I → X × Y) → Prop) : ℝ := (tape spec seed).prob E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bounds (p : Controller N M X Y S (H → V)) (B : ℕ)
    (test : Fin N → Fin N → S → X → H → (H → V) → Prop)
    (spec : Fin N → Law X) (seed : Fin N → Law Y)
    (base : Fin N → X → Law (H → V)) (refLaw : Fin N → H → Law V)
    (C D b : ℝ) : Prop where
  terminalLoss : 0 ≤ C
  densityLoss : 0 ≤ D
  marks : ∀ i j : Fin N, i.val < B → i < j → ∀ s x h t,
    (refLaw i h).prob (fun a => test i j s x h (Function.update t h a)) ≤ b
  terminal : ∀ m (i : Fin N), i.val < B → ∀ s x t,
    (seed i).prob (fun y => p.emit m i s x y = some t) ≤ C * (base i x).wt t
  density : ∀ i : Fin N, i.val < B → ∀ t,
    ((spec i).bind (base i)).wt t ≤ D * (Law.product (refLaw i)).wt t
variable {p : Controller N M X Y S (H → V)}
  {test : Fin N → Fin N → S → X → H → (H → V) → Prop}
  {spec : Fin N → Law X} {seed : Fin N → Law Y}
  {base : Fin N → X → Law (H → V)} {refLaw : Fin N → H → Law V}
  {C D b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bounds.one (a : p.Bounds B test spec seed base refLaw C D b)
    (m : M) (q : Pairs N B) :
    tapeProb spec seed (p.fails test m q) ≤ C * D * (Fintype.card H * b) := by
  rcases q with ⟨⟨i,j⟩,hi,hij⟩
  let : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
  unfold tapeProb tape
  apply Law.fresh_coordinate_bound _ i
  intro ω
  let s := (p.trace m ω i.val).getD (p.start m)
  let bad := fun t => ∃ h, test i j s (ω j).1 h t
  have hb : (Law.product (refLaw i)).prob bad ≤ Fintype.card H * b :=
    Law.adaptive_tests (refLaw i) id (test i j s (ω j).1) (a.marks i j hi hij s (ω j).1)
  have he := Law.stopped_test_bound (spec i) (seed i) (base i) (Law.product (refLaw i))
    (p.emit m i s) bad a.terminalLoss (a.terminal m i hi s) (a.density i hi)
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg a.terminalLoss a.densityLoss)))
  apply Law.prob_mono
  rintro z ⟨u,t,hu,ht,hb'⟩
  change p.trace m (Function.update ω i z) i.val = some u at hu
  have htrace : p.trace m (Function.update ω i z) i.val = p.trace m ω i.val := by
    apply p.trace_agree
    exact fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) _ _
  rw [htrace] at hu
  have hs : s = u := by simp [s,hu]
  subst u
  change p.emit m i s (Function.update ω i z i).1 (Function.update ω i z i).2 = some t at ht
  change ∃ h, test i j s (Function.update ω i z j).1 h t at hb'
  rw [Function.update_self] at ht
  rw [Function.update_of_ne hij.ne'] at hb'
  exact ⟨t,hb',ht⟩
variable [Fintype M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (N B : ℕ) (M H : Type) [Fintype M] [Fintype H] (C D b : ℝ) : ℝ :=
  Fintype.card M * (Fintype.card (Pairs N B) * (C * D * (Fintype.card H * b)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bounds.replay (a : p.Bounds B test spec seed base refLaw C D b)
    (msg : (Fin N → X × Y) → M) :
    tapeProb spec seed (fun ω => ¬ p.Passes B test (msg ω) ω) ≤ cost N B M H C D b := by
  let : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
  unfold tapeProb
  have h := Law.message_bound (tape spec seed) msg (fun m (q : Pairs N B) =>
    p.fails test m q) a.one
  refine le_trans ?_ h
  exact Law.prob_mono _ (fun ω => (p.fails_iff B test (msg ω) ω).mpr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tape_pos {I : Type} [Fintype I] {spec : I → Law X} {seed : I → Law Y}
    {ω : I → X × Y} (h : 0 < (tape spec seed).wt ω) (i : I) :
    0 < (spec i).wt (ω i).1 ∧ 0 < (seed i).wt (ω i).2 := by
  have hpos : 0 < ((spec i).paired (seed i)).wt (ω i) := by
    refine lt_of_le_of_ne (((spec i).paired (seed i)).nonneg _) ?_
    intro hh
    exact h.ne' (Finset.prod_eq_zero (f := fun j => ((spec j).paired (seed j)).wt (ω j))
      (Finset.mem_univ i) hh.symm)
  change 0 < (spec i).wt (ω i).1 * (seed i).wt (ω i).2 at hpos
  exact ⟨pos_of_mul_pos_left hpos ((seed i).nonneg _),
    pos_of_mul_pos_right hpos ((spec i).nonneg _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bounds.survival (a : p.Bounds B test spec seed base refLaw C D b)
    (msg : (Fin N → X × Y) → M) (schedule ownerFail : (Fin N → X × Y) → Prop)
    {u v : ℝ} (hs : u ≤ tapeProb spec seed schedule)
    (ho : tapeProb spec seed ownerFail ≤ v)
    (margin : v + cost N B M H C D b < u) :
    ∃ ω : Fin N → X × Y, (∀ i, 0 < (spec i).wt (ω i).1 ∧ 0 < (seed i).wt (ω i).2) ∧
      schedule ω ∧ ¬ ownerFail ω ∧ p.Passes B test (msg ω) ω := by
  let : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨ω,hω,hs',ho',hp⟩ := Law.surviving_schedule (tape spec seed) schedule ownerFail
    (fun ω => ¬ p.Passes B test (msg ω) ω) hs ho (a.replay msg) margin
  exact ⟨ω,tape_pos hω,hs',ho',not_not.mp hp⟩
end
end Controller
end Path82
end Bounty.Regular82
end SourcePath82Law
section SourceUpdateSplit
namespace Bounty.Regular82.Update
open scoped Classical
open Filter Real Selection Path82.Controller
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {G : SimpleGraph V} {k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Trial (G : SimpleGraph V) (W : Set V) (k : ℕ) : Prop :=
  ∃ (N B : ℕ) (Z S M A Y : Type) (_ : Fintype Z) (_ : Nonempty Z)
      (_ : Fintype M) (_ : Fintype A) (_ : Fintype Y)
      (d : Replay N V Z S M A Y)
      (spec : Fin N → Law A) (seed : Fin N → Law Y)
      (base : Fin N → A → Law (Z → V)) (reference : Fin N → Z → Law V)
      (msg : (Fin N → A × Y) → M)
      (sched ownerFail : (Fin N → A × Y) → Prop) (s a C D b : ℝ),
    d.machine.Bounds B d.failure spec seed base reference C D b ∧
    s ≤ tapeProb spec seed sched ∧ tapeProb spec seed ownerFail ≤ a ∧
    a + cost N B M Z C D b < s ∧
    ∀ ω : Fin N → A × Y, (∀ i, 0 < (spec i).wt (ω i).1 ∧ 0 < (seed i).wt (ω i).2) →
      sched ω → ¬ownerFail ω → d.Equipped (msg ω) ω G W k B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Trial.regular (h : Trial G W k) :
    ∃ U ⊆ W, Regular G U ∧ k ≤ U.ncard := by
  obtain ⟨N,B,Z,S,M,A,Y,iz,nz,im,ia,iy,d,spec,seed,base,reference,msg,sched,bad,
    s,a,C,D,b,hb,hs,ha,hm,he⟩ := h
  obtain ⟨ω,hu,h₁,h₂,h₃⟩ := hb.survival msg sched bad hs ha hm
  exact (he ω hu h₁ h₂).regular h₃
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Trials : Prop :=
  ∀ ρ σ A M : ℝ, 0 < ρ → ρ < 1/4 → 0 < σ → σ < 1/4 → 0 < A → 0 < M →
  ∀ τ : ℕ → ℝ, ((∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ∀ n, τ n = t) ∨
    (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b))) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (W : Set V), W.ncard = n →
    Pool.Rich5 G W ρ σ →
    ¬ Pool.RefSplit G W ((n : ℝ) ^ (1 - τ n / 64)) ((n : ℝ) ^ (1 - τ n / 16))
        (C * (1 + log (1 / τ n)) * log n) (exp (-((log (log n)) ^ M))) →
      Trial G W ⌈A * log n⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_of_trials (h : Trials) : Pool.SplitLemma := by
  intro ρ σ A M hρ hρ' hσ hσ' hA hM τ hτ
  obtain ⟨C,hC,hlarge⟩ := h ρ σ A M hρ hρ' hσ hσ' hA hM τ hτ
  refine ⟨C,hC,?_⟩
  filter_upwards [hlarge] with n hn
  intro V _ G W hcard hr
  apply or_iff_not_imp_left.mpr
  intro hno
  by_contra hfree
  exact hno (hn G W hcard hr hfree).regular
end
end Bounty.Regular82.Update
end SourceUpdateSplit
section SourceReduction
namespace Bounty.Regular82
open Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem construct_sample {H : ℝ} (hg : Ent.GGMT 2 H) (hH : 1 ≤ H) : SampleConstruction := by
  intro A ρ σ D ξ hA hρ hρ' hσ hσ' hD hξ
  obtain ⟨C,_,hc⟩ := Trace.bank_preparation hρ hρ' hσ hσ' hD hξ
  have hu : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc, Condition.eventually_matrix hA hσ hσ' hξ, hu.eventually
    (Post.parameters hA hξ hD hσ hσ' hg hH (Bank.expandedBound C + 2))]
    with n hbank hmat hp
  intro V _ G R hr rich pool
  obtain ⟨z⟩ := hp
  obtain ⟨S,_,bank,hscale,hposs⟩ := hbank G R hr rich pool
  obtain ⟨F,_,_,Q,P,W,T,B,Apm,f,word,ordEdit,sendEdit,p,b,k,center,hprep⟩ := hposs
  obtain ⟨B',ht,hrep,_⟩ := Support82.pad_prepared hprep
  obtain ⟨w,s,μ,Q',hw,hsel,hord⟩ := hmat hr pool ht z.sample.crop
  exact z.realize hscale (Fintype.card_fin _) ht hrep hw hsel hord
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem limit_of_trials {H : ℝ} (hg : Ent.GGMT 2 H) (hH : 1 ≤ H)
    (hd : Update.Trials) : (Filter.Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) :=
  conditional_limit (Pool.pool_of_ggmt hg hH (Update.split_of_trials hd)) (construct_sample hg hH)
end
end Bounty.Regular82
end SourceReduction
section SourceMartonLaw
namespace Bounty.Regular82.Marton
noncomputable section
open Ent Finset Real
open scoped Classical
variable {F : Type} [AddCommGroup F] [Fintype F] {p q : F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def difference (p q : F → ℝ) (d : F) : ℝ := ∑ x, p x * q (x-d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dist (p q : F → ℝ) := H (difference p q) - H p / 2 - H q / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def uniform (V : AddSubgroup F) (x : F) : ℝ :=
  if x ∈ V then (Nat.card V : ℝ)⁻¹ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dist_self (p : F → ℝ) : dist p p = H (diffLaw p) - H p := by
  change H (diffLaw p) - H p / 2 - H p / 2 = _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_difference (p q g : F → ℝ) :
    av (difference p q) g = av p (fun x => av q (fun y => g (x-y))) := by
  unfold av difference
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  have h := sum_reflect (fun y => p x * (q y * g (x-y))) x
  simpa only [sub_sub_cancel, ← mul_assoc] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_difference (hp : Prob p) (hq : Prob q) : Prob (difference p q) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  unfold difference
  rw [sum_comm]
  simp_rw [← mul_sum, sum_reflect, hq.2, mul_one]
  exact hp.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_le_difference (hp : Prob p) (hq : Prob q) : H p ≤ H (difference p q) := by
  let k := fun y x : F => p (x - (-y))
  have hk (y : F) : Prob (k y) :=
    ⟨fun x => hp.1 _, (sum_shift p (-y)).trans hp.2⟩
  have hH (y : F) : H (k y) = H p := sum_shift (fun x => p x * cost p x) (-y)
  have hm : mix q k = difference p q := by
    funext d
    have h := sum_shift (fun y => q y * k y d) d
    simp only [k, sub_neg_eq_add, add_sub_cancel] at h
    simpa only [mix, difference, k, sub_neg_eq_add, mul_comm] using h.symm
  have h := H_mix hq (fun y _ => hk y)
  simpa only [hm, hH, av_const hq] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_pos (V : AddSubgroup F) : 0 < (Nat.card V : ℝ) :=
  Nat.cast_pos.mpr Nat.card_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_uniform (V : AddSubgroup F) : Prob (uniform V) := by
  refine ⟨fun x => ite_nonneg (inv_nonneg.mpr (card_pos V).le) le_rfl, ?_⟩
  unfold uniform
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype (fun x => x ∈ V)]
  rw [← Nat.card_eq_fintype_card]
  exact mul_inv_cancel₀ (card_pos V).ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_uniform (V : AddSubgroup F) : H (uniform V) = log (Nat.card V) := by
  refine Eq.trans ?_ (av_const (prob_uniform V) _)
  apply av_congr (prob_uniform V)
  intro x hx
  by_cases h : x ∈ V
  · simp [uniform, cost, h]
  simp [uniform, h] at hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem difference_uniform (p : F → ℝ) (V : AddSubgroup F) (d : F) :
    difference p (uniform V) d =
      push p (QuotientAddGroup.mk' V) (QuotientAddGroup.mk' V d) / Nat.card V := by
  unfold difference uniform push
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  have eq : QuotientAddGroup.mk' V x = QuotientAddGroup.mk' V d ↔ x - d ∈ V :=
    QuotientAddGroup.eq_iff_sub_mem
  simp only [eq, mul_ite, mul_zero, div_eq_mul_inv, ite_mul, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_difference_uniform (hp : Prob p) (V : AddSubgroup F) :
    H (difference p (uniform V)) =
      H (push p (QuotientAddGroup.mk' V)) + log (Nat.card V) := by
  let f := QuotientAddGroup.mk' V
  change av (difference p (uniform V)) (cost (difference p (uniform V))) =
    av (push p f) (cost (push p f)) + _
  rw [av_difference, ← av_push, ← av_const hp (log (Nat.card V)), ← av_add]
  apply av_congr hp
  intro x hx
  refine Eq.trans ?_ (av_const (prob_uniform V) _)
  apply av_congr (prob_uniform V)
  intro y hy
  have hmem : y ∈ V := by
    by_contra hn
    simp [uniform, hn] at hy
  have hf : f y = 0 := (QuotientAddGroup.eq_zero_iff y).mpr hmem
  unfold cost
  rw [difference_uniform]
  change -log (push p f (f (x-y)) / Nat.card V) = _
  rw [map_sub, hf, sub_zero, log_div (push_pos hp f hx).ne' (card_pos V).ne']
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Entropic (m : ℕ) (C : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], (∀ x : G, m • x = 0) →
    ∀ (p : G → ℝ), Prob p →
      ∃ V : AddSubgroup G, dist p (uniform V) ≤ C * dist p p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quotient_bounds (hp : Prob p) (V : AddSubgroup F) :
    H (push p (QuotientAddGroup.mk' V)) ≤ 2 * dist p (uniform V) ∧
    log (Nat.card V) ≤ H p + 2 * dist p (uniform V) := by
  have h := H_le_difference hp (prob_uniform V)
  have h' := H_nn (prob_push hp (QuotientAddGroup.mk' V))
  have e := H_difference_uniform hp V
  unfold dist
  rw [H_uniform]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gGMT_of_entropic {m : ℕ} {C : ℝ} (h : Entropic m C) : GGMT m C := by
  intro G _ _ ht p hp s _
  obtain ⟨V,hV⟩ := h G ht p hp
  rw [dist_self] at hV
  obtain ⟨ha,hb⟩ := quotient_bounds hp V
  refine ⟨V,?_,?_⟩ <;> linarith
end
end Bounty.Regular82.Marton
end SourceMartonLaw
section SourceMartonMass
namespace Bounty.Regular82.Marton
noncomputable section
open Ent Finset MeasureTheory
open scoped Classical
variable {F : Type} [AddCommGroup F] [Fintype F] {p : F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pmf (hp : Prob p) : PMF F :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.1 x), hp.2, ENNReal.ofReal_one])
variable [MeasurableSpace F] [MeasurableSingletonClass F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_pmf (hp : Prob p) (x : F) : (pmf hp).toMeasure.real {x} = p x := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
  exact ENNReal.toReal_ofReal (hp.1 x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_singleton (μ ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : F) :
    (μ.prod ν).real {(x,y)} = μ.real {x} * ν.real {y} := by
  rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_difference (μ ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d : F) : ((μ.prod ν).map (fun z => z.1-z.2)).real {d} =
      difference (fun x => μ.real {x}) (fun y => ν.real {y}) d := by
  let s := univ.filter (fun z : F × F => z.1 - z.2 = d)
  have he : (fun z : F × F => z.1 - z.2) ⁻¹' ({d} : Set F) = (s : Set (F × F)) := by
    ext
    simp [s]
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton d), he,
    ← sum_measureReal_singleton]
  unfold s difference
  rw [sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (x - d)]
  · simp only [sub_sub_cancel, if_true, prod_singleton]
  · intro y _ hy
    exact if_neg (fun h => hy (by change x - y = d at h; rw [← h, sub_sub_cancel]))
  · simp
end
end Bounty.Regular82.Marton
end SourceMartonMass
