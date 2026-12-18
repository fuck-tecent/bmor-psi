import Conjectures.Erdos.P82.Part030

section SourcePacketCollision
namespace Bounty.Regular82.Packet
open scoped Classical BigOperators
open Finset
noncomputable section
open Selection
variable {X P : Type} [Fintype X] [Fintype P] {I : P → Type} [∀ i, Fintype (I i)]
variable {μ : ∀ i, Law (I i → X)} {b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundle_single (hs : ∀ i j x, (μ i).prob (fun t => t j = x) ≤ b)
    (a : Σ i, I i) (x : X) :
    (Law.bundling μ).prob (fun t => t a = x) ≤ b := by
  obtain ⟨i,j⟩ := a
  rw [Law.prob, Law.bundling_mean]
  exact (Law.marginal μ i (fun t => if t j = x then (1 : ℝ) else 0)).le.trans (hs i j x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundle_pair (hs : ∀ i j x, (μ i).prob (fun t => t j = x) ≤ b)
    (hp : ∀ i (j k : I i), j ≠ k → (μ i).prob (fun t => t j = t k) ≤ b)
    (a d : Σ i, I i) (h : a ≠ d) :
    (Law.bundling μ).prob (fun t => t a = t d) ≤ b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨l,k⟩ := d
  rw [Law.prob, Law.bundling_mean]
  by_cases he : l = i
  · subst l
    have hjk : j ≠ k := fun h' => h (by rw [h'])
    exact (Law.marginal μ i (fun t => if t j = t k then (1 : ℝ) else 0)).le.trans (hp i j k hjk)
  · rw [Law.resample_one μ i]
    apply Law.mean_le
    intro t
    simpa only [Function.update_self, Function.update_of_ne he, Law.prob] using
      (show (μ i).mean (fun x => if x j = t l k then (1 : ℝ) else 0) ≤ b from hs i j _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clean {Z : Type} (V : Finset X) (t : Z → X) : Prop :=
  Function.Injective t ∧ ∀ a, t a ∉ V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem excluded {Z : Type} [Fintype Z] [DecidableEq Z] (ν : Law (Z → X)) (V : Finset X)
    (hb : 0 ≤ b) (hs : ∀ a x, ν.prob (fun t => t a = x) ≤ b)
    (hp : ∀ a d, a ≠ d → ν.prob (fun t => t a = t d) ≤ b) :
    ν.prob (fun t => ¬ clean V t) ≤ Fintype.card Z * ((Fintype.card Z + (V.card : ℝ)) * b) := by
  let E (a : Z) (t : Z → X) := (∃ d, a ≠ d ∧ t a = t d) ∨ (∃ x : V, t a = x.val)
  have hc : ∀ t, ¬ clean V t → ∃ a, E a t := by
    intro t h
    by_cases hi : Function.Injective t
    · have hn : ¬∀ a, t a ∉ V := fun hall => h ⟨hi,hall⟩
      push Not at hn
      obtain ⟨a, ha⟩ := hn
      exact ⟨a, .inr ⟨⟨_,ha⟩,rfl⟩⟩
    · unfold Function.Injective at hi
      push Not at hi
      obtain ⟨a,d,he,hne⟩ := hi
      exact ⟨a,.inl ⟨d,hne,he⟩⟩
  refine (ν.prob_mono hc).trans (ν.prob_exists_le E ?_)
  intro a
  rw [add_mul]
  apply (ν.prob_or _ _).trans
  apply add_le_add
  · apply ν.prob_exists_le
    intro d
    by_cases h : a ≠ d
    · simpa [h] using hp a d h
    · simpa [Law.prob, Law.mean, h] using hb
  · simpa using ν.prob_exists_le (fun (x : V) t => t a = x.val) (fun x => hs a x.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundle_excluded (V : Finset X) (hb : 0 ≤ b)
    (hs : ∀ i j x, (μ i).prob (fun t => t j = x) ≤ b)
    (hp : ∀ i (j k : I i), j ≠ k → (μ i).prob (fun t => t j = t k) ≤ b) :
    (Law.bundling μ).prob (fun t => ¬ clean V t) ≤
      Fintype.card (Σ i, I i) * ((Fintype.card (Σ i, I i) + (V.card : ℝ)) * b) := by
  exact excluded (Law.bundling μ) V hb (bundle_single hs) (bundle_pair hs hp)
end
end Bounty.Regular82.Packet
end SourcePacketCollision
section SourceShiftPrefix
namespace Bounty.Regular82.Update
open Finset
open scoped Classical
noncomputable section
variable {X Z V Q : Type} {N B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev LabelPools (N B : ℕ) (Q V : Type) := ((↥(tails N B) × Q) ⊕ Bool) → Finset V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def InPool (M : LabelPools N B Q V) (i : Fin N) (t : Z → V) : Prop :=
  (i.val < B → ∀ z, t z ∈ M (.inr false)) ∧
    ∀ h : i ∈ tails N B, ∃ tag : Z ↪ Q, ∀ z, t z ∈ M (.inl (⟨i,h⟩, tag z))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InPool.bulk {M : LabelPools N B Q V} {i : Fin N} {t : Z → V}
    (hi : i.val < B) (ht : ∀ z, t z ∈ M (.inr false)) : InPool M i t :=
  ⟨fun _ => ht, fun h => False.elim (hi.not_ge (mem_filter.mp h).2)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem InPool.tail {M : LabelPools N B Q V} {i : Fin N} {t : Z → V}
    (hi : i ∈ tails N B) (tag : Z ↪ Q)
    (ht : ∀ z, t z ∈ M (.inl (⟨i,hi⟩, tag z))) : InPool M i t :=
  ⟨fun h => False.elim (h.not_ge (mem_filter.mp hi).2), fun _ => ⟨tag,ht⟩⟩
variable [Fintype X] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def used (B : ℕ) (x : X → V) (i : Fin N) (w : Fin N → Z → V) : Finset V :=
  univ.image x ∪ ((prior B i) ×ˢ univ).image (fun p => w p.1 p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem used_orig (B : ℕ) (x : X → V) (i : Fin N) (w : Fin N → Z → V) (j : X) :
    x j ∈ used B x i w := mem_union_left _ (mem_image_of_mem x (mem_univ j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem used_prior (x : X → V) {i j : Fin N} (w : Fin N → Z → V)
    (hj : j ∈ prior B i) (z : Z) : w j z ∈ used B x i w :=
  mem_union_right _ (mem_image.mpr ⟨(j,z), mem_product.mpr ⟨hj,mem_univ z⟩, rfl⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem used_card (B : ℕ) (x : X → V) (i : Fin N) (w : Fin N → Z → V) :
    (used B x i w).card ≤ Fintype.card X + N * Fintype.card Z := by
  unfold used
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (le_of_eq card_univ)) (card_image_le.trans ?_))
  rw [card_product, card_univ]
  have h : (prior B i).card ≤ N := by simpa using card_le_univ (prior B i)
  exact Nat.mul_le_mul_right _ h
variable {M : LabelPools N B Q V} {x : X → V} {i : Fin N}
  {w w' : Fin N → Z → V} {t : Z → V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem used_eq (B : ℕ) (x : X → V) (h : ∀ j, j < i → w j = w' j) :
    used B x i w = used B x i w' := by
  unfold used
  congr 1
  apply image_congr
  rintro ⟨j,z⟩ hj
  exact congrFun (h j (mem_prior.mp (mem_product.mp hj).1).2) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Safe (M : LabelPools N B Q V) (x : X → V) (i : Fin N)
    (w : Fin N → Z → V) (t : Z → V) : Prop :=
  InPool M i t ∧ Packet.clean (used B x i w) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PoolPrefix (M : LabelPools N B Q V) (x : X → V) (n : ℕ) (w : Fin N → Z → V) : Prop :=
  ∀ i : Fin N, i.val < n → Safe M x i w (w i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Safe.congr (ht : Safe M x i w t) (h : ∀ j, j < i → w j = w' j) :
    Safe M x i w' t :=
  ⟨ht.1, by rw [← used_eq B x h]; exact ht.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.zero (M : LabelPools N B Q V) (x : X → V) (w : Fin N → Z → V) :
    PoolPrefix M x 0 w :=
  fun _ hi => False.elim (Nat.not_lt_zero _ hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safe_advance (ht : Safe M x i w t) (h : PoolPrefix M x i.val w) :
    PoolPrefix M x (i.val+1) (Function.update w i t) := by
  intro j hj
  have hji : j ≤ i := Nat.le_of_lt_succ hj
  have he : ∀ k, k < j → w k = Function.update w i t k := fun k hk =>
    (Function.update_of_ne (hk.trans_le hji).ne _ _).symm
  rcases hji.eq_or_lt with rfl | hlt
  · rw [Function.update_self]
    exact ht.congr he
  · rw [Function.update_of_ne hlt.ne]
    exact (h j hlt).congr he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.advance (h : PoolPrefix M x i.val w) (ht : Safe M x i w t) :
    PoolPrefix M x (i.val+1) (Function.update w i t) :=
  safe_advance ht h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PoolPrefix.congr {n : ℕ} (h : PoolPrefix M x n w)
    (he : ∀ i : Fin N, i.val < n → w i = w' i) : PoolPrefix M x n w' := by
  intro i hi
  rw [← he i hi]
  exact (h i hi).congr (fun j hj => he j (lt_trans (show j.val < i.val from hj) hi))
end
end Bounty.Regular82.Update
end SourceShiftPrefix
section SourceMatrixPassOffer
namespace Bounty.Regular82.MatrixPass
open Selection Update Path82 Finset
open scoped Classical
noncomputable section
variable {X V P J Z : Type} [Fintype X] [Fintype V] [Fintype P] [Fintype J] [Fintype Z]
  {I : J → Type} [∀ i, Fintype (I i)] {N B n : ℕ} {s : Fin N} {O : Finset X}
  {p₀ r₀ : J → ℕ} {M D copies : ℕ} {γ β p θ m δ η C : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem available (φ : P → V) (G : SimpleGraph V) (x : X → V)
    (w : Fin N → Z → V) (o : Fin n ≃ Marks B Z O s)
    (e : Z ≃ (Σ i, I i)) (a : Z → ℤ) (μ : ∀ i, Law (I i → P))
    (r : X → ℤ) (q : Fin N → Z → ℤ) (K : ℝ)
    (L : ℕ → (Fin N → Z → V) → Prop) (safe : (Z → P) → Prop)
    (ref : Law (Z → V))
    (hp : Packet.Pass (fun v j => G.Adj v (φ j)) (fun i => mark x w (o i))
      μ γ β p₀ r₀ M D copies)
    (ho : O.Nonempty) (hθ : 0 ≤ θ) (hm : m = p * Fintype.card Z)
    (hd : δ = θ * Fintype.card Z) (hK : Packet.budget Z β ≤ K)
    (hl : β ≤ p - 5 * θ) (hu : p + 5 * θ ≤ 1 - β)
    (ha : ∀ z, |(∑ u, (a u : ℝ)) / Fintype.card Z - a z| ≤ θ * O.card)
    (hr : ∀ i ∈ O, |(r i : ℝ) - m| ≤ 4 * δ)
    (hη : 0 < η) (hmass : η ≤ γ ^ (n * Fintype.card J))
    (hc : s.val < B → 2/η ≤ C)
    (href : s.val < B → ∀ t, (baseOn φ e μ).wt t = ref.wt t)
    (hs : (base e μ).prob (fun t => ¬safe t) ≤ η/2)
    (hsupp : ∀ t, 0 < (base e μ).wt t → safe t →
      L (s.val+1) (Function.update w s (φ ∘ t)) ∧ Update.records G x O r a (φ ∘ t)) :
    let v := visitOn φ G x w o e a μ γ
    v.Passed m δ K r ∧ (v.ok v.n (v.words G x w r q K) →
      ∃ ν : Law (Z → V), (s.val < B → ∀ t, ν.wt t ≤ C * ref.wt t) ∧
        ∀ t, 0 < ν.wt t → Cell.event v G x w r q K L t) := by
  intro v
  refine ⟨passed φ G x w o e a μ r hp ho hθ hm hd hK hl hu ha hr,?_⟩
  intro h
  obtain ⟨ν,hν,hv⟩ := admissibleOn φ G x w o e a μ r q K L safe
    hp.gamma hη hmass le_rfl hs hsupp h
  refine ⟨ν,?_,hv⟩
  intro hi t
  have hd' := hν t
  rw [href hi t] at hd'
  exact hd'.trans (mul_le_mul_of_nonneg_right (hc hi) (ref.nonneg t))
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_pool {Q : Type} (pools : LabelPools N B Q V)
    (φ : P → V) (G : SimpleGraph V) (x : X → V) (s : Fin N)
    (w : Fin N → Z → V) (e : Z ≃ (Σ i, I i)) (a : Z → ℤ) (μ : ∀ i, Law (I i → P))
    (r : X → ℤ) (hpre : PoolPrefix pools x s.val w)
    (hp : ∀ t, 0 < (base e μ).wt t → InPool pools s (φ ∘ t))
    (hr : ∀ t, 0 < (base e μ).wt t → Update.records G x O r a (φ ∘ t)) :
    ∀ t, 0 < (base e μ).wt t → Packet.clean (used B x s w) (φ ∘ t) →
      PoolPrefix pools x (s.val+1) (Function.update w s (φ ∘ t)) ∧
        Update.records G x O r a (φ ∘ t) := by
  intro t ht hc
  exact ⟨safe_advance ⟨hp t ht,hc⟩ hpre,hr t ht⟩
end
end Bounty.Regular82.MatrixPass
end SourceMatrixPassOffer
section SourceScheduleRound
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem round_sum (f : ι → ℝ) (u : ℤ) (hu : ∑ i, f i = u) :
    ∃ r : ι → ℤ, (∑ i, r i) = u ∧ ∀ i, |(r i : ℝ) - f i| < 1 := by
  let s := univ.filter fun i => (⌊f i⌋ : ℝ) < f i
  let d := u - ∑ i, ⌊f i⌋
  have he : (d : ℝ) = ∑ i, (f i - ⌊f i⌋) := by
    simp only [d, Int.cast_sub, Int.cast_sum, sum_sub_distrib, hu]
  have hd : 0 ≤ (d : ℝ) := by
    rw [he]
    exact sum_nonneg fun i _ => sub_nonneg.mpr (Int.floor_le _)
  have hs : (d : ℝ) ≤ s.card := by
    calc
      (d : ℝ) = ∑ i, (f i - ⌊f i⌋) := he
      _ ≤ ∑ i, (if i ∈ s then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro i _
        split_ifs with hi
        · linarith [Int.lt_floor_add_one (f i)]
        · simp [s] at hi
          exact sub_nonpos.mpr hi
      _ = s.card := by simp
  have hd' : (0 : ℤ) ≤ d := by exact_mod_cast hd
  have hs' : d ≤ (s.card : ℤ) := by exact_mod_cast hs
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show d.toNat ≤ s.card by omega)
  refine ⟨fun i => ⌊f i⌋ + if i ∈ t then 1 else 0, ?_, ?_⟩
  · simp only [sum_add_distrib, sum_boole]
    have h : univ.filter (· ∈ t) = t := by simp
    rw [h, hc, Int.toNat_of_nonneg hd']
    exact add_sub_cancel _ _
  · intro i
    have hu' := Int.lt_floor_add_one (f i)
    have hl := Int.floor_le (f i)
    by_cases hi : i ∈ t
    · have hlt := (mem_filter.mp (ht hi)).2
      simp only [hi, ↓reduceIte, Int.cast_add, Int.cast_one]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · simp only [hi, ↓reduceIte, add_zero]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem apportion [Nonempty ι] (u : ℤ) :
    ∃ r : ι → ℤ, (∑ i, r i) = u ∧
      ∀ i, |(r i : ℝ) - (u : ℝ) / Fintype.card ι| < 1 := by
  apply round_sum
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [mul_div_cancel₀ _ hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem peel (d : ι → ℤ) (m : ℕ) (hs : ∑ i, d i = 0)
    (hb : ∀ i, |d i| ≤ (m : ℤ) + 1) :
    ∃ q : ι → ℤ, (∑ i, q i) = 0 ∧ (∀ i, |q i| ≤ 1) ∧
      ∀ i, |d i - q i| ≤ (m : ℤ) := by
  let f : ι → ℝ := fun i => (d i : ℝ) / (m + 1 : ℝ)
  have hsum : ∑ i, f i = (↑(0 : ℤ) : ℝ) := by
    simp [f, ← sum_div, ← Int.cast_sum, hs]
  obtain ⟨q, hq, he⟩ := round_sum f 0 hsum
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hb' (i : ι) : |f i| ≤ 1 := by
    rw [show f i = _ from rfl, abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]
    exact_mod_cast hb i
  have hq' (i : ι) : |q i| ≤ 1 := by
    have ht : |(q i : ℝ)| < 2 := by
      calc
        _ = |(q i : ℝ) - f i + f i| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ < 2 := by linarith [he i, hb' i]
    have : |q i| < (2 : ℤ) := by exact_mod_cast ht
    omega
  refine ⟨q, hq, hq', fun i => ?_⟩
  have hd := abs_le.mp (hb i)
  have hqi := abs_le.mp (hq' i)
  have he' := abs_lt.mp (he i)
  have hpos : d i = m + 1 → q i = 1 := by
    intro h
    have hi : f i = 1 := by simp [f, h, div_self hm.ne']
    have h0 : (0 : ℝ) < q i := by linarith
    have : 0 < q i := by exact_mod_cast h0
    omega
  have hneg : d i = -((m : ℤ) + 1) → q i = -1 := by
    intro h
    have hi : f i = -1 := by simp only [f, h, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_div, div_self hm.ne']
    have h0 : (q i : ℝ) < 0 := by linarith
    have : q i < 0 := by exact_mod_cast h0
    omega
  have hn : 0 ≤ d i → 0 ≤ q i := by
    intro h
    have hi : 0 ≤ f i := by unfold f; positivity
    have h0 : (-1 : ℝ) < q i := by linarith
    have : -1 < q i := by exact_mod_cast h0
    omega
  have hp : d i ≤ 0 → q i ≤ 0 := by
    intro h
    have hi : f i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hm.le
    have h0 : (q i : ℝ) < 1 := by linarith
    have : q i < 1 := by exact_mod_cast h0
    omega
  rw [abs_le]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_correction {ρ : Type*} (t : Finset ρ) (d : ι → ℤ)
    (hs : ∑ i, d i = 0) (hb : ∀ i, |d i| ≤ (t.card : ℤ)) :
    ∃ c : ρ → ι → ℤ, (∀ s ∈ t, ∑ i, c s i = 0) ∧
      (∀ s ∈ t, ∀ i, |c s i| ≤ 1) ∧ ∀ i, ∑ s ∈ t, c s i = d i := by
  induction t using Finset.induction_on generalizing d with
  | empty =>
    refine ⟨fun _ _ => 0, by simp, by simp, fun i => ?_⟩
    have hi := hb i
    simp at hi
    simp [hi]
  | @insert a t ha ih =>
    simp only [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at hb
    obtain ⟨q, hq, hq', he⟩ := peel d t.card hs hb
    obtain ⟨c, hc, hc', hd⟩ := ih (fun i => d i - q i) (by simp [sum_sub_distrib, hs, hq]) he
    refine ⟨fun s i => if s = a then q i else c s i, ?_, ?_, ?_⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl|ht
      · simpa using hq
      · simpa [ne_of_mem_of_not_mem ht ha] using hc s ht
    · intro s hs
      rcases mem_insert.mp hs with rfl|ht
      · simpa using hq'
      · simpa [ne_of_mem_of_not_mem ht ha] using hc' s ht
    · intro i
      simp only [sum_insert ha, ↓reduceIte]
      have he' : ∑ s ∈ t, (if s = a then q i else c s i) = ∑ s ∈ t, c s i :=
        sum_congr rfl fun s ht => ite_eq_right (ne_of_mem_of_not_mem ht ha)
      rw [he', hd]
      abel
end Bounty.Regular82.Schedule
end SourceScheduleRound
section SourceScheduleScalar
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
variable {I S : Type*} [Fintype S] [Fintype I]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem apportioned (owner : S → I) (h : Function.Surjective owner) (U : I → ℤ) :
    ∃ u : S → ℤ, (∀ i, ∑ s : {s // owner s = i}, u s = U i) ∧
      ∀ s, |(u s : ℝ) - (U (owner s) : ℝ) /
        Fintype.card {t // owner t = owner s}| < 1 := by
  have H (i : I) : ∃ r : {s // owner s = i} → ℤ, (∑ s, r s) = U i ∧
      ∀ s, |(r s : ℝ) - (U i : ℝ) / Fintype.card {t // owner t = i}| < 1 := by
    obtain ⟨s, hs⟩ := h i
    let : Nonempty {s // owner s = i} := ⟨⟨s, hs⟩⟩
    exact apportion (U i)
  choose r hr he using H
  let u := fun s => r (owner s) ⟨s,rfl⟩
  refine ⟨u, ?_, fun s => he _ ⟨s,rfl⟩⟩
  intro i
  rw [← hr i]
  apply sum_congr rfl
  rintro ⟨s, rfl⟩ _
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balance_sum (owner : S → I) (U : I → ℤ) (u : S → ℤ) (V : S → I → ℤ)
    (h : ∀ i, ∑ s : {s // owner s = i}, u s = U i - ∑ s, V s i) :
    (∑ s, ((∑ i, V s i) + u s)) = ∑ i, U i := by
  rw [sum_add_distrib, ← Fintype.sum_fiberwise owner u]
  simp only [h, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := V)]
  abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_even (owner : S → I) (U : I → ℤ) (u : S → ℤ) (V : S → I → ℤ)
    (D : S → ℤ) (H : ℤ)
    (h : ∀ i, ∑ s : {s // owner s = i}, u s = U i - ∑ s, V s i)
    (hD : ∀ s, Even (D s)) (hU : Even (∑ i, U i)) :
    Even (∑ s, (H * D s - (∑ i, V s i) - u s)) := by
  simp only [← sub_add_eq_sub_sub, sum_sub_distrib, balance_sum owner U u V h]
  apply Even.sub _ hU
  rw [even_iff_two_dvd]
  exact dvd_sum fun s _ => ((hD s).mul_left H).two_dvd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem share_error {u U : ℤ} {m B p : ℝ} (hm : 0 < m)
    (hu : |(u : ℝ) - (U : ℝ) / m| ≤ 1) (h : |(U : ℝ) - m*p| ≤ B) :
    |(u : ℝ) - p| ≤ B/m + 1 := by
  have h' : |(U : ℝ)/m - p| ≤ B/m := by
    rw [show (U : ℝ)/m - p = ((U : ℝ) - m*p)/m by field_simp, abs_div, abs_of_pos hm]
    exact div_le_div_of_nonneg_right h hm.le
  exact (abs_sub_le _ ((U : ℝ)/m) _).trans (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_error {X : Type*} [Fintype X] (d : X → ℤ) (V : S → ℤ)
    (d₀ : X → ℝ) (V₀ : S → ℝ) {a b : ℝ}
    (hd : ∀ x, |(d x : ℝ) - d₀ x| ≤ a)
    (hv : ∀ s, |(V s : ℝ) - V₀ s| ≤ b) :
    |(((∑ x, d x) - ∑ s, V s : ℤ) : ℝ) - ((∑ x, d₀ x) - ∑ s, V₀ s)| ≤
      Fintype.card X * a + Fintype.card S * b := by
  have h1 := (abs_sum_le_sum_abs (fun x => (d x : ℝ) - d₀ x) univ).trans
    (sum_le_sum (s := univ) (fun x _ => hd x))
  have h2 := (abs_sum_le_sum_abs (fun s => (V s : ℝ) - V₀ s) univ).trans
    (sum_le_sum (s := univ) (fun s _ => hv s))
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h1 h2
  simp only [Int.cast_sub, Int.cast_sum]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h1 h2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem message_count (H k : ℕ) :
    Fintype.card (S → I → Fin (H*k+1)) = (1+H*k)^(Fintype.card S * Fintype.card I) := by
  simp [← pow_mul, Nat.mul_comm, Nat.add_comm]
end Bounty.Regular82.Schedule
end SourceScheduleScalar
section SourceScheduleTotals
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
noncomputable section
variable {S I : Type*} [Fintype S] [Fintype I]
variable (owner : S → I) (h : Function.Surjective owner)
    (U : I → ℤ) (V : S → I → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shares (owner : S → I) (h : Function.Surjective owner)
    (U : I → ℤ) (V : S → I → ℤ) : S → ℤ :=
  (apportioned owner h (fun b => U b - ∑ s, V s b)).choose
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shares_sum (b : I) :
    ∑ s : {s // owner s = b}, shares owner h U V s = U b - ∑ s, V s b :=
  (apportioned owner h (fun b => U b - ∑ s, V s b)).choose_spec.1 b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shares_even (D : S → ℤ) (H : ℤ)
    (hD : ∀ s, Even (D s)) (hU : Even (∑ i, U i)) :
    Even (∑ s, (H * D s - ((∑ b, V s b) + shares owner h U V s))) := by
  simp only [sub_add_eq_sub_sub]
  exact crossing_even owner U _ V D H (shares_sum owner h U V) hD hU
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shares_error (s : S) {E p : ℝ}
    (hb : |((U (owner s) - ∑ j, V j (owner s) : ℤ) : ℝ) -
      Fintype.card {j // owner j = owner s} * p| ≤ E) :
    |(shares owner h U V s : ℝ) - p| ≤
      E / Fintype.card {j // owner j = owner s} + 1 := by
  let : Nonempty {j // owner j = owner s} := ⟨⟨s,rfl⟩⟩
  exact share_error (by positivity)
    ((apportioned owner h (fun b => U b - ∑ j, V j b)).choose_spec.2 s).le hb
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_block (b : I) (p : ℝ) :
    ((∑ _ : S, p) - ∑ j : S, if owner j = b then 0 else p) =
      Fintype.card {j // owner j = b} * p := by
  rw [← sum_sub_distrib]
  have ht (j : S) : p - (if owner j = b then 0 else p) =
      if owner j = b then p else 0 := by split <;> simp
  simp only [ht, ← sum_filter, Fintype.card_subtype, sum_const, nsmul_eq_mul]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_estimate {X : Type*} [Fintype X] (d : X → ℤ) (b : I) (μ : ℝ)
    {e f : ℝ}
    (hd : ∀ i, |(d i : ℝ) - Fintype.card S * μ| ≤ e)
    (hv : ∀ j, |(V j b : ℝ) - (if owner j = b then 0 else Fintype.card X * μ)| ≤ f) :
    |(((∑ i, d i) - ∑ j, V j b : ℤ) : ℝ) -
      Fintype.card {j // owner j = b} * (Fintype.card X * μ)| ≤
      Fintype.card X * e + Fintype.card S * f := by
  rw [← ideal_block owner b]
  have hs : (∑ _ : S, (Fintype.card X : ℝ) * μ) =
      ∑ _ : X, (Fintype.card S : ℝ) * μ := by simp [mul_left_comm]
  rw [hs]
  exact block_error d (fun j => V j b) _ _ hd hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem average_error {u : ℤ} {p b : ℝ} (hb : 0 < b)
    (h : |(u : ℝ) - b * p| ≤ b) : |(u : ℝ) / b - p| ≤ 1 := by
  rw [show (u : ℝ)/b - p = ((u : ℝ) - b*p)/b by field_simp,
    abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul]
  exact h
end
end Bounty.Regular82.Schedule
end SourceScheduleTotals
section SourceSchedulePotential
namespace Bounty.Regular82.Schedule
open Finset Real
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def drift (a x : ℝ) : ℝ := if 0 ≤ x then -a else a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_drift {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |drift a x| = a := by
  unfold drift
  split <;> simp [abs_of_nonneg ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def phi (l : ℝ) (e : ι → ℝ) : ℝ := ∑ i, cosh (l * e i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phi_nonneg (l : ℝ) (e : ι → ℝ) : 0 ≤ phi l e :=
  sum_nonneg fun _ _ => (cosh_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cosh_taylor (x : ℝ) {z h : ℝ} (hz : |z| ≤ h) (hh : h ≤ 1) :
    cosh (x + z) ≤ (1 + h^2) * cosh x + z * sinh x := by
  have hs : z^2 ≤ h^2 := by nlinarith [sq_abs z, abs_nonneg z]
  have h1 := (abs_le.mp (abs_exp_sub_one_sub_id_le (hz.trans hh))).2
  have h2 := (abs_le.mp (abs_exp_sub_one_sub_id_le
      (show |-z| ≤ 1 by simpa using hz.trans hh))).2
  rw [cosh_eq, cosh_eq, sinh_eq, exp_add, neg_add, exp_add]
  have he1 := mul_le_mul_of_nonneg_left
    (show exp z ≤ 1 + z + h^2 by linarith) (exp_pos x).le
  have he2 := mul_le_mul_of_nonneg_left
    (show exp (-z) ≤ 1 - z + h^2 by linarith) (exp_pos (-x)).le
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_sinh_le (x : ℝ) : |sinh x| ≤ cosh x := by
  have h1 := exp_pos x
  have h2 := exp_pos (-x)
  rw [← cosh_add_sinh] at h1
  rw [← cosh_sub_sinh] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem drift_gain (x : ℝ) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) :
    l * drift a x * sinh (l * x) ≤ l * a * (1 - cosh (l * x)) := by
  unfold drift
  split
  next hx =>
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl hx))
    rw [← cosh_sub_sinh] at h
    linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hl ha)]
  next hx =>
    have h := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl (le_of_not_ge hx))
    rw [← cosh_add_sinh] at h
    linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hl ha)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_bound (e : ι → ℝ) {a l H : ℝ}
    (ha : 0 ≤ a) (hl : 0 ≤ l) (haH : a ≤ H) (hh : l * H ≤ 1) :
    phi l (fun i => e i + drift a (e i)) ≤
      (1 + (l * H)^2 - l * a) * phi l e + l * a * Fintype.card ι := by
  calc
    _ ≤ ∑ i, ((1 + (l * H)^2 - l * a) * cosh (l * e i) + l * a) := by
      apply sum_le_sum
      intro i _
      have hz : |l * drift a (e i)| ≤ l * H := by
        rw [abs_mul, abs_of_nonneg hl, abs_drift ha]
        exact mul_le_mul_of_nonneg_left haH hl
      dsimp only
      rw [mul_add]
      linarith [cosh_taylor (l * e i) hz hh, drift_gain (e i) ha hl]
    _ = _ := by simp [phi, sum_add_distrib, ← mul_sum, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outsideEvent_scalar (x : ℝ) (w v : Ω → ℝ) {pH l H δ : ℝ}
    (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (hv : ∀ o, |v o - pH| ≤ H) (hm : |(∑ o, w o * v o) - pH| ≤ δ)
    (hl : 0 ≤ l) (hh : l * H ≤ 1) :
    ∑ o, w o * cosh (l * (x + (v o - pH))) ≤
      (1 + (l * H)^2 + l * δ) * cosh (l * x) := by
  let c := (1 + (l * H)^2) * cosh (l * x)
  let b := l * sinh (l * x)
  have h1 : |b| ≤ l * cosh (l * x) := by
    rw [show b = _ from rfl, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (abs_sinh_le _) hl
  have h2 : b * ((∑ o, w o * v o) - pH) ≤ l * cosh (l * x) * δ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul h1 hm (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∑ o, (w o * c + (w o * v o - w o * pH) * b) := by
      apply sum_le_sum
      intro o _
      have hz : |l * (v o - pH)| ≤ l * H := by
        rw [abs_mul, abs_of_nonneg hl]
        exact mul_le_mul_of_nonneg_left (hv o) hl
      rw [mul_add]
      have h := mul_le_mul_of_nonneg_left (cosh_taylor (l * x) hz hh) (hw o)
      dsimp [c, b]
      linarith
    _ = c + b * ((∑ o, w o * v o) - pH) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, ← sum_mul, hn]
      ring
    _ ≤ _ := by unfold c; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outsideEvent_bound (e : ι → ℝ) (w : Ω → ℝ) (v : Ω → ι → ℝ) {pH l H δ : ℝ}
    (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (hv : ∀ o i, |v o i - pH| ≤ H)
    (hm : ∀ i, |(∑ o, w o * v o i) - pH| ≤ δ)
    (hl : 0 ≤ l) (hh : l * H ≤ 1) :
    ∑ o, w o * phi l (fun i => e i + (v o i - pH)) ≤
      (1 + (l * H)^2 + l * δ) * phi l e := by
  simp only [phi, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ =>
    outsideEvent_scalar (e i) w (fun o => v o i) hw hn (fun o => hv o i) (hm i) hl hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_bound {e : ι → ℝ} {l M : ℝ}
    (hl : 0 < l) (h : phi l e ≤ M) (i : ι) :
    |e i| ≤ log (2 * M) / l := by
  have h1 : cosh (l * e i) ≤ M :=
    (single_le_sum (f := fun j => cosh (l * e j))
      (fun _ _ => (cosh_pos _).le) (mem_univ i)).trans h
  have h2 : exp (l * |e i|) ≤ 2 * M := by
    rw [← abs_of_pos hl, ← abs_mul]
    rw [← cosh_abs, cosh_eq] at h1
    linarith [exp_pos (-|l * e i|)]
  rw [le_div_iff₀ hl, mul_comm]
  exact (le_log_iff_exp_le ((exp_pos _).trans_le h2)).mpr h2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_bound {e : ι → ℝ} {l U : ℝ}
    (hl : 0 ≤ l) (h : ∀ i, |e i| ≤ U) :
    phi l e ≤ Fintype.card ι * exp (l * U) := by
  calc
    _ ≤ ∑ _ : ι, exp (l * U) := by
      apply sum_le_sum
      intro i _
      have hi := abs_le.mp (h i)
      have h1 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.2 hl)
      have h2 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le.mp hi.1) hl)
      rw [cosh_eq]
      rw [mul_neg] at h2
      linarith
    _ = _ := by simp
end
end Bounty.Regular82.Schedule
end SourceSchedulePotential
section SourceScheduleRows
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mean (v : ι → ℝ) := (∑ i, v i) / Fintype.card ι
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_bound (v : ι → ℝ) {A : ℝ} (h : ∀ i, |v i| ≤ A) :
    |mean v| ≤ A := by
  have hp : (0 : ℝ) < Fintype.card ι := by positivity
  rw [mean, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i, |v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, A := sum_le_sum fun i _ => h i
    _ = _ := by simp [mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_mean (v : ι → ℝ) : Fintype.card ι * mean v = ∑ i, v i := by
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel₀ _ hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ideal (u : ℤ) (z err : ι → ℝ) (i : ι) :=
  (u : ℝ) / Fintype.card ι + (z i - mean z) - err i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ideal_sum (u : ℤ) (z err : ι → ℝ) (he : ∑ i, err i = 0) :
    ∑ i, ideal u z err i = (u : ℝ) := by
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [ideal, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    card_mean, he, mul_div_cancel₀ _ hp, sub_self, add_zero, sub_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rounded (u : ℤ) (z err : ι → ℝ) : ι → ℤ :=
  if h : ∑ i, err i = 0 then (round_sum _ u (ideal_sum u z err h)).choose
  else fun _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carry (u : ℤ) (z err : ι → ℝ) (i : ι) :=
  (rounded u z err i : ℝ) - ideal u z err i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Small (err : ι → ℝ) : Prop where
  total : ∑ i, err i = 0
  bound : ∀ i, |err i| < 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rounded_spec (u : ℤ) (z err : ι → ℝ) (he : ∑ i, err i = 0) :
    ∑ i, rounded u z err i = u ∧ Small (carry u z err) := by
  have h := (round_sum _ u (ideal_sum u z err he)).choose_spec
  have hs : ∑ i, rounded u z err i = u := by simpa [rounded, he] using h.1
  refine ⟨hs, ?_, ?_⟩
  · unfold carry
    rw [sum_sub_distrib, ← Int.cast_sum, hs, ideal_sum u z err he, sub_self]
  · intro i
    simpa [carry, rounded, he] using h.2 i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rounded_bound {u : ℤ} {z err : ι → ℝ} {a pH : ℝ}
    (hz : ∀ i, |z i| ≤ a) (he : Small err)
    (hu : |(u : ℝ) / Fintype.card ι - pH| ≤ 1) (i : ι) :
    |(rounded u z err i : ℝ) - pH| ≤ 2 * a + 3 := by
  have h1 := abs_lt.mp ((rounded_spec u z err he.total).2.bound i)
  unfold carry ideal at h1
  have h2 := abs_le.mp (hz i)
  have h3 := abs_le.mp (mean_bound z hz)
  have h4 := abs_lt.mp (he.bound i)
  have h5 := abs_le.mp hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure State (ι : Type*) where
  raw : ι → ℝ
  err : ι → ℝ
  net : ι → ℤ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def State.Valid (s : State ι) : Prop :=
  Small s.err ∧ ∃ c : ℝ, ∀ i, (s.net i : ℝ) = s.raw i + s.err i + c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def start (d : ι → ℤ) (c : ℝ) : State ι :=
  ⟨fun i => (d i : ℝ) - c, fun _ => 0, d⟩
omit [Nonempty ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem start_valid (d : ι → ℤ) (c : ℝ) : (start d c).Valid := by
  refine ⟨⟨by simp [start], by simp [start]⟩, c, ?_⟩
  simp [start]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def State.outsideEvent (s : State ι) (v : ι → ℤ) (pH : ℝ) : State ι :=
  ⟨fun i => s.raw i + ((v i : ℝ) - pH), s.err, fun i => s.net i + v i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def State.owner (s : State ι) (z : ι → ℝ) (u : ℤ) : State ι :=
  ⟨fun i => s.raw i + z i, carry u z s.err, fun i => s.net i + rounded u z s.err i⟩
omit [Nonempty ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem State.outsideEvent_valid {s : State ι} (hs : s.Valid) (v : ι → ℤ) (pH : ℝ) :
    (s.outsideEvent v pH).Valid := by
  obtain ⟨h, c, hc⟩ := hs
  refine ⟨h, c + pH, fun i => ?_⟩
  simp only [outsideEvent, Int.cast_add, hc]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem State.owner_valid {s : State ι} (hs : s.Valid) (z : ι → ℝ) (u : ℤ) :
    (s.owner z u).Valid := by
  obtain ⟨h, c, hc⟩ := hs
  refine ⟨(rounded_spec u z s.err h.total).2, c + (u : ℝ) / Fintype.card ι - mean z,
    fun i => ?_⟩
  simp only [owner, Int.cast_add, hc, carry, ideal]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem State.net_bound {s : State ι} (hs : s.Valid) (hn : ∑ i, s.net i = 0)
    {B : ℝ} (hb : ∀ i, |s.raw i| ≤ B) (i : ι) : |(s.net i : ℝ)| ≤ 2 * B + 1 := by
  obtain ⟨h, c, hc⟩ := hs
  have hsum : ∑ i, (s.net i : ℝ) = 0 := by rw [← Int.cast_sum, hn, Int.cast_zero]
  simp only [hc, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, h.total, add_zero]
    at hsum
  have hc' : c = -mean s.raw := by
    apply mul_left_cancel₀ (show (Fintype.card ι : ℝ) ≠ 0 by positivity)
    rw [mul_neg, card_mean]
    linarith
  have h1 := abs_le.mp (mean_bound s.raw hb)
  have h2 := abs_le.mp (hb i)
  have h3 := abs_lt.mp (h.bound i)
  rw [hc, hc']
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end
end Bounty.Regular82.Schedule
end SourceScheduleRows
section SourceScheduleExact
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Input (ι : Type*) where
  d : ι → ℤ
  c : ℝ
  pH : ℝ
  a : ℝ
  own : ℕ → Bool
  u : ℕ → ℤ
  v : ℕ → ι → ℤ
namespace Input
variable (p : Input ι)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def run : ℕ → State ι
  | 0 => start p.d p.c
  | n + 1 =>
    let s := run n
    if p.own n then s.owner (fun i => drift p.a (s.raw i)) (p.u n)
    else s.outsideEvent (p.v n) p.pH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def provisional (n : ℕ) : ι → ℤ :=
  let s := p.run n
  if p.own n then rounded (p.u n) (fun i => drift p.a (s.raw i)) s.err
  else p.v n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def total (n : ℕ) : ℤ :=
  if p.own n then p.u n else ∑ i, p.v n i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid (n : ℕ) : (p.run n).Valid := by
  induction n with
  | zero => exact start_valid _ _
  | succ n ih =>
    rw [run]
    split
    · exact State.owner_valid ih _ _
    · exact State.outsideEvent_valid ih _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem provisional_sum (n : ℕ) : ∑ i, p.provisional n i = p.total n := by
  by_cases hn : p.own n
  · simp only [provisional, total, hn, ↓reduceIte]
    exact (rounded_spec _ _ _ (p.valid n).1.total).1
  · simp [provisional, total, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem provisional_bound (ha : 0 ≤ p.a) (n : ℕ) (hn : p.own n)
    (hu : |(p.u n : ℝ) / Fintype.card ι - p.pH| ≤ 1) (i : ι) :
    |(p.provisional n i : ℝ) - p.pH| ≤ 2 * p.a + 3 := by
  simp only [provisional, hn, ↓reduceIte]
  exact rounded_bound (fun _ => (abs_drift ha _).le) (p.valid n).1 hu i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem net_eq (n : ℕ) (i : ι) :
    (p.run n).net i = p.d i + ∑ j ∈ range n, p.provisional j i := by
  induction n with
  | zero => simp [run, start]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, run]
    by_cases hn : p.own n <;> simp [hn, provisional, State.owner, State.outsideEvent]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem net_total (n : ℕ) :
    ∑ i, (p.run n).net i = (∑ i, p.d i) + ∑ j ∈ range n, p.total j := by
  simp only [net_eq, sum_add_distrib]
  rw [sum_comm (s := univ) (t := range n)]
  simp only [provisional_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefix_eq {v : ℕ → ι → ℤ} {n : ℕ} (h : ∀ j < n, p.v j = v j) :
    p.run n = ({ p with v := v } : Input ι).run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih (fun j hj => h j (by omega)), h n (by omega)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_prefix_eq {v : ℕ → ι → ℤ} {n : ℕ}
    (h : ∀ j < n, p.v j = v j) (hn : p.own n) :
    p.provisional n = ({ p with v := v } : Input ι).provisional n := by
  simp only [provisional, hn, ↓reduceIte, p.prefix_eq h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem raw_eq (u : ℕ → ℤ) (n : ℕ) :
    (p.run n).raw = (({ p with u := u } : Input ι).run n).raw := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : p.own n <;> simp [run, hn, State.owner, State.outsideEvent, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem correct (n : ℕ) (t : Finset ℕ) (ht : t ⊆ range n)
    (ht' : ∀ j ∈ t, p.own j)
    (ha : 0 ≤ p.a)
    (hu : ∀ j < n, p.own j → |(p.u j : ℝ) / Fintype.card ι - p.pH| ≤ 1)
    (hs : (∑ i, p.d i) + ∑ j ∈ range n, p.total j = 0)
    {B : ℝ} (hb : ∀ i, |(p.run n).raw i| ≤ B) (hB : 2 * B + 1 ≤ t.card) :
    ∃ r : ℕ → ι → ℤ, (∀ j, j ∉ t → r j = p.provisional j) ∧
      (∀ j, ∑ i, r j i = p.total j) ∧
      (∀ j, ¬p.own j → r j = p.v j) ∧
      (∀ j < n, p.own j → ∀ i, |(r j i : ℝ) - p.pH| ≤ 2 * p.a + 4) ∧
      ∀ i, p.d i + ∑ j ∈ range n, r j i = 0 := by
  have hzero := (p.net_total n).trans hs
  have hsmall (i : ι) : |-(p.run n).net i| ≤ (t.card : ℤ) := by
    rw [abs_neg]
    exact_mod_cast (State.net_bound (p.valid n) hzero hb i).trans hB
  obtain ⟨c, hc, hc', hc''⟩ := tail_correction t (fun i => -(p.run n).net i)
    (by simp [sum_neg_distrib, hzero]) hsmall
  let f := fun j i => if j ∈ t then c j i else 0
  have hf (j : ℕ) : ∑ i, f j i = 0 := by
    by_cases hj : j ∈ t
    · simpa [f, hj] using hc j hj
    · simp [f, hj]
  have hf' (j : ℕ) (i : ι) : |(f j i : ℝ)| ≤ 1 := by
    by_cases hj : j ∈ t
    · simp only [f, hj, ↓reduceIte]
      exact_mod_cast hc' j hj i
    · simp [f, hj]
  have hf'' (i : ι) : ∑ j ∈ range n, f j i = -(p.run n).net i := by
    have hfilter : (range n).filter (· ∈ t) = t := by
      ext j
      exact mem_filter.trans ⟨fun h => h.2, fun hj => ⟨ht hj, hj⟩⟩
    simp only [f, ← sum_filter, hfilter, hc'']
  refine ⟨fun j i => p.provisional j i + f j i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [f, hj]
  · intro j
    rw [sum_add_distrib, hf, add_zero, provisional_sum]
  · intro j hj
    have hnot : j ∉ t := fun h => hj (ht' j h)
    simp [f, hnot, provisional, hj]
  · intro j hj ho i
    rw [Int.cast_add, add_sub_right_comm]
    apply (abs_add_le _ _).trans
    linarith [p.provisional_bound ha j ho (hu j hj ho) i, hf' j i]
  · intro i
    rw [sum_add_distrib, hf'', ← add_assoc, ← net_eq, add_neg_cancel]
end Input
end
end Bounty.Regular82.Schedule
end SourceScheduleExact
section SourceScheduleCycle
namespace Bounty.Regular82.Schedule
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem growth_power {J : ℕ} {μ L : ℝ} (hμ : 0 ≤ μ) (hL : L ≤ 1)
    (h : J * μ ≤ L / 6) :
    (1 + μ)^J ≤ 1 + L / 3 := by
  have h1 : 0 ≤ (J : ℝ) * μ := by positivity
  have h2 := abs_exp_sub_one_le (show |(J : ℝ) * μ| ≤ 1 by
    rw [abs_of_nonneg h1]
    linarith)
  rw [abs_of_nonneg h1] at h2
  calc
    _ ≤ (exp μ)^J := pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp μ]) _
    _ = _ := (exp_nat_mul μ J).symm
    _ ≤ _ := by linarith [(abs_le.mp h2).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycle (P : ℕ → ℝ) {J j : ℕ} (hj : j < J) {b L μ : ℝ}
    (hb : 0 ≤ b) (hl : 0 ≤ L) (hL : L ≤ 1) (hμ : 0 ≤ μ)
    (h : J * μ ≤ L / 6) (hn : ∀ t, 0 ≤ P t)
    (ho : P (j + 1) ≤ (1 + μ - L) * P j + L * b)
    (he : ∀ t < J, t ≠ j → P (t + 1) ≤ (1 + μ) * P t) :
    P J ≤ (1 - L / 6) * P 0 + 2 * L * b := by
  have hu : μ ≤ 1 := by
    have hj' : (1 : ℝ) ≤ J := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le j |>.trans_lt hj)
    nlinarith
  have hp : ∀ n ≤ J, P n ≤ (1 + μ)^n *
      (if j < n then (1 - L / 2) * P 0 + L * b else P 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hnJ
      have hp' := ih (by omega)
      by_cases hnj : n = j
      · subst n
        simp only [lt_self_iff_false, ↓reduceIte] at hp'
        simp only [Nat.lt_succ_self, ↓reduceIte]
        have ha : 0 ≤ 1 + μ - L := by linarith
        have hc : 1 + μ - L ≤ (1 + μ) * (1 - L / 2) := by nlinarith
        calc
          P (j + 1) ≤ _ := ho
          _ ≤ (1 + μ) * (1 - L / 2) * ((1 + μ)^j * P 0) + (1 + μ)^(j+1) * (L*b) := by
            apply add_le_add
            · exact mul_le_mul hc hp' (hn j) (ha.trans hc)
            · exact le_mul_of_one_le_left (mul_nonneg hl hb)
                (one_le_pow₀ (by linarith))
          _ = _ := by rw [pow_succ]; ring
      · have ht : j < n + 1 ↔ j < n := by omega
        rw [if_congr ht rfl rfl, pow_succ']
        exact (he n (by omega) hnj).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hp' (by positivity))
  have htop := hp J le_rfl
  rw [ite_eq_left hj, mul_add, ← mul_assoc] at htop
  have hg := growth_power hμ hL h
  have hm : (1 + μ)^J * (1 - L / 2) ≤ (1 - L / 6) := by
    nlinarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ 1 - L / 2 by linarith)]
  apply htop.trans
  apply add_le_add (mul_le_mul_of_nonneg_right hm (hn 0))
  rw [mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hl hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycles (P : ℕ → ℝ) {m : ℕ} {b L U : ℝ}
    (hb : 0 ≤ b) (hL : L ≤ 1) (hu : U ≤ m * (L / 6))
    (hi : P 0 ≤ b * exp U)
    (hc : ∀ t < m, P (t + 1) ≤ (1 - L / 6) * P t + 2 * L * b) :
    P m ≤ 13 * b := by
  have hp : 0 ≤ 1 - L / 6 := by linarith
  have h : ∀ n ≤ m, P n ≤ (1 - L / 6)^n * (b * exp U) + 12 * b := by
    intro n
    induction n with
    | zero => intro _; rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      intro hnm
      have hn := mul_le_mul_of_nonneg_left (ih (by omega)) hp
      rw [pow_succ]
      linarith [hc n hnm]
  have h1 : (1 - L / 6)^m * exp U ≤ 1 := by
    calc
      _ ≤ exp (-(L / 6))^m * exp U := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp (by linarith [add_one_le_exp (-(L / 6))]) m) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, exp_le_one_iff]
        linarith
  linarith [h m le_rfl, mul_le_mul_of_nonneg_left h1 hb]
end Bounty.Regular82.Schedule
end SourceScheduleCycle
section SourceScheduleLaw
namespace Bounty.Regular82.Schedule.Input
open Finset Selection
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι] {I : Type} [Fintype I] {A : I → Type}
  [∀ j, Fintype (A j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def realize (p : Input ι) (v : ∀ j, A j → ι → ℤ) (label : ℕ → I) (x : ∀ j, A j) : Input ι :=
  { p with v := fun t => v (label t) (x (label t)) }
variable (p : Input ι) (v : ∀ j, A j → ι → ℤ) (label : ℕ → I) (w : ∀ j, Law (A j))
omit [Fintype I] [∀ j, Fintype (A j)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem past (j : ℕ) (hj : ∀ t < j, label t ≠ label j)
    (x : ∀ j, A j) (a : A (label j)) :
    (p.realize v label (Function.update x (label j) a)).run j = (p.realize v label x).run j := by
  apply (p.realize v label (Function.update x (label j) a)).prefix_eq (v := (p.realize v label x).v)
  intro t ht
  simp [realize, hj t ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (l : ℝ) (n : ℕ) (x : ∀ j, A j) := phi l ((p.realize v label x).run n).raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def expected (l : ℝ) (n : ℕ) := (Law.product w).mean (p.cost v label l n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expected_nonneg (l : ℝ) (n : ℕ) : 0 ≤ p.expected v label w l n :=
  (Law.product w).mean_nonneg fun _ => phi_nonneg _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expected_start {l U : ℝ} (hl : 0 ≤ l)
    (h : ∀ i, |(p.d i : ℝ) - p.c| ≤ U) :
    p.expected v label w l 0 ≤ Fintype.card ι * Real.exp (l * U) :=
  (Law.product w).mean_le fun _ => initial_bound hl h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expected_owner (n : ℕ) (hn : p.own n)
    {l H δ : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ p.a) (haH : p.a ≤ H)
    (hh : l * H ≤ 1) (hδ : 0 ≤ δ) :
    p.expected v label w l (n+1) ≤
    (1 + ((l*H)^2 + l*δ) - l*p.a) * p.expected v label w l n + l*p.a*Fintype.card ι := by
  let μ := Law.product w
  let b : ℝ := l*p.a * Fintype.card ι
  let q := (1 + ((l*H)^2 + l*δ) - l*p.a)
  calc
    _ ≤ μ.mean (fun x => q * p.cost v label l n x + b) := by
      apply μ.mean_mono
      intro x
      let s := (p.realize v label x).run n
      have h : (p.realize v label x).own n := hn
      have hstep : p.cost v label l (n+1) x = phi l (fun i => s.raw i + drift p.a (s.raw i)) := by
        unfold cost
        rw [run, ite_eq_left h]
        rfl
      rw [hstep]
      apply (owner_bound _ ha hl haH hh).trans
      exact add_le_add (mul_le_mul_of_nonneg_right
        (show 1 + (l*H)^2 - l*p.a ≤ q by unfold q; nlinarith)
        (phi_nonneg _ _)) le_rfl
    _ = _ := by rw [μ.mean_add, μ.mul_mean, μ.mean_const]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expected_outsideEvent (j : ℕ) (hj' : ∀ t < j, label t ≠ label j) (hj : ¬p.own j)
    {l H δ : ℝ} (hl : 0 ≤ l) (hh : l * H ≤ 1)
    (hv : ∀ o i, |(v (label j) o i : ℝ) - p.pH| ≤ H)
    (hm : ∀ i, |(w (label j)).mean (fun o => (v (label j) o i : ℝ)) - p.pH| ≤ δ) :
    p.expected v label w l (j+1) ≤ (1 + ((l*H)^2 + l*δ)) * p.expected v label w l j := by
  unfold expected
  rw [Law.resample_one w (label j), ← Law.mul_mean]
  apply Law.mean_mono
  intro x
  let e := ((p.realize v label x).run j).raw
  have hstep (o : A (label j)) :
      p.cost v label l (j+1) (Function.update x (label j) o) =
      phi l (fun i => e i + ((v (label j) o i : ℝ) - p.pH)) := by
    have hjf : ¬(p.realize v label (Function.update x (label j) o)).own j := hj
    unfold cost
    rw [run, ite_eq_right hjf, past _ _ _ _ hj']
    have hv' : (p.realize v label (Function.update x (label j) o)).v j = v (label j) o := by simp [realize]
    rw [hv']
    rfl
  simp only [hstep, ← add_assoc (1 : ℝ)]
  exact outsideEvent_bound e (w (label j)).wt (fun o i => (v (label j) o i : ℝ)) (w (label j)).nonneg (w (label j)).total
    hv hm hl hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget {N J m : ℕ} (hN : N = m * J)
    (hlabel : ∀ j < N, ∀ i < j, label i ≠ label j)
    (hcycle : ∀ t < m, ∃ j < J, ∀ k < J, p.own (t*J + k) ↔ k = j)
    {l H δ U : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ p.a) (haH : p.a ≤ H)
    (hh : l * H ≤ 1) (hδ : 0 ≤ δ) (hμ : J * ((l*H)^2 + l*δ) ≤ (l*p.a)/6)
    (hu : l * U ≤ m * (l*p.a / 6))
    (hd : ∀ i, |(p.d i : ℝ) - p.c| ≤ U)
    (hv : ∀ j < N, ¬p.own j → ∀ o i, |(v (label j) o i : ℝ) - p.pH| ≤ H)
    (hm : ∀ j < N, ¬p.own j → ∀ i, |(w (label j)).mean (fun o => (v (label j) o i : ℝ)) - p.pH| ≤ δ) :
    p.expected v label w l N ≤ 13 * Fintype.card ι := by
  let P := p.expected v label w l
  have hL : l*p.a ≤ 1 := (mul_le_mul_of_nonneg_left haH hl).trans hh
  have hstep (t : ℕ) (ht : t < m) :
      P ((t+1)*J) ≤ (1 - l*p.a / 6) * P (t*J) + 2*(l*p.a)*Fintype.card ι := by
    obtain ⟨j, hj, he⟩ := hcycle t ht
    have ho := p.expected_owner v label w (t*J + j) ((he j hj).mpr rfl) hl ha haH hh hδ
    have hnext (k : ℕ) (hk : k < J) (hne : k ≠ j) :
        P (t*J + (k+1)) ≤ (1+((l*H)^2 + l*δ))*P (t*J + k) := by
      have hlt : t*J + k < N := by
        have ht' := Nat.mul_le_mul_right J (show t + 1 ≤ m from ht)
        rw [add_mul, one_mul] at ht'
        omega
      have hn : ¬ p.own (t*J+k) := fun hh' => hne ((he k hk).mp hh')
      rw [← add_assoc]
      exact p.expected_outsideEvent v label w _ (hlabel _ hlt) hn hl hh (hv _ hlt hn) (hm _ hlt hn)
    rw [add_mul, one_mul]
    have hc := cycle (fun k => P (t*J+k)) hj (by positivity : (0 : ℝ) ≤ Fintype.card ι)
      (mul_nonneg hl ha) hL (by positivity) hμ
      (fun _ => p.expected_nonneg v label w _ _) (by rw [← add_assoc]; exact ho) hnext
    simpa only [add_zero] using hc
  have hb := cycles (fun t => P (t*J)) (by positivity : (0 : ℝ) ≤ Fintype.card ι)
    hL hu (by rw [zero_mul]; exact p.expected_start v label w hl hd) hstep
  rw [hN]
  exact hb
end
end Bounty.Regular82.Schedule.Input
end SourceScheduleLaw
section SourceScheduleSuccess
namespace Bounty.Regular82.Schedule
open Finset Selection
open scoped Classical
variable {ι : Type} [Fintype ι] [Nonempty ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Input.Agreement (p : Input ι) (N : ℕ) : Prop :=
  (∀ j < N, p.own j → |(p.u j : ℝ) / Fintype.card ι - p.pH| ≤ 1) ∧
  (∑ i, p.d i) + ∑ j ∈ range N, p.total j = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Input.Scheduled (p : Input ι) (N : ℕ) (t : Finset ℕ) : Prop :=
  ∃ r : ℕ → ι → ℤ, (∀ j, j ∉ t → r j = p.provisional j) ∧
    (∀ j, ∑ i, r j i = p.total j) ∧
    (∀ j, ¬p.own j → r j = p.v j) ∧
    (∀ j < N, p.own j → ∀ i, |(r j i : ℝ) - p.pH| ≤ 2 * p.a + 4) ∧
    ∀ i, p.d i + ∑ j ∈ range N, r j i = 0
variable {B X : Type} [Fintype B] [Fintype X]
  {Y : B → Type} [∀ b, Fintype (Y b)] [∀ b, Nonempty (Y b)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_rows (μ : Law X) (p : ∀ b, X → Input (Y b)) (u : B → X → ℕ → ℤ)
    (t : B → Finset ℕ) (N : ℕ) (l k : ℝ)
    (hk : (∑ b, (Fintype.card (Y b) : ℝ)) = k) (hk' : 0 < k) (hl : 0 < l)
    (ha : ∀ b x, 0 ≤ (p b x).a) (ht : ∀ b, t b ⊆ range N)
    (ho : ∀ b x, ∀ j ∈ t b, (p b x).own j)
    (hsize : ∀ b, 2 * (Real.log (2000*k) / l) + 1 ≤ (t b).card)
    (hb : ∀ b, μ.mean (fun x => phi l ((p b x).run N).raw) ≤
      13 * Fintype.card (Y b))
    (good : X → Prop) {ε : ℝ} (hg : 1 - ε ≤ μ.prob good)
    (hu : ∀ x, good x → ∀ b, ({ p b x with u := u b x } : Input (Y b)).Agreement N) :
    1 - ε - 13 / 1000 ≤ μ.prob (fun x => good x ∧
      ∀ b, ({ p b x with u := u b x } : Input (Y b)).Scheduled N (t b)) := by
  let F := fun b x => phi l ((p b x).run N).raw
  let E := fun x => ∑ b, F b x ≤ 1000 * k
  have hE : 1 - 13 / 1000 ≤ μ.prob E := by
    have hh := small_potential μ F (fun b => (Fintype.card (Y b) : ℝ))
      (fun _ _ => phi_nonneg _ _) hb (by rw [hk]; exact hk')
    rw [hk] at hh
    exact hh
  have hgood : 1 - ε - 13 / 1000 ≤ μ.prob (fun x => good x ∧ ¬¬ E x) := by
    rw [μ.prob_inter_not good (fun x => ¬ E x)]
    have hh : μ.prob (fun x => good x ∧ ¬ E x) ≤ μ.prob (fun x => ¬ E x) :=
      μ.prob_mono fun _ h => h.2
    rw [μ.prob_not] at hh
    linarith
  apply hgood.trans
  apply μ.prob_mono
  rintro x ⟨hx, he⟩
  refine ⟨hx, fun b => ?_⟩
  let q : Input (Y b) := { p b x with u := u b x }
  have hf : F b x ≤ 1000 * k := (single_le_sum (f := fun b => F b x)
    (fun _ _ => phi_nonneg _ _) (mem_univ b)).trans (not_not.mp he)
  have hq : phi l (q.run N).raw ≤ 1000 * k := by
    rw [show (q.run N).raw = ((p b x).run N).raw from ((p b x).raw_eq (u b x) N).symm]
    exact hf
  have hc := hu x hx b
  apply q.correct N (t b) (ht b) (ho b x) (ha b x) hc.1 hc.2
    (fun i => coordinate_bound hl hq i)
  rw [show (2 : ℝ) * (1000*k) = 2000*k by ring]
  exact hsize b
variable {I : Type} [Fintype I] {A : I → Type} [∀ j, Fintype (A j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schedule (p : ∀ b, Input (Y b))
    (v : ∀ b j, A j → Y b → ℤ) (label : ℕ → I) (w : ∀ j, Law (A j))
    (u : B → (∀ j, A j) → ℕ → ℤ)
    (tail : B → Finset ℕ) {N J m : ℕ} (hN : N = m * J)
    (hlabel : ∀ j < N, ∀ i < j, label i ≠ label j)
    (hcycle : ∀ b, ∀ t < m, ∃ j < J, ∀ i < J, (p b).own (t*J + i) ↔ i = j)
    {l k H δ U : ℝ} (hl : 0 < l)
    (hk : (∑ b, (Fintype.card (Y b) : ℝ)) = k) (hk' : 0 < k)
    (ha : ∀ b, 0 ≤ (p b).a) (haH : ∀ b, (p b).a ≤ H)
    (hh : l * H ≤ 1) (hδ : 0 ≤ δ)
    (hμ : ∀ b, J * ((l*H)^2 + l*δ) ≤ (l*(p b).a)/6)
    (hU : ∀ b, l * U ≤ m * (l*(p b).a / 6))
    (hd : ∀ b i, |((p b).d i : ℝ) - (p b).c| ≤ U)
    (hv : ∀ b, ∀ j < N, ¬(p b).own j →
      ∀ o i, |(v b (label j) o i : ℝ) - (p b).pH| ≤ H)
    (hm : ∀ b, ∀ j < N, ¬(p b).own j → ∀ i,
      |(w (label j)).mean (fun o => (v b (label j) o i : ℝ)) - (p b).pH| ≤ δ)
    (ht : ∀ b, tail b ⊆ range N)
    (ho : ∀ b, ∀ j ∈ tail b, (p b).own j)
    (hsize : ∀ b, 2 * (Real.log (2000*k) / l) + 1 ≤ (tail b).card)
    (good : (∀ j, A j) → Prop) {ε : ℝ} (hg : 1 - ε ≤ (Law.product w).prob good)
    (hu : ∀ x, good x → ∀ b,
      ({ (p b).realize (v b) label x with u := u b x } : Input (Y b)).Agreement N) :
    1 - ε - 13 / 1000 ≤ (Law.product w).prob (fun x => good x ∧
      ∀ b, ({ (p b).realize (v b) label x with u := u b x } : Input (Y b)).Scheduled N (tail b)) := by
  refine joint_rows (Law.product w) (fun b x => (p b).realize (v b) label x)
    u tail N l k hk hk' hl (fun b _ => ha b) ht (fun b _ => ho b) hsize ?_ good hg hu
  intro b
  exact (p b).budget (v b) label w hN hlabel (hcycle b) hl.le (ha b) (haH b)
    hh hδ (hμ b) (hU b) (hd b) (hv b) (hm b)
end Bounty.Regular82.Schedule
end SourceScheduleSuccess
section SourceScheduleAssemble
namespace Bounty.Regular82.Schedule
open Finset Update
open scoped Classical
noncomputable section
variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype Z]
  {N B P : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exterior (block : X → U) (owner : Fin N → U) (v : Fin N → X → ℤ) (s : Fin N) : ℤ :=
  ∑ i, if block i = owner s then 0 else v s i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockInput (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
    (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ) (μ a c : ℝ)
    (u : Fin N → ℤ) (v : Fin N → X → ℤ) (b : U) : Input {i // block i = b} where
  d i := count G (x i) x + (if full i then 2 * (m : ℤ) else 0) - D
  c := c
  pH := μ
  a := a
  own j := if h : j < N then decide (owner ⟨j,h⟩ = b) else false
  u j := if h : j < N then u ⟨j,h⟩ else 0
  v j i := if h : j < N then v ⟨j,h⟩ i else 0
variable (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
    (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ) (μ a c : ℝ)
    (u : Fin N → ℤ) (v : Fin N → X → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_totals (s : Fin N) :
    (∑ b, (blockInput G block owner x full D m μ a c u v b).total s) =
      exterior block owner v s + u s := by
  let f := fun i => if block i = owner s then 0 else v s i
  have h (b : U) :
      (blockInput G block owner x full D m μ a c u v b).total s =
      (∑ i : {i // block i = b}, f i) + (if owner s = b then u s else 0) := by
    have hkey (i : {i // block i = b}) : block i = b := i.property
    by_cases hb : owner s = b
    · simp [Input.total, blockInput, f, hb, hkey]
    · simp [Input.total, blockInput, f, hb, Ne.symm hb, hkey]
  simp only [h, sum_add_distrib]
  rw [Fintype.sum_fiberwise block f]
  simp [exterior, f]
variable [∀ b, Nonempty {i // block i = b}]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def announced (s : Fin N) (i : X) : ℤ :=
  (blockInput G block owner x full D m μ a c u v (block i)).provisional s ⟨i,rfl⟩
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem announced_causal (v' : Fin N → X → ℤ) (s : Fin N)
    (h : ∀ t ≤ s, v t = v' t) :
    announced G block owner x full D m μ a c u v s =
    announced G block owner x full D m μ a c u v' s := by
  funext i
  let p := blockInput G block owner x full D m μ a c u v (block i)
  let q := blockInput G block owner x full D m μ a c u v' (block i)
  have he (j : ℕ) (hj : j ≤ s.val) : p.v j = q.v j := by
    have hj' := lt_of_le_of_lt hj s.isLt
    have ht : (⟨j,hj'⟩ : Fin N) ≤ s := hj
    simp [p, q, blockInput, hj', h _ ht]
  have hp : p.run s = q.run s := p.prefix_eq (v := q.v) (fun j hj => he j hj.le)
  change p.provisional s ⟨i,rfl⟩ = q.provisional s ⟨i,rfl⟩
  have ho : p.own s = q.own s := rfl
  have hu : p.u s = q.u s := rfl
  have ha : p.a = q.a := rfl
  simp only [Input.provisional, hp, ho, hu, ha, he _ le_rfl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemble (p : Plan N B P Z) (tail : U → Finset ℕ)
    (ht : ∀ b j, j ∈ tail b → B ≤ j)
    (ha : 2 * a + 4 ≤ 4 * p.δ)
    (hb : ∀ s, p.base s = exterior block owner v s + u s)
    (hs : ∀ b, (blockInput G block owner x full D m p.μ a c u v b).Scheduled N (tail b)) :
    ∃ r : Fin N → X → ℤ,
      (∀ s, s.val < B → r s = announced G block owner x full D m p.μ a c u v s) ∧
      (∀ s i, block i ≠ owner s → r s i = v s i) ∧
      (∀ s, ∑ i, r s i = p.base s) ∧
      (∀ i, (∑ s, r s i) + count G (x i) x + (if full i then 2 * (m : ℤ) else 0) = D) ∧
      ∀ s i, block i = owner s → |(r s i : ℝ) - p.μ| ≤ 4 * p.δ := by
  let L := blockInput G block owner x full D m p.μ a c u v
  unfold Input.Scheduled at hs
  choose R hR hsum he hbound hcol using hs
  let r := fun (s : Fin N) (i : X) => R (block i) s ⟨i,rfl⟩
  have hown (s : Fin N) (b : U) : (L b).own s ↔ owner s = b := by
    simp [L, blockInput]
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    funext i
    have hnot : s.val ∉ tail (block i) := fun hj => (not_le.mpr hs) (ht _ _ hj)
    exact congrFun (hR (block i) s hnot) ⟨i,rfl⟩
  · intro s i hi
    have hno : ¬(L (block i)).own s := mt (hown s _).mp hi.symm
    have h := congrFun (he (block i) s hno) ⟨i,rfl⟩
    simpa [r, blockInput] using h
  · intro s
    rw [hb, ← block_totals G block owner x full D m p.μ a c u v,
      ← Fintype.sum_fiberwise block (r s)]
    apply sum_congr rfl
    intro b _
    rw [← hsum]
    apply sum_congr rfl
    rintro ⟨i,rfl⟩ _
    rfl
  · intro i
    have h := hcol (block i) ⟨i,rfl⟩
    rw [← Fin.sum_univ_eq_sum_range] at h
    change count G (x i) x + (if full i then 2 * (m : ℤ) else 0) - D +
      (∑ s : Fin N, r s i) = 0 at h
    linarith
  · intro s i hi
    exact (hbound (block i) s s.isLt ((hown s _).mpr hi.symm) ⟨i,rfl⟩).trans ha
end
end Bounty.Regular82.Schedule
end SourceScheduleAssemble
section SourceScheduleLoop
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Fin.CommRing in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cyclic_shift (h : 3 ≤ Fintype.card ι) :
    ∃ σ : Equiv.Perm ι, (∀ i, i ≠ σ i) ∧ ∀ i, i ≠ σ (σ i) := by
  let : NeZero (Fintype.card ι) := ⟨by omega⟩
  let e := Fintype.equivFin ι
  let σ := e.trans ((Equiv.addRight 1).trans e.symm)
  have hh (i : ι) : e (σ i) = e i + 1 := by simp [σ]
  refine ⟨σ, fun i hi => ?_, fun i hi => ?_⟩
  · have hx := congrArg e hi
    rw [hh] at hx
    have hz : (Nat.cast 1 : Fin (Fintype.card ι)) = 0 := by
      rw [Nat.cast_one]
      exact add_left_cancel (show e i + 1 = e i + 0 by rw [add_zero]; exact hx.symm)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 1 < Fintype.card ι))
      (Fin.natCast_eq_zero.mp hz)
  · have hx := congrArg e hi
    rw [hh, hh, add_assoc] at hx
    have hz : (Nat.cast 2 : Fin (Fintype.card ι)) = 0 := by
      rw [Nat.cast_two, ← one_add_one_eq_two]
      exact add_left_cancel (show e i + (1+1) = e i + 0 by rw [add_zero]; exact hx.symm)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 2 < Fintype.card ι))
      (Fin.natCast_eq_zero.mp hz)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def triangle (σ : Equiv.Perm ι) (d : ι → ℤ) (i j : ι) : ℤ :=
  (if j = σ i then d i - d (σ.symm i) else 0) +
  (if j = σ (σ i) then d i else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triangle_margin (σ : Equiv.Perm ι) (d : ι → ℤ) (i : ι) :
    (∑ j, triangle σ d i j) + (∑ j, triangle σ d j i) = 2 * d i := by
  have he (k j : ι) : k = σ j ↔ j = σ.symm k := by
    rw [eq_comm, Equiv.eq_symm_apply]
  have he' (j : ι) : i = σ (σ j) ↔ j = σ.symm (σ.symm i) := by
    rw [he, eq_comm, he]
  simp only [triangle, sum_add_distrib, he', he i]
  simp
  ring
omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triangle_bound (σ : Equiv.Perm ι) (d : ι → ℤ) (h : ∀ i, |d i| ≤ 9)
    (i j : ι) : |triangle σ d i j| ≤ 27 := by
  have h1 := abs_le.mp (h i)
  have h2 := abs_le.mp (h (σ.symm i))
  unfold triangle
  split_ifs <;> rw [abs_le] <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem remove_diagonal (h : 3 ≤ Fintype.card ι) (A : ι → ι → ℤ)
    (hb : ∀ i j, |A i j| ≤ 9) :
    ∃ c : ι → ι → ℤ, (∀ i, c i i = 0) ∧ (∀ i j, c i j = c j i) ∧
      (∀ i, ∑ j, c i j = (∑ j, A i j) + ∑ j, A j i) ∧
      ∀ i j, |c i j| ≤ 72 := by
  obtain ⟨σ, h1, h2⟩ := cyclic_shift h
  let d := fun i => A i i
  let t := triangle σ d
  let c := fun i j => A i j + A j i - (if j = i then 2 * d i else 0) + t i j + t j i
  have hd (i : ι) : c i i = 0 := by
    simp [c, t, triangle, h1 i, h2 i, d, two_mul]
  refine ⟨c, hd, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp only [c, hij, Ne.symm hij, ↓reduceIte]; ring
  · intro i
    have hm : (∑ j, t i j) + (∑ j, t j i) = 2 * d i := triangle_margin σ d i
    simp [c, sum_add_distrib, sum_sub_distrib]
    linarith
  · intro i j
    by_cases hij : j = i
    · subst j; rw [hd]; norm_num
    · have ht : ∀ x y, |t x y| ≤ 27 := triangle_bound σ d (fun i => hb i i)
      have ha := abs_le.mp (hb i j)
      have ha' := abs_le.mp (hb j i)
      have ht1 := abs_le.mp (ht i j)
      have ht2 := abs_le.mp (ht j i)
      simp only [c, hij, ↓reduceIte, abs_le]
      omega
end
end Bounty.Regular82.Schedule
end SourceScheduleLoop
section SourceScheduleSymmetric
namespace Bounty.Regular82.Schedule
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_split (D : ι → ℤ) (h : Even (∑ i, D i))
    (hb : ∀ i, |(D i : ℝ)| ≤ 2 * Fintype.card ι) (hn : 1 ≤ Fintype.card ι) :
    ∃ r c : ι → ℤ, (∀ i, r i + c i = D i) ∧ (∑ i, r i) = ∑ i, c i ∧
      (∀ i, |(r i : ℝ)| ≤ 2 * Fintype.card ι) ∧
      ∀ i, |(c i : ℝ)| ≤ 2 * Fintype.card ι := by
  obtain ⟨m, hm⟩ := h
  have hs : ∑ i, ((D i : ℝ) / 2) = m := by
    rw [← sum_div, ← Int.cast_sum, hm, Int.cast_add]
    ring
  obtain ⟨r, hr, he⟩ := round_sum _ _ hs
  refine ⟨r, fun i => D i - r i, fun i => add_sub_cancel _ _, ?_, ?_, ?_⟩
  · rw [sum_sub_distrib, hr, hm, add_sub_cancel_right]
  · intro i
    have hn' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h1 := abs_le.mp (hb i)
    have h2 := abs_lt.mp (he i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i
    have hn' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h1 := abs_le.mp (hb i)
    have h2 := abs_lt.mp (he i)
    rw [Int.cast_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residual [Nonempty ι] (D : ι → ℤ) (h : Even (∑ i, D i))
    (hb : ∀ i, |(D i : ℝ)| ≤ 2 * Fintype.card ι) (hn : 3 ≤ Fintype.card ι) :
    ∃ c : ι → ι → ℤ, (∀ i, c i i = 0) ∧ (∀ i j, c i j = c j i) ∧
      (∀ i, ∑ j, c i j = D i) ∧ ∀ i j, |c i j| ≤ 72 := by
  have hn' : (0 : ℝ) < Fintype.card ι := by positivity
  obtain ⟨r, c, he, hs, hr, hc⟩ := bounded_split D h hb (by omega)
  obtain ⟨A, hrow, hcol, herr⟩ := Update.round_matrix r c hs
  have avg {t : ℝ} (ht : |t| ≤ 2 * Fintype.card ι) :
      |t / Fintype.card ι| ≤ 2 := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact ht
  have hbound (i j : ι) : |A i j| ≤ 9 := by
    have h1 := abs_le.mp (avg (hr i))
    have h2 := abs_le.mp (avg (hc j))
    have h3 := abs_le.mp (avg (mean_bound (fun i => (r i : ℝ)) hr))
    unfold mean at h3
    have h4 := abs_le.mp (herr i j)
    have ht : |(A i j : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast ht
  obtain ⟨B, hd, hs', hm, hb'⟩ := remove_diagonal hn A hbound
  refine ⟨B, hd, hs', ?_, hb'⟩
  intro i
  rw [hm, hrow, hcol, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_counts (C : ι → ℤ) (p : ℝ)
    (hn : 3 ≤ Fintype.card ι) (h : Even (∑ i, C i))
    (hb : ∀ i, |(C i : ℝ) - p * (Fintype.card ι - 1 : ℝ)| ≤ Fintype.card ι) :
    ∃ c : ι → ι → ℤ, (∀ i, c i i = 0) ∧ (∀ i j, c i j = c j i) ∧
      (∀ i, ∑ j, c i j = C i) ∧ ∀ i j, i ≠ j → |(c i j : ℝ) - p| ≤ 73 := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let d := ⌊p⌋
  let D := fun i => C i - ((Fintype.card ι : ℤ) - 1) * d
  have he : Even (∑ i, D i) := by
    simp only [D, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    exact h.sub ((Int.even_mul_pred_self _).mul_right d)
  have hp : |(d : ℝ) - p| ≤ 1 := by
    dsimp [d]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one p], by linarith [Int.floor_le p]⟩
  have hn' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hd (i : ι) : |(D i : ℝ)| ≤ 2 * Fintype.card ι := by
    have h1 := abs_le.mp (hb i)
    have h2 := abs_le.mp hp
    have h3 : 0 ≤ (Fintype.card ι : ℝ) - 1 := by linarith
    simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2.1 h3,
      mul_le_mul_of_nonneg_left h2.2 h3]
  obtain ⟨B, hdiag, hsym, hrow, hbound⟩ := residual D he hd hn
  let c := fun i j => B i j + d - (if j = i then d else 0)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i; simp [c, hdiag]
  · intro i j
    simp only [c, hsym i j, eq_comm (a := i) (b := j)]
  · intro i
    simp [c, sum_sub_distrib, sum_add_distrib, hrow, D]
    ring
  · intro i j hij
    have h1 : |(B i j : ℝ)| ≤ 72 := by exact_mod_cast hbound i j
    simp only [c, Ne.symm hij, ↓reduceIte, sub_zero, Int.cast_add, add_sub_assoc]
    exact (abs_add_le _ _).trans (by linarith)
end Bounty.Regular82.Schedule
end SourceScheduleSymmetric
section SourceSchedulePlan
namespace Bounty.Regular82.Schedule
open Update Finset
variable {N B P : ℕ} {Z : Type} [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem make_plan (base D : Fin N → ℤ) (μ δ K : ℝ)
    (hn : 3 ≤ N) (he : Even (∑ i, (Fintype.card Z * D i - base i)))
    (hb : ∀ i, |((Fintype.card Z * D i - base i : ℤ) : ℝ) -
      μ * Fintype.card Z * (N - 1 : ℝ)| ≤ N)
    (hw : 73 ≤ δ * Fintype.card Z)
    (groups : B + 2 * P ≤ N) (pos : 0 < P) (margin : 3 ≤ δ)
    (lower : 2 * δ ≤ μ) (upper : μ + 2 * δ ≤ Fintype.card Z)
    (slack : K + Fintype.card Z ≤ δ * (↑(N - B) : ℝ))
    (small : ((Fintype.card Z : ℝ)^2 / 2) / P + 1 ≤ δ * Fintype.card Z) :
    ∃ p : Plan N B P Z,
      p.base = base ∧ p.D = D ∧ p.μ = μ ∧ p.δ = δ ∧ p.K = K := by
  obtain ⟨c, hd, hs, hr, hm⟩ := symmetric_counts (fun i => Fintype.card Z * D i - base i)
    (μ * Fintype.card Z) (by simpa using hn) he (by simpa using hb)
  exact ⟨⟨c,base,D,μ,δ,K,groups,pos,margin,lower,upper,slack,small,hs,hd,hr,
    fun i j hij => (hm i j hij).trans hw⟩, rfl, rfl, rfl, rfl, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_error (H D W u : ℤ) (M w v p : ℝ) (N : ℕ) {a b c : ℝ}
    (hD : |((H*D : ℤ) : ℝ) - M| ≤ a) (hW : |(W : ℝ) - w| ≤ b)
    (hu : |(u : ℝ) - v| ≤ c) (hid : M - w - v = p * (N - 1 : ℝ))
    (hb : a+b+c ≤ N) :
    |((H*D - (W+u) : ℤ) : ℝ) - p * (N - 1 : ℝ)| ≤ N := by
  have h1 := abs_le.mp hD
  have h2 := abs_le.mp hW
  have h3 := abs_le.mp hu
  rw [Int.cast_sub, Int.cast_add]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Bounty.Regular82.Schedule
end SourceSchedulePlan
section SourceScheduleMessage
namespace Bounty.Regular82.Schedule
open Finset Update
open scoped Classical
noncomputable section
variable {X U V : Type} [Fintype X] [Fintype U] {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def need (G : SimpleGraph V) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ) (i : X) :=
  D - count G (x i) x - (if full i then 2 * (m : ℤ) else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def aggregate (block : X → U) (d : X → ℤ) (b : U) : ℤ :=
  ∑ i : {i // block i = b}, d i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def message (block : X → U) (owner : Fin N → U) (v : Fin N → X → ℤ)
    (s : Fin N) (b : U) : ℤ :=
  if owner s = b then 0 else aggregate block (v s) b
variable (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
    (h : Function.Surjective owner) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ)
    (v : Fin N → X → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem message_total (s : Fin N) :
    ∑ b, message block owner v s b = exterior block owner v s := by
  unfold exterior
  rw [← Fintype.sum_fiberwise block (fun i => if block i = owner s then 0 else v s i)]
  apply sum_congr rfl
  intro b _
  have hkey (i : {i // block i = b}) : block i = b := i.property
  by_cases hb : owner s = b
  · simp [message, hkey, hb]
  · simp [message, aggregate, hkey, hb, Ne.symm hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_even (hD : Even D) :
    Even (∑ b, aggregate block (need G x full D m) b) := by
  unfold aggregate
  rw [Fintype.sum_fiberwise block (need G x full D m)]
  simp only [need, sum_sub_distrib]
  apply Even.sub
  · apply Even.sub
    · rw [sum_const, nsmul_eq_mul]
      exact hD.mul_left _
    · rw [internal_twice]
      exact even_two.mul_right _
  · rw [even_iff_two_dvd]
    apply dvd_sum
    intro i _
    split
    · exact dvd_mul_right _ _
    · exact dvd_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ownerTotals (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
    (h : Function.Surjective owner) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ)
    (V' : Fin N → U → ℤ) : Fin N → ℤ :=
  shares owner h (aggregate block (need G x full D m)) V'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plan_even (target : Fin N → ℤ) (H : ℤ) (hD : Even D)
    (ht : ∀ s, Even (target s)) :
    Even (∑ s, (H * target s - (exterior block owner v s +
      ownerTotals G block owner h x full D m (message block owner v) s))) := by
  simp_rw [← message_total block owner v]
  exact shares_even owner h (aggregate block (need G x full D m)) (message block owner v) target H ht (aggregate_even G block x full D m hD)
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_balance (μ a c : ℝ) (b : U) :
    let u := ownerTotals G block owner h x full D m (message block owner v)
    let p := blockInput G block owner x full D m μ a c u v b
    (∑ i, p.d i) + ∑ j ∈ range N, p.total j = 0 := by
  intro u p
  have h1 (s : Fin N) : p.total s =
      message block owner v s b + (if owner s = b then u s else 0) := by
    by_cases hs : owner s = b <;>
      simp [p, Input.total, blockInput, message, aggregate, hs]
  have h2 : (∑ i, p.d i) = -aggregate block (need G x full D m) b := by
    rw [aggregate, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [p, blockInput, need]
    ring
  rw [h2, ← Fin.sum_univ_eq_sum_range]
  simp only [h1, sum_add_distrib, ← sum_filter]
  have h3 : ∑ s with owner s = b, u s = aggregate block (need G x full D m) b -
      ∑ s, message block owner v s b := by
    rw [← sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact shares_sum owner h (aggregate block (need G x full D m)) (message block owner v) b
  rw [h3]
  abel
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem announced_share_bound (μ e f : ℝ)
    (hd : ∀ i, |(need G x full D m i : ℝ) - N * μ| ≤ e)
    (hv : ∀ s b, |(message block owner v s b : ℝ) -
      (if owner s = b then 0 else Fintype.card {i // block i = b} * μ)| ≤ f)
    (s : Fin N) :
    let b := Fintype.card {i // block i = owner s}
    |(ownerTotals G block owner h x full D m (message block owner v) s : ℝ) - b * μ| ≤
      (b * e + N * f) / Fintype.card {j // owner j = owner s} + 1 := by
  intro b
  unfold ownerTotals
  apply shares_error
  have hd' (i : {i // block i = owner s}) :
      |(need G x full D m i : ℝ) - Fintype.card (Fin N) * μ| ≤ e := by
    simpa using hd i
  have hb := block_estimate owner (message block owner v)
    (fun i : {i // block i = owner s} => need G x full D m i)
    (owner s) μ hd' (fun j => hv j (owner s))
  simpa only [aggregate, b, Fintype.card_fin] using hb
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem agreement [∀ b, Nonempty {i // block i = b}] (μ a c e f : ℝ)
    (hd : ∀ i, |(need G x full D m i : ℝ) - N * μ| ≤ e)
    (hv : ∀ s b, |(message block owner v s b : ℝ) -
      (if owner s = b then 0 else Fintype.card {i // block i = b} * μ)| ≤ f)
    (hs : ∀ b, (Fintype.card {i // block i = b} * e + N * f) /
      Fintype.card {j // owner j = b} + 1 ≤ (Fintype.card {i // block i = b} : ℝ))
    (b : U) :
    let u := ownerTotals G block owner h x full D m (message block owner v)
    (blockInput G block owner x full D m μ a c u v b).Agreement N := by
  intro u
  refine ⟨?_, block_balance G block owner h x full D m v μ a c b⟩
  intro j hj ho
  let s : Fin N := ⟨j,hj⟩
  have he : owner s = b := by simpa [s, blockInput, hj] using ho
  have he' := announced_share_bound G block owner h x full D m v μ e f hd hv s
  have he'' : |(u s : ℝ) - Fintype.card {i // block i = owner s} * μ| ≤
      (Fintype.card {i // block i = owner s} : ℝ) := he'.trans (hs (owner s))
  rw [he] at he''
  have hb : (0 : ℝ) < Fintype.card {i // block i = b} := by positivity
  simpa [blockInput, hj, s] using average_error hb he''
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def encode {H k : ℕ} (M : Fin N → U → ℤ) : Fin N → U → Fin (H*k+1) :=
  fun s b => ⟨(M s b).toNat % (H*k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recover_message {H : ℕ} (hv : ∀ s i, 0 ≤ v s i ∧ v s i ≤ H)
    (s : Fin N) (b : U) :
    ((encode (H := H) (k := Fintype.card X) (message block owner v) s b).val : ℤ) =
      message block owner v s b := by
  have hb : 0 ≤ message block owner v s b ∧
      message block owner v s b ≤ (↑(H * Fintype.card X) : ℤ) := by
    by_cases hh : owner s = b
    · simp [message, hh]; positivity
    simp only [message, hh, ↓reduceIte, aggregate]
    refine ⟨sum_nonneg (fun i _ => (hv s i).1), ?_⟩
    have hcard := Fintype.card_le_of_injective (fun i : {i // block i = b} => i.val) Subtype.val_injective
    calc
      _ ≤ ∑ _ : {i // block i = b}, (H : ℤ) := sum_le_sum fun i _ => (hv s i).2
      _ = (Fintype.card {i // block i = b} : ℤ) * H := by simp
      _ ≤ _ := by
        rw [Nat.cast_mul, mul_comm (H : ℤ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  change (↑((message block owner v s b).toNat % (H*Fintype.card X+1)) : ℤ) = message block owner v s b
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hb.1]
variable {Z : Type} [Fintype Z] {B P : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def choosePlan (B P : ℕ) (Z : Type) [Fintype Z] (base target : Fin N → ℤ)
    (μ δ K : ℝ) : Option (Plan N B P Z) :=
  if h : ∃ p : Plan N B P Z,
      p.base = base ∧ p.D = target ∧ p.μ = μ ∧ p.δ = δ ∧ p.K = K
  then some h.choose else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choosePlan_spec (base target : Fin N → ℤ) (μ δ K : ℝ)
    (he : ∃ p : Plan N B P Z,
      p.base = base ∧ p.D = target ∧ p.μ = μ ∧ p.δ = δ ∧ p.K = K) :
    ∃ p : Plan N B P Z, choosePlan B P Z base target μ δ K = some p ∧
      p.base = base ∧ p.D = target ∧ p.μ = μ ∧ p.δ = δ ∧ p.K = K := by
  exact ⟨he.choose, by simp [choosePlan, he], he.choose_spec⟩
end
end Bounty.Regular82.Schedule
end SourceScheduleMessage
section SourceTagBoundBridge
namespace Bounty.Regular82.TagBound
open Finset Selection
open scoped Classical
noncomputable section
variable {I J Z V : Type} [Fintype I] [Fintype J] [Fintype Z] [Fintype V]
  {N : ℕ} {p U η : ℝ} {G : SimpleGraph V} {x : I → V}
  {ν : Fin N → Law V} {b : I → J} {owner : Fin N → J}
  {R : Fin N → Z → J → ℤ} {v : Fin N → I → ℤ}
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem GoodOriginal.need (hg : GoodOriginal G (blocks b) ν p U η x)
    (full : I → Bool) (D : ℤ) (m H : ℕ)
    (hd : |(D : ℝ) - p * (Fintype.card I + N * (H : ℝ))| ≤ 1) (i : I) :
    |(Schedule.need G x full D m i : ℝ) - N * (p * H)| ≤ U + 1 + 1 + 2 * m := by
  have hdeg : |(Update.count G (x i) x : ℝ) - p * Fintype.card I| ≤ U + 1 :=
    hg.degree i
  have h₁ := abs_le.mp hd
  have h₂ := abs_le.mp hdeg
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold Schedule.need
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_size (b : I → J) (j : J) :
    (blocks b j).card = Fintype.card {i // b i = j} :=
  (Fintype.card_subtype _).symm
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complement_size (b : I → J) (j : J) :
    (((blocks b j)ᶜ).card : ℝ) =
      (Fintype.card I : ℝ) - Fintype.card {i // b i = j} := by
  rw [Finset.card_compl, Nat.cast_sub (card_le_univ _), block_size]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem GoodScores.message (hg : GoodScores owner (blocks b) p U R)
    (h : ∀ s, Linked b (owner s) (R s) (v s)) (hU : 0 ≤ U)
    (s : Fin N) (j : J) :
    |(Schedule.message b owner v s j : ℝ) -
      (if owner s = j then 0 else Fintype.card {i // b i = j} * (p * Fintype.card Z))| ≤
      Fintype.card Z * U := by
  by_cases hj : owner s = j
  · simp only [Schedule.message,hj,↓reduceIte,Int.cast_zero,sub_self,abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hU
  have he : Schedule.message b owner v s j = ∑ z, R s z j := by
    rw [Schedule.message, ite_eq_right hj]
    exact (h s j (Ne.symm hj)).symm
  rw [he, ite_eq_right hj, mul_comm (Fintype.card {i // b i = j} : ℝ), ← block_size b j]
  exact hg.block s j (Ne.symm hj)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linked_exterior (h : ∀ s, Linked b (owner s) (R s) (v s)) (s : Fin N) :
    (∑ z, exterior (owner s) (R s) z) = Schedule.exterior b owner v s := by
  rw [sum_exterior, ← Schedule.message_total b owner v]
  have he := sum_erase_add univ (Schedule.message b owner v s) (mem_univ (owner s))
  have hz : Schedule.message b owner v s (owner s) = 0 := by simp [Schedule.message]
  rw [hz,add_zero] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro j hj
  have hn := (mem_erase.mp hj).1
  rw [Schedule.message, ite_eq_right hn.symm]
  exact h s j hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem GoodScores.exterior (hg : GoodScores owner (blocks b) p U R)
    (h : ∀ s, Linked b (owner s) (R s) (v s)) (s : Fin N) :
    |(Schedule.exterior b owner v s : ℝ) -
      ((Fintype.card I : ℝ) - Fintype.card {i // b i = owner s}) * (p * Fintype.card Z)| ≤
      Fintype.card Z * U := by
  have he := hg.total s
  rw [linked_exterior h s, complement_size, mul_comm (p * Fintype.card Z)] at he
  exact he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem GoodOriginal.agreement [∀ j, Nonempty {i // b i = j}]
    (hg : GoodOriginal G (blocks b) ν p U η x)
    (hs : GoodScores owner (blocks b) p U R)
    (h : ∀ s, Linked b (owner s) (R s) (v s))
    (ho : Function.Surjective owner) (full : I → Bool) (D : ℤ) (m : ℕ)
    (hd : |(D : ℝ) - p * (Fintype.card I + N * (Fintype.card Z : ℝ))| ≤ 1)
    (hU : 0 ≤ U) (a c : ℝ)
    (hsmall : ∀ j, (Fintype.card {i // b i = j} * (U + 1 + 1 + 2 * m)
      + N * (Fintype.card Z * U)) / Fintype.card {s // owner s = j} + 1 ≤
      (Fintype.card {i // b i = j} : ℝ)) (j : J) :
    let u := Schedule.ownerTotals G b owner ho x full D m (Schedule.message b owner v)
    (Schedule.blockInput G b owner x full D m (p * Fintype.card Z) a c u v j).Agreement N :=
  Schedule.agreement G b owner ho x full D m v (p * Fintype.card Z) a c _ _
    (hg.need full D m _ hd) (hs.message h hU) hsmall j
end
end Bounty.Regular82.TagBound
end SourceTagBoundBridge
section SourceScheduleBridge
namespace Bounty.Regular82.Schedule
open Finset Update Selection
open scoped Classical
noncomputable section
variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype Z]
  {N B P : ℕ} (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
  (h : Function.Surjective owner) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def announcedBase (G : SimpleGraph V) (block : X → U) (owner : Fin N → U)
    (h : Function.Surjective owner) (x : X → V) (full : X → Bool) (D : ℤ) (m : ℕ)
    (M : Fin N → U → ℤ) (s : Fin N) : ℤ :=
  (∑ b, M s b) + ownerTotals G block owner h x full D m M s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem announcedBase_eq (v : Fin N → X → ℤ) (s : Fin N) :
    announcedBase G block owner h x full D m (message block owner v) s =
      exterior block owner v s + ownerTotals G block owner h x full D m (message block owner v) s := by
  rw [announcedBase, message_total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planned (v : Fin N → X → ℤ) (target : Fin N → ℤ) (μ δ K e f g d : ℝ)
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
    (small : ((Fintype.card Z : ℝ)^2 / 2) / P + 1 ≤ δ * Fintype.card Z) :
    let base := announcedBase G block owner h x full D m (message block owner v)
    ∃ p : Plan N B P Z, choosePlan B P Z base target μ δ K = some p ∧
      p.base = base ∧ p.D = target ∧ p.μ = μ ∧ p.δ = δ ∧ p.K = K := by
  intro base
  apply choosePlan_spec
  refine make_plan base target μ δ K hn ?_ ?_ hwin groups pos margin lower upper slack small
  · unfold base
    simp_rw [announcedBase_eq]
    exact plan_even G block owner h x full D m v target _ hD ht'
  · intro s
    unfold base
    rw [announcedBase_eq]
    exact crossing_error _ _ _ _ _ _ _ _ N (ht s) (hw s)
      (announced_share_bound G block owner h x full D m v μ e f hd hv s)
      (by ring) (hnum (owner s))
variable {I : Type} [Fintype I] {A : I → Type} [∀ j, Fintype (A j)]
  [∀ b, Nonempty {i // block i = b}]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def recorded (v : ∀ j, A j → X → ℤ) (label : ℕ → I) (z : ∀ j, A j) (s : Fin N) : X → ℤ :=
  v (label s) (z (label s))
omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_budget (v : ∀ j, A j → X → ℤ) (label : ℕ → I) (w : ∀ j, Law (A j))
    (μ a l H δ e : ℝ) {J T : ℕ} (hN : N = T * J)
    (hlabel : ∀ j < N, ∀ i < j, label i ≠ label j)
    (b : U) (hcycle : ∀ t < T, ∃ j < J, ∀ i < J, ∀ s : Fin N,
      s.val = t*J + i → (owner s = b ↔ i = j))
    (hl : 0 ≤ l) (ha : 0 ≤ a) (haH : a ≤ H) (hh : l*H ≤ 1)
    (hδ : 0 ≤ δ) (hμ : J * ((l*H)^2 + l*δ) ≤ (l*a)/6)
    (hu : l*e ≤ T * (l*a/6))
    (hd : ∀ i, |(need G x full D m i : ℝ) - N * μ| ≤ e)
    (hv : ∀ s : Fin N, owner s ≠ b → ∀ o i, block i = b →
      |(v (label s) o i : ℝ) - μ| ≤ H)
    (hm : ∀ s : Fin N, owner s ≠ b → ∀ i, block i = b →
      |(w (label s)).mean (fun o => (v (label s) o i : ℝ)) - μ| ≤ δ) :
    (Law.product w).mean (fun z =>
      phi l ((blockInput G block owner x full D m μ a (-(N*μ)) 0
        (recorded v label z) b).run N).raw) ≤ 13 * Fintype.card {i // block i = b} := by
  let p := blockInput G block owner x full D m μ a (-(N*μ)) 0 0 b
  let v' : ∀ j, A j → {i // block i = b} → ℤ := fun j o i => v j o i
  have hown (j : ℕ) (hj : j < N) : p.own j ↔ owner ⟨j,hj⟩ = b := by
    simp [p, blockInput, hj]
  have hcycle' : ∀ t < T, ∃ j < J, ∀ i < J, p.own (t*J+i) ↔ i = j := by
    intro t ht
    obtain ⟨j,hj,hj'⟩ := hcycle t ht
    refine ⟨j, hj, fun i hi => ?_⟩
    have hs : t*J+i < N := by
      have hlt := Nat.mul_le_mul_right J (show t+1 ≤ T from ht)
      rw [add_mul, one_mul] at hlt
      omega
    exact (hown _ hs).trans (hj' i hi ⟨_,hs⟩ rfl)
  have hd' (i : {i // block i = b}) : |(p.d i : ℝ) - p.c| ≤ e := by
    have hh' : p.d i = -need G x full D m i := by
      simp only [p, blockInput, need]
      ring
    rw [hh', Int.cast_neg, show p.c = -(N * μ) from rfl,
      show -(need G x full D m i : ℝ) - -(N*μ) = -((need G x full D m i : ℝ) - N*μ) by ring,
      abs_neg]
    exact hd i
  have hbudget := p.budget v' label w hN hlabel hcycle' hl ha haH hh hδ hμ hu hd'
    (fun j hj hn o i => hv ⟨j,hj⟩ (mt (hown j hj).mpr hn) o i i.property)
    (fun j hj hn i => hm ⟨j,hj⟩ (mt (hown j hj).mpr hn) i i.property)
  apply le_trans _ hbudget
  apply Law.mean_mono
  intro z
  let q := blockInput G block owner x full D m μ a (-(N*μ)) 0 (recorded v label z) b
  have he : q.run N = (p.realize v' label z).run N := by
    apply q.prefix_eq (v := (p.realize v' label z).v)
    intro j hj
    simp [q, blockInput, recorded, Input.realize, v', hj]
  change phi l (q.run N).raw ≤ phi l ((p.realize v' label z).run N).raw
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_schedule (v : ∀ j, A j → X → ℤ) (label : ℕ → I) (w : ∀ j, Law (A j))
    (μ a l H δ e f : ℝ) {J T : ℕ} (hN : N = T * J)
    (hlabel : ∀ j < N, ∀ i < j, label i ≠ label j)
    (hcycle : ∀ b, ∀ t < T, ∃ j < J, ∀ i < J, ∀ s : Fin N,
      s.val = t*J + i → (owner s = b ↔ i = j))
    (hl : 0 < l) (ha : 0 ≤ a) (haH : a ≤ H) (hh : l*H ≤ 1)
    (hδ : 0 ≤ δ) (hμ : J * ((l*H)^2 + l*δ) ≤ (l*a)/6)
    (hu : l*e ≤ T * (l*a/6))
    (hd : ∀ i, |(need G x full D m i : ℝ) - N * μ| ≤ e)
    (hv : ∀ b, ∀ s : Fin N, owner s ≠ b → ∀ o i, block i = b →
      |(v (label s) o i : ℝ) - μ| ≤ H)
    (hm : ∀ b, ∀ s : Fin N, owner s ≠ b → ∀ i, block i = b →
      |(w (label s)).mean (fun o => (v (label s) o i : ℝ)) - μ| ≤ δ)
    (hk : 0 < Fintype.card X)
    (tail : U → Finset ℕ) (ht : ∀ b, tail b ⊆ range N)
    (ho : ∀ b, ∀ s : Fin N, s.val ∈ tail b → owner s = b)
    (hsize : ∀ b, 2 * (Real.log (2000 * Fintype.card X) / l) + 1 ≤ (tail b).card)
    (hs : ∀ b, (Fintype.card {i // block i = b} * e + N * f) /
      Fintype.card {j // owner j = b} + 1 ≤ (Fintype.card {i // block i = b} : ℝ))
    (good : (∀ j, A j) → Prop) {ε : ℝ} (hg : 1 - ε ≤ (Law.product w).prob good)
    (hgood : ∀ z, good z → ∀ s b,
      |(message block owner (recorded v label z) s b : ℝ) -
      (if owner s = b then 0 else Fintype.card {i // block i = b} * μ)| ≤ f) :
    1 - ε - 13/1000 ≤ (Law.product w).prob (fun z => good z ∧
      let r : Fin N → X → ℤ := recorded v label z
      let u := ownerTotals G block owner h x full D m (message block owner r)
      ∀ b, (blockInput G block owner x full D m μ a (-(N*μ)) u r b).Scheduled N (tail b)) := by
  let p := fun b z =>
    blockInput G block owner x full D m μ a (-(N*μ)) 0 (recorded v label z) b
  let u : U → (∀ j, A j) → ℕ → ℤ := fun _ z j =>
    if hj : j < N then ownerTotals G block owner h x full D m
      (message block owner (recorded v label z)) ⟨j,hj⟩ else 0
  have hcard : (∑ b, (Fintype.card {i // block i = b} : ℝ)) = Fintype.card X := by
    simpa using Fintype.sum_fiberwise block (fun _ => (1 : ℝ))
  have ho' (b : U) (z : ∀ j, A j) (j : ℕ) (hj : j ∈ tail b) :
      (p b z).own j := by
    have hj' := mem_range.mp (ht b hj)
    have he : owner ⟨j,hj'⟩ = b := ho b _ hj
    simp [p, blockInput, hj', he]
  refine joint_rows (Law.product w) p u tail N l (Fintype.card X)
    hcard (by exact_mod_cast hk) hl (fun _ _ => ha) ht ho' hsize ?_ good hg ?_
  · intro b
    exact graph_budget G block owner x full D m v label w μ a l H δ e hN hlabel b
      (hcycle b) hl.le ha haH hh hδ hμ hu hd (hv b) (hm b)
  · intro z hz b
    exact agreement G block owner h x full D m (recorded v label z)
      μ a (-(N*μ)) e f hd (hgood z hz) hs b
end
end Bounty.Regular82.Schedule
end SourceScheduleBridge
section SourceTagBoundGraph
namespace Bounty.Regular82.TagBound
open Finset Selection
open scoped Classical
noncomputable section
variable {I J Z V : Type} [Fintype I] [Fintype J] [Fintype Z] [Fintype V]
  {N K T : ℕ} {p U η C : ℝ} {G : SimpleGraph V} {x : I → V}
  {ν : Fin N → Law V} {b : I → J} {owner : Fin N → J}
  {Ω : Fin N → Type} [∀ s, Fintype (Ω s)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def label (hn : 0 < N) (i : ℕ) : Fin N :=
  if h : i < N then ⟨i,h⟩ else ⟨0,hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem label_on (hn : 0 < N) (s : Fin N) : label hn s = s := by simp [label]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem label_inj (hn : 0 < N) (j : ℕ) (hj : j < N) (i : ℕ) (hi : i < j) :
    label hn i ≠ label hn j := by
  simp [label,hj,hi.trans hj,hi.ne]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem read_eq (hn : 0 < N) (v : ∀ s, Ω s → I → ℤ) (a : ∀ s, Ω s) :
    Schedule.recorded (N := N) v (label hn) a = fun s => v s (a s) := by
  funext s
  exact congrArg (fun t => v t (a t)) (label_on hn s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def probability {S : Type} [Fintype S] {A : S → Type} [∀ i, Fintype (A i)]
    (π : ∀ i, Law (A i)) (E : (∀ i, A i) → Prop) := (Law.product π).prob E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_bound {H : ℕ} {w : ℤ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : 0 ≤ w ∧ w ≤ H) : |(w : ℝ) - p * H| ≤ H := by
  have hw : (0 : ℝ) ≤ w := by exact_mod_cast h.1
  have hh : (w : ℝ) ≤ H := by exact_mod_cast h.2
  exact abs_le.mpr ⟨by linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) H) hp.2],
    by linarith [mul_nonneg hp.1 (Nat.cast_nonneg (α := ℝ) H)]⟩
variable [∀ j, Nonempty {i // b i = j}]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Scheduled (G : SimpleGraph V) (b : I → J) (owner : Fin N → J)
    (ho : Function.Surjective owner) (x : I → V) (full : I → Bool) (D : ℤ) (m : ℕ)
    (p U a : ℝ) (tailSet : J → Finset ℕ)
    (R : Fin N → Z → J → ℤ) (v : Fin N → I → ℤ)
    [∀ j, Nonempty {i // b i = j}] : Prop :=
  GoodScores owner (blocks b) p U R ∧ (∀ s, Linked b (owner s) (R s) (v s)) ∧
    let u := Schedule.ownerTotals G b owner ho x full D m (Schedule.message b owner v)
    let μ := p * Fintype.card Z
    ∀ j, (Schedule.blockInput G b owner x full D m μ a (-(N*μ)) u v j).Scheduled N (tailSet j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem GoodOriginal.schedule (hg : GoodOriginal G (blocks b) ν p U η x)
    (π : ∀ s, Law (Ω s)) (base : ∀ s, Ω s → Law (Z → V))
    (R : ∀ s, Ω s → Z → J → ℤ) (v : ∀ s, Ω s → I → ℤ)
    (ho : Function.Surjective owner) (full : I → Bool) (D : ℤ) (m : ℕ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hU : 0 ≤ U)
    (hd : |(D : ℝ) - p * (Fintype.card I + N * (Fintype.card Z : ℝ))| ≤ 1)
    (hC : 0 ≤ C)
    (hdens : ∀ s t, ((π s).bind (base s)).wt t ≤ C * (Law.product fun _ : Z => ν s).wt t)
    (hrec : ∀ s a, 0 < (π s).wt a → ∀ t, 0 < (base s a).wt t →
      Recorded G x b (owner s) t (R s a) (v s a))
    (hv : ∀ s a i, b i ≠ owner s → 0 ≤ v s a i ∧ v s a i ≤ Fintype.card Z)
    (a l δ : ℝ)
    (hm : ∀ s i, b i ≠ owner s → |((π s).bind (base s)).mean
      (fun t => (Update.count G (x i) t : ℝ)) - p * Fintype.card Z| ≤ δ)
    (hn : 0 < N) (hN : N = T*K)
    (hcycle : ∀ j, ∀ t < T, ∃ k < K, ∀ i < K, ∀ s : Fin N,
      s.val = t*K+i → (owner s = j ↔ i = k))
    (hl : 0 < l) (ha : 0 ≤ a) (haH : a ≤ Fintype.card Z) (hh : l * Fintype.card Z ≤ 1)
    (hδ : 0 ≤ δ) (hμ : K * ((l * Fintype.card Z)^2 + l*δ) ≤ (l*a)/6)
    (hu : l * (U + 1 + 1 + 2 * m) ≤ T * (l*a/6))
    (hk : 0 < Fintype.card I)
    (tailSet : J → Finset ℕ) (ht : ∀ j, tailSet j ⊆ range N)
    (ho' : ∀ j, ∀ s : Fin N, s.val ∈ tailSet j → owner s = j)
    (hsize : ∀ j, 2 * (Real.log (2000 * Fintype.card I) / l) + 1 ≤ (tailSet j).card)
    (hs : ∀ j, (Fintype.card {i // b i = j} * (U + 1 + 1 + 2 * m) +
      N * (Fintype.card Z * U)) / Fintype.card {s // owner s = j} + 1 ≤
        (Fintype.card {i // b i = j} : ℝ)) :
    1 - N * (C * (Fintype.card Z * η)) - 13 / 1000 ≤ probability π
      (fun z => Scheduled G b owner ho x full D m p U a tailSet
        (fun s => R s (z s)) (fun s => v s (z s))) := by
  let : DecidableEq (Fin N) := fun i j => Classical.propDecidable (i = j)
  have hgood := hg.specifications π base R v hC hdens hrec
  rw [Fintype.card_fin] at hgood
  have hv' (j : J) (s : Fin N) (hj : owner s ≠ j) (o : Ω (label hn s))
      (i : I) (hi : b i = j) :
      |(v (label hn s) o i : ℝ) - p * Fintype.card Z| ≤ Fintype.card Z := by
    apply entry_bound hp
    apply hv
    rw [hi, label_on]
    exact hj.symm
  have hm' (j : J) (s : Fin N) (hj : owner s ≠ j) (i : I) (hi : b i = j) :
      |(π (label hn s)).mean (fun o => (v (label hn s) o i : ℝ)) -
        p * Fintype.card Z| ≤ δ := by
    rw [label_on]
    have hne : b i ≠ owner s := by rw [hi]; exact hj.symm
    rw [recorded_mean (π s) (base s) (R s) (v s) (hrec s) i hne]
    exact hm s i hne
  have hh' := Schedule.graph_schedule G b owner ho x full D m v (label hn) π
    (p * Fintype.card Z) a l (Fintype.card Z) δ (U + 1 + 1 + 2 * m) (Fintype.card Z * U)
    hN (label_inj hn) hcycle hl ha haH hh hδ hμ hu (hg.need full D m _ hd)
    hv' hm' hk tailSet ht ho' hsize hs _ hgood
    (fun z hz => by rw [read_eq]; exact hz.1.message hz.2 hU)
  apply hh'.trans
  apply Law.prob_mono
  rintro z ⟨⟨h₁,h₂⟩,h₃⟩
  rw [read_eq] at h₃
  exact ⟨h₁,h₂,h₃⟩
end
end Bounty.Regular82.TagBound
end SourceTagBoundGraph
