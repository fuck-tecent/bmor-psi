import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part034

open IntermediateField
open MvPolynomial

namespace Port322
section Source390
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
end Signs
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]
variable (K : Type*) [CommRing K] {Q b : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anticommutator (i j : Fin Q) :
    contract (b := b+1) K j * create (b := b+1) K i +
      create (b := b) K i * contract (b := b) K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply, sign_erase_self, sign_sq,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply, sign_insert_self, sign_sq,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)
open Real in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end
end Source390
section Source391
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
variable {A Y R K : Type} [Field K] [Fintype A]
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)
end
variable (v : AbsoluteValue K ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, tmul_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end Source391
section Source392
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, tmul_apply, wire, Finset.mul_sum]
variable {X : Type} [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]
variable [DecidableEq S]
include p in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      exact Layout.ext fun _ _ _ => and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]
variable {a b : S} {c : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]
variable {M : Type}
open Function
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)
variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}
omit [DecidableEq S] [Finite Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed, Layout.map_comap, Layout.map_prod, Layout.map_atom]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint
variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT, p.real_zero]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => ite_eq_left hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end Source392
section Source393
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by (ext coord; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring),
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by (ext coord; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring),
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT, p.real_zero]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h, p.val_zero]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end Source393
section Source394
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x
namespace ScoreSystem
variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)
variable [TopologicalSpace X] [CompactSpace X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) := {
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  , add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith
end ScoreSystem
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end Source394
end Port322
namespace Port322
section Source534
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma span_dlog_eq (s : Set K) :
    Submodule.span K (dlog k '' s) = dSpan k s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (D_mem_dSpan hx)
  · rw [dSpan_le]
    intro x hx
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dlog_mem_dSpan_iff {x : K} {s : Set K} :
    dlog k x ∈ dSpan k s ↔ D k K x ∈ dSpan k s := by
  constructor
  · intro h
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ h
  · intro h
    exact Submodule.smul_mem _ _ h
variable {k}
variable {ι : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma li_dlog_iff [CharZero K] {x : ι → K} :
    LinearIndependent K (dlog k ∘ x) ↔ AlgebraicIndependent k x := by
  constructor
  · intro h
    have hne (i) : x i ≠ 0 := by
      intro hn
      exact h.ne_zero i (by simp [hn, dlog_zero])
    rw [ai_iff_li_differential]
    let u := fun i => Units.mk0 _ (hne i)
    have he : (D k K) ∘ x = u • (dlog k ∘ x) :=
      funext fun _ => (self_smul_dlog _ _).symm
    rw [he]
    exact h.units_smul u
  · intro h
    exact (ai_iff_li_differential.mp h).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (h.ne_zero i)))
variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_extend_dual (f : Ω[K⁄k] →ₗ[K] L) :
    ∃ g : Ω[L⁄k] →ₗ[L] L, ∀ w, g (KaehlerDifferential.map k k K L w) = f w := by
  obtain ⟨d, hd⟩ := extend_derivation (E := L) (f.compDer (D k K))
  refine ⟨d.liftKaehlerDifferential, fun w => ?_⟩
  have htop : w ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    trivial
  induction htop using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨x, rfl⟩ := hw
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact DFunLike.congr_fun hd x
  | zero => simp
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul, LinearMap.map_smul_of_tower]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma li_map_iff {x : ι → Ω[K⁄k]} :
    LinearIndependent L (KaehlerDifferential.map k k K L ∘ x) ↔ LinearIndependent K x := by
  constructor
  · intro h
    refine LinearIndependent.of_comp (KaehlerDifferential.map k k K L) (h.restrict_scalars ?_)
    simpa [Algebra.smul_def] using (algebraMap K L).injective
  · intro h
    rw [li_iff_dual]
    intro y
    obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap h y
    obtain ⟨g, hg⟩ := exists_extend_dual L f
    exact ⟨g, fun i => (hg _).trans (hf i)⟩
omit [CharZero L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ker_relative :
    (KaehlerDifferential.map k K L L).ker = dSpan k (Set.range (algebraMap K L)) := by
  refine le_antisymm ?_ (dSpan_le.mpr ?_)
  · let S := dSpan k (Set.range (algebraMap K L))
    have H : (⊤ : Submodule K Ω[K⁄k]) ≤
        (S.restrictScalars K).comap (KaehlerDifferential.map k k K L) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (s := Set.range (algebraMap K L)) (Set.mem_range_self _)
    rw [← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul _ y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@H y trivial)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_D]
    exact (D K L).map_algebraMap x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dlog_mem_span_iff {x : L} :
    dlog k x ∈ Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) ↔
    IsAlgebraic K x := by
  change _ ∈ Submodule.span _ (Set.range (dlog k ∘ (algebraMap K L))) ↔ _
  rw [Set.range_comp, span_dlog_eq, dlog_mem_dSpan_iff, ← ker_relative, LinearMap.mem_ker, map_D]
  exact OAI.NumberTheory.Transcendence.Fields.D_eq_zero
variable (k K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma span_dlog_of_algebraic [Algebra.IsAlgebraic K L] :
    Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) = ⊤ := by
  apply top_unique
  rw [← span_dlog, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (dlog_mem_span_iff L).mpr (Algebra.IsAlgebraic.isAlgebraic _)
end OAI.NumberTheory.Vojta.Geometry
end
end
end Source534
section Source535
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Dlog
open Polynomial
variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsLog (O : ValuationSubring K) [Module O M] (l : K → M) : Prop where
  zero : l 0 = 0
  mul {x y} : x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y
  add (x y : O) : (x + y) • l (x + y : O) = x • l x + y • l y
variable {O : ValuationSubring K} [Module O M] {l : K → M}
namespace IsLog
variable (hl : IsLog O l)
include hl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma one : l 1 = 0 := by
  simpa using hl.mul one_ne_zero one_ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pow {x} (hx : x ≠ 0) (i : ℕ) : l (x ^ i) = i • l x := by
  induction i with
  | zero => rw [pow_zero, hl.one, zero_smul]
  | succ i ih => rw [pow_succ, hl.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def scaled (hl : IsLog O l) (t : K) : O →+ M where
  toFun x := x • l x + x • l t
  map_zero' := by simp
  map_add' x y := by rw [hl.add, add_smul, add_add_add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma scaled_apply {t} (ht : t ≠ 0) (x) :
    hl.scaled t x = x • l ((x : K) * t) := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero]
  · rw [hl.mul (by simpa using hx) ht, smul_add]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mem_step (S : Submodule O M) (x y : K)
    (h : O.valuation y ≤ O.valuation x)
    (hy : l y ∈ S) (hr : l (x - y) ∈ S) : l x ∈ S := by
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := (O.valuation_le_iff _ _).mp h
  have e := map_add (hl.scaled x) a (1 - a)
  rw [add_sub_cancel, hl.scaled_apply hx, hl.scaled_apply hx, hl.scaled_apply hx] at e
  simp only [OneMemClass.coe_one, one_mul, one_smul, AddSubgroupClass.coe_sub, sub_mul] at e
  rw [e]
  exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mem_mul {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x * y) ∈ S := by
  by_cases h : x * y = 0
  · rw [h, hl.zero]
    exact zero_mem _
  rw [hl.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact S.add_mem hx hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mem_div {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x / y) ∈ S := by
  rw [div_eq_mul_inv]
  apply hl.mem_mul hx
  by_cases h : y = 0
  · rw [h, inv_zero, hl.zero]
    exact zero_mem _
  have he : l y⁻¹ = -l y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.mul (inv_ne_zero h) h, inv_mul_cancel₀ h, hl.one]
  rw [he]
  exact S.neg_mem hy
omit hl in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma split_induction [IsAlgClosed K] {motive : K[X] → Prop}
    (constantCase : ∀ c, motive (Polynomial.C c)) (step : ∀ p z, motive p → motive (p * (Polynomial.X - Polynomial.C z)))
    (p) : motive p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => simpa using constantCase p.leadingCoeff
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (Polynomial.X - _), ← mul_assoc]
    exact step _ _ ih
omit hl in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coeff_bound [IsAlgClosed K] (p : K[X]) (r : K)
    (h : ∀ z, p.eval z = 0 → O.valuation r ≤ O.valuation (r - z)) (i : ℕ) :
    O.valuation (p.coeff i * r ^ i) ≤ O.valuation (p.eval r) := by
  induction p using split_induction generalizing i with
  | constantCase c => cases i <;> simp
  | step p z ih =>
    have hr := h z (by simp)
    have hz : O.valuation z ≤ O.valuation (r - z) := by
      simpa only [sub_sub_cancel] using O.valuation.map_sub_le hr le_rfl
    specialize ih (fun y hy => h y (by rw [Polynomial.eval_mul, hy, zero_mul]))
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_mul _ (eval r p)]
    cases i with
    | zero =>
      simpa [O.valuation.map_neg] using mul_le_mul' (ih 0) hz
    | succ i =>
      rw [Polynomial.coeff_mul_X_sub_C, sub_mul]
      apply O.valuation.map_sub_le
      · rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_le_mul' (ih i) hr
      · rw [mul_right_comm, map_mul]
        exact mul_le_mul' (ih _) hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma implicit_step [IsAlgClosed K] (S : Submodule O M)
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    (p : K[X]) (r : K) (hr : r ≠ 0) (hp : p.eval r = 0)
    (hd : (derivative p).eval r ≠ 0)
    (hc : ∀ z, (derivative p).eval z = 0 → O.valuation r ≤ O.valuation (r - z))
    (hs : ∀ i, l (p.coeff i) ∈ S) :
    l r ∈ S := by
  let t := (derivative p).eval r * r
  have ht : t ≠ 0 := mul_ne_zero hd hr
  let a (i) := p.coeff i * r ^ i / t
  have h0 : ∑ i ∈ p.support, a i = 0 := by
    unfold a
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at hp
    rw [← Finset.sum_div, hp, zero_div]
  have ha (i : ℕ) (hi : i ≠ 0) : a i ∈ O := by
    obtain _ | i := i
    · contradiction
    have h := coeff_bound (derivative p) r hc i
    rw [Polynomial.coeff_derivative, mul_right_comm _ (_ + 1), map_mul, hv, mul_one] at h
    rw [← O.valuation_le_one_iff]
    unfold a
    rw [map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr ht), pow_succ, ← mul_assoc, map_mul,
      map_mul _ _ r]
    exact mul_le_mul' h le_rfl
  have hb (i) : a i ∈ O := by
    by_cases hi : i ≠ 0
    · exact ha _ hi
    push Not at hi
    subst i
    by_cases hn : p.coeff 0 = 0
    · simp [a, hn]
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hn)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem (sum_mem (fun _ h => ha _ (Finset.mem_erase.mp h).1))
  let b (i) : O := ⟨a i, hb i⟩
  have hb0 : ∑ i ∈ p.support, b i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h0
  have hb1 : ∑ i ∈ p.support, b i * (i : O) = 1 := by
    apply (show Function.Injective (algebraMap O K) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast, map_one]
    change ∑ i ∈ p.support, a i * (i : K) = 1
    unfold a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq ht]
    unfold t
    rw [derivative_eval, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases i with
    | zero => simp
    | succ i => rw [mul_right_comm _ (r ^ _), pow_succ, Nat.add_sub_cancel, ← mul_assoc _ _ r]
  have he : (∑ i ∈ p.support, b i • l (p.coeff i)) + l r = 0 := by
    conv_lhs =>
      rhs
      rw [← one_smul O (l r), ← hb1, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← map_zero (hl.scaled t), ← hb0, map_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hei : (b i : K) * t = p.coeff i * r ^ i := div_mul_cancel₀ _ ht
    rw [hl.scaled_apply ht, hei, hl.mul (mem_support_iff.mp hi) (pow_ne_zero _ hr),
      hl.pow hr, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [eq_neg_of_add_eq_zero_right he]
  exact S.neg_mem (sum_mem (fun _ _ => S.smul_mem _ (hs _)))
open IntermediateField Port322.IntermediateField
variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
omit hl [IsAlgClosed K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma adjoin_alg {y z : K} (hy : IsAlgebraic E y) (hz : z ∈ E⟮y⟯) :
    IsAlgebraic E z := by
  have := isAlgebraic_adjoin_simple hy.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E⟮y⟯)).algHom E⟮y⟯.val
include hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma center_step (S : Submodule O M) (p : E[X]) (x : K)
    (hp : Polynomial.aeval x p = 0) (hd : Polynomial.aeval x (derivative p) ≠ 0)
    (h : ∀ y : K, y = 0 ∨ Polynomial.aeval y (derivative p) = 0 → ∀ z ∈ E⟮y⟯, l z ∈ S) :
    l x ∈ S := by
  classical
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  let q := (derivative p).map (algebraMap E K)
  have hq : q ≠ 0 := by
    unfold q
    exact fun e => hd (by rw [Polynomial.aeval_def, ← Polynomial.eval_map, e, Polynomial.eval_zero])
  let t := insert (0 : K) q.roots.toFinset
  have ht (y) : y ∈ t ↔ y = 0 ∨ Polynomial.aeval y (derivative p) = 0 := by
    rw [Finset.mem_insert, Multiset.mem_toFinset, mem_roots hq, Polynomial.aeval_def, ← Polynomial.eval_map]
    rfl
  obtain ⟨y, hy, hmin⟩ := t.exists_min_image (fun y => O.valuation (x - y)) (by simp [t])
  have hy' := (ht y).mp hy
  have hr : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hy'.elim hx hd)
  have hyb : O.valuation y ≤ O.valuation x := by
    have hm := hmin 0 ((ht _).mpr (.inl rfl))
    rw [sub_zero] at hm
    simpa only [sub_sub_cancel] using O.valuation.map_sub_le le_rfl hm
  specialize h _ hy'
  refine hl.mem_step S x y hyb (h _ (mem_adjoin_simple_self E y)) ?_
  let u := (p.map (algebraMap E K)).comp (Polynomial.X + Polynomial.C y)
  have hdu (z : K) : (derivative u).eval z = Polynomial.aeval (z + y) (derivative p) := by
    rw [derivative_comp, derivative_map, derivative_add, derivative_X, derivative_C,
      (add_zero), one_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_map, Polynomial.aeval_def]
  apply hl.implicit_step S hv u (x - y) hr
  · rwa [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel, Polynomial.eval_map, ← Polynomial.aeval_def]
  · rwa [hdu, sub_add_cancel]
  · intro z hz
    rw [hdu] at hz
    rw [sub_right_comm, sub_sub]
    exact hmin _ ((ht _).mpr (.inr hz))
  · intro i
    let w := (p.map (algebraMap E E⟮y⟯)).comp (Polynomial.X + Polynomial.C (AdjoinSimple.gen E y))
    have he : w.map (algebraMap E⟮y⟯ K) = u := by
      rw [Polynomial.map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [← he, Polynomial.coeff_map]
    exact h _ (w.coeff i).property
variable [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mem_alg (S : Submodule O M)
    (hs : ∀ z, l (algebraMap E K z) ∈ S) {x : K} (hx : IsAlgebraic E x) :
    l x ∈ S := by
  have : CharZero E := CharZero.of_module K
  induction hn : (minpoly E x).natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval E x)
    refine hl.center_step hv S _ x (minpoly.aeval E x) hd ?_
    rintro y (rfl | hy) z hz
    · rw [adjoin_zero, IntermediateField.mem_bot] at hz
      obtain ⟨z, rfl⟩ := hz
      exact hs _
    have hd0 : derivative (minpoly E x) ≠ 0 := fun e => hd (by rw [e, map_zero])
    have hy' : IsAlgebraic E y := ⟨_, hd0, hy⟩
    have hz' := adjoin_alg hy' hz
    have := adjoin.finiteDimensional hy'.isIntegral
    refine ih _ ?_ hz' rfl
    calc
      (minpoly E z).natDegree ≤ (minpoly E y).natDegree := by
        rw [← adjoin.finrank hz'.isIntegral, ← adjoin.finrank hy'.isIntegral]
        exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
      _ ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hd0
      _ < _ := hn ▸ natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne'
omit hv [CharZero K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma simple_aux (x : K) (U : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ U)
    (hy : ∀ y, IsAlgebraic E y → l (x - y) ∈ U) :
    Submodule.span O (l '' (E⟮x⟯ : Set K)) ≤ U := by
  have heval (p : E[X]) : l (Polynomial.aeval x p) ∈ U := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, Polynomial.leadingCoeff_map]
    refine hl.mem_mul (he _) (Multiset.prod_induction (fun z => l z ∈ U) _
      (fun _ _ => hl.mem_mul) (by rw [hl.one]; exact zero_mem _) ?_)
    intro _ hz
    obtain ⟨y, hr, rfl⟩ := Multiset.mem_map.mp hz
    rw [mem_roots', IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    exact hy y ⟨p, fun e => hr.1 (by rw [e, Polynomial.map_zero]), hr.2⟩
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  exact hl.mem_div (heval p) (heval q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma simple_rep (x : K) (S : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ S)
    {m : M} (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K))) :
    ∃ w : K, m ∈ S ⊔ O ∙ l w := by
  let I := {y : K // IsAlgebraic E y}
  let y0 : I := ⟨0, isAlgebraic_zero⟩
  have : Nonempty I := ⟨y0⟩
  let T (y : I) := S ⊔ O ∙ l (x - y)
  have hle (y) : S ≤ T y := le_sup_left
  have ht (y : I) : l (x - y) ∈ T y :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : Directed (· ≤ ·) T := by
    have comp (y z : I) (h : O.valuation (x - y) ≤ O.valuation (x - z)) : T z ≤ T y := by
      refine sup_le (hle _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      refine hl.mem_step _ _ _ h (ht _) ?_
      rw [sub_sub_sub_cancel_left]
      exact hle _ (hl.mem_alg hv S he (y.property.sub z.property))
    intro y z
    rcases le_total (O.valuation (x - y)) (O.valuation (x - z)) with h|h
    · exact ⟨y, le_rfl, comp _ _ h⟩
    · exact ⟨z, comp _ _ h, le_rfl⟩
  have hu := hl.simple_aux x (iSup T)
    (fun z => le_iSup T y0 (hle y0 (he z)))
    (fun y hy => le_iSup T ⟨y, hy⟩ (ht _)) hm
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_of_directed T hd).mp hu
  exact ⟨_, hy⟩
variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (motive := fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩
end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end Source535
section Source538
namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog
variable {K : Type} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dual_test (O : ValuationSubring K) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 → x ∈ O)
    {M : Type} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
    (S : Submodule O M)
    {ι : Type} (s : Finset ι) (x : ι → M) (hx : ∀ i ∈ s, x i ∈ S)
    (m : M)
    (hm : ∀ (f : M →ₗ[K] K) (c : Γ), (∀ i ∈ s, v (f (x i)) ≤ c) → v (f m) ≤ c) :
    m ∈ S := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    by_cases h : m = 0
    · exact h ▸ S.zero_mem
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K h
    have hpos := v.pos_iff.mpr hf
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hpos.not_ge (hm f _ (by simp)))
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f (x i))) hs
    have hfm := hm f _ hmax
    have hjpos := hpos.trans_le hfm
    let p := LinearMap.id - f.smulRight ((f (x j))⁻¹ • x j)
    have pe (a) : p a = a - (f a / f (x j)) • x j := by
      rw [div_eq_mul_inv, ← smul_smul]
      rfl
    have pj : p (x j) = 0 := by
      rw [pe, div_self (v.pos_iff.mp hjpos), one_smul, sub_self]
    have ps (a) (ha : v (f a) ≤ v (f (x j))) : p a ∈ S ↔ a ∈ S := by
      have hr : f a / f (x j) ∈ O :=
        hv _ (by rwa [map_div₀, div_le_one₀ hjpos])
      rw [pe, show f a / _ = algebraMap O K ⟨_, hr⟩ from rfl,
        IsScalarTower.algebraMap_smul, S.sub_mem_iff_left (S.smul_mem _ (hx j hj))]
    refine (ps m hfm).mp (ih _ (Finset.erase_ssubset hj) (p ∘ x) ?_ _ ?_)
    · intro i hi
      exact (ps _ (hmax _ (Finset.mem_of_mem_erase hi))).mpr
        (hx _ (Finset.mem_of_mem_erase hi))
    · intro g c hgc
      refine hm (g.comp p) c (fun i hi => ?_)
      by_cases hij : i = j
      · rw [LinearMap.comp_apply, hij, pj, map_zero, map_zero]
        exact zero_le
      exact hgc i (Finset.mem_erase.mpr ⟨hij, hi⟩)
open OAI.NumberTheory.Transcendence
variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → (ValuationSubring.comap P (algebraMap K L))) (x : ι → K) :
    (KaehlerDifferential.map k k K L) (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, (RZ.valuationMap (B := P) (algebraMap K L) le_rfl) (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl) _)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]
variable [CharZero k]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma val_nat (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (i : ℕ) : O.valuation ((i : K) + 1) = 1 := by
  let f := (algebraMap k K).codRestrict O hk
  have hu : IsUnit (f (i.succ : k)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map f
  have h : O.valuation (algebraMap k K i.succ) = 1 := (O.valuation_eq_one_iff _).mp hu
  rwa [map_natCast, Nat.cast_succ] at h
omit [CharZero k] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma up_hyp (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (x) : algebraMap k L x ∈ P := by
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hk x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : (KaehlerDifferential.map k k K L) ω ∈ Submodule.span P (Set.range ((KaehlerDifferential.map k k K L) ∘ x))) :
    ω ∈ Submodule.span ((ValuationSubring.comap P (algebraMap K L))) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g ((KaehlerDifferential.map k k K L) z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k ((ValuationSubring.comap P (algebraMap K L))))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span ((ValuationSubring.comap P (algebraMap K L))) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : (KaehlerDifferential.map k k K L) ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range ((KaehlerDifferential.map k k K L) ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap (KaehlerDifferential.map k k K L)
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
open IsLocalRing
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma OrderMap.zero {P : ValuationSubring L} {κ : Type} [Field κ] {ord : L → κ}
    (ho : OrderMap P ord) : ord 0 = 0 :=
  ho.vanishes _ P.zero_mem (by rw [inv_zero]; exact P.zero_mem)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this
variable {κ : Type} [Field κ]
open Additive in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap ((ValuationSubring.comap P (algebraMap K L))) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (red : ((ValuationSubring.comap P (algebraMap K L))) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap ((ValuationSubring.comap P (algebraMap K L))) ord)
    {ι : Type} (s : Finset ι) (a : ι → (ValuationSubring.comap P (algebraMap K L))) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField ((ValuationSubring.comap P (algebraMap K L)))) hn
  have := RZ.valuationMapLocal (B := P) (algebraMap K L)
  let g := ResidueField.map ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl))
  have hfg b z : g (f (red b * z)) = residue P ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl) b) * g (f z) := by
    have e : red b * z = residue ((ValuationSubring.comap P (algebraMap K L))) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => (RZ.valuationMap (B := P) (algebraMap K L) le_rfl) (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr
end Dlog
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h
end OAI.NumberTheory.Vojta.Geometry
end Source538
end Port322
namespace Port322
section Source244
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval
variable {K S T : Type} [Field K]
class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) :
    letI := @Price.topologyData; IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := @Price.funData; ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma geometry [Laws] (e : K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws e
  compact := Laws.compact
  stretch := Laws.stretch
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_id (p : Price K S) : p.pull id = p := by
  apply Price.ext
  intro x
  rw [Price.pull_apply, Obj.map_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩
variable [Geometry K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proper [Nonempty S] : letI := @Price.topologyData; IsProperMap (Price.d : Price K S → Distance S) := by
  let _df := @Price.funData
  let _dp := @Price.topologyData
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ := (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  let q : Price K S := ⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp)
    (Eventually.of_forall Price.spec)⟩
  have hq : Tendsto (id : Price K S → Price K S) (F : Filter (Price K S)) (𝓝 q) :=
    by
      have hi : IsInducing (Subtype.val : Price K S → (Obj K S → ℝ)) := ⟨rfl⟩
      exact (hi.tendsto_nhds_iff (f := id) (l := (F : Filter (Price K S))) (y := q)).mpr
        (tendsto_pi_nhds.mpr hp)
  exact ⟨q, tendsto_id'.mp hq⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    letI := @Price.funData; ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := letI := @Price.topologyData; proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by
    rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plane [Finite S] [Nonempty S] (p : Price K S) (h : NonTree p.d) :
    ∃ q : Price K Plane, q.d = dist := by
  let _dp := @Price.topologyData
  let := Fintype.ofFinite S
  let A := Finset Plane
  let site (s : A) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s : A) (x : Plane) : Option s := if hx : x ∈ s then some ⟨x, hx⟩ else none
  let d (s : A) (x y : Plane) := dist (site s (f s x)) (site s (f s y))
  have lim : Tendsto d atTop (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with s (hx : x ∈ s) (hy : y ∈ s)
    simp [d, f, site, hx, hy]
  apply proper.isClosed_range.mem_of_tendsto lim
  refine Eventually.of_forall fun s => ?_
  obtain ⟨q, e⟩ := (family K).plane ⟨p, rfl⟩ h (site s)
  exact ⟨q.pull (f s), by rw [dist_pull, e]; rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c, hc⟩ := h a b t
    refine ⟨c, fun z => ?_⟩
    let f : Fin 4 → S := ![a, b, c, z]
    have g : (family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f, by rw [dist_pull, e]; rfl⟩
    rw [dist_comm z c, dist_comm z a, dist_comm z b,
      mul_comm (1 - (t : ℝ)) (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3
inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)
open Term
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def request (K : Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}
omit [Geometry K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma closed_request (v : Term S) : letI := @Price.topologyData; IsClosed (request K v) := by
  let _dp := @Price.topologyData
  cases v with
  | leaf => exact isClosed_univ
  | join a b t =>
    exact (isClosed_eq (Price.continuous_d ..)
        (continuous_const.mul (Price.continuous_d ..))).inter
      (isClosed_eq (Price.continuous_d ..) (continuous_const.mul (Price.continuous_d ..)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma extension [Finite S] [Nonempty S] (p : Price K S) (a b : S) (t : I)
    {M : ℝ} (hd : ∀ x y, p.d x y ≤ M) :
    ∃ q : Price K (Option S), (∀ x y, q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x : Option S) := x.getD a
  let g (x : Option S) := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q, fun x y => ?_, eq, h' none⟩
  calc
    _ ≤ (1-(t:ℝ)) * (p.pull f).d x y + t * (p.pull g).d x y := h _
    _ ≤ (1-(t:ℝ)) * M + t * M := by
      rw [Price.d_pull, Price.d_pull]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left (hd ..) t.2.1)
    _ = M := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma finiteRequests [Finite S] [Nonempty S] (p : Price K S) {M : ℝ}
    (hd : ∀ x y, p.d x y ≤ M) (s : Finset (Term S)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : Price K A) (f : Term S → A),
      (∀ x y, q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s, q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · let f : Term S → S
        | .leaf i => i
        | _ => Classical.arbitrary S
      exact ⟨S, inferInstance, inferInstance, p, f, hd, pull_id p, by simp⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := ih _ (Finset.erase_ssubset hv)
    cases v with
    | leaf i =>
      refine ⟨A, inferInstance, inferInstance, q, f, hq, he, fun w hw => ?_⟩
      rcases eq_or_ne w (leaf i) with rfl|ne
      · trivial
      · exact req _ (Finset.mem_erase.mpr ⟨ne, hw⟩)
    | join a b t =>
      let v := join a b t
      obtain ⟨q', hq', e, bet⟩ := extension q (f a) (f b) t hq
      let g (u : Term S) := if u = v then none else some (f u)
      refine ⟨Option A, inferInstance, inferInstance, q', g, hq', ?_, ?_⟩
      · rw [show g ∘ leaf = some ∘ (f ∘ leaf) by ext; simp [g, v], Price.pull_comp, e, he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt : max x.height y.height + 1 ≤ v.height := hmax _ hw
        have hx : x ≠ v := ne_of_apply_ne Term.height (by omega)
        have hy : y ≠ v := ne_of_apply_ne Term.height (by omega)
        change Between (q'.pull g).d x y (join x y z) z
        simp only [Between, Price.d_pull, g, ite_eq_right hx, ite_eq_right hy]
        split
        · rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
          exact bet
        · rename_i hh
          have r : Between (q.pull f).d x y (join x y z) z :=
            req _ (Finset.mem_erase.mpr ⟨hh, hw⟩)
          simpa only [← e, Between, Price.d_pull] using r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma terms [Finite S] [Nonempty S] (p : Price K S) :
    ∃ q : Price K (Term S), q.pull leaf = p ∧ ∀ v, q ∈ request K v := by
  let _dp := @Price.topologyData
  let _dh := @Price.t2Data
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry p.d)).bddAbove
  have cmp := (Geometry.compact (fun _ _ => M)).inter_right
    (isClosed_eq (Price.continuous_pull Port322.OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.leaf) (continuous_const (y := p)))
  obtain ⟨r, ⟨-, hr⟩, h⟩ := cmp.inter_iInter_nonempty (request K) closed_request fun s => by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := finiteRequests p
      (fun x y => hM (mem_range_self (x, y))) s
    rw [Price.pull_comp] at he
    exact ⟨_, ⟨fun x y => (q.d_pull f x y).le.trans (hq ..), he⟩, mem_iInter₂.mpr req⟩
  exact ⟨r, hr, mem_iInter.mp h⟩
variable [Laws]
omit [Geometry K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : letI := @Price.funData; p.pull f x ≤ p.pull g x := by
  let _df := @Price.funData
  let _dr := @Raw.finite
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [Price.pull_apply,h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q, he, req⟩ := terms p
  let := (Geometry.wirelaws q).space
  let X := SeparationQuotient (Term S)
  let π : Term S → X := SeparationQuotient.mk
  choose g hg using (show Function.Surjective π from SeparationQuotient.surjective_mk)
  have iso (x y) : q.d x y = dist (π x) (π y) := rfl
  have e : (q.pull g).d = dist := by
    funext x y
    rw [Price.d_pull, iso, hg, hg]
  have sp : CAT.Space X := space_of_segments _ e fun x y t => by
    rw [← hg x, ← hg y]
    refine ⟨π (join (g x) (g y) t), req (join (g x) (g y) t)⟩
  refine ⟨X, inferInstance, sp, q.pull g, π ∘ leaf, e, ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro i; rw [iso, Function.comp_apply, hg]; exact dist_self _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    letI := @Price.funData; p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  let _df := @Price.funData
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    letI := @Price.funData; p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  let _df := @Price.funData
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chord [MetricSpace T] [CAT.Space T] (p : Price K T) (e : p.d = dist)
    (a b : S → T) (t : I) (x : Obj K S) :
    letI := @Price.funData; p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-(t:ℝ))*p.pull a x + t*p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..), CAT.dist_chord_right ..⟩
end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end
end
end Source244
section Source245
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Tensor.WireGeometry
open scoped Classical
open Filter Topology
open scoped Pointwise
namespace Square
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev S := Fin 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def put : S → Plane :=
  ![!₂[0,0], !₂[3,0], !₂[3,4], !₂[0,4]]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev bridge (a b : S) := (Raw.edge ℚ a b (Fin 2)).obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Side₁ := letI := @Obj.monoidZeroData; bridge 0 1 * bridge 2 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Side₂ := letI := @Obj.monoidZeroData; bridge 0 3 * bridge 2 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev diagonal := (Raw.edge ℚ (0 : S) 2 (Fin 2)).prod (Raw.edge ℚ (1 : S) 3 (Fin 2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev cross := diagonal.obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def stock : Set (Obj ℚ S) := {Side₁, Side₂}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma distdata :
    dist (put 0) (put 1) = 3 ∧ dist (put 2) (put 3) = 3 ∧
    dist (put 0) (put 3) = 4 ∧ dist (put 2) (put 1) = 4 ∧
    dist (put 0) (put 2) = 5 ∧ dist (put 1) (put 3) = 5 := by
  rw [show put 2 = !₂[3,4] from rfl, show put 3 = !₂[0,4] from rfl]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [EuclideanSpace.dist_eq]
  all_goals apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  all_goals norm_num [put, Fin.sum_univ_two, Real.dist_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma bridge_ne {a b : S} : letI := @Obj.monoidZeroData; bridge a b ≠ 0 := Raw.edge_ne _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma live : Live stock :=
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  ⟨Side₁, .inl rfl, mul_ne_zero bridge_ne bridge_ne⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma buy (h : ∀ p : Price ℚ S, ¬ NonTree p.d) : AsymptoticSpan cross stock := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross} stock (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross, rfl, mul_ne_zero bridge_ne bridge_ne⟩
  rintro p _ (rfl : _ = cross)
  have pair (a b c d : S) : p (bridge a b * bridge c d) = p.d a b + p.d c d :=
    p.mul bridge_ne bridge_ne
  have g : p cross ≤ max (p Side₁) (p Side₂) := by
    unfold cross diagonal Side₁ Side₂
    rw [Raw.prod_obj, pair, pair, pair]
    exact le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁, .inl rfl, g⟩
  · exact ⟨Side₂, .inr rfl, g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Cheap (b : ℝ) (r : Raw ℚ S) :=
  TP (r.lay.map put) (fun i => (r.val i : ℂ)) b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cheap_res {b : ℝ} {r s : Raw ℚ S} (h : Cheap b r) (g : r.obj.Res s.obj) :
    Cheap b s :=
  let _dr := @Raw.finite
  h.res (Obj.res_obj.mp ((g.map put).base (Rat.castHom ℂ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Safe (f a b : ℝ) (x : Obj ℚ S) :=
  ∀ r : Raw ℚ S, r.obj = x →
    (∀ i, ShortEntry (a - f * bits r.X) (r.val i)) ∧ Cheap b r
variable {f a b a' b' : ℝ} {x y : Obj ℚ S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma safe {r : Raw ℚ S} (t : ∀ i, ShortEntry (a - f * bits r.X) (r.val i)) (h : Cheap b r) :
    Safe f a b r.obj := by
  let _dw := @Obj.monoidZeroData
  intro s g
  refine ⟨fun i => ?_,cheap_res h (g ▸ Obj.Res.refl _)⟩
  by_cases z : s.obj = 0
  · rw [Raw.obj_zero.mp z]
    exact ShortEntry.zero _
  obtain ⟨e,-,v⟩ := Raw.iso_of g z
  rw [v, bits_congr e]
  exact t _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Safe.mul (h : Safe f a b x) (h' : Safe f a' b' y) :
    letI := @Obj.monoidZeroData; Safe f (a + a') (b + b') (x * y) := by
  let _dr := @Raw.finite
  let _dw := @Obj.monoidZeroData
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  obtain ⟨t,c⟩ := h r rfl
  obtain ⟨t',c'⟩ := h' s rfl
  rw [← Raw.prod_obj]
  apply safe
  · rintro ⟨i,j⟩
    have : Nonempty r.X := ⟨i⟩
    have : Nonempty s.X := ⟨j⟩
    change ShortEntry (_ - _ * bits (r.X × s.X)) (r.val i * s.val j)
    rw [bits_prod, mul_add, add_sub_add_comm]
    exact (t _).mul (t' _)
  · change TP ((r.lay.prod _).map _) _ _
    rw [Layout.map_prod]
    exact (c.tmul c').congr fun i => (Rat.cast_mul ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Safe.one : letI := @Obj.monoidZeroData; Safe f 0 0 1 := by
  let _dw := @Obj.monoidZeroData
  rw [← Raw.one_obj]
  apply safe
  · intro i
    rw [bits_subsingleton, mul_zero, sub_zero]
    exact ShortEntry.one
  · exact TP.const ((Raw.one ℚ S).lay.map _) (1 : ℚ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Safe.mask {r s : Raw ℚ S} (h : Safe 1 a b r.obj) (m : Mask r s) : Safe 0 a b s.obj := by
  let _dr := @Raw.finite
  obtain ⟨t,c⟩ := h r rfl
  refine safe (fun j => ?_) (cheap_res c m.res)
  obtain ⟨k,-,k01,e⟩ := m
  let := Fintype.ofFinite r.X
  rw [e, finsum_eq_sum_of_fintype]
  apply ShortEntry.mono (ShortEntry.sum (a := a - 1 * bits r.X) _ _) (by linarith)
  intro i
  rcases k01 (i,j) with v|v
  · rw [v, Int.cast_zero, mul_zero]
    exact ShortEntry.zero _
  · rw [v, Int.cast_one, mul_one]
    exact t i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma bit : bits (Fin 2) = 1 := by norm_num [bits_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma safe_bridge {a b : S} (h : dist (put a) (put b) ≤ 4) : Safe 1 2 4 (bridge a b) := by
  apply safe
  · intro i
    change ShortEntry (2-1*bits (Fin 2 × Fin 2)) (wire (Fin 2) ℚ i)
    norm_num [bits_prod, bit]
    unfold wire
    split
    · exact ShortEntry.one
    · exact ShortEntry.zero _
  · change TP ((Layout.wire ..).map put) (fun i => (wire _ ℚ i : ℂ)) _
    simp only [Layout.wire, Layout.map_prod, Layout.map_atom]
    exact ((tp_wire (put a) (put b) (Fin 2)).mono (by rwa [bit, mul_one])).congr
      fun i => by unfold wire; split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def SafeAt (f : ℝ) (m : ℕ) (x : Obj ℚ S) :=
  Safe f (4*m) (8*m) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma safeAt_mul {m n : ℕ} (h : SafeAt f m x) (g : SafeAt f n y) : letI := @Obj.monoidZeroData; SafeAt f (m+n) (x*y) := by
  let _dw := @Obj.monoidZeroData
  simpa [SafeAt,mul_add] using Safe.mul h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma safeAt_one : letI := @Obj.monoidZeroData; SafeAt f 0 1 := by
  let _dw := @Obj.monoidZeroData
  simpa [SafeAt] using Safe.one (f := f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma stocked {m : ℕ} (h : letI := @Obj.monoidZeroData; x ∈ stock^m) : SafeAt 1 m x := by
  let _dw := @Obj.monoidZeroData
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    exact h.symm ▸ safeAt_one
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    apply safeAt_mul (ih hy)
    unfold SafeAt
    rw [show 4 * ((1:ℕ):ℝ) = 2+2 by norm_num, show 8 * ((1:ℕ):ℝ) = 4+4 by norm_num]
    obtain ⟨h₁,h₂,h₃,h₄,-⟩ := distdata
    rcases hz with (rfl|hz)
    · exact (safe_bridge (by linarith)).mul (safe_bridge (by linarith))
    · obtain rfl : z = Side₂ := hz
      exact (safe_bridge h₃.le).mul (safe_bridge h₄.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def alphabet : Alpha ℚ S := {p | SafeAt 0 p.1 p.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma receives : Receives alphabet stock := by
  let _dw := @Obj.monoidZeroData
  intro m _ x hx
  obtain ⟨r,rfl⟩ := x.exists_rep
  refine ⟨r,rfl,fun n _ s h => Safe.mask (stocked ?_) h⟩
  rw [Raw.power_obj, pow_mul]
  exact Set.pow_mem_pow hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma safe_word {n : ℕ} (h : x ∈ Words alphabet n) : SafeAt 0 n x :=
  let _dw := @Obj.monoidZeroData
  word_induction h safeAt_one (fun _ _ _ g => g) (fun _ _ _ _ => safeAt_mul)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev X := diagonal.X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev I (n : ℕ) := Fin n → X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev layout : Layout Plane X := diagonal.lay.map put
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Y : X → ℂ := tmul (wire (Fin 2) ℂ) (wire (Fin 2) ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Yn (n : ℕ) : I n → ℤ := tpow (tmul (wire (Fin 2) ℤ) (wire (Fin 2) ℤ)) n
variable {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma bitsI (n) : bits (I n) = 4*n := by
  change bits (Fin n → (Fin 2 × Fin 2) × Fin 2 × Fin 2) = _
  simp only [bits_fun,bits_prod,bit,Nat.card_fin]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cardI (n) : (Fintype.card (I n) : ℝ) = 2 ^ (4*n) := by
  rw [← rpow_bits, bitsI, ← Real.rpow_natCast]
  norm_cast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma target : IsTarget layout Y 10 := by
  have z := (IsTarget.wire (put 0) (put 2) (Fin 2)).prod
    (IsTarget.wire (put 1) (put 3) (Fin 2))
  obtain ⟨-,-,-,-,d,d'⟩ := distdata
  rw [d,d',bit, mul_one, show (5+5:ℝ) = 10 by norm_num] at z
  change IsTarget (((Layout.wire ..).prod (Layout.wire ..)).map put) _ _
  simpa only [Layout.wire,Layout.map_prod,Layout.map_atom] using z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma YnQ (i : I n) : (Yn n i : ℚ) = (diagonal.power n).val i := by
  change _ = tpow (tmul (wire _ ℚ) (wire _ ℚ)) n i
  simp [Yn,tpow,tpi_apply,tmul_apply,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma YnC (i : I n) : (Yn n i : ℂ) = tpow Y n i := by
  simp [Yn,Y,tpow,tpi_apply,tmul_apply,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma width (n) : Width (layout.pow n).supp 7 := by
  obtain ⟨a,b,c,d,-⟩ := distdata
  have h := width_quad (put 0) (put 1) (put 2) (put 3)
  rw [dist_comm (put 3),dist_comm (put 1),a,b,c,d] at h
  norm_num at h
  apply h.subset
  refine (layout.supp_pow n).trans ?_
  rw [layout, Layout.supp_map]
  rintro _ ⟨i,-,rfl⟩
  fin_cases i <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def GoodSpace (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ∀ t ∈ V, TP (layout.pow n) t (9*n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def gap (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ¬ ∃ z d : I n → ℤ, (fun i => (z i : ℂ)) ∈ V ∧
      ∀ i, |(Yn n i : ℝ) - z i / (↑((2:ℤ)^(22*n)) : ℝ) - ↑((2:ℤ)^(400*n)) * d i| ≤
        (Fintype.card (I n) : ℝ)^2 / 2^(13*n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma far [RobustPrice] : ∀ᶠ n in atTop, ∀ V, GoodSpace n V → gap n V := by
  filter_upwards [RobustPrice.obstruction target (u := 22) (v := 400) (g := 1) (h := 18)
    (by norm_num) (by norm_num) (by norm_num)] with n h
  rintro V good ⟨z,d,mem,close⟩
  apply h
  refine ⟨(fun i => z i / (2:ℂ)^(22*n)), (fun i => (2:ℂ)^(400*n) * d i),
    ?_, ?_, fun i => ⟨_,rfl⟩, fun i => ⟨_,rfl⟩, ?_⟩
  · rw [show (10-1:ℝ)=9 by norm_num]
    apply good
    simp only [div_eq_inv_mul]
    exact V.smul_mem _ mem
  · exact (tp_format (width n) _).mono (by rw [bitsI]; linarith)
  · refine le_trans (Finset.sum_le_sum (g := fun _ =>
      (Fintype.card (I n) : ℝ)^2 / 2^(13*n)) fun i _ => ?_) ?_
    · have t := close i
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at t
      push_cast at t
      rwa [← YnC]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardI, ← mul_div_assoc,
        ← pow_mul, ← pow_add, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
        show 4*n + 4*n*2 + n = 13*n by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma needle [Arith.TransferLaws] (hn : 0 < n)
    (V : Submodule ℂ (I n → ℂ)) (h : gap n V) :
    ∃ f : I n → ℚ, (∀ i, ShortEntry (413*n) (f i)) ∧
      ∑ i, f i * (diagonal.power n).val i ≠ 0 ∧
      ∀ w : I n → ℚ, (∀ i, ShortEntry (4*n) (w i)) → (fun i => (w i : ℂ)) ∈ V →
        ∑ i, f i * w i = 0 := by
  obtain ⟨f,b,ne,ann⟩ := Dual.mesh_separate V (Yn n) (2^(22*n)) (2^(400*n))
    (by positivity) (by positivity) (2^(13*n)) (2^(4*n)) (by positivity)
    (by rw [cardI, ← pow_add, ← pow_add]; push_cast
        exact pow_lt_pow_right₀ (by norm_num) (by omega)) h
  refine ⟨(fun i => f i),fun i => ShortEntry.int _ ((b i).trans ?_),?_,fun w t m => ?_⟩
  · push_cast
    rw [← pow_add, ← Real.rpow_natCast]
    push_cast
    exact le_of_eq (by ring_nf)
  · rw [← show (fun i => (Yn n i : ℚ)) = (diagonal.power n).val from funext YnQ]
    unfold dotProduct at ne
    beta_reduce
    exact_mod_cast ne
  · have p := ann (fun i => (w i : qbar))
      (fun i => (t i inferInstance).1.map ((Rat.castHom qbar).toIntAlgHom))
      (fun σ i => by
        rw [map_ratCast, ← Real.rpow_natCast]
        push_cast
        exact (t i inferInstance).2 (Rat.castHom ℂ))
      (fun σ => by simpa only [Function.comp_def,map_ratCast] using m)
    apply (Rat.castHom qbar).injective
    simpa [dotProduct] using p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma nonTree [Arith.TransferLaws] [RobustPrice] :
    ∃ p : Price ℚ S, NonTree p.d := by
  let _dw := @Obj.monoidZeroData
  by_contra! h
  obtain ⟨D,-,sub,bought⟩ := (buy h).mask live receives 413 (by norm_num) (1/8) (by norm_num)
  obtain ⟨n,hn,gaps,tk⟩ := ((eventually_gt_atTop 0).and (far.and bought)).exists
  rw [one_mul, zero_add] at tk
  obtain ⟨W,card,mem,test⟩ := tk (I n) (diagonal.power n).lay (diagonal.power n).val
    (diagonal.power_obj n)
  have hm (w) (hw : w ∈ W) :
      (∀ i, ShortEntry (4*n) (w i)) ∧ TP (layout.pow n) (fun i => (w i : ℂ)) (8*n) := by
    obtain ⟨t,p⟩ := safe_word (words_mono sub (mem w hw)) _ rfl
    rw [zero_mul, sub_zero] at t
    change TP ((Layout.pi (fun _ => diagonal.lay)).map _) _ _ at p
    rw [Layout.map_pi] at p
    exact ⟨t,p⟩
  let G (w : W) (i : I n) := (w.val i : ℂ)
  let V := Submodule.span ℂ (Set.range G)
  have good : GoodSpace n V := by
    intro z m
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
    rw [Finset.sum_fn]
    apply (TP.sum (width n) (fun w : W => (hm _ w.2).2.smul (c w))).mono
    have b : bits W ≤ 1/8*n := by
      cases isEmpty_or_nonempty (↥W)
      · rw [bits_subsingleton]; positivity
      · rwa [bits_le_iff, Fintype.card_coe]
    linarith
  obtain ⟨f,t,ne,ann⟩ := needle hn V (gaps _ good)
  exact ne (test f t fun w m => ann w (hm _ m).1
    (Submodule.subset_span (Set.mem_range_self (⟨w,m⟩ : W))))
end Square
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma plane [Arith.TransferLaws] [RobustPrice] [PriceGeometry] (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree
  have : Cube.Geodesic.Geometry ℚ := ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_estimates [Arith.TransferLaws] [RobustPrice] [PriceGeometry] :
    Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end Source245
end Port322
namespace Port322
section Source482
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jump (a : ℕ) := (a + 1) * a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Projection : Prop :=
  ∀ (s : ℕ) [NeZero s] (σ : Type) [Fintype σ] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP σ s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ g : MvPolynomial σ K, g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z : σ → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BadBound : Prop :=
  ∀ (s : ℕ) [NeZero s] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP Unit s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ S : Finset K, S.card ≤ (8 * A) ^ (2 ^ s) ∧
          ∀ z : Unit → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S
end OAI.NumberTheory.ABC.Zero
end
end Source482
section Source483
section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply RingHom.mem_range (f := frobenius (MvPolynomial σ K) p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => AddMonoidAlgebra.coeff q (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, D i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : (MvPolynomial σ K)) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn
end OAI.NumberTheory.ABC.Zero
end
end Source483
section Source484
section
namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff
variable {A M R : Type*} [AddCommMonoid M] [CommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    (fwdDiff h)^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, Polynomial.X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    ((fwdDiff h)^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : (fwdDiff h) (F f) = ∑ j ∈ S, (Polynomial.X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), ite_eq_left (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, Polynomial.X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (Polynomial.X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [ite_eq_left rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', ite_eq_right this.not_ge]
end OAI.NumberTheory.ABC.Zero
end
end Source484
section Source485
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial Port322.MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm, invDeriv_zero])
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f
section
variable [DecidableEq σ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    let _wa := W.ringData (p := p) (s := s) (R := A)
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  intro _wa
  funext j
  apply W.ext
  intro m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    let _wa := W.ringData (p := p) (s := s) (R := A)
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  intro _wa
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]
end
variable (p) [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  let A := WP σ s R
  let _wp := W.ringData (p := p) (s := s) (R := Polynomial A)
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h
variable [NeZero s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, constantCoeff_invDeriv, coeff_X_apply, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _
end OAI.NumberTheory.ABC.Zero
end
end
end Source485
section Source486
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}
section
variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ R)} {c : ι → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.det (h : ∀ i j, Deg w (c j) (M i j)) : Deg w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.det (h : ∀ i j, Low w (c j) (M i j)) : Low w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.det_col (hw : ∀ i, 0 ≤ w i) (j : ι) (h : ∀ i, Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k : ι, if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw
end
section
variable [Fact p.Prime] [CharP R p] [IsDomain R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.of_frobenius (hf : Low w (p * d) (f ^ p)) : Low w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h
end OAI.NumberTheory.ABC.Witt
end
end Source486
section Source487
namespace OAI.LinearAlgebra.Determinant
variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D : Derivation S R R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, ite_eq_left rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_eq_right (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, ite_eq_right (by rintro rfl; contradiction)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all
end OAI.LinearAlgebra.Determinant
end Source487

end Port322
