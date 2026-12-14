import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction
section

/-!
# Adjunction and projection formulas for limit states
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

variable {a a' : LimitState B X} {b b' : LimitState B Y}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem le_forward_iff (hf : B.QuasiAdditive f) (hb : b ≤ anchor B Y u) :
    b ≤ forward f u a ↔ Map f a b := by
  rw [le_forward hf, and_iff_left hb]

theorem back_le_iff (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) :
    back f l b ≤ a ↔ Map f a b := by
  rw [back_le hf, and_iff_right ha]

theorem back_forward_gc (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a)
    (hb : b ≤ anchor B Y u) :
    back f l b ≤ a ↔ b ≤ forward f u a := by
  rw [back_le_iff hf ha, le_forward_iff hf hb]

theorem back_forward_le (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (u : ℝ) :
    back f l (forward f u a) ≤ a :=
  (map_forward hf ..).back_le ha

theorem le_forward_back (hf : B.QuasiAdditive f) (hb : b ≤ anchor B Y u) (l : ℝ) :
    b ≤ forward f u (back f l b) :=
  (map_back hf ..).le_forward hb

theorem graphQuotient_via_forward (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    graphQuotient f a b = forward f u a ⊓ b := by
  rw [forward_def, ← graphQuotient_restrict hf, inf_eq_right.mpr hb]

theorem graphKernel_via_back (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    graphKernel f a b = back f l b ⊔ a := by
  rw [back_def, ← graphKernel_restrict hf, sup_eq_right.mpr ha]

theorem defect_via_forward (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    defect f a b = D b (forward f u a) := by
  rw [defect_via_graphQuotient hf, graphQuotient_via_forward hf a hb, D_inf_right_of_le le_rfl]

theorem defect_via_back (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    defect f a b = D (back f l b) a := by
  rw [defect_via_graphKernel hf, graphKernel_via_back hf ha, D_sup_left_of_le le_rfl]

theorem length_forward (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    length (forward f u a) = length (anchor B Y u) - defect f a (anchor B Y u) := by
  rw [forward_def, length_graphQuotient hf]

theorem length_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    length (back f l b) = length (anchor B X l) + defect f (anchor B X l) b := by
  rw [back_def, length_graphKernel hf]

theorem defect_from_forward (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (a : LimitState B X) {c : LimitState B Z} (hc : c ≤ anchor B Z u) :
    defect g (forward f u a) c = defect (fun i p => g i (f i p)) a c := by
  apply le_antisymm _ ((map_forward hf ..).defect_comp_le hg _)
  rw [forward_def]
  refine (defect_from_graphQuotient_le hf hg ..).trans ?_
  rw [(map_of_bounds hg le_rfl hc).vanishes, add_zero]

theorem defect_to_back (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} (hg : B.QuasiAdditive g)
    {c : LimitState B Z} (hc : anchor B Z l ≤ c) (b : LimitState B Y) :
    defect g c (back f l b) = defect (fun i p => f i (g i p)) c b := by
  apply le_antisymm _ ((map_back hf ..).defect_precomp_le g _)
  rw [back_def]
  refine (defect_to_graphKernel_le hf hg ..).trans ?_
  rw [(map_of_bounds hg hc le_rfl).vanishes, zero_add]

theorem forward_comp (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (u : ℝ) (a : LimitState B X) :
    forward (fun i p => g i (f i p)) u a = forward g u (forward f u a) := by
  apply eq_of_forall_le_iff
  intro c
  rw [le_forward (hg.comp hf), le_forward hg, map_from_forward hf]
  exact ⟨fun h => ⟨⟨h.1, map_of_bounds hg le_rfl h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem back_comp (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (l : ℝ) (c : LimitState B Z) :
    back (fun i p => g i (f i p)) l c = back f l (back g l c) := by
  apply eq_of_forall_ge_iff
  intro a
  rw [back_le (hg.comp hf), back_le hf, map_to_back hg]
  exact ⟨fun h => ⟨h.1, map_of_bounds hf h.1 le_rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem forward_id (u : ℝ) (a : LimitState B X) :
    forward (fun _ => id) u a = a ⊓ anchor B X u := by
  rw [forward_def, graphQuotient_id]

theorem back_id (l : ℝ) (a : LimitState B X) :
    back (fun _ => id) l a = a ⊔ anchor B X l := by
  rw [back_def, graphKernel_id, sup_comm]

theorem forward_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (u : ℝ) (a : LimitState B X) : forward f u a = forward g u a := by
  rw [forward_def, forward_def, graphQuotient_near hf h]

theorem forward_neg (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => -f i p) u a = forward f u a := by
  rw [forward_def, forward_def, graphQuotient_neg hf]

theorem forward_shift (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) (s : ℝ) :
    forward f (u+s) (shift a s) = shift (forward f u a) s := by
  rw [forward_def, forward_def, ← shift_anchor, graphQuotient_shift hf]

theorem forward_inf (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    forward f u (a ⊓ a') = forward f u a ⊓ forward f u a' := by
  rw [forward_def, forward_def, forward_def, ← graphQuotient_inf hf, inf_idem]

theorem back_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (l : ℝ) (b : LimitState B Y) : back f l b = back g l b := by
  rw [back_def, back_def, graphKernel_near hf h]

theorem back_neg (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    back (fun i p => -f i p) l b = back f l b := by
  rw [back_def, back_def, graphKernel_neg hf]

theorem back_shift (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) (s : ℝ) :
    back f (l+s) (shift b s) = shift (back f l b) s := by
  rw [back_def, back_def, ← shift_anchor, graphKernel_shift hf]

theorem back_sup (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    back f l (b ⊔ b') = back f l b ⊔ back f l b' := by
  rw [back_def, back_def, back_def, ← graphKernel_sup hf, sup_idem]

theorem forward_anchor (hf : B.QuasiAdditive f) (u : ℝ) :
    forward f u (anchor B X u) = anchor B Y u := by
  rw [forward_def, (map_anchor hf u).graphQuotient_eq]

theorem forward_of_thin (hf : B.Thin f) (u : ℝ) (a : LimitState B X) :
    forward f u a = anchor B Y u := by
  rw [forward_def, (map_thin hf ..).graphQuotient_eq]

theorem forward_cap (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward f u (a ⊓ anchor B X u) = forward f u a := by
  rw [forward_inf hf, forward_anchor hf, inf_eq_left.mpr (forward_le hf ..)]

theorem forward_restrict (hf : B.QuasiAdditive f) {u' : ℝ} (h : u ≤ u') (a : LimitState B X) :
    forward f u a = forward f u' a ⊓ anchor B Y u := by
  rw [forward_def, graphQuotient_via_forward hf a (anchor_mono h)]

theorem forward_pack (hf : B.QuasiAdditive f) {g : ∀ i, Z i → W i} (hg : B.QuasiAdditive g)
    (u : ℝ) (a : LimitState B X) (c : LimitState B Z) :
    forward (fun i => Prod.map (f i) (g i)) u (pack a c) =
      pack (forward f u a) (forward g u c) := by
  rw [forward_def, forward_def, forward_def, ← pack_anchor, graphQuotient_pack hf hg]

theorem back_anchor (hf : B.QuasiAdditive f) (l : ℝ) :
    back f l (anchor B Y l) = anchor B X l := by
  rw [back_def, (map_anchor hf l).graphKernel_eq]

theorem back_of_thin (hf : B.Thin f) (l : ℝ) (b : LimitState B Y) :
    back f l b = anchor B X l := by
  rw [back_def, (map_thin hf ..).graphKernel_eq]

theorem back_cap (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    back f l (b ⊔ anchor B Y l) = back f l b := by
  rw [back_sup hf, back_anchor hf, sup_eq_left.mpr (le_back hf ..)]

theorem back_restrict (hf : B.QuasiAdditive f) {l' : ℝ} (h : l' ≤ l) (b : LimitState B Y) :
    back f l b = back f l' b ⊔ anchor B X l := by
  rw [back_def, graphKernel_via_back hf (anchor_mono h) b]

theorem back_pack (hf : B.QuasiAdditive f) {g : ∀ i, Z i → W i} (hg : B.QuasiAdditive g)
    (l : ℝ) (b : LimitState B Y) (c : LimitState B W) :
    back (fun i => Prod.map (f i) (g i)) l (pack b c) =
      pack (back f l b) (back g l c) := by
  rw [back_def, back_def, back_def, ← pack_anchor, graphKernel_pack hf hg]

section Square

variable {g : ∀ i, Z i → W i} {p : ∀ i, X i → Z i} {q : ∀ i, Y i → W i}
variable {c : LimitState B Z} {d : LimitState B W}

theorem map_forward_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : B.QuasiAdditive q) (u : ℝ) :
    Map q (forward f u a) (forward g u c) := by
  rw [forward_def, forward_def]
  exact map_graphQuotient_square hf hg square hp (map_anchor hq u)

theorem map_back_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : B.QuasiAdditive p) (hq : Map q b d) (l : ℝ) :
    Map p (back f l b) (back g l d) := by
  rw [back_def, back_def]
  exact map_graphKernel_square hf hg square (map_anchor hp l) hq

end Square

/-! Projection formulae. -/

theorem forward_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    forward f u (graphKernel f a b) = forward f u a ⊔ b := by
  have ha := le_graphKernel hf a b
  have hu := forward_mono hf ha u
  symm
  apply eq_of_length_le (sup_le hu ((map_graphKernel hf a b).le_forward hb))
  have hd := D_forward hf u (graphKernel f a b) a
  rw [D_of_le hu, ← defect_via_graphKernel hf, defect_via_forward hf a hb] at hd
  rw [sup_comm, length_sup]
  linarith only [hd]

theorem back_graphQuotient (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    back f l (graphQuotient f a b) = back f l b ⊓ a := by
  have hb := graphQuotient_le hf a b
  have hl := back_mono hf hb l
  apply eq_of_length_le (le_inf hl ((map_graphQuotient hf a b).back_le ha))
  have hd := D_back hf l b (graphQuotient f a b)
  rw [D_of_le hl, ← defect_via_graphQuotient hf, defect_via_back hf ha b] at hd
  rw [length_inf]
  linarith only [hd]

theorem forward_back (hf : B.QuasiAdditive f) (l : ℝ) (hb : b ≤ anchor B Y u) :
    forward f u (back f l b) = forward f u (anchor B X l) ⊔ b := by
  rw [back_def, forward_graphKernel hf _ hb]

theorem back_forward (hf : B.QuasiAdditive f) (u : ℝ) (ha : anchor B X l ≤ a) :
    back f l (forward f u a) = back f l (anchor B Y u) ⊓ a := by
  rw [forward_def, back_graphQuotient hf ha]

theorem forward_projection (hf : B.QuasiAdditive f)
    (ha : anchor B X l ≤ a) (hb : b ≤ anchor B Y u) :
    forward f u (a ⊔ back f l b) = forward f u a ⊔ b := by
  rw [sup_comm a, ← graphKernel_via_back hf ha, forward_graphKernel hf a hb]

theorem back_projection (hf : B.QuasiAdditive f)
    (ha : anchor B X l ≤ a) (hb : b ≤ anchor B Y u) :
    back f l (b ⊓ forward f u a) = back f l b ⊓ a := by
  rw [inf_comm b, ← graphQuotient_via_forward hf _ hb, back_graphQuotient hf ha]

section Iso

variable {e : ∀ i, X i ≃ Y i}

theorem forward_equiv (he : B.QuasiAdditiveEquiv e) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => e i p) u a = relabel e a ⊓ anchor B Y u := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_forward he.quasi, le_inf_iff, le_relabel he]

theorem forward_eq_relabel (he : B.QuasiAdditiveEquiv e) (ha : a ≤ anchor B X u) :
    forward (fun i p => e i p) u a = relabel e a := by
  rw [forward_equiv he]
  exact inf_eq_left.mpr ((relabel_mono he ha).trans_eq (relabel_anchor he _))

theorem back_equiv (he : B.QuasiAdditiveEquiv e) (l : ℝ) (b : LimitState B Y) :
    back (fun i p => e i p) l b =
      relabel (fun i => (e i).symm) b ⊔ anchor B X l := by
  apply eq_of_forall_ge_iff
  intro a
  rw [back_le he.quasi, sup_le_iff, relabel_le he.symm, and_comm]; rfl

theorem back_eq_relabel (he : B.QuasiAdditiveEquiv e) (hb : anchor B Y l ≤ b) :
    back (fun i p => e i p) l b = relabel (fun i => (e i).symm) b := by
  rw [back_equiv he]
  exact sup_eq_left.mpr ((relabel_anchor he.symm l).symm.le.trans (relabel_mono he.symm hb))

end Iso

section Grade

variable {e : ∀ i, X i ≃ Y i × Z i}

theorem forward_proj (he : Tile e) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => (e i p).1) u a = gradeQuotient e a ⊓ anchor B Y u := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_forward (he.quasi_proj B), le_inf_iff, le_gradeQuotient he]

theorem forward_proj_of_le (he : Tile e) (ha : a ≤ anchor B X u) :
    forward (fun i p => (e i p).1) u a = gradeQuotient e a := by
  rw [forward_proj he]
  exact inf_eq_left.mpr ((gradeQuotient_mono he ha).trans_eq (gradeQuotient_anchor B he _))

theorem back_incl (he : Tile e) (l : ℝ) (a : LimitState B X) :
    back (fun i p => (e i).symm (0, p)) l a = gradeKernel e a ⊔ anchor B Z l := by
  apply eq_of_forall_ge_iff
  intro c
  rw [back_le (he.quasi_incl B), sup_le_iff, gradeKernel_le he, and_comm]

theorem back_incl_of_le (he : Tile e) (ha : anchor B X l ≤ a) :
    back (fun i p => (e i).symm (0, p)) l a = gradeKernel e a := by
  rw [back_incl he]
  exact sup_eq_left.mpr ((gradeKernel_anchor B he _).symm.le.trans (gradeKernel_mono he ha))

end Grade

section Product

variable {c : LimitState B (fun i => X i × Y i)}

theorem le_pack :
    c ≤ pack a b ↔ Map (fun _ x => (x, 0)) a c ∧ Map (fun _ y => (0, y)) b c :=
  map_id_iff'.symm.trans (map_from_pack .id)

theorem pack_le :
    pack a b ≤ c ↔ Map (fun _ => Prod.fst) c a ∧ Map (fun _ => Prod.snd) c b :=
  map_id_iff'.symm.trans map_to_pack

variable (Y) in
theorem forward_inl (ha : a ≤ anchor B X u) :
    forward (fun _ x => (x, 0)) u a = pack a (anchor B Y u) := by
  apply le_antisymm
  · exact le_pack.mpr
      ⟨map_forward .inl .., map_of_bounds .inr le_rfl (forward_le .inl ..)⟩
  · apply (map_inl ..).le_forward
    rw [← pack_anchor, pack_le_iff]
    exact ⟨ha, le_rfl⟩

variable (X) in
theorem forward_inr (hb : b ≤ anchor B Y u) :
    forward (fun _ y => (0, y)) u b = pack (anchor B X u) b := by
  apply le_antisymm
  · exact le_pack.mpr
      ⟨map_of_bounds .inl le_rfl (forward_le .inr ..), map_forward .inr ..⟩
  · apply (map_inr ..).le_forward
    rw [← pack_anchor, pack_le_iff]
    exact ⟨le_rfl, hb⟩

variable (Y) in
theorem back_fst (ha : anchor B X l ≤ a) :
    back (fun _ => Prod.fst) l a = pack a (anchor B Y l) := by
  apply le_antisymm
  · apply (map_fst ..).back_le
    rw [← pack_anchor, pack_le_iff]
    exact ⟨ha, le_rfl⟩
  · exact pack_le.mpr
      ⟨map_back .fst .., map_of_bounds .snd (le_back .fst ..) le_rfl⟩

variable (X) in
theorem back_snd (hb : anchor B Y l ≤ b) :
    back (fun _ => Prod.snd) l b = pack (anchor B X l) b := by
  apply le_antisymm
  · apply (map_snd ..).back_le
    rw [← pack_anchor, pack_le_iff]
    exact ⟨le_rfl, hb⟩
  · exact pack_le.mpr
      ⟨map_of_bounds .fst (le_back .snd ..) le_rfl, map_back .snd ..⟩

theorem forward_row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (u : ℝ) (a : LimitState B X) (b : LimitState B Y) :
    forward (fun i p => f i p.1 + g i p.2) u (pack a b) =
      forward f u a ⊓ forward g u b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_forward (hf.row hg), map_row_iff, le_inf_iff, le_forward hf, le_forward hg]
  tauto

theorem back_pair {f : ∀ i, Z i → X i} {g : ∀ i, Z i → Y i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (l : ℝ) (a : LimitState B X) (b : LimitState B Y) :
    back (fun i z => (f i z, g i z)) l (pack a b) =
      back f l a ⊔ back g l b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [back_le (hf.pair hg), map_to_pack, sup_le_iff, back_le hf, back_le hg]
  dsimp only
  tauto

end Product

end LimitState

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Blocks
section

/-!
Registers: block tests on matrix rows and columns.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable {ι : Type}

namespace Register

section

variable {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
variable {u : Ultrafilter ι} (n : ι → ℕ)

theorem q_restrict (g : Matrix β α (UltraGerm u ℂ)) (e : γ → α) {d : δ → β}
    (hd : Function.Injective d) :
    ∀ᶠ i in u, ∀ (x : ComplexDigits (n i) β) (y : ComplexDigits (n i) δ) (a : γ),
      (∀ b, x (d b) = y b) →
      (∀ b, b ∉ Set.range d → x b = 0 ∨ g b (e a) = 0) →
      q n g i x (e a) = q n (g.submatrix d e) i y a := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective u g

  have hz : ∀ᶠ i in u, ∀ b a, matrixGerm u g b a = 0 → g i b a = 0 :=
    eventually_all.mpr fun b => eventually_all.mpr fun a =>
      eventually_all.mpr fun h => Germ.coe_eq.mp h
  let := Fintype.ofFinite β
  let := Fintype.ofFinite δ
  rw [show (matrixGerm u g).submatrix d e = matrixGerm u (fun i => (g i).submatrix d e) from rfl]
  filter_upwards [hz, q_flicker u n g, q_flicker u n (fun i => (g i).submatrix d e)] with i h hi hj
  intro x y a hxy h0
  rw [hi, hj, ComplexDigits.round_apply, ComplexDigits.round_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  symm
  apply congrArg
  apply Fintype.sum_of_injective d hd
  · intro b hb
    rcases h0 b hb with h' | h'
    · simp [h']
    · simp [h b _ h']
  · intro b
    rw [hxy]

theorem q_block (g : Matrix β α (UltraGerm u ℂ)) (e : γ → α) {d : δ → β}
    (hd : Function.Injective d)
    {h : Matrix δ γ (UltraGerm u ℂ)}
    (diag : ∀ b a, g (d b) (e a) = h b a)
    (off : ∀ b a, b ∉ Set.range d → g b (e a) = 0) :
    ∀ᶠ i in u, ∀ (x : ComplexDigits (n i) β) (y : ComplexDigits (n i) δ) (a : γ),
      (∀ b, x (d b) = y b) →
      q n g i x (e a) = q n h i y a := by
  rw [← show g.submatrix d e = h from Matrix.ext diag]
  exact (q_restrict n g e hd).mono fun _ hi x y a hxy =>
    hi x y a hxy (fun b hb => .inr (off b a hb))

variable [StateSpace.Facts] {B : ScaledFamily ι} {n}

private theorem arrow_col (e : γ → α) {g : Matrix β α (UltraGerm B.U ℂ)}
    {x : Register B n γ} {y : Register B n β} :
    Map (fun i p a => q n g i p (e a)) y x ↔ Arrow (g.submatrix id e) x y :=
  map_near (.of_eventually ((q_restrict n g e Function.injective_id).mono
    fun _ hi p => funext fun a => hi p p a (fun _ => rfl)
      fun b hb => (hb ⟨b,rfl⟩).elim))

private theorem arrow_row {d : δ → β} (hd : Function.Injective d)
    {g : Matrix β α (UltraGerm B.U ℂ)}
    {f : ∀ i, ComplexDigits (n i) δ → ComplexDigits (n i) β}
    (on : ∀ i p b, f i p (d b) = p b)
    (off : ∀ i p b, b ∉ Set.range d → f i p b = 0)
    {x : Register B n α} {y : Register B n δ} :
    Map (fun i p => q n g i (f i p)) y x ↔ Arrow (g.submatrix d id) x y :=
  map_near (.of_eventually ((q_restrict n g id hd).mono
    fun i hi p => funext fun a => hi (f i p) p a (on i p)
      fun b hb => .inl (off i p b hb)))

end

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} {γ : Type} [Finite γ]

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {x : Register B n α} {y : Register B n γ}

theorem arrow_from_reindex {g : Matrix γ α' (UltraGerm B.U ℂ)} :
    Arrow g (reindex e x) y ↔
      Arrow (g.submatrix id e) x y :=
  (map_to_reindex e).trans (arrow_col e)

theorem arrow_to_reindex {g : Matrix α' γ (UltraGerm B.U ℂ)} :
    Arrow g y (reindex e x) ↔
      Arrow (g.submatrix e id) y x := by
  rw [Arrow, reindex, map_from_relabel (.addEquiv _)]
  apply arrow_row e.injective
  · simp
  · intro i p b hb
    exact (hb (e.surjective b)).elim

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {x₁ : Register B n α₁} {x₂ : Register B n α₂} {y : Register B n γ}

theorem arrow_from_pair {g : Matrix γ (α₁ ⊕ α₂) (UltraGerm B.U ℂ)} :
    Arrow g (pair x₁ x₂) y ↔
      Arrow (g.submatrix id Sum.inl) x₁ y ∧ Arrow (g.submatrix id Sum.inr) x₂ y :=
  map_to_pair.trans (and_congr (arrow_col _) (arrow_col _))

theorem arrow_to_pair_aux {g : Matrix (α₁ ⊕ α₂) γ (UltraGerm B.U ℂ)} (hg : B.QuasiAdditive (q n g)) :
    Arrow g y (pair x₁ x₂) ↔
      Arrow (g.submatrix Sum.inl id) y x₁ ∧ Arrow (g.submatrix Sum.inr id) y x₂ := by
  rw [Arrow, pair, map_from_relabel (.addEquiv _),
    map_from_pack (hg.comp (Scale.QuasiAdditiveEquiv.addEquiv _).quasi)]
  apply and_congr
  · apply arrow_row Sum.inl_injective (fun _ _ _ => rfl)
    rintro i p (b|b) hb
    · exact (hb ⟨b,rfl⟩).elim
    rfl
  · apply arrow_row Sum.inr_injective (fun _ _ _ => rfl)
    rintro i p (b|b) hb
    · rfl
    exact (hb ⟨b,rfl⟩).elim

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {x : ∀ j, Register B n (α j)} {y : Register B n γ}

theorem arrow_from_deck {g : Matrix γ (Sigma α) (UltraGerm B.U ℂ)} :
    Arrow g (deck x) y ↔
      ∀ j, Arrow (g.submatrix id (Sigma.mk j)) (x j) y :=
  map_to_deck.trans (forall_congr' (fun _ => arrow_col _))

theorem arrow_to_deck_aux {g : Matrix (Sigma α) γ (UltraGerm B.U ℂ)} (hg : B.QuasiAdditive (q n g)) :
    Arrow g y (deck x) ↔
      ∀ j, Arrow (g.submatrix (Sigma.mk j) id) y (x j) := by
  classical
  rw [Arrow, deck, map_from_relabel (.addEquiv _),
    map_from_packPi (hg.comp (Scale.QuasiAdditiveEquiv.addEquiv _).quasi)]
  apply forall_congr'
  intro j
  apply arrow_row (by intro b c h; simpa using h)
  · simp
  · rintro i p ⟨k,b⟩ hb
    have h : k ≠ j := by
      rintro rfl
      exact hb ⟨b,rfl⟩
    simp [h]

end

section

variable {J : Type} [Finite J]
variable {x : J → Register B n Unit} {y : Register B n γ}

theorem arrow_from_lineup {g : Matrix γ J (UltraGerm B.U ℂ)} :
    Arrow g (lineup x) y ↔
      ∀ j, Arrow (g.submatrix id (fun _ : Unit => j)) (x j) y :=
  map_to_lineup.trans (forall_congr' (fun _ => arrow_col _))

theorem arrow_to_lineup_aux {g : Matrix J γ (UltraGerm B.U ℂ)} (hg : B.QuasiAdditive (q n g)) :
    Arrow g y (lineup x) ↔
      ∀ j, Arrow (g.submatrix (fun _ : Unit => j) id) y (x j) := by
  classical
  rw [Arrow, lineup, map_from_relabel (.addEquiv _),
    map_from_packPi (hg.comp (Scale.QuasiAdditiveEquiv.addEquiv _).quasi)]
  apply forall_congr'
  intro j
  apply arrow_row (fun _ _ _ => rfl)
  · simp
  · intro i p b hb
    have h : b ≠ j := fun h => hb ⟨(), h.symm⟩
    simp [h]

end

private theorem map_square {X Y X' Y' : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Y' i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, Alphabet (X' i)] [∀ i, Alphabet (Y' i)]
    {f : ∀ i, Y i → X i} {F : ∀ i, Y' i → X' i}
    {e : ∀ i, X i ≃+ X' i} {d : ∀ i, Y i ≃+ Y' i}
    (h : ∀ᶠ i in B.U, ∀ p, e i (f i p) = F i (d i p))
    {x : LimitState B X} {y : LimitState B Y} :
    Map F (relabel (fun i => (d i).toEquiv) y) (relabel (fun i => (e i).toEquiv) x) ↔
      Map f y x := by
  rw [map_from_relabel (.addEquiv _), map_to_relabel (.addEquiv _)]
  exact map_near (.of_eventually (h.mono fun i hi p => by
    simpa using congrArg (e i).symm (hi p).symm))

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

omit [StateSpace.Facts] in
theorem q_reindex {u : Ultrafilter ι} (n : ι → ℕ)
    (g : Matrix β α (UltraGerm u ℂ)) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.reindex _ e) (q n g i p) =
        q n (Matrix.reindex d e g) i ((ComplexDigits.reindex _ d) p) := by
  filter_upwards [q_block n (Matrix.reindex d e g) e d.injective (h := g)
    (by simp) (by simp)] with i hi
  intro p
  ext1 a
  obtain ⟨a,rfl⟩ := e.surjective a
  rw [hi _ p a (by simp)]
  simp

theorem arrow_reindex
    (g : Matrix β α (UltraGerm B.U ℂ))
    {x : Register B n α}
    {y : Register B n β} :
    Arrow (Matrix.reindex d e g) (reindex e x) (reindex d y) ↔
      Arrow g x y :=
  map_square (q_reindex e d n g)

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

omit [StateSpace.Facts] in
theorem q_pair {u : Ultrafilter ι} (n : ι → ℕ)
    (g₁ : Matrix β₁ α₁ (UltraGerm u ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm u ℂ)) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.binary _ α₁ α₂).symm (Prod.map (q n g₁ i) (q n g₂ i) p) =
        q n (Matrix.fromBlocks g₁ 0 0 g₂) i ((ComplexDigits.binary _ β₁ β₂).symm p) := by
  filter_upwards [q_block n (Matrix.fromBlocks g₁ 0 0 g₂) Sum.inl Sum.inl_injective
    (h := g₁) (fun _ _ => rfl) (by rintro (_ | _) <;> simp),
    q_block n (Matrix.fromBlocks g₁ 0 0 g₂) Sum.inr Sum.inr_injective
    (h := g₂) (fun _ _ => rfl) (by rintro (_ | _) <;> simp)] with i h₁ h₂
  intro p
  funext a
  symm
  rcases a with a | a
  · exact h₁ _ p.1 a fun _ => rfl
  · exact h₂ _ p.2 a fun _ => rfl

theorem arrow_pair
    (g₁ : Matrix β₁ α₁ (UltraGerm B.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm B.U ℂ))
    {x₁ : Register B n α₁} {x₂ : Register B n α₂}
    {y₁ : Register B n β₁} {y₂ : Register B n β₂} :
    Arrow (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) (pair y₁ y₂) ↔
      Arrow g₁ x₁ y₁ ∧ Arrow g₂ x₂ y₂ :=
  (map_square (q_pair n g₁ g₂)).trans map_prod_iff

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

omit [StateSpace.Facts] in
theorem q_deck [DecidableEq J] {u : Ultrafilter ι} (n : ι → ℕ)
    (g : ∀ j, Matrix (β j) (α j) (UltraGerm u ℂ)) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.sigma _ α).symm (fun j => q n (g j) i (p j)) =
        q n (Matrix.blockDiagonal' g) i ((ComplexDigits.sigma _ β).symm p) := by
  have hd (j : J) : Function.Injective (@Sigma.mk J β j) := by intro b c h; simpa using h
  have hh (j : J) := q_block n (Matrix.blockDiagonal' g) (Sigma.mk j) (hd j)
    (h := g j) (by simp) (by
      rintro ⟨k,b⟩ a h
      apply Matrix.blockDiagonal'_apply_ne
      rintro rfl
      exact h ⟨b,rfl⟩)
  filter_upwards [eventually_all.mpr hh] with i hi
  intro p
  funext a
  exact (hi a.1 _ (p a.1) a.2 fun _ => rfl).symm

theorem arrow_deck [DecidableEq J]
    (g : ∀ j, Matrix (β j) (α j) (UltraGerm B.U ℂ))
    {x : ∀ j, Register B n (α j)}
    {y : ∀ j, Register B n (β j)} :
    Arrow (Matrix.blockDiagonal' g) (deck x) (deck y) ↔
      ∀ j, Arrow (g j) (x j) (y j) :=
  (map_square (q_deck n g)).trans map_piMap_iff

end

section

variable {J : Type} [Finite J]

omit [StateSpace.Facts] in
theorem q_lineup [DecidableEq J] {u : Ultrafilter ι} (n : ι → ℕ)
    (g : J → UltraGerm u ℂ) :
    ∀ᶠ i in u, ∀ p,
      (ComplexDigits.singles _ J).symm (fun j => q n (g j • (1 : Matrix Unit Unit (UltraGerm u ℂ))) i (p j)) =
        q n (Matrix.diagonal g) i ((ComplexDigits.singles _ J).symm p) := by
  have hd (j : J) : Function.Injective (fun _ : Unit => j) := fun _ _ _ => rfl
  have hh (j : J) := q_block n (Matrix.diagonal g) (fun _ : Unit => j) (hd j)
    (h := (g j • (1 : Matrix Unit Unit (UltraGerm u ℂ)))) (by simp)
    (fun b _ h => Matrix.diagonal_apply_ne _ (fun h' => h ⟨(),h'.symm⟩))
  filter_upwards [eventually_all.mpr hh] with i hi
  intro p
  funext a
  exact (hi a _ (p a) () fun _ => rfl).symm

theorem arrow_lineup [DecidableEq J]
    (g : J → UltraGerm B.U ℂ)
    {x : J → Register B n Unit}
    {y : J → Register B n Unit} :
    Arrow (Matrix.diagonal g) (lineup x) (lineup y) ↔
      ∀ j, Arrow (g j • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) (x j) (y j) :=
  (map_square (q_lineup n g)).trans map_piMap_iff

end

section
variable {R : Type*} [NonAssocSemiring R]

omit [StateSpace.Facts] in
theorem scalar_reindex {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (z : R) :
    z • (1 : Matrix β β R) = Matrix.reindex e e (z • (1 : Matrix α α R)) := by
  ext; simp [Matrix.one_apply]

omit [StateSpace.Facts] in
theorem scalar_pair {α β : Type} [DecidableEq α] [DecidableEq β] [DecidableEq (α ⊕ β)]
    (z : R) :
    z • (1 : Matrix (α ⊕ β) (α ⊕ β) R) =
      Matrix.fromBlocks (z • 1) 0 0 (z • 1) := by
  ext (_|_) (_|_) <;> simp [Matrix.one_apply]

omit [StateSpace.Facts] in
theorem scalar_deck {J : Type} {α : J → Type}
    [DecidableEq J] [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : R) :
    z • (1 : Matrix (Sigma α) (Sigma α) R) =
      Matrix.blockDiagonal' (fun _ => z • 1) := by
  ext ⟨j,a⟩ ⟨k,b⟩
  by_cases h : j = k
  · subst k; simp [Matrix.one_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [h]
end

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem arrow_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm B.U ℂ) {x y : Register B n α} :
    Arrow (z • (1 : Matrix α' α' (UltraGerm B.U ℂ))) (reindex e x) (reindex e y) ↔
      Arrow (z • (1 : Matrix α α (UltraGerm B.U ℂ))) x y := by
  rw [scalar_reindex e, arrow_reindex]

theorem maxwell_reindex {M : DigitScale ι} {x : Register M.toScaledFamily n α} :
    Maxwell M (reindex e x) ↔ Maxwell M x := by
  classical
  simp only [maxwell_iff, arrow_reindex_scalar]

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem arrow_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm B.U ℂ) {x₁ y₁ : Register B n α₁} {x₂ y₂ : Register B n α₂} :
    Arrow (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm B.U ℂ))) (pair x₁ x₂) (pair y₁ y₂) ↔
      Arrow (z • (1 : Matrix α₁ α₁ (UltraGerm B.U ℂ))) x₁ y₁ ∧ Arrow (z • (1 : Matrix α₂ α₂ (UltraGerm B.U ℂ))) x₂ y₂ := by
  rw [scalar_pair, arrow_pair]

theorem maxwell_pair {M : DigitScale ι} {x₁ : Register M.toScaledFamily n α₁} {x₂ : Register M.toScaledFamily n α₂} :
    Maxwell M (pair x₁ x₂) ↔ Maxwell M x₁ ∧ Maxwell M x₂ := by
  classical
  simp only [maxwell_iff, arrow_pair_scalar, forall_and]

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem arrow_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm B.U ℂ) {x y : ∀ j, Register B n (α j)} :
    Arrow (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm B.U ℂ))) (deck x) (deck y) ↔
      ∀ j, Arrow (z • (1 : Matrix (α j) (α j) (UltraGerm B.U ℂ))) (x j) (y j) := by
  classical
  rw [scalar_deck, arrow_deck]

theorem maxwell_deck {M : DigitScale ι} {x : ∀ j, Register M.toScaledFamily n (α j)} :
    Maxwell M (deck x) ↔ ∀ j, Maxwell M (x j) := by
  classical
  simp only [maxwell_iff, arrow_deck_scalar]
  exact ⟨fun h j z hz => h z hz j, fun h z hz j => h j z hz⟩

end

section

variable {J : Type} [Finite J]

theorem arrow_lineup_scalar
     [DecidableEq J]
    (z : UltraGerm B.U ℂ) {x y : J → Register B n Unit} :
    Arrow (z • (1 : Matrix J J (UltraGerm B.U ℂ))) (lineup x) (lineup y) ↔
      ∀ j, Arrow (z • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) (x j) (y j) := by
  rw [Matrix.smul_one_eq_diagonal, arrow_lineup]

theorem maxwell_lineup {M : DigitScale ι} {x : J → Register M.toScaledFamily n Unit} :
    Maxwell M (lineup x) ↔ ∀ j, Maxwell M (x j) := by
  classical
  simp only [maxwell_iff, arrow_lineup_scalar]
  exact ⟨fun h j z hz => h z hz j, fun h z hz j => h j z hz⟩

end

theorem reindex_shuffle_pair {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (x : Register B n α) (y : Register B n β) (z : Register B n γ) (w : Register B n δ) :
    reindex (Equiv.sumSumSumComm ..) (pair (pair x y) (pair z w)) =
      pair (pair x z) (pair y w) := by
  apply eq_by_maps
  intro c
  simp only [map_to_reindex, map_to_pair]
  exact and_and_and_comm

end Register
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.ProductMaps
section

/-!
Register products and label operations commute whenever the label maps split componentwise.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts]

namespace Register

variable {ι : Type} {B : ScaledFamily ι} {n m : ι → ℕ}

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')
variable {f : ∀ i, ComplexDigits (n i) α → ComplexDigits (m i) β}
variable {g : ∀ i, ComplexDigits (n i) α' → ComplexDigits (m i) β'}
variable (h : B.QuasiAdditive f)
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.reindex _ d) (f i p) =
    g i ((ComplexDigits.reindex _ e) p))

include h sq

theorem forward_on_reindex (t : ℝ)
    (x : Register B n α) :
    forward g t (reindex e x) = reindex d (forward f t x) := by
  unfold reindex
  rw [forward_relabel_square h (.addEquiv _) (.addEquiv _) (.of_eventually sq)]

theorem back_on_reindex (t : ℝ)
    (x : Register B m β) :
    back g t (reindex d x) = reindex e (back f t x) := by
  unfold reindex
  rw [back_relabel_square h (.addEquiv _) (.addEquiv _) (.of_eventually sq)]

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]
variable {f₁ : ∀ i, ComplexDigits (n i) α₁ → ComplexDigits (m i) β₁} {f₂ : ∀ i, ComplexDigits (n i) α₂ → ComplexDigits (m i) β₂}
variable {g : ∀ i, ComplexDigits (n i) (α₁ ⊕ α₂) → ComplexDigits (m i) (β₁ ⊕ β₂)}
variable (h₁ : B.QuasiAdditive f₁) (h₂ : B.QuasiAdditive f₂)
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.binary _ β₁ β₂).symm (Prod.map (f₁ i) (f₂ i) p) =
    g i ((ComplexDigits.binary _ α₁ α₂).symm p))

include h₁ h₂ sq

theorem forward_on_pair (t : ℝ)
    (x₁ : Register B n α₁) (x₂ : Register B n α₂) :
    forward g t (pair x₁ x₂) = pair (forward f₁ t x₁) (forward f₂ t x₂) := by
  unfold pair
  rw [forward_relabel_square (h₁.prod h₂) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_pack h₁ h₂]

theorem back_on_pair (t : ℝ)
    (x₁ : Register B m β₁) (x₂ : Register B m β₂) :
    back g t (pair x₁ x₂) = pair (back f₁ t x₁) (back f₂ t x₂) := by
  unfold pair
  rw [back_relabel_square (h₁.prod h₂) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_pack h₁ h₂]

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]
variable {f : ∀ j, ∀ i, ComplexDigits (n i) (α j) → ComplexDigits (m i) (β j)}
variable {g : ∀ i, ComplexDigits (n i) (Sigma α) → ComplexDigits (m i) (Sigma β)}
variable (h : ∀ j, B.QuasiAdditive (f j))
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.sigma _ β).symm (fun j => f j i (p j)) =
    g i ((ComplexDigits.sigma _ α).symm p))

include h sq

theorem forward_on_deck (t : ℝ)
    (x : ∀ j, Register B n (α j)) :
    forward g t (deck x) = deck (fun j => forward (f j) t (x j)) := by
  unfold deck
  rw [forward_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_packPi h]

theorem back_on_deck (t : ℝ)
    (x : ∀ j, Register B m (β j)) :
    back g t (deck x) = deck (fun j => back (f j) t (x j)) := by
  unfold deck
  rw [back_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_packPi h]

end

section
variable {J : Type} [Finite J]

variable {f : J → ∀ i, ComplexDigits (n i) Unit → ComplexDigits (m i) Unit}
variable {g : ∀ i, ComplexDigits (n i) J → ComplexDigits (m i) J}
variable (h : ∀ j, B.QuasiAdditive (f j))
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.singles _ J).symm (fun j => f j i (p j)) =
    g i ((ComplexDigits.singles _ J).symm p))

include h sq

theorem forward_on_lineup (t : ℝ)
    (x : J → Register B n Unit) :
    forward g t (lineup x) = lineup (fun j => forward (f j) t (x j)) := by
  unfold lineup
  rw [forward_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_packPi h]

theorem back_on_lineup (t : ℝ)
    (x : J → Register B m Unit) :
    back g t (lineup x) = lineup (fun j => back (f j) t (x j)) := by
  unfold lineup
  rw [back_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_packPi h]

end
end Register
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
section

/-!
Digit operations on products: pushes, pulls, steps and turns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts] [DigitScale.Facts] {ι : Type} {M : DigitScale ι}

namespace Register

variable {n : ι → ℕ}

/-! ## Arrow component criteria -/

theorem arrow_to_pair {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
    {γ : Type} [Finite γ] {g : Matrix (α₁ ⊕ α₂) γ (UltraGerm M.U ℂ)}
    {x₁ : Register M.toScaledFamily n α₁} {x₂ : Register M.toScaledFamily n α₂} {y : Register M.toScaledFamily n γ} :
    Arrow g y (pair x₁ x₂) ↔
      Arrow (g.submatrix Sum.inl id) y x₁ ∧ Arrow (g.submatrix Sum.inr id) y x₂ :=
  arrow_to_pair_aux (M.quasi_q n g)

theorem arrow_to_deck {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
    {γ : Type} [Finite γ] {g : Matrix (Sigma α) γ (UltraGerm M.U ℂ)}
    {x : ∀ j, Register M.toScaledFamily n (α j)} {y : Register M.toScaledFamily n γ} :
    Arrow g y (deck x) ↔
      ∀ j, Arrow (g.submatrix (Sigma.mk j) id) y (x j) :=
  arrow_to_deck_aux (M.quasi_q n g)

theorem arrow_to_lineup {J : Type} [Finite J]
    {γ : Type} [Finite γ] {g : Matrix J γ (UltraGerm M.U ℂ)}
    {x : J → Register M.toScaledFamily n Unit} {y : Register M.toScaledFamily n γ} :
    Arrow g y (lineup x) ↔
      ∀ j, Arrow (g.submatrix (fun _ : Unit => j) id) y (x j) :=
  arrow_to_lineup_aux (M.quasi_q n g)

theorem arrow_lineup_lineup {I J : Type} [Finite I] [Finite J]
    {g : Matrix I J (UltraGerm M.U ℂ)}
    {x : J → Register M.toScaledFamily n Unit} {y : I → Register M.toScaledFamily n Unit} :
    Arrow g (lineup x) (lineup y) ↔
      ∀ i j, Arrow (g i j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j) (y i) := by
  rw [arrow_to_lineup]
  apply forall_congr'
  intro i
  rw [arrow_from_lineup]
  apply forall_congr'
  intro j
  apply iff_of_eq
  congr 1
  ext
  simp

/-! ## Block maps -/

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

theorem push_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (x : Register M.toScaledFamily n α) :
    push (Matrix.reindex d e g) (reindex e x) =
      reindex d (push g x) :=
  back_on_reindex d e (M.quasi_q n g)
    (q_reindex e d n g) 0 x

theorem pull_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (y : Register M.toScaledFamily n β) :
    pull (Matrix.reindex d e g) (reindex d y) =
      reindex e (pull g y) :=
  forward_on_reindex d e (M.quasi_q n g)
    (q_reindex e d n g) 1 y

theorem push_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm M.U ℂ) (x : Register M.toScaledFamily n α) :
    push (z • (1 : Matrix α' α' (UltraGerm M.U ℂ))) (reindex e x) =
      reindex e (push (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x) := by
  rw [scalar_reindex e, push_reindex]

theorem pull_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm M.U ℂ) (x : Register M.toScaledFamily n α) :
    pull (z • (1 : Matrix α' α' (UltraGerm M.U ℂ))) (reindex e x) =
      reindex e (pull (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x) := by
  rw [scalar_reindex e, pull_reindex]

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

theorem push_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    push (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) =
      pair (push g₁ x₁) (push g₂ x₂) :=
  back_on_pair (M.quasi_q n g₁) (M.quasi_q n g₂)
    (q_pair n g₁ g₂) 0 x₁ x₂

theorem pull_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (y₁ : Register M.toScaledFamily n β₁) (y₂ : Register M.toScaledFamily n β₂) :
    pull (Matrix.fromBlocks g₁ 0 0 g₂) (pair y₁ y₂) =
      pair (pull g₁ y₁) (pull g₂ y₂) :=
  forward_on_pair (M.quasi_q n g₁) (M.quasi_q n g₂)
    (q_pair n g₁ g₂) 1 y₁ y₂

theorem push_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm M.U ℂ) (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    push (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm M.U ℂ))) (pair x₁ x₂) =
      pair (push (z • (1 : Matrix α₁ α₁ (UltraGerm M.U ℂ))) x₁) (push (z • (1 : Matrix α₂ α₂ (UltraGerm M.U ℂ))) x₂) := by
  rw [scalar_pair, push_pair]

theorem pull_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm M.U ℂ) (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    pull (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm M.U ℂ))) (pair x₁ x₂) =
      pair (pull (z • (1 : Matrix α₁ α₁ (UltraGerm M.U ℂ))) x₁) (pull (z • (1 : Matrix α₂ α₂ (UltraGerm M.U ℂ))) x₂) := by
  rw [scalar_pair, pull_pair]

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

theorem push_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (x : ∀ j, Register M.toScaledFamily n (α j)) :
    push (Matrix.blockDiagonal' g) (deck x) =
      deck (fun j => push (g j) (x j)) :=
  back_on_deck (fun j => M.quasi_q n (g j))
    (q_deck n g) 0 x

theorem pull_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (y : ∀ j, Register M.toScaledFamily n (β j)) :
    pull (Matrix.blockDiagonal' g) (deck y) =
      deck (fun j => pull (g j) (y j)) :=
  forward_on_deck (fun j => M.quasi_q n (g j))
    (q_deck n g) 1 y

theorem push_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm M.U ℂ) (x : ∀ j, Register M.toScaledFamily n (α j)) :
    push (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm M.U ℂ))) (deck x) =
      deck (fun j => push (z • (1 : Matrix (α j) (α j) (UltraGerm M.U ℂ))) (x j)) := by
  classical
  rw [scalar_deck, push_deck]

theorem pull_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm M.U ℂ) (x : ∀ j, Register M.toScaledFamily n (α j)) :
    pull (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm M.U ℂ))) (deck x) =
      deck (fun j => pull (z • (1 : Matrix (α j) (α j) (UltraGerm M.U ℂ))) (x j)) := by
  classical
  rw [scalar_deck, pull_deck]

end

section

variable {J : Type} [Finite J]

theorem push_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (x : J → Register M.toScaledFamily n Unit) :
    push (Matrix.diagonal g) (lineup x) =
      lineup (fun j => push (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) :=
  back_on_lineup (fun j => M.quasi_q n (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))
    (q_lineup n g) 0 x

theorem pull_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (y : J → Register M.toScaledFamily n Unit) :
    pull (Matrix.diagonal g) (lineup y) =
      lineup (fun j => pull (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (y j)) :=
  forward_on_lineup (fun j => M.quasi_q n (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))
    (q_lineup n g) 1 y

theorem push_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → Register M.toScaledFamily n Unit) :
    push (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => push (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, push_lineup]

theorem pull_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → Register M.toScaledFamily n Unit) :
    pull (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => pull (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, pull_lineup]

end

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem push_reindex_arg (e : α ≃ β) (x : Register M.toScaledFamily n α)
    (g : Matrix γ β (UltraGerm M.U ℂ)) :
    push g (reindex e x) =
      push (g.submatrix id e) x := by
  have h := push_reindex e.symm (Equiv.refl γ) g (reindex e x)
  rw [reindex_symm_cancel, reindex_refl] at h
  exact h.symm

theorem push_reindex_target (e : α ≃ β) (x : Register M.toScaledFamily n γ)
    (g : Matrix α γ (UltraGerm M.U ℂ)) :
    reindex e (push g x) =
      push (g.submatrix e.symm id) x := by
  have h := push_reindex (Equiv.refl γ) e g x
  rw [reindex_refl] at h
  exact h.symm

end

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem pull_reindex_arg (e : α ≃ β) (x : Register M.toScaledFamily n α)
    (g : Matrix β γ (UltraGerm M.U ℂ)) :
    pull g (reindex e x) =
      pull (g.submatrix e id) x := by
  have h := pull_reindex (Equiv.refl γ) e.symm g (reindex e x)
  rw [reindex_symm_cancel, reindex_refl] at h
  exact h.symm

theorem pull_reindex_target (e : α ≃ β) (x : Register M.toScaledFamily n γ)
    (g : Matrix γ α (UltraGerm M.U ℂ)) :
    reindex e (pull g x) =
      pull (g.submatrix id e.symm) x := by
  have h := pull_reindex e (Equiv.refl γ) g x
  rw [reindex_refl] at h
  exact h.symm

end

/-! ## Step and strip -/

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem strip_reindex (s : α' → ι → ℕ) (b : ι → ℕ)
    (x : Register M.toScaledFamily n α) :
    strip s b (reindex e x) =
      reindex e (strip (s ∘ e) b x) := by
  apply forward_on_reindex e e
    (M.quasi_slice n (s ∘ e) b (α := α))
  refine .of_forall fun i p => ?_
  funext a
  simp [ComplexDigits.slice_apply]

theorem reindex_step (s : ι → ℕ) :
    reindex e (step M.toScaledFamily n α s) = step M.toScaledFamily n α' s := by
  symm
  rw [step, ← reindex_anchor e]
  apply forward_on_reindex e e
    (M.quasi_place s 0 n α)
  exact .of_forall fun i p => rfl

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem strip_pair (s : (α₁ ⊕ α₂) → ι → ℕ) (b : ι → ℕ)
    (x₁ : Register M.toScaledFamily n α₁) (x₂ : Register M.toScaledFamily n α₂) :
    strip s b (pair x₁ x₂) =
      pair (strip (s ∘ Sum.inl) b x₁) (strip (s ∘ Sum.inr) b x₂) := by
  apply forward_on_pair
    (M.quasi_slice n (s ∘ Sum.inl) b (α := α₁)) (M.quasi_slice n (s ∘ Sum.inr) b (α := α₂))
  refine .of_forall fun i p => ?_
  funext a; cases a <;> rfl

theorem pair_step (s : ι → ℕ) :
    pair (step M.toScaledFamily n α₁ s) (step M.toScaledFamily n α₂ s) = step M.toScaledFamily n (α₁ ⊕ α₂) s := by
  symm
  rw [step, ← pair_anchor (α₁ := α₁) (α₂ := α₂)]
  apply forward_on_pair
    (M.quasi_place s 0 n α₁) (M.quasi_place s 0 n α₂)
  exact .of_forall fun i p => by funext a; cases a <;> rfl

end

section

variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem strip_deck (s : (Sigma α) → ι → ℕ) (b : ι → ℕ)
    (x : ∀ j, Register M.toScaledFamily n (α j)) :
    strip s b (deck x) =
      deck (fun j => strip (s ∘ (Sigma.mk j)) b (x j)) := by
  apply forward_on_deck
    (fun j => M.quasi_slice n (s ∘ (Sigma.mk j)) b (α := (α j)))
  exact .of_forall fun i p => rfl

theorem deck_step (s : ι → ℕ) :
    deck (fun j => step M.toScaledFamily n (α j) s) = step M.toScaledFamily n (Sigma α) s := by
  symm
  rw [step, ← deck_anchor (α := α)]
  apply forward_on_deck
    (fun j => M.quasi_place s 0 n (α j))
  exact .of_forall fun i p => rfl

end

section

variable {J : Type} [Finite J]

theorem strip_lineup (s : J → ι → ℕ) (b : ι → ℕ)
    (x : J → Register M.toScaledFamily n Unit) :
    strip s b (lineup x) =
      lineup (fun j => strip (fun _ => s j) b (x j)) := by
  apply forward_on_lineup
    (fun j => M.quasi_slice n (fun _ => s j) b (α := Unit))
  exact .of_forall fun i p => rfl

theorem lineup_step (s : ι → ℕ) :
    lineup (fun _ => step M.toScaledFamily n Unit s) = step M.toScaledFamily n J s := by
  symm
  rw [step, ← lineup_anchor]
  apply forward_on_lineup
    (fun _ => M.quasi_place s 0 n Unit)
  exact .of_forall fun i p => rfl

end

end Register

/-! ## Plates -/

namespace FullRegister

open Register

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')

theorem reindex_marker :
    reindex e (marker M α) = marker M α' :=
  reindex_step e _

theorem turn_reindex (g : Matrix β α (UltraGerm M.U ℂ))
    (x : FullRegister M α) :
    turn (Matrix.reindex d e g) (reindex e x) =
      reindex d (turn g x) := by
  unfold turn
  rw [push_reindex, reindex_sup, reindex_step]

theorem turn_reindex_scalar
    [DecidableEq α] [DecidableEq α']
    (z : UltraGerm M.U ℂ) (x : FullRegister M α) :
    turn (z • (1 : Matrix α' α' (UltraGerm M.U ℂ))) (reindex e x) =
      reindex e (turn (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x) := by
  rw [scalar_reindex e, turn_reindex]

variable {x : FullRegister M α}

theorem boxed_reindex {r} :
    Boxed r (reindex e x) ↔ Boxed r x := by
  unfold Boxed
  rw [← reindex_step e (M.N+r), ← reindex_step e (M.N-r), reindex_le_reindex, reindex_le_reindex]

theorem tight_reindex : Tight (reindex e x) ↔ Tight x := by
  simp only [Tight, boxed_reindex]

theorem padded_reindex : Padded (reindex e x) ↔ Padded x := by
  simp only [Padded, boxed_reindex]

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]

theorem pair_marker :
    pair (marker M α₁) (marker M α₂) = marker M (α₁ ⊕ α₂) :=
  pair_step _

theorem turn_pair (g₁ : Matrix β₁ α₁ (UltraGerm M.U ℂ)) (g₂ : Matrix β₂ α₂ (UltraGerm M.U ℂ))
    (x₁ : FullRegister M α₁) (x₂ : FullRegister M α₂) :
    turn (Matrix.fromBlocks g₁ 0 0 g₂) (pair x₁ x₂) =
      pair (turn g₁ x₁) (turn g₂ x₂) := by
  unfold turn
  rw [push_pair, pair_sup, pair_step]

theorem turn_pair_scalar
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq (α₁ ⊕ α₂)]
    (z : UltraGerm M.U ℂ) (x₁ : FullRegister M α₁) (x₂ : FullRegister M α₂) :
    turn (z • (1 : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (UltraGerm M.U ℂ))) (pair x₁ x₂) =
      pair (turn (z • (1 : Matrix α₁ α₁ (UltraGerm M.U ℂ))) x₁) (turn (z • (1 : Matrix α₂ α₂ (UltraGerm M.U ℂ))) x₂) := by
  rw [scalar_pair, turn_pair]

variable {x₁ : FullRegister M α₁} {x₂ : FullRegister M α₂}

theorem boxed_pair {r} :
    Boxed r (pair x₁ x₂) ↔ Boxed r x₁ ∧ Boxed r x₂ := by
  unfold Boxed
  rw [← pair_step (M.N+r), ← pair_step (M.N-r), pair_le_pair, pair_le_pair]
  exact and_and_and_comm

theorem tight_pair : Tight (pair x₁ x₂) ↔ Tight x₁ ∧ Tight x₂ := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨a,b⟩ := boxed_pair.mp h
    exact ⟨⟨r,hr,a⟩,⟨r,hr,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,g⟩ := a.common b
    exact ⟨r,hr,boxed_pair.mpr g⟩

theorem padded_pair : Padded (pair x₁ x₂) ↔ Padded x₁ ∧ Padded x₂ := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨a,b⟩ := boxed_pair.mp h
    exact ⟨⟨r,hr,a⟩,⟨r,hr,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,g⟩ := a.common b
    exact ⟨r,hr,boxed_pair.mpr g⟩

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]

theorem deck_marker :
    deck (fun j => marker M (α j)) = marker M (Sigma α) :=
  deck_step _

theorem turn_deck [DecidableEq J] (g : ∀ j, Matrix (β j) (α j) (UltraGerm M.U ℂ))
    (x : ∀ j, FullRegister M (α j)) :
    turn (Matrix.blockDiagonal' g) (deck x) =
      deck (fun j => turn (g j) (x j)) := by
  unfold turn
  rw [push_deck, deck_sup, deck_step]

theorem turn_deck_scalar
    [∀ j, DecidableEq (α j)] [DecidableEq (Sigma α)]
    (z : UltraGerm M.U ℂ) (x : ∀ j, FullRegister M (α j)) :
    turn (z • (1 : Matrix (Sigma α) (Sigma α) (UltraGerm M.U ℂ))) (deck x) =
      deck (fun j => turn (z • (1 : Matrix (α j) (α j) (UltraGerm M.U ℂ))) (x j)) := by
  classical
  rw [scalar_deck, turn_deck]

variable {x : ∀ j, FullRegister M (α j)}

theorem boxed_deck {r} :
    Boxed r (deck x) ↔ ∀ j, Boxed r (x j) := by
  unfold Boxed
  rw [← deck_step (M.N+r), ← deck_step (M.N-r), deck_le_deck, deck_le_deck, forall_and]

theorem tight_deck : Tight (deck x) ↔ ∀ j, Tight (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_deck.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Tight.uniform h
    exact ⟨r,hr,boxed_deck.mpr g⟩

theorem padded_deck : Padded (deck x) ↔ ∀ j, Padded (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_deck.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Padded.uniform h
    exact ⟨r,hr,boxed_deck.mpr g⟩

end

section
variable {J : Type} [Finite J]

theorem lineup_marker :
    lineup (fun _ => marker M Unit) = marker M J :=
  lineup_step _

theorem turn_lineup [DecidableEq J] (g : J → UltraGerm M.U ℂ)
    (x : J → FullRegister M Unit) :
    turn (Matrix.diagonal g) (lineup x) =
      lineup (fun j => turn (g j • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  unfold turn
  rw [push_lineup, lineup_sup, lineup_step]

theorem turn_lineup_scalar
    [DecidableEq J]
    (z : UltraGerm M.U ℂ) (x : J → FullRegister M Unit) :
    turn (z • (1 : Matrix J J (UltraGerm M.U ℂ))) (lineup x) =
      lineup (fun j => turn (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (x j)) := by
  rw [Matrix.smul_one_eq_diagonal, turn_lineup]

variable {x : J → FullRegister M Unit}

theorem boxed_lineup {r} :
    Boxed r (lineup x) ↔ ∀ j, Boxed r (x j) := by
  unfold Boxed
  rw [← lineup_step (M.N+r), ← lineup_step (M.N-r), lineup_le_lineup, lineup_le_lineup, forall_and]

theorem tight_lineup : Tight (lineup x) ↔ ∀ j, Tight (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_lineup.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Tight.uniform h
    exact ⟨r,hr,boxed_lineup.mpr g⟩

theorem padded_lineup : Padded (lineup x) ↔ ∀ j, Padded (x j) := by
  constructor
  · rintro ⟨r,hr,h⟩ j
    exact ⟨r,hr,boxed_lineup.mp h j⟩
  · intro h
    obtain ⟨r,hr,g⟩ := Padded.uniform h
    exact ⟨r,hr,boxed_lineup.mpr g⟩

end

section
variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem turn_reindex_arg (e : α ≃ β) (x : FullRegister M α)
    (g : Matrix γ β (UltraGerm M.U ℂ)) :
    turn g (reindex e x) =
      turn (g.submatrix id e) x := by
  have h := turn_reindex e.symm (Equiv.refl γ) g (reindex e x)
  rw [reindex_symm_cancel, reindex_refl] at h
  exact h.symm

theorem turn_reindex_target (e : α ≃ β) (x : FullRegister M γ)
    (g : Matrix α γ (UltraGerm M.U ℂ)) :
    reindex e (turn g x) =
      turn (g.submatrix e.symm id) x := by
  have h := turn_reindex (Equiv.refl γ) e g x
  rw [reindex_refl] at h
  exact h.symm

end

end FullRegister
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.MatrixAction
section

/-!
# Matrix actions on discs of digit registers
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter MovingFlags Growth
open scoped Alphabet Matrix

variable {ι α β : Type} [StateSpace.Facts] {M : DigitScale ι}
variable {K : Type*} {n : ι → ℕ}

theorem Growth.Disc.arrow_of_rim {B : ScaledFamily ι} [Finite α] [Finite β]
    {x : (ι → ClosedUnitDisc) → Register B n α} {y : (ι → ClosedUnitDisc) → Register B n β}
    (hx : Disc x) (hy : Disc y)
    {g : Matrix β α (UltraGerm B.U ℂ)}
    (hr : ∀ ζ, Register.Arrow g (x (rim ζ)) (y (rim ζ))) (z) :
    Register.Arrow g (x z) (y z) :=
  hy.map_of_rim hx hr z

theorem Growth.Disc.maxwell_of_rim [Finite α]
    {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}
    (hx : Disc x) (hr : ∀ ζ, Register.Maxwell M (x (rim ζ))) (z) :
    Register.Maxwell M (x z) :=
  fun w hw _ => hx.arrow_of_rim hx (fun ζ => hr ζ w hw) z

theorem Growth.Disc.boxed_of_rim [Finite α]
    {x : (ι → ClosedUnitDisc) → FullRegister M α} (hx : Disc x) {d}
    (hr : ∀ ζ, FullRegister.Boxed d (x (rim ζ))) (z) :
    FullRegister.Boxed d (x z) :=
  ⟨hx.lower_of_rim (fun ζ => (hr ζ).1) z, hx.upper_of_rim (fun ζ => (hr ζ).2) z⟩

variable [DigitScale.Facts]

section

variable [Finite α] [Finite β]

theorem Register.discContraction_push (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (Register.push g : Register M.toScaledFamily n α → _) :=
  LimitState.discContraction_back (M.quasi_q ..)

theorem Growth.HasContinuousRep.push [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    (g : Matrix β α (UltraGerm M.U ℂ)) :
    HasContinuousRep (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}

theorem Growth.SubDisc.push (hx : SubDisc x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    SubDisc (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..)

theorem Growth.Disc.push (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (Register.push g (x z)).length = a) :
    Disc (fun z => Register.push g (x z)) :=
  hx.back (M.quasi_q ..) hl

end

section

variable [Finite α] [Finite β]

theorem Register.discContraction_pull (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (Register.pull g : Register M.toScaledFamily n β → _) :=
  LimitState.discContraction_forward (M.quasi_q ..)

theorem Growth.HasContinuousRep.pull [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n β} (hx : HasContinuousRep x)
    (g : Matrix β α (UltraGerm M.U ℂ)) :
    HasContinuousRep (fun z => Register.pull g (x z)) :=
  hx.forward (M.quasi_q ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n β}

theorem Growth.SuperDisc.pull (hx : SuperDisc x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    SuperDisc (fun z => Register.pull g (x z)) :=
  hx.forward (M.quasi_q ..)

theorem Growth.Disc.pull (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (Register.pull g (x z)).length = a) :
    Disc (fun z => Register.pull g (x z)) :=
  hx.forward (M.quasi_q ..) hl

end

section

variable [Finite α]

theorem Register.discContraction_strip (s : α → ι → ℕ) (b : ι → ℕ) :
    DiscContraction (Register.strip s b : Register M.toScaledFamily n α → _) :=
  LimitState.discContraction_forward (M.quasi_slice ..)

theorem Growth.HasContinuousRep.strip [TopologicalSpace K]
    {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    (s : α → ι → ℕ) (b : ι → ℕ) :
    HasContinuousRep (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..)

variable {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α}

theorem Growth.SuperDisc.strip (hx : SuperDisc x) (s : α → ι → ℕ) (b : ι → ℕ) :
    SuperDisc (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..)

theorem Growth.Disc.strip (hx : Disc x) (s : α → ι → ℕ) (b : ι → ℕ) {a : RealGerm M.U}
    (hl : ∀ z, (Register.strip s b (x z)).length = a) :
    Disc (fun z => Register.strip s b (x z)) :=
  hx.forward (M.quasi_slice ..) hl

end

section

variable [Finite α] [Finite β]

theorem Growth.HasContinuousRep.turn [TopologicalSpace K]
    {x : (ι → K) → FullRegister M α} (hx : HasContinuousRep x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    HasContinuousRep (fun z => FullRegister.turn g (x z)) :=
  (hx.push g).sup (.const (Register.band_step ..))

variable {x : (ι → ClosedUnitDisc) → FullRegister M α}

theorem Growth.SubDisc.turn (hx : SubDisc x) (g : Matrix β α (UltraGerm M.U ℂ)) :
    SubDisc (fun z => FullRegister.turn g (x z)) :=
  (hx.push g).sup (Disc.const (Register.band_step ..)).subDisc

theorem FullRegister.discContraction_turn (g : Matrix β α (UltraGerm M.U ℂ)) :
    DiscContraction (FullRegister.turn g : FullRegister M α → _) where
  toIntervalContraction := (LimitState.intervalContraction_sup _).comp (Register.discContraction_push g).toIntervalContraction
  disks hx := .inl (hx.subDisc.turn g)

theorem Growth.Disc.turn (hx : Disc x) (g : Matrix β α (UltraGerm M.U ℂ)) {a : RealGerm M.U}
    (hl : ∀ z, (FullRegister.turn g (x z)).length = a) :
    Disc (fun z => FullRegister.turn g (x z)) :=
  (hx.subDisc.turn g).disc hl

end

/-! ## Small GL -/

namespace Growth

omit [DigitScale.Facts] in
/-- Disk preservation when there's a retraction on the image. -/
theorem DiscContraction.disc_of_retract {ι' : Type*} {B : ScaledFamily ι'} {X Y : ι' → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {F : LimitState B X → LimitState B Y} {G : LimitState B Y → LimitState B X}
    (h : DiscContraction F) (h' : DiscContraction G)
    {x} (hx : Disc x) (e : ∀ z, G (F (x z)) = x z) :
    Disc (fun z => F (x z)) := by
  have d (z w) : LimitState.D (F (x z)) (F (x w)) = LimitState.D (x z) (x w) :=
    le_antisymm (h.D_le ..) (by simpa [e] using h'.D_le (F (x z)) (F (x w)))
  refine h.disc_of_length hx
    (c := (F (x 0)).length - (x 0).length) (fun z => ?_)
  linarith [d z 0,d 0 z,LimitState.D_sub (x z) (x 0),LimitState.D_sub (F (x z)) (F (x 0))]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}

theorem Disc.push_gl {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n α} (hx : Disc x)
    (hg : M.SmallGL g h) :
    Disc (fun z => Register.push g (x z)) :=
  (Register.discContraction_push g).disc_of_retract (Register.discContraction_push h) hx (fun z => by
    rw [← Register.push_mul hg.bwd hg.fwd,hg.left,Register.push_one (hx.band z).lower])

theorem Disc.pull_gl {x : (ι → ClosedUnitDisc) → Register M.toScaledFamily n β} (hx : Disc x)
    (hg : M.SmallGL g h) :
    Disc (fun z => Register.pull g (x z)) :=
  (Register.discContraction_pull g).disc_of_retract (Register.discContraction_pull h) hx (fun z => by
    rw [← Register.pull_mul hg.fwd hg.bwd,hg.right,Register.pull_one (hx.band z).upper])

end Growth

/-! ## Varying families -/

variable [PseudoMetricSpace K] [CompactSpace K] [Finite α]

section

variable [Fintype β] {g : ι → K → Matrix β α ℂ}

omit [StateSpace.Facts] [DigitScale.Facts] in
private theorem near_round (M : DigitScale ι) (n : ι → ℕ) (G : ι → Matrix β α ℂ) :
    M.Near (Register.q n (matrixGerm M.U G))
      (fun i => ComplexDigits.round (G i)ᵀ) :=
  .of_eventually ((Register.q_flicker ..).mono fun _ h => congrFun h)

omit [StateSpace.Facts] in
theorem DigitScale.locallyClose_round (n : ι → ℕ) (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    M.LocallyClose (fun i z => ComplexDigits.round (n := n i) (g i z)ᵀ) where
  quasi z := (near_round M n (fun i => g i (z i))).quasi (M.quasi_q ..)
  small := by
    let := Fintype.ofFinite α
    let f (i : ι) (z : K) (a : β × α) := 2 ^ n i * g i z a.1 a.2
    have δ (i : ι) : ∃ d : ℝ, 0 < d ∧ (Continuous (g i) →
        ∀ ⦃z w⦄, dist z w < d → dist (f i z) (f i w) < 1) := by
      by_cases h : Continuous (g i)
      · have c : Continuous (f i) :=
          continuous_pi fun _ => continuous_const.mul (h.matrix_elem _ _)
        obtain ⟨d,r,e⟩ := Metric.uniformContinuous_iff.mp
          (CompactSpace.uniformContinuous_of_continuous c) 1 one_pos
        exact ⟨d,r, fun _ => e⟩
      · exact ⟨1,one_pos,fun h' => (h h').elim⟩
    choose d r e using δ
    refine ⟨d,r, fun z w h => ?_⟩
    refine (near_round M n (fun i => g i (z i))).symm.trans
      ((M.q_near ?_).trans (near_round M n (fun i => g i (w i))))
    intro a b
    change M.K.log.Sub (seqGerm M.U (fun i => 2 ^ n i * (g i (z i) a b - g i (w i) a b)))
    refine M.K.log.sub_of_bounded 1 ?_
    filter_upwards [hg] with i hi
    rw [mul_sub, ← dist_eq_norm]
    exact (dist_le_pi_dist (f i (z i)) (f i (w i)) (a,b)).trans (e i hi (h i)).le

end

namespace Growth

variable [Finite β]

theorem HasContinuousRep.push_vary {x : (ι → K) → Register M.toScaledFamily n α} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => Register.push (matrixGerm M.U fun i => g i (z i)) (x z)) := by
  let := Fintype.ofFinite β
  exact (hx.back_vary (DigitScale.locallyClose_round n hg)).congr (fun z =>
    (LimitState.back_near (M.quasi_q ..) (near_round M n (fun i => g i (z i))) 0 (x z)).symm)

theorem HasContinuousRep.pull_vary {x : (ι → K) → Register M.toScaledFamily n β} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => Register.pull (matrixGerm M.U fun i => g i (z i)) (x z)) := by
  let := Fintype.ofFinite β
  exact (hx.forward_vary (DigitScale.locallyClose_round n hg)).congr (fun z =>
    (LimitState.forward_near (M.quasi_q ..) (near_round M n (fun i => g i (z i))) 1 (x z)).symm)

theorem HasContinuousRep.turn_vary {x : (ι → K) → FullRegister M α} (hx : HasContinuousRep x)
    {g : ι → K → Matrix β α ℂ}
    (hg : ∀ᶠ i in M.U, Continuous (g i)) :
    HasContinuousRep (fun z => FullRegister.turn (matrixGerm M.U fun i => g i (z i)) (x z)) :=
  (hx.push_vary hg).sup (.const (Register.band_step ..))

end Growth
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
