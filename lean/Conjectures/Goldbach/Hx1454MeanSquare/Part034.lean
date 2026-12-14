import Conjectures.Goldbach.Hx1454MeanSquare.Part003
import Conjectures.Goldbach.Hx1454MeanSquare.Part032
import Conjectures.Goldbach.Hx1454MeanSquare.Part033
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ActualCount -/
section
namespace HXMS19.Actual

open Finset RichLift LiftGraph
open scoped Classical

variable {S B Y G L : ℝ} {J A : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {p r : ℕ} {q : ℤ}

theorem count (D : Grid S B Y J A I g) (hp : p ∈ A) (hr : r ∈ A) (h : p.Coprime r)
    (hG : 0 ≤ G) (hfold : RichDen.Folded J D.θ Y G) (hq : 0 < q)
    (hL : 0 ≤ L) (hl : 2 * L < B) :
    (((vertices J I g (p, r)).filter fun x =>
      ∃ b : ℤ, RichDen.W (B * p * r) (D.angle h x) q b ≤ L).card : ℝ) ≤ 3 * G * L / 8 := by
  let T := (vertices J I g (p, r)).filter fun x =>
    ∃ b : ℤ, RichDen.W (B * p * r) (D.angle h x) q b ≤ L
  change (T.card : ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  obtain ⟨d, k, u, hd, hk, hku, he, hu⟩ := RichDen.reduce hq (r : ℤ)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hd₀ := zero_lt_one.trans_le hd₁
  have hy := D.scales.ypos
  let R : ℝ := (3 / 2) * L / d
  have proj (x) (hx : x ∈ T) : (k : ℝ) + Y * err (k * D.θ x.1) ≤ R := by
    obtain ⟨hv, b, hb⟩ := mem_filter.mp hx
    exact (project_weight D.scales (D.labels p hp) (D.labels r hr)
      (D.projects h hv).left hk hd he hu b).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by norm_num)) hd₀.le)
  have hkR : (k : ℝ) ≤ R := (le_add_of_nonneg_right
    (mul_nonneg hy.le (err_nonneg _))).trans (proj x₀ hx₀)
  have hkY : (k : ℝ) ≤ Y := by
    have hb : B ≤ Y := by
      rw [D.scales.grid]
      exact le_mul_of_one_le_left D.scales.bpos.le D.scales.one_le
    exact hkR.trans ((div_le_self (by positivity) hd₁).trans (by linarith only [hL, hl, hb]))
  let b := (R - k) / Y
  let U := J.filter fun i => err (k * D.θ i) ≤ b
  have hm : Set.MapsTo Prod.fst (T : Set (ℕ × ℕ)) (U : Set ℕ) := by
    intro x hx
    refine mem_filter.mpr ⟨(mem_vertices.mp (mem_filter.mp hx).1).1.1, ?_⟩
    exact (le_div_iff₀ hy).mpr (by linarith only [proj x hx])
  have hc : T.card ≤ U.card * d.toNat := by
    calc
      T.card = ∑ i ∈ U, (T.filter fun x => x.1 = i).card :=
        card_eq_sum_card_fiberwise (f := Prod.fst) hm
      _ ≤ ∑ _i ∈ U, d.toNat := by
        refine sum_le_sum fun i _ => fiber_bound D hp hr h hq hd hku he hu hl _ i ?_
        intro x hx
        obtain ⟨hv, hi⟩ := mem_filter.mp hx
        exact ⟨(mem_filter.mp hv).1, hi, (mem_filter.mp hv).2⟩
      _ = _ := by simp
  have hc' : (T.card : ℝ) ≤ U.card * (d : ℝ) := by
    have hd' : (d.toNat : ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd.le
    simpa only [Nat.cast_mul, hd'] using (Nat.cast_le (α := ℝ)).mpr hc
  have hU : (U.card : ℝ) ≤ G * (k + Y * b) / 4 :=
    hfold k hk hkY b (div_nonneg (sub_nonneg.mpr hkR) hy.le)
  refine hc'.trans ((mul_le_mul_of_nonneg_right hU hd₀.le).trans_eq ?_)
  rw [show (k : ℝ) + Y * b = R by unfold b; rw [mul_div_cancel₀ _ hy.ne']; ring]
  unfold R
  field_simp
  ring

end HXMS19.Actual
end

/- Goldbach19.LiftGraphEdge -/
section
namespace HXMS19.LiftGraph

open Finset GraphBounds
open scoped Classical

variable {V β κ : Type*}

def CellUnique (A : Finset β) (B : Finset κ) (F : κ → β → Finset V) : Prop :=
  ∀ ⦃p⦄, p ∈ A → ∀ ⦃b c⦄, b ∈ B → c ∈ B → ∀ ⦃x⦄, x ∈ F b p → x ∈ F c p → b = c

private noncomputable def allOut (W : Finset V) (A : Finset β) (B : Finset κ)
    (F : κ → β → Finset V) : Row V β := fun x =>
  (W ×ˢ (A ×ˢ A)).filter fun e =>
    x ∈ W ∧ ∃ b ∈ B, x ∈ F b e.2.1 ∧ e.1 ∈ F b e.2.2

noncomputable def out (W : Finset V) (A : Finset β) (B : Finset κ)
    (F : κ → β → Finset V) : Row V β := fun x =>
  (allOut W A B F x).filter fun e => e.2.1 ≠ e.2.2

variable {W : Finset V} {A : Finset β} {B : Finset κ} {F : κ → β → Finset V}
  {x : V} {e : V × β × β} {M S : ℝ}

private lemma mem_allOut : e ∈ allOut W A B F x ↔
    e.1 ∈ W ∧ e.2.1 ∈ A ∧ e.2.2 ∈ A ∧ x ∈ W ∧
      ∃ b ∈ B, x ∈ F b e.2.1 ∧ e.1 ∈ F b e.2.2 := by
  simp only [allOut, mem_filter, mem_product, and_assoc]

theorem mem_out : e ∈ out W A B F x ↔
    x ∈ W ∧ e.1 ∈ W ∧ e.2.1 ∈ A ∧ e.2.2 ∈ A ∧ e.2.1 ≠ e.2.2 ∧
      ∃ b ∈ B, x ∈ F b e.2.1 ∧ e.1 ∈ F b e.2.2 := by
  rw [out, mem_filter, mem_allOut]
  constructor
  · rintro ⟨⟨hy, hp, hq, hx, hb⟩, hne⟩
    exact ⟨hx, hy, hp, hq, hne, hb⟩
  · rintro ⟨hx, hy, hp, hq, hne, hb⟩
    exact ⟨⟨hy, hp, hq, hx, hb⟩, hne⟩

theorem out_reverse (he : e ∈ out W A B F x) :
    e.1 ∈ W ∧ (x, e.2.2, e.2.1) ∈ out W A B F e.1 ∧ e.2.1 ≠ e.2.2 := by
  obtain ⟨hx, hy, hp, hq, hne, b, hb, hxb, hyb⟩ := mem_out.mp he
  exact ⟨hy, mem_out.mpr ⟨hy, hx, hq, hp, hne.symm, b, hb, hyb, hxb⟩, hne⟩

private lemma card_le_labels (hu : CellUnique A B F) (hM : 0 ≤ M)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ M)
    {T : Finset (V × β × β)} {L : Finset (β × β)}
    (ht : T ⊆ allOut W A B F x) (hl : ∀ a ∈ T, a.2 ∈ L) (hs : (L.card : ℝ) ≤ S) :
    (T.card : ℝ) ≤ M * S := by
  calc
    (T.card : ℝ) = ∑ k ∈ L, ((T.filter fun a => a.2 = k).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise (s := T) (t := L) (f := Prod.snd) hl, Nat.cast_sum]
    _ ≤ ∑ _k ∈ L, M := by
      apply sum_le_sum
      rintro ⟨p, q⟩ _
      let U := T.filter fun a => a.2 = (p, q)
      have info (a : V × β × β) (ha : a ∈ U) :
          p ∈ A ∧ q ∈ A ∧ ∃ b ∈ B, x ∈ F b p ∧ a.1 ∈ F b q := by
        obtain ⟨ha', heq⟩ := mem_filter.mp ha
        obtain ⟨_, hp, hq, _, hb⟩ := mem_allOut.mp (ht ha')
        rw [heq] at hp hq hb
        exact ⟨hp, hq, hb⟩
      change (U.card : ℝ) ≤ M
      rcases U.eq_empty_or_nonempty with hU | ⟨a, ha⟩
      · simpa only [hU, card_empty, Nat.cast_zero] using hM
      obtain ⟨hp, hq, b, hb, hx, _⟩ := info a ha
      refine le_trans ?_ (hc b hb q hq)
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn Prod.fst
      · intro d hd
        obtain ⟨_, _, c, hc', hx', hy⟩ := info d hd
        rw [hu hp hb hc' hx hx']
        exact hy
      · intro d hd f hf heq
        exact Prod.ext heq ((mem_filter.mp hd).2.trans (mem_filter.mp hf).2.symm)
    _ = M * L.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ M * S := mul_le_mul_of_nonneg_left hs hM

theorem out_label_le (W : Finset V) (hu : CellUnique A B F) (hM : 0 ≤ M)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ M) (hs : (A.card : ℝ) ≤ S)
    (x : V) (r : β) :
    (((out W A B F x).filter fun a => a.2.1 = r).card : ℝ) ≤ M * S ∧
    (((out W A B F x).filter fun a => a.2.2 = r).card : ℝ) ≤ M * S := by
  constructor
  · apply card_le_labels (W := W) (x := x) (L := ({r} : Finset β) ×ˢ A) hu hM hc
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).1
    · intro a ha
      obtain ⟨ha', hr⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨mem_singleton.mpr hr, (mem_out.mp ha').2.2.2.1⟩
    · simpa using hs
  · apply card_le_labels (W := W) (x := x) (L := A ×ˢ ({r} : Finset β)) hu hM hc
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).1
    · intro a ha
      obtain ⟨ha', hr⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨(mem_out.mp ha').2.2.1, mem_singleton.mpr hr⟩
    · simpa using hs

private lemma sum_sq_le_allOut (hsub : ∀ b ∈ B, ∀ p ∈ A, F b p ⊆ W)
    (hu : CellUnique A B F) :
    (∑ b ∈ B, (∑ p ∈ A, ((F b p).card : ℝ)) ^ 2) ≤
      ∑ x ∈ W, ((allOut W A B F x).card : ℝ) := by
  let P (b : κ) : Finset (Σ _ : β, V) := A.sigma (F b)
  let D := B.sigma fun b => P b ×ˢ P b
  let R := W.sigma (allOut W A B F)
  let enc : (Σ _ : κ, (Σ _ : β, V) × (Σ _ : β, V)) → (Σ _ : V, V × β × β) :=
    fun z => ⟨z.2.1.2, z.2.2.2, z.2.1.1, z.2.2.1⟩
  let dec : κ → (Σ _ : V, V × β × β) → (Σ _ : κ, (Σ _ : β, V) × (Σ _ : β, V)) :=
    fun b z => ⟨b, ⟨z.2.2.1, z.1⟩, ⟨z.2.2.2, z.2.1⟩⟩
  have hh : D.card ≤ R.card := by
    apply card_le_card_of_injOn enc
    · intro z hz
      obtain ⟨hb, hz'⟩ := mem_sigma.mp hz
      obtain ⟨hp, hx⟩ := mem_sigma.mp (mem_product.mp hz').1
      obtain ⟨hq, hy⟩ := mem_sigma.mp (mem_product.mp hz').2
      have hxW := hsub _ hb _ hp hx
      exact mem_sigma.mpr ⟨hxW, mem_allOut.mpr
        ⟨hsub _ hb _ hq hy, hp, hq, hxW, z.1, hb, hx, hy⟩⟩
    · intro z hz w hw he
      obtain ⟨hb, hz'⟩ := mem_sigma.mp hz
      obtain ⟨hc, hw'⟩ := mem_sigma.mp hw
      obtain ⟨hp, hx⟩ := mem_sigma.mp (mem_product.mp hz').1
      have hwx : (enc w).1 ∈ F w.1 (enc w).2.2.1 :=
        (mem_sigma.mp (mem_product.mp hw').1).2
      rw [← he] at hwx
      have hbc : z.1 = w.1 := hu hp hb hc hx hwx
      change dec z.1 (enc z) = dec w.1 (enc w)
      rw [he, hbc]
  simp only [D, R, P, card_sigma, card_product] at hh
  simpa only [sq, Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hh

theorem sum_sq_le_edges (hsub : ∀ b ∈ B, ∀ p ∈ A, F b p ⊆ W)
    (hu : CellUnique A B F) (hM : 0 ≤ M)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ M) (hs : (A.card : ℝ) ≤ S) :
    (∑ b ∈ B, (∑ p ∈ A, ((F b p).card : ℝ)) ^ 2) ≤
      (∑ x ∈ W, ((out W A B F x).card : ℝ)) + M * S * W.card := by
  have diag (x : V) :
      (((allOut W A B F x).filter fun a => a.2.1 = a.2.2).card : ℝ) ≤ M * S := by
    apply card_le_labels (W := W) (x := x) (L := A.image fun p => (p, p)) hu hM hc
    · exact filter_subset _ _
    · intro a ha
      obtain ⟨ha', heq⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨a.2.1, (mem_allOut.mp ha').2.1, Prod.ext rfl heq⟩
    · exact (Nat.cast_le.mpr card_image_le).trans hs
  calc
    _ ≤ ∑ x ∈ W, ((allOut W A B F x).card : ℝ) := sum_sq_le_allOut hsub hu
    _ ≤ ∑ x ∈ W, (((out W A B F x).card : ℝ) + M * S) := by
      refine sum_le_sum fun x _ => ?_
      have hsplit : ((allOut W A B F x).filter fun a => a.2.1 = a.2.2).card +
          (out W A B F x).card = (allOut W A B F x).card :=
        card_filter_add_card_filter_not (s := allOut W A B F x) (fun a => a.2.1 = a.2.2)
      rw [← hsplit, Nat.cast_add, add_comm]
      exact add_le_add le_rfl (diag x)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (W.card : ℝ)]

theorem out_bounds {μ : ℝ} (hsub : ∀ b ∈ B, ∀ p ∈ A, F b p ⊆ W)
    (hu : CellUnique A B F) (hμ : 0 ≤ μ)
    (hc : ∀ b ∈ B, ∀ p ∈ A, ((F b p).card : ℝ) ≤ 3 * μ) (hs : (A.card : ℝ) ≤ S) :
    (∀ x ∈ W, ∀ r : β,
      (((out W A B F x).filter fun a => a.2.1 = r).card : ℝ) ≤ 3 * μ * S ∧
      (((out W A B F x).filter fun a => a.2.2 = r).card : ℝ) ≤ 3 * μ * S) ∧
    (∑ b ∈ B, (∑ p ∈ A, ((F b p).card : ℝ)) ^ 2) ≤
      (∑ x ∈ W, ((out W A B F x).card : ℝ)) + 3 * μ * S * W.card := by
  have hM : 0 ≤ 3 * μ := mul_nonneg (by norm_num) hμ
  exact ⟨fun x _ => out_label_le W hu hM hc hs x, sum_sq_le_edges hsub hu hM hc hs⟩

end HXMS19.LiftGraph
end

/- Goldbach19.LiftGraphPath -/
section
namespace HXMS19.LiftGraph

open Finset GraphBounds
open scoped Classical

variable {V A : Type*}

private noncomputable def hits (R : Finset (V × A × A)) (a : A) :=
  (R.filter fun e => e.2.1 = a) ∪ (R.filter fun e => e.2.2 = a)

private noncomputable def continuations (R : Finset (V × A × A)) (e : V × A × A) :=
  R \ (hits R e.2.1 ∪ hits R e.2.2)

private lemma continuations_card (R : Finset (V × A × A)) {M : ℝ}
    (hcap : ∀ a : A, ((R.filter fun e => e.2.1 = a).card : ℝ) ≤ M ∧
      ((R.filter fun e => e.2.2 = a).card : ℝ) ≤ M) (e : V × A × A) :
    (R.card : ℝ) - 4 * M ≤ ((continuations R e).card : ℝ) := by
  have hu (B C : Finset (V × A × A)) : ((B ∪ C).card : ℝ) ≤ B.card + (C.card : ℝ) := by
    exact_mod_cast card_union_le B C
  have hh (a : A) : ((hits R a).card : ℝ) ≤ M + M :=
    (hu _ _).trans (add_le_add (hcap a).1 (hcap a).2)
  have he : (R.card : ℝ) ≤ (continuations R e).card +
      ((hits R e.2.1 ∪ hits R e.2.2).card : ℝ) := by
    unfold continuations
    exact_mod_cast card_le_card_sdiff_add_card
  linarith only [he, hu (hits R e.2.1) (hits R e.2.2), hh e.2.1, hh e.2.2]

private abbrev Choices (V A : Type*) := Σ _ : V, Σ _ : V × A × A, V × A × A

private def assemble : Choices V A ↪ GraphBounds.Path V A where
  toFun i := ⟨i.2.1.1, i.1, i.2.2.1, i.2.1.2.2, i.2.1.2.1, i.2.2.2.1, i.2.2.2.2⟩
  inj' := by
    intro i j h
    exact congrArg (fun p : GraphBounds.Path V A =>
      (⟨p.z, (p.x, p.t, p.s), (p.y, p.l, p.f)⟩ : Choices V A)) h

private noncomputable def paths (W : Finset V) (out : Row V A) : Finset (GraphBounds.Path V A) :=
  (W.sigma fun z => (out z).sigma (continuations (out z))).map assemble

private lemma paths_card (W : Finset V) (out : Row V A) {M : ℝ}
    (hcap : ∀ z ∈ W, ∀ a : A, (((out z).filter fun e => e.2.1 = a).card : ℝ) ≤ M ∧
      (((out z).filter fun e => e.2.2 = a).card : ℝ) ≤ M) :
    let E := ∑ z ∈ W, ((out z).card : ℝ)
    E * (E / W.card) - E * (4 * M) ≤ ((paths W out).card : ℝ) := by
  intro E
  let d (z : V) := ((out z).card : ℝ)
  have cs : E * (E / W.card) ≤ ∑ z ∈ W, d z ^ 2 := by
    rw [← mul_div_assoc, ← sq]
    simpa [E, d] using sq_sum_div_le_sum_sq_div W d (g := fun _ => 1) (fun _ _ => zero_lt_one)
  calc
    _ ≤ (∑ z ∈ W, d z ^ 2) - E * (4 * M) := sub_le_sub cs le_rfl
    _ = ∑ z ∈ W, d z * (d z - 4 * M) := by
      simp only [mul_sub, ← sq, sum_sub_distrib, ← sum_mul, d, E]
    _ ≤ _ := by
      simp only [paths, card_map, card_sigma, Nat.cast_sum]
      refine sum_le_sum fun z hz => ?_
      calc
        _ = ∑ _e ∈ out z, (d z - 4 * M) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun e _ => continuations_card (out z) (hcap z hz) e

private lemma paths_mem (W : Finset V) (out : Row V A)
    (hedge : ∀ z ∈ W, ∀ e ∈ out z, e.1 ∈ W ∧ (z, e.2.2, e.2.1) ∈ out e.1 ∧ e.2.1 ≠ e.2.2)
    (p : GraphBounds.Path V A) (hp : p ∈ paths W out) :
    p.x ∈ W ∧ p.z ∈ W ∧ p.y ∈ W ∧ InRow out p ∧ Separated p ∧ p.s ≠ p.l ∧ p.t ≠ p.f := by
  obtain ⟨⟨z, e, f⟩, hi, rfl⟩ := mem_map.mp hp
  obtain ⟨hz, hef⟩ := mem_sigma.mp hi
  obtain ⟨he, hf⟩ := mem_sigma.mp hef
  obtain ⟨hf, hk⟩ := mem_sdiff.mp hf
  have hx := hedge z hz e he
  have hy := hedge z hz f hf
  simp only [hits, mem_union, mem_filter, hf, true_and, not_or, ← ne_eq] at hk
  exact ⟨hx.1, hz, hy.1, ⟨hx.2.1, he, hf, hy.2.1⟩,
    ⟨hx.2.2.symm, hy.2.2, hk.2.2.symm, hk.1.1⟩, hk.2.1.symm, hk.1.2.symm⟩

private lemma keep_fibres {ι κ : Type*} [DecidableEq κ] (T : Finset ι) (U : Finset κ) (f : ι → κ)
    (hm : ∀ i ∈ T, f i ∈ U) (K : ℝ) (hK : 0 ≤ K) :
    ∃ P ⊆ T, (∀ i ∈ P, K ≤ ((P.filter fun j => f j = f i).card : ℝ)) ∧
      (T.card : ℝ) ≤ P.card + (U.card : ℝ) * K := by
  let F (y : κ) := T.filter fun i => f i = y
  let P := T.filter fun i => K ≤ ((F (f i)).card : ℝ)
  have sub : P ⊆ T := filter_subset _ _
  have keep (y : κ) (hy : K ≤ ((F y).card : ℝ)) :
      ((F y).card : ℝ) ≤ ((P.filter fun i => f i = y).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hi, hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, by rw [hf]; exact hy⟩, hf⟩
  refine ⟨P, sub, ?_, ?_⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact h.trans (keep _ h)
  · have bound (y : κ) (_ : y ∈ U) :
        ((F y).card : ℝ) ≤ ((P.filter fun i => f i = y).card : ℝ) + K := by
      by_cases h : K ≤ ((F y).card : ℝ)
      · exact (keep y h).trans (le_add_of_nonneg_right hK)
      · exact (le_of_not_ge h).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hb := sum_le_sum bound
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hb
    rw [card_eq_sum_card_fiberwise (s := T) (t := U) (f := f) (fun i hi => hm i hi),
      card_eq_sum_card_fiberwise (s := P) (t := U) (f := f) (fun i hi => hm i (sub hi)),
      Nat.cast_sum, Nat.cast_sum]
    exact hb

theorem exists_rich_paths (W : Finset V) (out : Row V A) {μ S : ℝ}
    (hedge : ∀ z ∈ W, ∀ e ∈ out z, e.1 ∈ W ∧ (z, e.2.2, e.2.1) ∈ out e.1 ∧ e.2.1 ≠ e.2.2)
    (hcap : ∀ z ∈ W, ∀ a : A, (((out z).filter fun e => e.2.1 = a).card : ℝ) ≤ 3 * μ * S ∧
      (((out z).filter fun e => e.2.2 = a).card : ℝ) ≤ 3 * μ * S) :
    let E := ∑ z ∈ W, ((out z).card : ℝ)
    let D := E / W.card
    24 * μ * S ≤ D →
      ∃ P : Finset (GraphBounds.Path V A),
        (∀ p ∈ P, p.x ∈ W ∧ p.z ∈ W ∧ p.y ∈ W ∧ InRow out p ∧ Separated p ∧
          p.s ≠ p.l ∧ p.t ≠ p.f ∧ D ^ 2 / (4 * W.card) ≤ ((sameEnds P p).card : ℝ)) ∧
        E * D / 4 ≤ (P.card : ℝ) := by
  intro E D hD
  have total : E * D / 2 ≤ ((paths W out).card : ℝ) := by
    have hE : 0 ≤ E := sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine le_trans ?_ (paths_card W out hcap)
    change E * D / 2 ≤ E * D - E * (4 * (3 * μ * S))
    linarith only [mul_le_mul_of_nonneg_left hD hE]
  have hm (p) (hp : p ∈ paths W out) : (p.x, p.y) ∈ W ×ˢ W := by
    obtain ⟨hx, _, hy, _⟩ := paths_mem W out hedge p hp
    exact mem_product.mpr ⟨hx, hy⟩
  obtain ⟨P, sub, rich, loss⟩ := keep_fibres (paths W out) (W ×ˢ W)
    (fun p => (p.x, p.y)) hm (D ^ 2 / (4 * W.card)) (by positivity)
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx, hz, hy, hr, hs, hsl, htf⟩ := paths_mem W out hedge p (sub hp)
    refine ⟨hx, hz, hy, hr, hs, hsl, htf, (rich p hp).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
    intro q hq
    obtain ⟨hq, heq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, Prod.mk.inj heq.symm⟩
  · have scale : (W.card : ℝ) ^ 2 * (D ^ 2 / (4 * W.card)) = E * D / 4 := by
      by_cases h : (W.card : ℝ) = 0
      · simp [D, h]
      · dsimp only [D]
        field_simp
    rw [card_product, Nat.cast_mul, ← sq, scale] at loss
    linarith only [total, loss]

end HXMS19.LiftGraph
end

/- Goldbach19.LiftGraphSelect -/
section
namespace HXMS19.LiftGraph

open Finset

variable {ι κ : Type*}

noncomputable def graphWeight (S V x : ℝ) : ℝ := 1 + S * Real.sqrt (x / V)

lemma one_le_graphWeight {S : ℝ} (hS : 0 ≤ S) (V x : ℝ) : 1 ≤ graphWeight S V x :=
  le_add_of_nonneg_right (mul_nonneg hS (Real.sqrt_nonneg _))

theorem graphWeight_sum (I : Finset ι) (v C : ι → ℝ) {S T V : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hV : 0 < V)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hsum : ∑ i ∈ I, v i ≤ V)
    (hC : ∑ i ∈ I, C i ≤ S * T) (hC2 : ∑ i ∈ I, C i ^ 2 ≤ T ^ 2) :
    ∑ i ∈ I, graphWeight S V (v i) * C i ≤ 2 * S * T := by
  have hnorm : (∑ i ∈ I, Real.sqrt (v i / V) ^ 2) ≤ 1 := by
    calc
      _ = (∑ i ∈ I, v i) / V := by
        rw [sum_div]
        exact sum_congr rfl fun i hi => Real.sq_sqrt (div_nonneg (hv i hi) hV.le)
      _ ≤ 1 := (div_le_one₀ hV).mpr hsum
  have hmix : (∑ i ∈ I, Real.sqrt (v i / V) * C i) ≤ T := by
    refine le_of_sq_le_sq ?_ hT
    calc
      _ ≤ (∑ i ∈ I, Real.sqrt (v i / V) ^ 2) * ∑ i ∈ I, C i ^ 2 :=
        sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (v i / V)) C
      _ ≤ 1 * T ^ 2 := mul_le_mul hnorm hC2 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = T ^ 2 := one_mul _
  calc
    _ = (∑ i ∈ I, C i) + S * ∑ i ∈ I, Real.sqrt (v i / V) * C i := by
      simp only [graphWeight, add_mul, one_mul, mul_assoc, sum_add_distrib, mul_sum]
    _ ≤ S * T + S * T := add_le_add hC (mul_le_mul_of_nonneg_left hmix hS)
    _ = 2 * S * T := by ring

theorem weighted_square_error (I : Finset ι) (J : Finset κ) (w E err : ι → ℝ)
    (d : ι → κ → ℝ) {B : ℝ} (hw : ∀ i ∈ I, 1 ≤ w i)
    (herr : ∀ i ∈ I, 0 ≤ err i) (htotal : ∑ i ∈ I, err i ≤ B)
    (hsq : ∀ i ∈ I, ∑ j ∈ J, d i j ^ 2 ≤ E i + err i) :
    (∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / w i) ≤ (∑ i ∈ I, E i / w i) + B := by
  refine le_trans ?_ (add_le_add le_rfl htotal)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ (E i + err i) / w i := div_le_div_of_nonneg_right (hsq i hi) (zero_le_one.trans (hw i hi))
    _ ≤ E i / w i + err i := by
      rw [add_div]
      exact add_le_add le_rfl (div_le_self (herr i hi) (hw i hi))

theorem weighted_edges (I : Finset ι) (J : Finset κ) (w C E : ι → ℝ)
    (n : κ → ℝ) (d : ι → κ → ℝ) {A B R : ℝ}
    (hA : 0 < A) (hR : 0 ≤ R) (hw : ∀ i ∈ I, 0 < w i)
    (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j)
    (hsupp : ∀ i ∈ I, ∑ j ∈ J with 0 < d i j, n j ^ 2 ≤ C i)
    (hcost : ∑ i ∈ I, w i * C i ≤ A)
    (hsq : (∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / w i) ≤ (∑ i ∈ I, E i / w i) + B)
    (hpair : R ≤ ∑ i ∈ I, ∑ j ∈ J, n j * d i j) :
    R ^ 2 / A - B ≤ ∑ i ∈ I, E i / w i := by
  have hC (i : ι) (hi : i ∈ I) : 0 ≤ C i :=
    le_trans (sum_nonneg fun j _ => sq_nonneg (n j)) (hsupp i hi)
  have hg (i : ι) (hi : i ∈ I) : 0 ≤ (∑ j ∈ J, d i j ^ 2) / w i :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hw i hi).le
  have hrow (i : ι) (hi : i ∈ I) :
      (∑ j ∈ J, n j * d i j) ^ 2 ≤ w i * C i * ((∑ j ∈ J, d i j ^ 2) / w i) := by
    let K := J.filter fun j => 0 < d i j
    have hsub : K ⊆ J := filter_subset _ _
    have heq : (∑ j ∈ K, n j * d i j) = ∑ j ∈ J, n j * d i j := by
      refine sum_subset hsub fun j hj hk => ?_
      have hz : d i j = 0 := le_antisymm
        (le_of_not_gt fun hp => hk (mem_filter.mpr ⟨hj, hp⟩)) (hd i hi j hj)
      rw [hz, mul_zero]
    have hK : (∑ j ∈ K, d i j ^ 2) ≤ ∑ j ∈ J, d i j ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    calc
      _ = (∑ j ∈ K, n j * d i j) ^ 2 := by rw [heq]
      _ ≤ (∑ j ∈ K, n j ^ 2) * ∑ j ∈ K, d i j ^ 2 := sum_mul_sq_le_sq_mul_sq K n (d i)
      _ ≤ C i * ∑ j ∈ J, d i j ^ 2 :=
        mul_le_mul (hsupp i hi) hK (sum_nonneg fun _ _ => sq_nonneg _) (hC i hi)
      _ = w i * C i * ((∑ j ∈ J, d i j ^ 2) / w i) := by
        rw [mul_comm (w i) (C i), mul_assoc (C i), mul_div_cancel₀ _ (hw i hi).ne']
  rw [sub_le_iff_le_add, div_le_iff₀' hA]
  calc
    R ^ 2 ≤ (∑ i ∈ I, ∑ j ∈ J, n j * d i j) ^ 2 := pow_le_pow_left₀ hR hpair 2
    _ ≤ (∑ i ∈ I, w i * C i) * ∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / w i :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul I
        (fun i hi => mul_nonneg (hw i hi).le (hC i hi)) hg hrow
    _ ≤ A * ((∑ i ∈ I, E i / w i) + B) := mul_le_mul hcost hsq (sum_nonneg hg) hA.le

theorem select_graph (I : Finset ι) (J : Finset κ) (v C E : ι → ℝ)
    (n : κ → ℝ) (d : ι → κ → ℝ) {S T V μ R : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hV : 0 < V) (hR : 0 < R)
    (hv : ∀ i ∈ I, 0 ≤ v i) (hsum : ∑ i ∈ I, v i ≤ V)
    (hzero : ∀ i ∈ I, v i = 0 → E i = 0)
    (hC : ∑ i ∈ I, C i ≤ S * T) (hC2 : ∑ i ∈ I, C i ^ 2 ≤ T ^ 2)
    (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j)
    (hsupp : ∀ i ∈ I, ∑ j ∈ J with 0 < d i j, n j ^ 2 ≤ C i)
    (hsq : (∑ i ∈ I, (∑ j ∈ J, d i j ^ 2) / graphWeight S V (v i)) ≤
      (∑ i ∈ I, E i / graphWeight S V (v i)) + 3 * μ * S * V)
    (hpair : R ≤ ∑ i ∈ I, ∑ j ∈ J, n j * d i j)
    (hlarge : 24 * μ * S ≤ R ^ 2 / (4 * S * T * V)) :
    ∃ i ∈ I, 0 < v i ∧
      R ^ 2 / (4 * S * T * V) * (1 + S * Real.sqrt (v i / V)) ≤ E i / v i := by
  let w := fun i => graphWeight S V (v i)
  let Dstar := R ^ 2 / (4 * S * T * V)
  have hw (i : ι) (_ : i ∈ I) : 0 < w i := zero_lt_one.trans_le (one_le_graphWeight hS.le V (v i))
  have hcost := graphWeight_sum I v C hS.le hT.le hV hv hsum hC hC2
  have hE := weighted_edges I J w C E n d (show 0 < 2 * S * T by positivity)
    hR.le hw hd hsupp hcost hsq hpair
  have hD : 0 < Dstar := by unfold Dstar; positivity
  have hscale : R ^ 2 / (2 * S * T) = 2 * Dstar * V := by
    apply (div_eq_iff (show 2 * S * T ≠ 0 by positivity)).mpr
    calc
      R ^ 2 = Dstar * (4 * S * T * V) :=
        (div_mul_cancel₀ (R ^ 2) (show 4 * S * T * V ≠ 0 by positivity)).symm
      _ = 2 * Dstar * V * (2 * S * T) := by ring
  have hsel : (∑ i ∈ I, Dstar * v i) < ∑ i ∈ I, E i / w i := by
    rw [← mul_sum]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum hD.le) (lt_of_lt_of_le ?_ hE)
    rw [hscale]
    change 24 * μ * S ≤ Dstar at hlarge
    linarith only [mul_le_mul_of_nonneg_right hlarge hV.le, mul_pos hD hV]
  obtain ⟨i, hi, hgt⟩ := exists_lt_of_sum_lt hsel
  have hvi : 0 < v i := by
    by_contra! hneg
    have hz := le_antisymm hneg (hv i hi)
    rw [hzero i hi hz, hz, mul_zero, zero_div] at hgt
    exact lt_irrefl _ hgt
  refine ⟨i, hi, hvi, ?_⟩
  change Dstar * w i ≤ E i / v i
  rw [le_div_iff₀ hvi, mul_right_comm Dstar]
  exact ((lt_div_iff₀ (hw i hi)).mp hgt).le

end HXMS19.LiftGraph
end

/- Goldbach19.LiftGraphFixed -/
section
namespace HXMS19.LiftGraph

open Finset GraphBounds

noncomputable section

variable (X A Y : Finset ℕ) (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (st : ℕ × ℕ)

def fixedRow : Row (ℕ × ℕ) ℕ :=
  out (vertices X I g st) A (Y ×ˢ Y) (entries X I g st)

def order : ℝ := (vertices X I g st).card

def size : ℝ := ∑ x ∈ vertices X I g st, ((fixedRow X A Y I g st x).card : ℝ)

def degree : ℝ := size X A Y I g st / order X I g st

def supportCost : ℝ :=
  ∑ b ∈ Y ×ˢ Y with 0 < loads X I g A st b, pairWeight I g b ^ 2

theorem fixedRow_supports : Supports I g A (fixedRow X A Y I g st) := by
  intro x y p q he
  obtain ⟨_, _, hp, hq, hne, _, _, hx, hy⟩ := mem_out.mp he
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := mem_entries.mp hx
  obtain ⟨_, _, _, h₄, h₅, h₆⟩ := mem_entries.mp hy
  exact ⟨hp, hq, hne, h₁, h₂, h₄, h₅, h₃.trans h₆.symm⟩

theorem fixedRow_closed {x y : ℕ × ℕ} {p q : ℕ} (he : (y, p, q) ∈ fixedRow X A Y I g st x) :
    x ∈ vertices X I g st ∧ y ∈ vertices X I g st ∧ (x, q, p) ∈ fixedRow X A Y I g st y :=
  ⟨(mem_out.mp he).1, (out_reverse he).1, (out_reverse he).2.1⟩

structure Rich (P : Finset ContactPath) : Prop where
  family : ∀ p ∈ P, p.x ∈ vertices X I g st ∧ p.z ∈ vertices X I g st ∧
    p.y ∈ vertices X I g st ∧ InRow (fixedRow X A Y I g st) p ∧ Separated p ∧
    p.s ≠ p.l ∧ p.t ≠ p.f ∧
      degree X A Y I g st ^ 2 / (4 * order X I g st) ≤ ((sameEnds P p).card : ℝ)
  count : size X A Y I g st * degree X A Y I g st / 4 ≤ (P.card : ℝ)

variable {X A Y I g st} {S V R T μ : ℝ} {U : ℕ → ℝ}

private theorem entries_cellUnique : CellUnique A (Y ×ˢ Y) (entries X I g st) := by
  intro p _ b c _ _ x h h'
  exact entries_unique h h'

private theorem entries_bounds (ht : TwoCells I g) (hμ : 0 ≤ μ)
    (hcap : ∀ y ∈ Y, ∀ p ∈ A, tagged I g y p ≤ μ) (X : Finset ℕ) (st : ℕ × ℕ) :
    ∀ b ∈ Y ×ˢ Y, ∀ p ∈ A, ((entries X I g st b p).card : ℝ) ≤ 3 * μ :=
  fun b hb p hp => (entries_cap ht (hcap b.1 (mem_product.mp hb).1 p hp)).trans
    (by linarith only [hμ])

theorem select_fixed (hA : (A.card : ℝ) ≤ S) (hy : ∀ w ∈ I, g w ∈ Y)
    (ht : TwoCells I g) (hμ : 0 ≤ μ) (hcap : ∀ y ∈ Y, ∀ p ∈ A, tagged I g y p ≤ μ)
    (hS : 0 < S) (hT : 0 < T) (hV : 0 < V) (hR : 0 < R)
    (henergy : (∑ y ∈ Y, occupancy I g y ^ 2) = V)
    (hu : ∀ s ∈ A, 0 ≤ U s) (hsum : ∑ s ∈ A, U s ≤ T)
    (hpair : ∀ st ∈ A ×ˢ A, supportCost X A Y I g st ^ 2 ≤ U st.1 * U st.2)
    (hmass : R ≤ ∑ st ∈ A ×ˢ A, ∑ b ∈ Y ×ˢ Y, pairWeight I g b * loads X I g A st b)
    (hlarge : 24 * μ * S ≤ R ^ 2 / (4 * S * T * V)) :
    ∃ st ∈ A ×ˢ A, st.1 ≠ st.2 ∧ 0 < order X I g st ∧
      R ^ 2 / (4 * S * T * V) * (1 + S * Real.sqrt (order X I g st / V)) ≤ degree X A Y I g st ∧
      ∃ P : Finset ContactPath, Rich X A Y I g st P := by
  have hv (i : ℕ × ℕ) : 0 ≤ order X I g i := Nat.cast_nonneg _
  have hsv : (∑ i ∈ A ×ˢ A, order X I g i) ≤ V := (sum_vertices_le X A hy).trans_eq henergy
  have hzero (i : ℕ × ℕ) (_ : i ∈ A ×ˢ A) (hz : order X I g i = 0) : size X A Y I g i = 0 := by
    have he : vertices X I g i = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp hz)
    rw [size, he, sum_empty]
  let err := fun i => 3 * μ * S * order X I g i
  have herr : (∑ i ∈ A ×ˢ A, err i) ≤ 3 * μ * S * V := by
    unfold err
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsv (by positivity)
  have hsq := weighted_square_error (A ×ˢ A) (Y ×ˢ Y)
    (fun i => graphWeight S V (order X I g i)) (size X A Y I g) err (loads X I g A)
    (fun i _ => one_le_graphWeight hS.le V _) (fun i _ => mul_nonneg (by positivity) (hv i))
    herr (fun i _ => (out_bounds (fun b _ p _ => entries_sub i b p)
      entries_cellUnique hμ (entries_bounds ht hμ hcap X i) hA).2)
  obtain ⟨hc₁, hc₂⟩ := pair_costs hu hpair hA hsum
  obtain ⟨i, hi, hpos, hd⟩ := select_graph (A ×ˢ A) (Y ×ˢ Y) (order X I g) (supportCost X A Y I g)
    (size X A Y I g) (pairWeight I g) (loads X I g A) hS hT hV hR (fun i _ => hv i)
    hsv hzero hc₁ hc₂ (fun _ _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => le_rfl) hsq hmass hlarge
  have hne : i.1 ≠ i.2 := by
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact (mem_vertices.mp hx).2.1
  have hD : 24 * μ * S ≤ degree X A Y I g i :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 24 * μ * S) (one_le_graphWeight hS.le V _)).trans
      ((mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans (one_le_graphWeight hS.le V _))).trans hd)
  have hrow := (out_bounds (fun b _ p _ => entries_sub i b p)
    entries_cellUnique hμ (entries_bounds ht hμ hcap X i) hA).1
  obtain ⟨P, hp, hcount⟩ := exists_rich_paths (vertices X I g i) (fixedRow X A Y I g i)
    (fun _ _ _ he => out_reverse he) hrow hD
  exact ⟨i, hi, hne, hpos, hd, P, hp, hcount⟩

end

end HXMS19.LiftGraph
end
