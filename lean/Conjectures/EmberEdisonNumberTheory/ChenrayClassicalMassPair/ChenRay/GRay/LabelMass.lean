import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.Rosser.Weights
import Mathlib.Tactic.FieldSimp

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching (feat/chenray-gray, commit ac3ddfb89ad29579bfb398e213a45e9999dfe493).
Source ChenRay.GRay.LabelMass (ac3ddfb89ad29579bfb398e213a45e9999dfe493).
Adapted for Goldbach Proofs.
-/

namespace ChenrayClassicalMassPair.ChenRay.GRay

open ChenrayClassicalMassPair.ChenRay.Rosser

structure MassPair (δ ε : ℝ) (Fu fl : ℝ → ℝ) : Prop where
  eps_nonneg : 0 ≤ ε
  delta_lt : δ < 1
  G_low : ∀ a b, 0 < a → a ≤ b → b ≤ 3 → b * Fu b ≤ a * Fu a
  G_le : ∀ a b, 0 < a → a ≤ b → 3 < b → b * Fu b - a * Fu a ≤ (b - a) * fl (b - 1)
  H_ge : ∀ a b, 2 - δ < a → a ≤ b → (b - a) * Fu (b - 1) ≤ b * fl b - a * fl a
  one_le : ∀ v, 0 < v → 1 ≤ Fu v
  le_one : ∀ v, 2 - δ < v → fl v ≤ 1
  anti : ∀ u v, 0 < u → u ≤ v → Fu v ≤ Fu u
  mono : ∀ u v, 2 - δ < u → u ≤ v → fl u ≤ fl v
  fl_ge : ∀ v, 2 - δ < v → -ε ≤ fl v

structure Seg where
  c : ℕ
  lo : ℝ
  hi : ℝ

def Chain : ℝ → ℝ → List Seg → Prop
  | l, e, [] => l = e
  | l, e, s :: ss => s.lo = l ∧ s.lo ≤ s.hi ∧ Chain s.hi e ss

noncomputable def chainParts (e' : ℝ) (ss : List Seg) : List (ℕ × ℝ) :=
  ss.map fun s => (s.c, e' * (1 / s.lo - 1 / s.hi))

def SegOK (Z e' : ℝ) (s : Seg) : Prop := (s.c : ℝ) ≤ Z * s.lo ∧ Z * e' - 1 < s.c

inductive Good (Z δ η : ℝ) : ℝ → ℝ → List Item → Prop
  | nil {et E : ℝ} : 0 < et → 0 ≤ E → Good Z δ η et E []
  | cons {et e' E E' : ℝ} {ss : List Seg} {L : List Item} : Good Z δ η e' E' L → 0 < e' →
      e' < et → 1 ≤ Z * e' * δ → Chain e' et ss → (∀ s ∈ ss, SegOK Z e' s) →
      (2 - e' / et) * E' + (1 - e' / et) * η ≤ e' / et * E →
      Good Z δ η et E (⟨chainParts e' ss⟩ :: L)

  | skip {et e' E E' : ℝ} {L : List Item} : Good Z δ η e' E' L → e' ≤ et → E' ≤ E →
      Good Z δ η et E L

lemma Good.top_pos {Z δ η et E : ℝ} {L : List Item} : Good Z δ η et E L → 0 < et
  | .nil h _ => h
  | .cons _ he' hlt _ _ _ _ => by linarith
  | .skip h hle _ => lt_of_lt_of_le h.top_pos hle

lemma chain_le : ∀ {ss : List Seg} {l e : ℝ}, Chain l e ss →
    l ≤ e ∧ ∀ s ∈ ss, l ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ e
  | [], l, e, h => by simp only [Chain] at h; subst h; simp
  | s :: ss, l, e, h => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨ih1, ih2⟩ := chain_le h3
    refine ⟨by linarith, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨h1.ge, h2, ih1⟩
    · obtain ⟨a, b, c⟩ := ih2 t ht; exact ⟨by linarith, b, c⟩

lemma chain_g {e' : ℝ} : ∀ {ss : List Seg} {l e : ℝ}, Chain l e ss →
    psum Prod.snd (chainParts e' ss) = e' * (1 / l - 1 / e)
  | [], l, e, h => by simp only [Chain] at h; subst h; simp [chainParts]
  | s :: ss, l, e, h => by
    obtain ⟨h1, _, h3⟩ := h
    have ih := chain_g (e' := e') h3
    simp only [chainParts, List.map_cons, psum_cons] at ih ⊢
    rw [ih, h1]; ring

variable {δ ε : ℝ} {Fu fl : ℝ → ℝ} {Z : ℝ}

section seg
variable {k : ℤ} {e' : ℝ} {sg : Seg}

lemma arg_ge (hZ : 0 < Z) (he' : 0 < e') (hlo : e' ≤ sg.lo) (hc : SegOK Z e' sg)
    (hk : Z * sg.lo ≤ k) :
    (k : ℝ) / (Z * sg.lo) - 1 ≤ ((k : ℝ) - sg.c) / (Z * e') := by
  have h1 : 0 < Z * e' := mul_pos hZ he'
  have h2 : Z * e' ≤ Z * sg.lo := mul_le_mul_of_nonneg_left hlo hZ.le
  have h3 : 0 < Z * sg.lo := lt_of_lt_of_le h1 h2
  have e1 : (k : ℝ) / (Z * sg.lo) - 1 = ((k : ℝ) - Z * sg.lo) / (Z * sg.lo) := by
    rw [sub_div, div_self h3.ne']
  rw [e1, div_le_div_iff₀ h3 h1]
  have := hc.1
  nlinarith

lemma arg_gt (hZ : 0 < Z) (he' : 0 < e') (hd : 1 ≤ Z * e' * δ) (hc : SegOK Z e' sg)
    (h3 : 3 * (sg.c : ℤ) < k) : 2 - δ < ((k : ℝ) - sg.c) / (Z * e') := by
  have h1 : 0 < Z * e' := mul_pos hZ he'
  rw [lt_div_iff₀ h1]
  have h3' : 3 * (sg.c : ℝ) + 1 ≤ k := by exact_mod_cast h3
  have := hc.2
  nlinarith

end seg

lemma up_chain (hP : MassPair δ ε Fu fl) (hZ : 0 < Z) {k : ℤ} (hk : 0 < k) {e' : ℝ}
    (he' : 0 < e') (hd : 1 ≤ Z * e' * δ) {VL E' : ℝ} (hV : 0 ≤ VL) (hE : 0 ≤ E') {Wf : ℤ → ℝ}
    (hW : ∀ k' : ℤ, 2 - δ < (k' : ℝ) / (Z * e') →
      VL * (fl ((k' : ℝ) / (Z * e')) - E') ≤ Wf k') :
    ∀ (ss : List Seg) (l e : ℝ), Chain l e ss → e' ≤ l → (∀ sg ∈ ss, SegOK Z e' sg) →
      VL * (Z * e' / k) * ((k / (Z * l)) * Fu (k / (Z * l)) - (k / (Z * e)) * Fu (k / (Z * e)))
        - VL * (E' + ε) * (e' * (1 / l - 1 / e))
        ≤ psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * Wf (k - p.1) else 0)
            (chainParts e' ss)
  | [], l, e, h, _, _ => by simp only [Chain] at h; subst h; simp [chainParts]
  | sg :: ss, l, e, h, hl, hok => by
    obtain ⟨h1, h2, h3⟩ := h
    have ih := up_chain hP hZ hk he' hd hV hE hW ss sg.hi e h3 (by linarith)
      (fun t ht => hok t (by simp [ht]))
    simp only [chainParts, List.map_cons, psum_cons] at ih ⊢
    have hc := hok sg (by simp)
    subst h1
    have hε := hP.eps_nonneg
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hlo : 0 < sg.lo := lt_of_lt_of_le he' hl
    have hhi : 0 < sg.hi := lt_of_lt_of_le hlo h2
    set B := (k : ℝ) / (Z * sg.lo)
    set A := (k : ℝ) / (Z * sg.hi)
    set w := e' * (1 / sg.lo - 1 / sg.hi)
    have hA : 0 < A := by positivity
    have hAB : A ≤ B := div_le_div_of_nonneg_left hkR.le (by positivity)
      (mul_le_mul_of_nonneg_left h2 hZ.le)
    have hw : Z * e' / k * (B - A) = w := by
      simp only [B, A, w]; field_simp
    have hf0 : 0 ≤ Z * e' / k := by positivity
    have hw0 : 0 ≤ w := by rw [← hw]; exact mul_nonneg hf0 (by linarith)
    have hVw : 0 ≤ VL * w := mul_nonneg hV hw0

    have key : VL * (Z * e' / k) * (B * Fu B - A * Fu A) - VL * (E' + ε) * w ≤
        if 3 * ((sg.c : ℕ) : ℤ) < k then w * Wf (k - sg.c) else 0 := by
      split_ifs with h3c
      · have harg := arg_gt hZ he' hd hc h3c
        have hcast : ((k - (sg.c : ℤ) : ℤ) : ℝ) = (k : ℝ) - sg.c := by push_cast; ring
        have hWk := hW (k - sg.c) (by rw [hcast]; exact harg)
        rw [hcast] at hWk
        set fa := fl (((k : ℝ) - sg.c) / (Z * e'))
        have hseg : B * Fu B - A * Fu A ≤ (B - A) * (fa + ε) := by
          by_cases hB : 3 < B
          · have hG := hP.G_le A B hA hAB hB
            have hkl : Z * sg.lo ≤ k := by
              have : 1 < B := by linarith
              rw [lt_div_iff₀ (by positivity)] at this; linarith
            have hδ : 0 < δ := by
              by_contra hδ; push Not at hδ
              nlinarith [mul_pos hZ he']
            have hm := hP.mono (B - 1) _ (by linarith)
              (arg_ge hZ he' hl hc hkl)
            nlinarith
          · push Not at hB
            have hG := hP.G_low A B hA hAB hB
            have hf := hP.fl_ge _ harg
            nlinarith
        have h4 : VL * (Z * e' / k) * (B * Fu B - A * Fu A) ≤ VL * w * (fa + ε) := by
          calc VL * (Z * e' / k) * (B * Fu B - A * Fu A)
              ≤ VL * (Z * e' / k) * ((B - A) * (fa + ε)) :=
                mul_le_mul_of_nonneg_left hseg (mul_nonneg hV hf0)
            _ = VL * w * (fa + ε) := by rw [← hw]; ring
        have h5 : w * (VL * (fa - E')) ≤ w * Wf (k - sg.c) := mul_le_mul_of_nonneg_left hWk hw0
        nlinarith
      · push Not at h3c
        have hB : B ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]
          have : (k : ℝ) ≤ 3 * sg.c := by exact_mod_cast h3c
          nlinarith [hc.1]
        have hG := hP.G_low A B hA hAB hB
        have : B * Fu B - A * Fu A ≤ 0 := by linarith
        have h6 : VL * (Z * e' / k) * (B * Fu B - A * Fu A) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hV hf0) this
        nlinarith [mul_nonneg hVw (add_nonneg hE hε)]
    have e2 : VL * (Z * e' / k) * (B * Fu B - (k / (Z * e)) * Fu (k / (Z * e)))
        - VL * (E' + ε) * (e' * (1 / sg.lo - 1 / e)) =
        (VL * (Z * e' / k) * (B * Fu B - A * Fu A) - VL * (E' + ε) * w) +
        (VL * (Z * e' / k) * (A * Fu A - (k / (Z * e)) * Fu (k / (Z * e)))
          - VL * (E' + ε) * (e' * (1 / sg.hi - 1 / e))) := by simp only [w]; ring
    rw [e2]
    exact add_le_add key ih

lemma lo_chain (hP : MassPair δ ε Fu fl) (hZ : 0 < Z) {k : ℤ} {e' et : ℝ}
    (he' : 0 < e') (ha : 2 - δ < (k : ℝ) / (Z * et)) {VL E' : ℝ} (hV : 0 ≤ VL) {Wt : ℤ → ℝ}
    (hW : ∀ k' : ℤ, 0 < k' → Wt k' ≤ VL * (Fu ((k' : ℝ) / (Z * e')) + E')) :
    ∀ (ss : List Seg) (l e : ℝ), Chain l e ss → e' ≤ l → e ≤ et → (∀ sg ∈ ss, SegOK Z e' sg) →
      psum (fun p => p.2 * Wt (k - p.1)) (chainParts e' ss) ≤
        VL * (Z * e' / k) * ((k / (Z * l)) * fl (k / (Z * l)) - (k / (Z * e)) * fl (k / (Z * e)))
        + VL * E' * (e' * (1 / l - 1 / e))
  | [], l, e, h, _, _, _ => by simp only [Chain] at h; subst h; simp [chainParts]
  | sg :: ss, l, e, h, hl, het, hok => by
    have hle := chain_le h
    obtain ⟨h1, h2, h3⟩ := h
    have ih := lo_chain hP hZ he' ha hV hW ss sg.hi e h3 (by linarith) het
      (fun t ht => hok t (by simp [ht]))
    simp only [chainParts, List.map_cons, psum_cons] at ih ⊢
    have hc := hok sg (by simp)
    have hhie : sg.hi ≤ e := (hle.2 sg (by simp)).2.2
    subst h1
    have hlo : 0 < sg.lo := lt_of_lt_of_le he' hl
    have hhi : 0 < sg.hi := lt_of_lt_of_le hlo h2
    have het0 : 0 < et := by linarith
    have hd1 := hP.delta_lt
    have ha1 : 1 < (k : ℝ) / (Z * et) := by linarith
    have hkR : (0 : ℝ) < k := by
      have := lt_trans zero_lt_one ha1
      rwa [lt_div_iff₀ (by positivity), zero_mul] at this
    set B := (k : ℝ) / (Z * sg.lo)
    set A := (k : ℝ) / (Z * sg.hi)
    set w := e' * (1 / sg.lo - 1 / sg.hi)
    have hAk : (k : ℝ) / (Z * et) ≤ A := div_le_div_of_nonneg_left hkR.le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) hZ.le)
    have hAB : A ≤ B := div_le_div_of_nonneg_left hkR.le (by positivity)
      (mul_le_mul_of_nonneg_left h2 hZ.le)
    have hw : Z * e' / k * (B - A) = w := by
      simp only [B, A, w]; field_simp
    have hf0 : 0 ≤ Z * e' / k := by positivity
    have hw0 : 0 ≤ w := by rw [← hw]; exact mul_nonneg hf0 (by linarith)
    have hkl : Z * sg.lo < k := by
      have : 1 < B := by linarith
      rwa [lt_div_iff₀ (by positivity), one_mul] at this
    have hkc : 0 < k - (sg.c : ℤ) := by
      have : (sg.c : ℝ) < k := lt_of_le_of_lt hc.1 hkl
      have : (sg.c : ℤ) < k := by exact_mod_cast this
      omega
    have hcast : ((k - (sg.c : ℤ) : ℤ) : ℝ) = (k : ℝ) - sg.c := by push_cast; ring
    have hWk := hW _ hkc
    rw [hcast] at hWk
    have hanti := hP.anti (B - 1) _ (by linarith) (arg_ge hZ he' hl hc hkl.le)
    have hH := hP.H_ge A B (by linarith) hAB
    have key : w * Wt (k - sg.c) ≤
        VL * (Z * e' / k) * (B * fl B - A * fl A) + VL * E' * w := by
      calc w * Wt (k - sg.c)
          ≤ w * (VL * (Fu (B - 1) + E')) := by
            apply mul_le_mul_of_nonneg_left _ hw0
            exact hWk.trans (mul_le_mul_of_nonneg_left (by linarith) hV)
        _ = VL * (Z * e' / k) * ((B - A) * Fu (B - 1)) + VL * E' * w := by rw [← hw]; ring
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hH (mul_nonneg hV hf0)
          linarith
    have e2 : VL * (Z * e' / k) * (B * fl B - (k / (Z * e)) * fl (k / (Z * e)))
        + VL * E' * (e' * (1 / sg.lo - 1 / e)) =
        (VL * (Z * e' / k) * (B * fl B - A * fl A) + VL * E' * w) +
        (VL * (Z * e' / k) * (A * fl A - (k / (Z * e)) * fl (k / (Z * e)))
          + VL * E' * (e' * (1 / sg.hi - 1 / e))) := by simp only [w]; ring
    rw [e2]
    exact add_le_add key ih

theorem mass_bound (hP : MassPair δ ε Fu fl) (hZ : 0 < Z) {η : ℝ} (hη : ε ≤ η) :
    ∀ {et E : ℝ} {L : List Item}, Good Z δ η et E L → 0 ≤ V L ∧ 0 ≤ E ∧ ∀ k : ℤ,
      (0 < k → W true k L ≤ V L * (Fu ((k : ℝ) / (Z * et)) + E)) ∧
      (2 - δ < (k : ℝ) / (Z * et) → V L * (fl ((k : ℝ) / (Z * et)) - E) ≤ W false k L)
  | et, _, _, .nil het hE => by
    refine ⟨by simp [V], hE, fun k => ⟨fun hk => ?_, fun ha => ?_⟩⟩
    · simp only [W_nil, V, one_mul]
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      have := hP.one_le ((k : ℝ) / (Z * et)) (by positivity)
      linarith
    · simp only [W_nil, V, one_mul]; linarith [hP.le_one _ ha]
  | et, E, L, .skip (e' := e') (E' := E') hL hle hEE => by
    obtain ⟨hV, hE', ih⟩ := mass_bound hP hZ hη hL
    have he' : 0 < e' := hL.top_pos
    have het : 0 < et := lt_of_lt_of_le he' hle
    refine ⟨hV, by linarith, fun k => ⟨fun hk => ?_, fun ha => ?_⟩⟩
    · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      have hab : (k : ℝ) / (Z * et) ≤ k / (Z * e') :=
        div_le_div_of_nonneg_left hkR.le (by positivity) (mul_le_mul_of_nonneg_left hle hZ.le)
      have h1 := hP.anti _ _ (by positivity) hab
      have := (ih k).1 hk
      nlinarith
    · have hd1 := hP.delta_lt
      have hkR : (0 : ℝ) < k := by
        have : 0 < (k : ℝ) / (Z * et) := by linarith
        rwa [div_pos_iff_of_pos_right (by positivity)] at this
      have hab : (k : ℝ) / (Z * et) ≤ k / (Z * e') :=
        div_le_div_of_nonneg_left hkR.le (by positivity) (mul_le_mul_of_nonneg_left hle hZ.le)
      have h1 := hP.mono _ _ ha hab
      have := (ih k).2 (by linarith)
      nlinarith
  | et, E, _, .cons (e' := e') (E' := E') (ss := ss) (L := L) hL he' hlt hd hch hok hErr => by
    obtain ⟨hV, hE', ih⟩ := mass_bound hP hZ hη hL
    have hε := hP.eps_nonneg
    have het : 0 < et := by linarith
    set r := e' / et with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := by rw [hr, div_lt_one het]; exact hlt
    have hg : Item.g ⟨chainParts e' ss⟩ = 1 - r := by
      unfold Item.g; rw [chain_g hch, hr]; field_simp
    have hVc : V (⟨chainParts e' ss⟩ :: L) = r * V L := by
      simp only [V, hg]; ring
    have hE : 0 ≤ E := by
      have : 0 ≤ (2 - r) * E' + (1 - r) * η :=
        (add_nonneg) (mul_nonneg (by linarith) hE') (mul_nonneg (by linarith) (hε.trans hη))
      have := this.trans hErr
      exact nonneg_of_mul_nonneg_right (by linarith) hr0
    have hwsum : e' * (1 / e' - 1 / et) = 1 - r := by rw [hr]; field_simp
    refine ⟨by rw [hVc]; positivity, hE, fun k => ⟨fun hk => ?_, fun ha => ?_⟩⟩
    · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      rw [W_true_cons, hVc]
      have h1 := (ih k).1 hk
      have h2 := up_chain hP hZ hk he' hd hV hE' (Wf := fun k' => W false k' L)
        (fun k' hk' => (ih k').2 hk') ss e' et hch le_rfl hok
      have e1 : Z * e' / k * (k / (Z * e') * Fu (k / (Z * e'))) = Fu (k / (Z * e')) := by
        field_simp
      have e2 : Z * e' / k * (k / (Z * et) * Fu (k / (Z * et))) = r * Fu (k / (Z * et)) := by
        rw [hr]; field_simp
      have e3 : V L * (Z * e' / k) * (k / (Z * e') * Fu (k / (Z * e')) -
          k / (Z * et) * Fu (k / (Z * et))) = V L * Fu (k / (Z * e')) -
          r * V L * Fu (k / (Z * et)) := by
        rw [mul_assoc, mul_sub, e1, e2]; ring
      rw [e3, hwsum] at h2
      have h7 : (2 - r) * E' + (1 - r) * ε ≤ r * E := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left h7 hV
      nlinarith
    · have hd1 := hP.delta_lt
      have hkR : (0 : ℝ) < k := by
        have : 0 < (k : ℝ) / (Z * et) := by linarith
        rwa [div_pos_iff_of_pos_right (by positivity)] at this
      rw [W_false_cons, hVc]
      have hb : (k : ℝ) / (Z * et) ≤ k / (Z * e') :=
        div_le_div_of_nonneg_left hkR.le (by positivity)
          (mul_le_mul_of_nonneg_left hlt.le hZ.le)
      have h1 := (ih k).2 (by linarith)
      have h2 := lo_chain hP hZ he' ha hV (Wt := fun k' => W true k' L)
        (fun k' hk' => (ih k').1 hk') ss e' et hch le_rfl le_rfl hok
      have e1 : Z * e' / k * (k / (Z * e') * fl (k / (Z * e'))) = fl (k / (Z * e')) := by
        field_simp
      have e2 : Z * e' / k * (k / (Z * et) * fl (k / (Z * et))) = r * fl (k / (Z * et)) := by
        rw [hr]; field_simp
      have e3 : V L * (Z * e' / k) * (k / (Z * e') * fl (k / (Z * e')) -
          k / (Z * et) * fl (k / (Z * et))) = V L * fl (k / (Z * e')) -
          r * V L * fl (k / (Z * et)) := by
        rw [mul_assoc, mul_sub, e1, e2]; ring
      rw [e3, hwsum] at h2
      have h7 : (2 - r) * E' ≤ r * E := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (hε.trans hη)]
      have h8 := mul_le_mul_of_nonneg_left h7 hV
      nlinarith

lemma good_err {η e' et eb : ℝ} (hη : 0 ≤ η) (heb : 0 < eb) (hb : eb ≤ e') (he : e' < et) :
    (2 - e' / et) * (η * ((e' / eb) ^ 2 - 1)) + (1 - e' / et) * η ≤
      e' / et * (η * ((et / eb) ^ 2 - 1)) := by
  have he' : 0 < e' := lt_of_lt_of_le heb hb
  have het : 0 < et := by linarith
  set r := e' / et with hr
  have hr0 : 0 < r := by positivity
  set X := (e' / eb) ^ 2
  have hX : 1 ≤ X := by
    have : 1 ≤ e' / eb := by rw [le_div_iff₀ heb]; linarith
    nlinarith
  have hT : (et / eb) ^ 2 = X / r ^ 2 := by simp only [X, hr]; field_simp
  rw [hT]
  have key : (2 - r) * (X - 1) + (1 - r) ≤ r * (X / r ^ 2 - 1) := by
    have : r * (X / r ^ 2 - 1) = X / r - r := by field_simp
    rw [this]
    have h1 : X / r - r - ((2 - r) * (X - 1) + (1 - r)) = X * (1 - r) ^ 2 / r + (1 - r) := by
      field_simp; ring
    have hr1 : r < 1 := by rw [hr, div_lt_one het]; exact he
    have : 0 ≤ X * (1 - r) ^ 2 / r + (1 - r) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key hη]

end ChenrayClassicalMassPair.ChenRay.GRay
