import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace DivisorGap
def WF (L : ℝ) (a : ℕ → ℂ) :=
  ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → U * V = L →
    ∃ f g : ℕ → ℂ,
      (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 ∧ ‖g n‖ ≤ 1 ∧
        (U < (n : ℝ) → f n = 0) ∧ (V < (n : ℝ) → g n = 0)) ∧
      (∀ n : ℕ, 0 < n → a n = ∑ e ∈ n.divisors, f e * g (n/e))
def Gap (D : ℝ) (d : ℕ) := (d : ℝ) ≤ D ∧
  ∀ u ∈ d.divisors, ∀ v ∈ d.divisors, u < v →
    (∀ z ∈ d.divisors, z ≤ u ∨ v ≤ z) → (d:ℝ)*v ≤ D*u
def Hits (D : ℝ) (d : ℕ) := ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → U*V = D →
  ∃ e ∈ d.divisors, (e:ℝ) ≤ U ∧ ((d/e:ℕ):ℝ) ≤ V
def atom (d n : ℕ) : ℂ := if n = d then 1 else 0

lemma bound {D : ℝ} {d : ℕ} (hD : 1 ≤ D) (hd : 0 < d) {a : ℕ → ℂ} (h : WF D a) :
    ‖a d‖ ≤ 1 := by
  obtain ⟨f,g,hb,he⟩ := h 1 D le_rfl hD (one_mul _)
  rw [he d hd, sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hd.ne'), Nat.div_one, norm_mul]
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hb 1 one_pos).1).trans (hb d hd).2.1
  · intro e he he1
    have hp := Nat.pos_of_mem_divisors he
    rw [(hb e hp).2.2.1 (by exact_mod_cast (show 1 < e by omega)), zero_mul]

lemma support_hits {D : ℝ} {d : ℕ} (hd : 0 < d) {a : ℕ → ℂ} (h : WF D a) (ha : a d ≠ 0) :
    Hits D d := by
  intro U V hu hv hD
  obtain ⟨f,g,hb,he⟩ := h U V hu hv hD
  rw [he d hd] at ha
  by_contra! hnone
  apply ha
  apply sum_eq_zero
  intro e hmem
  have hp := Nat.pos_of_mem_divisors hmem
  have hq := Nat.div_pos (Nat.le_of_dvd hd (Nat.mem_divisors.mp hmem).1) hp
  rcases lt_or_ge U (e:ℝ) with hl | hl
  · rw [(hb e hp).2.2.1 hl, zero_mul]
  · rw [(hb _ hq).2.2.2 (hnone e hmem hl), mul_zero]

lemma hits_gap {D : ℝ} {d : ℕ} (hD : 1 ≤ D) (hd : 0 < d) (h : Hits D d) : Gap D d := by
  have ha (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) (heq : U * V = D) :
      ∃ e ∈ d.divisors, (e:ℝ) ≤ U ∧ (d:ℝ) ≤ V * e := by
    obtain ⟨e, he, heU, heV⟩ := h U V hU hV heq
    refine ⟨e, he, heU, ?_⟩
    have hem : ((d/e:ℕ):ℝ) * e = (d:ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp he).1
    exact hem.symm.le.trans (mul_le_mul_of_nonneg_right heV (Nat.cast_nonneg _))
  obtain ⟨e, _, he, hed⟩ := ha D 1 hD le_rfl (mul_one _)
  rw [one_mul] at hed
  have hdD := hed.trans he
  refine ⟨hdD, ?_⟩
  intro u hu v hv _ hgap
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu1 : 1 ≤ (u:ℝ) := by
    exact_mod_cast (show 1 ≤ u from Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 hd)
  have hvd : (v:ℝ) ≤ d := by
    exact_mod_cast Nat.le_of_dvd hd (Nat.mem_divisors.mp hv).1
  by_contra! hlt
  have hlt' : D*u/(d:ℝ) < v := (div_lt_iff₀ hd0).mpr (by rwa [mul_comm (v:ℝ)])
  obtain ⟨U, hl, hr⟩ := exists_between hlt'
  have hU : 1 ≤ U := by
    apply le_trans _ hl.le
    rw [le_div_iff₀ hd0, one_mul]
    exact hdD.trans (le_mul_of_one_le_right (by linarith) hu1)
  have hU0 := zero_lt_one.trans_le hU
  have hV : 1 ≤ D / U := by
    rw [le_div_iff₀ hU0, one_mul]
    exact hr.le.trans (hvd.trans hdD)
  obtain ⟨z, hz, hzU, hzd⟩ := ha U (D/U) hU hV (mul_div_cancel₀ _ hU0.ne')
  rcases hgap z hz with hzu | hvz
  · have hzu' : (z:ℝ) ≤ u := by exact_mod_cast hzu
    have hdu := hzd.trans (mul_le_mul_of_nonneg_left hzu' (zero_le_one.trans hV))
    rw [div_mul_eq_mul_div, le_div_iff₀ hU0] at hdu
    exact ((div_lt_iff₀ hd0).mp hl).not_ge (by rwa [mul_comm U])
  · exact hr.not_ge (le_trans (by exact_mod_cast hvz) hzU)

lemma gap_hits {D : ℝ} {d : ℕ} (hd : 0 < d) (h : Gap D d) : Hits D d := by
  intro U V hU hV he
  have hd' : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩
  rcases le_or_gt (d:ℝ) U with hl | hl
  · exact ⟨d,hd',hl,by simpa only [Nat.div_self hd, Nat.cast_one] using hV⟩
  let A := d.divisors.filter (fun k : ℕ => (k:ℝ) ≤ U)
  let B := d.divisors.filter (fun k : ℕ => U < (k:ℝ))
  have ha : A.Nonempty := ⟨1,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩, by simpa using hU⟩⟩
  have hb : B.Nonempty := ⟨d,mem_filter.mpr ⟨hd',hl⟩⟩
  let u := A.max' ha
  let v := B.min' hb
  have hu : u ∈ d.divisors ∧ (u:ℝ) ≤ U := mem_filter.mp (A.max'_mem ha)
  have hv : v ∈ d.divisors ∧ U < (v:ℝ) := mem_filter.mp (B.min'_mem hb)
  have huv : u < v := by exact_mod_cast (hu.2.trans_lt hv.2)
  have hadj (z : ℕ) (hz : z ∈ d.divisors) : z ≤ u ∨ v ≤ z := by
    rcases le_or_gt (z:ℝ) U with hz' | hz'
    · exact Or.inl (A.le_max' z (mem_filter.mpr ⟨hz,hz'⟩))
    · exact Or.inr (B.min'_le z (mem_filter.mpr ⟨hz,hz'⟩))
  have hg := h.2 u hu.1 v hv.1 huv hadj
  have hud := (Nat.mem_divisors.mp hu.1).1
  have hu0 : (0:ℝ) < u := by exact_mod_cast Nat.pos_of_dvd_of_pos hud hd
  have hU0 := zero_lt_one.trans_le hU
  refine ⟨u,hu.1,hu.2,?_⟩
  apply le_of_mul_le_mul_right _ (mul_pos hu0 hU0)
  calc
    _ = (d:ℝ)*U := by rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hud]
    _ ≤ (d:ℝ)*v := mul_le_mul_of_nonneg_left hv.2.le (by positivity)
    _ ≤ D*u := hg
    _ = _ := by
      rw [← he]
      ring

lemma hits_atom {D : ℝ} {d : ℕ} (hd : 0 < d) (h : Hits D d) : WF D (atom d) := by
  intro U V hU hV hUV
  obtain ⟨e,he,heU,heV⟩ := h U V hU hV hUV
  refine ⟨atom e, atom (d/e), ?_, ?_⟩
  · intro n _
    have hb (k : ℕ) : ‖atom k n‖ ≤ 1 := by
      unfold atom
      split <;> simp
    refine ⟨hb e,hb _,?_,?_⟩
    · intro hu
      exact ite_eq_right (fun hh : n = e => by subst n; exact hu.not_ge heU)
    · intro hv
      exact ite_eq_right (fun hh : n = d/e => by subst n; exact hv.not_ge heV)
  · intro n _
    by_cases hn : n = d
    · subst n
      rw [sum_eq_single_of_mem e (Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1,hd.ne'⟩)]
      · simp [atom]
      · intro a _ ha
        simp [atom,ha]
    · rw [sum_eq_zero]
      · simp [atom,hn]
      · intro a ha
        by_cases hae : a = e
        · subst a
          have hne : n/e ≠ d/e := by
            intro heq
            apply hn
            calc
              n = e * (n/e) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1).symm
              _ = e * (d/e) := by rw [heq]
              _ = d := Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1
          simp [atom,hne]
        · simp [atom,hae]

end DivisorGap
end
open DivisorGap

theorem Conjectures.Goldbach.FixedEvenWellFactorableDivisorGapCriterion : (by
  classical
  exact let WF := fun (L : ℝ) (a : ℕ → ℂ) =>
      ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → U * V = L →
      ∃ f g : ℕ → ℂ,
        (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1 ∧ ‖g n‖ ≤ 1 ∧
          (U < (n : ℝ) → f n = 0) ∧ (V < (n : ℝ) → g n = 0)) ∧
        (∀ n : ℕ, 0 < n → a n = ∑ e ∈ n.divisors, f e * g (n/e))
    ∀ (D : ℝ) (d : ℕ), 1 ≤ D → 0 < d →
    let G := (d : ℝ) ≤ D ∧
      ∀ u ∈ d.divisors, ∀ v ∈ d.divisors, u < v →
        (∀ z ∈ d.divisors, z ≤ u ∨ v ≤ z) → (d : ℝ) * v ≤ D * u
    let point := fun n : ℕ => if n = d then (1 : ℂ) else 0
    (∀ a : ℕ → ℂ, WF D a → ‖a d‖ ≤ 1) ∧
    ((∃ a : ℕ → ℂ, WF D a ∧ a d ≠ 0) ↔ G) ∧
    (G ↔ WF D point)) := by
  classical
  intro W D d hD hd G point
  have hd' : atom d d ≠ 0 := by simp [atom]
  refine ⟨fun a ha => bound hD hd ha, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · rintro ⟨a, ha, hne⟩
    exact hits_gap hD hd (support_hits hd ha hne)
  · intro h
    exact ⟨atom d, hits_atom hd (gap_hits hd h), hd'⟩
  · intro h
    exact hits_atom hd (gap_hits hd h)
  · intro h
    exact hits_gap hD hd (support_hits hd (a := atom d) h hd')
