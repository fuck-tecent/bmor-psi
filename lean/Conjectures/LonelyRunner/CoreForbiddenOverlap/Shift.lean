import Conjectures.LonelyRunner.CoreForbiddenOverlap.Measure
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

open Set MeasureTheory
noncomputable section

namespace CoreOverlap

theorem rho_separated {x r : ℝ} (h : 1/10 < r) (h' : r < 9/10)
    (hx : rho x ≤ 1/20) (hy : rho (x+r) ≤ 1/20) : False := by
  obtain ⟨i,hi,hi'⟩ := (rho_iff x).mp hx
  obtain ⟨j,hj,hj'⟩ := (rho_iff _).mp hy
  have h₁ : (i:ℝ) < j := by linarith
  have h₂ : (j:ℝ) < i + 1 := by linarith
  have hi₁ : i < j := by exact_mod_cast h₁
  have hi₂ : j < i + 1 := by exact_mod_cast h₂
  omega

theorem hits_of_shift {g : ℕ} (hg : 0 < g) (m : ℤ) {v : ℕ}
    (hv : g ∣ v) (t : ℝ) : hits v (t + m/(g:ℝ)) ↔ hits v t := by
  obtain ⟨v,rfl⟩ := hv
  have he : ((g*v:ℕ):ℝ) * (t + (m:ℝ)/g) =
      ((g*v:ℕ):ℝ) * t + ((v*m:ℤ):ℝ) := by
    push_cast
    field_simp
  simp only [hits, he, rho, Int.fract_add_intCast]

def jump (g : ℕ) := g/10 + 1

theorem jump_gap {g i j : ℕ} (hi : i < j) (hj : j < min g 4) :
    g < (j*jump g-i*jump g)*10 ∧ (j*jump g-i*jump g)*10 < 9*g := by
  rw [← Nat.sub_mul]
  have h : j-i = 1 ∨ j-i = 2 ∨ j-i = 3 := by omega
  rcases h with h|h|h <;> rw [h] <;> unfold jump <;> omega

theorem jump_gap_real {g i j : ℕ} (hi : i < j) (hj : j < min g 4) :
    1/10 < ((j*jump g:ℕ):ℝ)/g - ((i*jump g:ℕ):ℝ)/g ∧
      ((j*jump g:ℕ):ℝ)/g - ((i*jump g:ℕ):ℝ)/g < 9/10 := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast (by omega : 0 < g)
  obtain ⟨hl,hu⟩ := jump_gap hi hj
  have h₁ : (g:ℝ) < (((j*jump g-i*jump g:ℕ):ℝ))*10 := by exact_mod_cast hl
  have h₂ : (((j*jump g-i*jump g:ℕ):ℝ))*10 < 9*g := by exact_mod_cast hu
  rw [Nat.cast_sub (Nat.mul_le_mul_right (jump g) hi.le)] at h₁ h₂
  rw [← sub_div,div_lt_div_iff₀ (by norm_num) hg, div_lt_div_iff₀ hg (by norm_num)]
  exact ⟨by simpa only [one_mul] using h₁, h₂⟩

def offset (c g i : ℕ) : ℤ := Nat.gcdA c g * ((i*jump g:ℕ):ℤ)

theorem residual {c g : ℕ} (hg : 0 < g) (hc : Nat.Coprime g c) (i : ℕ) (t : ℝ) :
    rho ((c:ℝ)*(t + (offset c g i:ℝ)/g)) =
    rho (c*t + ((i*jump g:ℕ):ℝ)/g) := by
  let k := i*jump g
  let u := Nat.gcdA c g
  let v := Nat.gcdB c g
  have hg' : 0 < (g:ℝ) := by positivity
  have eb : (1:ℝ) = c * (u:ℝ) + g * (v:ℝ) := by
    have ez := Nat.gcd_eq_gcd_ab c g
    rw [hc.symm.gcd_eq_one] at ez
    exact_mod_cast ez
  have he : (c:ℝ) * (t + ((u*k:ℤ):ℝ)/g) =
      c*t + (k:ℝ)/g + ((-(v*k):ℤ):ℝ) := by
    push_cast
    field_simp
    linear_combination -(k:ℝ) * eb
  change rho ((c:ℝ) * (t + ((u*k:ℤ):ℝ)/g)) = rho (c*t + (k:ℝ)/g)
  rw [he]
  simp only [rho, Int.fract_add_intCast]

theorem disjoint_offsets {g c i j : ℕ} (hc : Nat.Coprime g c) (hi : i < j)
    (hj : j < min g 4) (t : ℝ)
    (h₁ : hits c (t + (offset c g i:ℝ)/g))
    (h₂ : hits c (t + (offset c g j:ℝ)/g)) : False := by
  have hg : 0 < g := by omega
  rw [hits,residual hg hc] at h₁ h₂
  obtain ⟨hl,hu⟩ := jump_gap_real hi hj
  apply rho_separated hl hu h₁
  rw [show (c:ℝ)*t + ((i*jump g:ℕ):ℝ)/g + (((j*jump g:ℕ):ℝ)/g - ((i*jump g:ℕ):ℝ)/g) =
    c*t + ((j*jump g:ℕ):ℝ)/g by ring]
  exact h₂

theorem shared_many {a b c g : ℕ} (hg : 1 < g)
    (ha : g ∣ a) (hb : g ∣ b) (hc : Nat.Coprime g c) :
    ((min g 4:ℕ):ℝ) * three a b c ≤ both a b := by
  have hg' : 0 < g := by omega
  let f : ℝ → Prop := fun t => hits a t ∧ hits b t ∧ hits c t
  let S := Finset.range (min g 4)
  let A := fun i => spanSet (fun t : ℝ => f (t + (offset c g i:ℝ)/g))
  have ma : MeasurableSet {t | f t} :=
    (hits_meas a).inter ((hits_meas b).inter (hits_meas c))
  have mm (i) : MeasurableSet (A i) :=
    measurableSet_Ioo.inter (ma.preimage (measurable_id.add measurable_const))
  have eq (i) : volume.real (A i) = three a b c := by
    rw [three,three_set]
    apply translate_vol ma
    intro t
    simp only [f, hits_period]
  have hd : Set.PairwiseDisjoint (↑S : Set ℕ) A := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro t h₁ h₂
    rcases lt_or_gt_of_ne hne with h|h
    · exact disjoint_offsets hc h (Finset.mem_range.mp hj) t h₁.2.2.2 h₂.2.2.2
    · exact disjoint_offsets hc h (Finset.mem_range.mp hi) t h₂.2.2.2 h₁.2.2.2
  have hsub : (⋃ i ∈ S, A i) ⊆ bad a ∩ bad b := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i,_,h⟩ := ht
    exact ⟨⟨h.1, (hits_of_shift hg' (offset c g i) ha t).mp h.2.1⟩,
      ⟨h.1, (hits_of_shift hg' (offset c g i) hb t).mp h.2.2.1⟩⟩
  have hh : volume.real (⋃ i ∈ S, A i) ≤ both a b := measureReal_mono hsub
    (smallVol (inter_subset_left.trans (bad_sub a)))
  rw [measureReal_biUnion_finset hd (fun i _ => mm i) (fun i _ => smallVol (fun _ h => h.1))] at hh
  simpa only [eq, Finset.sum_const, nsmul_eq_mul, S, Finset.card_range] using hh

theorem shared_at_least {a b c g m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 4) (hg : m ≤ g)
    (ha : g ∣ a) (hb : g ∣ b) (hc : Nat.Coprime g c) :
    (m:ℝ) * three a b c ≤ both a b := by
  have hn : 0 ≤ three a b c := measureReal_nonneg
  have hs : (m:ℝ) ≤ ((min g 4:ℕ):ℝ) := by exact_mod_cast le_min hg hm'
  exact (mul_le_mul_of_nonneg_right hs hn).trans (shared_many (by omega : 1 < g) ha hb hc)

end CoreOverlap
