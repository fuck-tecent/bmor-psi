import Conjectures.Goldbach.PcSingleStepSpectralGap.Energy

open Finset
noncomputable section
namespace CarryGap

def rate (A : ℕ) : ℝ := 1/(2 * price A)

lemma rate_pos (A : ℕ) : 0 < rate A := by
  have := price_pos A
  unfold rate
  positivity

lemma decay {A : ℕ} {p U V : ℝ} (hu : 0 ≤ U) (h : p*U ≤ price A * (U-V)) :
    V ≤ Real.exp (-2 * rate A * p) * U := by
  have ht := price_pos A
  have he : -2 * rate A * p = -(p / price A) := by
    unfold rate
    field_simp
    <;> ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hu)
  have hm : p / price A * U ≤ U-V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm (U-V)]
    exact h
  linarith

namespace Params
variable (s : Params)

lemma k_le : s.K ≤ s.b := by
  have h := s.small
  rcases s.hd with hd|hd <;> rw [hd] at h <;> omega

def width (z : Pt) : ℕ := min (s.len z / 2) ((s.K+1)/2)

lemma contract (A : ℕ) (G : Pt → ℝ)
    (hz : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, s.mass u * G u = 0)
    (hc : ∀ z ∈ s.sqr 0, 2 ≤ s.len z →
      (∀ u ∈ s.chain z, G u = 0) ∨ s.b ≤ A * s.width z) :
    s.norm2 (s.trans G) ≤ Real.exp (-2 * rate A * s.p) * s.norm2 G := by
  apply decay (s.norm2_nn G)
  rw [← s.identity]
  unfold norm2
  rw [mul_sum,mul_sum]
  apply s.by_chain
  intro z h
  rw [← mul_sum,← mul_sum]
  apply s.on_chain h G (s.trans G) (hz z h)
  by_cases hh : 2 ≤ s.len z
  · rcases hc z h hh with he|he
    · exact Or.inl he
    right; left
    refine ⟨s.width z,?_,?_,?_,(s.len_le h).trans he,s.k_le.trans he⟩ <;>
      have := s.hk <;> unfold width <;> omega
  · exact Or.inr (Or.inr (by omega))

lemma fixed (G : Pt → ℝ)
    (hz : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, s.mass u * G u = 0) :
    s.norm2 (s.trans G) ≤ Real.exp (-2 * rate s.b * s.p) * s.norm2 G := by
  apply s.contract s.b G hz
  intro z _ h
  have := s.hk
  exact Or.inr (Nat.le_mul_of_pos_right _ (by unfold width;omega))

def short (ζ : ℝ) (z : Pt) : Prop := ((s.chain z).card:ℝ)-1 < ζ*(s.K:ℝ)

lemma short_mass {ζ : ℝ} (hζ : 0 < ζ) [DecidablePred (s.short ζ)] :
    ∑ z ∈ (s.sqr 0).filter (s.short ζ), s.mass z ≤ (1/ζ^2)*ζ^2 := by
  rw [div_mul_cancel₀ _ (by positivity),← s.mass_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => s.mass_nn z)

lemma chain_same {u z : Pt} (hu : u ∈ s.chain z) : s.chain u = s.chain z := by
  have he := ((s.mem_chain z u).mp hu).2
  ext v
  rw [s.mem_chain,s.mem_chain,he]

lemma long_width {ζ : ℝ} {T : ℕ} (ht : 1 ≤ T) (ht' : 1 ≤ (T:ℝ)*ζ)
    (hb : s.b / 100 ≤ s.K) {z : Pt} (hz : z ∈ s.sqr 0)
    (hh : 2 ≤ s.len z) (hl : ¬ s.short ζ z) :
    s.b ≤ (600*T) * s.width z := by
  unfold short at hl
  rw [s.chain_card hz] at hl
  have g : s.K ≤ T*s.len z := by
    have hg : (s.K:ℝ) ≤ (T:ℝ)*(s.len z:ℝ) := calc
      _ ≤ (T:ℝ)*ζ*s.K := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) s.K)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast hg
  have h : s.K ≤ T*(3*s.width z) := by
    unfold width
    rcases le_total (s.len z / 2) ((s.K+1)/2) with hu|hu
    · rw [min_eq_left hu]
      exact g.trans (Nat.mul_le_mul_left T (by omega))
    · rw [min_eq_right hu]
      exact le_trans (by omega : s.K ≤ 3*((s.K+1)/2)) (Nat.le_mul_of_pos_left _ ht)
  have hk := s.hk
  rw [show 600*T*s.width z = 200*(T*(3*s.width z)) by ring]
  omega

lemma uniform {ζ : ℝ} {T : ℕ} (ht : 1 ≤ T) (ht' : 1 ≤ (T:ℝ)*ζ)
    (hb : s.b / 100 ≤ s.K) (G : Pt → ℝ)
    (hz : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, s.mass u * G u = 0)
    (hs : ∀ z ∈ s.sqr 0, s.short ζ z → G z = 0) :
    s.norm2 (s.trans G) ≤ Real.exp (-2 * rate (600*T) * s.p) * s.norm2 G := by
  apply s.contract _ G hz
  intro z h hh
  by_cases hl : s.short ζ z
  · left
    intro u hu
    apply hs u ((s.mem_chain z u).mp hu).1
    unfold short
    rw [s.chain_same hu]
    exact hl
  · exact Or.inr (s.long_width ht ht' hb h hh hl)

end Params
end CarryGap
