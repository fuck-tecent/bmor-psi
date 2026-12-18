import Mathlib

/-! A first-forbidden-prime minorant and the finite Selberg optimization.
No probability space or asymptotic estimate is required in these arguments. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Sieve
open Finset

section Minorant
variable {α : Type*} (P : Finset ℕ) (bad : ℕ → α → Prop)
  [∀ q, DecidablePred (bad q)] (row : ℕ → α → ℝ)

def charge (q : ℕ) (b : α) := if bad q b then row q b ^ 2 else 0

theorem first_bad (b : α)
    (hfirst : ∀ q ∈ P, bad q b → (∀ p ∈ P, p < q → ¬bad p b) → row q b = 1)
    (hb : ∃ q ∈ P, bad q b) :
    1 ≤ ∑ q ∈ P, charge bad row q b := by
  let S := P.filter (fun q => bad q b)
  obtain ⟨q,hq,hb⟩ := hb
  have hs : S.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hb⟩⟩
  let m := S.min' hs
  obtain ⟨hm,hb'⟩ := mem_filter.mp (S.min'_mem hs)
  have hrow : row m b = 1 := hfirst m hm hb' (by
    intro p hp hlt hp'
    exact (not_le.mpr hlt) (S.min'_le p (mem_filter.mpr ⟨hp,hp'⟩)))
  have he : charge bad row m b = 1 := by
    rw [charge,ite_eq_left hb',hrow,one_pow]
  rw [← he]
  exact single_le_sum (f := fun q => charge bad row q b)
    (fun _ _ => by unfold charge; split <;> positivity) hm

theorem lower_sum (T : Finset α) (f : α → ℝ) (hf : ∀ b ∈ T, 0 ≤ f b)
    (hfirst : ∀ b ∈ T, ∀ q ∈ P, bad q b → (∀ p ∈ P, p < q → ¬bad p b) → row q b = 1) :
    (∑ b ∈ T, f b) - ∑ q ∈ P, ∑ b ∈ T, f b * charge bad row q b ≤
      ∑ b ∈ T with ∀ q ∈ P, ¬bad q b, f b := by
  rw [sum_filter,sum_comm (s := P), ← sum_sub_distrib]
  apply sum_le_sum
  intro b hb
  rw [← mul_sum]
  by_cases h : ∀ q ∈ P, ¬bad q b
  · rw [ite_eq_left h]
    exact sub_le_self _ (mul_nonneg (hf b hb)
      (sum_nonneg (fun _ _ => by unfold charge; split <;> positivity)))
  · rw [ite_eq_right h,sub_nonpos]
    push Not at h
    exact le_mul_of_one_le_right (hf b hb) (first_bad P bad row b (hfirst b hb) h)

theorem linear_normalization {ι : Type*} (s : Finset ι) (u : ι → ℝ) (basis : ι → α → ℝ)
    (b : α) (hu : ∑ i ∈ s, u i = 1) (hb : ∀ i ∈ s, basis i b = 1) :
    ∑ i ∈ s, u i * basis i b = 1 := by
  refine Eq.trans (sum_congr rfl ?_) hu
  intro i hi
  rw [hb i hi,mul_one]

end Minorant

section Selberg
variable {ι : Type*} (s : Finset ι) (c : ι → ℝ)

def cut (a : ℝ) (i : ι) := max (1-a*c i) 0
def normSum (a : ℝ) := ∑ i ∈ s, cut c a i / c i
def dual (η a : ℝ) := (∑ i ∈ s, cut c a i ^ 2 / c i) + a^2/η
def energy (η : ℝ) (u : ι → ℝ) :=
  (∑ i ∈ s, c i * (u i)^2) + η*(∑ i ∈ s, c i * u i)^2

theorem stationary (hc : ∀ i ∈ s, 0 < c i) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 ≤ a ∧ a = η*∑ i ∈ s, cut c a i := by
  let f := fun a => a - η*∑ i ∈ s, cut c a i
  let b : ℝ := η*s.card
  have hb : 0 ≤ b := by unfold b; positivity
  have hf : Continuous f := by unfold f cut; fun_prop
  have h0 : f 0 ≤ 0 := by
    unfold f
    rw [zero_sub,neg_nonpos]
    exact mul_nonneg hη.le (sum_nonneg fun _ _ => le_max_right _ _)
  have h1 : 0 ≤ f b := by
    rw [show f b = b - η*∑ i ∈ s, cut c b i from rfl,sub_nonneg]
    apply mul_le_mul_of_nonneg_left _ hη.le
    calc
      _ ≤ ∑ _i ∈ s, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        exact max_le (sub_le_self _ (mul_nonneg hb (hc i hi).le)) zero_le_one
      _ = _ := by simp
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb hf.continuousOn (show (0:ℝ) ∈
    Set.Icc (f 0) (f b) from ⟨h0,h1⟩)
  exact ⟨a,ha.1,sub_eq_zero.mp he⟩

lemma cut_identity (a : ℝ) (i : ι) (hi : 0 < c i) :
    cut c a i / c i = cut c a i ^ 2 / c i + a * cut c a i := by
  unfold cut
  rcases le_total (1-a*c i) 0 with h|h
  · rw [max_eq_right h]; ring
  rw [max_eq_left h]
  field_simp
  ring

lemma dual_eq_normSum {η a : ℝ} (hη : 0 < η) (hc : ∀ i ∈ s, 0 < c i)
    (ha : a = η*∑ i ∈ s, cut c a i) : dual s c η a = normSum s c a := by
  unfold dual normSum
  have h : a^2 / η = a * ∑ i ∈ s, cut c a i := by
    rw [div_eq_iff hη.ne',pow_two,mul_assoc,mul_comm _ η,← ha]
  rw [h,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i hi => (cut_identity c a i (hc i hi)).symm)

theorem cost_bound (hc : ∀ i ∈ s, 0 < c i) {η V H : ℝ}
    (hη : 0 < η) (hV : 0 < V) (hH : 0 < H)
    (hdual : ∀ a : ℝ, 0 ≤ a → H ≤ V*dual s c η a) :
    ∃ u : ι → ℝ, (∀ i ∈ s, 0 ≤ u i) ∧ (∑ i ∈ s, u i) = 1 ∧ energy s c η u ≤ V/H := by
  obtain ⟨a,ha,he⟩ := stationary s c hc hη
  let D := normSum s c a
  have hd : H ≤ V*D := by rw [show D = _ from (dual_eq_normSum s c hη hc he).symm]; exact hdual a ha
  have hD : 0 < D := pos_of_mul_pos_right (hH.trans_le hd) hV.le
  let u := fun i => cut c a i / c i / D
  refine ⟨u, fun i hi => div_nonneg (div_nonneg (le_max_right _ _) (hc i hi).le) hD.le, ?_, ?_⟩
  · unfold u
    rw [← sum_div]
    exact div_self hD.ne'
  have hj : (∑ i ∈ s, c i * (u i)^2) = (∑ i ∈ s, cut c a i ^ 2 / c i) / D^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    have := hc i hi
    unfold u
    field_simp
  have hk : (∑ i ∈ s, c i * u i) = (∑ i ∈ s, cut c a i) / D := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    have := hc i hi
    unfold u
    field_simp
  have hu : η * ((∑ i ∈ s, cut c a i) / D)^2 = (a^2/η) / D^2 := by
    conv_rhs => rw [he]
    field_simp
  calc
    energy s c η u = dual s c η a / D^2 := by
      rw [energy,hj,hk,hu,← add_div,dual]
    _ = 1/D := by rw [dual_eq_normSum s c hη hc he]; change D / D^2 = _; field_simp
    _ ≤ V/H := (div_le_div_iff₀ hD hH).mpr (by rwa [one_mul])

end Selberg

/-- Deterministic one-step bound used in a geometric cell. -/
theorem geometric_step {a b old prev new : ℝ} (hb : 0 < b)
    (h : b*new ≤ a*old+(b-a)*prev) :
    new ≤ (a/b)*old + (1-a/b)*prev := by
  field_simp
  linarith

end Conjectures.Goldbach.GmxRoughFifthMass.Sieve
