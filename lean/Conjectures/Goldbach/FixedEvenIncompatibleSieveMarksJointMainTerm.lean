import Mathlib

open Finset
namespace Joint751

lemma law (P : Finset ℕ) (b : Finset ℕ → ℝ) (R T w h : ℕ → ℝ)
    (hw : ∀ p ∈ P, R p + T p = w p) (hh : ∀ p ∈ P, R p = w p * h p) :
    (∑ S ∈ P.powerset, ((∏ p ∈ S, R p) * ∏ p ∈ P \ S, T p) *
      (∑ f ∈ S.powerset, b f)) =
      (∏ p ∈ P, w p) * (∑ f ∈ P.powerset, b f * ∏ p ∈ f, h p) := by
  classical
  have hq (S : Finset ℕ) (hs : S ⊆ P) :
      (∑ f ∈ S.powerset, b f) = ∑ f ∈ P.powerset, if f ⊆ S then b f else 0 := by
    rw [← sum_filter]
    have he : P.powerset.filter (fun f => f ⊆ S) = S.powerset := by
      ext f
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun ht => ⟨ht.trans hs,ht⟩⟩
    rw [he]
  have here : (∑ S ∈ P.powerset, ((∏ p ∈ S, R p) * ∏ p ∈ P \ S, T p) *
      (∑ f ∈ S.powerset, b f)) =
      ∑ S ∈ P.powerset, ((∏ p ∈ S, R p) * ∏ p ∈ P \ S, T p) *
      (∑ f ∈ P.powerset, if f ⊆ S then b f else 0) :=
    sum_congr rfl fun S hS => congrArg _ (hq S (mem_powerset.mp hS))
  rw [here]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  have hf' := mem_powerset.mp hf
  have hx : (∏ p ∈ P, w p) * (∏ p ∈ f, h p) =
      ∏ p ∈ P, (R p + if p ∉ f then T p else 0) := by
    have ht : (∏ p ∈ f, h p) = ∏ p ∈ P, if p ∈ f then h p else 1 := by
      rw [prod_ite_mem,inter_eq_right.mpr hf']
    rw [ht,←prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    by_cases hpf : p ∈ f
    · simp [hpf,hh p hp]
    · simp [hpf,hw p hp]
  rw [mul_left_comm, hx,prod_add,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hc : (∀ p ∈ P \ S, p ∉ f) ↔ f ⊆ S := by
    constructor
    · intro h p hp
      by_contra hn
      exact h p (mem_sdiff.mpr ⟨hf' hp,hn⟩) hp
    · intro h p hp hf₀
      exact (mem_sdiff.mp hp).2 (h hf₀)
  rw [prod_ite_zero]
  simp only [hc]
  split_ifs <;> ring

lemma eqZ (P U : Finset ℕ) (a b : Finset ℕ → ℝ) (r u : ℕ → ℝ)
    (hu : U ⊆ P) (hru : ∀ p ∈ U, u p * (1-r p) = r p) :
    (∑ e ∈ U.powerset, ∑ f ∈ P.powerset.filter (fun f => Disjoint e f),
        a e * b f * (∏ p ∈ e, r p) * (∏ p ∈ f, r p)) =
      ∑ S ∈ P.powerset, ((∏ p ∈ S, r p) * (∏ p ∈ P \ S, (1-r p))) *
        (∑ f ∈ S.powerset, b f) *
        (∑ e ∈ (U \ S).powerset, a e * (∏ p ∈ e, u p)) := by
  classical
  have hz (S : Finset ℕ) : (U \ S).powerset =
      U.powerset.filter (fun e => Disjoint e S) := by
    ext e
    simp only [mem_filter,mem_powerset,Finset.disjoint_left]
    constructor
    · intro h
      exact ⟨fun p hp => (mem_sdiff.mp (h hp)).1,fun p hp => (mem_sdiff.mp (h hp)).2⟩
    · exact fun h p hp => mem_sdiff.mpr ⟨h.1 hp,h.2 hp⟩
  simp_rw [hz, sum_filter, mul_sum]
  rw [sum_comm (s := P.powerset)]
  refine sum_congr rfl fun e he => ?_
  have heu := mem_powerset.mp he
  let R := fun p : ℕ => if p ∉ e then r p else 0
  let w := fun p : ℕ => if p ∈ e then 1-r p else 1
  have hL := law P b R (fun p => 1-r p) w R
    (fun p _ => by dsimp [R,w]; split_ifs <;> ring)
    (fun p _ => by dsimp [R,w]; split_ifs <;> ring)
  have hr (S : Finset ℕ) : (∏ p ∈ S, R p) =
      if Disjoint e S then (∏ p ∈ S, r p) else 0 := by
    dsimp [R]
    rw [prod_ite_zero]
    have hdis : (∀ p ∈ S, p ∉ e) ↔ Disjoint e S := by
      rw [disjoint_comm,Finset.disjoint_left]
    simp only [hdis]
  have hw : (∏ p ∈ P, w p) = ∏ p ∈ e, (1-r p) := by
    dsimp [w]
    rw [prod_ite_mem,inter_eq_right.mpr (heu.trans hu)]
  have hprod : (∏ p ∈ e, u p)*(∏ p ∈ e, (1-r p)) = ∏ p ∈ e, r p := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun p hp => hru p (heu hp))
  simp_rw [hr,hw] at hL
  symm
  calc
    _ = (a e * (∏ p ∈ e, u p)) *
        ∑ S ∈ P.powerset, ((if Disjoint e S then ∏ p ∈ S, r p else 0) *
          ∏ p ∈ P \ S, (1-r p)) * (∑ f ∈ S.powerset, b f) := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [←mul_sum]
      split_ifs <;> ring
    _ = _ := by
      rw [hL,← mul_assoc, mul_assoc (a e),hprod,mul_sum]
      refine sum_congr rfl fun f hf => ?_
      split_ifs <;> ring

end Joint751

theorem Conjectures.Goldbach.FixedEvenIncompatibleSieveMarksJointMainTerm : (by
  classical
  exact ∀ (P U : Finset ℕ) (a b : Finset ℕ → ℝ), U ⊆ P →
    (∀ p ∈ P, p.Prime) → (∀ p ∈ U, 2 < p) →
    let r := fun p : ℕ => 1 / (p : ℝ)
    let u := fun p : ℕ => 1 / ((p : ℝ)-1)
    let h := fun p : ℕ => if p ∈ U then u p else r p
    let V := fun B : Finset ℕ => ∏ p ∈ B, (1-u p)
    let Z := fun B : Finset ℕ => ∑ e ∈ B.powerset, a e * (∏ p ∈ e, u p)
    let Q := fun S : Finset ℕ => ∑ f ∈ S.powerset, b f
    (∀ S ∈ P.powerset, 0 ≤ Q S) →
    (∀ B ∈ U.powerset, V B ≤ Z B ∧ Z B * V U ≤ Z U * V B) →
    let π₀ := fun S : Finset ℕ => (∏ p ∈ S, r p) * (∏ p ∈ P \ S, (1-r p))
    let C := ∏ p ∈ U, (((p : ℝ)-1)^2 / ((p : ℝ)*((p : ℝ)-2)))
    let M := ∑ f ∈ P.powerset, b f * (∏ p ∈ f, h p)
    let Φ := ∑ e ∈ U.powerset,
      ∑ f ∈ P.powerset.filter (fun f => Disjoint e f),
        a e * b f * (∏ p ∈ e, r p) * (∏ p ∈ f, r p)
    Φ = (∑ S ∈ P.powerset, π₀ S * Q S * Z (U \ S)) ∧
    (∑ S ∈ P.powerset, π₀ S * Q S * V (U \ S)) = V U * C * M ∧
    0 ≤ V U * C * M ∧ V U * C * M ≤ Φ ∧ Φ ≤ Z U * C * M) := by
  classical
  intro P U a b hu hp h2 r u h V Z Q hQ hZ π₀ C M Φ
  have h1 (p : ℕ) (hP : p ∈ P) : 1 < (p:ℝ) := by exact_mod_cast (hp p hP).one_lt
  have ht (p : ℕ) (hU : p ∈ U) : 2 < (p:ℝ) := by exact_mod_cast h2 p hU
  have hru (p : ℕ) (hU : p ∈ U) : u p * (1-r p) = r p := by
    have h0 := ht p hU
    have h₀ : (p:ℝ) ≠ 0 := by linarith
    have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
    dsimp [u,r]
    field_simp
  have hφ : Φ = ∑ S ∈ P.powerset, π₀ S * Q S * Z (U \ S) :=
    Joint751.eqZ P U a b r u hu hru
  let c := fun p : ℕ => ((p:ℝ)-1)^2 / ((p:ℝ)*((p:ℝ)-2))
  let w := fun p : ℕ => if p ∈ U then (1-u p)*c p else 1
  let T := fun p : ℕ => (1-r p)*(if p ∈ U then 1-u p else 1)
  have hlocal (p : ℕ) (_ : p ∈ P) : r p + T p = w p ∧ r p = w p * h p := by
    by_cases hU : p ∈ U
    · have h0 := ht p hU
      have h₀ : (p:ℝ) ≠ 0 := by linarith
      have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
      have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
      simp only [T,w,h,hU,ite_true,r,u,c]
      constructor <;> field_simp <;> ring
    · simp [T,w,h,hU]
  have hmain : (∑ S ∈ P.powerset, π₀ S * Q S * V (U \ S)) = V U * C * M := by
    have he := Joint751.law P b r T w h (fun p hp => (hlocal p hp).1)
      (fun p hp => (hlocal p hp).2)
    have hw : (∏ p ∈ P, w p) = V U * C := by
      dsimp [w,V,C,c]
      rw [prod_ite_mem, inter_eq_right.mpr hu,prod_mul_distrib]
    rw [hw] at he
    apply Eq.trans _ he
    refine sum_congr rfl fun S hS => ?_
    have hset : (P \ S) ∩ U = U \ S := by
      ext p
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩
    dsimp [T,π₀,V,Q]
    rw [prod_mul_distrib,prod_ite_mem,hset]
    ring
  have hv : 0 < V U := by
    apply prod_pos
    intro p hU
    dsimp [u]
    have ht' := ht p hU
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hπ (S) (hS : S ∈ P.powerset) : 0 ≤ π₀ S * Q S := by
    apply mul_nonneg _ (hQ S hS)
    apply mul_nonneg
    · exact prod_nonneg fun p _ => by dsimp [r]; positivity
    · refine prod_nonneg fun p hP => ?_
      have ha := h1 p (mem_sdiff.mp hP).1
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr ha.le)
  have hsub (S : Finset ℕ) : U \ S ∈ U.powerset := mem_powerset.mpr sdiff_subset
  refine ⟨hφ,hmain,?_,?_,?_⟩
  · rw [←hmain]
    refine sum_nonneg fun S hS => mul_nonneg (hπ S hS) ?_
    apply prod_nonneg
    intro p hP
    have h0 := ht p (mem_sdiff.mp hP).1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · rw [←hmain,hφ]
    exact sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_left (hZ _ (hsub S)).1 (hπ S hS)
  · apply le_of_mul_le_mul_right _ hv
    rw [show Z U * C * M * V U = Z U * (V U * C * M) by ring, ←hmain,hφ,
      sum_mul,mul_sum]
    refine sum_le_sum fun S hS => ?_
    convert mul_le_mul_of_nonneg_left (hZ _ (hsub S)).2 (hπ S hS) using 1 <;> ring
