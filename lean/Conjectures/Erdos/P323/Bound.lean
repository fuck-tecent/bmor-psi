import Mathlib
import Conjectures.Erdos.P323.Rank
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Unbounded_RelativeJacobian
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- Uniform
section
noncomputable section
open Finset Filter Real
open OAI.NumberTheory.Vojta.Geometry
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {m k : ℕ} {P : ℕ} {δ : ℝ}

def family (k P : ℕ) (δ : ℝ) (B : Fin m → ℕ) (S : Finset (Fin m → ℕ)) (n : ℕ) :=
  (∀ i, 0 < B i ∧ B i ≤ P) ∧ ∀ x ∈ S, RowOK k P δ B x ∧ value k x = n

lemma value_upper {B x : Fin m → ℕ} (hb : ∀ i, 0 < B i ∧ B i ≤ P)
    (hx : ∀ i, 0 < x i ∧ x i ≤ B i) : value k x ≤ m * P ^ k := by
  simpa [value] using sum_le_sum (s := univ) (fun i _ =>
    Nat.pow_le_pow_left ((hx i).2.trans (hb i).2) k)

theorem projection_bound (hk : 0 < k) (hδ : 0 < δ) (j : Fin m) :
    ∃ C : ℕ, ∀ (P : ℕ), 1 < P → m ≤ P → ∀ (B : Fin m → ℕ) (S : Finset (Fin m → ℕ))
    (n : ℕ), family k P δ B S n → (S.image (fun v => v j)).card ≤ C := by
  let θ := min (δ/3) (1/3)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ + θ ≤ δ := by linarith [show θ ≤ δ/3 from min_le_left _ _]
  have hθ₂ : θ + θ < 1 := by linarith [show θ ≤ 1/3 from min_le_right _ _]
  obtain ⟨t,ht⟩ := exists_nat_gt (((k : ℝ) + 3) / θ)
  have ht' := (div_lt_iff₀ hθ).mp ht
  obtain ⟨q,hq⟩ := escape_exists t
  by_contra! h
  choose Q hQ hm B S n hf hs using fun l => h (max l (q l).totalDegree)
  choose a ha he using
    (show ∀ l, ∃ a : Fin t → Fin m → ℕ, (∀ i, a i ∈ S l) ∧
      MvPolynomial.eval (fun i => (a i j : ℚ)) (q l) ≠ 0 from
      fun l => escape_grid (q l) (hq.1 l) (S l) j ((le_max_right _ _).trans_lt (hs l)))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hP : Tendsto Q u atTop := by
    have hy (l) : (S l).image (fun v => v j) ⊆ range (Q l + 1) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.lt_succ_of_le
        ((((hf l).2 v hv).1.1 j).2.trans ((hf l).1 j).2))
    refine (tendsto_atTop_mono (f := id) ?_ tendsto_id).mono_left hu
    intro l
    have h₁ := (((le_max_left _ _).trans_lt (hs l)).trans_le (card_le_card (hy l)))
    rw [card_range] at h₁
    exact Nat.le_of_lt_succ h₁
  let x (l : ℕ) : Slots (Fin t) m → ℕ :=
    fun p => match p with
      | none => n l
      | some (i,s) => a l i s
  have hl (l) : Layer k (Q l) δ (B l) (x l) := by
    have hnz : (S l).Nonempty := by
      by_contra hne
      have hsa := hs l
      rw [not_nonempty_iff_eq_empty.mp hne,image_empty,card_empty] at hsa
      omega
    obtain ⟨v,hv⟩ := hnz
    obtain ⟨hr,hn⟩ := (hf l).2 v hv
    have hu' : n l ≤ Q l ^ (k+1) := by
      rw [←hn,pow_succ,mul_comm]
      exact (value_upper (hf l).1 hr.1).trans (Nat.mul_le_mul_right _ (hm l))
    have hn' : 0 < n l := by
      rw [←hn]
      exact lt_of_lt_of_le (pow_pos (hr.1 j).1 k)
        (single_le_sum (f := fun i => v i ^ k) (by intros; omega) (mem_univ j))
    exact ⟨⟨hn',hu'⟩,(hf l).1,fun i => (hf l).2 _ (ha l i)⟩
  have hai := escape_independent hq hu (fun l i => a l i j) he
  have hcap := rank_cap OAI.NumberTheory.Vojta.Unbounded.relativeJacobianBound hP hQ hk hθ hθ₁ hθ₂ x B hl j hai
  rw [Fintype.card_fin] at hcap
  exact ht'.not_ge hcap

theorem level_bound (m : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ (P : ℕ), 1 < P → m ≤ P → ∀ (B : Fin m → ℕ) (S : Finset (Fin m → ℕ))
    (n : ℕ), family k P δ B S n → S.card ≤ C := by
  choose C hC using projection_bound hk hδ (m := m)
  refine ⟨∏ j, C j, fun P hp hm B S n h => ?_⟩
  let y := fun j => S.image (fun v => v j)
  have he : S ⊆ Fintype.piFinset y :=
    fun v hv => Fintype.mem_piFinset.mpr fun j => mem_image_of_mem _ hv
  apply (card_le_card he).trans
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod fun i _ => hC i P hp hm B S n h

end JSP269.Vertical
end
end

