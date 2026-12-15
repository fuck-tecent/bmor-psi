import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightValuation

noncomputable section
namespace F711.HeightData.Valuative
open MvPolynomial Height Filter

abbrev U (F : Type) := Germ (hyperfilter ℕ : Filter ℕ) F

variable {F ι κ S : Type} [Field F]

def ground (F : Type) [Field F] : F →+* U F :=
  (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (Pi.constRingHom ℕ F)

def seq (x : ℕ → ι → F) (i : ι) : U F := ↑(fun n => x n i)

theorem eval_seq (x : ℕ → ι → F) (q : MvPolynomial ι F) :
    eval₂Hom (ground F) (seq x) q =
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (fun n => eval (x n) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C,eval_C]; rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rw [← map_add]
    rfl
  | mul_X p i hp =>
    simp only [map_mul,hp,eval₂Hom_X',eval_X]
    change _ * (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (fun n => x n i) = _
    rw [← map_mul]
    rfl

theorem eventually_matrix [Fintype ι] [Fintype κ] (x : ℕ → ι → F) (j : κ → ι)
    (h : ∀ V : ValuationSubring (U F), (∀ a, ground F a ∈ V) →
      ∀ i, ∃ k, V.valuation (seq x i) ≤ V.valuation (seq x (j k))) :
    ∃ (m : ℕ) (q : ι × κ → MvPolynomial ι F), (∀ a, (q a).IsHomogeneous m) ∧
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i,
        ∑ k, eval (x n) (q (i,k)) * x n (j k) = x n i ^ (m+1) := by
  obtain ⟨m,q,hq,eq⟩ := lift_matrix (ground F) (seq x) j h
  refine ⟨m,q,hq,eventually_all.mpr (fun i => ?_)⟩
  apply Germ.coe_eq.mp
  let r : (ℕ → F) →+* U F := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  change r (fun n => ∑ k, eval (x n) (q (i,k)) * x n (j k)) = r (fun n => x n i ^ (m+1))
  have e := eq i
  simp only [eval_seq] at e
  rw [show (fun n => ∑ k, eval (x n) (q (i,k)) * x n (j k)) =
      ∑ k, (fun n => eval (x n) (q (i,k))) * (fun n => x n (j k)) from by
        ext n; simp [Finset.sum_apply],map_sum,
      show (fun n => x n i ^ (m+1)) = (fun n => x n i) ^ (m+1) by rfl,map_pow]
  simp only [map_mul]
  exact e

variable [AdmissibleAbsValues F] [Fintype ι] [Fintype κ]

theorem eventually_bound (x : ℕ → ι → F) (j : κ → ι)
    (h : ∀ V : ValuationSubring (U F), (∀ a, ground F a ∈ V) →
      ∀ i, ∃ k, V.valuation (seq x i) ≤ V.valuation (seq x (j k))) :
    ∃ b : ℝ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      logHeight (x n) ≤ logHeight (x n ∘ j) + b := by
  obtain ⟨m,q,hq,eq⟩ := eventually_matrix x j h
  obtain ⟨b,hb⟩ := logHeight_eval_ge' (N := 1) hq
  refine ⟨-b,?_⟩
  filter_upwards [eq] with n hn
  have he := hb (fun k => C (x n (j k))) (x := x n) (by simp only [eval_C]; exact hn)
  simp only [eval_C,Nat.cast_one,one_mul] at he
  change logHeight (x n) ≤ logHeight (fun k => x n (j k)) + -b
  linarith

/-- A single rescaling must work at all valuations trivial on the ground field.
The rescaling is allowed to depend on the sequence. -/
def Dominates (x : S → ι → F) (y : S → κ → F) : Prop :=
  ∀ s : ℕ → S, ∃ c : U F, c ≠ 0 ∧
    ∀ V : ValuationSubring (U F), (∀ a, ground F a ∈ V) →
      ∀ i, ∃ k, V.valuation (seq (x ∘ s) i) ≤ V.valuation (c * seq (y ∘ s) k)

theorem height_le {x : S → ι → F} {y : S → κ → F} (h : Dominates x y) :
    ∃ b : ℝ, ∀ s, logHeight (x s) ≤ logHeight (y s) + b := by
  by_contra! H
  choose s hs using fun n : ℕ => H n
  obtain ⟨c,hc,hv⟩ := h s
  induction c using Germ.inductionOn with
  | _ c =>
    let z (n : ℕ) : ι ⊕ κ → F := Sum.elim (x (s n)) (c n • y (s n))
    have hz : ∀ V : ValuationSubring (U F), (∀ a, ground F a ∈ V) →
        ∀ i, ∃ k, V.valuation (seq z i) ≤ V.valuation (seq z (.inr k)) := by
      intro V hV i
      cases i with
      | inl i => exact hv V hV i
      | inr k => exact ⟨k,le_rfl⟩
    obtain ⟨b,hb⟩ := eventually_bound z Sum.inr hz
    have hn : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), c n ≠ 0 := by
      apply Ultrafilter.eventually_not.mpr
      exact fun e => hc (Germ.coe_eq.mpr e)
    have hl : ∀ᶠ (n : ℕ) in (hyperfilter ℕ : Filter ℕ), b ≤ (n : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop b)).filter_mono
        (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
    obtain ⟨n,⟨h1,h2⟩,h3⟩ := ((hb.and hn).and hl).exists
    change logHeight (z n) ≤ logHeight (c n • y (s n)) + b at h1
    rw [logHeight_smul_eq_logHeight _ h2] at h1
    have hh : logHeight (x (s n)) ≤ logHeight (z n) := logHeight_comp_le Sum.inl _
    linarith [hs n]

end F711.HeightData.Valuative
end
