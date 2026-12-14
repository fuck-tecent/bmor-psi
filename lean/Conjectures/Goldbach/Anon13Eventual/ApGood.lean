import Conjectures.Goldbach.Anon13Eventual.ApModel
import Conjectures.Goldbach.Anon13Eventual.ApTorus

noncomputable section
namespace AP
open Finset

variable {m : ℕ}

private theorem unit_ne {w : Fin m → ℂ} (hw : ∀ i, ‖w i‖ = 1) (i : Fin m) :
    w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)

/-- The lattice of all multiplicative relations among the phases. -/
private def relations (w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    Submodule ℤ (Fin m → ℤ) := by
  refine { carrier := {e | (∏ i, w i ^ e i) = 1}, zero_mem' := by simp, add_mem' := ?_, smul_mem' := ?_ }
  · intro e f he hf
    change (∏ i, w i ^ e i) = 1 at he
    change (∏ i, w i ^ f i) = 1 at hf
    change (∏ i, w i ^ (e i + f i)) = 1
    simp_rw [fun i => zpow_add₀ (unit_ne hw i)]
    rw [prod_mul_distrib, he, hf, one_mul]
  · intro r e he
    change (∏ i, w i ^ e i) = 1 at he
    change (∏ i, w i ^ (r • e i)) = 1
    simp_rw [zsmul_eq_mul, Int.cast_id, fun i => mul_comm r (e i), zpow_mul]
    rw [prod_zpow, he, one_zpow]

private theorem mem_rel {w : Fin m → ℂ} (hw : ∀ i, ‖w i‖ = 1)
    (e f : Fin m → ℕ) :
    (fun i => (e i : ℤ) - f i) ∈ relations w hw ↔
      (∏ i, w i ^ e i) = ∏ i, w i ^ f i := by
  have hn : (∏ i, w i ^ f i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (unit_ne hw i)
  change (∏ i, w i ^ ((e i : ℤ) - f i)) = 1 ↔ _
  simp_rw [fun i => zpow_sub₀ (unit_ne hw i), zpow_natCast]
  rw [prod_div_distrib, div_eq_one_iff_eq hn]

/-- A finite list of generators controls all the equalities tested by the kernels. -/
private theorem finite_rel (w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    ∃ M : ℕ, ∀ u : Fin m → ℂ, (∀ i, ‖u i‖ = 1) →
      closeRel w u M → ∀ k, closeRel w u k := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (relations w hw)
  let b (q : Fin m → ℤ) (i : Fin m) := max (q i).toNat (-(q i)).toNat
  let M := S.sup fun q => univ.sup (b q)
  refine ⟨M, ?_⟩
  intro u hu hrel
  have hle : relations w hw ≤ relations u hu := by
    rw [← hS, Submodule.span_le]
    intro q hq
    have hm (i : Fin m) : b q i ≤ M :=
      (Finset.le_sup (f := b q) (mem_univ i)).trans
        (Finset.le_sup (f := fun p => univ.sup (b p)) hq)
    let e (i : Fin m) := (q i).toNat
    let f (i : Fin m) := (-(q i)).toNat
    have heq : (fun i => (e i : ℤ) - f i) = q := by
      funext i
      dsimp [e, f]
      omega
    have hmem : q ∈ relations w hw := hS ▸ Submodule.subset_span hq
    change q ∈ relations u hu
    rw [← heq, mem_rel hu e f]
    apply hrel e f (fun i => (le_max_left _ _).trans (hm i))
      (fun i => (le_max_right _ _).trans (hm i))
    exact (mem_rel hw e f).mp (heq.symm ▸ hmem)
  intro _ e f _ _ hef
  exact (mem_rel hu e f).mp (hle ((mem_rel hw e f).mpr hef))

theorem good_iff (a w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    (∃ M, Good a w M) ↔ (∀ M, Pass a w M) := by
  constructor
  · rintro ⟨M, hM⟩ _ n _
    refine hM (fun i => w i ^ n) (fun i => by rw [norm_pow, hw, one_pow]) ?_
    intro e f _ _ hef
    have hexp (k : ℕ) (i : Fin m) : (w i ^ n) ^ k = (w i ^ k) ^ n := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    simp_rw [fun i => hexp (e i) i, fun i => hexp (f i) i]
    rw [prod_pow, prod_pow, hef]
  · intro hpass
    obtain ⟨M, hM⟩ := finite_rel w hw
    refine ⟨M, ?_⟩
    intro u hu hrel
    let orbit : ℕ → Fin m → ℂ := fun n i => w i ^ n
    have hcl : u ∈ closure (Set.range orbit) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n, _, hn⟩ := torus w u hw hu (hM u hu hrel) ε hε 0
      refine ⟨orbit n, ⟨n, rfl⟩, ?_⟩
      rw [dist_comm, dist_pi_lt_iff hε]
      exact fun i => by rw [dist_eq_norm]; exact hn i
    let half : Set (Fin m → ℂ) := {x | 0 ≤ (∑ i, a i * x i).re}
    have hsub : Set.range orbit ⊆ half := by
      rintro _ ⟨n, rfl⟩
      exact hpass n n le_rfl
    have hclosed : IsClosed half := by
      apply isClosed_le continuous_const
      exact Complex.continuous_re.comp (continuous_finsetSum _
        (fun i _ => continuous_const.mul (continuous_apply i)))
    exact closure_minimal hsub hclosed hcl

end AP
