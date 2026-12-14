import Conjectures.Erdos.P708.Part033
import Conjectures.Erdos.P708.Part034

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- MertensMoment.lean
section
namespace Erdos708.ProductClock.Moment
open Finset Erdos708.FloorKernels Erdos708.Buchstab
open scoped ArithmeticFunction
theorem mertens_limit {a : ℕ → ℝ} {κ γ : ℝ} (hc : EulerValue κ) (hγ : 0 ≤ γ)
    (ha : Weights a) (C : FloorCertificate Real.log γ) (H : Elementary a Real.log) :
    MertensLimit κ := by
  have he : a = fun n => Λ n := funext ha
  subst a
  intro ε hε
  obtain ⟨y,hy⟩ := Mertens.normalized_of_floors hc hγ H.mass (fun _ => C.first_bound H) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt y
  refine ⟨N,fun n hn => ?_⟩
  have h := hy n (hN.le.trans (by exact_mod_cast hn))
  have heq : (range (n+1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_range,mem_Icc]
    constructor
    · exact fun hp => ⟨⟨hp.2.one_le,Nat.le_of_lt_succ hp.1⟩,hp.2⟩
    · exact fun hp => ⟨Nat.lt_succ_of_le hp.1.2,hp.2⟩
  rw [density_prod,heq]
  simpa only [Nat.floor_natCast,one_div] using h
theorem identified_from_floors {a : ℕ → ℝ} {κ γ : ℝ} (hc : EulerValue κ)
    (hk : 0 < κ) (heq : Real.log κ = -γ) (hγ : 0 ≤ γ)
    (ha : Weights a) (C : FloorCertificate Real.log γ) (H : Elementary a Real.log)
    (ht : Truncation a) : Cancel.Identified a γ :=
  identify hk heq (mertens_limit hc hγ ha C H) ht
end Erdos708.ProductClock.Moment
end

-- MomentActual.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Erdos708.Buchstab ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section
variable {a R : ℕ → ℝ} {κ γ : ℝ}
theorem elementary_schedule (C : FloorCertificate Real.log γ)
    (H : Elementary a Real.log) (W : Weights a)
    (hg : 0 ≤ γ) (hk : 0 < κ) (hk' : Real.log κ = -γ) (hc : EulerValue κ)
    (D : RampData a κ γ R) :
    Schedule Real.log κ (Signed a γ) (trajectory a γ R) :=
  (of_mertens C H W hk hk' (mertens_limit hc hg W C H)).schedule D
theorem actual_schedule (C : FloorCertificate Real.log γ)
    (hm : MassBound (fun n => Λ n) 1.4)
    (hg : 0 ≤ γ) (hk : 0 < κ) (hk' : Real.log κ = -γ) (hc : EulerValue κ)
    (D : RampData (fun n => Λ n) κ γ R) :
    Schedule Real.log κ (Signed (fun n => Λ n) γ) (trajectory (fun n => Λ n) γ R) :=
  elementary_schedule C (real_elementary (fun _ ↦ vonMangoldt_nonneg)
    (fun _ _ ↦ vonMangoldt_sum) hm) (fun _ ↦ rfl) hg hk hk' hc D
end
end Erdos708.ProductClock.Moment
end
