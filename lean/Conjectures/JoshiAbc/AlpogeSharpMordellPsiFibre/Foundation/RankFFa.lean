import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFPlaces

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFa at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

namespace FFaAux

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-- the m-th tensor power of dt -/
def dtm (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (m : ℕ) : TensorPower K m (KaehlerDifferential k K) :=
  PiTensorProduct.tprod K (fun _ : Fin m => KaehlerDifferential.D k K (tt k K))

lemma dtm_ne (hS : FFSetting k K) (m : ℕ) : dtm k K m ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hS.dt_ne
  let μ := (MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap (fun _ : Fin m => φ)
  intro h
  have h1 : PiTensorProduct.lift μ (dtm k K m) = 1 := by
    simp [dtm, μ, hφ]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- h maps to h (dt)^m -/
def Phi (m : ℕ) : K →ₗ[k] TensorPower K m (KaehlerDifferential k K) where
  toFun h := h • dtm k K m
  map_add' a b := add_smul a b _
  map_smul' c a := by
    rw [RingHom.id_apply, Algebra.smul_def, mul_smul, algebraMap_smul]

lemma Phi_apply (m : ℕ) (h : K) : Phi (k := k) (K := K) m h = h • dtm k K m := rfl

lemma Phi_injective (hS : FFSetting k K) (m : ℕ) : Function.Injective (Phi (k := k) (K := K) m) := by
  intro a b hab
  rw [Phi_apply, Phi_apply] at hab
  have : (a - b) • dtm k K m = 0 := by rw [sub_smul, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (dtm_ne hS m))

lemma tprod_smul_dt (m : ℕ) (a : Fin m → K) :
    PiTensorProduct.tprod K (fun j => a j • KaehlerDifferential.D k K (tt k K)) = (∏ j, a j) • dtm k K m := by
  rw [dtm, MultilinearMap.map_smul_univ]
  rfl

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma mem_lineR_iff (R : ValuationSubring K) (hR : ∀ c : k, algebraMap k K c ∈ R) (a h : K) :
    h ∈ lineR k K R hR a ↔ a⁻¹ * h ∈ R := Iff.rfl

/-- the generating set of the R-term of ffPluri -/
def gset (k K : Type) [Field k] [Field K] [Algebra k K] (m : ℕ) (R : ValuationSubring K) :
    Set (TensorPower K m (KaehlerDifferential k K)) :=
  {ω | ∃ c ∈ R, ∃ u : Fin m → K, (∀ j, u j ∈ R) ∧
    ω = c • PiTensorProduct.tprod K (fun j => KaehlerDifferential.D k K (u j))}

lemma span_le_range (hS : FFSetting k K) (m : ℕ) (R : ValuationSubring K) :
    Submodule.span k (gset k K m R) ≤ LinearMap.range (Phi (k := k) (K := K) m) := by
  rw [Submodule.span_le]
  rintro _ ⟨c, -, u, -, rfl⟩
  choose a ha using fun j => FFP_span_dt hS (KaehlerDifferential.D k K (u j))
  refine ⟨c * ∏ j, a j, ?_⟩
  rw [Phi_apply]
  simp_rw [ha]
  rw [tprod_smul_dt, smul_smul]

lemma span_le_place (hS : FFSetting k K) (m : ℕ) (R : ValuationSubring K) (hR : IsPlace k K R) :
    Submodule.span k (gset k K m R) ≤
      (lineR k K R hR.1 (wR k K R ^ m)).map (Phi (k := k) (K := K) m) := by
  rw [Submodule.span_le]
  rintro _ ⟨c, hc, u, hu, rfl⟩
  obtain ⟨hpi, hgen, hdw, hw0⟩ := FFP_piR hS R hR
  choose r hr hru using fun j => hgen (u j) (hu j)
  refine ⟨c * (∏ j, r j) * wR k K R ^ m, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_lineR_iff, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw0), mul_one]
    exact mul_mem hc (prod_mem fun j _ => hr j)
  · rw [Phi_apply]
    simp_rw [hru, hdw, smul_smul]
    rw [tprod_smul_dt, smul_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_assoc]

lemma Phi_mem_place (hS : FFSetting k K) (m : ℕ) (R : ValuationSubring K) (hR : IsPlace k K R) (h : K)
    (hh : h ∈ lineR k K R hR.1 (wR k K R ^ m)) :
    Phi (k := k) (K := K) m h ∈ Submodule.span k (gset k K m R) := by
  obtain ⟨hpi, -, hdw, hw0⟩ := FFP_piR hS R hR
  apply Submodule.subset_span
  refine ⟨(wR k K R ^ m)⁻¹ * h, hh, fun _ => piR k K R, fun _ => hpi, ?_⟩
  change h • dtm k K m = _ • PiTensorProduct.tprod K (fun _ : Fin m => KaehlerDifferential.D k K (piR k K R))
  rw [hdw, tprod_smul_dt, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw0), one_mul]

lemma Phi_mem_any (m : ℕ) (h : K) :
    Phi (k := k) (K := K) m h ∈ Submodule.span k (gset k K m ⊤) := by
  apply Submodule.subset_span
  refine ⟨h, ValuationSubring.mem_top _, fun _ => tt k K, fun _ => ValuationSubring.mem_top _, ?_⟩
  rfl

theorem ffPluri_eq (hS : FFSetting k K) (m : ℕ) :
    ffPluri k K m = (Mm k K m ⊓ Nm k K m).map (Phi (k := k) (K := K) m) := by
  ext ω
  constructor
  · intro hω
    have hmem : ∀ R : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R) →
        ω ∈ Submodule.span k (gset k K m R) := by
      intro R hR
      have := (Submodule.mem_iInf _).mp hω R
      exact (Submodule.mem_iInf _).mp this hR
    obtain ⟨h, rfl⟩ := span_le_range hS m ⊤ (hmem ⊤ fun a => ValuationSubring.mem_top _)
    have hline : ∀ R (hR : IsPlace k K R), h ∈ lineR k K R hR.1 (wR k K R ^ m) := by
      intro R hR
      obtain ⟨h', hh', he⟩ := span_le_place hS m R hR (hmem R hR.1)
      rwa [← Phi_injective hS m he]
    refine ⟨h, Submodule.mem_inf.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [Mm, Submodule.mem_iInf, zpow_natCast]
      exact fun R hR _ => hline R hR
    · simp only [Nm, Submodule.mem_iInf, zpow_natCast]
      exact fun R hR _ => hline R hR
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hM, hN⟩ := Submodule.mem_inf.mp hh
    simp only [Mm, Nm, Submodule.mem_iInf, zpow_natCast] at hM hN
    simp only [ffPluri, Submodule.mem_iInf]
    intro R hR
    by_cases htop : R = ⊤
    · subst htop
      exact Phi_mem_any m h
    · have hP : IsPlace k K R := ⟨hR, htop⟩
      by_cases ht : tt k K ∈ R
      · exact Phi_mem_place hS m R hP h (hM R hP ht)
      · exact Phi_mem_place hS m R hP h (hN R hP ht)

end FFaAux

open FFaAux in
theorem FFa {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (hS : FFSetting k K) (m : ℕ) (_hm : 0 < m) :
    Module.finrank k (ffPluri k K m) = Module.finrank k ↥(Mm k K m ⊓ Nm k K m) := by
  rw [ffPluri_eq hS m]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Phi_injective hS m) _)).symm


end

end PsiFibrePluriRank
