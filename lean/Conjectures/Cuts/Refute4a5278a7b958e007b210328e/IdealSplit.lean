import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.CosTrace
open scoped Classical
open MeasureTheory Set Real
noncomputable section
namespace Shift18.Ideal

def entry (L h : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  if z ∈ D L then (analyticOrderNatAt f z : ℂ)*w L h z else 0

theorem support {L h : ℝ} {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : ∀ z ∈ D L, AnalyticAt ℂ f z)
    (hs : ∀ z ∈ D L, f z = 0 → z ∈ S) :
    Function.support (entry L h f) ⊆ (S : Set ℂ) := by
  intro z hz
  rw [Function.mem_support,entry] at hz
  by_cases hd : z ∈ D L
  · apply hs z hd
    by_contra h
    simp [hd,analyticOrderNatAt, (hf z hd).analyticOrderAt_eq_zero.mpr h] at hz
  · simp [hd] at hz

theorem order_product {U f g : ℂ → ℂ} {z : ℂ} (hU : AnalyticAt ℂ U z)
    (hu : U z ≠ 0) (hf : AnalyticAt ℂ f z) (hff : analyticOrderAt f z ≠ ⊤)
    (hg : AnalyticAt ℂ g z) (hgg : analyticOrderAt g z ≠ ⊤) :
    analyticOrderNatAt (U*f*g) z = analyticOrderNatAt f z + analyticOrderNatAt g z := by
  rw [analyticOrderNatAt,analyticOrderAt_mul (hU.mul hf) hg,analyticOrderAt_mul hU hf,
    hU.analyticOrderAt_eq_zero.mpr hu,zero_add,ENat.toNat_add hff hgg]
  rfl

theorem cos_reg {P B σ : ℝ} (hb : 0 < B) (z : ℂ) :
    AnalyticAt ℂ (cosPart P B σ) z ∧ analyticOrderAt (cosPart P B σ) z ≠ ⊤ := by
  have ha : AnalyticAt ℂ (cosPart P B σ) z := by unfold cosPart;fun_prop
  refine ⟨ha,?_⟩
  by_cases h : cosPart P B σ z = 0
  · intro ht
    have h1 := CosGrid.simple hb h
    simp [analyticOrderNatAt,ht] at h1
  · rw [ha.analyticOrderAt_eq_zero.mpr h]
    exact WithTop.zero_ne_top

theorem cos_support {P B L σ h : ℝ} (hb : 0 < B) (hs : σ ∈ seg) :
    Function.HasFiniteSupport (entry L h (cosPart P B σ)) := by
  apply (Finset.finite_toSet ((CosGrid.s P B).image (fun k => (CosGrid.pt P B σ k : ℂ)))).subset
  apply support (fun z _ => (cos_reg hb z).1)
  intro z hz hh
  obtain ⟨k,rfl⟩ := (CosGrid.zero_iff hb z).mp hh
  have hp : |CosGrid.pt P B σ k| ≤ 7 := by simpa using hz.1
  exact Finset.mem_image.mpr ⟨k,CosGrid.point_mem P B hb hs k hp,rfl⟩

lemma split {P B L σ h : ℝ} (hb : 0 < B) (hs : σ ∈ seg)
    {U f : ℂ → ℂ} {S : Finset ℂ}
    (hu : ∀ z, AnalyticAt ℂ U z ∧ U z ≠ 0)
    (hf : ∀ z ∈ D L, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hsf : ∀ z ∈ D L, f z = 0 → z ∈ S) :
    T L h (U*f*cosPart P B σ) = T L h f + T L h (cosPart P B σ) := by
  have hfin : Function.HasFiniteSupport (entry L h f) :=
    S.finite_toSet.subset (support (fun z hz => (hf z hz).1) hsf)
  have hfin' : Function.HasFiniteSupport (entry L h (cosPart P B σ)) := cos_support hb hs
  have he (z : ℂ) : entry L h (U*f*cosPart P B σ) z =
      entry L h f z + entry L h (cosPart P B σ) z := by
    by_cases hd : z ∈ D L
    · have hc := cos_reg (P := P) (σ := σ) hb z
      simp only [entry,ite_eq_left hd,
        order_product (hu z).1 (hu z).2 (hf z hd).1 (hf z hd).2 hc.1 hc.2,
        Nat.cast_add,add_mul]
    · simp [entry,hd]
  change (∑ᶠ z, entry L h (U*f*cosPart P B σ) z) =
    (∑ᶠ z, entry L h f z) + ∑ᶠ z, entry L h (cosPart P B σ) z
  simp_rw [he]
  exact finsum_add_distrib hfin hfin'

theorem spec (G : ℂ → ℂ) (K : ℕ) (c y σ : ℝ) :
    ideal G K c y σ =
      (fun z => Complex.exp (Complex.I * (SM23.th G y + (b y:ℂ)*z))*2) *
      (fun z => Z ((y:ℂ)+z)) * cosPart (P G c y) (Real.log K - b y) σ := by
  funext z
  simp only [ideal,Pi.mul_apply,cosPart]
  ring

end Shift18.Ideal
