import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.PostgrhDirichletCharAndBakerHarman

open scoped Classical BigOperators
namespace GouRatioBounds
noncomputable section

def GRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z=0 → z.re=1/2

theorem primitive_nontrivial {q:ℕ} [NeZero q] (hq:1<q)
    {χ:DirichletCharacter ℂ q} (hp:χ.IsPrimitive) : χ ≠ 1 := by
  intro he
  have hc : χ.conductor=q := hp
  rw [he, DirichletCharacter.conductor_one] at hc
  omega

theorem ratio_term_bound (hGRH:GRH) {η δ:ℝ} (hη:0<η) (hη4:η≤1/4) (hδ:0<δ) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ χ:DirichletCharacter ℂ q,
      χ.IsPrimitive → ∀ a b s t:ℂ, 1/8≤a.re → 1/8≤b.re →
      s.re=1/2+η → t.re=1/2+η →
      ‖χ.LFunction a * χ⁻¹.LFunction b / (χ.LFunction s * χ⁻¹.LFunction t)‖ ≤
        256*K^2*(q:ℝ)^2*‖a‖*‖b‖*((q:ℝ)*(2+|s.im|))^δ*((q:ℝ)*(2+|t.im|))^δ := by
  obtain ⟨K,hK,hInv⟩ := PgdcBh.prim_pointwise hGRH hη hη4 hδ
  refine ⟨K,hK,?_⟩
  intro q _ hq χ hp a b s t ha hb hs ht
  have hχ : χ≠1 := primitive_nontrivial (by omega) hp
  have hχi : χ⁻¹≠1 := by
    intro hi
    apply hχ
    have hh := congrArg (fun ξ : DirichletCharacter ℂ q => ξ⁻¹) hi
    simpa using hh
  have hla := GoldbachDensityProgression.nonprincipal_LFunction_norm_le_on_strip χ hχ a ha
  have hlb := GoldbachDensityProgression.nonprincipal_LFunction_norm_le_on_strip χ⁻¹ hχi b hb
  have his := hInv q χ s.im hq hp
  have hit := hInv q χ⁻¹ t.im hq hp.inv
  have hse : SingleModulusHybrid.lineS η s.im=s := by
    apply Complex.ext <;> simp [SingleModulusHybrid.lineS, hs]
  have hte : SingleModulusHybrid.lineS η t.im=t := by
    apply Complex.ext <;> simp [SingleModulusHybrid.lineS, ht]
  rw [hse] at his
  rw [hte] at hit
  calc
    _ = ‖χ.LFunction a‖*‖χ⁻¹.LFunction b‖*‖(χ.LFunction s)⁻¹‖*‖(χ⁻¹.LFunction t)⁻¹‖ := by
      simp only [norm_div, norm_mul, norm_inv]; ring
    _ ≤ (16*(q:ℝ)*‖a‖)*(16*(q:ℝ)*‖b‖)*
        (K*((q:ℝ)*(2+|s.im|))^δ)*(K*((q:ℝ)*(2+|t.im|))^δ) := by
      gcongr
    _ = _ := by ring

def prim (q:ℕ) [NeZero q] := Finset.univ.filter
  (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive)

theorem prim_card_le (q:ℕ) [NeZero q] : (prim q).card ≤ q := by
  have hc : (prim q).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
  have he : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [he] at hc
  exact hc.trans (Nat.totient_le q)

theorem normalized_ratio_bound (hGRH:GRH) {η δ:ℝ} (hη:0<η) (hη4:η≤1/4) (hδ:0<δ) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ a b s t:ℂ,
      1/8≤a.re → 1/8≤b.re → s.re=1/2+η → t.re=1/2+η →
      ‖∑ χ ∈ prim q, χ.LFunction a * χ⁻¹.LFunction b /
        (χ.LFunction s * χ⁻¹.LFunction t)‖ / q ≤
        256*K^2*(q:ℝ)^2*‖a‖*‖b‖*((q:ℝ)*(2+|s.im|))^δ*((q:ℝ)*(2+|t.im|))^δ := by
  obtain ⟨K,hK,hT⟩ := ratio_term_bound hGRH hη hη4 hδ
  refine ⟨K,hK,?_⟩
  intro q _ hq a b s t ha hb hs ht
  have hq0 : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  apply (div_le_iff₀ hq0).mpr
  let B := 256*K^2*(q:ℝ)^2*‖a‖*‖b‖*((q:ℝ)*(2+|s.im|))^δ*((q:ℝ)*(2+|t.im|))^δ
  have hB : 0≤B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ χ ∈ prim q, ‖χ.LFunction a * χ⁻¹.LFunction b /
        (χ.LFunction s * χ⁻¹.LFunction t)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ prim q, B := by
      apply Finset.sum_le_sum
      intro χ hc
      exact hT q hq χ (Finset.mem_filter.mp hc).2 a b s t ha hb hs ht
    _ = ((prim q).card:ℝ)*B := by simp
    _ ≤ (q:ℝ)*B := mul_le_mul_of_nonneg_right (by exact_mod_cast prim_card_le q) hB
    _ = _ := by ring

end
end GouRatioBounds
