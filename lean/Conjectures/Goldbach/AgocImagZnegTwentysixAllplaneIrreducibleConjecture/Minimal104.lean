import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Block104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

variable {z x : R} {a : Bool}

theorem minimal_piece (hi : Rich L I) (hn : I ≠ 1) (hc : cl I ∈ neutral a) :
    ∃ J, J ∣ I ∧ J ≠ 1 ∧ cl J ∈ neutral a ∧
      ∀ K, K ∣ J → K ≠ 1 → K ≠ J → cl K ∉ neutral a := by
  let F := (ball (mass I)).filter (fun J => J ∣ I ∧ J ≠ 1 ∧ cl J ∈ neutral a)
  have mem {J : Idl} (hd : J ∣ I) (hne : J ≠ 1) (hg : cl J ∈ neutral a) : J ∈ F :=
    mem_filter.mpr ⟨(mem_ball (mass_pos hi.1.1).le).mpr
      ⟨ne_zero_of_dvd_ne_zero hi.1.1 hd,mass_le hd hi.1.1⟩,hd,hne,hg⟩
  obtain ⟨J,hj,hmin⟩ := exists_min_image F (fun J => J.absNorm) ⟨I,mem (dvd_refl _) hn hc⟩
  obtain ⟨hd,he,hh⟩ := (mem_filter.mp hj).2
  refine ⟨J,hd,he,hh,?_⟩
  intro K hk hne hkj hcl
  have hm := hmin K (mem (dvd_trans hk hd) hne hcl)
  have hz := ne_zero_of_dvd_ne_zero hi.1.1 hd
  exact hkj (equal_norm_dvd hk (ne_zero_of_dvd_ne_zero hz hk)
    ((norm_le_of_dvd hk hz).antisymm hm))

namespace Stage
variable (S : Stage z B)

theorem low_primes (hx : x ∈ S.simple L 1325) :
    (¬ ram^2 ∣ prin x) ∧ (¬ ram ∣ prin (z-x)) ∧
    ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ L → (¬p ∣ prin x) ∧ (¬p ∣ prin (z-x)) := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂,h₃⟩ := S.small x (mem_pool.mp hx).2
  refine ⟨h₁,h₂,fun p hp hn he => ?_⟩
  rcases le_or_gt (ell p) B with hb|hb
  · exact h₃ p hp hn hb
  have hq := mem_band.mpr ⟨hp,hb,he⟩
  have hm := hx' p (mem_union_left _ hq)
  rwa [hit_restrict hq,mark_iff,not_or] at hm

theorem avoids (hx : x ∈ S.simple L 1325) (hj : j ∈ Ico 250 1325)
    (hp : p ∈ fresh L j) : ¬hit z L p x := by
  apply (mem_filter.mp hx).2 p
  refine mem_union_right _ (mem_biUnion.mpr ⟨j,hj,?_⟩)
  rwa [clean_one]

theorem allowed (hl : 0 < L) (hx : x ∈ S.simple L 1325) (hi : Rich L I)
    (he : red I x = red I (anchor z a)) (p : Idl) (hp : p ∈ poolP L) (hd : p ∣ I) :
    start a ≤ bucket L p ∧ cl p ∉ neutral a := by
  have hr := red_lower (Ideal.dvd_iff_le.mp hd) he
  obtain ⟨hp₁,hp₂,_⟩ := mem_band.mp hp
  have hj := bucket_min hl hp₂
  have hu : bucket L p < 1325 := by
    have h₁ := ((bucket_eq hl hp₂ _).mp rfl).1
    have h₂ := (ell_mono hd hi.1.1).trans hi.2
    have h₃ : (bucket L p:ℝ) * L < 1325 * L := by linarith
    exact_mod_cast (mul_lt_mul_iff_left₀ hl).mp h₃
  have hq : p ∈ qBand L (bucket L p) := mem_band.mpr ⟨hp₁,(bucket_eq hl hp₂ _).mp rfl⟩
  have hav := S.avoids (p := p) hx (mem_Ico.mpr ⟨hj,hu⟩)
  cases a
  · refine ⟨hj,?_⟩
    intro hc
    have heq : cl p = 1 := by simpa only [neutral,Bool.false_eq_true,ite_false,mem_singleton] using hc
    have hh := hav (mem_filter.mpr ⟨hq,Or.inr (heq.symm ▸ neutral_one true)⟩)
    exact hh (Or.inr ⟨Or.inr heq,by simpa [anchor] using hr⟩)
  have hz : red p x = 0 := by simpa [anchor] using hr
  have hn : ¬(bucket L p < 310 ∨ cl p ∈ neutral true) :=
    fun he => hav (mem_filter.mpr ⟨hq,he⟩) (Or.inl hz)
  exact ⟨le_of_not_gt (not_or.mp hn).1,(not_or.mp hn).2⟩

theorem impossible (hl : 0 < L) (hx : x ∈ S.simple L 1325) (hb : x ∉ S.bad L a)
    (hi : Rich L I) (hn : I ≠ 1) (hc : cl I ∈ neutral a)
    (he : red I x = red I (anchor z a)) : False := by
  obtain ⟨J,hd,hj,hg,hm⟩ := minimal_piece hi hn hc
  have hj' := hi.dvd hd
  have hr := red_lower (Ideal.dvd_iff_le.mp hd) he
  exact hb (S.covered hl hx ⟨hj',S.allowed hl hx hj' hr,hm⟩ hj hg hr)

end Stage

end Disc104.Fine
end
