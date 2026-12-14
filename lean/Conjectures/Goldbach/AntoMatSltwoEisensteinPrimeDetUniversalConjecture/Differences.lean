import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Assemble
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Main
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23PrimePowers

/-!
# Prime differences at prescribed quadratic values

The two analytic inputs concerning primes are the existing major
estimate in a totally complex field with finitely many units and the
second moment on a finite torsion grid.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {κ C δ : ℝ}

lemma projected (ha : MajorEstimate K c κ) (hp : PrimePowerBound K c) :
    ∀ᶠ X : ℕ in atTop, Approx m κ c X (scale 100 X) := by
  filter_upwards [eventual_prime_approx ha hp 101 501,expand_scale 100 m] with X hX h
  intro r hr t ht
  obtain ⟨hr₀,hr₁⟩ := mem_centers.mp hr
  exact hX r (mem_centers.mpr ⟨hr₀,hr₁.trans h⟩) t
    (ht.trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)))

lemma primes_input :
    ∃ (κ : ℝ) (c : ℤ), 0 < κ ∧ MajorEstimate K c κ ∧ PrimePowerBound K c := by
  obtain ⟨n,hn⟩ := exists_nat_gt (geoConst K + 2)
  have hc : geoConst K + 2 ≤ |((n:ℤ):ℝ)| := by rw [Int.cast_natCast]; exact hn.le.trans (le_abs_self _)
  let : Finite (𝓞 K)ˣ := finiteUnits
  exact ⟨(dedekindZeta_residue K)⁻¹,n,inv_pos.mpr (dedekindZeta_residue_pos K),
    N23Main.major K hc,NP.prime_power_estimate (by linarith)⟩

theorem differences : primeDifferences := by
  obtain ⟨κ,c,hk,ha,hp⟩ := primes_input
  obtain ⟨δ,hδ,hb⟩ := band_lower c
  obtain ⟨C,hC,hpw⟩ := pSum_parseval_bound K c
  let τ := δ/8/(9*weylC)
  let ε := min 1 (δ/18)
  have hw := weylC_pos
  have ht : 0 < τ := by unfold τ;positivity
  have ht' : 9*weylC*τ ≤ δ/8 := by unfold τ;exact le_of_eq (by field_simp)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε' : ε ≤ 1 := min_le_left _ _
  have hd : 18*ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<18)).mp (min_le_right _ _)
  obtain ⟨W,he,hW⟩ := ((light_tail ht).and (eventually_ge_atTop (81^16))).exists
  refine ⟨W,?_⟩
  intro f hf
  obtain ⟨D,hD,hD'⟩ := short_aspect f hε
  have hgr := grow hD
  obtain ⟨Y,hr,h₁,h₂,h₃,h₄⟩ := ((get_regime f hD).and
    ((hgr.eventually (projected (m:=f.m) ha hp)).and ((hgr.eventually hb).and
    ((hgr.eventually hpw).and (hgr.eventually (small_errors f.m hf.1 hk hδ C)))))).exists
  obtain ⟨P,hg⟩ := grid_exists (D*(Y*Y)) (scale 100 (D*(Y*Y)))
  have hp' := h₃ P hg.large
  rw [deg_eq,rankTwo,mul_assoc C] at hp'
  exact soluble hr hf hW hg hk rfl h₁ hC hp' (he f.m _ hf.2.1) ht ht' hε hε' hd
    (hD' Y hr.ypos) (h₂ P hg.large) h₄

end SLEis
end
