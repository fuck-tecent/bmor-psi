import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig

/- TriTargetDefs -/
section

/-! Factor the outer modulus as s q with q = b c e. -/
open Finset
namespace Tri
noncomputable section

abbrev Ind := ℕ × ℕ × ℕ
def modQ (z : Ind) := z.1*z.2.1*z.2.2
def triples (x D Q A B E F : ℕ) : Finset Ind :=
  (primes A B ×ˢ primes E F ×ˢ Icc 1 (2*x)).filter fun z =>
    D < z.1 ∧ z.1 < z.2.1 ∧ height x z.2.2 ≤ 27/1000 ∧ modQ z ∈ qset x Q

def raw (x D Q A B E F : ℕ) (wt : ℕ → ℝ) (g : ℕ → ℂ) : ℂ :=
  ∑ s ∈ primes D (2*D), ∑ b ∈ primes A B, ∑ c ∈ primes E F, ∑ e ∈ Icc 1 (2*x),
    if s < b ∧ b < c ∧ height x e ≤ 27/1000 ∧ Q ≤ b*c*e ∧ b*c*e < 2*Q ∧
      Nat.Coprime (s*b*c*e) (2*x) then (wt e:ℂ) * g (s*b*c*e) else 0

def lower (x D Q A B E F : ℕ) (wt : ℕ → ℝ) (g : ℕ → ℂ) : ℂ :=
  ∑ z ∈ triples x D Q A B E F, ∑ s ∈ sset x D,
    if s < z.1 then (wt z.2.2:ℂ) * g (modQ z*s) else 0

def finalSum (x D Q U y A B E F : ℕ) (wt b c : ℕ → ℝ) : ℂ :=
  raw x D Q A B E F wt (fun q => region x y U b c (delta x q))

end
end Tri

end

/- TriTriples -/
section

/-! The two ordered primes are the smallest and largest prime divisors
at least D. This recovers the triple from its modulus and also rules out
a common factor with any prime below the lower cut. -/

namespace Tri
open Finset

variable {x D Q U A B E F : ℕ} {z z' : Ind}

private theorem triple_primes (hz : z ∈ triples x D Q A B E F) :
    z.1.Prime ∧ z.2.1.Prime ∧ 0 < z.2.2 := by
  obtain ⟨hb,hce⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hc,he⟩ := mem_product.mp hce
  exact ⟨(mem_filter.mp hb).2,(mem_filter.mp hc).2,(mem_Icc.mp he).1⟩

private theorem triple_small (hs : Scale x D Q U) (hz : z ∈ triples x D Q A B E F) :
    z.2.2 < D := by
  have hx : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x from hs.hx)
  have he := (triple_primes hz).2.2
  have ht : height x z.2.2 ≤ 27/1000 := (mem_filter.mp hz).2.2.2.1
  have he' : (z.2.2:ℝ) ≤ (x:ℝ)^(27/1000:ℝ) := by
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr he) (by positivity)).mp
    rw [Real.log_rpow (by positivity)]
    exact (div_le_iff₀ (Real.log_pos hx)).mp ht
  have hd := Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num : (27/1000:ℝ) < 0.14868)
  exact_mod_cast (he'.trans_lt hd).trans_le hs.dlo

private theorem triple_range (hs : Scale x D Q U) (hz : z ∈ triples x D Q A B E F)
    {p : ℕ} (hp : p.Prime) (hD : D ≤ p) (hd : p ∣ modQ z) :
    z.1 ≤ p ∧ p ≤ z.2.1 := by
  obtain ⟨hb,hc,he⟩ := triple_primes hz
  have hbc := (mem_filter.mp hz).2.2.1
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hb).mp h]
      exact ⟨le_rfl,hbc.le⟩
    · rw [(Nat.prime_dvd_prime_iff_eq hp hc).mp h]
      exact ⟨hbc.le,le_rfl⟩
  · exact False.elim ((triple_small hs hz).not_ge (hD.trans (Nat.le_of_dvd he h)))

private theorem triple_order (hs : Scale x D Q U) (hz : z ∈ triples x D Q A B E F)
    (hz' : z' ∈ triples x D Q A B E F) (heq : modQ z = modQ z') :
    z'.1 ≤ z.1 ∧ z.2.1 ≤ z'.2.1 := by
  obtain ⟨hb,hc,_⟩ := triple_primes hz
  obtain ⟨hDb,hbc,_⟩ := (mem_filter.mp hz).2
  have h₁ : z.1 ∣ modQ z' := heq ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ : z.2.1 ∣ modQ z' := heq ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact ⟨(triple_range hs hz' hb hDb.le h₁).1,
    (triple_range hs hz' hc (hDb.trans hbc).le h₂).2⟩

theorem modQ_inj (hs : Scale x D Q U) :
    Set.InjOn modQ (triples x D Q A B E F) := by
  intro z hz z' hz' heq
  obtain ⟨h₁,h₂⟩ := triple_order hs hz hz' heq
  obtain ⟨h₃,h₄⟩ := triple_order hs hz' hz heq.symm
  have hb := le_antisymm h₃ h₁
  have hc := le_antisymm h₂ h₄
  obtain ⟨hb',hc',_⟩ := triple_primes hz
  refine Prod.ext hb (Prod.ext hc ?_)
  unfold modQ at heq
  rw [← hb, ← hc] at heq
  exact Nat.mul_left_cancel (Nat.mul_pos hb'.pos hc'.pos) heq

theorem lower_bound {x D Q U y A B E F : ℕ} {wt b c : ℕ → ℝ}
    (hs : Scale x D Q U) (hw : ∀ e, |wt e| ≤ 1)
    (h : JointAt x D Q U y 30 b c (fun q s => delta x (q*s))) :
    ‖lower x D Q A B E F wt (fun q => region x y U b c (delta x q))‖ ≤
      (x:ℝ)/(L x)^30 := by
  let Z := triples x D Q A B E F
  let T := Z.image modQ
  let g : ℕ → Ind := Function.invFunOn modQ Z
  have hinj : Set.InjOn modQ Z := modQ_inj hs
  have hrec {u : Ind} (hu : u ∈ Z) : g (modQ u) = u :=
    hinj.leftInvOn_invFunOn hu
  have hsub : T ⊆ qset x Q := image_subset_iff.mpr fun _ hz => (mem_filter.mp hz).2.2.2.2
  have hwt (q : ℕ) (_ : q ∈ T) : ‖(wt (g q).2.2:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw _
  have hcut (q : ℕ) (hq : q ∈ T) : (g q).1 ≤ q := by
    have hpos := hs.hq.trans_le (mem_Ico.mp (mem_filter.mp (hsub hq)).1).1
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    rw [hrec hu]
    exact Nat.le_of_dvd hpos (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hcop (q : ℕ) (hq : q ∈ T) (s : ℕ) (hs' : s ∈ sset x D) (hsc : s < (g q).1) :
      q.Coprime s := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    rw [hrec hu] at hsc
    obtain ⟨hI, hsp, _⟩ := mem_filter.mp hs'
    refine (hsp.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    exact hsc.not_ge (triple_range hs hu hsp (mem_Ico.mp hI).1 hd).1
  have hh := h T hsub (fun q => wt (g q).2.2) (fun q => (g q).1) hwt hcut hcop
  dsimp only [T] at hh
  rw [sum_image hinj] at hh
  refine le_trans (le_of_eq (congrArg norm ?_)) hh
  refine sum_congr rfl fun u hu => ?_
  rw [hrec hu]

end Tri

end
