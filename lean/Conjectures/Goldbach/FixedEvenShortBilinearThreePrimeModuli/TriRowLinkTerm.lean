import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriCorr
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneApply
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEntry
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll

/- TriPhase -/
section

/-! Exact initial phases. The two residue identities keep the full
product modulus in the first factor, and use the second factor only when
a common divisor has been removed. -/

namespace Tri
open Slope
noncomputable section

private theorem clear_den {r u : ℕ} (hu : u.Coprime r)
    {x y : ZMod r} (he : x * (u : ZMod r) = y) : x = y * (u : ZMod r)⁻¹ := by
  rw [← he, mul_assoc, ZMod.coe_mul_inv_eq_one _ hu, mul_one]

theorem phaseOne_id {A q s t n y f m : ℕ} (h : ℤ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hn : 0 < n)
    (he : n = y + q*f) (hmn : Nat.ModEq (q*s) (m*n) A)
    (hmy : Nat.ModEq (q*t) (m*y) A) (hc : (s*y).Coprime (n*t)) :
    e ((h:ℝ)*m/((q:ℝ)*s*t)) =
      e ((h:ℝ)*A/((q:ℝ)*s*t*n)) * phaseOne A s t n y f h := by
  let : NeZero (n*t) := ⟨by positivity⟩
  obtain ⟨k,hk,hres⟩ := phase_quotient (p := 1) hq he
    (by simpa only [Nat.one_mul] using hmn : Nat.ModEq (q*s) (m*(1*n)) A)
    (by simpa only [Nat.one_mul] using hmy : Nat.ModEq (q*t) (m*(1*y)) A)
  rw [Nat.one_mul] at hk
  rw [phase_quotient_e h k hq hs ht hn hk, phaseOne_eq,
    ← Nat.cast_mul (α := ℝ) n t, ← phase_char_int]
  congr 2
  rw [← Nat.cast_mul]
  apply clear_den hc
  push_cast at hres ⊢
  linear_combination (h : ZMod (n*t)) * hres

private theorem phaseP_first {A s t p v w j : ℕ} (h k : ℤ)
    (hc : (p*s*w).Coprime (v*t))
    (hres : ((s*w:ℕ) : ZMod (v*t)) * (k : ZMod (v*t)) = ((A*j:ℕ) : ZMod (v*t))) :
    (((h*k:ℤ) : ZMod (v*t)) * (p : ZMod (v*t))⁻¹) =
      (A : ZMod (v*t)) * (h : ZMod (v*t)) * (j : ZMod (v*t)) *
        ((p : ZMod (v*t)) * (s : ZMod (v*t)) * (w : ZMod (v*t)))⁻¹ := by
  have hpc : p.Coprime (v*t) := hc.coprime_mul_right.coprime_mul_right
  have hinv := ZMod.coe_mul_inv_eq_one _ hpc
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  apply clear_den hc
  push_cast at hres ⊢
  linear_combination (h : ZMod (v*t)) * hres +
    ((h : ZMod (v*t)) * (k : ZMod (v*t)) * (s : ZMod (v*t)) * (w : ZMod (v*t))) * hinv

private theorem phaseP_second {A q s t p v m : ℕ} (h k : ℤ)
    (hd : (q*s*t*v).Coprime p) (hk : (m:ℤ)*(p*v:ℕ) - A = (q:ℤ)*s*k) :
    (((h*k:ℤ) : ZMod p) * ((v*t:ℕ) : ZMod p)⁻¹) =
      (-(A : ZMod p)) * (h : ZMod p) *
        ((q : ZMod p) * (s : ZMod p) * (t : ZMod p) * (v : ZMod p))⁻¹ := by
  have hpc : (v*t).Coprime p := hd.coprime_mul_left.mul_left hd.coprime_mul_right.coprime_mul_left
  have hinv := ZMod.coe_mul_inv_eq_one _ hpc
  have hres := congrArg (fun z : ℤ => (z:ZMod p)) hk.symm
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
    zero_mul, mul_zero, zero_sub] at hres
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  apply clear_den hd
  push_cast at hinv ⊢
  linear_combination (h : ZMod p) * hres +
    ((h : ZMod p) * (k : ZMod p) * (q : ZMod p) * (s : ZMod p)) * hinv

theorem phaseP_reduced {A q s t p v w j m : ℕ} (h : ℤ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (hv : 0 < v)
    (he : v = w + q*j) (hmn : Nat.ModEq (q*s) (m*(p*v)) A)
    (hmy : Nat.ModEq (q*t) (m*(p*w)) A) (hc : (p*s*w).Coprime (v*t))
    (hd : (q*s*t*v).Coprime p) :
    e ((h:ℝ)*m/((q:ℝ)*s*t)) =
      e ((h:ℝ)*A/((q:ℝ)*s*t*(p*v))) * phaseP A q s t p v w j h := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero (v*t) := ⟨by positivity⟩
  obtain ⟨k,hk,hres⟩ := phase_quotient hq he hmn hmy
  have hpr : p.Coprime (v*t) := hc.coprime_mul_right.coprime_mul_right
  have hchar := phase_crt hpr (h*k)
  rw [phaseP_first h k hc hres, phaseP_second h k hd hk] at hchar
  rw [phase_quotient_e h k hq hs ht (Nat.mul_pos hp hv) hk, phaseP_eq, ← hchar]
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc (p:ℝ) (v:ℝ)]

theorem phaseP_id {A q s t n y f m p v w j : ℕ} (h : ℤ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hn : 0 < n)
    (he : n = y + q*f) (hmn : Nat.ModEq (q*s) (m*n) A)
    (hmy : Nat.ModEq (q*t) (m*y) A) (hnv : n = p*v) (hyw : y = p*w)
    (hfj : f = p*j) (hc : (p*s*w).Coprime (v*t)) (hd : (q*s*t*v).Coprime p) :
    e ((h:ℝ)*m/((q:ℝ)*s*t)) =
      e ((h:ℝ)*A/((q:ℝ)*s*t*n)) * phaseP A q s t p v w j h := by
  subst hnv hyw hfj
  have hp : 0 < p := Nat.pos_of_mul_pos_right hn
  have hv : 0 < v := Nat.pos_of_mul_pos_left hn
  have he' : v = w + q*j := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [he]
    ring
  simpa only [Nat.cast_mul] using phaseP_reduced h hq hs ht hp hv he' hmn hmy hc hd

end
end Tri

end

/- TriPhaseOsc -/
section

/-! Exact identification of the shifted phase inside the second dispersion. -/

namespace Tri
noncomputable section

theorem goodQ_iff {q p t v w j : ℕ} (he : v = w + q*j) :
    goodQ q p t v j ↔ q.Coprime p ∧ w.Coprime (v*t) := by
  rw [goodQ, phase_residue _ he, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]

theorem osc_eq_phaseP {q p t v w j : ℕ} (A s : ℕ) (h : ℤ)
    (he : v = w + q*j) (hq : q.Coprime p) (hw : w.Coprime (v*t)) :
    osc A q s t p v j h = phaseP A q s t p v w j h := by
  rw [osc, ite_eq_left ((goodQ_iff he).mpr ⟨hq,hw⟩), phaseP_mod A s t p h he]

theorem osc_eq_phaseOne {q t n y j : ℕ} (A s : ℕ) (h : ℤ)
    (he : n = y + q*j) (hy : y.Coprime (n*t)) :
    osc A q s t 1 n j h = phaseOne A s t n y j h := by
  rw [osc_eq_phaseP A s h he q.coprime_one_right hy, phaseP_one]

theorem osc_peel {q t n y E j : ℕ} (A s : ℕ) (h : ℤ)
    (he : n = y + q*(E*j)) (hy : y.Coprime (n*t)) :
    osc (E*A) (E*q) s t 1 n j h = phaseOne A s t n y (E*j) h := by
  have he' : n = y + E*q*j := by rw [mul_comm E q, mul_assoc]; exact he
  rw [osc_eq_phaseOne _ _ _ he' hy, phaseOne_peel, mul_comm E A]

theorem phaseP_norm_le (A q s t p v w j : ℕ) (h : ℤ) :
    ‖phaseP A q s t p v w j h‖ ≤ 1 := by
  unfold phaseP
  split
  · split
    · rename_i hc hp
      let : NeZero (v*t) := ⟨hc.ne'⟩
      let : NeZero p := ⟨hp.ne'⟩
      rw [norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul]
    · simp
  · simp

theorem osc_norm_le (A q s t p v j : ℕ) (h : ℤ) :
    ‖osc A q s t p v j h‖ ≤ 1 := by
  rw [osc]
  split
  · exact phaseP_norm_le ..
  · simp

end
end Tri

end

/- TriPhaseOscId -/
section

/-! The two initial phases give the same cut-off expression when E and p are coprime.
The respective cases use p = 1 or E = 1. -/

namespace Tri
open Slope
noncomputable section

private theorem phase_cancel_factor {E d p : ℕ} (hE : E.Coprime p) (hd : d.Coprime p) :
    (d:ZMod p)⁻¹ = (E:ZMod p) * ((E:ZMod p)*(d:ZMod p))⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← mul_assoc, mul_comm (d:ZMod p), ← Nat.cast_mul, ZMod.coe_mul_inv_eq_one _ (hE.mul_left hd)]

theorem phaseP_peel {q s t p v E : ℕ} (A w j : ℕ) (h : ℤ)
    (hd : (q*s*t*v).Coprime p) (hE : E.Coprime p) :
    phaseP A q s t p v w (E*j) h = phaseP (E*A) (E*q) s t p v w j h := by
  by_cases hc : 0 < v*t
  · by_cases hp : 0 < p
    · let : NeZero (v*t) := ⟨hc.ne'⟩
      let : NeZero p := ⟨hp.ne'⟩
      have hi := phase_cancel_factor hE hd
      simp only [Nat.cast_mul, ← mul_assoc] at hi
      rw [phaseP_eq, phaseP_eq]
      congr 2
      · push_cast
        ring
      · push_cast
        rw [hi]
        ring
    · simp only [phaseP, dite_eq_left hc, dite_eq_right hp]
  · simp only [phaseP, dite_eq_right hc]

theorem osc_id {A q s t n y f m p v w E j : ℕ} (h : ℤ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hn : 0 < n)
    (he : n = y + q*f) (hmn : Nat.ModEq (q*s) (m*n) A)
    (hmy : Nat.ModEq (q*t) (m*y) A) (hnv : n = p*v) (hyw : y = p*w)
    (hfj : f = p*(E*j)) (hc : (p*s*w).Coprime (v*t)) (hd : (q*s*t*v).Coprime p)
    (hE : E.Coprime p) :
    e ((h:ℝ)*m/((q:ℝ)*s*t)) =
      e ((h:ℝ)*A/((q:ℝ)*s*t*n)) * osc (E*A) (E*q) s t p v j h := by
  have hp : 0 < p := Nat.pos_of_mul_pos_right (hnv ▸ hn : 0 < p*v)
  have hev : v = w + E*q*j := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← hnv, he, hyw, hfj]
    ring
  have hqp : q.Coprime p := hd.coprime_mul_right.coprime_mul_right.coprime_mul_right
  rw [phaseP_id h hq hs ht hn he hmn hmy hnv hyw hfj hc hd,
    phaseP_peel A w j h hd hE, osc_eq_phaseP _ _ _ hev (hE.mul_left hqp) hc.coprime_mul_left]

end
end Tri

end

/- TriRowLinkPhase -/
section

/-! The residue selected by the simultaneous congruences has exactly
the phase used in the second dispersion. -/

namespace Tri.RowLink
open Finset
noncomputable section

variable {x D Q U f t q n p s : ℕ}

theorem facts (r : Ready x D Q U f t q n p) :
    q ∈ qset x Q ∧ 0 < n ∧ n = n-q*f + q*f ∧ n.Coprime q ∧ (n-q*f).Coprime (q*t) := by
  classical
  have hm := mem_filter.mp r.mem
  have hm' := mem_product.mp hm.1
  have hy : U ≤ n-q*f := hm.2.1
  have hl := Nat.sub_pos_iff_lt.mp (r.cl.hu.trans_le hy)
  exact ⟨hm'.1, r.cl.hu.trans_le (mem_Ico.mp hm'.2).1,
    (Nat.sub_add_cancel hl.le).symm, hm.2.2.2.2.1, hm.2.2.2.2.2⟩

theorem phase (r : Ready x D Q U f t q n p) (hs : s ∈ sset x D) (hne : s ≠ t)
    (hsc : s.Coprime (p*(n/p))) (h : ℤ) :
    Slope.e ((h:ℝ)*corrRoot x q s t n (n-q*f)/((q:ℝ)*s*t)) =
      Slope.e ((h:ℝ)*(2*x)/((q:ℝ)*s*t*n)) *
        osc (badPart x f p * (2*x)) (badPart x f p * q) s t p (n/p) (shiftPart x f p) h := by
  obtain ⟨hq,hn,he,hnq,hy⟩ := facts r
  have hq0 := Corr.q_pos r.cl.toScale hq
  have hsp := (mem_filter.mp hs).2.1
  have htp := (mem_filter.mp r.cl.ht).2.1
  have hst := (Nat.coprime_primes hsp htp).mpr hne
  have hsn : s.Coprime n := by rwa [← r.dn] at hsc
  have hroot := corrRoot_spec (x:=x) hq0 hsp htp hne he (hnq.mul_right hsn.symm) hy
  have hc : (p*s*((n-q*f)/p)).Coprime (n/p*t) :=
    (r.cv.mul_left ((Nat.coprime_mul_iff_right.mp hsc).2.mul_right hst)).mul_left r.cw
  have hqp : q.Coprime p := by
    rw [r.dn] at hnq
    exact hnq.coprime_mul_right.symm
  have hd : (q*s*t*(n/p)).Coprime p := by
    obtain ⟨hv,ht⟩ := Nat.coprime_mul_iff_left.mp r.cv.symm
    exact ((hqp.mul_left (Nat.coprime_mul_iff_right.mp hsc).1).mul_left ht).mul_left hv
  have hE : (badPart x f p).Coprime p := by
    unfold badPart
    split
    · subst p
      exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    osc_id h hq0 hsp.pos htp.pos hn he hroot.1 hroot.2 r.dn r.dy r.df hc hd hE

private theorem rearrange (b d q s t n A h : ℝ) (hb : 0 < b) (hd : 0 < d) :
    h*A/(q*s*t*n) = h*d/(s*b) * (b*A/(d*q*t*n)) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem weight (r : Ready x D Q U f t q n p) (hs : s ∈ sset x D) (hne : s ≠ t)
    (hsc : s.Coprime (p*(n/p))) (h : ℤ) (R : ℝ) :
    Wh ((h:ℝ)*R/((q:ℝ)*s*t)) *
        Slope.e ((h:ℝ)*corrRoot x q s t n (n-q*f)/((q:ℝ)*s*t)) =
      vWeight (B x D Q U * R / ((D:ℝ)*q*t))
        (B x D Q U * (2*x) / ((D:ℝ)*q*t*(p*(n/p:ℕ)))) (ratio x D Q U s h) *
        osc (badPart x f p * (2*x)) (badPart x f p * q) s t p (n/p) (shiftPart x f p) h := by
  have hb := r.cl.toScale.b_pos
  have hd := r.cl.toScale.d_pos
  have hdv : (p:ℝ)*((n/p:ℕ):ℝ) = n := by exact_mod_cast r.dn.symm
  have h₁ : (h:ℝ)*R/((q:ℝ)*s*t) =
      ratio x D Q U s h * (B x D Q U * R / ((D:ℝ)*q*t)) := by
    simpa only [mul_one, ratio] using rearrange (B x D Q U) D q s t 1 R h hb hd
  have h₂ : (h:ℝ)*(2*x)/((q:ℝ)*s*t*n) =
      ratio x D Q U s h * (B x D Q U * (2*x) / ((D:ℝ)*q*t*n)) :=
    rearrange (B x D Q U) D q s t n (2*x) h hb hd
  rw [phase r hs hne hsc, vWeight, hdv, h₁, h₂]
  exact (mul_assoc _ _ _).symm

end
end Tri.RowLink

end

/- TriRowLinkTerm -/
section

/-! Separate the common factor R/(qDt) before summing over s. -/

namespace Tri.RowLink
open Finset Filter
noncomputable section

variable {x D Q U f t q n p s : ℕ}

def piece (x D Q U f t q n p s : ℕ) (R : ℝ) (a : ℂ) : ℂ :=
  ∑ h ∈ modes x D Q U,
    vWeight (B x D Q U * R / ((D:ℝ)*q*t))
      (B x D Q U * (2*x) / ((D:ℝ)*q*t*(p*(n/p:ℕ)))) (ratio x D Q U s h) *
      (if s.Coprime (p*(n/p)) then
        (a * ((D:ℂ)/s)) *
        osc (badPart x f p * (2*x)) (badPart x f p * q) s t p (n/p) (shiftPart x f p) h
      else 0)

theorem front_eq (x D Q U f t q n p : ℕ) (R : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) :
    front x D Q U (badPart x f p) p t (shiftPart x f p) q (n/p) R S a =
      ∑ s ∈ S.erase t, piece x D Q U f t q n p s R (a s) := by
  rw [front, sum_product]
  rfl

private theorem coeff (D q s t : ℕ) (hd : 0 < D) (R : ℝ) (a w z : ℂ) :
    ((R/((q:ℝ)*D*t):ℝ):ℂ) * (w * ((a*((D:ℂ)/s))*z)) =
      a * (((R/((q:ℝ)*s*t):ℝ):ℂ) * (w*z)) := by
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

private theorem piece_eq (r : Ready x D Q U f t q n p) (hs : s ∈ sset x D) (hne : s ≠ t)
    (hsc : s.Coprime (p*(n/p))) (R : ℝ) (a : ℂ) :
    ((R/((q:ℝ)*D*t):ℝ):ℂ) * piece x D Q U f t q n p s R a =
      a * (((R/((q:ℝ)*s*t):ℝ):ℂ) *
        ∑ h ∈ modes x D Q U, Wh ((h:ℝ)*R/((q:ℝ)*s*t)) *
          Slope.e ((h:ℝ)*corrRoot x q s t n (n-q*f)/((q:ℝ)*s*t))) := by
  simp only [piece, Finset.mul_sum, ite_eq_left hsc]
  apply Finset.sum_congr rfl
  intro h _
  rw [weight r hs hne hsc]
  exact coeff D q s t r.cl.hd R a _ _

theorem term_bound :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U f t q n p s : ℕ} {R : ℝ} {a : ℂ},
      Ready x D Q U f t q n p → ValidR x U R → s ∈ sset x D → s ≠ t → ‖a‖ ≤ 1 →
      ‖a * corr x q s t n (n-q*f) R -
        ((R/((q:ℝ)*D*t):ℝ):ℂ) * piece x D Q U f t q n p s R a‖ ≤ (x:ℝ)^(-15:ℝ) := by
  filter_upwards [corr_expansion] with x hx
  intro D Q U f t q n p s R a r hr hs hne ha
  by_cases hsc : s.Coprime (p*(n/p))
  · obtain ⟨hq,_,he,hnq,hy⟩ := facts r
    have hsn : s.Coprime n := by rwa [← r.dn] at hsc
    have hn := hnq.mul_right hsn.symm
    have hroot := corrRoot_spec (x:=x) (Corr.q_pos r.cl.toScale hq)
      (mem_filter.mp hs).2.1 (mem_filter.mp r.cl.ht).2.1 hne he hn hy
    have herr := hx r.cl.toScale hr hq hs r.cl.ht hne he hn hy hroot.1 hroot.2
    rw [piece_eq r hs hne hsc, ← mul_sub, norm_mul]
    exact (mul_le_mul ha herr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hn : ¬ n.Coprime (q*s) := by
      intro hn
      apply hsc
      rw [← r.dn]
      exact (Nat.coprime_mul_iff_right.mp hn).2.symm
    simp only [piece, ite_eq_right hsc, corr, row, ite_eq_right hn, mul_zero, zero_mul,
      sum_const_zero, sub_zero, norm_zero]
    positivity

end
end Tri.RowLink

end
