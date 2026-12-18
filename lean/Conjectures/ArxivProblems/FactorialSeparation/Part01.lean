import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Mathlib
import Mathlib.Data.Nat.NthRoot.Defs

namespace FactorialSeparation
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
noncomputable section

lemma root_nonzero {u : Qbar} {B : ℕ} (hb : 0 < B) (hu : u^2=(B:Qbar)) : u ≠ 0 := by
  rintro rfl
  have h : (B:Qbar) = 0 := hu.symm.trans (by simp)
  exact (by exact_mod_cast (show B ≠ 0 by omega) : (B:Qbar) ≠ 0) h

lemma pairOrbit {B C : ℕ} {u v : Qbar} (hb : 0 < B) (hc : 0 < C) (hne : B ≠ C)
    (hu : u^2 = (B : Qbar)) (hv : v^2 = (C : Qbar)) (w : Qbar) :
    ∃ R : Finset Qbar, (v+u)/(v-u) ∈ R ∧ R.card ≤ 2 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (v+u)/(v-u)
  let R : Finset Qbar := {t,t⁻¹}
  have uv : u ≠ v := by
    intro h
    rw [h, hv] at hu
    exact hne (by exact_mod_cast hu.symm)
  have uv' : v ≠ -u := by
    intro h
    rw [h, neg_sq, hu] at hv
    exact hne (by exact_mod_cast hv)
  have hvu : v-u ≠ 0 := sub_ne_zero.mpr uv.symm
  have hvu' : v+u ≠ 0 := by
    intro h
    exact uv' (eq_neg_of_add_eq_zero_left h)
  have h0 : t ≠ 0 := div_ne_zero hvu' hvu
  have h1 : t ≠ 1 := by
    intro h
    have e := (div_eq_iff hvu).1 h
    have hu0 : u = 0 := by linear_combination e / 2
    exact root_nonzero hb hu hu0
  have hm : t ≠ -1 := by
    intro h
    have e := (div_eq_iff hvu).1 h
    have hv0 : v = 0 := by linear_combination e / 2
    exact root_nonzero hc hv hv0
  have cardR : R.card ≤ 2 := (card_insert_le t {t⁻¹}).trans (by simp)
  have invR (z : Qbar) (hz : z ∈ R) : z⁻¹ ∈ R := by
    simp [R] at hz ⊢
    rcases hz with rfl|rfl <;> simp
  refine ⟨R, by simp [R,t], cardR, ?_, ?_⟩
  · intro z hz σ
    have huv : (σ u)^2 = u^2 := by rw [← map_pow, hu, map_natCast]
    have hvv : (σ v)^2 = v^2 := by rw [← map_pow, hv, map_natCast]
    have hσ : σ t ∈ R := by
      simp only [t, R, mem_insert, mem_singleton, map_div₀, map_add, map_sub, inv_div]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 huv with h₁|h₁ <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hvv with h₂|h₂
      · exact Or.inl (by rw [h₁,h₂])
      · exact Or.inr (by rw [h₁,h₂, show -v + u = -(v-u) by ring, show -v-u = -(v+u) by ring, neg_div_neg_eq])
      · exact Or.inr (by rw [h₁,h₂]; ring_nf)
      · exact Or.inl (by rw [h₁,h₂, show -v + -u = -(v+u) by ring, show -v- -u = -(v-u) by ring, neg_div_neg_eq])
    have hσz : σ z ∈ R := by
      simp [R] at hz
      rcases hz with rfl|rfl
      · exact hσ
      · rw [map_inv₀]
        exact invR _ hσ
    exact ⟨fun _ => hσz, fun _ => invR _ hσz⟩
  · intro z hz
    simp [R] at hz
    rcases hz with rfl|rfl
    · exact ⟨h0,h1,hm⟩
    · exact ⟨inv_ne_zero h0, fun h => h1 (by simpa using congrArg Inv.inv h),
        fun h => hm (by simpa using congrArg Inv.inv h)⟩

lemma pairInfinity {B C : ℕ} {u v : ℂ} (hb : 0 < B) (hc : 0 < C)
    (hu : u^2=(B:ℂ)) (hv : v^2=(C:ℂ)) :
    log (‖v+u‖ ^ ((2:ℝ)/3) + ‖v-u‖ ^ ((2:ℝ)/3)) ≤
      (log ((max B C : ℕ):ℝ))/3 + 10 := by
  let M : ℝ := (max B C : ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hbM : (B:ℝ) ≤ M := by dsimp [M]; exact_mod_cast (le_max_left B C)
  have hcM : (C:ℝ) ≤ M := by dsimp [M]; exact_mod_cast (le_max_right B C)
  have hu2 : ‖u‖^2 = (B:ℝ) := by rw [← norm_pow, hu, Complex.norm_natCast]
  have hv2 : ‖v‖^2 = (C:ℝ) := by rw [← norm_pow, hv, Complex.norm_natCast]
  have hs : 0 ≤ sqrt M := sqrt_nonneg _
  have hsq := sq_sqrt hM.le
  have hU : ‖u‖ ≤ sqrt M := by nlinarith only [hu2, hbM, hs, hsq, norm_nonneg u]
  have hV : ‖v‖ ≤ sqrt M := by nlinarith only [hv2, hcM, hs, hsq, norm_nonneg v]
  have top (r : ℝ) (hr : 0 ≤ r) (hl : r ≤ 2*sqrt M) :
      r^((2:ℝ)/3) ≤ 2*M^((1:ℝ)/3) := by
    calc
      _ ≤ (2*sqrt M)^((2:ℝ)/3) := rpow_le_rpow hr hl (by norm_num)
      _ = (2:ℝ)^((2:ℝ)/3)*M^((1:ℝ)/3) := by
        rw [mul_rpow (by norm_num) hs, sqrt_eq_rpow, ← rpow_mul hM.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (2:ℝ)/3 ≤ 1))) (rpow_nonneg hM.le _)
  have hsum : ‖v+u‖ ^ ((2:ℝ)/3) + ‖v-u‖ ^ ((2:ℝ)/3) ≤ 4*M^((1:ℝ)/3) := by
    linarith only [top _ (norm_nonneg _) ((norm_add_le v u).trans (by linarith)),
      top _ (norm_nonneg _) ((norm_sub_le v u).trans (by linarith))]
  by_cases hh : 0 < ‖v+u‖ ^ ((2:ℝ)/3) + ‖v-u‖ ^ ((2:ℝ)/3)
  · apply (log_le_log hh hsum).trans
    rw [log_mul (by norm_num) (by positivity), log_rpow hM]
    have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    dsimp [M]
    linarith
  · have h0 : ‖v+u‖ ^ ((2:ℝ)/3) + ‖v-u‖ ^ ((2:ℝ)/3) = 0 := by
      have hp : 0 ≤ ‖v+u‖ ^ ((2:ℝ)/3) + ‖v-u‖ ^ ((2:ℝ)/3) := by positivity
      linarith
    rw [h0, log_zero]
    have h1 : 1 ≤ M := by dsimp [M]; exact_mod_cast (show 1 ≤ max B C by omega)
    change 0 ≤ log M/3+10
    linarith [log_nonneg h1]

end
end FactorialSeparation


namespace FactorialSeparation
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic
noncomputable section

variable {p : Nat.Primes}


def twoVal (p : Nat.Primes) : ℝ := if p.val=2 then 1 else 0

lemma twoVal_nonneg (p : Nat.Primes) : 0 ≤ twoVal p := by
  unfold twoVal
  split <;> norm_num

lemma twoVal_le (p : Nat.Primes) : twoVal p ≤ 1 := by
  unfold twoVal
  split <;> norm_num

lemma rootJet {B : ℕ} (hb : 0 < B) {u : (PadicAlgCl p.val)} (hu : u^2=(B:(PadicAlgCl p.val))) :
    let m := B.factorization p.val
    JExact u ((m:ℝ)/2) ((m:ℝ)/2 - (if m=0 then 0 else 1) - twoVal p) := by
  dsimp only
  have h0 := JExact.natCast (p := p.val) (n := B) (Nat.ne_of_gt hb)
  rw [← Nat.factorization_def B p.property] at h0
  have ht : VExact p.val ((2:ℕ):(PadicAlgCl p.val)) (twoVal p) := by
    simpa only [Nat.cast_ofNat, twoVal] using (VExact.two (p := p.val))
  split
  · rename_i hz
    have hr : JExact (u^2) 0 (0-0) := by
      rw [hu, sub_zero]
      rw [hz, Nat.cast_zero] at h0
      exact (JBound.natCast B).exact h0.val
    simpa only [Nat.cast_ofNat, Nat.cast_zero, hz] using hr.of_pow ht
  · rw [← hu] at h0
    simpa only [Nat.cast_ofNat] using h0.of_pow ht

lemma nearFlags {B C : ℕ} {u v : (PadicAlgCl p.val)} (hb : 0 < B) (hc : 0 < C)
    (hu : u^2=(B:(PadicAlgCl p.val))) (hv : v^2=(C:(PadicAlgCl p.val))) (hB : 0 < B.factorization p.val)
    (hC : C.factorization p.val = 0) :
    let a := (B.factorization p.val : ℝ)/2
    let w := twoVal p
    let b := v-u
    JExact (v+u) 0 (-(1+w)) ∧ JExact b 0 (-(1+w)) ∧
      JBound ((v+u)/b - 1) a (a-1) := by
  dsimp only
  let a : ℝ := (B.factorization p.val : ℝ)/2
  let w := twoVal p
  change JExact (v+u) 0 (-(1+w)) ∧ JExact (v-u) 0 (-(1+w)) ∧
    JBound ((v+u)/(v-u)-1) a (a-1)
  have ja : JExact u a (a-1-w) := by
    simpa only [a,w,ite_eq_right (Nat.ne_of_gt hB)] using rootJet hb hu
  have jb : JExact v 0 (-w) := by
    simpa [hC,w] using rootJet hc hv
  have ap : 0 < a := by dsimp [a]; positivity
  have jminus : JExact (v-u) 0 (-(1+w)) :=
    (jb.sub_of_lt ja.bound ap).mono (le_min (by linarith) (by linarith))
  have jplus : JExact (v+u) 0 (-(1+w)) :=
    (jb.add_of_lt ja.bound ap).mono (le_min (by linarith) (by linarith))
  refine ⟨jplus,jminus,?_⟩
  have j2e : VExact p.val (2:(PadicAlgCl p.val)) w := VExact.two
  have j2 : JExact (2:(PadicAlgCl p.val)) w (w-1) := JExact.two_of j2e
  have jn : JExact (2*u) (w+a) (w+a-(1+w)) := by
    have hj : JExact (2:(PadicAlgCl p.val)) w (w-(1+w)) := j2.mono (by linarith [twoVal_nonneg p])
    have hz : JExact u a (a-(1+w)) := by convert ja using 1 <;> ring
    exact hj.mul_loss hz
  have he : (v+u)/(v-u) - 1 = (2*u)/(v-u) := by
    field_simp [jminus.val.ne]
    ring
  have jratio : JExact ((2*u)/(v-u)) (w+a-0) (w+a-0-(1+w)) := by
    apply jn.div_loss
    simpa using jminus
  rw [he]
  exact jratio.bound.mono (by linarith [twoVal_nonneg p]) (by linarith)



lemma nearFlagsLong {B C : ℕ} {u v : (PadicAlgCl p.val)} (hb : 0 < B) (hc : 0 < C)
    (hu : u^2=(B:(PadicAlgCl p.val))) (hv : v^2=(C:(PadicAlgCl p.val))) (hC : 0 < C.factorization p.val)
    (hB : B.factorization p.val = 0) :
    let a := (C.factorization p.val : ℝ)/2
    let w := twoVal p
    JExact (v+u) 0 (-(1+w)) ∧ JExact (v-u) 0 (-(1+w)) ∧
      JBound ((v+u)/(v-u)+1) a (a-1) := by
  obtain ⟨h1,h2,h3⟩ := nearFlags hc hb hv hu hC hB
  refine ⟨by simpa only [add_comm] using h1, ?_, ?_⟩
  · simpa only [neg_sub] using h2.neg
  · have he : -( (u+v)/(u-v)-1) = (v+u)/(v-u)+1 := by
      rw [show u-v = -(v-u) by ring, div_neg]
      ring_nf
    rw [← he]
    exact h3.neg

lemma pairPadBounds {B C : ℕ} {u v : (PadicAlgCl p.val)} (hb : 0 < B) (hc : 0 < C)
    (hu : u^2=(B:(PadicAlgCl p.val))) (hv : v^2=(C:(PadicAlgCl p.val))) (hn : B ≠ C)
    (hcop : B.Coprime C) :
    ∃ a b : ℝ, VExact p.val (v+u) a ∧ VExact p.val (v-u) b ∧
      0 ≤ min a b ∧ min a b ≤ twoVal p := by
  have ju := rootJet hb hu
  have jv := rootJet hc hv
  have huv : u ≠ v := by
    intro he
    rw [he, hv] at hu
    exact hn (by exact_mod_cast hu.symm)
  have huv' : v ≠ -u := by
    intro he
    rw [he, neg_sq, hu] at hv
    exact hn (by exact_mod_cast hv)
  have hplus : v+u ≠ 0 := fun e => huv' (eq_neg_of_add_eq_zero_left e)
  have hminus : v-u ≠ 0 := sub_ne_zero.mpr huv.symm
  obtain ⟨a,ha⟩ := VExact.exists (p := p.val) hplus
  obtain ⟨b,hb'⟩ := VExact.exists (p := p.val) hminus
  have huf : VBound p.val u 0 := ju.val.bound.mono (by positivity)
  have hvf : VBound p.val v 0 := jv.val.bound.mono (by positivity)
  have hp : 0 ≤ a := ha.bound_iff.1 (hvf.add huf)
  have hm : 0 ≤ b := hb'.bound_iff.1 (hvf.sub huf)
  refine ⟨a,b,ha,hb',le_min hp hm,?_⟩
  have hmin := (ha.bound.mono (min_le_left a b)).add (hb'.bound.mono (min_le_right a b))
  have hmin' := (ha.bound.mono (min_le_left a b)).sub (hb'.bound.mono (min_le_right a b))
  have h2 : VExact p.val (2:(PadicAlgCl p.val)) (twoVal p) := VExact.two
  have both_zero : B.factorization p.val = 0 ∨ C.factorization p.val = 0 := by
    by_contra! hz
    have hbD := (p.property.dvd_iff_one_le_factorization (Nat.ne_of_gt hb)).2 (by omega)
    have hcD := (p.property.dvd_iff_one_le_factorization (Nat.ne_of_gt hc)).2 (by omega)
    exact p.property.not_dvd_one (hcop ▸ Nat.dvd_gcd hbD hcD)
  rcases both_zero with hB|hC
  · have hv0 : VExact p.val u 0 := by simpa only [hB, Nat.cast_zero, zero_div] using ju.val
    rw [show v+u-(v-u) = 2*u by ring] at hmin'
    simpa using (h2.mul hv0).bound_iff.1 hmin'
  · have hv0 : VExact p.val v 0 := by simpa only [hC, Nat.cast_zero, zero_div] using jv.val
    rw [show v+u+(v-u) = 2*v by ring] at hmin
    simpa using (h2.mul hv0).bound_iff.1 hmin

lemma pairHeightCap {B C : ℕ} {u v : (PadicAlgCl p.val)} (hb : 0 < B) (hc : 0 < C)
    (hu : u^2=(B:(PadicAlgCl p.val))) (hv : v^2=(C:(PadicAlgCl p.val))) (hn : B ≠ C)
    (hcop : B.Coprime C) :
    0 ≤ Shape.hex.padMin (v+u) (v-u) ∧
      Shape.hex.padMin (v+u) (v-u) ≤ (2/3)*twoVal p := by
  obtain ⟨a,b,ha,hb',hmin,hmax⟩ := pairPadBounds hb hc hu hv hn hcop
  simp only [Shape.padMin, padVal, ha.log_eq, hb'.log_eq, Shape.n, Nat.cast_ofNat]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left hmax (by norm_num)⟩


lemma awayFlags {B C : ℕ} {u v : (PadicAlgCl p.val)} (hb : 0 < B) (hc : 0 < C)
    (hu : u^2=(B:(PadicAlgCl p.val))) (hv : v^2=(C:(PadicAlgCl p.val))) (hn : B ≠ C) (hcop : B.Coprime C)
    (hB : B.factorization p.val = 0) (hC : C.factorization p.val = 0)
    (q : ℝ) :
    Shape.hex.Local p q ((v+u)/(v-u))
      (if p.val=2 then -2 else if p.val=3 then -(3/2) else
        if p.val ∣ (Int.ofNat C - Int.ofNat B).natAbs then -(2/3) else 0) := by
  let w := twoVal p
  obtain ⟨a,b,ha,hb',hmn,hmx⟩ := pairPadBounds hb hc hu hv hn hcop
  let Z : ℤ := (C:ℤ) - (B:ℤ)
  have hZ : Z ≠ 0 := by
    dsimp [Z]
    exact sub_ne_zero.mpr (by exact_mod_cast hn.symm)
  have prod : (v+u)*(v-u) = (Z:(PadicAlgCl p.val)) := by
    push_cast [Z]
    linear_combination hv - hu
  have ju : JExact u 0 (-w) := by simpa [hB,w] using rootJet hb hu
  have jv : JExact v 0 (-w) := by simpa [hC,w] using rootJet hc hv
  have qa : JExact (v+u) a (-w) := (jv.bound.add ju.bound).exact ha
  have qb : JExact (v-u) b (-w) := (jv.bound.sub ju.bound).exact hb'
  have jZ : JExact (Z:(PadicAlgCl p.val)) (a+b) (a+b-1) := by
    have j := JExact.intCast (p:=p.val) hZ
    have hvz := ha.mul hb'
    rw [prod] at hvz
    have eq := j.val.unique hvz
    rwa [← eq]
  have pair_loss (D : ℝ) (hD : 0 ≤ D) (h1 : 1 ≤ D) (hsmall : min a b + w ≤ D) :
      JExact ((v+u)/(v-u)) (a-b) (a-b-D) := by
    rcases le_total a b with hab|hba
    · have qsmall : JExact (v+u) a (a-D) := qa.mono (by rw [min_eq_left hab] at hsmall; linarith)
      have qq := ((jZ.mono (by linarith : a+b-D ≤ a+b-1)).div_loss qsmall)
      have jbig : JExact (v-u) b (b-D) := by
        rw [← prod, mul_comm (v+u), mul_div_cancel_right₀ _ ha.ne,
          show a+b-a=b by ring] at qq
        exact qq
      exact qsmall.div_loss jbig
    · have qsmall : JExact (v-u) b (b-D) := qb.mono (by rw [min_eq_right hba] at hsmall; linarith)
      have qq := ((jZ.mono (by linarith : a+b-D ≤ a+b-1)).div_loss qsmall)
      have jbig : JExact (v+u) a (a-D) := by
        rw [← prod, mul_div_cancel_right₀ _ hb'.ne, show a+b-b=a by ring] at qq
        exact qq
      exact jbig.div_loss qsmall
  by_cases htwo : p.val=2
  · have hw : w=1 := by simp [w,twoVal,htwo]
    have D : JExact ((v+u)/(v-u)) (a-b) (a-b-2) :=
      pair_loss 2 (by norm_num) (by norm_num) (by change min a b ≤ w at hmx; linarith)
    apply Shape.Local.inactive D (by norm_num)
    simp [Shape.vd, Shape.wild, Shape.n, htwo]
    positivity
  · have hw : w=0 := by simp [w,twoVal,htwo]
    have hm0 : min a b=0 := by change min a b ≤ w at hmx; linarith
    have ha0 : 0 ≤ a := hmn.trans (min_le_left _ _)
    have hb0 : 0 ≤ b := hmn.trans (min_le_right _ _)
    have heabs : |a-b|=a+b := by
      rcases le_total a b with h|h
      · have h0 : a=0 := (min_eq_left h).symm.trans hm0
        rw [h0,zero_sub,abs_neg,abs_of_nonneg hb0,zero_add]
      · have h0 : b=0 := (min_eq_right h).symm.trans hm0
        rw [h0,sub_zero,abs_of_nonneg ha0,add_zero]
    have D : JExact ((v+u)/(v-u)) (a-b) (a-b-1) :=
      pair_loss 1 (by norm_num) (by norm_num) (by rw [hm0,hw]; norm_num)
    by_cases ht : p.val=3
    · apply Shape.Local.inactive D (by norm_num)
      norm_num [ht,Shape.vd,Shape.wild,Shape.n]
      linarith [abs_nonneg (a-b)]
    · have he : padicValInt p.val Z = a+b := (JExact.intCast hZ).val.unique jZ.val
      have he' : ((Z.natAbs.factorization p.val : ℕ):ℝ)=a+b := by
        rwa [Nat.factorization_def Z.natAbs p.property]
      by_cases hzd : p.val ∣ ((C:ℤ)-(B:ℤ)).natAbs
      · have h0 : Z.natAbs ≠ 0 := by omega
        have hm' := (p.property.dvd_iff_one_le_factorization h0).1 (show p.val ∣ Z.natAbs from hzd)
        have hm'' : 1 ≤ a+b := by rw [← he']; exact_mod_cast hm'
        apply Shape.Local.inactive D (by norm_num)
        have hzd' : p.val ∣ (Int.ofNat C - Int.ofNat B).natAbs := hzd
        simp only [htwo, ht, ite_false, hzd', ite_true, Shape.vd, Shape.wild, Shape.n,
          Nat.cast_ofNat, zero_div, neg_zero, sub_zero, zero_sub, heabs]
        exact le_min (by norm_num) (by linarith)
      · have hz : a+b=0 := by
          simpa [Nat.factorization_eq_zero_of_not_dvd (show ¬p.val ∣ Z.natAbs from hzd)] using he'.symm
        have e1 : a=0 := by linarith
        have e2 : b=0 := by linarith
        have fx : JExact (v+u) 0 0 := by simpa [e1,hw] using qa
        have fy : JExact (v-u) 0 0 := by simpa [e2,hw] using qb
        have fd : JExact ((v+u)/(v-u)) 0 (0-0) := by simpa using fx.div fy
        apply Shape.Local.inactive fd (by norm_num)
        simp [htwo,ht,hzd,Shape.vd,Shape.wild,Shape.n]

end
end FactorialSeparation
namespace FactorialSeparation
open Real OAI.NumberTheory.Beal.Cyclic
noncomputable section

def testSlope (high : Bool) : ℝ := if high then 13/4 else 11/4

def gainRoot (high short : Bool) : ℝ :=
  (match high, short with
  | true,true => 1739099132
  | true,false => 1321429581
  | false,true => 1599738529
  | false,false => 1215538422) / 1000000000

def gainSlope (high short : Bool) : ℝ :=
  (match high,short with
  | true,true => 328488
  | true,false => 142857
  | false,true => 342707
  | false,false => 123164) / 1000000

def activeC (high short : Bool) (m : ℕ) : ℝ :=
  ((match high, short with
  | true,true => [1006116448,2000000000,2500000000,3000000000,3500000000,4000000000,4500000000,5000000000]
  | true,false => [686544034,1373088069,2059632104,2746176139,3432720174,4000000000,4500000000,5000000000]
  | false,true => [889790840,1779581681,2500000000,3000000000,3500000000,4000000000,4500000000,5000000000]
  | false,false => [619383414,1238766828,1858150242,2477533656,3096917070,3716300484,4335683898,4955067312]).getD (m-3) 0 : ℕ) / 1000000000

def activeG (high short : Bool) (m : ℕ) : ℝ :=
  ((match high,short with
  | true,true => [449881,899740,1319801,1705702,2073880,2431557,2782459,3128720]
  | true,false => [165816,331633,497450,663267,829084,993666,1153554,1309916]
  | false,true => [445475,890950,1331955,1742564,2132212,2509440,2878656,3242384]
  | false,false => [136438,272876,409314,545752,682190,818629,955067,1091505]).getD (m-3) 0 : ℕ) / 1000000

def lowerGain (high short : Bool) (m : ℕ) : ℝ :=
  if m=0 then 0 else if m=1 then -(1/2) else if m=2 then 0 else
    activeG high short (min m 10) + gainSlope high short * (↑m-↑(min m 10))

def flagCoefficient (high short : Bool) : ℝ :=
  exp (-Shape.hex.weightLog short/2)*sqrt (testSlope high)

lemma slope_gt (high : Bool) : 1 < testSlope high := by cases high <;> norm_num [testSlope]

lemma gr_nonneg (high short : Bool) : 0 ≤ gainRoot high short := by
  cases high <;> cases short <;> norm_num [gainRoot]

lemma flagCoefficient_pow (high short : Bool) :
    flagCoefficient high short ^ 8 = testSlope high ^ 4 *
      (if short then 3/4 else 1/12) := by
  have hq : 0 < testSlope high := (by norm_num : (0:ℝ)<1).trans (slope_gt high)
  have hq4 : (sqrt (testSlope high)) ^ 8 = testSlope high ^ 4 := by
    rw [show (8:ℕ)=2*4 by decide, pow_mul, sq_sqrt hq.le]
  rw [flagCoefficient, mul_pow, hq4, ← exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  cases short
  · rw [Shape.weightLog, show (8:ℝ)*(-(log 12/4)/2) = -log 12 by ring,
      exp_neg, exp_log (by norm_num)]
    simp only [Bool.false_eq_true, dite_false, ite_false, ite_true]
    ring
  · rw [Shape.weightLog, show (8:ℝ)*(-(log (4/3)/4)/2) = -log (4/3) by ring,
      exp_neg, exp_log (by norm_num)]
    simp only [Bool.false_eq_true, dite_false, ite_false, ite_true]
    ring

lemma gr_le (high short : Bool) : gainRoot high short ≤ flagCoefficient high short := by
  have h : gainRoot high short ^ 8 ≤ flagCoefficient high short ^ 8 := by
    rw [flagCoefficient_pow]
    cases high <;> cases short <;> norm_num [gainRoot,testSlope]
  by_contra! bad
  exact h.not_gt (pow_lt_pow_left₀ bad (by unfold flagCoefficient; positivity) (by decide : 8 ≠ 0))

lemma gainSlope_le (high short : Bool) :
    gainSlope high short * (testSlope high - 1) ≤ gainRoot high short - 1 := by
  cases high <;> cases short <;> norm_num [gainRoot, gainSlope,testSlope]

lemma active_table (high short : Bool) {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 10) :
    let d := (m:ℝ)/2-1
    let c := activeC high short m
    d≤c ∧ c≤(m:ℝ)/2 ∧
      (activeG high short m * (testSlope high-1) /2+c)^2 ≤
        (gainRoot high short)^2 * (d*(2*c-d)) := by
  interval_cases m <;> cases high <;> cases short <;> norm_num [activeC,activeG,testSlope,gainRoot]

lemma base_gain (high short : Bool) {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 10) :
    let d := (m:ℝ)/2-1
    let c := activeC high short m
    activeG high short m ≤ Shape.score (testSlope high) (Shape.hex.weightLog short) c d := by
  dsimp only
  let d : ℝ := (m:ℝ)/2-1
  let c := activeC high short m
  obtain ⟨hdc,hc,hsq⟩ := active_table high short hm hm'
  have hq := sub_pos.mpr (slope_gt high)
  have hd : 0 ≤ d := by
    dsimp [d]
    have hc' : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    linarith
  change d≤c at hdc
  have pr : 0 ≤ d*(2*c-d) := mul_nonneg hd (by linarith)
  have hsq' : (activeG high short m * (testSlope high-1)/2+c)^2 ≤
      (gainRoot high short * sqrt (d*(2*c-d)))^2 := by
    rwa [mul_pow, sq_sqrt pr]
  have h := le_of_sq_le_sq hsq' (mul_nonneg (gr_nonneg _ _) (sqrt_nonneg _))
  apply (le_div_iff₀ hq).2
  change activeG high short m*(testSlope high-1) ≤
    2*(flagCoefficient high short * sqrt (d*(2*c-d))-c)
  linarith only [h, mul_le_mul_of_nonneg_right (gr_le high short) (sqrt_nonneg (d*(2*c-d)))]

lemma score_add (high short : Bool) {c d h : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c)
    (hh : 0 ≤ h) :
    Shape.score (testSlope high) (Shape.hex.weightLog short) c d +
      2*h*gainSlope high short ≤
      Shape.score (testSlope high) (Shape.hex.weightLog short) (c+h) (d+h) := by
  let S := sqrt (d*(2*c-d))
  let S' := sqrt ((d+h)*(2*(c+h)-(d+h)))
  have ha : 0 ≤ d*(2*c-d) := mul_nonneg hd (by linarith)
  have hb : 0 ≤ (d+h)*(2*(c+h)-(d+h)) := mul_nonneg (by linarith) (by linarith)
  have ec : (S:ℝ)^2 = d*(2*c-d) := sq_sqrt ha
  have ec' : (S':ℝ)^2 = (d+h)*(2*(c+h)-(d+h)) := sq_sqrt hb
  have hs : S≤c := le_of_sq_le_sq (by nlinarith only [ec, sq_nonneg (d-c)]) (hd.trans hdc)
  have hss : S+h ≤ S' := le_of_sq_le_sq
    (by nlinarith only [ec,ec',mul_nonneg hh (sub_nonneg.mpr hs)]) (sqrt_nonneg _)
  have hp : 0 ≤ flagCoefficient high short := (gr_nonneg _ _).trans (gr_le _ _)
  have hq := sub_pos.mpr (slope_gt high)
  have hcoef := mul_le_mul_of_nonneg_right (gr_le high short) hh
  have hh' := mul_le_mul_of_nonneg_right (gainSlope_le high short) hh
  unfold Shape.score
  change 2*(flagCoefficient high short * S - c)/(testSlope high-1) +
    2*h*gainSlope high short ≤
    2*(flagCoefficient high short * S' - (c+h))/(testSlope high-1)
  apply (le_div_iff₀ hq).2
  rw [add_mul, div_mul_cancel₀ _ hq.ne']
  nlinarith only [hcoef, hh', mul_nonneg hp (sub_nonneg.mpr hss)]

end
end FactorialSeparation


namespace FactorialSeparation

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic
noncomputable section

lemma localFlagCertificate {p : Nat.Primes} (high short : Bool) {x : PadicAlgCl p.val}
    {m : ℕ} (hm : 0 < m) (hp : p.val ≠ 3)
    (hj : JBound (x - Shape.ε short) ((m:ℝ)/2) ((m:ℝ)/2-1)) :
    Shape.hex.Local p (testSlope high) x (lowerGain high short m) := by
  have hm0 : m ≠ 0 := by omega
  have hn : (0:ℝ) < (m:ℝ)/2 := by positivity
  have eqD : Shape.hex.depth p.val short ((m:ℝ)/2) = (m:ℝ)/2 := by
    cases short <;> simp [Shape.depth,Shape.wild,Shape.vd,Shape.vf,Shape.n,hp]
  have eqV : Shape.hex.vf p.val short = 0 := by
    cases short <;> simp [Shape.vf,Shape.vd,Shape.wild,Shape.n,hp]
  have hstrict : Shape.hex.vd p.val < (m:ℝ)/2 - Shape.hex.wild p.val := by
    simpa [Shape.vd,Shape.wild,Shape.n,hp] using hn
  by_cases hsmall : m ≤ 2
  · apply Shape.Local.light short hj hstrict
    rw [eqV, eqD]
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl <;> norm_num [lowerGain]
  · let b := min m 10
    let t : ℝ := (m-b:ℕ)/2
    let c := activeC high short b
    let d : ℝ := (b:ℝ)/2-1
    have hb : 3 ≤ b := by dsimp [b]; omega
    have hb₀ : b ≤ m := min_le_left _ _
    have hb₁ : b ≤ 10 := min_le_right _ _
    obtain ⟨hdc,hc,_⟩ := active_table high short hb hb₁
    have ht : 0 ≤ t := by positivity
    have eqt : (m:ℝ) / 2 = (b:ℝ)/2+t := by
      dsimp [t]
      rw [Nat.cast_sub hb₀]
      ring
    have hd : 0 ≤ d := by
      have hh : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
      dsimp [d]
      linarith
    apply Shape.Local.active short (c+t) (d+t) hj hstrict
    · rw [eqD,eqt]
      exact add_le_add_left hc t
    · rw [eqD,eqt]
      dsimp [d]
      linarith
    · exact add_nonneg hd ht
    · exact add_le_add_left hdc t
    · rw [eqV, mul_zero, zero_add]
      have h1 := base_gain high short hb hb₁
      have h2 := score_add high short hd hdc ht
      unfold lowerGain
      rw [ite_eq_right hm0, ite_eq_right (by omega : m≠1), ite_eq_right (by omega : m≠2)]
      change activeG high short b + gainSlope high short * ((m:ℝ)-b) ≤ _
      have he : (m:ℝ)-(b:ℝ) = 2*t := by linarith [eqt]
      rw [he]
      linarith only [h1,h2]

def wildGain (high short : Bool) (m : ℕ) : ℝ :=
  if m<5 then -(3/2) else (↑m-5)*gainSlope high short

lemma localWildCertificate {p : Nat.Primes} (high short : Bool) {x : PadicAlgCl p.val}
    {m : ℕ} (hp : p.val = 3)
    (hj : JBound (x - Shape.ε short) ((m:ℝ)/2) ((m:ℝ)/2-1))
    (hj₀ : JExact x 0 (0-1)) :
    Shape.hex.Local p (testSlope high) x (wildGain high short m) := by
  unfold wildGain
  split
  · apply Shape.Local.inactive hj₀ (by norm_num)
    norm_num [Shape.vd,Shape.wild,Shape.n,hp]
  · rename_i hm
    let d : ℝ := ((m:ℝ)-5)/2
    have hm' : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    have hd : 0≤d := by dsimp [d]; linarith
    have hs : Shape.hex.vd p.val < (m:ℝ)/2 - Shape.hex.wild p.val := by
      simp [Shape.vd,Shape.wild,Shape.n,hp]
      linarith
    apply Shape.Local.active short d d hj hs
    · cases short <;> simp [Shape.depth,Shape.vd,Shape.vf,Shape.wild,Shape.n,hp,d] <;> linarith
    · cases short <;> simp [Shape.depth,Shape.vd,Shape.vf,Shape.wild,Shape.n,hp,d] <;> linarith
    · exact hd
    · exact le_rfl
    · have hq : 0 < testSlope high-1 := sub_pos.mpr (slope_gt high)
      have hg := gainSlope_le high short
      have hr := gr_le high short
      rw [Shape.score, show 2*d-d=d by ring, ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hd]
      change ((m:ℝ)-5)*gainSlope high short ≤
        2 * Shape.hex.vf p.val short + 2*(flagCoefficient high short*d-d)/(testSlope high-1)
      have vf : 0 ≤ Shape.hex.vf p.val short := by cases short <;> norm_num [Shape.vf,Shape.vd,Shape.wild,Shape.n,hp]
      suffices h : ((m:ℝ)-5)*gainSlope high short ≤
          2*(flagCoefficient high short*d-d)/(testSlope high-1) by linarith
      apply (le_div_iff₀ hq).2
      have hd' : (m:ℝ)-5 = 2*d := by dsimp [d]; ring
      rw [hd']
      nlinarith only [mul_le_mul_of_nonneg_right hg hd, mul_le_mul_of_nonneg_right hr hd]

end


end FactorialSeparation

namespace FactorialSeparation

open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic
noncomputable section

def pairGain (high : Bool) (B C : ℕ) (p : Nat.Primes) : ℝ :=
  let A := (Int.ofNat C - Int.ofNat B).natAbs
  let v := B.factorization p.val
  let w := C.factorization p.val
  if v=0 ∧ w=0 then
    if p.val=2 then -2 else if p.val=3 then -(3/2) else if p.val ∣ A then -(2/3) else 0
  else
    let short := decide (v>0)
    let m := v+w
    if p.val=3 then wildGain high short m else lowerGain high short m

lemma pairGain_finite (high : Bool) {B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (hne : B ≠ C) : (pairGain high B C).HasFiniteSupport := by
  let A := (Int.ofNat C - Int.ofNat B).natAbs
  have hA : 0 < A := by
    by_contra! ha
    have hz : (C : ℤ) - (B : ℤ) = 0 :=
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    exact hne (by exact_mod_cast (sub_eq_zero.mp hz).symm)
  refine ((Set.finite_Iic (3+B+C+A)).preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hp' : pairGain high B C p ≠ 0 := hp
  change p.val ≤ 3+B+C+A
  by_contra! hgt
  have hnd {n : ℕ} (hn : 0 < n) (hcn : n ≤ 3+B+C+A) : ¬p.val ∣ n :=
    fun h => (not_le_of_gt hgt) ((Nat.le_of_dvd hn h).trans hcn)
  have hB : B.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd (hnd hb (by omega))
  have hC : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd (hnd hc (by omega))
  have hNA : ¬p.val ∣ (Int.ofNat C - Int.ofNat B).natAbs := hnd hA (by omega)
  apply hp'
  unfold pairGain
  dsimp only
  rw [if_pos ⟨hB,hC⟩, if_neg (show p.val≠2 by omega),
    if_neg (show p.val≠3 by omega), if_neg hNA]

lemma small_prime_support :
    (fun p : Nat.Primes => (2/3:ℝ) * twoVal p).HasFiniteSupport := by
  refine (Set.finite_singleton (⟨2, Nat.prime_two⟩ : Nat.Primes)).subset ?_
  intro p hp
  have hp' : (2/3:ℝ) * twoVal p ≠ 0 := hp
  have h : p.val = 2 := by by_contra hn; exact hp' (by simp [twoVal,hn])
  exact Subtype.ext h

lemma small_prime_sum :
    primeSum (fun p : Nat.Primes => (2/3:ℝ)*twoVal p) = (2/3:ℝ)*log 2 := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  change (∑ᶠ p : Nat.Primes, ((2/3:ℝ)*twoVal p)*log p.val) = _
  calc
    _ = ((2/3:ℝ)*twoVal p2)*log p2.val :=
      finsum_eq_single (fun p : Nat.Primes => ((2/3:ℝ)*twoVal p)*log p.val) p2 (by
        intro p hp
        have hp' : p.val ≠ 2 := fun h => hp (Subtype.ext h)
        simp [twoVal,hp'])
    _ = _ := by simp [p2,twoVal]

lemma pairLocal (high : Bool) {B C : ℕ} {p : Nat.Primes}
    {u v : PadicAlgCl p.val} (hb : 0 < B) (hc : 0 < C) (hne : B ≠ C)
    (hcop : B.Coprime C) (hu : u^2=(B:_)) (hv : v^2=(C:_)) :
    Shape.hex.Local p (testSlope high) ((v+u)/(v-u)) (pairGain high B C p) := by
  have both_zero : B.factorization p.val = 0 ∨ C.factorization p.val = 0 := by
    by_contra! hz
    have hbD := (p.property.dvd_iff_one_le_factorization (Nat.ne_of_gt hb)).2 (by omega)
    have hcD := (p.property.dvd_iff_one_le_factorization (Nat.ne_of_gt hc)).2 (by omega)
    exact p.property.not_dvd_one (hcop ▸ Nat.dvd_gcd hbD hcD)
  let x := (v+u)/(v-u)
  have useFlag (short : Bool) {m : ℕ} (hm : 0 < m)
      (hj : JBound (x-Shape.ε short) ((m:ℝ)/2) ((m:ℝ)/2-1))
      (hpj : p.val = 3 → JExact x 0 (-(1+twoVal p))) :
      Shape.hex.Local p (testSlope high) x
        (if p.val=3 then wildGain high short m else lowerGain high short m) := by
    split
    · rename_i h
      apply localWildCertificate high short h hj
      simpa [twoVal,h] using hpj h
    · rename_i h
      exact localFlagCertificate high short hm h hj
  by_cases hB : B.factorization p.val = 0
  · by_cases hC : C.factorization p.val = 0
    · simpa only [pairGain,hB,hC,true_and,ite_true] using awayFlags hb hc hu hv hne hcop hB hC (testSlope high)
    · have hpC : 0 < C.factorization p.val := Nat.pos_of_ne_zero hC
      obtain ⟨ha,hb',hj⟩ := nearFlagsLong hb hc hu hv hpC hB
      have hh := useFlag false hpC (by simpa [Shape.ε,x,sub_neg_eq_add] using hj) (fun _ => by
        have ha' : JExact (v+u) 0 (0-(1+twoVal p)) := by simpa only [zero_sub] using ha
        have hb'' : JExact (v-u) 0 (0-(1+twoVal p)) := by simpa only [zero_sub] using hb'
        simpa [x] using ha'.div_loss hb'')
      simpa [pairGain,hB,hC,x] using hh
  · have hC := both_zero.resolve_left hB
    have hpB : 0 < B.factorization p.val := Nat.pos_of_ne_zero hB
    obtain ⟨ha,hb',hj⟩ := nearFlags hb hc hu hv hpB hC
    have hh := useFlag true hpB (by simpa [Shape.ε,x] using hj) (fun _ => by
        have ha' : JExact (v+u) 0 (0-(1+twoVal p)) := by simpa only [zero_sub] using ha
        have hb'' : JExact (v-u) 0 (0-(1+twoVal p)) := by simpa only [zero_sub] using hb'
        simpa [x] using ha'.div_loss hb'')
    simpa [pairGain,hB,hC,hpB,x] using hh

lemma pairHeight (global : Global Shape.Local) (high : Bool) {B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (hne : B ≠ C) (hcop : B.Coprime C) :
    primeSum (pairGain high B C) ≤ log ((max B C : ℕ) : ℝ)/3 + 10 +
      Shape.hex.delta + max 0 (log 3 + budget (testSlope high)) := by
  classical
  let M : ℝ := ((max B C : ℕ) : ℝ)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (show (0:ℕ) < 2 by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (C:Qbar) (show (0:ℕ) < 2 by decide)
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  have hw1 : w ≠ 1 := by
    intro e
    have h := hw.dvd_of_pow_eq_one 1 (show w^1=1 by simpa using e)
    norm_num at h
  have hwR : Shape.hex.Root w := by
    change w^2 + 1*w + 1=0
    apply (mul_eq_zero.mp (_ : (w^2+1*w+1)*(w-1)=0)).resolve_right (sub_ne_zero.mpr hw1)
    linear_combination hw.pow_eq_one
  obtain ⟨R,ht,hcard,hR,hnt⟩ := pairOrbit hb hc hne hu hv w
  let a : Unit → Qbar := fun _ => v+u
  let b : Unit → Qbar := fun _ => v-u
  let cap : Nat.Primes → ℝ := fun p => (2/3)*twoVal p
  have hg := global Shape.hex w R a b (testSlope high) (log M/3+10)
      (pairGain high B C) cap hwR hR hnt (fun _ => ht) (slope_gt high)
      (pairGain_finite high hb hc hne) small_prime_support
      (fun i σ => by
        have hu' : (σ u)^2=(B:ℂ) := by rw [← map_pow,hu,map_natCast]
        have hv' : (σ v)^2=(C:ℂ) := by rw [← map_pow,hv,map_natCast]
        simpa only [a,b,map_add,map_sub,Shape.n,Nat.cast_ofNat,M] using pairInfinity hb hc hu' hv') (by
          intro p σ
          have hu' : (σ u)^2=(B:PadicAlgCl p.val) := by rw [← map_pow,hu,map_natCast]
          have hv' : (σ v)^2=(C:PadicAlgCl p.val) := by rw [← map_pow,hv,map_natCast]
          obtain ⟨hp0,hp1⟩ := pairHeightCap hb hc hu' hv' hne hcop
          refine ⟨fun _ => pairGain high B C p, fun _ => ⟨?_,?_⟩, ?_⟩
          · simpa only [a,b,map_add,map_sub] using pairLocal high hb hc hne hcop hu' hv'
          · simpa only [a,b,map_add,map_sub,cap] using hp1
          · simpa only [Fintype.card_unit, Nat.cast_one, one_mul, a,b,map_add,map_sub,
              Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, le_add_iff_nonneg_right] using hp0) (by
          rw [show primeSum cap = (2/3:ℝ)*log 2 from small_prime_sum]
          have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
          have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast (show 1 ≤ max B C by omega)
          linarith [log_nonneg hM])
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨_,ht⟩
  have hr : log ((Shape.hex.n:ℝ)*R.card/2) ≤ log 3 := by
    apply log_le_log
    · rw [Shape.n]
      positivity
    · have hh : (R.card:ℝ) ≤ 2 := by exact_mod_cast hcard
      rw [Shape.n]
      linarith
  exact hg.trans (by gcongr)

end
end FactorialSeparation


namespace FactorialSeparation
open Real Finset OAI.NumberTheory.Beal.Cyclic

lemma shapeBudget (high : Bool) :
    Shape.hex.delta + max 0 (log 3 + budget (testSlope high)) ≤ 1 := by
  have lq₁ : log (13/4:ℝ) ≤ 1179/1000 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact (by norm_num [Finset.sum_range_succ, Nat.factorial] : (13/4:ℝ) ≤
      ∑ i ∈ range 8, (1179/1000:ℝ)^i / i.factorial).trans
        (sum_le_exp_of_nonneg (by norm_num) 8)
  have lq₂ : log (11/4:ℝ) ≤ 1012/1000 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact (by norm_num [Finset.sum_range_succ, Nat.factorial] : (11/4:ℝ) ≤
      ∑ i ∈ range 8, (1012/1000:ℝ)^i / i.factorial).trans
        (sum_le_exp_of_nonneg (by norm_num) 8)
  have lm₁ : (81/100:ℝ) ≤ log (9/4:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have h := exp_bound' (x := (81/100:ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
    exact h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have lm₂ : (559/1000:ℝ) ≤ log (7/4:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have h := exp_bound' (x := (559/1000:ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
    exact h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have d3 : Shape.hex.delta = log 3 / 2 := by
    unfold Shape.delta
    norm_num [Shape.e]
    exact log_sqrt (by norm_num)
  rw [d3, ← le_sub_iff_add_le', max_le_iff]
  constructor
  · linarith [log_three_lt_d9]
  · cases high <;> norm_num [testSlope,budget] <;>
      linarith [log_three_lt_d9,lq₁,lq₂,lm₁,lm₂]

end FactorialSeparation
namespace FactorialSeparation

open Real Finset OAI.NumberTheory.Beal.Cyclic
noncomputable section

inductive WeightRow
  | square
  | cube
  | higher

def weight (row : WeightRow) (m : ℕ) : ℝ :=
  let table : List ℕ := match row with
    | .square => [0,736,472,400,328,270,230,199,173,154,138]
    | .cube => [0,843,686,583,480,382,314,267,233,206,185]
    | .higher => [0,829,657,536,415,323,266,226,197,174,157]
  ((table[min m 10]?.getD 0 : ℕ) : ℝ) / 1000

def oddRow (high : Bool) : WeightRow := if high then .higher else .cube
def powCutoff (high : Bool) : ℕ := if high then 5 else 3
def leftSlope (high : Bool) : ℝ := if high then 328488/1000000 else 342707/1000000
def rightSlope (high : Bool) : ℝ := if high then 9949/100000 else 4547/100000
def oddGamma (high : Bool) : ℝ := if high then 946/10000 else 548/10000
def smallPowerCost (high : Bool) (m : ℕ) : ℝ :=
  if 0 < m ∧ m < powCutoff high then 71/100 else 0

lemma weight_nonneg (row : WeightRow) (m : ℕ) : 0 ≤ weight row m := by
  unfold weight
  positivity

lemma squareGain (m : ℕ) :
    (23567/100000:ℝ)*m - weight .square m ≤
      (lowerGain true true m + lowerGain true false m)/2 := by
  by_cases hm : m ≤ 10
  · interval_cases m <;> norm_num [weight,lowerGain,activeG] 
  · have hm' : 10 ≤ m := by omega
    have hmR : (10:ℝ) ≤ m := by exact_mod_cast hm'
    simp only [weight,lowerGain,min_eq_right hm',show m≠0 by omega,
      show m≠1 by omega,show m≠2 by omega,ite_false]
    norm_num [activeG,gainSlope]
    linarith

lemma squareWild (m : ℕ) :
    (23567/100000:ℝ)*m - weight .square m - 3 ≤
      (wildGain true true m + wildGain true false m)/2 := by
  by_cases hm : m < 5
  · interval_cases m <;> norm_num [weight,wildGain]
  · have hmR : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    simp only [wildGain,hm,ite_false]
    norm_num [gainSlope]
    linarith [weight_nonneg .square m]

lemma leftGain (high : Bool) (m : ℕ) :
    leftSlope high*m - weight (oddRow high) m ≤ lowerGain high true m := by
  by_cases hm : m ≤ 10
  · cases high <;> interval_cases m <;> norm_num [leftSlope,oddRow,weight,lowerGain,activeG]
  · have hm' : 10 ≤ m := by omega
    cases high <;>
      simp only [weight,lowerGain,min_eq_right hm',show m≠0 by omega,show m≠1 by omega,
        show m≠2 by omega,ite_false] <;>
      norm_num [leftSlope,oddRow,activeG,gainSlope] <;> ring_nf <;> norm_num

lemma leftWild (high : Bool) (m : ℕ) :
    leftSlope high*m - weight (oddRow high) m - 3 ≤ wildGain high true m := by
  by_cases hm : m < 5
  · cases high <;> interval_cases m <;> norm_num [leftSlope,oddRow,weight,wildGain]
  · have hmR : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    have hw := weight_nonneg (oddRow high) m
    cases high <;> simp only [wildGain,hm,ite_false] <;> norm_num [leftSlope,gainSlope] at * <;> linarith

lemma rightGain (high : Bool) (m : ℕ) :
    rightSlope high*m - smallPowerCost high m ≤ lowerGain high false m := by
  by_cases hm : m ≤ 10
  · cases high <;> interval_cases m <;>
      norm_num [rightSlope,smallPowerCost,powCutoff,lowerGain,activeG]
  · have hm' : 10 ≤ m := by omega
    have hmR : (10:ℝ) ≤ m := by exact_mod_cast hm'
    have he : ¬ (0 < m ∧ m < powCutoff high) := by cases high <;> simp [powCutoff] <;> omega
    cases high <;>
      simp only [lowerGain,min_eq_right hm',show m≠0 by omega,show m≠1 by omega,
        show m≠2 by omega,ite_false] <;>
      norm_num [rightSlope,smallPowerCost,he,activeG,gainSlope] <;> linarith

lemma rightWild (high : Bool) (m : ℕ) :
    rightSlope high*m - smallPowerCost high m - 3 ≤ wildGain high false m := by
  by_cases hm : m < 5
  · cases high <;> interval_cases m <;>
      norm_num [rightSlope,smallPowerCost,powCutoff,wildGain]
  · have hmR : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
    have hc : 0 ≤ smallPowerCost high m := by unfold smallPowerCost; split <;> norm_num
    cases high <;> simp only [wildGain,hm,ite_false] <;> norm_num [rightSlope,gainSlope] at * <;> linarith

end
end FactorialSeparation

namespace FactorialSeparation

open Real Finset OAI.NumberTheory.Beal.Cyclic
noncomputable section

lemma factorSupport (n : ℕ) (f : ℕ → ℕ → ℝ) (h0 : ∀ p, f p 0 = 0) :
    (fun p : Nat.Primes => f p.val (n.factorization p.val)).HasFiniteSupport := by
  classical
  refine (n.primeFactors.subtype Nat.Prime).finite_toSet.subset ?_
  intro p hp
  have h : f p.val (n.factorization p.val) ≠ 0 := hp
  change p ∈ n.primeFactors.subtype Nat.Prime
  simp only [mem_subtype, ← Nat.support_factorization, Finsupp.mem_support_iff]
  intro H
  exact h (by rw [H,h0])

lemma primeSum_factor (n : ℕ) (f : ℕ → ℕ → ℝ) (h0 : ∀ p, f p 0 = 0) :
    primeSum (fun p => f p.val (n.factorization p.val)) =
      n.factorization.sum (fun p k => f p k * log p) := by
  classical
  unfold primeSum
  change (∑ᶠ p : Nat.Primes, f p.val (n.factorization p.val) * log p.val) = _
  calc
    _ = ∑ p ∈ n.primeFactors.subtype Nat.Prime, f p.val (n.factorization p.val) * log p.val := by
      apply finsum_eq_sum_of_support_subset
      intro p hp
      have hp' : f p.val (n.factorization p.val) * log p.val ≠ 0 := hp
      have hh : p.val ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro he
        exact hp' (by rw [he,h0,zero_mul])
      exact Finset.mem_subtype.mpr hh
    _ = _ := by
      have hs := Finset.sum_subtype_eq_sum_filter (s := n.primeFactors) (p := Nat.Prime)
        (fun q : ℕ => f q (n.factorization q) * log q)
      refine hs.trans ?_
      have he : n.primeFactors.filter Nat.Prime = n.primeFactors :=
        Finset.filter_eq_self.2 fun _ h => (Nat.mem_primeFactors.1 h).1
      rw [he, ← Nat.support_factorization]
      rfl

lemma primeSum_natLog (n : ℕ) :
    primeSum (fun p => (n.factorization p.val : ℝ)) = log n := by
  rw [primeSum_factor n (fun _ k => (k:ℝ)) (by simp)]
  exact (Real.log_nat_eq_sum_factorization n).symm

lemma primeSum_mono {f g : Nat.Primes → ℝ} (hf : f.HasFiniteSupport)
    (hg : g.HasFiniteSupport) (h : ∀ p, f p ≤ g p) : primeSum f ≤ primeSum g :=
  finsum_le_finsum (hf.mul_left _) (hg.mul_left _) fun p =>
    mul_le_mul_of_nonneg_right (h p) (log_nonneg (by exact_mod_cast p.property.one_lt.le))

lemma primeSum_add {f g : Nat.Primes → ℝ} (hf : f.HasFiniteSupport)
    (hg : g.HasFiniteSupport) : primeSum (f+g) = primeSum f + primeSum g := by
  unfold primeSum
  simp only [Pi.add_apply,add_mul]
  exact finsum_add_distrib (hf.mul_left _) (hg.mul_left _)

lemma primeSum_sub {f g : Nat.Primes → ℝ} (hf : f.HasFiniteSupport)
    (hg : g.HasFiniteSupport) : primeSum (f-g) = primeSum f - primeSum g := by
  unfold primeSum
  simp only [Pi.sub_apply,sub_mul]
  exact finsum_sub_distrib (hf.mul_left _) (hg.mul_left _)

lemma primeSum_scale (c : ℝ) (f : Nat.Primes → ℝ) (hf : f.HasFiniteSupport) :
    primeSum ((fun _ => c)*f) = c * primeSum f := by
  classical
  unfold primeSum
  let a : Nat.Primes → ℝ := fun p => f p*log p.val
  have ha : a.HasFiniteSupport := hf.mul_left _
  have h₀ : Function.support a ⊆ ↑ha.toFinset := by
    intro p hp
    exact (Set.Finite.mem_toFinset ha).2 hp
  have h₁ : Function.support (fun p : Nat.Primes => c*a p) ⊆ ↑ha.toFinset := by
    intro p hp
    exact h₀ (right_ne_zero_of_mul hp)
  change (∑ᶠ p : Nat.Primes, (c*f p)*log p.val) = c * ∑ᶠ p : Nat.Primes, a p
  simp_rw [mul_assoc]
  change (∑ᶠ p : Nat.Primes, c*a p) = _
  rw [finsum_eq_sum_of_support_subset _ h₁, finsum_eq_sum_of_support_subset _ h₀,
    Finset.mul_sum]

def primePenalty (p : Nat.Primes) : ℝ :=
  (if p.val=2 then 2 else 0) + (if p.val=3 then 3 else 0)

lemma singleSupport (q : Nat.Primes) (a : ℝ) :
    (fun p : Nat.Primes => if p.val=q.val then a else 0).HasFiniteSupport := by
  refine (Set.finite_singleton q).subset ?_
  intro p hp
  have hp' : (if p.val=q.val then a else 0) ≠ 0 := hp
  by_cases he : p.val=q.val
  · exact Subtype.ext he
  · exact (hp' (by simp [he])).elim

lemma singlePrimeSum (q : Nat.Primes) (a : ℝ) :
    primeSum (fun p : Nat.Primes => if p.val=q.val then a else 0) = a * log q.val := by
  change (∑ᶠ p : Nat.Primes, (if p.val=q.val then a else 0)*log p.val) = _
  calc
    _ = (if q.val=q.val then a else 0)*log q.val := finsum_eq_single _ q (by
      intro p hp
      simp [show p.val≠q.val from fun h => hp (Subtype.ext h)])
    _ = _ := by simp

lemma penaltyFinite : primePenalty.HasFiniteSupport :=
  (singleSupport ⟨2, Nat.prime_two⟩ 2).add (singleSupport ⟨3, Nat.prime_three⟩ 3)

lemma penaltySum : primeSum primePenalty = 2*log 2 + 3*log 3 := by
  unfold primePenalty
  rw [show (fun p : Nat.Primes => (if p.val=2 then (2:ℝ) else 0) + (if p.val=3 then 3 else 0)) =
    (fun p : Nat.Primes => if p.val=2 then (2:ℝ) else 0) +
      (fun p : Nat.Primes => if p.val=3 then (3:ℝ) else 0) from rfl,
    primeSum_add (singleSupport ⟨2,Nat.prime_two⟩ 2) (singleSupport ⟨3,Nat.prime_three⟩ 3),
    singlePrimeSum ⟨2,Nat.prime_two⟩,singlePrimeSum ⟨3,Nat.prime_three⟩]
  rfl

def weightedFactorial (row : WeightRow) (n : ℕ) : ℝ :=
  primeSum (fun p => weight row (n.factorization p.val))

def smallPowWeight (high : Bool) (n : ℕ) : ℝ :=
  primeSum (fun p => smallPowerCost high (n.factorization p.val))

lemma weight_zero (row : WeightRow) : weight row 0 = 0 := by cases row <;> norm_num [weight]
lemma smallPowerCost_zero (high : Bool) : smallPowerCost high 0 = 0 := by simp [smallPowerCost]

lemma coprimeValZero {B C : ℕ} (hb : B ≠ 0) (hc : C ≠ 0) (hcop : B.Coprime C)
    (p : Nat.Primes) : B.factorization p.val = 0 ∨ C.factorization p.val = 0 := by
  by_contra! hh
  exact p.property.not_dvd_one (hcop ▸ Nat.dvd_gcd
    ((p.property.dvd_iff_one_le_factorization hb).2 (by omega))
    ((p.property.dvd_iff_one_le_factorization hc).2 (by omega)))

lemma pairGainOddBound {B C : ℕ} (hA : (Int.ofNat C - Int.ofNat B).natAbs = 1)
    (hb : B ≠ 0) (hc : C ≠ 0) (hcop : B.Coprime C) (high : Bool) (p : Nat.Primes) :
    leftSlope high * (B.factorization p.val : ℝ) +
      rightSlope high * (C.factorization p.val : ℝ) - weight (oddRow high) (B.factorization p.val) -
      smallPowerCost high (C.factorization p.val) - primePenalty p ≤ pairGain high B C p := by
  have hn := p.property.not_dvd_one
  have both := coprimeValZero hb hc hcop p
  by_cases hB : B.factorization p.val = 0
  · by_cases hC : C.factorization p.val = 0
    · simp only [hB,hC,Nat.cast_zero,mul_zero,add_zero,zero_sub,weight_zero,smallPowerCost_zero,
        sub_zero]
      unfold pairGain primePenalty
      simp only [hB,hC,hA,hn,not_false_eq_true,if_false,true_and,if_true]
      split <;> split <;> norm_num at *
    · have hpC : 0 < C.factorization p.val := Nat.pos_of_ne_zero hC
      have rwild := rightWild high (C.factorization p.val)
      have rplain := rightGain high (C.factorization p.val)
      unfold pairGain primePenalty
      simp only [hB, hC, true_and, if_false, Nat.cast_zero, mul_zero, zero_add, weight_zero,
        sub_zero, Nat.lt_irrefl, decide_false]
      split <;> split <;> norm_num at * <;> linarith
  · have hC := both.resolve_left hB
    have hpB : 0 < B.factorization p.val := Nat.pos_of_ne_zero hB
    have lwild := leftWild high (B.factorization p.val)
    have lplain := leftGain high (B.factorization p.val)
    unfold pairGain primePenalty
    simp only [hB, hC, false_and, if_false, Nat.cast_zero, mul_zero, add_zero,
      smallPowerCost_zero, sub_zero, hpB, decide_true]
    split <;> split <;> norm_num at * <;> linarith

lemma consecutiveHeight (global : Global Shape.Local) (high : Bool) {B C : ℕ}
    (hb : 0 < B) (hc : 0 < C) (hcop : B.Coprime C) (hcon : B+1=C ∨ C+1=B) :
    oddGamma high * log B < weightedFactorial (oddRow high) B + smallPowWeight high C + 20 := by
  classical
  let v : Nat.Primes → ℝ := fun p => (B.factorization p.val : ℝ)
  let w : Nat.Primes → ℝ := fun p => (C.factorization p.val : ℝ)
  let xv : Nat.Primes → ℝ := (fun _ => leftSlope high) * v
  let xw : Nat.Primes → ℝ := (fun _ => rightSlope high) * w
  let bv : Nat.Primes → ℝ := fun p => weight (oddRow high) (B.factorization p.val)
  let bw : Nat.Primes → ℝ := fun p => smallPowerCost high (C.factorization p.val)
  have vf : v.HasFiniteSupport := factorSupport B (fun _ n => (n:ℝ)) (by simp)
  have wf : w.HasFiniteSupport := factorSupport C (fun _ n => (n:ℝ)) (by simp)
  have xvf : xv.HasFiniteSupport := vf.mul_right _
  have xwf : xw.HasFiniteSupport := wf.mul_right _
  have bf : bv.HasFiniteSupport := factorSupport B (fun _ => weight (oddRow high)) (fun _ => weight_zero _)
  have cf : bw.HasFiniteSupport := factorSupport C (fun _ => smallPowerCost high) (fun _ => smallPowerCost_zero _)
  have hne : B ≠ C := by omega
  have hA : (Int.ofNat C - Int.ofNat B).natAbs = 1 := by
    change ((C : ℤ) - (B : ℤ)).natAbs = 1
    rcases hcon with h|h
    · have z : (C:ℤ) = B+1 := by exact_mod_cast h.symm
      rw [show (C:ℤ) - (B:ℤ) = 1 by omega]
      decide
    · have z : (B:ℤ) = C+1 := by exact_mod_cast h.symm
      rw [show (C:ℤ) - (B:ℤ) = -1 by omega]
      decide
  have hs := primeSum_mono ((((xvf.add xwf).sub bf).sub cf).sub penaltyFinite)
    (pairGain_finite high hb hc hne) (pairGainOddBound hA (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) hcop high)
  rw [primeSum_sub (((xvf.add xwf).sub bf).sub cf) penaltyFinite,
    primeSum_sub ((xvf.add xwf).sub bf) cf, primeSum_sub (xvf.add xwf) bf,
    primeSum_add xvf xwf, penaltySum] at hs
  change primeSum ((fun _ => leftSlope high) * v) + primeSum ((fun _ => rightSlope high) * w) -
    weightedFactorial (oddRow high) B - smallPowWeight high C - (2*log 2+3*log 3) ≤ _ at hs
  rw [primeSum_scale _ v vf, primeSum_scale _ w wf, show primeSum v = log B from primeSum_natLog B,
    show primeSum w = log C from primeSum_natLog C] at hs
  have hg := pairHeight global high hb hc hne hcop
  have hx := shapeBudget high
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hC : (0:ℝ) < C := by exact_mod_cast hc
  have hmax : log ((max B C : ℕ) : ℝ) ≤ log B + log 2 := by
    rw [← log_mul hB.ne' (by norm_num)]
    apply log_le_log (by exact_mod_cast (show 0 < max B C by omega))
    exact_mod_cast (show max B C ≤ B*2 by omega)
  have hmin : log B - log 2 ≤ log C := by
    have hl : log B ≤ log (C*2) :=
      log_le_log hB (by exact_mod_cast (show B ≤ C*2 by omega))
    rw [log_mul hC.ne' (by norm_num)] at hl
    linarith
  have hlB : 0 ≤ log (B:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  cases high <;> norm_num [oddGamma,leftSlope,rightSlope] at * <;>
    linarith [log_two_lt_d9,log_three_lt_d9]

end
end FactorialSeparation

namespace FactorialSeparation

open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
noncomputable section

theorem verifiedCyclicGlobal : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

def gapPenalty (A : ℕ) : Nat.Primes → ℝ :=
  fun p => if p.val ∣ A then 2/3 else 0

lemma gapPenaltyFinite {A : ℕ} (hA : A ≠ 0) : (gapPenalty A).HasFiniteSupport := by
  classical
  refine (A.primeFactors.subtype Nat.Prime).finite_toSet.subset ?_
  intro p hp
  have hp' : gapPenalty A p ≠ 0 := hp
  have hd : p.val ∣ A := by by_contra he; exact hp' (by simp [gapPenalty,he])
  exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.2 ⟨p.property,hd,hA⟩)

lemma gapPenaltyLog {A : ℕ} (hA : A ≠ 0) : primeSum (gapPenalty A) ≤ 2/3 * log A := by
  rw [← primeSum_natLog A, ← primeSum_scale _ _ (factorSupport A (fun _ n => (n:ℝ)) (by simp))]
  apply primeSum_mono (gapPenaltyFinite hA)
    ((factorSupport A (fun _ n => (n:ℝ)) (by simp)).mul_right _)
  intro p
  by_cases h : p.val ∣ A
  · have hf : (1:ℝ) ≤ ↑(A.factorization p.val) := by
      exact_mod_cast (p.property.dvd_iff_one_le_factorization hA).1 h
    simp only [gapPenalty,h,ite_true,Pi.mul_apply]
    linarith
  · simp only [gapPenalty,h,ite_false,Pi.mul_apply]
    positivity

lemma squarePointwise {B C : ℕ} (hb : B ≠ 0) (hc : C ≠ 0)
    (hcop : B.Coprime C) (p : Nat.Primes)
    (A : ℕ) (hA : (Int.ofNat C - Int.ofNat B).natAbs = A) :
    (23567/100000:ℝ)*((B*C).factorization p.val : ℝ) -
        weight .square ((B*C).factorization p.val) - primePenalty p - gapPenalty A p ≤
      (pairGain true B C p + pairGain true C B p)/2 := by
  have hs : (Int.ofNat B - Int.ofNat C).natAbs = A := by
    rw [← hA, ← Int.natAbs_neg]
    congr 1 <;> ring
  have pn : 0 ≤ primePenalty p := by unfold primePenalty; split <;> split <;> norm_num
  have gn : 0 ≤ gapPenalty A p := by unfold gapPenalty; split <;> norm_num
  rw [Nat.factorization_mul hb hc, Finsupp.add_apply]
  have hz := coprimeValZero hb hc hcop p
  by_cases hB : B.factorization p.val = 0
  · by_cases hC : C.factorization p.val = 0
    · unfold pairGain primePenalty gapPenalty
      simp only [hB,hC,hA,hs,zero_add,true_and,ite_true,Nat.cast_zero,mul_zero,weight_zero,sub_zero]
      split <;> split <;> split <;> norm_num at *
    · have hpC : 0 < C.factorization p.val := Nat.pos_of_ne_zero hC
      have hf := squareGain (C.factorization p.val)
      have hw := squareWild (C.factorization p.val)
      unfold pairGain
      simp only [hB,hC,hpC,true_and,and_false,false_and,ite_false,zero_add,add_zero,
        Nat.lt_irrefl,decide_false,decide_true]
      by_cases hp : p.val=3
      · have hp2 : p.val≠2 := by omega
        norm_num [hp,primePenalty] at hw ⊢
        linarith
      · simp only [hp,ite_false]
        linarith
  · have hC := hz.resolve_left hB
    have hpB : 0 < B.factorization p.val := Nat.pos_of_ne_zero hB
    have hf := squareGain (B.factorization p.val)
    have hw := squareWild (B.factorization p.val)
    unfold pairGain
    simp only [hB,hC,hpB,true_and,and_false,false_and,ite_false,zero_add,add_zero,
      Nat.lt_irrefl,decide_false,decide_true]
    by_cases hp : p.val=3
    · have hp2 : p.val≠2 := by omega
      norm_num [hp,primePenalty] at hw ⊢
      linarith
    · simp only [hp,ite_false]
      linarith

theorem balancedHeight {B C : ℕ}
    (hb : 0 < B) (hc : 0 < C) (hne : B ≠ C) (hcop : B.Coprime C)
    (hbal : ((max B C : ℕ):ℝ) ≤ 3*sqrt ((B*C:ℕ):ℝ)) :
    (69/1000:ℝ) * log ((B*C:ℕ):ℝ) <
      weightedFactorial .square (B*C) + (2/3:ℝ)*log (Int.ofNat C - Int.ofNat B).natAbs + 20 := by
  classical
  let A := (Int.ofNat C - Int.ofNat B).natAbs
  have hA : A ≠ 0 := by
    intro h
    have z : (C:ℤ) - (B:ℤ) = 0 := Int.natAbs_eq_zero.mp h
    exact hne (by exact_mod_cast (sub_eq_zero.mp z).symm)
  let v : Nat.Primes → ℝ := fun p => ((B*C).factorization p.val : ℝ)
  let w : Nat.Primes → ℝ := fun p => weight .square ((B*C).factorization p.val)
  let kv : Nat.Primes → ℝ := (fun _ => (23567/100000:ℝ))*v
  let e : Nat.Primes → ℝ := (fun _ => (1/2:ℝ))*(pairGain true B C + pairGain true C B)
  have vf : v.HasFiniteSupport := factorSupport (B*C) (fun _ k => (k:ℝ)) (by simp)
  have wf : w.HasFiniteSupport := factorSupport (B*C) (fun _ => weight .square) (fun _ => weight_zero _)
  have kf : kv.HasFiniteSupport := vf.mul_right _
  have g₁ := pairGain_finite true hb hc hne
  have g₂ := pairGain_finite true hc hb hne.symm
  have ef : e.HasFiniteSupport := (g₁.add g₂).mul_right _
  have h := primeSum_mono (((kf.sub wf).sub penaltyFinite).sub (gapPenaltyFinite hA)) ef (by
    intro p
    have h := squarePointwise (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) hcop p A rfl
    change kv p - w p - primePenalty p - gapPenalty A p ≤ (1/2:ℝ)*(pairGain true B C p + pairGain true C B p)
    convert h using 1 <;> ring)
  rw [primeSum_sub ((kf.sub wf).sub penaltyFinite) (gapPenaltyFinite hA),
    primeSum_sub (kf.sub wf) penaltyFinite, primeSum_sub kf wf, penaltySum] at h
  change primeSum ((fun _ => (23567/100000:ℝ))*v) - weightedFactorial .square (B*C) -
    (2*log 2+3*log 3) - primeSum (gapPenalty A) ≤
      primeSum ((fun _ => (1/2:ℝ))*(pairGain true B C + pairGain true C B)) at h
  rw [primeSum_scale _ _ vf, show primeSum v = log ((B*C:ℕ):ℝ) from primeSum_natLog (B*C),
    primeSum_scale _ _ (g₁.add g₂), primeSum_add g₁ g₂] at h
  have h1 := pairHeight verifiedCyclicGlobal true hb hc hne hcop
  have h2 := pairHeight verifiedCyclicGlobal true hc hb hne.symm hcop.symm
  rw [max_comm C B] at h2
  have h3 := shapeBudget true
  have h4 := gapPenaltyLog hA
  have hlP : 0 < ((B*C:ℕ):ℝ) := by exact_mod_cast (Nat.mul_pos hb hc)
  have hm : 0 < ((max B C:ℕ):ℝ) := by exact_mod_cast (show 0 < max B C by omega)
  have hmax := log_le_log hm hbal
  rw [log_mul (by norm_num) (sqrt_pos.2 hlP).ne',log_sqrt hlP.le] at hmax
  have hlog : 0 ≤ log ((B*C:ℕ):ℝ) := log_nonneg (by exact_mod_cast (Nat.mul_pos hb hc))
  change _ < weightedFactorial .square (B*C) + 2/3 * log (A:ℝ) + 20
  linarith [log_two_lt_d9,log_three_lt_d9]

end
end FactorialSeparation

namespace FactorialSeparation
open Real OAI.NumberTheory.Beal.Cyclic
noncomputable section

lemma weight_le_first (row : WeightRow) (m : ℕ) :
    weight row m ≤ weight row 1 := by
  by_cases h : m ≤ 10
  · cases row <;> interval_cases m <;> norm_num [weight]
  · have h10 : 10 ≤ m := by omega
    cases row <;> norm_num [weight,min_eq_right h10]

lemma weight_antitone_positive (row : WeightRow) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) : weight row b ≤ weight row a := by
  by_cases h : b ≤ 10
  · have ha10 : a ≤ 10 := hab.trans h
    cases row <;> interval_cases a <;> interval_cases b <;> norm_num [weight] at * <;> omega
  · have hb10 : 10 ≤ b := by omega
    by_cases h' : a ≤ 10
    · cases row <;> interval_cases a <;> norm_num [weight,min_eq_right hb10]
    · have ha10 : 10 ≤ a := by omega
      cases row <;> norm_num [weight,min_eq_right ha10,min_eq_right hb10]

lemma weight_divided (row : WeightRow) {x d : ℕ} (hx : x ≠ 0) (hd : d ≠ 0) :
    weightedFactorial row x ≤ weightedFactorial row (x*d) + weight row 1 * log d := by
  let u : Nat.Primes → ℝ := fun p => weight row (x.factorization p.val)
  let v : Nat.Primes → ℝ := fun p => weight row ((x*d).factorization p.val)
  let w : Nat.Primes → ℝ := fun p => (d.factorization p.val : ℝ)
  have uf : u.HasFiniteSupport := factorSupport x (fun _ => weight row) (fun _ => weight_zero _)
  have vf : v.HasFiniteSupport := factorSupport (x*d) (fun _ => weight row) (fun _ => weight_zero _)
  have wf : w.HasFiniteSupport := factorSupport d (fun _ n => (n:ℝ)) (by simp)
  have h := primeSum_mono uf (vf.add (wf.mul_right (fun _ => weight row 1))) (by
    intro p
    change weight row (x.factorization p.val) ≤
      weight row ((x*d).factorization p.val) + weight row 1 * (d.factorization p.val : ℝ)
    rw [Nat.factorization_mul hx hd,Finsupp.add_apply]
    by_cases hd0 : d.factorization p.val = 0
    · simp [hd0]
    · have hd1 : (1:ℝ) ≤ d.factorization p.val := by
        exact_mod_cast (show 1 ≤ d.factorization p.val by omega)
      nlinarith only [weight_nonneg row (x.factorization p.val+d.factorization p.val),
        weight_le_first row (x.factorization p.val),
        mul_nonneg (weight_nonneg row 1) (sub_nonneg.2 hd1)])
  rw [primeSum_add vf (wf.mul_right _),primeSum_scale _ _ wf,show primeSum w = log d from primeSum_natLog d] at h
  exact h

lemma smallPowWeight_le (high : Bool) {C d m k : ℕ}
    (hc : C ≠ 0) (hd : d ≠ 0) (hk : powCutoff high ≤ k) (he : C*d=m^k) :
    smallPowWeight high C ≤ (71/100:ℝ) * log d := by
  let u : Nat.Primes → ℝ := fun p => smallPowerCost high (C.factorization p.val)
  let v : Nat.Primes → ℝ := fun p => (d.factorization p.val : ℝ)
  have uf : u.HasFiniteSupport := factorSupport C (fun _ => smallPowerCost high) (fun _ => smallPowerCost_zero _)
  have vf : v.HasFiniteSupport := factorSupport d (fun _ n => (n:ℝ)) (by simp)
  have h := primeSum_mono uf (vf.mul_right (fun _ => (71/100:ℝ))) (by
    intro p
    change smallPowerCost high (C.factorization p.val) ≤ (71/100:ℝ) * (d.factorization p.val : ℝ)
    unfold smallPowerCost
    split
    · rename_i hp
      have hd1 : 1 ≤ d.factorization p.val := by
        by_contra! hh
        have he' := congrArg (fun t : ℕ => t.factorization p.val) he
        simp only [Nat.factorization_mul hc hd, Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at he'
        change C.factorization p.val + d.factorization p.val = k*m.factorization p.val at he'
        rw [show d.factorization p.val = 0 by omega,add_zero] at he'
        have hp' : 0 < m.factorization p.val := by
          by_contra! h0
          have hz : m.factorization p.val = 0 := by omega
          rw [hz,mul_zero] at he'
          omega
        have hf := Nat.mul_le_mul_left k (show 1 ≤ m.factorization p.val by omega)
        rw [mul_one,← he'] at hf
        omega
      have hR : (1:ℝ) ≤ d.factorization p.val := by exact_mod_cast hd1
      linarith
    · positivity)
  rwa [primeSum_scale _ _ vf,show primeSum v = log d from primeSum_natLog d] at h

theorem factorialOddBranch (high : Bool) {n d B C m k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (hb : 0 < B) (hc : 0 < C)
    (hB : B*d=n.factorial) (hC : C*d=m^k) (hcop : B.Coprime C)
    (hcon : B+1=C ∨ C+1=B) (hk : powCutoff high ≤ k) :
    oddGamma high * log (n.factorial : ℝ) <
      weightedFactorial (oddRow high) n.factorial + 2*log n + 20 := by
  have h := consecutiveHeight verifiedCyclicGlobal high hb hc hcop hcon
  have hb' := weight_divided (oddRow high) (Nat.ne_of_gt hb) (Nat.ne_of_gt hd)
  have hc' := smallPowWeight_le high (Nat.ne_of_gt hc) (Nat.ne_of_gt hd) hk hC
  rw [hB] at hb'
  have hl : log (n.factorial : ℝ) = log B + log d := by
    rw [← hB,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hdnR := log_le_log (by exact_mod_cast hd : (0:ℝ) < d) (by exact_mod_cast hdn : (d:ℝ) ≤ n)
  have hd0 := log_nonneg (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d)
  rw [hl]
  cases high <;> norm_num [oddGamma,oddRow,weight] at * <;> linarith

end
end FactorialSeparation
namespace FactorialSeparation

open Finset Real OAI.NumberTheory.Beal.Cyclic
noncomputable section

def factorialWeights (row : WeightRow) : List (ℕ × ℤ) :=
  match row with
  | .square => [(1,736),(2,-1000),(3,-808),(4,192),(5,-328),(6,566),(10,-92),
      (12,-422),(20,-138),(30,420),(60,-368)]
  | .cube => [(1,843),(2,-1000),(3,-946),(4,54),(5,-480),(6,574),(10,-129),
      (12,-368),(20,-185),(30,609),(60,-499)]
  | .higher => [(1,829),(2,-1001),(3,-950),(4,51),(5,-415),(6,559),(10,-109),
      (12,-317),(20,-157),(30,524),(60,-423)]

def factorialWindow (row : WeightRow) (t : ℕ) : ℤ :=
  ((factorialWeights row).map fun da => da.2 * (↑(t / da.1 : ℕ) : ℤ)).sum

lemma factorialWindow_add (row : WeightRow) (t : ℕ) :
    factorialWindow row (t+60) = factorialWindow row t := by
  have hh (d : ℕ) (hd : d ∣ 60) : (t+60)/d = t/d + 60/d := Nat.add_div_of_dvd_left hd
  cases row <;> simp only [factorialWindow,factorialWeights,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.fst,Prod.snd,hh 1 (by decide),hh 2 (by decide),
    hh 3 (by decide),hh 4 (by decide),hh 5 (by decide),hh 6 (by decide),hh 10 (by decide),
    hh 12 (by decide),hh 20 (by decide),hh 30 (by decide),hh 60 (by decide)] <;> norm_num <;> ring

lemma factorialWindow_period (row : WeightRow) (t : ℕ) :
    factorialWindow row t = factorialWindow row (t % 60) := by
  have hmul (k u : ℕ) : factorialWindow row (u + 60*k) = factorialWindow row u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,factorialWindow_add,ih]
  have hh := hmul (t/60) (t % 60)
  rwa [show t % 60 + 60 * (t / 60) = t by omega] at hh

def weightNumerator (r : WeightRow) (m : ℕ) : ℕ :=
  let xs := match r with
    | .square => [0,736,472,400,328,270,230,199,173,154,138]
    | .cube => [0,843,686,583,480,382,314,267,233,206,185]
    | .higher => [0,829,657,536,415,323,266,226,197,174,157]
  xs[min m 10]?.getD 0

lemma weight_eq_num (row : WeightRow) (m : ℕ) :
    weight row m = (weightNumerator row m : ℝ) / 1000 := by cases row <;> rfl

lemma window_cert (row : WeightRow) (t : Fin 60) :
    (weightNumerator row t.val : ℤ) ≤ factorialWindow row t.val := by
  cases row <;> revert t <;> decide +kernel

lemma window_nonneg (row : WeightRow) (t : ℕ) : 0 ≤ factorialWindow row t := by
  rw [factorialWindow_period]
  exact le_trans (Int.natCast_nonneg _) (window_cert row ⟨t % 60,Nat.mod_lt _ (by decide)⟩)

lemma weight_tail_le (row : WeightRow) {m : ℕ} (hm : 0 < m) :
    weight row 10 ≤ weight row m := by
  by_cases h : m ≤ 10
  · cases row <;> interval_cases m <;> norm_num [weight]
  · have he : 10 ≤ m := by omega
    cases row <;> simp [weight,min_eq_right he]

lemma window_le_weighted (row : WeightRow) (m : ℕ) :
    weight row m ≤ (factorialWindow row m : ℝ)/1000 +
      if 60 ≤ m then weight row 10 else 0 := by
  by_cases h : 60 ≤ m
  · rw [if_pos h]
    have he : 10 ≤ m := by omega
    have hw : weight row m = weight row 10 := by cases row <;> simp [weight,min_eq_right he]
    have hn : (0:ℝ) ≤ factorialWindow row m := by exact_mod_cast window_nonneg row m
    linarith
  · rw [if_neg h,add_zero,weight_eq_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast window_cert row ⟨m,by omega⟩

end
end FactorialSeparation

namespace FactorialSeparation
open Real Finset OAI.NumberTheory.Beal.Cyclic
noncomputable section

def logWindow (row : WeightRow) (n : ℕ) : ℝ :=
  ((factorialWeights row).map fun da => (da.2 : ℝ) * log ((n/da.1).factorial : ℝ)).sum

def valWindow (cs : List (ℕ × ℤ)) (n : ℕ) (p : Nat.Primes) : ℝ :=
  (cs.map fun da => (da.2 : ℝ) * ((n/da.1).factorial.factorization p.val : ℝ)).sum

lemma valWindow_support (cs : List (ℕ×ℤ)) (n : ℕ) :
    (valWindow cs n).HasFiniteSupport := by
  induction cs with
  | nil =>
    change (0 : Nat.Primes → ℝ).HasFiniteSupport
    exact Function.hasFiniteSupport_zero
  | cons da cs ih =>
    exact ((factorSupport (n/da.1).factorial (fun _ k => (k:ℝ)) (by simp)).mul_right
      (fun _ : Nat.Primes => (da.2:ℝ))).add ih

lemma valWindow_sum (cs : List (ℕ×ℤ)) (n : ℕ) :
    primeSum (valWindow cs n) =
      (cs.map fun da => (da.2:ℝ) * log ((n/da.1).factorial : ℝ)).sum := by
  induction cs with
  | nil =>
    simp [valWindow,primeSum]
  | cons da cs ih =>
    let v : Nat.Primes → ℝ := fun p => ((n/da.1).factorial.factorization p.val : ℝ)
    have hf : v.HasFiniteSupport := factorSupport (n/da.1).factorial (fun _ k => (k:ℝ)) (by simp)
    change primeSum (((fun _ => (da.2:ℝ))*v) + valWindow cs n) = _
    rw [primeSum_add (hf.mul_right _) (valWindow_support cs n),primeSum_scale _ _ hf,ih,
      show primeSum v = log ((n/da.1).factorial : ℝ) from primeSum_natLog _]
    rfl

lemma valWindow_expand (cs : List (ℕ×ℤ)) (n : ℕ) (p : Nat.Primes) :
    valWindow cs n p =
      ∑ i ∈ Ico 1 (n+1), (cs.map fun da => (da.2:ℝ) * (n/(p.val^i)/da.1:ℕ)).sum := by
  induction cs with
  | nil => simp [valWindow]
  | cons da cs ih =>
    have hh : Nat.log p.val (n/da.1) < n+1 :=
      (Nat.log_le_self _ _).trans_lt (Nat.lt_succ_of_le (Nat.div_le_self _ _))
    simp only [valWindow,List.map_cons,List.sum_cons,Nat.factorization_factorial p.property hh]
    rw [show (cs.map fun da => (da.2:ℝ) * ↑((n/da.1).factorial.factorization p.val)).sum =
      valWindow cs n p from rfl,ih,Nat.cast_sum,Finset.mul_sum,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm da.1]

lemma window_in_valWindow (row : WeightRow) (n : ℕ) (hn : 1 ≤ n) (p : Nat.Primes) :
    (factorialWindow row (n/p.val) : ℝ) ≤ valWindow (factorialWeights row) n p := by
  have balance (x : ℕ) :
      (factorialWindow row x : ℝ) =
        ((factorialWeights row).map fun da => (da.2:ℝ)*↑(x/da.1:ℕ)).sum := by
    unfold factorialWindow
    push_cast
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro da _
    simp only [Function.comp_apply, ← Int.natCast_div, Int.cast_mul, Int.cast_natCast]
  rw [valWindow_expand]
  calc
    _ = ((factorialWeights row).map fun da => (da.2:ℝ)*↑(n/(p.val^1)/da.1:ℕ)).sum := by
      rw [balance,pow_one]
    _ ≤ _ := by
      let f : ℕ → ℝ := fun i => ((factorialWeights row).map fun da =>
        (da.2:ℝ) * (↑(n/(p.val^i)/da.1:ℕ) : ℝ)).sum
      change f 1 ≤ ∑ i ∈ Ico 1 (n+1), f i
      have hh : (1:ℕ) ∈ Ico 1 (n+1) := mem_Ico.2 ⟨le_rfl,by omega⟩
      apply single_le_sum (f := f) (fun i _ => ?_) hh
      change 0 ≤ ((factorialWeights row).map fun da => (da.2:ℝ)*↑(n/(p.val^i)/da.1:ℕ)).sum
      rw [← balance]
      exact_mod_cast window_nonneg row (n/p.val^i)

lemma weight_antitone_factorial (row : WeightRow) (n : ℕ) (p : Nat.Primes) :
    weight row (n.factorial.factorization p.val) ≤ weight row (n/p.val) := by
  by_cases hp : p.val ≤ n
  · have hp' := Nat.div_pos hp p.property.pos
    have hh : Nat.log p.val n < n+1 := Nat.lt_succ_of_le (Nat.log_le_self _ _)
    have hfac : n/p.val ≤ n.factorial.factorization p.val := by
      rw [Nat.factorization_factorial p.property hh]
      conv_lhs => rw [← pow_one p.val]
      have hp2 := p.property.two_le
      have hi : (1:ℕ) ∈ Ico 1 (n+1) := mem_Ico.2 ⟨le_rfl,by omega⟩
      exact single_le_sum (f := fun i => n/p.val^i) (fun _ _ => Nat.zero_le _) hi
    exact weight_antitone_positive row hp' hfac
  · have hp' : n < p.val := lt_of_not_ge hp
    rw [Nat.factorization_factorial_eq_zero_of_lt hp',Nat.div_eq_of_lt hp']

def tailWeights (row : WeightRow) (n : ℕ) (p : Nat.Primes) : ℝ :=
  if 60 ≤ n / p.val then weight row 10 else 0

lemma tailWeights_finite (row : WeightRow) (n : ℕ) :
    (tailWeights row n).HasFiniteSupport := by
  refine ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hh : tailWeights row n p ≠ 0 := hp
  change p.val ≤ n
  by_contra! he
  apply hh
  simp [tailWeights,Nat.div_eq_of_lt he]

lemma tailWeights_sum (row : WeightRow) (n : ℕ) :
    primeSum (tailWeights row n) ≤ (weight row 10)*log 4*((n:ℝ)/60) := by
  classical
  let P := (Nat.primesLE (n/60)).subtype Nat.Prime
  have hle (p : Nat.Primes) : 60 ≤ n / p.val ↔ p.val ≤ n/60 := by
    rw [Nat.le_div_iff_mul_le p.property.pos, Nat.le_div_iff_mul_le (by decide : 0 < 60), Nat.mul_comm]
  have hmem (p : Nat.Primes) : p ∈ P ↔ p.val ≤ n/60 := by
    change p ∈ (Nat.primesLE (n/60)).subtype Nat.Prime ↔ _
    exact Finset.mem_subtype.trans (Nat.mem_primesLE.trans (and_iff_left p.property))
  have he : primeSum (tailWeights row n) = (weight row 10)* Chebyshev.theta ((n/60:ℕ):ℝ) := by
    unfold primeSum
    rw [finsum_eq_sum_of_support_subset (s := P) (fun p => tailWeights row n p*log p.val) (by
      intro p hp
      change p ∈ P
      apply (hmem p).2
      apply (hle p).1
      by_contra! hz
      exact hp (by simp [tailWeights,show ¬60 ≤ n/p.val by omega]))]
    rw [Chebyshev.theta_eq_sum_primesLE_log,Finset.mul_sum]
    have hh : ∑ p ∈ P, weight row 10*log p.val =
        ∑ p ∈ Nat.primesLE (n/60), weight row 10*log p :=
      (Finset.sum_subtype_eq_sum_filter (s := Nat.primesLE (n/60)) (p := Nat.Prime)
        (fun p : ℕ => weight row 10 * log p)).trans (by
          rw [Finset.filter_eq_self.2 (fun _ h => (Nat.mem_primesLE.1 h).2)])
    refine Eq.trans ?_ hh
    exact Finset.sum_congr rfl (fun p hp => by simp [tailWeights,(hle p).2 ((hmem p).1 hp)])
  rw [he]
  have hθ : Chebyshev.theta ((n/60:ℕ):ℝ) ≤ log 4 * ((n:ℝ)/60) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<60)).2
        exact_mod_cast Nat.div_mul_le_self n 60) (log_nonneg (by norm_num)))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hθ (weight_nonneg row 10)

theorem weightedFactorial_le_window (row : WeightRow) {n : ℕ} (hn : 1 ≤ n) :
    weightedFactorial row n.factorial ≤
      logWindow row n / 1000 + (weight row 10)*log 4*((n:ℝ)/60) := by
  let u : Nat.Primes → ℝ := fun p => weight row (n.factorial.factorization p.val)
  let v := valWindow (factorialWeights row) n
  let z : Nat.Primes → ℝ := (fun _ => (1/1000:ℝ))*v
  have uf : u.HasFiniteSupport := factorSupport n.factorial (fun _ => weight row) (fun _ => weight_zero _)
  have vf : v.HasFiniteSupport := valWindow_support _ _
  have zf : z.HasFiniteSupport := vf.mul_right _
  have h := primeSum_mono uf (zf.add (tailWeights_finite row n)) (by
    intro p
    have hh := window_le_weighted row (n/p.val)
    have hg := window_in_valWindow row n hn p
    have h0 := weight_antitone_factorial row n p
    change weight row (n.factorial.factorization p.val) ≤ (1/1000:ℝ)*v p + tailWeights row n p
    unfold tailWeights
    exact h0.trans (hh.trans (by dsimp [v]; linarith)))
  rw [primeSum_add zf (tailWeights_finite row n)] at h
  change weightedFactorial row n.factorial ≤ primeSum ((fun _ => (1/1000:ℝ))*v) +
    primeSum (tailWeights row n) at h
  rw [primeSum_scale _ _ vf,show primeSum v=logWindow row n from valWindow_sum _ _] at h
  linarith [tailWeights_sum row n]

end
end FactorialSeparation
namespace FactorialSeparation
open Real
noncomputable section

def balanceFn (x : ℝ) : ℝ := x*log x - x

lemma log_sandwich {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    (x-y)*log y ≤ balanceFn x-balanceFn y ∧
      balanceFn x-balanceFn y ≤ (x-y)*log x := by
  have hx : 0 < x := hy.trans_le hxy
  have h₁ := log_le_sub_one_of_pos (div_pos hy hx)
  have h₂ := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at h₁
  rw [log_div hx.ne' hy.ne'] at h₂
  have e1 := mul_le_mul_of_nonneg_left h₁ hx.le
  have e2 := mul_le_mul_of_nonneg_left h₂ hy.le
  have e₁ : x * (y / x - 1) = y-x := by field_simp
  have e₂ : y * (x / y - 1) = x-y := by field_simp
  rw [e₁] at e1
  rw [e₂] at e2
  unfold balanceFn
  constructor <;> linarith

lemma logFactorial_sandwich (n : ℕ) (hn : 0 < n) :
    balanceFn n + 1 ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ balanceFn ((n:ℝ)+1) + 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    norm_num [balanceFn]
    linarith [log_two_gt_d9]
  | succ m ih =>
    have hp : 0 < (m.succ : ℝ) := by positivity
    have hl := log_sandwich (x := (m.succ:ℝ)+1) hp (by linarith)
    have hu := log_sandwich (x := (m.succ:ℝ)+1+1) (y := (m.succ:ℝ)+1) (by positivity) (by linarith)
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    rw [show (m.succ:ℝ)+1-(m.succ:ℝ) = 1 by ring,one_mul] at hl
    rw [show (m.succ:ℝ)+1+1-((m.succ:ℝ)+1) = 1 by ring,one_mul] at hu
    have hh := ih (Nat.succ_pos _)
    exact ⟨by linarith [hl.2,hh.1],by linarith [hu.1,hh.2]⟩

lemma logFactorial_floor {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    |log (((n/d).factorial:ℕ):ℝ) - balanceFn ((n:ℝ)/d)| ≤ log ((n:ℝ)+1)+1 := by
  let m := n/d
  let x : ℝ := (n:ℝ)/d
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hm : 0 < m := Nat.div_pos hdn hd
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hmx : (m:ℝ) ≤ x := (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self n d)
  have hxm : x ≤ (m:ℝ)+1 := (div_le_iff₀ hdR).2 (by
    rw [← Nat.cast_succ,← Nat.cast_mul]
    have he : n ≤ (n/d+1)*d := (Nat.lt_div_mul_add hd : n < n/d*d+d).le.trans_eq (by ring)
    exact_mod_cast he)
  have hxn : x ≤ n := div_le_self (by positivity) (by exact_mod_cast hd)
  have hmn : (m:ℝ)+1 ≤ (n:ℝ)+1 := by linarith
  have hlx : log x ≤ log ((n:ℝ)+1) := log_le_log (hmR.trans_le hmx) (by linarith)
  have hlm : log ((m:ℝ)+1) ≤ log ((n:ℝ)+1) := log_le_log (by positivity) hmn
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog := log_nonneg (show 1 ≤ (n:ℝ)+1 by linarith [show (0:ℝ) ≤ n by positivity])
  have hb := logFactorial_sandwich m hm
  have h₁ := (log_sandwich hmR hmx).2
  have h₂ := (log_sandwich (hmR.trans_le hmx) hxm).2
  have hh₁ : (x-m)*log x ≤ log ((n:ℝ)+1) := by
    calc
      _ ≤ (x-m)*log ((n:ℝ)+1) := mul_le_mul_of_nonneg_left hlx (sub_nonneg.2 hmx)
      _ ≤ _ := by nlinarith only [mul_nonneg hlog (show 0 ≤ 1-(x-m) by linarith)]
  have hh₂ : ((m:ℝ)+1-x)*log ((m:ℝ)+1) ≤ log ((n:ℝ)+1) := by
    calc
      _ ≤ ((m:ℝ)+1-x)*log ((n:ℝ)+1) := mul_le_mul_of_nonneg_left hlm (by linarith)
      _ ≤ _ := by nlinarith only [mul_nonneg hlog (show 0 ≤ 1-((m:ℝ)+1-x) by linarith)]
  rw [abs_sub_le_iff]
  constructor <;> linarith [hb.1,hb.2]

end
end FactorialSeparation

namespace FactorialSeparation
open Real Finset OAI.NumberTheory.Beal.Cyclic
noncomputable section

def boundSlope (row : WeightRow) : ℝ :=
  match row with
  | .square => 623/1000
  | .cube => 761/1000
  | .higher => 732/1000

def normWeights (cs : List (ℕ × ℤ)) : ℝ :=
  (cs.map (fun da => |(da.2:ℝ)|)).sum

lemma scaledLogError (cs : List (ℕ × ℤ)) {n : ℕ}
    (h : ∀ da ∈ cs, 0 < da.1 ∧ da.1 ≤ n) :
    (cs.map fun da => (da.2 : ℝ)*log ((n/da.1).factorial : ℝ)).sum ≤
      (cs.map fun da => (da.2:ℝ)*balanceFn ((n:ℝ)/da.1)).sum +
        normWeights cs*(log ((n:ℝ)+1)+1) := by
  induction cs with
  | nil => simp [normWeights]
  | cons a cs ih =>
    have hn := (h a (by simp))
    have hlo := logFactorial_floor hn.1 hn.2
    let v : ℝ := log ((n/a.1).factorial : ℝ)
    let w : ℝ := balanceFn ((n:ℝ)/a.1)
    let L : ℝ := log ((n:ℝ)+1)+1
    have hb : (a.2:ℝ)*(v-w) ≤ |(a.2:ℝ)| *L := calc
      _ ≤ |(a.2:ℝ) * (v-w)| := le_abs_self _
      _ = |(a.2:ℝ)| * |v-w| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
    have hh := ih (fun da hx => h da (by simp [hx]))
    simp only [normWeights,List.map_cons,List.sum_cons] at ⊢
    change _ ≤ _ + normWeights cs * L at hh
    change (a.2:ℝ)*v+_ ≤ (a.2:ℝ)*w+_+(|(a.2:ℝ)|+normWeights cs)*L
    nlinarith only [hb,hh]

lemma expandedBalance {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    balanceFn (x/d) = (x/d)*(log x-1-log d) := by
  unfold balanceFn
  rw [log_div hx.ne' hd.ne']
  ring

lemma weightBoundRaw (row : WeightRow) {n : ℕ} (hn : 60 ≤ n) :
    logWindow row n/1000 + weight row 10*log 4*((n:ℝ)/60) ≤
      boundSlope row*n + 6*(log ((n:ℝ)+1)+1) := by
  let x : ℝ := n
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ log (x+1)+1 := by linarith [log_nonneg (show 1 ≤ x+1 by linarith)]
  have he := scaledLogError (factorialWeights row) (n := n) (by
    intro da hd
    cases row <;> simp [factorialWeights] at hd <;>
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega)
  have hnorm : normWeights (factorialWeights row) ≤ 6000 := by
    cases row <;> norm_num [normWeights,factorialWeights]
  have herror := mul_le_mul_of_nonneg_right hnorm hL
  have hlog :
      ((factorialWeights row).map fun da => (da.2:ℝ)*balanceFn (x/da.1)).sum/1000 +
        weight row 10*log 4*(x/60) ≤ x*boundSlope row := by
    let logs : ℝ → ℝ → ℝ → ℝ := fun a b c => a*log 2+b*log 3+c*log 5
    have l4 : log (4:ℝ) = 2*log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num
    have l6 : log (6:ℝ) = log 2+log 3 := by rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
    have l10 : log (10:ℝ) = log 2+log 5 := by rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    have l12 : log (12:ℝ) = 2*log 2+log 3 := by
      rw [show (12:ℝ)=4*3 by norm_num,log_mul (by norm_num) (by norm_num),l4]
    have l20 : log (20:ℝ) = 2*log 2+log 5 := by
      rw [show (20:ℝ)=4*5 by norm_num,log_mul (by norm_num) (by norm_num),l4]
    have l30 : log (30:ℝ) = log 2+log 3+log 5 := by
      rw [show (30:ℝ)=6*5 by norm_num,log_mul (by norm_num) (by norm_num),l6]
    have l60 : log (60:ℝ) = 2*log 2+log 3+log 5 := by
      rw [show (60:ℝ)=12*5 by norm_num,log_mul (by norm_num) (by norm_num),l12]
    have l5q : log (5/4:ℝ) ≤ 224/1000 := by
      rw [log_le_iff_le_exp (by norm_num)]
      exact (by norm_num [Finset.sum_range_succ,Nat.factorial] : (5/4:ℝ) ≤
        ∑ i ∈ range 8, (224/1000:ℝ)^i / i.factorial).trans
          (sum_le_exp_of_nonneg (by norm_num) 8)
    have l5 : log (5:ℝ) < 1611/1000 := by
      rw [log_div (by norm_num) (by norm_num),l4] at l5q
      linarith [log_two_lt_d9]
    have h2 (d : ℕ) (hd : 0 < d) := expandedBalance hx (show (0:ℝ)<(d:ℝ) by exact_mod_cast hd)
    have hmain :
        ((factorialWeights row).map fun da => (da.2:ℝ)*balanceFn (x/da.1)).sum/1000 +
          weight row 10*log 4*(x/60) =
        x * (match row with
          | .square => logs 24352 12138 4430 /60000
          | .cube => logs 28354 14301 6370 /60000
          | .higher => logs 27788 14370 5480 /60000) := by
      cases row <;>
        simp only [factorialWeights,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.fst,Prod.snd,
          h2 1 (by decide),h2 2 (by decide),h2 3 (by decide),h2 4 (by decide),h2 5 (by decide),
          h2 6 (by decide),h2 10 (by decide),h2 12 (by decide),h2 20 (by decide),h2 30 (by decide),h2 60 (by decide)] <;>
        norm_num [weight,logs,l4,l6,l10,l12,l20,l30,l60] <;> ring
    exact hmain.trans_le (mul_le_mul_of_nonneg_left (by
      cases row <;> norm_num [boundSlope,logs] <;> linarith [log_two_lt_d9,log_three_lt_d9,l5]) hx.le)
  change logWindow row n / 1000 + _ ≤ boundSlope row*x + _
  unfold logWindow
  change _ ≤ ((factorialWeights row).map fun da => (da.2:ℝ)*balanceFn (x/da.1)).sum + _ at he
  linarith only [he,herror,hlog]

theorem weightedFactorial_explicit (row : WeightRow) {n : ℕ} (hn : 60 ≤ n) :
    weightedFactorial row n.factorial ≤ boundSlope row*n + 6*(log ((n:ℝ)+1)+1) :=
  (weightedFactorial_le_window row (by omega)).trans (weightBoundRaw row hn)

end
end FactorialSeparation

namespace FactorialSeparation
open Real Finset
noncomputable section

def cutoffIndex : WeightRow → ℕ
  | .square => 30000
  | .cube => 4000000
  | .higher => 10000

def indexSlope : WeightRow → ℝ
  | .square => 69/1000
  | .cube => 548/10000
  | .higher => 946/10000

lemma cutoffNumeric (row : WeightRow) :
    boundSlope row + 172/(cutoffIndex row:ℝ) <
      indexSlope row * (log (cutoffIndex row:ℝ)-1) := by
  have l125 : (223/1000:ℝ) ≤ log (5/4:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_bound' (x := (223/1000:ℝ)) (by norm_num) (by norm_num) (n:=8) (by decide)).trans
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  have l4 : log (4:ℝ)=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  rw [log_div (by norm_num) (by norm_num),l4] at l125
  have l5 : (1609/1000:ℝ) < log 5 := by linarith [log_two_gt_d9]
  have l10 : log (10:ℝ) = log 2+log 5 := by rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  have l30000 : log (30000:ℝ) = log 3+4*log 10 := by
    rw [show (30000:ℝ)=3*10^4 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  have l4000000 : log (4000000:ℝ) = 2*log 2+6*log 10 := by
    rw [show (4000000:ℝ)=4*10^6 by norm_num,log_mul (by norm_num) (by norm_num),l4,log_pow]
    norm_num
  have l10000 : log (10000:ℝ) = 4*log 10 := by
    rw [show (10000:ℝ)=10^4 by norm_num,log_pow]
    norm_num
  cases row <;> norm_num [cutoffIndex,indexSlope,boundSlope,l30000,l4000000,l10000,l10] <;>
    linarith [log_two_gt_d9,log_three_gt_d9,l5]

lemma cutoffPos (row : WeightRow) : 0 < cutoffIndex row := by cases row <;> decide
lemma slopePos (row : WeightRow) : 0 < indexSlope row := by cases row <;> norm_num [indexSlope]

theorem weightedFactorial_gap (row : WeightRow) {n : ℕ} (hn : cutoffIndex row ≤ n) :
    weightedFactorial row n.factorial + 2*log n + 22 <
      indexSlope row * log (n.factorial : ℝ) := by
  let L : ℝ := cutoffIndex row
  let x : ℝ := n
  have hLn : L ≤ x := by dsimp [L,x]; exact_mod_cast hn
  have hL : 0 < L := by dsimp [L]; exact_mod_cast cutoffPos row
  have hx : 0 < x := hL.trans_le hLn
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n from (cutoffPos row).trans_le hn)
  have hratio : 1 ≤ x/L := (le_div_iff₀ hL).2 (by linarith)
  have hl : log L < 17 := by
    have hL2 : L ≤ (2:ℝ)^24 := by cases row <;> norm_num [L,cutoffIndex]
    have h := log_le_log hL hL2
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hlogn : log x ≤ 17*(x/L) := by
    have h := log_le_sub_one_of_pos (div_pos hx hL)
    rw [log_div hx.ne' hL.ne'] at h
    linarith
  have hlogn' : log (x+1) ≤ 18*(x/L) := by
    have h := log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ)<x+1) hx)
    rw [log_div (by positivity : x+1 ≠ 0) hx.ne',add_div,div_self hx.ne',add_sub_cancel_left] at h
    have hi : (1:ℝ)/x ≤ 1 := (div_le_iff₀ hx).2 (by linarith)
    linarith
  have hcost : 6*(log (x+1)+1)+2*log x+22 ≤ 172*(x/L) := by
    linarith
  have hW := weightedFactorial_explicit row (n := n) ((by cases row <;> decide : 60 ≤ cutoffIndex row).trans hn)
  have hFL := (logFactorial_sandwich n ((cutoffPos row).trans_le hn)).1
  have hA := mul_lt_mul_of_pos_right (cutoffNumeric row) hx
  have hD : indexSlope row * (balanceFn x+1) ≤ indexSlope row*log (n.factorial:ℝ) :=
    mul_le_mul_of_nonneg_left hFL (slopePos row).le
  change weightedFactorial row n.factorial + 2 * log x + 22 < _
  have e1 : (boundSlope row+172/L)*x = boundSlope row*x + 172*(x/L) := by ring
  have e2 : indexSlope row * (log x-1)*x + indexSlope row = indexSlope row * (balanceFn x+1) := by
    unfold balanceFn
    ring
  have hE : indexSlope row * (log L-1)*x ≤ indexSlope row * (log x-1)*x := by
    have hz := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (log_le_log hL hLn) 1) ((slopePos row).le)) hx.le
    exact hz
  change (boundSlope row+172/L)*x < indexSlope row*(log L-1)*x at hA
  change weightedFactorial row n.factorial ≤ boundSlope row*x+6*(log (x+1)+1) at hW
  rw [e1] at hA
  rw [← e2] at hD
  linarith [slopePos row]

end
end FactorialSeparation

namespace FactorialSeparation
open Real Finset OAI.NumberTheory.Beal.Cyclic
noncomputable section

theorem factorialSquareBranch {n a m : ℕ}
    (hn : 1 ≤ n) (ha : 0 < a) (han : a^2 ≤ n)
    (hm : m^2=n.factorial+a^2) :
    (69/1000:ℝ) * log (n.factorial : ℝ) <
      weightedFactorial .square n.factorial + 2*log n + 22 := by
  have haL : a < m := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    have hp := Nat.factorial_pos n
    omega
  let u := m-a
  let v := m+a
  let g := u.gcd v
  let B := u/g
  let C := v/g
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hgu : g ∣ u := Nat.gcd_dvd_left _ _
  have hgv : g ∣ v := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have huB : B*g=u := Nat.div_mul_cancel hgu
  have hvC : C*g=v := Nat.div_mul_cancel hgv
  have hb : 0 < B := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,zero_mul] at huB
    exact hu.ne' huB.symm
  have hc : 0 < C := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,zero_mul] at hvC
    exact hv.ne' hvC.symm
  have hcop : B.Coprime C := Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
  have hd : C > B := by
    by_contra! h
    have hh := Nat.mul_le_mul_right g h
    rw [huB,hvC] at hh
    dsimp [u,v] at hh
    omega
  have hprod : B*C*g^2=n.factorial := by
    calc
      _ = (B*g)*(C*g) := by ring
      _ = u*v := by rw [huB,hvC]
      _ = _ := by
        apply Int.ofNat_inj.1
        dsimp [u,v]
        push_cast [Nat.cast_sub haL.le]
        have hm' : (m:ℤ)^2 = (n.factorial:ℤ)+(a:ℤ)^2 := by exact_mod_cast hm
        linear_combination hm'
  have hgDiv : g ∣ 2*a := by
    have z := Nat.dvd_sub hgv hgu
    simpa [u,v, show m+a-(m-a)=2*a by omega] using z
  have hg_le : g ≤ 2*a := Nat.le_of_dvd (by omega) hgDiv
  have hA : (Int.ofNat C - Int.ofNat B).natAbs ≤ 2*a := by
    have hx : (C-B)*g=2*a := by
      rw [Nat.sub_mul,hvC,huB]
      dsimp [u,v]
      omega
    have hdvd : (C-B) ∣ 2*a := ⟨g,hx.symm⟩
    have hh := Nat.le_of_dvd (by omega : 0 < 2*a) hdvd
    have hsub : (Int.ofNat C - Int.ofNat B).natAbs = C-B := by
      change ((C:ℤ)-(B:ℤ)).natAbs = C-B
      rw [← Nat.cast_sub hd.le]
      simp
    rwa [hsub]
  have hNf : a^2 ≤ n.factorial := han.trans (Nat.self_le_factorial n)
  have hsize : (m+a)^2 ≤ 9*n.factorial := by
    have hh : 2*m*a ≤ m^2+a^2 := by
      have hnZ : (0:ℤ) ≤ ((m:ℤ)-(a:ℤ))^2 := sq_nonneg _
      exact_mod_cast (by nlinarith only [hnZ] : 2*(m:ℤ)*(a:ℤ) ≤ (m:ℤ)^2+(a:ℤ)^2)
    have hs : (m+a)^2=m^2+a^2+2*m*a := by ring
    omega
  have hCsize : C^2 ≤ 9*(B*C) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g^2 by positivity)
    rw [show 9*(B*C)*g^2=9*(B*C*g^2) by ring,hprod,← mul_pow,hvC]
    exact hsize
  have hbal : ((max B C:ℕ):ℝ) ≤ 3*sqrt ((B*C:ℕ):ℝ) := by
    rw [max_eq_right hd.le]
    have hR : (C:ℝ)^2 ≤ 9*((B*C:ℕ):ℝ) := by exact_mod_cast hCsize
    have hs := sq_sqrt (show (0:ℝ) ≤ ((B*C:ℕ):ℝ) by positivity)
    by_contra! hbad
    have hpos : 0 < (C:ℝ) + 3*sqrt ((B*C:ℕ):ℝ) := by positivity
    have hp := mul_pos (sub_pos.2 hbad) hpos
    nlinarith only [hR,hs,hp]
  have hh := balancedHeight hb hc (by omega : B ≠ C) hcop hbal
  have hh' := weight_divided .square (by positivity : B*C ≠ 0) (by positivity : g^2 ≠ 0)
  rw [hprod,Nat.cast_pow,log_pow] at hh'
  have hlogprod : log (n.factorial : ℝ) = log ((B*C:ℕ):ℝ) + 2*log g := by
    rw [← hprod,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow]
    norm_num
  have hlogg : log (g:ℝ) ≤ log 2 + log a := by
    have hu := log_le_log (by positivity : (0:ℝ) < g) (by exact_mod_cast hg_le : (g:ℝ) ≤ (2:ℝ)*a)
    rwa [log_mul (by norm_num) (by positivity)] at hu
  have hlogA : log ((Int.ofNat C - Int.ofNat B).natAbs:ℝ) ≤ log 2 + log a := by
    have ha' : 0 < (Int.ofNat C - Int.ofNat B).natAbs := by
      have h : (Int.ofNat C - Int.ofNat B).natAbs ≠ 0 := by
        intro hz
        have hBC := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
        exact (ne_of_gt hd) (Int.ofNat_inj.1 hBC)
      omega
    have hz : (0:ℝ) < ((Int.ofNat C - Int.ofNat B).natAbs : ℝ) := by exact_mod_cast ha'
    have hz' : ((Int.ofNat C - Int.ofNat B).natAbs : ℝ) ≤ (2:ℝ)*a := by exact_mod_cast hA
    have h := log_le_log hz hz'
    rwa [log_mul (by norm_num) (by positivity)] at h
  have hnL : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have haL' : 2*log (a:ℝ) ≤ log n := by
    have h := log_le_log (by positivity : (0:ℝ) < (a:ℝ)^2) (by exact_mod_cast han : (a:ℝ)^2 ≤ n)
    rwa [log_pow,Nat.cast_ofNat] at h
  norm_num [weight] at hh'
  rw [hlogprod]
  linarith [log_two_lt_d9]

end
end FactorialSeparation

namespace FactorialSeparation
open Nat Finset

lemma exp_step (j : ℕ) : j + 4 ≤ 2^(j+2) := by
  induction j with
  | zero => decide
  | succ j h =>
    rw [show j+1+2 = (j+2)+1 by omega, pow_succ]
    omega

lemma valuation_lt_factorial {n d p : ℕ} (hn : 8 ≤ n)
    (hd : 0 < d) (hdn : d ≤ n) (hp : p.Prime) (hpn : 2*p ≤ n) :
    d.factorization p < n.factorial.factorization p := by
  let e := d.factorization p
  have he : p^e ≤ n := (Nat.le_of_dvd hd (Nat.ordProj_dvd d p)).trans hdn
  have hf : n / p ≤ n.factorial.factorization p := by
    have hlog : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using (show p≤n by omega))
    rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))]
    exact le_trans (by simp) (Finset.single_le_sum (f := fun i : ℕ => n/p^i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr (by omega : 1 ≤ 1 ∧ 1 < Nat.log p n + 1)))
  suffices h : e + 1 ≤ n/p by
    change e < n.factorial.factorization p
    omega
  apply (Nat.le_div_iff_mul_le hp.pos).2
  obtain he0 | he1 | he2 | he3 : e=0 ∨ e=1 ∨ e=2 ∨ 3≤e := by omega
  · simp [he0]; omega
  · simpa [he1] using hpn
  · by_cases ht : p = 2
    · simp [he2, ht]; omega
    · have h3p : 3 ≤ p := by have := hp.two_le; omega
      calc
        (e+1)*p ≤ p*p := Nat.mul_le_mul_right _ (by omega)
        _ ≤ n := by simpa [he2, pow_two] using he
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le he3
    calc
      (e+1)*p ≤ 2^(j+2)*p := Nat.mul_le_mul_right _ (by have := exp_step j; omega)
      _ ≤ p^(j+2)*p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le _)
      _ = p^e := by rw [← pow_succ, hj]; congr 1 <;> omega
      _ ≤ n := he

lemma factorization_close {a b d p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hp : p.Prime) (hl : d.factorization p < a.factorization p)
    (he : b = a+d ∨ a = b+d) : b.factorization p = d.factorization p := by
  let t := d.factorization p
  have d₀ : p^t ∣ d := Nat.ordProj_dvd d p
  have a₁ : p^(t+1) ∣ a := (hp.pow_dvd_iff_le_factorization ha).2 (by omega)
  have a₀ : p^t ∣ a := (pow_dvd_pow p (by omega : t ≤ t+1)).trans a₁
  have b₀ : p^t ∣ b := by
    rcases he with e|e
    · rw [e]; exact dvd_add a₀ d₀
    · have h : b = a-d := by omega
      rw [h]; exact Nat.dvd_sub a₀ d₀
  have b₁ : ¬ p^(t+1) ∣ b := by
    intro b₁
    have d₁ : p^(t+1) ∣ d := by
      rcases he with e|e
      · have h : d = b-a := by omega
        rw [h]; exact Nat.dvd_sub b₁ a₁
      · have h : d = a-b := by omega
        rw [h]; exact Nat.dvd_sub a₁ b₁
    have h := (hp.pow_dvd_iff_le_factorization hd).1 d₁
    omega
  have h1 := (hp.pow_dvd_iff_le_factorization hb).1 b₀
  have h2 : ¬ t+1 ≤ b.factorization p :=
    fun h => b₁ ((hp.pow_dvd_iff_le_factorization hb).2 h)
  omega

lemma lowerPrimeOfFactorial {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hlt : n < 2*p) : n.factorial.factorization p = 1 := by
  have hp2 : n < p^2 := by
    have h2 := Nat.mul_le_mul_right p hp.two_le
    simpa [pow_two] using hlt.trans_le h2
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega) hp2)]
  have ho : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [ho, Finset.sum_singleton, pow_one]
  exact le_antisymm
    (by have := (Nat.div_lt_iff_lt_mul hp.pos).2 hlt; omega)
    ((Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hpn))

lemma not_factorial_power {n m k : ℕ} (hn : 8 ≤ n) (hk : 2 ≤ k) :
    n.factorial ≠ m^k := by
  intro eq
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have h := lowerPrimeOfFactorial hp (by omega : p≤n) (by omega : n<2*p)
  rw [eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
  have h₁ : 0 < m.factorization p := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at h
  exact (show ¬ k*m.factorization p = 1 by
    have := Nat.mul_le_mul hk (show 1 ≤ m.factorization p by omega)
    omega) h

lemma displacement {n m k d : ℕ} (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hd : 0<d) (hnd : d≤n)
    (h : m^k = n.factorial+d ∨ n.factorial = m^k+d) :
    (d.Prime ∧ n < 2*d) ∨ ∃ a : ℕ, 0<a ∧ a ∣ m ∧ d=a^k := by
  by_cases bad : ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ n < 2*p
  · obtain ⟨p,hp,hpd,hpn⟩ := bad
    obtain ⟨t,ht⟩ := hpd
    have h1 : t = 1 := by
      by_contra! e
      have tpos : 0 < t := by by_contra! ht0; simp [show t=0 by omega] at ht; omega
      have hh := Nat.mul_le_mul_left p (show 2≤t by omega)
      rw [← ht] at hh
      omega
    subst t
    left
    simpa [ht] using And.intro hp hpn
  let a := Nat.floorRoot k d
  have ha0 : a ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, by omega⟩
  have hfac (p : ℕ) : d.factorization p = k * m.factorization p ∨ d.factorization p = 0 := by
    by_cases hz : d.factorization p = 0
    · exact Or.inr hz
    left
    have pp : p.Prime := by
      by_contra hp
      exact hz (Nat.factorization_eq_zero_of_not_prime _ hp)
    have hdp := (pp.dvd_iff_one_le_factorization (by omega : d ≠ 0)).2 (by omega)
    have hpn : 2*p≤n := by
      by_contra! badp
      exact bad ⟨p,pp,hdp,badp⟩
    have hf := factorization_close n.factorial_ne_zero (pow_ne_zero _ (by omega : m ≠ 0))
      (by omega : d ≠ 0) pp (valuation_lt_factorial hn hd hnd pp hpn) h
    simpa [Nat.factorization_pow] using hf.symm
  right
  refine ⟨a, Nat.pos_of_ne_zero ha0, ?_, ?_⟩
  · rw [← Nat.factorization_le_iff_dvd ha0 (by omega : m ≠ 0)]
    intro p
    change (Nat.floorRoot k d).factorization p ≤ m.factorization p
    rw [Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
    rcases hfac p with e|e <;> simp [e, Nat.mul_comm k, show k>0 by omega]
  · apply Nat.factorization_inj (by omega : d ≠ 0) (pow_ne_zero k ha0)
    ext p
    rw [Nat.factorization_pow]
    change d.factorization p = k * (Nat.floorRoot k d).factorization p
    rw [Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
    rcases hfac p with e|e
    · rw [e, Nat.floorDiv_eq_div, Nat.mul_comm k, Nat.mul_div_cancel _ (by omega : 0<k), Nat.mul_comm]
    · simp [e]


lemma half_lt_base {n m k d : ℕ} (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hd : 0 < d) (hdn : d ≤ n)
    (heq : m^k = n.factorial + d ∨ n.factorial = m^k + d) : n < 2*m := by
  by_contra! hn'
  have hdiv : m^k ∣ d := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega : m ≠ 0)) (by omega : d ≠ 0)]
    intro p
    change (m^k).factorization p ≤ d.factorization p
    by_cases h0 : (m^k).factorization p = 0
    · rw [h0]; omega
    · have hp : p.Prime := by
        by_contra hnpr
        exact h0 (Nat.factorization_eq_zero_of_not_prime _ hnpr)
      have hpm : p ∣ m := hp.dvd_of_dvd_pow ((hp.dvd_iff_one_le_factorization
        (pow_ne_zero k (by omega : m ≠ 0))).2 (by omega))
      have hpmn := Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega : 0 < m) hpm)
      exact (factorization_close n.factorial_ne_zero (pow_ne_zero _ (by omega : m ≠ 0))
        (by omega : d ≠ 0) hp (valuation_lt_factorial hn hd hdn hp (by omega)) heq).le
  have hb := Nat.le_of_dvd hd hdiv
  have hf := Nat.factorial_le (show 2 ≤ n-1 by omega)
  have hbig : 2*n < n.factorial := by
    have h5 := Nat.factorial_le (show 3 ≤ n-1 by omega)
    have h'mul := Nat.mul_le_mul_left n h5
    have hh : n.factorial = n * (n-1).factorial := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [Nat.factorial_succ]
    rw [hh]
    norm_num at h'mul
    omega
  omega
end FactorialSeparation
