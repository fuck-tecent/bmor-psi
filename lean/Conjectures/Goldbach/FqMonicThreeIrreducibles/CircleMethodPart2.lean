import Conjectures.Goldbach.FqMonicThreeIrreducibles.CircleMethodPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.ElementaryDegreesPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.ElementaryQuinticLarge

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical

theorem row_z_cap (r:Row) (hs:r.Sound) (q:ℕ) (hqq:r.q≤q) :
    1/(1-(q:ℝ)/((q:ℝ)-1)^2)≤(r.z:ℝ) ∧ 0≤(r.z:ℝ) := by
  let x:ℝ:=q
  let y:ℝ:=r.q
  have hxy:y≤x:=by dsimp [x,y];exact_mod_cast hqq
  have hy:5≤y:=by dsimp [y];exact_mod_cast hs.1
  have y2:0<(y-1)^2:=pow_pos (by linarith) _
  have x2:0<(x-1)^2:=pow_pos (by linarith) _
  have f:y/(y-1)^2<1:=(div_lt_one y2).mpr (by nlinarith [sq_nonneg (y-5)])
  have g:x/(x-1)^2≤y/(y-1)^2:=by
    apply (div_le_div_iff₀ x2 y2).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0≤x*y-1 by nlinarith [mul_nonneg (show 0≤x-1 by linarith) (show 0≤y by linarith)])]
  unfold Row.z
  push_cast
  change 1/(1-x/(x-1)^2)≤1/(1-y/(y-1)^2) ∧ 0≤1/(1-y/(y-1)^2)
  have hp:0<1-y/(y-1)^2:=by linarith
  exact ⟨one_div_le_one_div_of_le hp (by linarith), (one_div_pos.mpr hp).le⟩

theorem real_list_range (n:ℕ) (f:ℕ→ℚ) :
    (((List.range n).map f).sum:ℝ) = ∑k∈Finset.range n,(f k:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem row_centre_list (r:Row) :
    r.centreErrors = (List.range r.central).map (fun i=>r.bound (i+1) 0 0) := by
  simp only [Row.centreErrors,Row.bound,Nat.add_zero,Nat.sub_zero]

theorem row_centre_sums (r:Row) :
    (∑k∈Finset.range (r.central+1),(r.bound k 0 0:ℝ))=(r.centreErrors.sum:ℝ) ∧
    (∑k∈Finset.range (r.central+1),(r.bound k 0 0:ℝ)^2)=(r.squareSum:ℝ) := by
  have hz:r.bound 0 0 0=0:=by simp [Row.bound]
  constructor
  · rw [row_centre_list,real_list_range,Finset.sum_range_succ']
    simp [hz]
  · unfold Row.squareSum
    rw [row_centre_list,List.map_map,real_list_range,Finset.sum_range_succ']
    simp [hz,pow_two]

variable {K:Type*} [Field K] [Fintype K]

theorem row_centre_terms (r:Row) (hs:r.Sound) (hq:r.q≤Fintype.card K) (ψ:AddChar K ℂ) (hψ:ψ≠1) :
    let m:=r.m
    let D:=r.central
    let C:=rationalCentres (K:=K) m D
    let z:=fun a=>‖routedModel m D ψ none a‖
    (∑i∈C,z i^2*radialError m D i) ≤ (r.z:ℝ)*(r.centreErrors.sum:ℝ) ∧
    (∑i∈C,z i^2*(radialError m D i)^2)≤(r.z:ℝ)*(r.squareSum:ℝ) := by
  classical
  let m:=r.m
  let D:=r.central
  let C:=rationalCentres (K:=K) m D
  let z:=fun a=>‖routedModel m D ψ none a‖
  let e:=fun k=>bRadius (Fintype.card K) m k 0 0
  have hD : 2*D≤m:=by have h:=hs.2.2.1;dsimp [D,m];omega
  have hq3:3≤Fintype.card K:=by have h:=hs.1;omega
  have hd i (hi:i∈C):centreDegree m D i≤D:=by
    obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp hi
    rw [centre_degree_at _ _ hD];exact t.1.2.2
  have hfig k (hk:k≤D):
    (∑i∈C.filter (fun a=>centreDegree m D a=k),z i^2)≤(r.z:ℝ):=
    (genuine_degree_cap m D k hD hk ψ hψ hq3).trans (row_z_cap r hs _ hq).1
  have he k:0≤e k:=by dsimp [e,bRadius];positivity
  have hb k (hk:k≤D):e k≤(r.bound k 0 0:ℝ):=
    row_dominates r hs _ k 0 0 hq (by omega) (by omega)
  obtain ⟨h1,h2⟩:=degree_moment_payment C (centreDegree m D) D z e (r.z:ℝ) hd hfig (fun k _=>he k)
  have hz:0≤(r.z:ℝ):=(row_z_cap r hs _ hq).2
  have h1s:(∑k∈Finset.range (D+1),e k)≤(r.centreErrors.sum:ℝ):=by
    rw [←(row_centre_sums r).1]
    exact Finset.sum_le_sum fun k hk=>hb k (by have hh:=Finset.mem_range.mp hk;omega)
  have h2s:(∑k∈Finset.range (D+1),(e k)^2)≤(r.squareSum:ℝ):=by
    rw [←(row_centre_sums r).2]
    exact Finset.sum_le_sum fun k hk=>pow_le_pow_left₀ (he k) (hb k (by have hh:=Finset.mem_range.mp hk;omega)) 2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left h1s hz),h2.trans (mul_le_mul_of_nonneg_left h2s hz)⟩

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem row_actual_error (r:Row) (hs:r.Sound) (hq:r.q≤Fintype.card K)
    (F:K[X]) (hF:F.Monic) (hd:F.natDegree=r.n) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (hr:HasMixedRootBound K) :
    ‖(flaggedTripleMass K F (r.m+1) r.m (F.coeff r.m-2):ℂ)/(Nat.card K:ℂ)^(2*r.m)-
      centerIntegral r.m r.central ψ F‖ ≤
      (r.firstError:ℝ)+(r.centralRootUpper:ℝ)+(r.z:ℝ)*(r.centreErrors.sum:ℝ) := by
  classical
  have hm0:0<r.m:=by unfold Row.m;have h:=hs.2.1;omega
  have hmn:r.m+1=r.n:=by unfold Row.m;have h:=hs.2.1;omega
  have hrn:(r.m:ℝ)+1=(r.n:ℝ):=by exact_mod_cast hmn
  have hD:2*r.central≤r.m:=by have h:=hs.2.2.1;omega
  let X:=∑a∈highArcs r.m r.approximation r.central,‖realSpectrum a ψ none‖^2
  let C:=rationalCentres (K:=K) r.m r.central
  let z:=fun a=>‖routedModel r.m r.central ψ none a‖
  have x0:0≤X:=by apply Finset.sum_nonneg;intro a _;positivity
  have x1:X≤(r.m:ℝ):=
    (Finset.sum_le_univ_sum_of_nonneg (fun a=>sq_nonneg (‖realSpectrum a ψ none‖))).trans
      (full_coord_energy_le r.m hm0 ψ hψ)
  have pf:=row_profiles r hs _ hq (F.coeff r.m-2)
  have lh:0≤(r.lambda:ℝ):=(Rat.cast_pos.mpr hs.2.2.2.2.2.2.2.2.2.2.2.1).le
  have nh:0≤(r.nu:ℝ):=Rat.cast_nonneg.mpr hs.2.2.2.2.2.2.2.2.2.2.2.2.1
  have agg:=actual_circle_error r.m r.approximation r.central hm0 hD F hF
    (hd.trans hmn.symm) ψ hψ hr (fun _=>primitive_mean_bound ψ hψ)
    (r.lambda:ℝ) (r.nu:ℝ) lh nh pf.1 pf.2.1 pf.2.2
  dsimp only at agg
  have a1:(r.lambda:ℝ)*((r.m:ℝ)-X)+(r.nu:ℝ)*Real.sqrt (((r.m:ℝ)+1)*X)≤(r.firstError:ℝ):=by
    rw [hrn]
    exact r.firstErrorDominates hs x0 x1
  obtain ⟨a2,a3⟩:=row_centre_terms r hs hq ψ hψ
  dsimp only at a2 a3
  have hi := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α:=ℝ) r.m))
  have hu:=r.upperCentralRoot hs
  push_cast at hu
  rw [←mul_assoc] at hi
  have rt:=hi.trans hu
  exact agg.trans (by linarith only [a1,rt,a2])

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- One genuine third-order circle theorem for every sound rational row. -/
theorem row_three (r:Row) (hs:r.Sound) (hq:r.q≤Fintype.card K)
    (hb:(singularLower r.q:ℝ)≤(singularLower (Fintype.card K):ℝ))
    (F:K[X]) (hF:F.Monic) (hd:F.natDegree=r.n) (hr:HasMixedRootBound K) :
    ∃g h k:K[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k := by
  classical
  obtain ⟨ψ,hψ⟩:=exists_nontrivial_baseChar K
  let m:=r.m
  let q:=Fintype.card K
  let V:ℝ:=(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℝ)/(q:ℝ)^(2*m)
  have hqN:Nat.card K=q:=Nat.card_eq_fintype_card
  have heq: (V:ℂ)=(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℂ)/(Nat.card K:ℂ)^(2*m):=by simp [V,q]
  have hmn:m+1=r.n:=by dsimp [m,Row.m];have h:=hs.2.1;omega
  have hm:0<m:=by have h:=hs.2.1;omega
  have hD:2*r.central≤m:=by dsimp [m];have h:=hs.2.2.1;omega
  have er:=row_actual_error r hs hq F hF hd ψ hψ hr
  rw [←heq] at er
  have ex:=real_part_payment _ _ _ er
  have he:=row_euler_pay r hs F hq hb
  rw [tagEuler_sum m r.central hD ψ hψ F hF (hd.trans hmn.symm),Complex.ofReal_re] at ex
  have marg:=r.realMarginPositive hs
  unfold Row.margin at marg
  simp only [Rat.cast_sub,Rat.cast_mul] at marg
  have v:(r.powerError:ℝ)<V:=by linarith only [marg,ex,he]
  apply three_irreducibles_of_flagged_cutoff F m hm (by rw [hqN];exact (by decide : 3≤5) |>.trans (hs.1.trans hq)) (F.coeff m-2)
  rw [hqN,true_power_error q m hm]
  exact (row_power_pay r hs _ hq).trans_lt v

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff
open scoped Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem mixedRoot_transfer {d e:DecidableEq K} (h:@HasMixedRootBound K _ _ d) :
    @HasMixedRootBound K _ _ e := Subsingleton.elim d e ▸ h

theorem three_middle_rows (n:ℕ) (hlo:8≤n) (hhi:n≤22)
    (hq:(if n<12 then 7 else 5)≤Fintype.card K)
    (F:K[X]) (hf:F.Monic) (hd:F.natDegree=n) (hr:HasMixedRootBound K) :
    ∃g h r:K[X],g.Monic ∧ h.Monic ∧ r.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible r ∧ F=g+h+r := by
  obtain ⟨r,_,hn,hbase,hs⟩:=certified_n hlo hhi
  have hq':r.q≤Fintype.card K:=hbase ▸ hq
  have hb:r.q=5 ∨ r.q=7:=by rw [hbase];split <;> decide
  exact row_three r hs hq' (singular_lower_base _ _ hb hq') F hf (hd.trans hn.symm) hr

/-- The mathematical circle branch for all degrees at least eight: q at least seven in
degrees eight through eleven, and at least five from degree twelve on. -/
theorem three_circle_range (F:K[X]) (hf:F.Monic) (hlo:8≤F.natDegree)
    (hq:(if F.natDegree<12 then 7 else 5)≤Fintype.card K) (hr:HasMixedRootBound K) :
    ∃g h r:K[X],g.Monic ∧ h.Monic ∧ r.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible r ∧ F=g+h+r := by
  by_cases hhi:F.natDegree≤22
  · exact three_middle_rows F.natDegree hlo hhi hq F hf rfl hr
  · have hq':5≤Fintype.card K:=by simpa only [ite_eq_right (by omega : ¬F.natDegree<12)] using hq
    exact three_all_large (F.natDegree-1) (by omega) hq' F hf (by omega) (mixedRoot_transfer hr)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff
open scoped Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

def smaller6 : Row := ⟨11,6,1,2,(301511344578:ℚ)/1000000000000,
  (5477225575052:ℚ)/1000000000000,(29434494:ℚ)/1000000000000,275⟩
def smaller7 : Row := ⟨11,7,1,3,(301511344578:ℚ)/1000000000000,
  (6480740698408:ℚ)/1000000000000,(2931262:ℚ)/1000000000000,470⟩

theorem smaller6_sound : smaller6.Sound := by decide +kernel
theorem smaller7_sound : smaller7.Sound := by decide +kernel

theorem eleven_singular (q:ℕ) (h:11≤q) : (singularLower 11:ℝ)≤(singularLower q:ℝ) := by
  rcases eq_or_lt_of_le h with rfl|hh
  · exact le_rfl
  · exact (Rat.cast_le.mpr (by decide +kernel : singularLower 11≤ascendingLower 12)).trans
      (ascending_lower_le q 12 (by decide) (by omega))

theorem three_six_seven (F:K[X]) (hf:F.Monic) (h:F.natDegree=6 ∨ F.natDegree=7)
    (hq:11≤Fintype.card K) (hr:HasMixedRootBound K) :
    ∃g h r:K[X],g.Monic ∧ h.Monic ∧ r.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible r ∧ F=g+h+r := by
  rcases h with h|h
  · exact row_three smaller6 smaller6_sound hq (eleven_singular _ hq) F hf h hr
  · exact row_three smaller7 smaller7_sound hq (eleven_singular _ hq) F hf h hr

/-- A single certified square-root estimate can also bound Fourier radii from another degree. -/
def mixedReference (r:Row) (m d l k:ℕ) : ℚ :=
  (d+l-1:ℕ)*r.halfUpper (m-d-l+k)+(2*d:ℕ)/(r.q:ℚ)^m

theorem mixed_reference_bound (r:Row) (hs:r.Sound) (q m d l k:ℕ)
    (hq:r.q≤q) (hk:k≤d+l) (hd:d+l≤m) :
    bRadius q m d l k≤(mixedReference r m d l k:ℝ) := by
  have y:0<(r.q:ℝ):=by exact_mod_cast (show 0<r.q by have hh:=hs.1;omega)
  have yh:(r.q:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  have xp:0<(q:ℝ):=y.trans_le yh
  have eqn:m=(d+l-k)+(m-d-l+k):=by omega
  have pp:(q:ℝ)^m=(q:ℝ)^(d+l-k)*(q:ℝ)^(m-d-l+k):=(congrArg ((q:ℝ)^·) eqn).trans (pow_add _ _ _)
  have ratio:(q:ℝ)^(d+l-k)/(q:ℝ)^m=1/(q:ℝ)^(m-d-l+k):=by
    rw [pp,←div_div,div_self (pow_ne_zero _ xp.ne')]
  unfold bRadius mixedReference
  push_cast
  rw [ratio]
  exact add_le_add (mul_le_mul_of_nonneg_left (r.upperHalfPowerForLargerBase hs q _ hq) (by positivity))
    (div_le_div_of_nonneg_left (by positivity) (pow_pos y m) (pow_le_pow_left₀ y.le yh m))

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open scoped Classical

private theorem basic_primes (q:ℕ) (hp:q.Prime) (h2:q≠2) (h3:q≠3) : q=5 ∨ q=7 ∨ 11≤q := by
  have h0:=hp.two_le
  have h4:q≠4:=by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
  have h6:q≠6:=by rintro rfl;exact (by decide : ¬Nat.Prime 6) hp
  have h8:q≠8:=by rintro rfl;exact (by decide : ¬Nat.Prime 8) hp
  have h9:q≠9:=by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  have h10:q≠10:=by rintro rfl;exact (by decide : ¬Nat.Prime 10) hp
  omega

def remainingPairs (q n:ℕ) : Prop :=
  (q=5 ∧ 5≤n ∧ n≤11) ∨ (q=7 ∧ 6≤n ∧ n≤7)

/-- A literal reduction of the actual prime-field target, leaving only the mixed spectral bound
for this field and the nine named small field/degree pairs. -/
theorem prime_after_nine (q:ℕ) [Fact q.Prime] (F:(ZMod q)[X]) (hq:q≠2) (hf:F.Monic)
    (hn:2≤F.natDegree) (hr:HasMixedRootBound (ZMod q))
    (sm:remainingPairs q F.natDegree →
      ∃g h k:(ZMod q)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k) :
    ∃g h k:(ZMod q)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k := by
  classical
  by_cases h4:F.natDegree≤4
  · exact FqMonicThreeLow.degree_two_to_four q F hq hf hn h4
  by_cases h3:q=3
  · subst q
    exact three_in_char_three (by rw [ZMod.card]) F (mixedRoot_transfer hr)
  by_cases he:remainingPairs q F.natDegree
  · exact sm he
  unfold remainingPairs at he
  have p:=basic_primes q (Fact.out : Nat.Prime q) hq h3
  by_cases h8:8≤F.natDegree
  · have hbase:(if F.natDegree<12 then 7 else 5)≤q:=by split <;> omega
    exact three_circle_range F hf h8 (by simpa only [ZMod.card] using hbase) (mixedRoot_transfer hr)
  by_cases h5:F.natDegree=5
  · exact FqLowLarge.quintic_all_prime_fields_ge_seven q (by omega) F hf h5
  have h11:11≤Fintype.card (ZMod q):=by rw [ZMod.card];omega
  exact three_six_seven F hf (by omega) h11 (mixedRoot_transfer hr)

end FqMonicThree.RayApprox

end
