import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFactorCut
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPruning
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightEndpoint
import Mathlib.Analysis.MeanInequalities
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevMixedRows

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticRootFiber
open scoped Classical
noncomputable section

private def unitResidue (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

private theorem coe_residue {q n : ℕ} (h : n.Coprime q) : (unitResidue q n : ZMod q)=n := by
  simp only [unitResidue,dite_eq_left h,ZMod.coe_unitOfCoprime]

private def rootClass (H q a : ℕ) (j : ℤ) :=
  (Icc 1 H).filter (fun n : ℕ => n.Coprime q ∧ (a : ZMod q)*(n:ZMod q)^4=(j:ZMod q))

private theorem root_class_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q a : ℕ} [NeZero q] (H : ℕ) (j : ℤ), a.Coprime q →
      ((rootClass H q a j).card:ℝ) ≤ (H/q+1:ℕ)*(C*(q:ℝ)^ε) := by
  obtain ⟨C,hC,hR⟩ := unit_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro q a _ H j hc
  let F := rootClass H q a j
  by_cases hz : F.Nonempty
  · obtain ⟨y,hy⟩ := hz
    let U := univ.filter (fun u : (ZMod q)ˣ => u^4=(unitResidue q y)^4)
    have hp (n : ℕ) (hn : n∈F) := (mem_filter.mp hn).2
    have hcard : F.card≤(H/q+1)*U.card := by
      rw [←card_range (H/q+1),←card_product]
      apply card_le_card_of_injOn (fun n : ℕ => (n/q,unitResidue q n))
      · intro n hn
        refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (mem_Icc.mp (mem_filter.mp hn).1).2)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        apply Units.ext
        rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,coe_residue (hp n hn).1,coe_residue (hp y hy).1]
        exact (ZMod.unitOfCoprime a hc).isUnit.mul_left_cancel (by
          simpa only [ZMod.coe_unitOfCoprime] using (hp n hn).2.trans (hp y hy).2.symm)
      · intro x hx y hy h
        have hd := congrArg Prod.fst h
        have h' := congrArg (fun z : ℕ×(ZMod q)ˣ => (z.2:ZMod q)) h
        change (unitResidue q x : ZMod q)=(unitResidue q y : ZMod q) at h'
        rw [coe_residue (hp x hx).1,coe_residue (hp y hy).1] at h'
        have hh := (ZMod.natCast_eq_natCast_iff' x y q).mp h'
        calc x = x % q+q*(x/q) := (Nat.mod_add_div x q).symm
             _ = y % q+q*(y/q) := congrArg₂ Nat.add hh (congrArg (fun n => q*n) hd)
             _ = y := Nat.mod_add_div y q
    apply (Nat.cast_le (α := ℝ).mpr hcard).trans
    push_cast
    exact mul_le_mul_of_nonneg_left (hR q _) (by positivity)
  · have h := not_nonempty_iff_eq_empty.mp hz
    change (F.card:ℝ)≤_
    rw [h,card_empty,Nat.cast_zero];positivity

def nearPowers (H q a : ℕ) (δ : ℝ) :=
  (Icc 1 H).filter (fun n : ℕ => n.Coprime q ∧ ∃ k : ℤ, |(a:ℝ)*(n:ℝ)^4/q-k|<δ)

/-- The reduced quartic case of Kumchev's Lemma 2.2, including windows
shorter than the rational grid step. Such windows contain no unit residue. -/
theorem coprime_window_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (H q a : ℕ) (δ : ℝ),2≤q → a.Coprime q → 0≤δ →
      ((nearPowers H q a δ).card:ℝ)≤C*δ*(q:ℝ)^ε*(q+H) := by
  obtain ⟨C,hC,hclass⟩ := root_class_bound hε
  refine ⟨2*C,by positivity,?_⟩
  intro H q a δ hq hc hδ
  have hq' : 0<q := by omega
  let _ : NeZero q := ⟨hq'.ne'⟩
  let _ : Fact (1<q) := ⟨by omega⟩
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq'
  let K := ⌊δ*q⌋₊
  let W := (Icc (-(K:ℤ)) (K:ℤ)).erase 0
  have hcard : W.card=2*K := by
    dsimp only [W]
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
    omega
  have hs : nearPowers H q a δ ⊆ W.biUnion (rootClass H q a) := by
    intro n hn
    obtain ⟨hN,hcop,k,hk⟩ := mem_filter.mp hn
    let j := (a:ℤ)*(n:ℤ)^4-(q:ℤ)*k
    have hj : (j:ZMod q) = (a:ZMod q)*(n:ZMod q)^4 := by simp [j]
    have hnz : j≠0 := by
      intro hz
      rw [hz,Int.cast_zero] at hj
      have hua := (ZMod.unitOfCoprime a hc).isUnit
      have hun := (ZMod.unitOfCoprime n hcop).isUnit
      simp only [ZMod.coe_unitOfCoprime] at hua hun
      exact (hua.mul (hun.pow 4)).ne_zero hj.symm
    have hjr : |(j:ℝ)|<δ*q := by
      have he : (j:ℝ)=((a:ℝ)*(n:ℝ)^4/q-k)*q := by dsimp [j];push_cast;field_simp
      rw [he,abs_mul,abs_of_pos hr]
      exact mul_lt_mul_of_pos_right hk hr
    have hJ : j.natAbs≤K := Nat.le_floor (by simpa only [Nat.cast_natAbs,Int.cast_abs] using hjr.le)
    have hw : j∈W := mem_erase.mpr ⟨hnz,mem_Icc.mpr (by omega)⟩
    exact mem_biUnion.mpr ⟨j,hw,mem_filter.mpr ⟨hN,hcop,hj.symm⟩⟩
  have hsum := (card_le_card hs).trans (card_biUnion_le ..)
  have hle := sum_le_sum (fun j (_ : j∈W) => hclass H j hc)
  have hbound : ((nearPowers H q a δ).card:ℝ) ≤ (2*K:ℕ)*((H/q+1:ℕ)*(C*(q:ℝ)^ε)) := by
    apply (Nat.cast_le (α := ℝ).mpr hsum).trans
    push_cast
    simpa only [sum_const,nsmul_eq_mul,hcard,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hle
  have hK : (K:ℝ)≤δ*q := Nat.floor_le (mul_nonneg hδ hr.le)
  have hquot : (q:ℝ)*(H/q+1:ℕ)≤(q:ℝ)+H := by
    exact_mod_cast (show q*(H/q+1)≤q+H by rw [Nat.mul_add,Nat.mul_one,mul_comm q (H/q),Nat.add_comm q H];exact Nat.add_le_add_right (Nat.div_mul_le_self H q) q)
  apply hbound.trans
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hK (by positivity : 0≤(H/q+1:ℕ)*(C*(q:ℝ)^ε))
  have h₂ := mul_le_mul_of_nonneg_left hquot (by positivity : 0≤δ*(C*(q:ℝ)^ε))
  push_cast at h₁ h₂
  linarith only [h₁,h₂]

/-- Kumchev (2006), Lemma 2.2 for fourth powers. The numerator may share
factors with the modulus, provided its residue is nonzero. -/
theorem window_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (H q a : ℕ) (δ : ℝ),2≤q → ¬q∣a → 0≤δ →
      ((nearPowers H q a δ).card:ℝ)≤C*δ*(q:ℝ)^ε*(q+H) := by
  obtain ⟨C,hC,hw⟩ := coprime_window_bound hε
  refine ⟨C,hC,?_⟩
  intro H q a δ hq hnd hδ
  let d := a.gcd q
  let b := a/d
  let r := q/d
  have hd : 0<d := Nat.gcd_pos_of_pos_right a (by omega)
  have hq₀ : 0<q := by omega
  have hdr : r*d=q := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hda : b*d=a := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hr : 2≤r := by
    have hr' : 0<r := Nat.div_pos (Nat.le_of_dvd hq₀ (Nat.gcd_dvd_right ..)) hd
    by_contra! hs
    have hr1 : r=1 := by omega
    rw [hr1,one_mul] at hdr
    exact hnd (hdr ▸ Nat.gcd_dvd_left a q)
  have hbr : b.Coprime r := Nat.coprime_div_gcd_div_gcd hd
  have hrq : r∣q := ⟨d,hdr.symm⟩
  have heq (n : ℕ) : (b:ℝ)*(n:ℝ)^4/r=(a:ℝ)*(n:ℝ)^4/q := by
    have hh : (r:ℝ)*(d:ℝ)=q := by exact_mod_cast hdr
    have hh' : (b:ℝ)*(d:ℝ)=a := by exact_mod_cast hda
    have hr' : 0<(r:ℝ) := Nat.cast_pos.mpr (by omega)
    have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq₀
    rw [div_eq_div_iff hr'.ne' hq'.ne',←hh,←hh'];ring
  have hsub : nearPowers H q a δ⊆nearPowers H r b δ := by
    intro n hn
    obtain ⟨hN,hc,k,hk⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hN,Nat.Coprime.of_dvd_right hrq hc,k,heq n ▸ hk⟩
  have hrle : (r:ℝ)≤q := by exact_mod_cast (Nat.le_of_dvd hq₀ hrq)
  apply (Nat.cast_le (α := ℝ).mpr (card_le_card hsub)).trans ((hw H r b δ hr hbr hδ).trans _)
  gcongr


end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical
noncomputable section

/-- Transferring the frequency to a/q enlarges a fixed frequency window by
at most r M⁴/(qQ), as in (3.30). -/
theorem window_transfer {α Q E : ℝ} {a q r x M : ℕ} (hq : 0<q) (hQ : 0<Q)
    (happ : |(q:ℝ)*α-a|≤1/Q) (hx : x≤M) {k : ℤ} (he : |(r:ℝ)*(x:ℝ)^4*α-k|<E) :
    |((a*r:ℕ):ℝ)*(x:ℝ)^4/q-k|<E+(r:ℝ)*(M:ℝ)^4/(q*Q) := by
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hα : |(a:ℝ)/q-α|≤1/((q:ℝ)*Q) := by
    rw [abs_sub_comm,show α-(a:ℝ)/q=((q:ℝ)*α-a)/q by field_simp,abs_div,abs_of_pos hr]
    apply (div_le_div_of_nonneg_right happ hr.le).trans_eq
    ring
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg x) (Nat.cast_le.mpr hx) 4)
    (Nat.cast_nonneg r : 0≤(r:ℝ))) hα (abs_nonneg _) (by positivity)
  have hrf : |(r:ℝ)*(x:ℝ)^4|=(r:ℝ)*(x:ℝ)^4 := abs_of_nonneg (by positivity)
  rw [←hrf,←abs_mul] at hv
  have hsum := add_lt_add_of_le_of_lt hv he
  calc _ = |(r:ℝ)*(x:ℝ)^4*((a:ℝ)/q-α)+((r:ℝ)*(x:ℝ)^4*α-k)| := by congr 1;push_cast;ring
       _ ≤ _ := abs_add_le _ _
       _ < _ := hsum
       _ = _ := by ring

/-- Count an arbitrary fixed-gcd slice by dividing the variable and modulus
by d. The excluded slice is precisely q dividing r d⁴. -/
theorem gcd_window_slice {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {H q a r d : ℕ} {δ : ℝ} (S : Finset ℕ),
      0<q → a.Coprime q → 0≤δ → ¬q∣r*d^4 →
      (∀ n ∈ S,1≤n ∧ n≤H ∧ n.gcd q=d ∧ ∃ k : ℤ,|((a*r:ℕ):ℝ)*(n:ℝ)^4/q-k|<δ) →
      (S.card:ℝ)≤C*δ*(q:ℝ)^ε*(q+H) := by
  obtain ⟨C,hC,hw⟩ := window_bound hε
  refine ⟨C,hC,?_⟩
  intro H q a r d δ S hq hc hδ hnd hS
  by_cases hn : S.Nonempty
  · obtain ⟨y,hy⟩ := hn
    have hy' := hS y hy
    have hd : 0<d := hy'.2.2.1 ▸ Nat.gcd_pos_of_pos_right y hq
    have hdq : d∣q := hy'.2.2.1 ▸ Nat.gcd_dvd_right y q
    let s := q/d
    let b := a*r*d^3
    have hs : 0<s := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
    have heq : s*d=q := Nat.div_mul_cancel hdq
    have hb : ¬s∣b := by
      intro hb
      have hbd := mul_dvd_mul_right hb d
      rw [heq] at hbd
      have hbd' : q∣a*(r*d^4) := by
        convert hbd using 1 <;> dsimp [b] <;> ring
      exact hnd (hc.symm.dvd_of_dvd_mul_left hbd')
    have hs2 : 2 ≤ s := by
      by_contra! hn
      have h1 : s=1 := by omega
      exact hb (h1 ▸ one_dvd _)
    have hcast : (s:ℝ)*(d:ℝ)=q := by exact_mod_cast heq
    have hdiv (n : ℕ) (hn : n∈S) : n/d*d=n := Nat.div_mul_cancel ((hS n hn).2.2.1 ▸ Nat.gcd_dvd_left n q)
    have hCard : S.card≤(nearPowers H s b δ).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n/d)
      · intro n hn
        obtain ⟨hn₁,hnH,hg,k,hk⟩ := hS n hn
        have hdn : d ≤ n := Nat.le_of_dvd hn₁ (hg ▸ Nat.gcd_dvd_left n q)
        have hcop : (n/d).Coprime s := by
          simpa only [s,←hg] using Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hq)
        have hreal : ((n/d:ℕ):ℝ)*(d:ℝ)=n := by exact_mod_cast hdiv n hn
        have he : (b:ℝ)*((n/d:ℕ):ℝ)^4/s=((a*r:ℕ):ℝ)*(n:ℝ)^4/q := by
          rw [div_eq_div_iff (Nat.cast_pos.mpr hs).ne' (Nat.cast_pos.mpr hq).ne',←hcast,←hreal]
          dsimp [b];push_cast;ring
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hdn hd,(Nat.div_le_self ..).trans hnH⟩,
          hcop,k,he ▸ hk⟩
      · intro x hx z hz he
        exact (hdiv x hx).symm.trans ((congrArg (fun n => n*d) he).trans (hdiv z hz))
    have hsle : (s:ℝ)≤q := by exact_mod_cast Nat.div_le_self q d
    apply (Nat.cast_le (α := ℝ).mpr hCard).trans ((hw H s b δ hs2 hb hδ).trans _)
    gcongr
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero];positivity

/-- The nondegenerate fixed-denominator count, after summing the gcd slices.
This is the uniform bound (3.32) before any dyadic or Hölder estimates. -/
theorem fixed_denominator_count {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {H q a r : ℕ} {α Q E : ℝ} (S : Finset ℕ),
      0<q → a.Coprime q → 0<Q → 0≤E → |(q:ℝ)*α-a|≤1/Q →
      (∀ n ∈ S,1≤n ∧ n≤H ∧ ¬q∣r*(n.gcd q)^4) →
      (∀ n ∈ S,∃ k : ℤ,|(r:ℝ)*(n:ℝ)^4*α-k|<E) →
      (S.card:ℝ)≤C*(E+(r:ℝ)*(H:ℝ)^4/(q*Q))*(q:ℝ)^ε*(q+H) := by
  obtain ⟨C,hC,hc⟩ := gcd_window_slice (half_pos hε)
  obtain ⟨B,hB,hdiv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow (half_pos hε)
  refine ⟨B*C,mul_pos hB hC,?_⟩
  intro H q a r α Q E S hq hcop hQ hE hα hS hs
  let δ := E+(r:ℝ)*(H:ℝ)^4/(q*Q)
  have hδ : 0≤δ := by dsimp [δ];positivity
  let P := C*δ*(q:ℝ)^(ε/2)*(q+H)
  have hP : 0≤P := by dsimp [P];positivity
  have hmap (n : ℕ) (_ : n∈S) : n.gcd q∈q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hq.ne'⟩
  have hcard : (S.card:ℝ) = ∑ d ∈ q.divisors,((S.filter (fun n => n.gcd q=d)).card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))).symm
  rw [hcard]
  calc _ ≤ ∑ _ ∈ q.divisors,P := by
             apply sum_le_sum
             intro d _
             by_cases hh : (S.filter (fun n => n.gcd q=d)).Nonempty
             · obtain ⟨n,hn⟩ := hh
               have hnd := (hS n (mem_filter.mp hn).1).2.2
               rw [(mem_filter.mp hn).2] at hnd
               apply hc _ hq hcop hδ hnd
               intro x hx
               obtain ⟨hx',hxd⟩ := mem_filter.mp hx
               obtain ⟨hh₀,hh₁,_⟩ := hS x hx'
               obtain ⟨k,hk⟩ := hs x hx'
               exact ⟨hh₀,hh₁,hxd,k,window_transfer hq hQ hα hh₁ hk⟩
             · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero];exact hP
       _ ≤ (B*(q:ℝ)^(ε/2))*P := by
             simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (hdiv q hq) hP
       _ = _ := by
             have hz : (q:ℝ)^ε=(q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) := by
               rw [←Real.rpow_add (Nat.cast_pos.mpr hq)];congr 1;ring
             dsimp only [P,δ];rw [hz];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticWeight
noncomputable section

/-- The critical P exponent in (3.40) is exact at both upper scale endpoints. -/
theorem critical_exponents {P R M : ℝ} (hp : 0<P) (hr : 0≤R) (hm : 0≤M)
    (hR : R≤P^(1/6:ℝ)) (hM : M≤P^(29/56:ℝ)) :
    R^(1/4:ℝ)*M^3*P^(47/21:ℝ)≤P^(23/6:ℝ) := by
  have h₁ := Real.rpow_le_rpow hr hR (by norm_num : (0:ℝ)≤1/4)
  have h₂ := pow_le_pow_left₀ hm hM 3
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (pow_nonneg hm _) (by positivity))
    (Real.rpow_nonneg hp.le (47/21:ℝ))).trans_eq
  rw [←Real.rpow_mul hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
  norm_num

/-- After Hölder, the fourth root of the fibre-count times the fourth moment
is at most M S P^(-1/24), where S is the damping scale. -/
theorem large_bin_saving {P R M S : ℝ} (hp : 0<P) (hr : 0<R) (hm : 0<M) (hs : 1≤S)
    (hR : R≤P^(1/6:ℝ)) (hM : M≤P^(29/56:ℝ)) :
    (R*S*M^4*P^(47/21:ℝ)/P^4/R^(3/4:ℝ))^(1/4:ℝ)*M^(3/4:ℝ) ≤ M*S*P^(-(1/24):ℝ) := by
  have hS := zero_lt_one.trans_le hs
  have hbase : 0≤R*S*M^4*P^(47/21:ℝ)/P^4/R^(3/4:ℝ) := by positivity
  have hχ := critical_exponents hp hr.le hm.le hR hM
  have hRfrac : R/R^(3/4:ℝ)=R^(1/4:ℝ) := by
    rw [show (1/4:ℝ)=1-3/4 by norm_num,Real.rpow_sub hr,Real.rpow_one]
  have hPfrac : P^(23/6:ℝ)/P^4=P^(-(1/6):ℝ) := by
    rw [show (-(1/6):ℝ)=23/6-4 by norm_num,Real.rpow_sub hp,Real.rpow_ofNat]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4≠0)).mp
  rw [mul_pow,←Real.rpow_mul_natCast hbase,←Real.rpow_mul_natCast hm.le,
    show (1/4:ℝ)*((4:ℕ):ℝ)=1 by norm_num,show (3/4:ℝ)*((4:ℕ):ℝ)=3 by norm_num,
    Real.rpow_one,Real.rpow_ofNat,mul_pow,mul_pow,←Real.rpow_mul_natCast hp.le,
    show (-(1/24):ℝ)*((4:ℕ):ℝ)= -(1/6) by norm_num]
  calc _ = S*M^4*((R/R^(3/4:ℝ))*M^3*P^(47/21:ℝ)/P^4) := by ring
       _ ≤ S*M^4*(P^(23/6:ℝ)/P^4) := by
         rw [hRfrac]
         exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hχ (pow_nonneg hp.le _)) (by positivity)
       _ ≤ _ := by
         rw [hPfrac]
         have h := mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide : 4≠0)) (pow_nonneg hm.le 4)
         convert mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (-(1/6):ℝ)) using 1 <;> ring

/-- In the degenerate class q dividing r (m,q)^4, the quartic weight recovers
a factor q^(-1/4) at a cost of a single gcd. -/
theorem degenerate_weight {q r m : ℕ} (hq : 0<q) (hr : 0<r) (hdiv : q∣r*(m.gcd q)^4) :
    w4 r≤4^256*(m.gcd q:ℝ)*(q:ℝ)^(-(1/4):ℝ) := by
  let d := m.gcd q
  have hd : 0<d := Nat.gcd_pos_of_pos_right m hq
  have hq₀ := Nat.cast_pos (α := ℝ).mpr hq
  have hr₀ := Nat.cast_pos (α := ℝ).mpr hr
  have hd₀ := Nat.cast_pos (α := ℝ).mpr hd
  have hadd : (q:ℝ)≤(r:ℝ)*(d:ℝ)^4 := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hr (pow_pos hd _)) hdiv
  have h := Real.rpow_le_rpow_of_nonpos hq₀ hadd (by norm_num : (-(1/4):ℝ)≤0)
  rw [Real.mul_rpow hr₀.le (pow_nonneg hd₀.le _),←Real.rpow_natCast_mul hd₀.le,
    show ((4:ℕ):ℝ)*(-(1/4))= -(1:ℝ) by norm_num,Real.rpow_neg_one,←div_eq_mul_inv] at h
  have h' := (div_le_iff₀ hd₀).mp h
  apply (w4_bounds hr).2.trans
  convert mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ)≤4^256) using 1 <;> ring

theorem degenerate_sum {q M : ℕ} {S : Finset ℕ} {r : ℕ → ℕ} (hq : 0<q) (hS : S⊆Icc 1 M)
    (h : ∀ m ∈ S,0<r m ∧ q∣r m*(m.gcd q)^4) :
    (∑ m ∈ S,w4 (r m)/(m:ℝ)) ≤
      4^256*(q:ℝ)^(-(1/4):ℝ)*(q.divisors.card:ℝ)*(1+Real.log M) := by
  let C := (4:ℝ)^256*(q:ℝ)^(-(1/4):ℝ)
  have hC : 0≤C := by dsimp [C];positivity
  calc _ ≤ ∑ m ∈ S,C*((q.gcd m:ℝ)/m) := by
             apply sum_le_sum
             intro m hm
             have hh := div_le_div_of_nonneg_right (degenerate_weight hq (h m hm).1 (h m hm).2) (Nat.cast_nonneg m : 0≤(m:ℝ))
             convert hh using 1 <;> dsimp [C] <;> rw [Nat.gcd_comm q m] <;> ring
       _ = C*∑ m ∈ S,(q.gcd m:ℝ)/m := (mul_sum ..).symm
       _ ≤ C*((q.divisors.card:ℝ)*(1+Real.log M)) := mul_le_mul_of_nonneg_left
         ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans (QuarticPruning.sum_gcd_div_le hq M)) hC
       _ = _ := by dsimp [C];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticWeight
noncomputable section

/-- The fourth moment (3.34) on a dyadic block of denominators. -/
theorem fourth_weight_block :
    ∃ C : ℝ,0<C ∧ ∀ (R : ℕ),0<R →
      (∑ r ∈ Icc R (2*R),w4 r^4)≤C*Real.log (2*R+1:ℕ)/(R:ℝ)^(3/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := weight_moment_endpoint (η := 3/4) (by norm_num) (by norm_num)
  refine ⟨C+1,by linarith,?_⟩
  intro R hr
  have hr₀ : 0<(R:ℝ) := Nat.cast_pos.mpr hr
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr₀ _)).mpr
  rw [sum_mul]
  have hsub : Icc R (2*R)⊆range (2*R+1) := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
  calc _ ≤ ∑ r ∈ Icc R (2*R),weightMoment (3/4) (4*(3/4)+1) r := by
             apply sum_le_sum
             intro r hr'
             have hn := Real.rpow_le_rpow hr₀.le (Nat.cast_le.mpr (mem_Icc.mp hr').1) (by norm_num : (0:ℝ)≤3/4)
             change _ ≤ (r:ℝ)^(3/4:ℝ)*w4 r^(4*(3/4:ℝ)+1)
             rw [show 4*(3/4:ℝ)+1=4 by norm_num,Real.rpow_ofNat,mul_comm]
             exact mul_le_mul_of_nonneg_right hn (pow_nonneg (w4_nonneg _) _)
       _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ =>
         mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w4_nonneg _) _))).trans
         ((h _ (by omega)).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by exact_mod_cast (show 1≤2*R+1 by omega)))))

/-- Assign one denominator to each m and count its fibres. Hölder saves
R^(-3/16) after using the fourth moment of the quartic weight. -/
theorem weighted_fibres {S : Finset ℕ} {R : ℕ} {r : ℕ → ℕ} {J M B : ℝ}
    (hJ : 0≤J) (hM : 0≤M) (hB : 0≤B) (hm : (S.card:ℝ)≤M)
    (hr : ∀ n ∈ S,r n∈Icc R (2*R))
    (hcnt : ∀ b ∈ Icc R (2*R),((S.filter (fun n => r n=b)).card:ℝ)≤J)
    (hfour : (∑ b ∈ Icc R (2*R),w4 b^4)≤B) :
    (∑ n ∈ S,w4 (r n)) ≤ (J*B)^(1/4:ℝ)*M^(3/4:ℝ) := by
  have hh : (∑ n ∈ S,w4 (r n)^4)≤J*B := by
    rw [←sum_fiberwise_of_maps_to hr (fun n => w4 (r n)^4)]
    calc _ ≤ ∑ b ∈ Icc R (2*R),J*w4 b^4 := by
               apply sum_le_sum
               intro b hb
               calc _ = ∑ _ ∈ S.filter (fun n => r n=b),w4 b^4 := sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
                    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (hcnt b hb) (pow_nonneg (w4_nonneg _) 4)
         _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hfour hJ
  have hcon : (4:ℝ).HolderConjugate (4/3) := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun n => w4 (r n)) (g := fun _ => 1) hcon
    (fun _ _ => w4_nonneg _) (fun _ _ => zero_le_one)
  simp only [mul_one,Real.rpow_ofNat,Real.one_rpow,sum_const,nsmul_eq_mul] at hhold
  have hcard : (S.card:ℝ)^(1/(4/3):ℝ) ≤ M^(3/4:ℝ) := by
    rw [show (1/(4/3):ℝ)=3/4 by norm_num]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num)
  apply hhold.trans
  exact mul_le_mul (Real.rpow_le_rpow (sum_nonneg (fun n _ => pow_nonneg (w4_nonneg _) _)) hh (by norm_num)) hcard
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (mul_nonneg hJ hB) _)

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticWeight
open scoped Classical
noncomputable section

private theorem window_size {q H r Q R P S : ℝ} (hp : 0<P) (hq : 0<q) (hQ : 0<Q)
    (hH : 0≤H) (hR : 0≤R) (hs : 1≤S) (hr : 0≤r) (hr' : r≤2*R) (hHq : H≤q) (hqQ : q≤Q)
    (hPQ : P^4≤Q^2) :
    (2*S*r*H^4/P^4+r*H^4/(q*Q))*(q+H) ≤ 12*R*S*H^4*Q/P^4 := by
  have hS : 0≤S := zero_le_one.trans hs
  have hQ' : 1/Q≤Q/P^4 := (div_le_div_iff₀ hQ (pow_pos hp 4)).mpr (by nlinarith only [hPQ])
  have h₁ : (2*S*r*H^4/P^4)*(2*q) ≤ 8*R*S*H^4*Q/P^4 := by
    have h := mul_le_mul hr' hqQ hq.le (mul_nonneg (by norm_num) hR)
    convert mul_le_mul_of_nonneg_left h (show 0≤4*S*H^4/P^4 by positivity) using 1 <;> ring
  have h₂ : (r*H^4/(q*Q))*(2*q) ≤ 4*R*S*H^4*Q/P^4 := by
    have h := mul_le_mul (hr'.trans (le_mul_of_one_le_right (by positivity) hs)) hQ' (by positivity) (by positivity)
    convert mul_le_mul_of_nonneg_left h (show 0≤2*H^4 by positivity) using 1 <;> field_simp <;> ring
  calc _ ≤ (2*S*r*H^4/P^4+r*H^4/(q*Q))*(2*q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _ = _ := add_mul ..
       _ ≤ _ := add_le_add h₁ h₂
       _ = _ := by ring

/-- Nondegenerate case of (3.39)–(3.40), on one dyadic window of local
denominators and dampings. Its hypotheses allow the original centers b(m)/r(m)
and all subsets of the m interval. -/
theorem large_denominator_bin {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α S : ℝ} {q a H R : ℕ} (T : Finset ℕ) (r b : ℕ → ℕ),
      1≤P → 1≤S → 0<H → (H:ℝ)≤P^(29/56:ℝ) → 0<R → (R:ℝ)≤P^(1/6:ℝ) →
      0<q → a.Coprime q → H≤q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) →
      T⊆Icc 1 H → (∀ m ∈ T,r m∈Icc R (2*R)) →
      (∀ m ∈ T,¬q∣(r m)*(m.gcd q)^4) →
      (∀ m ∈ T,1+|(m:ℝ)^4*α-(b m:ℝ)/(r m)| *(P/m)^4≤2*S) →
      (∑ m ∈ T,w4 (r m)) ≤ C*((q:ℝ)^ε*Real.log (2*R+1:ℕ))^(1/4:ℝ)*(H:ℝ)*S*P^(-(1/24):ℝ) := by
  obtain ⟨C,hC,hcnt⟩ := fixed_denominator_count hε
  obtain ⟨B,hB,hfour⟩ := fourth_weight_block
  let K := (12*C*B)^(1/4:ℝ)
  refine ⟨K,Real.rpow_pos_of_pos (by positivity) _,?_⟩
  intro P α S q a H R T r b hp hs hH hH' hR hR' hq hcop hHq hqP happ hT hr hd hD
  let Q := P^(47/21:ℝ)
  have hp₀ := zero_lt_one.trans_le hp
  have hQ : 0<Q := Real.rpow_pos_of_pos hp₀ _
  have hq₀ := Nat.cast_pos (α := ℝ).mpr hq
  have hR₀ := Nat.cast_pos (α := ℝ).mpr hR
  have hH₀ := Nat.cast_pos (α := ℝ).mpr hH
  have hS := zero_lt_one.trans_le hs
  have hPQ : P^4≤Q^2 := by
    dsimp [Q];rw [←Real.rpow_natCast,←Real.rpow_mul_natCast hp₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  let J := (12*C)*(q:ℝ)^ε*((R:ℝ)*S*(H:ℝ)^4*Q/P^4)
  have hJ : 0≤J := by dsimp [J];positivity
  have hcount (v : ℕ) (hv : v∈Icc R (2*R)) : ((T.filter (fun m => r m=v)).card:ℝ)≤J := by
    let E := 2*S*(v:ℝ)*(H:ℝ)^4/P^4
    have hv₀ := Nat.cast_pos (α := ℝ).mpr (hR.trans_le (mem_Icc.mp hv).1)
    have hoff := hcnt (r := v) (H := H) (T.filter (fun m => r m=v)) hq hcop hQ (show 0≤E by dsimp [E];positivity) happ
    have hwin (m : ℕ) (hm : m∈T.filter (fun m => r m=v)) :
        ∃ k : ℤ,|(v:ℝ)*(m:ℝ)^4*α-k|<E := by
      obtain ⟨hm,hv'⟩ := mem_filter.mp hm
      have hm₀ := Nat.cast_pos (α := ℝ).mpr (mem_Icc.mp (hT hm)).1
      have h₁ := hD m hm
      rw [hv'] at h₁
      have h₂ : |(m:ℝ)^4*α-(b m:ℝ)/v| *(P/m)^4<2*S := by linarith only [h₁]
      have h₃ : |(m:ℝ)^4*α-(b m:ℝ)/v| < 2*S*(m:ℝ)^4/P^4 := by
        rw [div_pow] at h₂
        apply (lt_div_iff₀ (pow_pos hp₀ 4)).mpr
        rw [←mul_div_assoc] at h₂
        exact (div_lt_iff₀ (pow_pos hm₀ 4)).mp h₂
      refine ⟨(b m:ℤ),?_⟩
      have h₄ := mul_lt_mul_of_pos_left h₃ hv₀
      have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le (Nat.cast_le.mpr (mem_Icc.mp (hT hm)).2) 4)
        (show 0≤2*S*(v:ℝ)/P^4 by positivity)
      calc _ = (v:ℝ)*|(m:ℝ)^4*α-(b m:ℝ)/v| := by
                 calc _ = |(v:ℝ)*((m:ℝ)^4*α-(b m:ℝ)/v)| := by congr 1;push_cast;field_simp
                      _ = _ := by rw [abs_mul,abs_of_pos hv₀]
           _ < _ := h₄
           _ ≤ E := by convert h₅ using 1 <;> (try dsimp [E]) <;> ring
    have hvalid (m : ℕ) (hm : m∈T.filter (fun m => r m=v)) : 1 ≤ m ∧ m≤H ∧ ¬q∣v*(m.gcd q)^4 := by
      obtain ⟨hm,hv⟩ := mem_filter.mp hm
      exact ⟨(mem_Icc.mp (hT hm)).1,(mem_Icc.mp (hT hm)).2,hv ▸ hd m hm⟩
    apply (hoff hvalid hwin).trans
    have hnum := window_size hp₀ hq₀ hQ hH₀.le hR₀.le hs hv₀.le
      (by exact_mod_cast (mem_Icc.mp hv).2 : (v:ℝ)≤2*(R:ℝ)) (Nat.cast_le.mpr hHq) hqP hPQ
    convert mul_le_mul_of_nonneg_left hnum (mul_nonneg hC.le (Real.rpow_nonneg hq₀.le ε)) using 1 <;> (try dsimp [J,E]) <;> ring
  let W := B*Real.log (2*R+1:ℕ)/(R:ℝ)^(3/4:ℝ)
  have hlog : 0≤Real.log (2*R+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1≤2*R+1 by omega))
  have hwt := weighted_fibres hJ hH₀.le (show 0≤W by dsimp [W];positivity)
    (show (T.card:ℝ)≤H by exact_mod_cast (card_le_card hT).trans_eq (by simp)) hr hcount (hfour R hR)
  let Z := (R:ℝ)*S*(H:ℝ)^4*Q/P^4/(R:ℝ)^(3/4:ℝ)
  have hZ : 0≤Z := by dsimp [Z];positivity
  have hmass : J*W = ((12*C*B)*((q:ℝ)^ε*Real.log (2*R+1:ℕ)))*Z := by dsimp [J,W,Z];ring
  rw [hmass,Real.mul_rpow (mul_nonneg (by positivity) (by positivity)) hZ,
    Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg hq₀.le _) hlog)] at hwt
  have hlast := large_bin_saving hp₀ hR₀ hH₀ hs hR' hH'
  apply hwt.trans
  convert mul_le_mul_of_nonneg_left hlast (show 0≤K*((q:ℝ)^ε*Real.log (2*R+1:ℕ))^(1/4:ℝ) by dsimp [K];positivity) using 1 <;> (try dsimp [Z,Q,K]) <;> ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticWeight
open scoped Classical
noncomputable section

/-- Sum positive weights by the dyadic sizes of an integral or real parameter. -/
theorem dyadic_fibre_sum {T : Finset ℕ} {U K : ℝ} {g f : ℕ → ℝ} (hK : 0≤K)
    (h : ∀ n ∈ T,1≤g n ∧ g n≤U)
    (hb : ∀ (S : Finset ℕ),S⊆T → ∀ R : ℕ,0<R → (R:ℝ)≤U →
      (∀ n ∈ S,(R:ℝ)≤g n ∧ g n≤2*R) → (∑ n ∈ S,f n)≤K) :
    (∑ n ∈ T,f n)≤((Nat.log 2 ⌊U⌋₊+1:ℕ):ℝ)*K := by
  let j (n : ℕ) := Nat.log 2 ⌊g n⌋₊
  let I := range (Nat.log 2 ⌊U⌋₊+1)
  have hmap (n : ℕ) (hn : n∈T) : j n∈I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono (h n hn).2)))
  rw [←sum_fiberwise_of_maps_to hmap f]
  have hwin {n i : ℕ} (hn : n∈T.filter (fun n => j n=i)) : ((2^i:ℕ):ℝ)≤g n ∧ g n≤2*((2^i:ℕ):ℝ) := by
    obtain ⟨hT,hi⟩ := mem_filter.mp hn
    subst i
    have hgn := (h n hT).1
    have hlo := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hgn).ne'
    have hhi := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊g n⌋₊
    rw [pow_succ,mul_comm] at hhi
    exact ⟨(Nat.cast_le.mpr hlo).trans (Nat.floor_le (zero_le_one.trans hgn)),
      by exact_mod_cast (Nat.lt_of_floor_lt hhi).le⟩
  calc _ ≤ ∑ _ ∈ I,K := sum_le_sum fun i _ => by
             let V := T.filter (fun n => j n=i)
             by_cases hh : V.Nonempty
             · obtain ⟨n,hn⟩ := hh
               exact hb V (filter_subset ..) (2^i) (by positivity)
                 ((hwin hn).1.trans (h n (mem_filter.mp hn).1).2) fun _ hn => hwin hn
             · rw [show T.filter (fun n => j n=i)=∅ from not_nonempty_iff_eq_empty.mp hh,sum_empty]
               exact hK
       _ = _ := by simp [I]

/-- Reassemble the nondegenerate near-denominator part of Case 2 on all
paired dyadic bins of r and 1+|m^4 α−b/r|(P/m)^4. -/
theorem near_nondegenerate {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a H : ℕ} (T : Finset ℕ) (r b : ℕ → ℕ),
      1≤P → 0<H → (H:ℝ)≤P^(29/56:ℝ) →
      0<q → a.Coprime q → H≤q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) →
      T⊆Icc 1 H → (∀ m ∈ T,0<r m ∧ ¬q∣(r m)*(m.gcd q)^4) →
      (∀ m ∈ T,(r m:ℝ)*(1+|(m:ℝ)^4*α-(b m:ℝ)/(r m)| *(P/m)^4)≤P^(1/6:ℝ)) →
      (∑ m ∈ T,arcFactor (P/m) ((m:ℝ)^4*α) (b m) (r m)) ≤
        ((Nat.log 2 ⌊P^(1/6:ℝ)⌋₊+1:ℕ):ℝ)^2*C*((q:ℝ)^ε*Real.log (2*P+1))^(1/4:ℝ)*(H:ℝ)*P^(-(1/24):ℝ) := by
  obtain ⟨C,hC,hcenter⟩ := large_denominator_bin hε
  refine ⟨C,hC,?_⟩
  intro P α q a H T r b hp hH hH' hq hc hHq hqP he hT hnd hwin
  let D (m : ℕ) := 1+|(m:ℝ)^4*α-(b m:ℝ)/(r m)| *(P/m)^4
  let f (m : ℕ) := arcFactor (P/m) ((m:ℝ)^4*α) (b m) (r m)
  let U := P^(1/6:ℝ)
  let I := ((Nat.log 2 ⌊U⌋₊+1:ℕ):ℝ)
  let E := C*((q:ℝ)^ε*Real.log (2*P+1))^(1/4:ℝ)*(H:ℝ)*P^(-(1/24):ℝ)
  have hp₀ := zero_lt_one.trans_le hp
  have hlog : 0≤Real.log (2*P+1) := Real.log_nonneg (by linarith)
  have hE : 0≤E := by dsimp [E];positivity
  have hI : 0≤I := Nat.cast_nonneg _
  have hD₁ (m : ℕ) : 1≤D m := by dsimp [D];exact le_add_of_nonneg_right (by positivity)
  have hr₁ (m : ℕ) (hm : m∈T) : 1≤(r m:ℝ) := by exact_mod_cast (hnd m hm).1
  have hug (m : ℕ) (hm : m∈T) : (r m:ℝ)≤U ∧ D m≤U :=
    ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) (hD₁ m)).trans (hwin m hm),
      (le_mul_of_one_le_left (zero_le_one.trans (hD₁ m)) (hr₁ m hm)).trans (hwin m hm)⟩
  have hsubset (W : Finset ℕ) (hW : W⊆T) (R : ℕ) (hR : 0<R) (hRU : (R:ℝ)≤U)
      (hrW : ∀ m ∈ W,(R:ℝ)≤r m ∧ (r m:ℝ)≤2*(R:ℝ)) : (∑ m ∈ W,f m) ≤ I*E := by
    apply dyadic_fibre_sum hE (fun m hm => ⟨hD₁ m,(hug m (hW hm)).2⟩)
    intro V hV A hA _ hAV
    have hA₁ : 1≤(A:ℝ) := by exact_mod_cast hA
    have h := hcenter V r b hp hA₁ hH hH' hR hRU hq hc hHq hqP he (hV.trans (hW.trans hT))
      (fun m hm => mem_Icc.mpr ⟨by exact_mod_cast (hrW m (hV hm)).1,by exact_mod_cast (hrW m (hV hm)).2⟩)
      (fun m hm => (hnd m (hW (hV hm))).2) (fun m hm => (hAV m hm).2)
    have hUP : U≤P := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/6:ℝ)≤1)
    have hlogR : Real.log (2*R+1:ℕ)≤Real.log (2*P+1) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith only [hRU.trans hUP]
    have hcoef := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_natCast_nonneg _))
      (mul_le_mul_of_nonneg_left hlogR (Real.rpow_nonneg (Nat.cast_nonneg q) ε)) (by norm_num : (0:ℝ)≤1/4)
    have hmass : (∑ m ∈ V,w4 (r m))≤E*A := h.trans (by
      convert mul_le_mul_of_nonneg_right hcoef (show 0≤C*(H:ℝ)*(A:ℝ)*P^(-(1/24):ℝ) by positivity) using 1 <;> (try dsimp [E]) <;> ring)
    apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos (α := ℝ).mpr hA)).mp
    rw [sum_mul]
    exact (sum_le_sum (fun m hm => show f m*(A:ℝ)≤w4 (r m) by
      dsimp [f,arcFactor]
      rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le (hD₁ m))]
      exact mul_le_mul_of_nonneg_left (hAV m hm).1 (w4_nonneg _))).trans hmass
  have ht := dyadic_fibre_sum (mul_nonneg hI hE) (fun m hm => ⟨hr₁ m hm,(hug m hm).1⟩) hsubset
  convert ht using 1 <;> (try dsimp [I,E,U,f]) <;> ring

end
end KawadaWooley.QuarticKumchev
end
