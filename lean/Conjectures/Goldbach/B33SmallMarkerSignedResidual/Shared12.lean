import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared10
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared11
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9

section

namespace B33MixedPrimeScreening

open Finset Filter Real ArithmeticFunction B33BalancedDyadicAssembly B33ExceptionalMarkerBudget
open B33ExceptionalReciprocals B33RHKernelMain B33FrozenMixedReduction B33TargetBridge
open B33FrozenData (B2 B3 big small)
open scoped Classical
noncomputable section

def markerForm (n : ℕ) (S T : Finset ℕ) : ℝ := ∑ p ∈ S,∑ q ∈ T,term n (p,q)

def liveMarkers (S : Finset ℕ) : Finset ℕ := S.filter (fun p => vonMangoldt p ≠ 0)

def primeBand (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (fun p => p.Prime ∧ p.Coprime n)

private def removed (n : ℕ) (S : Finset ℕ) : Finset ℕ := liveMarkers S \ primeBand n S

theorem markerForm_comm (n : ℕ) (S T : Finset ℕ) :
    markerForm n S T=markerForm n T S := by
  unfold markerForm
  calc
    _ = ∑ p ∈ S,∑ q ∈ T,term n (q,p) := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      exact (term_symm n (p,q)).symm
    _ = _ := sum_comm

private theorem markerForm_supported (n : ℕ) (S T : Finset ℕ) :
    markerForm n S T=markerForm n (liveMarkers S) (liveMarkers T) := by
  unfold markerForm
  symm
  calc
    _ = ∑ p ∈ liveMarkers S,∑ q ∈ T,term n (p,q) := by
      apply sum_congr rfl
      intro p _
      apply sum_subset (filter_subset _ _)
      intro q hq hn
      have hz : vonMangoldt q=0 := by by_contra h; exact hn (mem_filter.mpr ⟨hq,h⟩)
      simp [term,hz]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro p hp hn
      have hz : vonMangoldt p=0 := by by_contra h; exact hn (mem_filter.mpr ⟨hp,h⟩)
      simp [term,hz]

private theorem clean_subset (n : ℕ) (S : Finset ℕ) : primeBand n S ⊆ liveMarkers S := by
  intro p hp
  obtain ⟨hS,hprime,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hS,vonMangoldt_ne_zero_iff.mpr hprime.isPrimePow⟩

private theorem markerForm_removed (n : ℕ) (S T : Finset ℕ) :
    markerForm n S T-markerForm n (primeBand n S) (primeBand n T) =
      markerForm n (removed n S) (liveMarkers T)+markerForm n (removed n T) (primeBand n S) := by
  rw [markerForm_supported n S T,markerForm_comm n (removed n T) (primeBand n S)]
  have hs : markerForm n (removed n S) (liveMarkers T) =
      markerForm n (liveMarkers S) (liveMarkers T)-markerForm n (primeBand n S) (liveMarkers T) := by
    unfold markerForm removed
    exact sum_sdiff_eq_sub (clean_subset n S)
  have ht : markerForm n (primeBand n S) (removed n T) =
      markerForm n (primeBand n S) (liveMarkers T)-markerForm n (primeBand n S) (primeBand n T) := by
    rw [markerForm_comm n (primeBand n S) (removed n T),markerForm_comm n (primeBand n S) (liveMarkers T),
      markerForm_comm n (primeBand n S) (primeBand n T)]
    unfold markerForm removed
    exact sum_sdiff_eq_sub (clean_subset n T)
  rw [hs,ht]
  ring

private theorem markerForm_abs (n : ℕ) (S T : Finset ℕ)
    (hS : ∀ p ∈ S,0 < p ∧ p ≤ n) (hT : ∀ q ∈ T,0 < q)
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → B33ShiftEnergy.tau t ≤ D*(t:ℝ)^δ) :
    |markerForm n S T| ≤ ((L n)^2*(n:ℝ)*(D^4*(n:ℝ)^(4*δ)))*(∑ p ∈ S,(1:ℝ)/p) := by
  unfold markerForm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ S,∑ q ∈ T,|term n (p,q)| := sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      simp only [term,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n := _))]
      exact marker_abs_budget n (B2 n) (B3 n) (U n) S T hS hT hD hδ hτ

private theorem removed_mem {n : ℕ} {S : Finset ℕ} (h : S ⊆ Ioc (U n) n) {p : ℕ}
    (hp : p ∈ removed n S) : U n < p ∧ p ≤ n ∧ vonMangoldt p ≠ 0 ∧ (¬p.Prime ∨ p ∣ n) := by
  obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
  obtain ⟨hpS,hΛ⟩ := mem_filter.mp hp'
  refine ⟨(mem_Ioc.mp (h hpS)).1,(mem_Ioc.mp (h hpS)).2,hΛ,?_⟩
  by_cases hprime : p.Prime
  · right
    by_contra hh
    exact hn (mem_filter.mpr ⟨hpS,hprime,hprime.coprime_iff_not_dvd.2 hh⟩)
  · exact Or.inl hprime

set_option maxHeartbeats 1100000 in
theorem prime_screen_log_rates (a : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ n : ℕ in atTop,∀ S T : Finset ℕ,
      S ⊆ Ioc (U n) n → T ⊆ Ioc (U n) n →
      |markerForm n S T-markerForm n (primeBand n S) (primeBand n T)| ≤ C*(n:ℝ)/(L n)^a := by
  obtain ⟨Z,hZ,hpow⟩ := prime_power_marker_recip
  obtain ⟨D,hD,hτ'⟩ := B33ScaleLoss.divisor_root_constant 1024 (by decide)
  have hτ : ∀ t : ℕ,0 < t → B33ShiftEnergy.tau t ≤ D*(t:ℝ)^(1/1024:ℝ) := by
    simpa only [B33ShiftEnergy.tau,Nat.cast_ofNat] using hτ'
  let C := D^4*(D+Z)
  have hD₀ : 0 ≤ D := by linarith
  have hD₁ : 0 < D := by linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨2*C,by positivity,?_⟩
  have hlog := B33LogPower.eventually_log_le_rpow (a+3)
    (by norm_num : (0:ℝ) < 3/256) (by norm_num : (0:ℝ) < 1)
  filter_upwards [hlog,eventually_ge_atTop (2:ℕ)] with n hl hn
  intro S T hS hT
  have hn₀ : 0 < n := by omega
  have hx : (0:ℝ) < n := by exact_mod_cast hn₀
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hpos (V : Finset ℕ) (hV : V ⊆ Ioc (U n) n) (p : ℕ) (hp : p ∈ V) : 0 < p := by
    have := (mem_Ioc.mp (hV hp)).1
    omega
  have hbound (E V : Finset ℕ) (hE : E ⊆ Ioc (U n) n) (hV : V ⊆ Ioc (U n) n) :
      |markerForm n (removed n E) V| ≤ C*(n:ℝ)/(L n)^a := by
    have hrec := exceptional_recip hn (removed n E) hD (hτ n hn₀)
      (fun p hp => removed_mem hE hp) (hpow hn)
    have hEp (p : ℕ) (hp : p ∈ removed n E) : 0 < p ∧ p ≤ n := by
      obtain ⟨hU,hpn,_⟩ := removed_mem hE hp
      exact ⟨by omega,hpn⟩
    apply (markerForm_abs n (removed n E) V hEp (hpos V hV) hD₀ (by norm_num) hτ).trans
    calc
      _ ≤ ((L n)^2*(n:ℝ)*(D^4*(n:ℝ)^(4*(1/1024):ℝ)))*
          ((D+Z)*(L n)*(n:ℝ)^(-1/64:ℝ)) := mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = C*(n:ℝ)^(253/256:ℝ)*(L n)^3 := by
        dsimp only [C]
        calc
          _ = (D^4*(D+Z))*(((n:ℝ)^((1:ℝ))*((n:ℝ)^(4*(1/1024):ℝ)*(n:ℝ)^(-1/64:ℝ)))*(L n)^3) := by
            rw [Real.rpow_one]; ring
          _ = _ := by
            rw [←Real.rpow_add hx,←Real.rpow_add hx,show (1:ℝ)+(4*(1/1024)+(-1/64))=253/256 by norm_num]
            ring
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hL _)).2
        have hp : (L n)^(3+a) ≤ (n:ℝ)^(3/256:ℝ) := by simpa only [Nat.add_comm,one_mul] using hl
        calc
          _ = (C*(n:ℝ)^(253/256:ℝ))*(L n)^(3+a) := by rw [pow_add]; ring
          _ ≤ (C*(n:ℝ)^(253/256:ℝ))*(n:ℝ)^(3/256:ℝ) := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by rw [mul_assoc,←Real.rpow_add hx,show (253/256:ℝ)+3/256=1 by norm_num,Real.rpow_one]
  rw [markerForm_removed n S T]
  exact (abs_add_le _ _).trans ((add_le_add
    (hbound S (liveMarkers T) hS ((filter_subset _ _).trans hT))
    (hbound T (primeBand n S) hT ((filter_subset _ _).trans hS))).trans_eq (by ring))

def upperBand (n : ℕ) : Finset ℕ := (Ioc (big n) n).filter (fun p => U n < p)

def lowerBand (n : ℕ) : Finset ℕ := Ioc (U n) (small n)

def primeMixed (n : ℕ) : ℂ :=
  (2:ℂ)*(markerForm n (primeBand n (upperBand n)) (primeBand n (lowerBand n)):ℂ)

theorem mixed_prime_diff_log_rates (a : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖mixed n-primeMixed n‖ ≤ C*(n:ℝ)/(L n)^a := by
  obtain ⟨C,hC,hb⟩ := prime_screen_log_rates a
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  let S := upperBand n
  let T := lowerBand n
  have hS : S ⊆ Ioc (U n) n := by
    intro p hp
    obtain ⟨hp,hU⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨hU,(mem_Ioc.mp hp).2⟩
  have hT : T ⊆ Ioc (U n) n := by
    intro q hq
    obtain ⟨hU,hq⟩ := mem_Ioc.mp hq
    exact mem_Ioc.mpr ⟨hU,hq.trans ((B33FrozenData.small_le_big hn₁).trans (big_le n hn₁))⟩
  have he : mixed n-primeMixed n =
      (((2:ℝ)*(markerForm n S T-markerForm n (primeBand n S) (primeBand n T)):ℝ):ℂ) := by
    rw [mixed_rows,primeMixed]
    change (2:ℂ)*(markerForm n S T:ℂ)-
      (2:ℂ)*(markerForm n (primeBand n S) (primeBand n T):ℂ)=_
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (hn S T hS hT) (by norm_num)).trans_eq (by ring)

theorem mixed_prime_diff_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,‖mixed n-primeMixed n‖ ≤ ε*(n:ℝ) := by
  obtain ⟨C,hC,hb⟩ := mixed_prime_diff_log_rates 1
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (C/ε)
  filter_upwards [hb,hlog] with n hn hl
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hc : C/ε ≤ L n := by
    change C/ε ≤ Real.log (n:ℝ) at hl
    unfold L
    linarith
  have hC' := (div_le_iff₀ hε).1 hc
  rw [pow_one] at hn
  apply hn.trans
  apply (div_le_iff₀ hL).2
  exact (mul_le_mul_of_nonneg_right hC' (by positivity)).trans_eq (by ring)

theorem frozen_iff_primeMixed (hRH : RiemannHypothesis) :
    FrozenTarget ↔ lowerSmall primeMixed :=
  (frozen_iff_mixed hRH).trans (lowerSmall_transfer mixed primeMixed (fun _ => mixed_prime_diff_small))

end
end B33MixedPrimeScreening

end

section

namespace B33MarkerConductor
open Finset B33BoxCount

theorem congruence {n m p : ℕ} (hm : 0 < m) (hp : p.Coprime m) (a : ℤ) :
    let g := n.gcd m
    (m:ℤ) ∣ (n:ℤ)-p*a ↔
      ∃ u : ℤ, a=(g:ℤ)*u ∧ ((m/g:ℕ):ℤ) ∣ ((n/g:ℕ):ℤ)-p*u := by
  dsimp
  let g := n.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have hg' : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgn : (g:ℤ)*((n/g:ℕ):ℤ)=n := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hgm : (g:ℤ)*((m/g:ℕ):ℤ)=m := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hgp : IsCoprime (g:ℤ) (p:ℤ) := Nat.isCoprime_iff_coprime.mpr
    (hp.coprime_dvd_right (Nat.gcd_dvd_right n m)).symm
  constructor
  · intro h
    have hd : (g:ℤ) ∣ (n:ℤ)-p*a :=
      (show (g:ℤ) ∣ (m:ℤ) from ⟨_,hgm.symm⟩).trans h
    have hpa : (g:ℤ) ∣ (p:ℤ)*a := by
      simpa using dvd_sub (show (g:ℤ) ∣ (n:ℤ) from ⟨_,hgn.symm⟩) hd
    obtain ⟨u,hu⟩ := hgp.dvd_of_dvd_mul_left hpa
    refine ⟨u,hu,?_⟩
    rw [hu,← hgn,← hgm,show (p:ℤ)*(g*u)=g*(p*u) by ring,← mul_sub,
      mul_dvd_mul_iff_left hg'] at h
    exact h
  · rintro ⟨u,rfl,hu⟩
    rw [← hgn,← hgm,show (p:ℤ)*(g*u)=g*(p*u) by ring,← mul_sub,mul_dvd_mul_iff_left hg']
    exact hu

theorem conductor_units {n m p : ℕ} (hm : 0 < m) (hp : p.Coprime m) {a : ℤ}
    (ha : (m:ℤ) ∣ (n:ℤ)-p*a) :
    let g := n.gcd m
    let c := m/g
    ∃ u : ℤ, a=(g:ℤ)*u ∧
      ∃ _ : NeZero c, IsUnit ((n/g:ℕ):ZMod c) ∧ IsUnit (u:ZMod c) ∧
        (u:ZMod c)*(p:ZMod c) = (n/g:ℕ) := by
  dsimp
  let g := n.gcd m
  let c := m/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hg
  letI : NeZero c := ⟨hc.ne'⟩
  obtain ⟨u,hu,hmul⟩ := (congruence hm hp a).mp ha
  have hn' : (n/g).Coprime c := Nat.coprime_div_gcd_div_gcd hg
  have hr : IsUnit ((n/g:ℕ):ZMod c) := (ZMod.isUnit_iff_coprime _ _).mpr hn'
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mpr hmul
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at he
  have he' : (u:ZMod c)*(p:ZMod c) = ((n/g:ℕ):ZMod c) :=
    (mul_comm _ _).trans (sub_eq_zero.mp he).symm
  exact ⟨u,hu,inferInstance,hr,isUnit_of_mul_isUnit_left (he' ▸ hr),he'⟩

theorem hit_to_progression {n p q d e : ℕ} {lo hi : ℤ} {a b : ℤ}
    (h : (a,b) ∈ box n p q d e lo hi lo hi) :
    (q*e:ℤ) ∣ (n:ℤ)-p*a := by
  obtain ⟨_,hline,_,k,hk⟩ := mem_filter.mp h
  exact ⟨k,by dsimp at hline hk; linear_combination -hline + (q:ℤ)*hk⟩

theorem hit_iff {n p q d e : ℕ} {lo hi a : ℤ} (hq : 0 < q) :
    (∃ b : ℤ, (a,b) ∈ box n p q d e lo hi lo hi) ↔
      a ∈ Ioc lo hi ∧ (d:ℤ) ∣ a ∧ (q*e:ℤ) ∣ (n:ℤ)-p*a ∧
      (q:ℤ)*lo < (n:ℤ)-p*a ∧ (n:ℤ)-p*a ≤ (q:ℤ)*hi := by
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨hab,hline,hda,_⟩ := mem_filter.mp hb
    obtain ⟨ha,hb'⟩ := mem_product.mp hab
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hb'
    have h₁ := mul_lt_mul_of_pos_left hl hq'
    have h₂ := mul_le_mul_of_nonneg_left hh hq'.le
    exact ⟨ha,hda,hit_to_progression hb,by dsimp at hline; linarith,
      by dsimp at hline; linarith⟩
  · rintro ⟨ha,hd,⟨b,hb⟩,hlo,hhi⟩
    refine ⟨e*b,mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Ioc.mpr ⟨?_,?_⟩⟩,?_,hd,⟨b,rfl⟩⟩⟩
    · apply (mul_lt_mul_iff_right₀ hq').mp
      dsimp only
      rwa [← mul_assoc,← hb]
    · apply (mul_le_mul_iff_right₀ hq').mp
      dsimp only
      rwa [← mul_assoc,← hb]
    · dsimp
      linear_combination -hb

end B33MarkerConductor

end

section

namespace B33MixedConductorForm

open Finset ArithmeticFunction B33FrozenData B33BoxCount B33TrueShift B33MarkerConductor
open scoped Classical
noncomputable section

def common (n e : ℕ) : ℕ := n.gcd e

def modulus (n q e : ℕ) : ℕ := q*(e/common n e)

def residue (n e : ℕ) : ℕ := n/common n e

def movingAtoms (n p q e : ℕ) : Finset ℤ :=
  let g := common n e
  (Ioc ((B2 n:ℤ)/(g:ℤ)) ((B3 n:ℤ)/(g:ℤ))).filter (fun a =>
    (q:ℤ)*B2 n < (n:ℤ)-p*((g:ℤ)*a) ∧ (n:ℤ)-p*((g:ℤ)*a) ≤ (q:ℤ)*B3 n)

private def rawAtoms (n p q e : ℕ) : Finset ℤ :=
  (Ioc (B2 n:ℤ) (B3 n:ℤ)).filter (fun a =>
    ((q*e:ℕ):ℤ) ∣ (n:ℤ)-p*a ∧
    (q:ℤ)*B2 n < (n:ℤ)-p*a ∧ (n:ℤ)-p*a ≤ (q:ℤ)*B3 n)

def atoms (n p q e : ℕ) : Finset ℤ :=
  let g := common n e
  let c := modulus n q e
  (Ioc ((B2 n:ℤ)/(g:ℤ)) ((B3 n:ℤ)/(g:ℤ))).filter (fun a =>
    (c:ℤ) ∣ (residue n e:ℤ)-p*a ∧
    (q:ℤ)*B2 n < (n:ℤ)-p*((g:ℤ)*a) ∧ (n:ℤ)-p*((g:ℤ)*a) ≤ (q:ℤ)*B3 n)

theorem atoms_eq_filter (n p q e : ℕ) :
    atoms n p q e = (movingAtoms n p q e).filter
      (fun u => (modulus n q e:ℤ) ∣ (residue n e:ℤ)-p*u) := by
  ext u
  simp only [atoms,movingAtoms,mem_filter]
  tauto

theorem movingAtoms_eq_interval {n p q e : ℕ} (hp : 0 < p) (he : 0 < e) :
    movingAtoms n p q e =
      Ioc (loIndex n p q (common n e) (B2 n) (B3 n))
        (hiIndex n p q (common n e) (B3 n) (B2 n)) := by
  ext u
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hgz : (0:ℤ) < g := by exact_mod_cast hg
  have heq : u ∈ Ioc ((B2 n:ℤ)/(g:ℤ)) ((B3 n:ℤ)/(g:ℤ)) ↔
      (B2 n:ℤ)<(g:ℤ)*u ∧ (g:ℤ)*u≤B3 n := by
    simp only [mem_Ioc,Int.ediv_lt_iff_lt_mul hgz,Int.le_ediv_iff_mul_le hgz,mul_comm (g:ℤ)]
  unfold movingAtoms
  rw [mem_filter]
  change (u ∈ Ioc ((B2 n:ℤ)/(g:ℤ)) ((B3 n:ℤ)/(g:ℤ)) ∧ _) ↔
    u ∈ Ioc (loIndex n p q g (B2 n) (B3 n)) (hiIndex n p q g (B3 n) (B2 n))
  rw [heq,mem_Ioc]
  simp only [and_assoc]
  exact (index_iff n p q g (B2 n) (B3 n) (B2 n) (B3 n) u hp hg).symm

theorem modulus_mul_common (n q e : ℕ) : modulus n q e*common n e=q*e := by
  have hd : common n e ∣ e := Nat.gcd_dvd_right _ _
  unfold modulus
  rw [Nat.mul_assoc,Nat.div_mul_cancel hd]

theorem modulus_scaled_upper {n q e : ℕ} (hn : 0 < n) (hq : q ≤ small n) (he : e ≤ U n) :
    (modulus n q e:ℝ)*(common n e:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
  rw [←Nat.cast_mul,modulus_mul_common,Nat.cast_mul]
  have hq' : (q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) :=
    (show (q:ℝ) ≤ (small n:ℝ) by exact_mod_cast hq).trans (Nat.floor_le (by positivity))
  have he' : (e:ℝ) ≤ (n:ℝ)^(1/16:ℝ) :=
    (show (e:ℝ) ≤ (U n:ℝ) by exact_mod_cast he).trans (Nat.floor_le (by positivity))
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ((n:ℝ)^(7/16:ℝ))*((n:ℝ)^(1/16:ℝ)) := mul_le_mul hq' he' (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add hnR,show (7/16:ℝ)+1/16=1/2 by norm_num]

theorem gcd_product {n q e : ℕ} (hqN : q.Coprime n) :
    n.gcd (q*e) = common n e := by
  unfold common
  apply Nat.dvd_antisymm
  · have h := Nat.gcd_dvd_right n (q*e)
    have hc := hqN.coprime_dvd_right (Nat.gcd_dvd_left n (q*e))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (hc.symm.dvd_mul_left.mp h)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left e q))

theorem mod_positive {n q e : ℕ} (hq : 0 < q) (he : 0 < e) : 0 < modulus n q e := by
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  exact Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right n e)) hg)

theorem residue_coprime {n q e : ℕ} (hqN : q.Coprime n) (he : 0 < e) :
    (residue n e).Coprime (modulus n q e) := by
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  have hN : residue n e ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n e)
  exact Nat.Coprime.mul_right (hqN.symm.coprime_dvd_left hN) (Nat.coprime_div_gcd_div_gcd hg)

private theorem quotient_eq {n q e : ℕ} (he : 0 < e) :
    (q*e)/common n e = modulus n q e := by
  let g := common n e
  have hg₀ : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hg : g ∣ e := Nat.gcd_dvd_right n e
  obtain ⟨t,ht⟩ := hg
  change q*e/g=q*(e/g)
  rw [ht,←mul_assoc (a := q) (b := g) (c := t),Nat.mul_comm q g,mul_assoc,
    Nat.mul_div_cancel_left _ hg₀,Nat.mul_div_cancel_left _ hg₀]

private theorem raw_scaled_iff {n p q e : ℕ} (hq : 0 < q) (he : 0 < e)
    (hqN : q.Coprime n) (hp : p.Coprime (q*e)) (a : ℤ) :
    a ∈ rawAtoms n p q e ↔ ∃ u ∈ atoms n p q e,a=(common n e:ℤ)*u := by
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hgR : (0:ℤ) < g := by exact_mod_cast hg
  have hd : (((q*e:ℕ):ℤ) ∣ (n:ℤ)-p*a) ↔
      ∃ u : ℤ,a=(g:ℤ)*u ∧ (modulus n q e:ℤ) ∣ (residue n e:ℤ)-p*u := by
    have h := congruence (n := n) (m := q*e) (Nat.mul_pos hq he) hp a
    dsimp only at h
    rwa [gcd_product hqN,quotient_eq he] at h
  have hbox (u : ℤ) :
      (g:ℤ)*u ∈ Ioc (B2 n:ℤ) (B3 n:ℤ) ↔
        u ∈ Ioc ((B2 n:ℤ)/(g:ℤ)) ((B3 n:ℤ)/(g:ℤ)) := by
    simp only [mem_Ioc,Int.ediv_lt_iff_lt_mul hgR,Int.le_ediv_iff_mul_le hgR,mul_comm (g:ℤ)]
  constructor
  · intro h
    obtain ⟨ha,hm,hlo,hhi⟩ := mem_filter.mp h
    obtain ⟨u,hu,hdu⟩ := hd.1 hm
    refine ⟨u,mem_filter.mpr ⟨(hbox u).1 (hu ▸ ha),hdu,?_⟩,hu⟩
    change (q:ℤ)*B2 n < (n:ℤ)-p*((g:ℤ)*u) ∧ (n:ℤ)-p*((g:ℤ)*u) ≤ (q:ℤ)*B3 n
    rw [←hu]
    exact ⟨hlo,hhi⟩
  · rintro ⟨u,hu,ha⟩
    obtain ⟨huB,hdu,hlo,hhi⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨ha.symm ▸ (hbox u).2 huB,hd.2 ⟨u,ha,hdu⟩,ha.symm ▸ hlo,ha.symm ▸ hhi⟩

private theorem raw_sum (n p q e : ℕ) (hq : 0 < q) :
    (∑ x ∈ box n p q 1 e (B2 n) (B3 n) (B2 n) (B3 n),trunc (U n) x.1) =
      ∑ a ∈ rawAtoms n p q e,trunc (U n) a := by
  have hpr (a : ℤ) : (∃ b : ℤ,(a,b) ∈ box n p q 1 e (B2 n) (B3 n) (B2 n) (B3 n)) ↔
      a ∈ rawAtoms n p q e := by
    rw [hit_iff (d := 1) hq]
    simp only [rawAtoms,mem_filter,Nat.cast_one,one_dvd,true_and,Nat.cast_mul]
  apply sum_bij (fun x _ => x.1)
  · intro x hx
    exact (hpr _).1 ⟨x.2,by cases x; exact hx⟩
  · intro x hx y hy he
    have hl := (mem_filter.mp hx).2.1
    have hr := (mem_filter.mp hy).2.1
    have hq₀ : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have hs : x.2=y.2 := mul_left_cancel₀ hq₀ (by rw [he] at hl; linear_combination hl-hr)
    exact Prod.ext he hs
  · intro a ha
    obtain ⟨b,hb⟩ := (hpr a).2 ha
    exact ⟨(a,b),hb,rfl⟩
  · intro x hx
    rfl

theorem row_progressions (n p q : ℕ) (hq : 0 < q) :
    B33BoxRows.row n (B2 n) (B3 n) (U n) p q =
      ∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*(∑ a ∈ rawAtoms n p q e,trunc (U n) a) := by
  rw [row_points n (B2 n) (B3 n) (U n) (p,q)]
  change (∑ x ∈ points n (B2 n) (B3 n) (p,q),trunc (U n) x.1*
    ∑ e ∈ Ioc 0 (U n),if (e:ℤ) ∣ x.2 then (moebius e:ℝ) else 0) = _
  simp_rw [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←sum_filter]
  have he : ((points n (B2 n) (B3 n) (p,q)).filter (fun x => (e:ℤ) ∣ x.2)) =
      box n p q 1 e (B2 n) (B3 n) (B2 n) (B3 n) := by
    ext x
    simp [points,B33BoxCount.box,and_assoc]
  rw [he,←sum_mul,raw_sum n p q e hq,mul_comm]
  exact mul_sum _ _ _

private theorem scaled_sum {n p q e : ℕ} (hq : 0 < q) (he : 0 < e)
    (hqN : q.Coprime n) (hp : p.Coprime (q*e)) :
    (∑ a ∈ rawAtoms n p q e,trunc (U n) a) =
      ∑ u ∈ atoms n p q e,trunc (U n) ((common n e:ℤ)*u) := by
  have hg : (common n e:ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right n he).ne'
  symm
  apply sum_bij (fun u _ => (common n e:ℤ)*u)
  · intro u hu
    exact (raw_scaled_iff hq he hqN hp _).2 ⟨u,hu,rfl⟩
  · intro a ha b hb h
    exact mul_left_cancel₀ hg h
  · intro a ha
    obtain ⟨u,hu,h⟩ := (raw_scaled_iff hq he hqN hp a).1 ha
    exact ⟨u,hu,h.symm⟩
  · intro u hu
    rfl

theorem row_conductors (n p q : ℕ) (hq : 0 < q) (hqN : q.Coprime n)
    (hp : ∀ e ∈ Ioc 0 (U n),p.Coprime (q*e)) :
    B33BoxRows.row n (B2 n) (B3 n) (U n) p q =
      ∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*
        (∑ u ∈ atoms n p q e,trunc (U n) ((common n e:ℤ)*u)) := by
  rw [row_progressions n p q hq]
  exact sum_congr rfl (fun e he => by rw [scaled_sum hq (mem_Ioc.mp he).1 hqN (hp e he)])

end
end B33MixedConductorForm

end

section

namespace B33MixedCharacterSplit

open Finset ArithmeticFunction B33MixedConductorForm B33MixedPrimeScreening B33TrueShift
open B33FrozenData (U B2 B3 small big)
open scoped Classical
noncomputable section

private theorem congruence_pred {c : ℕ} [NeZero c] (p r : ℕ) (u : ℤ) :
    (c:ℤ) ∣ (r:ℤ)-p*u ↔ (r:ZMod c)=(u:ZMod c)*(p:ZMod c) := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,sub_eq_zero,mul_comm (p:ZMod c)]

theorem progression_character_split {c : ℕ} [NeZero c] (A : Finset ℤ) (w : ℤ → ℂ)
    (p r : ℕ) (hp : IsUnit (p:ZMod c)) (hr : IsUnit (r:ZMod c)) :
    (∑ u ∈ A.filter (fun u => (c:ℤ) ∣ (r:ℤ)-p*u),w u) =
      (∑ u ∈ A.filter (fun (u : ℤ) => IsUnit (u:ZMod c)),w u)/(c.totient:ℂ) +
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
        χ (r:ZMod c)⁻¹*χ (p:ZMod c)*(∑ u ∈ A,w u*χ (u:ZMod c)))/(c.totient:ℂ) := by
  let T (χ : DirichletCharacter ℂ c) := χ (r:ZMod c)⁻¹*χ (p:ZMod c)*(∑ u ∈ A,w u*χ (u:ZMod c))
  have hOrth (u : ℤ) :
      (∑ χ : DirichletCharacter ℂ c,χ (r:ZMod c)⁻¹*χ (p:ZMod c)*χ (u:ZMod c)) =
        if (c:ℤ) ∣ (r:ℤ)-p*u then (c.totient:ℂ) else 0 := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ c,χ (r:ZMod c)⁻¹*χ ((u:ZMod c)*(p:ZMod c)) := by
        exact sum_congr rfl (fun χ _ => by rw [map_mul]; ring)
      _ = _ := by
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
        by_cases h : (c:ℤ) ∣ (r:ℤ)-p*u
        · simp [h,(congruence_pred (c := c) p r u).1 h]
        · have h' : (r:ZMod c) ≠ (u:ZMod c)*(p:ZMod c) := fun he =>
            h ((congruence_pred (c := c) p r u).2 he)
          simp [h,h']
  have hall : (c.totient:ℂ)*(∑ u ∈ A.filter (fun u => (c:ℤ) ∣ (r:ℤ)-p*u),w u) =
      ∑ χ : DirichletCharacter ℂ c,T χ := by
    rw [sum_filter,mul_sum]
    dsimp only [T]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    calc
      _ = w u*(if (c:ℤ) ∣ (r:ℤ)-p*u then (c.totient:ℂ) else 0) := by
        by_cases h : (c:ℤ) ∣ (r:ℤ)-p*u <;> simp [h,mul_comm]
      _ = _ := by
        rw [←hOrth,mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
  have hr' : IsUnit (r:ZMod c)⁻¹ :=
    ⟨⟨(r:ZMod c)⁻¹,r,ZMod.inv_mul_of_unit _ hr,ZMod.mul_inv_of_unit _ hr⟩,rfl⟩
  have hT : T 1=∑ u ∈ A.filter (fun (u : ℤ) => IsUnit (u:ZMod c)),w u := by
    dsimp only [T]
    rw [MulChar.one_apply hr',MulChar.one_apply hp,one_mul,one_mul,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : IsUnit (u:ZMod c)
    · simp [h,MulChar.one_apply h]
    · simp [h,MulChar.map_nonunit _ h]
  rw [←add_sum_erase _ _ (mem_univ (1:DirichletCharacter ℂ c)),hT] at hall
  have hc : (c.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos c)).ne'
  change _ = _ + (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,T χ)/(c.totient:ℂ)
  field_simp [hc]
  linear_combination hall

set_option maxHeartbeats 700000 in
theorem conductor_character_split {n p q e : ℕ} (hq : 0 < q) (he : 0 < e) (hqN : q.Coprime n)
    (hp : p.Coprime (q*e)) :
    let c := modulus n q e
    let g := common n e
    let r := residue n e
    let A := movingAtoms n p q e
    (∑ u ∈ atoms n p q e,(trunc (U n) ((g:ℤ)*u):ℂ)) =
      letI : NeZero c := ⟨(mod_positive hq he).ne'⟩
      (∑ u ∈ A.filter (fun (u : ℤ) => IsUnit (u:ZMod c)),(trunc (U n) ((g:ℤ)*u):ℂ))/(c.totient:ℂ) +
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
          χ (r:ZMod c)⁻¹*χ (p:ZMod c)*
            (∑ u ∈ A,(trunc (U n) ((g:ℤ)*u):ℂ)*χ (u:ZMod c)))/(c.totient:ℂ) := by
  dsimp only
  let c := modulus n q e
  letI : NeZero c := ⟨(mod_positive hq he).ne'⟩
  have hd : c ∣ q*e := ⟨common n e,(modulus_mul_common n q e).symm⟩
  have hp' : IsUnit (p:ZMod c) := (ZMod.isUnit_iff_coprime _ _).2 (hp.coprime_dvd_right hd)
  have hr' : IsUnit (residue n e:ZMod c) :=
    (ZMod.isUnit_iff_coprime _ _).2 (residue_coprime hqN he)
  rw [atoms_eq_filter]
  exact progression_character_split _ _ p (residue n e) hp' hr'

theorem prime_mixed_conductors {n : ℕ} (hn : 1 ≤ n) :
    primeMixed n = (2:ℂ)*((∑ p ∈ primeBand n (upperBand n),∑ q ∈ primeBand n (lowerBand n),
      vonMangoldt q*vonMangoldt p*(∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*
        (∑ u ∈ atoms n p q e,trunc (U n) ((common n e:ℤ)*u))):ℝ):ℂ) := by
  unfold primeMixed markerForm B33BalancedDyadicAssembly.term
  apply congrArg (fun x : ℝ => (2:ℂ)*(x:ℂ))
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp',hpP,hpN⟩ := mem_filter.mp hp
  obtain ⟨hpB,hpU⟩ := mem_filter.mp hp'
  apply sum_congr rfl
  intro q hq
  obtain ⟨hq',hqP,hqN⟩ := mem_filter.mp hq
  have hqp := (mem_Ioc.mp hq').2.trans_lt
    ((B33FrozenData.small_le_big hn).trans_lt (mem_Ioc.mp hpB).1)
  have hpe (e : ℕ) (he : e ∈ Ioc 0 (U n)) : p.Coprime (q*e) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes hpP hqP).2 hqp.ne'
    · exact hpP.coprime_iff_not_dvd.2 (fun hd =>
        (not_le_of_gt ((mem_Ioc.mp he).2.trans_lt hpU)) (Nat.le_of_dvd (mem_Ioc.mp he).1 hd))
  exact congrArg (fun z : ℝ => vonMangoldt q*vonMangoldt p*z) (row_conductors n p q hqP.pos hqN hpe)

end
end B33MixedCharacterSplit

end

section

namespace B33PrincipalRow

open Finset B33FrozenData B33BoxCount B33MixedConductorForm B33CoprimeProgressionCount B33PrincipalInterval
open scoped Classical
noncomputable section

def lower (n p q e : ℕ) : ℤ := loIndex n p q (common n e) (B2 n) (B3 n)

def upper (n p q e : ℕ) : ℤ := hiIndex n p q (common n e) (B3 n) (B2 n)

def principal (n p q e : ℕ) : ℝ :=
  intervalSum (lower n p q e) (upper n p q e) (common n e) (modulus n q e) (U n)/
    ((modulus n q e).totient:ℝ)

def mainTerm (n p q e : ℕ) : ℝ :=
  (span (lower n p q e) (upper n p q e)/(modulus n q e:ℝ))*
    B33PrincipalCofactor.coefficient (common n e) e (U n)

theorem lower_nonneg (n p q e : ℕ) : 0 ≤ lower n p q e := by
  exact (Int.ediv_nonneg (by positivity) (by positivity) :
    0 ≤ (B2 n:ℤ)/(common n e:ℤ)).trans (le_max_left _ _)

theorem principal_eq_character {n p q e : ℕ} (hp : 0 < p) (he : 0 < e)
    [NeZero (modulus n q e)] :
    (principal n p q e:ℂ) =
      (∑ u ∈ (movingAtoms n p q e).filter (fun (u : ℤ) => IsUnit (u:ZMod (modulus n q e))),
        (B33TrueShift.trunc (U n) ((common n e:ℤ)*u):ℂ))/((modulus n q e).totient:ℂ) := by
  unfold principal intervalSum
  push_cast
  rw [movingAtoms_eq_interval hp he]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [lower,upper,mem_filter]
  constructor <;> rintro ⟨hu,hc⟩ <;> refine ⟨hu,?_⟩
  all_goals
    have hu₀ := (lower_nonneg n p q e).trans (mem_Ioc.mp hu).1.le
    have huZ : (u.natAbs:ℤ)=u := by rw [Int.natCast_natAbs,abs_of_nonneg hu₀]
    have hcast : (u.natAbs:ZMod (modulus n q e)) = (u:ZMod (modulus n q e)) := by
      rw [←Int.cast_natCast,huZ]
  · rw [←hcast]
    exact (ZMod.isUnit_iff_coprime _ _).2 hc
  · rw [←hcast] at hc
    exact (ZMod.isUnit_iff_coprime _ _).1 hc

theorem principal_error {n p q e : ℕ} (he : 0 < e) (hq : q.Prime) (hqu : U n < q) :
    |principal n p q e-mainTerm n p q e| ≤
      ((common n e).divisors.card:ℝ)*U n*(modulus n q e).divisors.card/(modulus n q e).totient :=
  principal_interval_error (lower_nonneg n p q e) (Nat.gcd_pos_of_pos_right n he)
    (mod_positive hq.pos he) hq hqu (by rw [Nat.mul_comm,modulus_mul_common])

theorem span_le {n p q e : ℕ} (hp : 0 < p) (he : 0 < e) :
    span (lower n p q e) (upper n p q e) ≤ (n:ℝ)/((p:ℝ)*common n e) := by
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hpgr : (0:ℝ) < (p:ℝ)*g := mul_pos (by exact_mod_cast hp) (by exact_mod_cast hg)
  have hb := (B33LatticeCount.ediv_real_bounds ((n:ℤ)-(q:ℤ)*B2 n-1) (p*g)
    (Nat.mul_pos hp hg)).1
  push_cast at hb
  have hmin : upper n p q e ≤ ((n:ℤ)-(q:ℤ)*B2 n-1)/((p*g:ℕ):ℤ) :=
    min_le_right ((B3 n:ℤ)/(g:ℤ)) _
  have hhi : (upper n p q e:ℝ) ≤ (n:ℝ)/((p:ℝ)*g) := calc
    _ ≤ ((((n:ℤ)-(q:ℤ)*B2 n-1)/((p*g:ℕ):ℤ):ℤ):ℝ) := Int.cast_le.mpr hmin
    _ ≤ ((n:ℝ)-(q:ℝ)*B2 n-1)/((p:ℝ)*g) := by exact_mod_cast hb
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith [show (0:ℝ) ≤ (q:ℝ)*B2 n from by positivity]) hpgr.le
  have hlo : (0:ℝ) ≤ lower n p q e := by exact_mod_cast lower_nonneg n p q e
  unfold span
  exact max_le (by linarith) (by positivity)

theorem window_empty {n p q e : ℕ} (hp : 0 < p) (he : 0 < e)
    (h : n < p*(B2 n+1)) : movingAtoms n p q e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hI,hs,_⟩ := mem_filter.mp hu
  have hg : (0:ℤ) < (common n e:ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_right n he
  have hl := (Int.ediv_lt_iff_lt_mul hg).1 (mem_Ioc.mp hI).1
  have hd : (B2 n:ℤ)+1 ≤ (common n e:ℤ)*u := by
    rw [mul_comm] at hl
    omega
  have hpZ : (0:ℤ) ≤ p := by positivity
  have hm := mul_le_mul_of_nonneg_left hd hpZ
  have hN : (n:ℤ) < (p:ℤ)*((B2 n:ℤ)+1) := by exact_mod_cast h
  have hq : (0:ℤ) ≤ (q:ℤ)*B2 n := by positivity
  change (q:ℤ)*B2 n < (n:ℤ)-(p:ℤ)*((common n e:ℤ)*u) at hs
  linarith

theorem mainTerm_le {n p q e : ℕ} (hp : 0 < p) (hq : 0 < q) (he : 0 < e) :
    |mainTerm n p q e| ≤ ((n:ℝ)/((p:ℝ)*q*e))*
      |B33PrincipalCofactor.coefficient (common n e) e (U n)| := by
  have hc : (0:ℝ) < (modulus n q e:ℝ) := by exact_mod_cast mod_positive hq he
  have hb := div_le_div_of_nonneg_right (span_le (n := n) (q := q) hp he) hc.le
  have heq : (modulus n q e:ℝ)*(common n e:ℝ) = (q:ℝ)*e := by
    exact_mod_cast modulus_mul_common n q e
  have hd : ((p:ℝ)*common n e)*(modulus n q e:ℝ) = (p:ℝ)*q*e := by
    linear_combination (p:ℝ)*heq
  rw [div_div,hd] at hb
  unfold mainTerm
  rw [abs_mul,abs_of_nonneg (by unfold span; positivity)]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem principal_zero {n p q e : ℕ} (hp : 0 < p) (he : 0 < e) (h : n < p*(B2 n+1)) :
    principal n p q e = 0 ∧ mainTerm n p q e = 0 := by
  have hI : Ioc (lower n p q e) (upper n p q e) = ∅ :=
    (movingAtoms_eq_interval hp he).symm.trans (window_empty hp he h)
  have hlo : upper n p q e ≤ lower n p q e := by
    by_contra! hlt
    have hm : upper n p q e ∈ Ioc (lower n p q e) (upper n p q e) :=
      mem_Ioc.mpr ⟨hlt,le_rfl⟩
    simpa only [hI,notMem_empty] using hm
  have hs : span (lower n p q e) (upper n p q e) = 0 :=
    max_eq_right (sub_nonpos.mpr (Int.cast_le.mpr hlo))
  simp [principal,intervalSum,hI,mainTerm,hs]

end
end B33PrincipalRow

end

section

namespace B33PrincipalWeights

open Finset ArithmeticFunction B33DivisorMoment
open scoped Classical
noncomputable section

theorem totient_mul_card {c : ℕ} (hc : 0 < c) : c ≤ c.totient*c.divisors.card := by
  let S := c.primeFactors
  let P := ∏ p ∈ S, (p-1)
  have hP : 0 < P := prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hscale : (∏ p ∈ S,p) ≤ (∏ _p ∈ S,(2:ℕ))*P := by
    dsimp only [P]
    rw [←prod_mul_distrib]
    exact prod_le_prod (fun p hp => by
      have h := (Nat.prime_of_mem_primeFactors hp).two_le
      omega)
  have hcard : (∏ _p ∈ S,(2:ℕ)) ≤ c.divisors.card := by
    rw [Nat.card_divisors hc.ne']
    exact prod_le_prod (fun p hp => by
      have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
        hc.ne' (Nat.dvd_of_mem_primeFactors hp)
      omega)
  apply Nat.le_of_mul_le_mul_right _ hP
  calc
    c*P = c.totient*(∏ p ∈ S,p) := (Nat.totient_mul_prod_primeFactors c).symm
    _ ≤ c.totient*((∏ _p ∈ S,(2:ℕ))*P) := Nat.mul_le_mul_left _ hscale
    _ ≤ (c.totient*c.divisors.card)*P := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)

private theorem cofactor_harmonic (e u : ℕ) :
    |B33Kernel.cofactorMean e u| ≤ (harmonic u:ℝ) := by
  unfold B33Kernel.cofactorMean
  rw [real_harmonic_eq_sum,show Ioc 0 u=Icc 1 u by ext d; simp; omega]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun d _ => (B33Kernel.muWeight_abs_le d).trans_eq (one_div _))).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))

theorem coefficient_harmonic (g e U : ℕ) :
    |B33PrincipalCofactor.coefficient g e U| ≤ (g.divisors.card:ℝ)*(harmonic U:ℝ) := by
  unfold B33PrincipalCofactor.coefficient
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ g.divisors,(harmonic U:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      have hh := (cofactor_harmonic e (U/d)).trans (real_harmonic_mono (Nat.div_le_self _ _))
      simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le d) hh (abs_nonneg _) zero_le_one
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private def reciprocal : ArithmeticFunction ℝ := ⟨fun n => (n:ℝ)⁻¹, by simp⟩

theorem divisor_harmonic (U : ℕ) :
    (∑ e ∈ Ioc 0 U,(e.divisors.card:ℝ)/e) ≤ (harmonic U:ℝ)^2 := by
  have htel (e : ℕ) :
      (e.divisors.card:ℝ)/e =
        (reciprocal*reciprocal) e := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => reciprocal a * reciprocal b)]
    calc
      _ = ∑ _d ∈ e.divisors,1/(e:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        have hp : (d:ℝ)*((e/d:ℕ):ℝ) = (e:ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
        change _ = (d:ℝ)⁻¹*((e/d:ℕ):ℝ)⁻¹
        rw [←hp,one_div,mul_inv_rev,mul_comm]
  rw [sum_congr rfl (fun e _ => htel e),sum_Ioc_mul_eq_sum_sum]
  change (∑ a ∈ Ioc 0 U,(a:ℝ)⁻¹*(∑ b ∈ Ioc 0 (U/a),(b:ℝ)⁻¹)) ≤ _
  calc
    _ ≤ ∑ a ∈ Ioc 0 U,(a:ℝ)⁻¹*(harmonic U:ℝ) := by
      apply sum_le_sum
      intro a _
      rw [←real_harmonic_eq_sum]
      exact mul_le_mul_of_nonneg_left (real_harmonic_mono (Nat.div_le_self _ _)) (by positivity)
    _ = _ := by rw [←sum_mul,←real_harmonic_eq_sum,pow_two]

theorem gcd_divisor_harmonic (n U : ℕ) :
    (∑ e ∈ Ioc 0 U,((n.gcd e).divisors.card:ℝ)/e) ≤ (harmonic U:ℝ)^2 := by
  apply le_trans _ (divisor_harmonic U)
  apply sum_le_sum
  intro e he
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card
    (Nat.divisors_subset_of_dvd (mem_Ioc.mp he).1.ne' (Nat.gcd_dvd_right n e))

theorem large_gcd_harmonic {n : ℕ} (hn : 0 < n) (U R : ℕ) :
    (∑ e ∈ (Ioc 0 U).filter (fun e => R < n.gcd e),((n.gcd e).divisors.card:ℝ)/e) ≤
      ((n.divisors.card:ℝ)^2)*(harmonic U:ℝ)/(R+1:ℕ) := by
  let C := (n.divisors.card:ℝ)/((R+1:ℕ):ℝ)
  calc
    _ ≤ ∑ e ∈ (Ioc 0 U).filter (fun e => R < n.gcd e),C*((n.gcd e:ℝ)/e) := by
      apply sum_le_sum
      intro e he
      have hc : ((n.gcd e).divisors.card:ℝ) ≤ n.divisors.card := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.gcd_dvd_left n e))
      have hg : ((R+1:ℕ):ℝ) ≤ (n.gcd e:ℝ) := by exact_mod_cast (mem_filter.mp he).2
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply hc.trans
      dsimp only [C]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : (0:ℝ)<((R+1:ℕ):ℝ))).2
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ C*(∑ e ∈ Ioc 0 U,(e.gcd n:ℝ)/e) := by
      rw [←mul_sum]
      simp_rw [Nat.gcd_comm n]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ C*((n.divisors.card:ℝ)*(harmonic U:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show Ioc 0 U=Icc 1 U by ext e; simp; omega]
      exact B33TagCounting.gcd_harmonic hn U
    _ = _ := by dsimp [C]; ring

end
end B33PrincipalWeights

end

section

namespace B33PrincipalTotals

open Finset Filter ArithmeticFunction B33MixedConductorForm B33PrincipalRow B33PrincipalWeights
open B33FrozenData (U B2 B3 small big)
open B33RHKernelMain (L R)
open B33DivisorMoment
open scoped Classical
noncomputable section

def weighted (n : ℕ) (S T : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ S,∑ q ∈ T,vonMangoldt p*vonMangoldt q*
    (∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*F p q e)

theorem weighted_abs (n : ℕ) (S T : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    |weighted n S T F| ≤ ∑ p ∈ S,∑ q ∈ T,vonMangoldt p*vonMangoldt q*
      (∑ e ∈ Ioc 0 (U n),|F p q e|) := by
  unfold weighted
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro q _
  rw [abs_mul,abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  rw [abs_mul]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (B33Kernel.moebius_abs_le e) (abs_nonneg (F p q e))

def coeffMass (n : ℕ) : ℝ :=
  ∑ e ∈ Ioc 0 (U n),|B33PrincipalCofactor.coefficient (common n e) e (U n)|/(e:ℝ)

theorem main_bound {n : ℕ} (hn : 1 ≤ n) (S T : Finset ℕ)
    (hS : S ⊆ Icc 1 n) (hT : T ⊆ Icc 1 n) :
    |weighted n S T (mainTerm n)| ≤ (n:ℝ)*(L n)^4*coeffMass n := by
  have hw := (B33WeightedMain.weight_bounds hn S T hS hT
    (fun p q => (n:ℝ)/((p:ℝ)*q)) (fun _ _ _ _ => ⟨by positivity,le_rfl⟩)).2
  apply (weighted_abs n S T (mainTerm n)).trans
  calc
    _ ≤ ∑ p ∈ S,∑ q ∈ T,vonMangoldt p*vonMangoldt q*
      (((n:ℝ)/((p:ℝ)*q))*coeffMass n) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      unfold coeffMass
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      refine (mainTerm_le (mem_Icc.mp (hS hp)).1 (mem_Icc.mp (hT hq)).1 (mem_Ioc.mp he).1).trans_eq ?_
      rw [←div_div]
      ring
    _ = B33WeightedMain.weight S T (fun p q => (n:ℝ)/((p:ℝ)*q))*coeffMass n := by
      unfold B33WeightedMain.weight
      simp only [sum_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (sum_nonneg (by intros; positivity))

theorem coeff_bound {n a : ℕ} (hn : 0 < n)
    (hRH : ∀ e ∈ Icc 1 (U n),∀ g ≤ R n,
      |B33PrincipalCofactor.coefficient g e (U n)| ≤ (g.divisors.card:ℝ)/(L n)^a) :
    coeffMass n ≤ (harmonic (U n):ℝ)^2/(L n)^a +
      (n.divisors.card:ℝ)^2*(harmonic (U n):ℝ)^2/((R n+1:ℕ):ℝ) := by
  let I := Ioc 0 (U n)
  let G : ℕ → Prop := fun e => R n < common n e
  let W := fun e => |B33PrincipalCofactor.coefficient (common n e) e (U n)|/(e:ℝ)
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hcut : I.filter (fun e => ¬G e) ⊆ I := filter_subset _ _
  have hsmall : (∑ e ∈ I.filter (fun e => ¬G e),W e) ≤ (harmonic (U n):ℝ)^2/(L n)^a := calc
    _ ≤ ∑ e ∈ I.filter (fun e => ¬G e),(((common n e).divisors.card:ℝ)/e)/(L n)^a := by
      apply sum_le_sum
      intro e he
      obtain ⟨he₁,he₂⟩ := mem_filter.mp he
      have h := (mem_Ioc.mp he₁)
      have hb := hRH e (mem_Icc.mpr ⟨h.1,h.2⟩) _ (le_of_not_gt he₂)
      exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [←sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hcut (by intros; positivity)).trans (gcd_divisor_harmonic n _)
  have hlarge : (∑ e ∈ I.filter G,W e) ≤
      (n.divisors.card:ℝ)^2*(harmonic (U n):ℝ)^2/((R n+1:ℕ):ℝ) := calc
    _ ≤ ∑ e ∈ I.filter G,(harmonic (U n):ℝ)*(((common n e).divisors.card:ℝ)/e) := by
      apply sum_le_sum
      intro e _
      exact (div_le_div_of_nonneg_right (coefficient_harmonic (common n e) e (U n))
        (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (large_gcd_harmonic hn (U n) (R n))
        (real_harmonic_nonneg _)).trans_eq (by ring)
  change (∑ e ∈ I,W e) ≤ _
  rw [←sum_filter_add_sum_filter_not I G W]
  simpa only [add_comm] using add_le_add hlarge hsmall

theorem weighted_sub (n : ℕ) (S T : Finset ℕ) (F G : ℕ → ℕ → ℕ → ℝ) :
    weighted n S T F - weighted n S T G =
      weighted n S T (fun p q e => F p q e - G p q e) := by
  unfold weighted
  simp only [mul_sub,sum_sub_distrib]

end
end B33PrincipalTotals

end

section

namespace B33PrincipalRounding

open Finset ArithmeticFunction B33PrincipalTotals B33PrincipalRow B33MixedConductorForm
open B33FrozenData (U B2 B3 small)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

private theorem error_bound {n p q e : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (he : 0 < e) (hq : q.Prime) (hqu : U n < q)
    (hg : ((common n e).divisors.card:ℝ) ≤ D) (hc : ((modulus n q e).divisors.card:ℝ) ≤ D) :
    |principal n p q e-mainTerm n p q e| ≤ D^3*U n*((common n e:ℝ)/((q:ℝ)*e)) := by
  let g := common n e
  let c := modulus n q e
  have hc₀ : (0:ℝ) < c := by exact_mod_cast mod_positive hq.pos he
  have ht₀ : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr (mod_positive hq.pos he)
  have ht : 1/(c.totient:ℝ) ≤ (c.divisors.card:ℝ)/c := by
    apply (div_le_div_iff₀ ht₀ hc₀).2
    simpa only [one_mul,mul_one,mul_comm] using
      (by exact_mod_cast B33PrincipalWeights.totient_mul_card (mod_positive hq.pos he) :
        (c:ℝ) ≤ (c.totient:ℝ)*c.divisors.card)
  have heq : (c:ℝ)*g = (q:ℝ)*e := by exact_mod_cast modulus_mul_common n q e
  have hcf : (1:ℝ)/c = (g:ℝ)/((q:ℝ)*e) := by
    rw [←heq]
    have hh : (g:ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right n he).ne'
    field_simp
  apply (principal_error (n := n) (p := p) he hq hqu).trans
  change (g.divisors.card:ℝ)*U n*c.divisors.card/(c.totient:ℝ) ≤ _
  calc
    _ ≤ ((g.divisors.card:ℝ)*U n*c.divisors.card)*((c.divisors.card:ℝ)/c) := by
      rw [←mul_one_div]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ((g.divisors.card:ℝ)*(c.divisors.card:ℝ)^2*U n)*(1/(c:ℝ)) := by ring
    _ ≤ (D^3*U n)*(1/(c:ℝ)) := by
      have hm := mul_le_mul hg (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) hD
      rw [←pow_succ'] at hm
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
    _ = _ := by rw [hcf]

private theorem marker_cap {n p : ℕ} (hp : 0 < p) (h : p*(B2 n+1) ≤ n) :
    p ≤ B3 n := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hnR : (0:ℝ) < n := by
    exact_mod_cast (Nat.mul_pos hp (Nat.succ_pos (B2 n))).trans_le h
  have hk : (n:ℝ)^(1/3:ℝ) < ((B2 n:ℝ)+1) := Nat.lt_floor_add_one _
  have h' : (p:ℝ)*((B2 n:ℝ)+1) ≤ n := by exact_mod_cast h
  have hh : (p:ℝ)*(n:ℝ)^(1/3:ℝ) ≤ n := (mul_lt_mul_of_pos_left hk hpR).le.trans h'
  apply Nat.le_floor
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hnR (1/3:ℝ))).mp
  rw [←Real.rpow_add hnR,show (2/3:ℝ)+(1/3:ℝ)=1 by norm_num,Real.rpow_one]
  exact hh

theorem rounding_bound {n : ℕ} (hn : 1 ≤ n) (S T : Finset ℕ)
    (hS : S ⊆ Icc 1 n) (hT : T ⊆ Icc 1 n)
    (hqT : ∀ q ∈ T,q.Prime ∧ U n < q ∧ q ≤ small n)
    {D : ℝ} (hD : 0 ≤ D) (hτ : ∀ t ∈ Icc 1 n,(t.divisors.card:ℝ) ≤ D) :
    |weighted n S T (principal n)-weighted n S T (mainTerm n)| ≤
      D^4*(U n:ℝ)*((B3 n:ℝ)*(L n)^3)*(harmonic (U n):ℝ) := by
  let S' := S.filter (fun p => p*(B2 n+1) ≤ n)
  let F := fun p q e => principal n p q e-mainTerm n p q e
  have hS' : S' ⊆ Ioc 0 (B3 n) := by
    intro p hp
    obtain ⟨hpS,h⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(mem_Icc.mp (hS hpS)).1,marker_cap (mem_Icc.mp (hS hpS)).1 h⟩
  have hweight : weighted n S T F = weighted n S' T F := by
    unfold weighted
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hpf
    have h : n < p*(B2 n+1) := not_le.mp (fun h => hpf (mem_filter.mpr ⟨hp,h⟩))
    apply sum_eq_zero
    intro q _
    rw [show (∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*F p q e) = 0 by
      apply sum_eq_zero
      intro e he
      obtain ⟨ha,hb⟩ := principal_zero (q := q) (mem_Icc.mp (hS hp)).1 (mem_Ioc.mp he).1 h
      simp [F,ha,hb],mul_zero]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL := Real.log_nonneg hn₁
  have hL₀ : 0 ≤ L n := by unfold L; linarith
  have hqmass := B33WeightedMain.prime_mass_bound hn T hT
  have hpmass : ∑ p ∈ S',vonMangoldt p ≤ (B3 n:ℝ)*L n := calc
    _ ≤ ∑ _p ∈ S',L n := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp₀,hpn⟩ := mem_Icc.mp (hS (mem_filter.mp hp).1)
      have h : Real.log p ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast hp₀ : (0:ℝ)<p) (by exact_mod_cast hpn)
      exact vonMangoldt_le_log.trans (by unfold L; linarith)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hL₀
      exact_mod_cast (card_le_card hS').trans_eq (by rw [Nat.card_Ioc,tsub_zero])
  have hG : ∑ e ∈ Ioc 0 (U n),(common n e:ℝ)/(e:ℝ) ≤
      D*(harmonic (U n):ℝ) := by
    have h := B33TagCounting.gcd_harmonic hn (U n)
    simp_rw [Nat.gcd_comm _ n] at h
    rw [show Ioc 0 (U n)=Icc 1 (U n) by ext e; simp; omega]
    exact h.trans (mul_le_mul_of_nonneg_right (hτ n (mem_Icc.mpr ⟨hn,le_rfl⟩))
      (B33DivisorMoment.real_harmonic_nonneg _))
  have hE (p q : ℕ) (hq : q ∈ T) (e : ℕ) (he : e ∈ Ioc 0 (U n)) :
      |F p q e| ≤ D^3*U n*((common n e:ℝ)/((q:ℝ)*e)) := by
    obtain ⟨hqP,hqU,hqs⟩ := hqT q hq
    obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
    have hg₀ : 0 < common n e := Nat.gcd_pos_of_pos_right n he₀
    have hcn : modulus n q e ≤ n := by
      have hg₁ : (1:ℝ) ≤ common n e := by exact_mod_cast hg₀
      have hb := (modulus_scaled_upper hn hqs heU).trans (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
      exact_mod_cast (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ modulus n q e) hg₁).trans hb
    exact error_bound hD he₀ hqP hqU
      (hτ _ (mem_Icc.mpr ⟨hg₀,Nat.le_of_dvd hn (Nat.gcd_dvd_left n e)⟩))
      (hτ _ (mem_Icc.mpr ⟨mod_positive hqP.pos he₀,hcn⟩))
  rw [weighted_sub,hweight]
  apply (weighted_abs n S' T F).trans
  calc
    _ ≤ ∑ p ∈ S',∑ q ∈ T,vonMangoldt p*vonMangoldt q*
        ((D^3*(U n:ℝ)/(q:ℝ))*(D*(harmonic (U n):ℝ))) := by
      apply sum_le_sum
      intro p _
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      exact (hE p q hq e he).trans_eq (by ring)
    _ = (D^3*(U n:ℝ)*(D*(harmonic (U n):ℝ)))*
        ((∑ p ∈ S',vonMangoldt p)*(∑ q ∈ T,vonMangoldt q/(q:ℝ))) := by
      rw [sum_mul_sum,mul_sum]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ (D^3*(U n:ℝ)*(D*(harmonic (U n):ℝ)))*(((B3 n:ℝ)*L n)*(L n)^2) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by positivity) (mul_nonneg hD (B33DivisorMoment.real_harmonic_nonneg _)))
      exact mul_le_mul hpmass hqmass (sum_nonneg (by intros; positivity)) (by positivity)
    _ = _ := by ring

end
end B33PrincipalRounding

end

section

namespace B33PrincipalDecay

open Finset Filter B33PrincipalTotals B33PrincipalRow B33PrincipalRounding B33ScaleLoss
open B33FrozenData (U B2 B3 small)
open B33RHKernelMain (L R)
open scoped Classical
noncomputable section

private theorem harmonic_le_L {n : ℕ} (hn : 1 ≤ n) : (harmonic (U n):ℝ) ≤ L n := by
  apply (B33DivisorMoment.real_harmonic_mono (U_le hn)).trans
  exact harmonic_le_one_add_log n

private theorem large_coeff_rate {n a : ℕ} {D : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hτ : (n.divisors.card:ℝ) ≤ D*(n:ℝ)^(1/1024:ℝ))
    (hlog : (L n)^(a+6) ≤ (1/D^2)*(n:ℝ)^(15/512:ℝ)) :
    (L n)^4*((n.divisors.card:ℝ)^2*(harmonic (U n):ℝ)^2/((R n+1:ℕ):ℝ)) ≤ 1/(L n)^a := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hD₀ : (0:ℝ) < D := zero_lt_one.trans_le hD
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hR : (n:ℝ)^(1/32:ℝ) < ((R n+1:ℕ):ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hh := pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg _) (harmonic_le_L hn) 2
  have ht := pow_le_pow_left₀ (by positivity) hτ 2
  apply (le_div_iff₀ (pow_pos hL a)).2
  rw [show (L n)^4*((n.divisors.card:ℝ)^2*(harmonic (U n):ℝ)^2/((R n+1:ℕ):ℝ))*(L n)^a =
    ((L n)^4*((n.divisors.card:ℝ)^2*(harmonic (U n):ℝ)^2)*(L n)^a)/((R n+1:ℕ):ℝ) by ring]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((R n+1:ℕ):ℝ))).2
  rw [one_mul]
  calc
    _ ≤ (L n)^4*((D*(n:ℝ)^(1/1024:ℝ))^2*(L n)^2)*(L n)^a := by
      have h := mul_le_mul ht hh (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = D^2*(n:ℝ)^(1/512:ℝ)*(L n)^(a+6) := by
      rw [mul_pow,←Real.rpow_mul_natCast hn₀.le,show (1/1024:ℝ)*((2:ℕ):ℝ)=1/512 by norm_num,pow_add]
      ring
    _ ≤ D^2*(n:ℝ)^(1/512:ℝ)*((1/D^2)*(n:ℝ)^(15/512:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (n:ℝ)^(1/32:ℝ) := by
      rw [show D^2*(n:ℝ)^(1/512:ℝ)*((1/D^2)*(n:ℝ)^(15/512:ℝ)) =
        (n:ℝ)^(1/512:ℝ)*(n:ℝ)^(15/512:ℝ) by field_simp]
      rw [←Real.rpow_add hn₀,show (1/512:ℝ)+15/512=1/32 by norm_num]
    _ ≤ _ := hR.le

theorem main_log_rates (hRH : RiemannHypothesis) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ S T : Finset ℕ,S ⊆ Icc 1 n → T ⊆ Icc 1 n →
      |weighted n S T (mainTerm n)| ≤ 2*(n:ℝ)/(L n)^a := by
  obtain ⟨D,hD,hτ'⟩ := divisor_root_constant 1024 (by decide)
  have hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/1024:ℝ) := by
    simpa only [Nat.cast_ofNat] using hτ'
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  filter_upwards [B33PrincipalCofactor.coefficient_bound hRH (a+6),
    B33LogPower.eventually_log_le_rpow (a+6) (by norm_num : (0:ℝ)<15/512)
      (by positivity : 0<1/D^2),eventually_ge_atTop (1:ℕ)] with n hC hlog hn
  intro S T hS hT
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hs : (L n)^4*((harmonic (U n):ℝ)^2/(L n)^(a+6)) ≤ 1/(L n)^a := calc
    _ ≤ (L n)^4*((L n)^2/(L n)^(a+6)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg _) (harmonic_le_L hn) 2)
        (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; field_simp
  have hlarge := large_coeff_rate hn hD (hτ n hn) hlog
  have hb := coeff_bound hn hC
  apply (main_bound hn S T hS hT).trans
  calc
    _ = (n:ℝ)*((L n)^4*coeffMass n) := by ring
    _ ≤ (n:ℝ)*((L n)^4*((harmonic (U n):ℝ)^2/(L n)^(a+6) +
        (n.divisors.card:ℝ)^2*(harmonic (U n):ℝ)^2/((R n+1:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ ≤ (n:ℝ)*(1/(L n)^a+1/(L n)^a) := by
      rw [mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hs hlarge) (by positivity)
    _ = _ := by ring

theorem rounding_log_rates (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ S T : Finset ℕ,S ⊆ Icc 1 n → T ⊆ Icc 1 n →
      (∀ q ∈ T,q.Prime ∧ U n < q ∧ q ≤ small n) →
      |weighted n S T (principal n)-weighted n S T (mainTerm n)| ≤ (n:ℝ)/(L n)^a := by
  obtain ⟨D,hD,hτ'⟩ := divisor_root_constant 1024 (by decide)
  have hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/1024:ℝ) := by
    simpa only [Nat.cast_ofNat] using hτ'
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  filter_upwards [B33LogPower.eventually_log_le_rpow (a+4) (by norm_num : (0:ℝ)<1/4)
    (by positivity : 0<1/D^4),eventually_ge_atTop (1:ℕ)] with n hlog hn
  intro S T hS hT hqT
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let M := D*(n:ℝ)^(1/1024:ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD' (t : ℕ) (ht : t ∈ Icc 1 n) : (t.divisors.card:ℝ) ≤ M :=
    (hτ t (mem_Icc.mp ht).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Icc.mp ht).2) (by norm_num)) hD₀.le)
  have hu : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hb : (B3 n:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
  have hh := harmonic_le_L hn
  apply (rounding_bound hn S T hS hT hqT hM hD').trans
  apply (le_div_iff₀ (pow_pos hL a)).2
  calc
    _ ≤ M^4*(n:ℝ)^(1/16:ℝ)*((n:ℝ)^(2/3:ℝ)*(L n)^3)*(L n)*(L n)^a := by
      have hB := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (L n)^3)
      have hU := mul_le_mul_of_nonneg_left hu (pow_nonneg hM 4)
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hh
        (B33DivisorMoment.real_harmonic_nonneg _) (by positivity)) (by positivity)
      exact mul_le_mul hU hB (by positivity) (by positivity)
    _ = D^4*((n:ℝ)^(563/768:ℝ))*(L n)^(a+4) := by
      dsimp [M]
      rw [mul_pow,←Real.rpow_mul_natCast hn₀.le,show (1/1024:ℝ)*((4:ℕ):ℝ)=1/256 by norm_num]
      rw [show D^4*(n:ℝ)^(1/256:ℝ)*(n:ℝ)^(1/16:ℝ)*((n:ℝ)^(2/3:ℝ)*(L n)^3)*L n*(L n)^a =
        D^4*((n:ℝ)^(1/256:ℝ)*(n:ℝ)^(1/16:ℝ)*(n:ℝ)^(2/3:ℝ))*(L n)^(a+4) by rw [pow_add]; ring]
      rw [←Real.rpow_add hn₀,←Real.rpow_add hn₀]
      norm_num
    _ ≤ D^4*((n:ℝ)^(3/4:ℝ))*(L n)^(a+4) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by positivity)) (by positivity)
    _ ≤ D^4*((n:ℝ)^(3/4:ℝ))*((1/D^4)*(n:ℝ)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
      rw [show D^4*(n:ℝ)^(3/4:ℝ)*((1/D^4)*(n:ℝ)^(1/4:ℝ)) =
        (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) by field_simp]
      rw [←Real.rpow_add hn₀,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]

theorem principal_log_rates (hRH : RiemannHypothesis) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ S T : Finset ℕ,S ⊆ Icc 1 n → T ⊆ Icc 1 n →
      (∀ q ∈ T,q.Prime ∧ U n < q ∧ q ≤ small n) →
      |weighted n S T (principal n)| ≤ 3*(n:ℝ)/(L n)^a := by
  filter_upwards [main_log_rates hRH a,rounding_log_rates a] with n hM hE
  intro S T hS hT hqT
  have h := abs_add_le (weighted n S T (principal n)-weighted n S T (mainTerm n))
    (weighted n S T (mainTerm n))
  rw [sub_add_cancel] at h
  exact (h.trans (add_le_add (hE S T hS hT hqT) (hM S T hS hT))).trans_eq (by ring)

end
end B33PrincipalDecay

end

section

namespace B33CenteredMixed

open Finset Filter ArithmeticFunction B33MixedConductorForm B33MixedCharacterSplit
open B33MixedPrimeScreening B33TargetBridge
open B33FrozenData (U small big)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def largePrimes (n : ℕ) : Finset ℕ := primeBand n (upperBand n)

def smallPrimes (n : ℕ) : Finset ℕ := primeBand n (lowerBand n)

def principalMixed (n : ℕ) : ℂ :=
  (2:ℂ)*(B33PrincipalTotals.weighted n (largePrimes n) (smallPrimes n) (B33PrincipalRow.principal n):ℂ)

def centeredMixed (n : ℕ) : ℂ := primeMixed n-principalMixed n

def centeredRow (n p q e : ℕ) : ℂ :=
  let g := common n e
  let c := modulus n q e
  let r := residue n e
  if hc : 0 < c then
    letI : NeZero c := ⟨hc.ne'⟩
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
      χ (r:ZMod c)⁻¹*χ (p:ZMod c)*
        (∑ u ∈ movingAtoms n p q e,
          (B33TrueShift.trunc (U n) ((g:ℤ)*u):ℂ)*χ (u:ZMod c)))/(c.totient:ℂ)
  else 0

private theorem large_specs {n p : ℕ} (hp : p ∈ largePrimes n) :
    big n < p ∧ p ≤ n ∧ U n < p ∧ p.Prime := by
  obtain ⟨hp₁,hp₂,_⟩ := mem_filter.mp hp
  obtain ⟨hp₃,hp₄⟩ := mem_filter.mp hp₁
  exact ⟨(mem_Ioc.mp hp₃).1,(mem_Ioc.mp hp₃).2,hp₄,hp₂⟩

private theorem small_specs {n q : ℕ} (hq : q ∈ smallPrimes n) :
    U n < q ∧ q ≤ small n ∧ q.Prime ∧ q.Coprime n := by
  obtain ⟨hq₁,hq₂,hq₃⟩ := mem_filter.mp hq
  exact ⟨(mem_Ioc.mp hq₁).1,(mem_Ioc.mp hq₁).2,hq₂,hq₃⟩

private theorem row_formula {n p q e : ℕ} (hn : 1 ≤ n) (hp : p ∈ largePrimes n)
    (hq : q ∈ smallPrimes n) (he : e ∈ Ioc 0 (U n)) :
    ((∑ u ∈ atoms n p q e,B33TrueShift.trunc (U n) ((common n e:ℤ)*u):ℝ):ℂ) =
      (B33PrincipalRow.principal n p q e:ℂ)+centeredRow n p q e := by
  obtain ⟨hpB,_,hpu,hpP⟩ := large_specs hp
  obtain ⟨_,hqs,hqP,hqN⟩ := small_specs hq
  obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
  have hqp : q < p := hqs.trans_lt ((B33FrozenData.small_le_big hn).trans_lt hpB)
  have hpe : p.Coprime (q*e) := Nat.Coprime.mul_right
    ((Nat.coprime_primes hpP hqP).2 hqp.ne')
    (hpP.coprime_iff_not_dvd.2 (fun hd => (not_le_of_gt (heU.trans_lt hpu)) (Nat.le_of_dvd he₀ hd)))
  have hc := mod_positive (n := n) hqP.pos he₀
  let : NeZero (modulus n q e) := ⟨hc.ne'⟩
  rw [B33PrincipalRow.principal_eq_character hpP.pos he₀]
  unfold centeredRow
  dsimp only
  rw [dite_eq_left hc,Complex.ofReal_sum]
  exact conductor_character_split hqP.pos he₀ hqN hpe

theorem centered_formula {n : ℕ} (hn : 1 ≤ n) :
    centeredMixed n = (2:ℂ)*
      (∑ p ∈ largePrimes n,∑ q ∈ smallPrimes n,((vonMangoldt q*vonMangoldt p:ℝ):ℂ)*
        (∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*centeredRow n p q e)) := by
  unfold centeredMixed principalMixed
  rw [prime_mixed_conductors hn,←mul_sub]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  unfold B33PrincipalTotals.weighted
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [←largePrimes,←smallPrimes,←sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [mul_comm (vonMangoldt p:ℂ) (vonMangoldt q:ℂ),←mul_sub,←sum_sub_distrib]
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*(vonMangoldt p:ℂ)*z)
  apply sum_congr rfl
  intro e he
  rw [←mul_sub,←Complex.ofReal_sum,row_formula hn hp hq he,add_sub_cancel_left]

theorem principal_mixed_log_rates (hRH : RiemannHypothesis) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,‖principalMixed n‖ ≤ 6*(n:ℝ)/(L n)^a := by
  filter_upwards [B33PrincipalDecay.principal_log_rates hRH a,eventually_ge_atTop (1:ℕ)] with n h hn
  have hS : largePrimes n ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨_,hpN,_,hpP⟩ := large_specs hp
    exact mem_Icc.mpr ⟨hpP.pos,hpN⟩
  have hT : smallPrimes n ⊆ Icc 1 n := by
    intro q hq
    obtain ⟨_,hqs,hqP,_⟩ := small_specs hq
    have hsmall : small n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le
      (by exact_mod_cast hn) (by norm_num))
    exact mem_Icc.mpr ⟨hqP.pos,hqs.trans hsmall⟩
  have hb := h _ _ hS hT (fun q hq => by
    obtain ⟨hqU,hqs,hqP,_⟩ := small_specs hq
    exact ⟨hqP,hqU,hqs⟩)
  unfold principalMixed
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)

theorem principal_mixed_small (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,‖principalMixed n‖ ≤ ε*(n:ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (6/ε)
  filter_upwards [principal_mixed_log_rates hRH 1,hlog] with n hn hl
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hc : 6/ε ≤ L n := by
    change 6/ε ≤ Real.log (n:ℝ) at hl
    unfold L
    linarith
  rw [pow_one] at hn
  apply hn.trans
  apply (div_le_iff₀ hL).2
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hc) (Nat.cast_nonneg n)
  linarith only [hh]

theorem frozen_iff_centeredMixed (hRH : RiemannHypothesis) : FrozenTarget ↔ lowerSmall centeredMixed := by
  apply (frozen_iff_primeMixed hRH).trans
  apply lowerSmall_transfer
  intro ε hε
  simpa [centeredMixed] using principal_mixed_small hRH hε

end
end B33CenteredMixed

end

section

namespace B33CenteredRectangleKernel

open Finset
open scoped Classical
noncomputable section

def error (c r p : ℕ) (u : ℤ) : ℂ :=
  (if (c:ℤ) ∣ (r:ℤ)-(p:ℤ)*u then 1 else 0) -
    (if u.natAbs.Coprime c then 1 else 0)/(c.totient:ℂ)

theorem row_eq {c : ℕ} [NeZero c] (A : Finset ℤ) (x : ℤ → ℂ) (r p : ℕ)
    (hp : IsUnit (p:ZMod c)) (hr : IsUnit (r:ZMod c)) (hA : ∀ u ∈ A,0 ≤ u) :
    (∑ u ∈ A,x u*error c r p u) =
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
        χ (r:ZMod c)⁻¹*χ (p:ZMod c)*(∑ u ∈ A,x u*χ (u:ZMod c)))/(c.totient:ℂ) := by
  have hunit : A.filter (fun u => u.natAbs.Coprime c) =
      A.filter (fun (u : ℤ) => IsUnit (u:ZMod c)) := by
    ext u
    simp only [mem_filter]
    apply and_congr_right
    intro hu
    have hZ : (u.natAbs:ZMod c) = (u:ZMod c) := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (hA u hu)]
    rw [←hZ]
    exact (ZMod.isUnit_iff_coprime _ _).symm
  unfold error
  simp_rw [mul_sub,←mul_div_assoc]
  rw [sum_sub_distrib,←sum_div]
  have h₁ : (∑ u ∈ A,x u*(if (c:ℤ) ∣ (r:ℤ)-(p:ℤ)*u then (1:ℂ) else 0)) =
      ∑ u ∈ A.filter (fun u => (c:ℤ) ∣ (r:ℤ)-p*u),x u := by
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    split_ifs <;> simp
  have h₂ : (∑ u ∈ A,x u*(if u.natAbs.Coprime c then (1:ℂ) else 0)) =
      ∑ u ∈ A.filter (fun (u : ℤ) => IsUnit (u:ZMod c)),x u := by
    rw [←hunit,sum_filter]
    apply sum_congr rfl
    intro u _
    split_ifs <;> simp
  rw [h₁,h₂,B33MixedCharacterSplit.progression_character_split A x p r hp hr,add_sub_cancel_left]

theorem rectangle_eq {c : ℕ} [NeZero c] (A : Finset ℤ) (P : Finset ℕ)
    (x : ℤ → ℂ) (y : ℕ → ℂ) (r : ℕ) (hr : IsUnit (r:ZMod c))
    (hA : ∀ u ∈ A,0 ≤ u) (hP : ∀ p ∈ P,IsUnit (p:ZMod c)) :
    (∑ p ∈ P,y p*(∑ u ∈ A,x u*error c r p u)) =
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
        χ (r:ZMod c)⁻¹*(∑ p ∈ P,y p*χ (p:ZMod c))*
          (∑ u ∈ A,x u*χ (u:ZMod c)))/(c.totient:ℂ) := by
  calc
    _ = ∑ p ∈ P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ c)).erase 1,
        y p*(χ (r:ZMod c)⁻¹*χ (p:ZMod c)*(∑ u ∈ A,x u*χ (u:ZMod c)))/(c.totient:ℂ) := by
      apply sum_congr rfl
      intro p hp
      rw [row_eq A x r p (hP p hp) hr hA,←mul_div_assoc,mul_sum,sum_div]
    _ = _ := by
      rw [sum_comm,sum_div]
      apply sum_congr rfl
      intro χ _
      rw [←sum_div]
      apply congrArg (fun a : ℂ => a/(c.totient:ℂ))
      calc
        _ = ∑ p ∈ P,(χ (r:ZMod c)⁻¹*(y p*χ (p:ZMod c)))*(∑ u ∈ A,x u*χ (u:ZMod c)) :=
          sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [←sum_mul,←mul_sum]

end
end B33CenteredRectangleKernel

end

section

namespace B33MovingBoundaryGrid

open Finset B33FrozenData
open scoped Classical
noncomputable section

def cellWidth (A H : ℕ) : ℕ := max 1 (A/H)

def cell (A H a : ℕ) : ℕ := a/cellWidth A H

def left (A H k : ℕ) : ℕ := k*cellWidth A H

def right (A H k : ℕ) : ℕ := left A H k+(cellWidth A H-1)

theorem anchors (A H a : ℕ) :
    left A H (cell A H a) ≤ a ∧ a ≤ right A H (cell A H a) := by
  let M := cellWidth A H
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hr := Nat.mod_lt a hM
  have h := Nat.mod_add_div a M
  rw [mul_comm M] at h
  change a/M*M ≤ a ∧ a ≤ a/M*M+(M-1)
  omega

theorem anchor_width {A H a : ℕ} (ha : A ≤ a) :
    H*(right A H (cell A H a)-left A H (cell A H a)) ≤ a := by
  unfold right
  rw [Nat.add_sub_cancel_left]
  have h : cellWidth A H-1 ≤ A/H := by
    unfold cellWidth
    rcases le_total 1 (A/H) with h|h
    · rw [max_eq_right h]
      exact Nat.sub_le _ _
    · rw [max_eq_left h,Nat.sub_self]
      exact Nat.zero_le _
  exact ((Nat.mul_le_mul_left H h).trans (Nat.mul_div_le A H)).trans ha

theorem cell_lt {A H a : ℕ} (hH : 0 < H) (ha : a < 2*A) :
    cell A H a < 4*H := by
  let M := cellWidth A H
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hAM : A < (A/H+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self (A/H))
  have hM' : A/H+1 ≤ 2*M := by
    have h := le_max_right 1 (A/H)
    change A/H ≤ M at h
    omega
  have hh := hAM.trans_le (Nat.mul_le_mul_right H hM')
  apply (Nat.div_lt_iff_lt_mul hM).2
  calc
    a < 2*A := ha
    _ ≤ 2*((2*M)*H) := Nat.mul_le_mul_left 2 hh.le
    _ = (4*H)*M := by ring

def lowerProduct (n q : ℕ) : ℤ := (n:ℤ)-(q:ℤ)*B3 n-1

def upperProduct (n q : ℕ) : ℤ := (n:ℤ)-(q:ℤ)*B2 n-1

def includes (n q p a : ℕ) : Prop :=
  ((p*a:ℕ):ℤ) ∈ Ioc (lowerProduct n q) (upperProduct n q)

def includesCell (n q p A H k : ℕ) : Prop :=
  lowerProduct n q < ((p*left A H k:ℕ):ℤ) ∧
    ((p*right A H k:ℕ):ℤ) ≤ upperProduct n q

theorem inside_of_cell {n q p a A H : ℕ} (h : includesCell n q p A H (cell A H a)) :
    includes n q p a := by
  obtain ⟨hl,hr⟩ := anchors A H a
  exact mem_Ioc.mpr ⟨h.1.trans_le (by exact_mod_cast Nat.mul_le_mul_left p hl),
    (by exact_mod_cast Nat.mul_le_mul_left p hr : ((p*a:ℕ):ℤ) ≤ ((p*right A H (cell A H a):ℕ):ℤ)).trans h.2⟩

theorem exact_product_iff (n q p a : ℕ) :
    includes n q p a ↔
      (q:ℤ)*B2 n < (n:ℤ)-(p:ℤ)*a ∧ (n:ℤ)-(p:ℤ)*a ≤ (q:ℤ)*B3 n := by
  simp only [includes,mem_Ioc,lowerProduct,upperProduct,Nat.cast_mul]
  omega

theorem omitted_shell {n q p a A H V : ℕ} (ha : A ≤ a) (hHV : n ≤ H*V)
    (h : includes n q p a) (hcell : ¬includesCell n q p A H (cell A H a)) :
    ((p*a:ℕ):ℤ) ∈ Ioc (lowerProduct n q) (lowerProduct n q+V) ∨
      ((p*a:ℕ):ℤ) ∈ Ioc (upperProduct n q-V) (upperProduct n q) := by
  let l := left A H (cell A H a)
  let r := right A H (cell A H a)
  obtain ⟨hla,har⟩ := anchors A H a
  have hpa : p*a ≤ n := by
    have hp := (exact_product_iff n q p a).1 h
    have ht : (0:ℤ) ≤ (q:ℤ)*B2 n := by positivity
    have hh : (p:ℤ)*a ≤ n := by omega
    exact_mod_cast hh
  have hprod : H*(p*(r-l)) ≤ H*V := by
    rw [mul_left_comm H p]
    exact ((Nat.mul_le_mul_left p (anchor_width (H := H) ha)).trans hpa).trans hHV
  have hH : 0 < H := by
    have hpos : 0 < n := by
      have hh := (exact_product_iff n q p a).1 h
      have hz : (0:ℤ) ≤ (p:ℤ)*a := by positivity
      have ht : (0:ℤ) ≤ (q:ℤ)*B2 n := by positivity
      exact_mod_cast (show (0:ℤ)<n by omega)
    exact Nat.pos_of_ne_zero (fun hzero => by simp only [hzero,zero_mul,not_le_of_gt hpos] at hHV)
  have hdist : p*(r-l) ≤ V := Nat.le_of_mul_le_mul_left hprod hH
  have hdistL : (p*a:ℕ) - p*l ≤ V := by
    rw [←Nat.mul_sub_left_distrib]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right har l)).trans hdist
  have hdistR : (p*r:ℕ) - p*a ≤ V := by
    rw [←Nat.mul_sub_left_distrib]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hla r)).trans hdist
  have hx := mem_Ioc.mp h
  by_cases hl : lowerProduct n q < ((p*l:ℕ):ℤ)
  · have hr : upperProduct n q < ((p*r:ℕ):ℤ) := not_le.mp (fun he => hcell ⟨hl,he⟩)
    have hd : ((p*r:ℕ):ℤ)-((p*a:ℕ):ℤ) ≤ V := by
      rw [←Nat.cast_sub (Nat.mul_le_mul_left p har)]
      exact_mod_cast hdistR
    right
    exact mem_Ioc.mpr ⟨by omega,hx.2⟩
  · have hd : ((p*a:ℕ):ℤ)-((p*l:ℕ):ℤ) ≤ V := by
      rw [←Nat.cast_sub (Nat.mul_le_mul_left p hla)]
      exact_mod_cast hdistL
    left
    exact mem_Ioc.mpr ⟨hx.1,by omega⟩

theorem grid_sum {R : Type*} [AddCommMonoid R] (n q g A H : ℕ) (hH : 0 < H)
    (P T : Finset ℕ) (hT : ∀ u ∈ T,g*u < 2*A) (F : ℕ → ℕ → R) :
    (∑ p ∈ P,∑ u ∈ T,(if includesCell n q p A H (cell A H (g*u)) then F p u else 0)) =
      ∑ k ∈ range (4*H),∑ p ∈ P.filter (fun p => includesCell n q p A H k),
        ∑ u ∈ T.filter (fun u => cell A H (g*u)=k),F p u := by
  classical
  have h (u : ℕ) (hu : u ∈ T) : cell A H (g*u) ∈ range (4*H) :=
    mem_range.mpr (cell_lt hH (hT u hu))
  calc
    _ = ∑ p ∈ P,∑ k ∈ range (4*H),
        (if includesCell n q p A H k then
          ∑ u ∈ T.filter (fun u => cell A H (g*u)=k),F p u else 0) := by
      apply sum_congr rfl
      intro p _
      rw [←sum_fiberwise_of_maps_to h]
      apply sum_congr rfl
      intro k _
      by_cases hk : includesCell n q p A H k
      · rw [ite_eq_left hk]
        exact sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2,ite_eq_left hk])
      · rw [ite_eq_right hk]
        exact sum_eq_zero (fun u hu => by rw [(mem_filter.mp hu).2,ite_eq_right hk])
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => (sum_filter ..).symm)

def discarded (n q p a A H : ℕ) : Prop :=
  includes n q p a ∧ ¬includesCell n q p A H (cell A H a)

theorem sharp_sub_grid {R : Type*} [AddCommGroup R] (n q g A H : ℕ) (hH : 0 < H)
    (P T : Finset ℕ) (hT : ∀ u ∈ T,g*u < 2*A) (F : ℕ → ℕ → R) :
    (∑ p ∈ P,∑ u ∈ T.filter (fun u => includes n q p (g*u)),F p u) -
      (∑ k ∈ range (4*H),∑ p ∈ P.filter (fun p => includesCell n q p A H k),
        ∑ u ∈ T.filter (fun u => cell A H (g*u)=k),F p u) =
      ∑ p ∈ P,∑ u ∈ T.filter (fun u => discarded n q p (g*u) A H),F p u := by
  rw [←grid_sum n q g A H hH P T hT F,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [sum_filter,←sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : includesCell n q p A H (cell A H (g*u))
  · simp [discarded,h,inside_of_cell h]
  · simp [discarded,h]

end
end B33MovingBoundaryGrid

end

section

namespace B33CenteredGrid

open Finset B33MixedConductorForm
open B33FrozenData (U B2 B3)
open B33CenteredMixed B33MovingBoundaryGrid B33CenteredRectangleKernel
open scoped Classical
noncomputable section

def weight (n p q e u : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt p:ℂ)*
    (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ)*
    error (modulus n q e) (residue n e) p (u:ℤ)

theorem row_eq {n p q e : ℕ} (hq : 0 < q) (he : 0 < e) (hqN : q.Coprime n)
    (hp : p.Coprime (q*e)) :
    centeredRow n p q e =
      ∑ u ∈ (Ioc (B2 n/common n e) (B3 n/common n e)).filter
        (fun u => includes n q p (common n e*u)),
        (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ)*
          error (modulus n q e) (residue n e) p (u:ℤ) := by
  let c := modulus n q e
  let g := common n e
  let : NeZero c := ⟨(mod_positive hq he).ne'⟩
  have hd : c ∣ q*e := ⟨g,(modulus_mul_common n q e).symm⟩
  have hpU : IsUnit (p:ZMod c) := (ZMod.isUnit_iff_coprime _ _).2 (hp.coprime_dvd_right hd)
  have hrU : IsUnit (residue n e:ZMod c) :=
    (ZMod.isUnit_iff_coprime _ _).2 (residue_coprime hqN he)
  have hm (u : ℤ) (hu : u ∈ movingAtoms n p q e) : 0 ≤ u :=
    (Int.ediv_nonneg (by positivity) (by positivity) : 0 ≤ ((B2 n:ℤ)/(g:ℤ))).trans
      (mem_Ioc.mp (mem_filter.mp hu).1).1.le
  have H := B33CenteredRectangleKernel.row_eq (movingAtoms n p q e)
    (fun u => (B33TrueShift.trunc (U n) ((g:ℤ)*u):ℂ)) (residue n e) p hpU hrU hm
  unfold centeredRow
  dsimp only
  rw [dite_eq_left (mod_positive hq he),←H]
  have hcast (u : ℕ) : (u:ℤ) ∈ movingAtoms n p q e ↔
      u ∈ (Ioc (B2 n/g) (B3 n/g)).filter (fun u => includes n q p (g*u)) := by
    simp only [movingAtoms,mem_filter,mem_Ioc,Nat.cast_mul,exact_product_iff]
    rw [←Int.natCast_ediv,←Int.natCast_ediv]
    norm_cast
  apply sum_bij (fun u _ => u.toNat)
  · intro u hu
    apply (hcast _).1
    rwa [Int.toNat_of_nonneg (hm u hu)]
  · intro u hu v hv huv
    exact (Int.toNat_of_nonneg (hm u hu)).symm.trans
      ((congrArg (fun a : ℕ => (a:ℤ)) huv).trans (Int.toNat_of_nonneg (hm v hv)))
  · intro u hu
    exact ⟨(u:ℤ),(hcast _).2 hu,Int.toNat_natCast _⟩
  · intro u hu
    rw [Nat.cast_mul,Int.toNat_of_nonneg (hm u hu)]

theorem dyadic_error (n q e A H : ℕ) (hH : 0 < H) (P T : Finset ℕ)
    (hT : ∀ u ∈ T,common n e*u < 2*A) :
    (∑ p ∈ P,∑ u ∈ T.filter (fun u => includes n q p (common n e*u)),weight n p q e u) -
      (∑ k ∈ range (4*H),∑ p ∈ P.filter (fun p => includesCell n q p A H k),
        ∑ u ∈ T.filter (fun u => cell A H (common n e*u)=k),weight n p q e u) =
      ∑ p ∈ P,∑ u ∈ T.filter (fun u => discarded n q p (common n e*u) A H),weight n p q e u :=
  sharp_sub_grid n q (common n e) A H hH P T hT (fun p u => weight n p q e u)

end
end B33CenteredGrid

end

section

namespace B33MovingBoundaryCount

open Finset B33MovingBoundaryMass B33LatticeCount B33CoprimeProgressionCount
open B33DivisorMoment
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

private theorem fiber_count {n q : ℕ} (S : Finset (ℕ × ℕ)) (hS : ∀ j ∈ S,valid n j)
    (hq : 0 < q) (lo hi : ℤ)
    (hI : ∀ j ∈ S,j.1=q → (remainder n j:ℤ) ∈ Ioc lo hi) :
    (S.filter (fun j => j.1=q)).card ≤ apCount lo hi (n:ℤ) q := by
  unfold apCount
  apply card_le_card_of_injOn (fun j => (remainder n j:ℤ))
  · intro j hj
    obtain ⟨hs,h⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    refine ⟨hI j hs h,Int.modEq_iff_dvd.mpr ⟨j.2,?_⟩⟩
    have hp := (hS j hs).2.2
    change (n:ℤ)-(remainder n j:ℤ) = (q:ℤ)*j.2
    unfold remainder
    rw [Nat.cast_sub hp.le,Nat.cast_mul,h]
    ring
  · intro a ha b hb hab
    obtain ⟨ha,hqa⟩ := mem_filter.mp ha
    obtain ⟨hb,hqb⟩ := mem_filter.mp hb
    have haN := (hS a ha).2.2
    have hbN := (hS b hb).2.2
    change (remainder n a:ℤ) = (remainder n b:ℤ) at hab
    have hh : remainder n a = remainder n b := by exact_mod_cast hab
    have hprod : a.1*a.2=b.1*b.2 := by unfold remainder at hh; omega
    rw [hqa,hqb] at hprod
    exact Prod.ext (hqa.trans hqb.symm) (Nat.eq_of_mul_eq_mul_left hq hprod)

theorem shell_count (n Q : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S,valid n j) (hQ : ∀ j ∈ S,j.1 ≤ Q)
    (lo hi : ℕ → ℤ) (V : ℝ)
    (hI : ∀ j ∈ S,(remainder n j:ℤ) ∈ Ioc (lo j.1) (hi j.1))
    (hV : ∀ q ∈ Ioc 0 Q,span (lo q) (hi q) ≤ V) :
    (S.card:ℝ) ≤ V*(harmonic Q:ℝ)+Q := by
  let A := Ioc 0 Q
  have hA (j : ℕ × ℕ) (hj : j ∈ S) : j.1 ∈ A := mem_Ioc.mpr ⟨(hS j hj).1,hQ j hj⟩
  rw [card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one]
  rw [←sum_fiberwise_of_maps_to hA]
  calc
    _ ≤ ∑ q ∈ A,(V/(q:ℝ)+1) := by
      apply sum_le_sum
      intro q hq
      rw [sum_const,nsmul_eq_mul,mul_one]
      have hq₀ := (mem_Ioc.mp hq).1
      have hcount : (((S.filter (fun j => j.1=q)).card:ℕ):ℝ) ≤ apCount (lo q) (hi q) (n:ℤ) q := by
        exact_mod_cast fiber_count S hS hq₀ (lo q) (hi q) (fun j hj h => h ▸ hI j hj)
      have h := (abs_le.mp (apCount_bound (lo q) (hi q) (n:ℤ) q hq₀)).2
      apply hcount.trans
      have hv := div_le_div_of_nonneg_right (hV q hq) (Nat.cast_nonneg q)
      change span (lo q) (hi q)/(q:ℝ) ≤ _ at hv
      unfold span at hv
      linarith
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      simp only [A,Nat.card_Ioc,tsub_zero,div_eq_mul_inv,←mul_sum,←real_harmonic_eq_sum]

theorem shell_mass (n Q : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S,valid n j) (hQ : ∀ j ∈ S,j.1 ≤ Q)
    (lo hi : ℕ → ℤ) (V : ℝ)
    (hI : ∀ j ∈ S,(remainder n j:ℤ) ∈ Ioc (lo j.1) (hi j.1))
    (hV : ∀ q ∈ Ioc 0 Q,span (lo q) (hi q) ≤ V) :
    absoluteMass n S ≤ (L n)^2 *
      Real.sqrt ((V*(harmonic Q:ℝ)+Q)*((n:ℝ)*(harmonic n:ℝ)^63)) := by
  apply (mass_le n S hS).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right (shell_count n Q S hS hQ lo hi V hI hV)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (real_harmonic_nonneg _) _))

end
end B33MovingBoundaryCount

end
