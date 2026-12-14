import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series15
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series37
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series38
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40

-- Adapted for this bundle from SuperPolyChar2.Part64Trace. See entry for licenses and changes.
section Part64Trace
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part46f Part46h1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def coeffTrace (F : K[X]) : K := F.nextCoeff

set_option maxHeartbeats 4000000 in
@[simp] theorem coeffTrace_C (a : K) : coeffTrace (C a) = 0 := nextCoeff_C_eq_zero a

set_option maxHeartbeats 4000000 in
@[simp] theorem coeffTrace_one : coeffTrace (1 : K[X]) = 0 := by
  simpa using (coeffTrace_C (K := K) 1)

set_option maxHeartbeats 4000000 in
theorem coeffTrace_eq_coeff {F : K[X]} (hF : 0 < F.natDegree) :
    coeffTrace F = F.coeff (F.natDegree - 1) := nextCoeff_of_natDegree_pos hF

set_option maxHeartbeats 4000000 in
theorem coeffTrace_mul {D E : K[X]} (hD : D.Monic) (hE : E.Monic) :
    coeffTrace (D * E) = coeffTrace D + coeffTrace E := hD.nextCoeff_mul hE

set_option maxHeartbeats 4000000 in
theorem coeffTrace_pow {P : K[X]} (hP : P.Monic) (j : ℕ) :
    coeffTrace (P^j) = j • coeffTrace P := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, coeffTrace_mul (hP.pow j) hP, ih, succ_nsmul]

set_option maxHeartbeats 4000000 in
private def traceModel (n : ℕ) (a : K) : K[X] := X^(n+1) + C a * X^n

set_option maxHeartbeats 4000000 in
private theorem traceModel_spec (n : ℕ) (a : K) :
    (traceModel n a).Monic ∧ (traceModel n a).natDegree = n+1 ∧
      coeffTrace (traceModel n a) = a := by
  have hlt : (C a * X^n : K[X]).degree < (X^(n+1) : K[X]).degree :=
    (degree_C_mul_X_pow_le n a).trans_lt (by
      rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self n)
  have hd : (traceModel n a).natDegree = n+1 := by
    rw [traceModel, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  refine ⟨(monic_X_pow _).add_of_left hlt, hd, ?_⟩
  rw [coeffTrace_eq_coeff (by rw [hd]; omega), hd, Nat.add_sub_cancel]
  simp [traceModel]

variable [Fintype K]
noncomputable local instance localFinite42x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def traceStratum (K : Type*) [Field K] [Fintype K] (n : ℕ) (a : K) : Finset K[X] :=
  (monics K n).filter fun F => coeffTrace F = a

set_option maxHeartbeats 4000000 in
theorem mem_traceStratum {r : ℕ} {a : K} {F : K[X]} :
    F ∈ traceStratum K r a ↔ F.Monic ∧ F.natDegree=r ∧ coeffTrace F=a := by
  simp only [traceStratum, mem_filter, mem_monic_layer, and_assoc]

set_option maxHeartbeats 4000000 in
theorem traceStratum_card_succ (n : ℕ) (a : K) :
    (traceStratum K (n+1) a).card = (qK K)^n := by
  obtain ⟨hm, hd, ha⟩ := traceModel_spec n a
  rw [← card_degreeLTK (K := K) n, ← card_univ]
  symm
  refine card_bij (fun p _ => traceModel n a + (p : K[X])) ?_ ?_ ?_
  · intro p _
    have hp : (p : K[X]).degree < (traceModel n a).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact (mem_degreeLT.mp p.2).trans (by exact_mod_cast Nat.lt_succ_self n)
    have he := natDegree_add_eq_left_of_degree_lt hp
    refine mem_traceStratum.mpr ⟨hm.add_of_left hp, he.trans hd, ?_⟩
    rw [coeffTrace_eq_coeff (by rw [he, hd]; omega), he, hd, Nat.add_sub_cancel, coeff_add,
      (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.2) n le_rfl, add_zero]
    rwa [coeffTrace_eq_coeff (by rw [hd]; omega), hd, Nat.add_sub_cancel] at ha
  · intro p _ q _ eq
    exact Subtype.ext (add_left_cancel eq)
  · intro F hF
    obtain ⟨fM, fD, fA⟩ := mem_traceStratum.mp hF
    have hE : F - traceModel n a ∈ degreeLT K n := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub]
      by_cases e : k = n
      · subst k
        rw [coeffTrace_eq_coeff (by rw [fD]; omega), fD, Nat.add_sub_cancel] at fA
        rw [coeffTrace_eq_coeff (by rw [hd]; omega), hd, Nat.add_sub_cancel] at ha
        rw [fA, ha, sub_self]
      by_cases e' : k = n+1
      · rw [e', ← fD, fM.coeff_natDegree, fD, ← hd, hm.coeff_natDegree, sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : (traceModel n a).natDegree < k), sub_zero]
    exact ⟨⟨F - traceModel n a, hE⟩, mem_univ _, by change traceModel n a+(F-traceModel n a)=F; abel⟩

set_option maxHeartbeats 4000000 in
theorem traceStratum_card {r : ℕ} (hr : 0 < r) (a : K) :
    (traceStratum K r a).card = (qK K)^(r-1) := by
  cases r with
  | zero => omega
  | succ n => simpa using traceStratum_card_succ n a

set_option maxHeartbeats 4000000 in
theorem traceStratum_dvd_card {r : ℕ} (a : K) {D : K[X]} (hD : D.Monic)
    (hd : D.natDegree < r) :
    ((traceStratum K r a).filter fun F => D ∣ F).card =
      (qK K)^(r-D.natDegree-1) := by
  rw [← traceStratum_card (K := K) (r := r-D.natDegree) (by omega) (a-coeffTrace D)]
  symm
  refine card_bij (fun E _ => D*E) ?_ ?_ ?_
  · intro E hE
    obtain ⟨em, ed, ea⟩ := mem_traceStratum.mp hE
    refine mem_filter.mpr ⟨mem_traceStratum.mpr ⟨hD.mul em, ?_, ?_⟩, dvd_mul_right _ _⟩
    · rw [hD.natDegree_mul em, ed]; omega
    · rw [coeffTrace_mul hD em, ea]; abel
  · intro E _ E' _ eq
    exact mul_left_cancel₀ hD.ne_zero eq
  · intro F hF
    obtain ⟨hF, E, rfl⟩ := mem_filter.mp hF
    obtain ⟨fm, fd, fa⟩ := mem_traceStratum.mp hF
    have em := Monic.of_mul_monic_left hD fm
    rw [hD.natDegree_mul em] at fd
    rw [coeffTrace_mul hD em] at fa
    have ed : E.natDegree = r-D.natDegree := by omega
    have ea : coeffTrace E = a-coeffTrace D := by
      rw [← fa]; abel
    exact ⟨E, mem_traceStratum.mpr ⟨em, ed, ea⟩, rfl⟩

end
end SuperPolyChar2.Part64

end Part64Trace

-- Adapted for this bundle from SuperPolyChar2.Part64HayesTrace. See entry for licenses and changes.
section Part64HayesTrace
namespace SuperPolyChar2.Part64
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 Part53HayesUnits Part53RaySeries Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def traceUnit (a : K) : oneUnits (K := K) 1 :=
  (wildTopEquiv K 1).symm (fun _ => a)

set_option maxHeartbeats 4000000 in
private theorem traceUnit_bijective :
    Function.Bijective (traceUnit (K:=K)) := by
  constructor
  · intro a b h
    have e := congrArg (fun u => wildTopEquiv K 1 u 0) h
    simpa [traceUnit] using e
  · intro u
    refine ⟨wildTopEquiv K 1 u 0, ?_⟩
    apply (wildTopEquiv K 1).injective
    ext i
    rw [traceUnit, Equiv.apply_symm_apply, Subsingleton.elim i 0]

set_option maxHeartbeats 4000000 in
theorem reverse_coeff_one_eq_trace (F : K[X]) : F.reverse.coeff 1 = coeffTrace F := by
  rw [coeff_reverse]
  by_cases hp : 0 < F.natDegree
  · rw [revAt_le hp, coeffTrace_eq_coeff hp]
  · have hz : F.natDegree=0 := by omega
    rw [revAt_eq_self_of_lt (by omega : F.natDegree<1),
      coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<1)]
    simp [coeffTrace, nextCoeff, hz]

set_option maxHeartbeats 4000000 in
theorem reverseUnit_one_eq_traceUnit {F : K[X]} (hf : F.Monic) :
    reverseUnit 1 hf = traceUnit (coeffTrace F) := by
  apply (wildTopEquiv K 1).injective
  funext i
  rw [traceUnit, Equiv.apply_symm_apply]
  change wildDigits (((reverseUnit 1 hf).val : (Trunc K 1)ˣ) : Trunc K 1) i.succ = _
  rw [reverseUnit_coe, wildDigits_mk]
  have hi : i.succ.val=1 := by have := i.isLt; simp only [Fin.val_succ]; omega
  rw [hi, reverse_coeff_one_eq_trace]

set_option maxHeartbeats 4000000 in
@[simp] theorem traceUnit_add (a b : K) :
    traceUnit (a+b) = traceUnit a * traceUnit b := by
  have ma : (X+C a).Monic := monic_X_add_C a
  have mb : (X+C b).Monic := monic_X_add_C b
  have ha : coeffTrace (X+C a) = a := nextCoeff_X_add_C a
  have hb : coeffTrace (X+C b) = b := nextCoeff_X_add_C b
  have e := reverseUnit_mul 1 ma mb
  simpa only [reverseUnit_one_eq_traceUnit, coeffTrace_mul ma mb, ha, hb] using e

set_option maxHeartbeats 4000000 in
@[simp] theorem traceUnit_zero : traceUnit (0:K) = 1 := by
  have e : traceUnit (0:K)*traceUnit (0:K) = traceUnit (0:K)*1 := by
    rw [← traceUnit_add, zero_add, mul_one]
  exact mul_left_cancel e

set_option maxHeartbeats 4000000 in
def traceUnitEquiv (K : Type*) [Field K] : Multiplicative K ≃* oneUnits (K:=K) 1 where
  toEquiv := Equiv.ofBijective (fun a : Multiplicative K => traceUnit (K:=K) (Multiplicative.toAdd a))
    (traceUnit_bijective (K:=K))
  map_mul' a b := traceUnit_add (K:=K) (Multiplicative.toAdd a) (Multiplicative.toAdd b)

set_option maxHeartbeats 4000000 in
@[simp] theorem traceUnitEquiv_apply (a : K) :
    traceUnitEquiv K (Multiplicative.ofAdd a) = traceUnit a := rfl

set_option maxHeartbeats 4000000 in
@[simp] theorem traceUnitEquiv_symm_apply (a : K) :
    (traceUnitEquiv K).symm (traceUnit a) = Multiplicative.ofAdd a :=
  (traceUnitEquiv K).symm_apply_apply _

set_option maxHeartbeats 4000000 in
def jointTraceChar {M : K[X]} (χ : (AdjoinRoot M)ˣ →* ℂ)
    (ψ : Multiplicative K →* ℂ) : Ray M 1 →* ℂ :=
  χ.comp (MonoidHom.fst _ _) *
    (ψ.comp (traceUnitEquiv K).symm.toMonoidHom).comp (MonoidHom.snd _ _)

set_option maxHeartbeats 4000000 in
theorem jointTraceChar_apply {M : K[X]} (χ : (AdjoinRoot M)ˣ →* ℂ)
    (ψ : Multiplicative K →* ℂ) (u : (AdjoinRoot M)ˣ) (a : K) :
    jointTraceChar χ ψ (u,traceUnit a) = χ u * ψ (Multiplicative.ofAdd a) := by
  simp [jointTraceChar]

set_option maxHeartbeats 4000000 in
theorem jointTraceChar_split {M : K[X]} (θ : Ray M 1 →* ℂ) :
    ∃ χ : (AdjoinRoot M)ˣ →* ℂ, ∃ ψ : Multiplicative K →* ℂ,
      θ = jointTraceChar χ ψ := by
  refine ⟨θ.comp (MonoidHom.inl _ _),
    (θ.comp (MonoidHom.inr _ _)).comp (traceUnitEquiv K).toMonoidHom, ?_⟩
  ext x
  obtain ⟨a,ha⟩ := traceUnit_bijective.surjective x.2
  obtain ⟨u,v⟩ := x
  dsimp at ha
  subst v
  rw [jointTraceChar_apply]
  change θ (u, traceUnit a) = θ (u,1)*θ (1,traceUnit a)
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

set_option maxHeartbeats 4000000 in
theorem trace_ray_point_iff [Fintype K] {M A : K[X]} (ha : IsCoprime A M)
    {n : ℕ} (P : MonicDegK K n) (a : K) :
    point M 1 n P = some (((Part46l4.unit_mk_iff M A).mpr ha).unit,traceUnit a) ↔
      M ∣ P.val-A ∧ coeffTrace P.val=a := by
  let hA := (Part46l4.unit_mk_iff M A).mpr ha
  by_cases hx : IsUnit (AdjoinRoot.mk M P.val)
  · have hu : hx.unit = hA.unit ↔ M ∣ P.val-A := by
      constructor
      · intro e
        exact AdjoinRoot.mk_eq_mk.mp (by rw [← hx.unit_spec, ← hA.unit_spec, e])
      · intro e
        exact Units.ext (by rw [hx.unit_spec,hA.unit_spec]; exact AdjoinRoot.mk_eq_mk.mpr e)
    simp only [point, dite_eq_left hx, Option.some.injEq, Prod.mk.injEq,
      reverseUnit_one_eq_traceUnit]
    exact and_congr hu traceUnit_bijective.injective.eq_iff
  · simp only [point, dite_eq_right hx, reduceCtorEq, false_iff]
    exact fun he => hx ((AdjoinRoot.mk_eq_mk.mpr he.1).symm ▸ hA)

end
end SuperPolyChar2.Part64

end Part64HayesTrace

-- Adapted for this bundle from SuperPolyChar2.Part64TraceMangoldt. See entry for licenses and changes.
section Part64TraceMangoldt
namespace SuperPolyChar2.Part64
open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private def traceIndicator (a : K) (F : K[X]) : ℝ := if coeffTrace F=a then 1 else 0

set_option maxHeartbeats 4000000 in
private theorem monics_zero : monics K 0 = {1} := by
  ext P
  rw [mem_monic_layer, mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have hc := hm.coeff_natDegree
    rw [hd] at hc
    calc P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hd
      _ = 1 := by rw [hc, C_1]
  · rintro rfl
    exact ⟨monic_one, natDegree_one⟩

set_option maxHeartbeats 4000000 in
private theorem trace_completion {r d : ℕ} (hd : d< r) (a : K) {D : K[X]}
    (hD : D ∈ monics K d) :
    (∑ G∈ monics K (r-d), (mangoldt D : ℝ)*traceIndicator a (D*G)) =
      (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1) := by
  obtain ⟨dm, dd⟩ := mem_monic_layer.mp hD
  have hshift (G : K[X]) (hG : G ∈ monics K (r-d)) :
      traceIndicator a (D*G) = traceIndicator (a-coeffTrace D) G := by
    rw [traceIndicator, traceIndicator, coeffTrace_mul dm (mem_monic_layer.mp hG).1]
    exact if_congr (by rw [← eq_sub_iff_add_eq', eq_comm] : _ ↔ _) rfl rfl
  rw [sum_congr rfl (fun G hG => congrArg ((mangoldt D : ℝ)*·) (hshift G hG)), ← mul_sum]
  refine congrArg ((mangoldt D : ℝ)*·) ?_
  unfold traceIndicator
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change ((traceStratum K (r-d) (a-coeffTrace D)).card : ℝ) = _
  rw [traceStratum_card (by omega), Nat.cast_pow]

set_option maxHeartbeats 4000000 in
private theorem trace_mangoldt_balance {r : ℕ} (hr : 0< r) (a : K) :
    (∑ d∈ range r, ∑ D∈ monics K d, (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1)) +
      (∑ F∈ traceStratum K r a, (mangoldt F : ℝ)) =
        (r : ℝ)*(qK K : ℝ)^(r-1) := by
  have hn :
      (∑ F∈ monics K r, (convolution mangoldt (fun _ => 1) F : ℝ) * traceIndicator a F) =
        (r : ℝ)*(qK K : ℝ)^(r-1) := by
    calc
      _ = ∑ F∈ traceStratum K r a, (r : ℝ) := by
        simp only [traceStratum, sum_filter, traceIndicator]
        apply sum_congr rfl
        intro F hF
        obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
        rw [convolution_mangoldt_one fm, fd, Int.cast_natCast, mul_ite, mul_one, mul_zero]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, traceStratum_card hr, Nat.cast_pow, mul_comm]
  rw [phase_layer_convolution mangoldt (fun _ => 1) (traceIndicator a) r,
    sum_range_succ] at hn
  simp only [Int.cast_one, mul_one] at hn
  have low :
      (∑ d∈ range r, ∑ D∈ monics K d, ∑ G∈ monics K (r-d),
        (mangoldt D : ℝ)*traceIndicator a (D*G)) =
      ∑ d∈ range r, ∑ D∈ monics K d, (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1) :=
    sum_congr rfl (fun _ hd => sum_congr rfl (fun _ hD => trace_completion (mem_range.mp hd) a hD))
  have top :
      (∑ D∈ monics K r, ∑ G∈ monics K (r-r), (mangoldt D : ℝ)*traceIndicator a (D*G)) =
        ∑ F∈ traceStratum K r a, (mangoldt F : ℝ) := by
    rw [Nat.sub_self, monics_zero, traceStratum, sum_filter]
    apply sum_congr rfl
    intro D _
    simp only [sum_singleton, mul_one, traceIndicator, mul_ite, mul_one, mul_zero]
  rwa [low, top] at hn

set_option maxHeartbeats 4000000 in
private theorem trace_partition (r : ℕ) :
    (∑ b : K, ∑ F∈ traceStratum K r b, (mangoldt F : ℝ)) =
      ∑ F∈ monics K r, (mangoldt F : ℝ) :=
  sum_fiberwise_of_maps_to (fun F _ => mem_univ (coeffTrace F)) _

set_option maxHeartbeats 4000000 in
theorem mangoldt_traceStratum {r : ℕ} (hr : 0< r) (a : K) :
    (∑ F∈ traceStratum K r a, (mangoldt F : ℝ)) = (qK K : ℝ)^(r-1) := by
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    have hh := trace_mangoldt_balance hr a
    let row (d : ℕ) := ∑ D∈ monics K d, (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1)
    let c : ℝ := (qK K:ℝ)^(r-1)
    have row_eq (d : ℕ) (hd : d ∈ range r) : row d = if d=0 then 0 else c := by
      by_cases dz : d=0
      · subst d
        dsimp only [row]
        rw [monics_zero, sum_singleton]
        simp [mangoldt, Part52PrimeVaughan.primePowerWeight]
      · have dp : 0< d := Nat.pos_of_ne_zero dz
        have hl : d< r := mem_range.mp hd
        have ht := trace_partition (K:=K) d
        have hc := sum_congr rfl (fun (b : K) (_ : b∈ univ) => ih d hl dp b)
        rw [hc, sum_const, nsmul_eq_mul, card_univ] at ht
        rw [ite_eq_right dz]
        dsimp only [row, c]
        rw [← sum_mul, ← ht]
        change (qK K:ℝ)*(qK K:ℝ)^(d-1)*(qK K:ℝ)^(r-d-1) = _
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
    have rzero : 0∈ range r := mem_range.mpr hr
    have low : (∑ d∈ range r, row d) = ((r-1 : ℕ):ℝ)*c := by
      rw [sum_congr rfl row_eq, ← sum_erase_add _ _ rzero]
      simp only [ite_true, add_zero]
      rw [sum_congr rfl (fun d hd => ite_eq_right (ne_of_mem_erase hd)), sum_const,
        nsmul_eq_mul, card_erase_of_mem rzero, card_range]
    change (∑ d∈ range r, row d) + _ = (r:ℝ)*c at hh
    rw [low, Nat.cast_sub hr, Nat.cast_one] at hh
    change _ = c
    linarith only [hh]

set_option maxHeartbeats 4000000 in
theorem mangoldt_monic_total {r : ℕ} (hr : 0< r) :
    (∑ F∈ monics K r, (mangoldt F : ℝ)) = (qK K : ℝ)^r := by
  rw [← trace_partition]
  simp_rw [mangoldt_traceStratum hr]
  rw [sum_const, nsmul_eq_mul, card_univ]
  change (qK K : ℝ)*(qK K : ℝ)^(r-1) = _
  rw [← pow_succ', show r-1+1=r by omega]

set_option maxHeartbeats 4000000 in
theorem mangoldt_avoid_trace {r : ℕ} (hr : 0< r) (a : K) :
    (∑ F∈(monics K r).filter (fun F => coeffTrace F ≠ a), (mangoldt F : ℝ)) =
      (qK K : ℝ)^r - (qK K : ℝ)^(r-1) := by
  have h :
      (∑ F∈(monics K r).filter (fun F => coeffTrace F ≠ a), (mangoldt F : ℝ)) +
       (∑ F∈ traceStratum K r a, (mangoldt F : ℝ)) =
       ∑ F∈ monics K r, (mangoldt F : ℝ) := by
    simp only [traceStratum, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro F _
    by_cases hf : coeffTrace F=a <;> simp [hf]
  rw [mangoldt_monic_total hr, mangoldt_traceStratum hr] at h
  linarith only [h]

end
end SuperPolyChar2.Part64

end Part64TraceMangoldt

-- Adapted for this bundle from SuperPolyChar2.Part64TraceReflection. See entry for licenses and changes.
section Part64TraceReflection
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
variable {n : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
theorem trace_reflect_mem (hn : 0< n) (hm : H.Monic) (hd : H.natDegree=n)
    {F : K[X]} (hF : F∈ monics K (n-1)) :
    H-F∈ traceStratum K n (coeffTrace H-1) := by
  obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
  have hle : (H-F).natDegree≤ n := (natDegree_sub_le _ _).trans (by rw [hd, fd]; omega)
  have hc : (H-F).coeff n=1 := by
    have hh := hm.coeff_natDegree
    have hfz : F.coeff n=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hh
    rw [coeff_sub, hh, hfz, sub_zero]
  have hg := natDegree_eq_of_le_of_coeff_ne_zero hle (hc ▸ one_ne_zero)
  have hz : F.coeff (n-1)=1 := by simpa only [fd] using fm.coeff_natDegree
  refine mem_traceStratum.mpr ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hc, hg, ?_⟩
  rw [coeffTrace_eq_coeff (by omega : 0<(H-F).natDegree), hg,
    coeffTrace_eq_coeff (by omega : 0< H.natDegree), hd, coeff_sub, hz]

set_option maxHeartbeats 4000000 in
theorem trace_unreflected_mem (hn : 0< n) (hm : H.Monic) (hd : H.natDegree=n)
    {G : K[X]} (hG : G∈ traceStratum K n (coeffTrace H-1)) :
    H-G∈ monics K (n-1) := by
  obtain ⟨gm, gd, ga⟩ := mem_traceStratum.mp hG
  have hle : (H-G).natDegree≤ n-1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
    rw [coeff_sub]
    by_cases eq : k=n
    · subst k
      rw [← hd, hm.coeff_natDegree, hd, ← gd, gm.coeff_natDegree, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree< k),
        coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree< k), sub_zero]
  have hc : (H-G).coeff (n-1)=1 := by
    rw [coeffTrace_eq_coeff (by omega : 0< G.natDegree), gd,
      coeffTrace_eq_coeff (by omega : 0< H.natDegree), hd] at ga
    rw [coeff_sub, ga]
    abel
  exact mem_monic_layer.mpr ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (hc ▸ one_ne_zero)⟩

set_option maxHeartbeats 4000000 in
theorem trace_reflect_sum {A : Type*} [AddCommMonoid A] (hn : 0< n) (hm : H.Monic)
    (hd : H.natDegree=n) (f : K[X] → A) :
    (∑ F∈ monics K (n-1), f (H-F)) = ∑ G∈ traceStratum K n (coeffTrace H-1), f G := by
  exact sum_bij' (fun F _ => H-F) (fun G _ => H-G)
    (fun _ hF => trace_reflect_mem hn hm hd hF)
    (fun _ hG => trace_unreflected_mem hn hm hd hG)
    (fun _ _ => sub_sub_cancel _ _)
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem trace_reflect_add_mem (hn : 0< n) (hm : H.Monic) (hd : H.natDegree=n)
    {F : K[X]} (hF : F∈ monics K (n-1)) :
    F+H∈ traceStratum K n (coeffTrace H-1) := by
  simpa only [CharTwo.sub_eq_add, add_comm H] using trace_reflect_mem hn hm hd hF

set_option maxHeartbeats 4000000 in
theorem trace_unreflected_add_mem (hn : 0< n) (hm : H.Monic) (hd : H.natDegree=n)
    {G : K[X]} (hG : G∈ traceStratum K n (coeffTrace H-1)) :
    G+H∈ monics K (n-1) := by
  simpa only [CharTwo.sub_eq_add, add_comm H] using trace_unreflected_mem hn hm hd hG

set_option maxHeartbeats 4000000 in
theorem trace_reflect_add_sum {A : Type*} [AddCommMonoid A] (hn : 0< n) (hm : H.Monic)
    (hd : H.natDegree=n) (f : K[X] → A) :
    (∑ F∈ monics K (n-1), f (F+H)) = ∑ G∈ traceStratum K n (coeffTrace H-1), f G := by
  simpa only [CharTwo.sub_eq_add, add_comm H] using trace_reflect_sum hn hm hd f

end
end SuperPolyChar2.Part64

end Part64TraceReflection

-- Adapted for this bundle from SuperPolyChar2.Part64LowEvenConductor. See entry for licenses and changes.
section Part64LowEvenConductor
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part63
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def lowForbiddenTrace (Q b : K[X]) : K := coeffTrace Q + coeffTrace b + 1

set_option maxHeartbeats 4000000 in
private theorem goldbachLow_sqrt_trace_drop (x : K) :
    1+sqrtK x=0 ↔ x=1 := by
  constructor
  · intro h
    have h' := congrArg (fun t : K => 1+t) h
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] at h'
    apply sqrtK_injective (K:=K)
    rwa [map_one]
  · rintro rfl
    rw [map_one,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_even_conductor {π s Q b : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hka : r+a=2*k+1) (ht : coeffTrace π ≠ lowForbiddenTrace Q b)
    (U : MonicDegK K k) :
    let d := s.natDegree+Q.natDegree+k
    let D := longConductor π s Q b U.val
    D ≠ 0 ∧ D.natDegree=d ∧
      D.leadingCoeff=1+sqrtK (coeffTrace π+coeffTrace Q+coeffTrace b) := by
  intro d D
  let F := s*Q*U.val
  let V := π*Q*b
  let v := split1K V
  have hF := (hs.mul hQ).mul U.property.1
  have hFd : F.natDegree=d := by
    unfold F d
    rw [(hs.mul hQ).natDegree_mul U.property.1,hs.natDegree_mul hQ,U.property.2]
  have hVd : V.natDegree=2*(d+1) := by
    unfold V d
    rw [(hπ.monic.mul hQ).natDegree_mul hb.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hb.natDegree_eq]
    omega
  have hVt : V.coeff (2*d+1)=coeffTrace π+coeffTrace Q+coeffTrace b := by
    rw [←show V.natDegree-1=2*d+1 by rw [hVd]; omega,
      ←coeffTrace_eq_coeff (by rw [hVd]; omega)]
    unfold V
    rw [coeffTrace_mul (hπ.monic.mul hQ) hb.monic,coeffTrace_mul hπ.monic hQ]
  have hvd : v.natDegree ≤ d := by
    by_contra! h
    have hne : v ≠ 0 := by intro hz; rw [hz,natDegree_zero] at h; omega
    have hcoeff := leadingCoeff_ne_zero.mpr hne
    change (split1K V).coeff v.natDegree ≠ 0 at hcoeff
    rw [coeff_split1K,coeff_eq_zero_of_natDegree_lt (by rw [hVd]; omega),map_zero] at hcoeff
    exact hcoeff rfl
  have hD : D=F+v := rfl
  have hbound : D.natDegree ≤ d := by rw [hD]; exact (natDegree_add_le _ _).trans (max_le hFd.le hvd)
  have hdc : D.coeff d=1+sqrtK (coeffTrace π+coeffTrace Q+coeffTrace b) := by
    have hFc : F.coeff d=1 := hFd ▸ hF.coeff_natDegree
    rw [hD,coeff_add,hFc,show v.coeff d=(split1K V).coeff d from rfl,coeff_split1K,hVt]
  have hdc_nz : D.coeff d ≠ 0 := by
    intro hz
    have h := (goldbachLow_sqrt_trace_drop _).mp (hdc.symm.trans hz)
    apply ht
    unfold lowForbiddenTrace
    have h' : coeffTrace π+(coeffTrace Q+coeffTrace b)=1 := by simpa only [add_assoc] using h
    calc
      _ = (coeffTrace π+(coeffTrace Q+coeffTrace b))+(coeffTrace Q+coeffTrace b) := by
        rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      _ = 1+(coeffTrace Q+coeffTrace b) := by rw [h']
      _ = _ := add_comm ..
  have hdeg : D.natDegree=d := le_antisymm hbound (le_natDegree_of_ne_zero hdc_nz)
  exact ⟨fun h => hdc_nz (by rw [h,coeff_zero]),hdeg,by rw [leadingCoeff,hdeg,hdc]⟩

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem goldbachLow_even_actual_degree {π s Q b Z : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hZ : Z.IsMonicOfDegree a) (hka : r+a=2*k+1) :
    ((π*Q)*(s^2*Q*Z+b)).IsMonicOfDegree (2*(s.natDegree+Q.natDegree+k+1)) := by
  let F := (π*Q)*b
  let V := (π*Q)*(s^2*Q*Z)
  have hF := (hπ.monic.mul hQ).mul hb.monic
  have hV := (hπ.monic.mul hQ).mul (((hs.pow 2).mul hQ).mul hZ.monic)
  have hFd : F.natDegree=2*(s.natDegree+Q.natDegree+k+1) := by
    unfold F
    rw [(hπ.monic.mul hQ).natDegree_mul hb.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hb.natDegree_eq]
    omega
  have hVd : V.natDegree=2*(s.natDegree+Q.natDegree+k)+1 := by
    unfold V
    rw [(hπ.monic.mul hQ).natDegree_mul (((hs.pow 2).mul hQ).mul hZ.monic),
      hπ.monic.natDegree_mul hQ,((hs.pow 2).mul hQ).natDegree_mul hZ.monic,
      (hs.pow 2).natDegree_mul hQ,natDegree_pow,hπ.natDegree_eq,hZ.natDegree_eq]
    omega
  have hlt : V.degree< F.degree := by
    rw [degree_eq_natDegree hV.ne_zero,degree_eq_natDegree hF.ne_zero,hFd,hVd]
    exact_mod_cast (show 2*(s.natDegree+Q.natDegree+k)+1 < 2*(s.natDegree+Q.natDegree+k+1) by omega)
  rw [show (π*Q)*(s^2*Q*Z+b)=F+V by unfold F V; ring]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hFd,hF.add_of_left hlt⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_even_actual_split {π s Q b Z : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hZ : Z.IsMonicOfDegree a) (hka : r+a=2*k+1)
    (ht : coeffTrace π ≠ lowForbiddenTrace Q b) :
    let d := s.natDegree+Q.natDegree+k
    let A := s^2*Q*Z+b
    (axisE (π*Q) A).IsMonicOfDegree (d+1) ∧
    ((axisD (π*Q) A) ≠ 0) ∧ (axisD (π*Q) A).natDegree=d ∧
    (axisD (π*Q) A).leadingCoeff=1+sqrtK (coeffTrace π+coeffTrace Q+coeffTrace b) := by
  intro d A
  have hf := goldbachLow_even_actual_degree hπ hs hQ hb hZ hka
  let F : MonicDegK K (2*(d+1)) := ⟨(π*Q)*A,hf.monic,hf.natDegree_eq⟩
  let E := (frobSplitEquivEvenK (K:=K) (d+1) F).1
  have hE : (axisE (π*Q) A).IsMonicOfDegree (d+1) := ⟨E.property.2,E.property.1⟩
  have hU := axisD_monic_and_deg_of_odd_prod hπ.monic hZ.monic
    ((hπ.mul hZ).natDegree_eq.trans hka)
  let U : MonicDegK K k := ⟨axisD π Z,hU.1,hU.2.1⟩
  refine ⟨hE,?_⟩
  rw [←longConductor_eq_axisD]
  exact goldbachLow_even_conductor hπ hs hQ hb hka ht U

end
end SuperPolyChar2.Part64

end Part64LowEvenConductor

-- Adapted for this bundle from SuperPolyChar2.Part64LowMixedFibre. See entry for licenses and changes.
section Part64LowMixedFibre
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part63 SuperPolyChar2.Part39a
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem low_mul_degree_lt {f g : K[X]} {a b : ℕ} (hf : f.natDegree ≤ a)
    (hg : g.degree < (b:WithBot ℕ)) : (f*g).degree < ((a+b:ℕ):WithBot ℕ) := by
  by_cases h₀ : f=0
  · simp [h₀]
  by_cases h₁ : g=0
  · simp [h₁]
  rw [degree_eq_natDegree h₁] at hg
  have h : g.natDegree < b := WithBot.coe_lt_coe.mp hg
  have hd : f.natDegree+g.natDegree< a+b := by omega
  rw [degree_eq_natDegree (mul_ne_zero h₀ h₁),natDegree_mul h₀ h₁]
  exact WithBot.coe_lt_coe.mpr hd

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem low_square_fibre_monic {a r m : ℕ} {π Z W : K[X]}
    (hπ : π.IsMonicOfDegree r) (hZ : Z.IsMonicOfDegree a)
    (ha : r+2*m=a+1) (hw : W.degree < (m:WithBot ℕ)) :
    (Z+π*W^2).IsMonicOfDegree a := by
  by_cases hW : W=0
  · simpa [hW] using hZ
  have hwm : W.natDegree < m := by
    rw [degree_eq_natDegree hW] at hw
    exact WithBot.coe_lt_coe.mp hw
  have hh : (π*W^2).degree < Z.degree := by
    rw [degree_eq_natDegree hZ.monic.ne_zero,degree_eq_natDegree
      (mul_ne_zero hπ.monic.ne_zero (pow_ne_zero 2 hW)),
      natDegree_mul hπ.monic.ne_zero (pow_ne_zero 2 hW),natDegree_pow,hZ.natDegree_eq,hπ.natDegree_eq]
    have h' : r+2*W.natDegree < a := by omega
    exact WithBot.coe_lt_coe.mpr h'
  exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hZ.natDegree_eq,hZ.monic.add_of_left hh⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_odd_shape {a r k : ℕ} {π s Q e Z : K[X]}
    (hπ : π.IsMonicOfDegree r) (hZ : Z.IsMonicOfDegree a)
    (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    (compactLowOdd π s Q e Z).Monic ∧
      (compactLowOdd π s Q e Z).natDegree=k+s.natDegree+Q.natDegree ∧
      (compactLowEven π s Q e Z).natDegree≤ k+s.natDegree+Q.natDegree := by
  have hm := ((hs.pow 2).mul hQ).mul hZ.monic
  have hd : (s^2*Q*Z).natDegree=2*s.natDegree+Q.natDegree+a := by
    rw [((hs.pow 2).mul hQ).natDegree_mul hZ.monic,(hs.pow 2).natDegree_mul hQ,
      natDegree_pow,hZ.natDegree_eq]
  have hlt : e.degree<(s^2*Q*Z).degree := by rwa [degree_eq_natDegree hm.ne_zero,hd]
  have hx : (compactLowActualRow s Q e Z).IsMonicOfDegree (2*s.natDegree+Q.natDegree+a) :=
    ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hd,hm.add_of_left hlt⟩
  have hπx : ((π*Q)*compactLowActualRow s Q e Z).natDegree=2*(k+s.natDegree+Q.natDegree)+1 := by
    rw [(hπ.monic.mul hQ).natDegree_mul hx.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hx.natDegree_eq]
    omega
  exact axisD_monic_and_deg_of_odd_prod (hπ.monic.mul hQ) hx.monic hπx

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem low_true_coprime_row {π s Q e Z W : K[X]} (hπ : Irreducible π)
    (hP : ¬ π ∣ compactLowActualRow s Q e Z) (he : IsCoprime (s^2*Q) e) :
    IsCoprime (π*Q) (compactLowActualRow s Q e (Z+π*W^2)) := by
  let Y := compactLowActualRow s Q e (Z+π*W^2)
  have h₁ : IsCoprime π Y := hπ.coprime_iff_not_dvd.mpr fun hd =>
    hP (by
      have hh : compactLowActualRow s Q e Z=Y-π*(s^2*Q*W^2) := by unfold Y compactLowActualRow; ring
      rw [hh]
      exact dvd_sub hd (dvd_mul_right ..))
  have h₂ := he.of_isCoprime_of_dvd_left (dvd_mul_left Q (s^2))
  obtain ⟨a,b,hh⟩ := h₂
  refine h₁.mul_left ⟨a-b*s^2*(Z+π*W^2),b,?_⟩
  unfold Y compactLowActualRow
  linear_combination hh

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem low_mu_sq {P : K[X]} (hP : Squarefree P) : muK P^2=1 := by
  unfold muK
  rw [ite_eq_left hP,←pow_mul,mul_comm,pow_mul]
  norm_num

set_option maxHeartbeats 4000000 in
theorem goldbachLow_mixed_frozen_product {a r k m : ℕ} {π Z R : K[X]}
    (hπ : π.IsMonicOfDegree r) (hir : Irreducible π)
    (hZ : Z.IsMonicOfDegree a) (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1≤ k)
    (s Q e : Fin 2 → K[X])
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (hTrace : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1)) (hR : R.Monic)
    (hFit : (compactLowFreeze (fun i => compactLowOdd π (s i) (Q i) (e i) Z) R).natDegree+1 ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    let ℓ := m-Rf.natDegree-1
    ∀ (w : degreeLT K Rf.natDegree) (t : K),
    let w₀ := w.val+Rf*(Polynomial.C t*X^ℓ)
    let Z₀ := Z+π*w₀^2
    let U := fun i => compactLowEven π (s i) (Q i) (e i) Z₀
    let L := fun i => (π*s i*Q i)*Rf
    ∃ b : ℤ, |b|≤1 ∧ ∀ x : degreeLT K ℓ,
      (∏ i, muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w₀+Rf*x.val)^2))) =
        b * (∏ i, ∏ P ∈ irredSuppK (sqfreePartK (C i)),
          chiMultiPK (C i) {0} P (splitPairK (U i+L i*x.val))) := by
  intro C Rf ℓ w t w₀ Z₀ U L
  let d (i : Fin 2) := k+(s i).natDegree+(Q i).natDegree
  have hFit' : Rf.natDegree+1≤ m := hFit
  have hRm := compactLowFreeze_monic C hR
  have hℓ : Rf.natDegree+(ℓ+1)=m := by unfold ℓ; omega
  have hwd : w.val.degree < (m:WithBot ℕ) := (Polynomial.mem_degreeLT.mp w.2).trans_le
    (by exact_mod_cast (show Rf.natDegree≤ m by omega))
  have ht : (Polynomial.C t*X^ℓ : K[X]).degree < ((ℓ+1:ℕ):WithBot ℕ) :=
    (degree_C_mul_X_pow_le ℓ t).trans_lt (by exact_mod_cast Nat.lt_succ_self ℓ)
  have hw₀ : w₀.degree < (m:WithBot ℕ) := by
    have ht' := low_mul_degree_lt (f := Rf) le_rfl ht
    rw [hℓ] at ht'
    exact (degree_add_le ..).trans_lt (max_lt hwd ht')
  have hZ₀ := low_square_fibre_monic hπ hZ ha hw₀
  have hCr (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) Z₀ = C i :=
    (compactLow_actual_row_translate π (s i) (Q i) (e i) Z w₀).1
  have hbase₀ := goldbachLow_odd_shape hπ hZ₀ (hs 0) (hQm 0) hk he₀
  change (compactLowOdd π (s 0) (Q 0) (e 0) Z₀).Monic ∧
    (compactLowOdd π (s 0) (Q 0) (e 0) Z₀).natDegree=d 0 ∧ (U 0).natDegree≤ d 0 at hbase₀
  rw [hCr 0] at hbase₀
  have hbase₁ := goldbachLow_even_actual_split hπ (hs 1) (hQm 1) he₁ hZ₀ hk hTrace
  have hshape₁ : (U 1).IsMonicOfDegree (d 1+1) ∧ C 1≠0 ∧ (C 1).natDegree+1=d 1+1 := by
    change (U 1).IsMonicOfDegree ((s 1).natDegree+(Q 1).natDegree+k+1) ∧
      compactLowOdd π (s 1) (Q 1) (e 1) Z₀ ≠ 0 ∧
      (compactLowOdd π (s 1) (Q 1) (e 1) Z₀).natDegree =
        (s 1).natDegree+(Q 1).natDegree+k ∧ _ at hbase₁
    rw [hCr 1] at hbase₁
    refine ⟨?_,hbase₁.2.1,?_⟩
    · simpa only [d,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hbase₁.1
    · rw [hbase₁.2.2.1]
      unfold d
      omega
  let γ₀ := oddInfSignK K (d 0)*chiSingleHcanK (C 0) 0 (splitPairK (U 0))
  let γ₁ := infSignK (U 1) (C 1) *
    chiSingleHcanK (oddModulus (C 1)) 0 (splitPairK (Polynomial.C (C 1).leadingCoeff⁻¹*(U 1)))
  let V (i : Fin 2) := π*Q i
  let b := (muK (V 0)*γ₀)*(muK (V 1)*γ₁)
  refine ⟨b,?_,?_⟩
  · have hb₀ : |γ₀| ≤ 1 := by
      unfold γ₀
      rw [abs_mul,abs_oddInfSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    have hb₁ : |γ₁| ≤ 1 := by
      unfold γ₁
      rw [abs_mul,abs_infSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    have hb_i (i : Fin 2) (z : ℤ) (hz : |z| ≤ 1) : |muK (V i)*z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_muK_le_one (V i)) hz (abs_nonneg z) zero_le_one).trans_eq (one_mul _)
    unfold b
    rw [abs_mul]
    exact (mul_le_mul (hb_i 0 γ₀ hb₀) (hb_i 1 γ₁ hb₁)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  intro x
  let W := w₀+Rf*x.val
  let Y i := compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)
  let D' i := ∏ P ∈ irredSuppK (sqfreePartK (C i)), chiMultiPK (C i) {0} P (splitPairK (U i+L i*x.val))
  have hw : W.degree < (m:WithBot ℕ) := by
    have hx := low_mul_degree_lt (f := Rf) le_rfl (Polynomial.mem_degreeLT.mp x.2)
    have h := show Rf.natDegree+ℓ ≤ m by omega
    exact (degree_add_le ..).trans_lt (max_lt hw₀ (hx.trans_le (by exact_mod_cast h)))
  have hZw := low_square_fibre_monic hπ hZ ha hw
  have hTrans (i : Fin 2) : compactLowEven π (s i) (Q i) (e i) (Z+π*W^2)=U i+L i*x.val := by
    rw [(compactLow_actual_row_translate π (s i) (Q i) (e i) Z W).2]
    have hu : U i=compactLowEven π (s i) (Q i) (e i) Z+π*s i*Q i*w₀ :=
      (compactLow_actual_row_translate π (s i) (Q i) (e i) Z w₀).2
    rw [hu]; unfold W L; ring
  have hFrob (i : Fin 2) : V i*Y i=(U i+L i*x.val)^2+X*(C i)^2 := by
    calc
      _ = (compactLowEven π (s i) (Q i) (e i) (Z+π*W^2))^2 +
          X*(compactLowOdd π (s i) (Q i) (e i) (Z+π*W^2))^2 := axis_frob_identity _ _
      _ = _ := by rw [hTrans i,(compactLow_actual_row_translate π (s i) (Q i) (e i) Z W).1]
  have hMu (i : Fin 2) : muK (Y i)=muK (V i)*muK ((U i+L i*x.val)^2+X*(C i)^2) := by
    rw [←hFrob,muK_mul_coprime (low_true_coprime_row hir (hπA i) (heC i)),
      ←mul_assoc,←pow_two,low_mu_sq (squarefree_mul_of_isCoprime
        (hir.coprime_iff_not_dvd.mpr (hπQ i)) hir.squarefree (hQsq i)),one_mul]
  have hFreeze (i : Fin 2) : Part41e.freezeMod C ∣ L i*x.val :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_lcm_left (Part41e.freezeMod C) R) _) _
  have hOdd : muK ((U 0+L 0*x.val)^2+X*(C 0)^2) = γ₀*D' 0 := by
    have hh := (goldbachLow_odd_shape hπ hZw (hs 0) (hQm 0) hk he₀).2.2
    rw [hTrans 0] at hh
    obtain ⟨v,hv⟩ := hFreeze 0
    unfold γ₀ D'
    rw [hv] at hh ⊢
    exact Part41e.odd_row_on_class C 0 (U 0) v hbase₀.1 hbase₀.2.1
      (by unfold d; omega) hh
  have hEven : muK ((U 1+L 1*x.val)^2+X*(C 1)^2) = γ₁*D' 1 := by
    have hL : (L 1).natDegree = r+(s 1).natDegree+(Q 1).natDegree+Rf.natDegree := by
      unfold L
      rw [((hπ.monic.mul (hs 1)).mul (hQm 1)).natDegree_mul hRm,
        (hπ.monic.mul (hs 1)).natDegree_mul (hQm 1),hπ.monic.natDegree_mul (hs 1),hπ.natDegree_eq]
    have hx := low_mul_degree_lt (f := L 1) hL.le (Polynomial.mem_degreeLT.mp x.2)
    have hJ : r+(s 1).natDegree+(Q 1).natDegree+Rf.natDegree+ℓ=d 1+1-1 := by unfold d; omega
    rw [hJ] at hx
    have hf : (sqfullPartK (C 1))^2 ∣ Part41e.freezeMod C := by
      unfold Part41e.freezeMod
      exact dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun j => (sqfullPartK (C j))^2) (mem_univ 1)) _
    exact goldbachEvenRow_actual_on_class hshape₁.1 (by omega) hshape₁.2.1 hshape₁.2.2 hx
      (hf.trans (hFreeze 1))
  change (∏ i, muK (Y i)) = b*(∏ i,D' i)
  rw [Fin.prod_univ_two,Fin.prod_univ_two,hMu 0,hMu 1,hOdd,hEven]
  unfold b
  ring

end
end SuperPolyChar2.Part64

end Part64LowMixedFibre

-- Adapted for this bundle from SuperPolyChar2.Part64LowGoodCubic. See entry for licenses and changes.
section Part64LowGoodCubic
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part63 SuperPolyChar2.Part39a
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite42x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem goldbachLow_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C ≠ 0) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h0 := (dvd_iff_multK_pos hp hir.prime hC).mp hdiv
  have h1 : ¬ 2 ≤ multK C P := fun hh => hS ((pow_dvd_iff_multK_le hp hir.prime hC 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC).mpr ⟨hp,hir,hdiv⟩,by omega⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_mixed_good_residue {a r k m H : ℕ} {π Z R : K[X]}
    (hp : π.IsMonicOfDegree r) (hπ : Irreducible π)
    (hZ : Z.IsMonicOfDegree a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1≤ k) (hH : 1≤ H)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hR : R.Monic) (hRh : R.natDegree≤ H)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+3≤ρ i)
    (hRoom : 2*ρ 0+5*H+3≤ m) (hOther : ρ 1+6*H+3≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ))| ≤
      compactLowCubicRate K (ρ 0) H := by
  intro C Rf w
  obtain ⟨hMarkers,hIso,hFull⟩ := hGood
  have hRf : Rf.natDegree≤5*H+2 := compactLowFreeze_degree C hR hRh hFull
  have hfit : Rf.natDegree+1≤ m := by omega
  let ℓ := m-Rf.natDegree-1
  have hℓ : ℓ+1=m-Rf.natDegree := by unfold ℓ; omega
  let f (W : K[X]) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)):ℝ)
  have hCdeg (i : Fin 2) : C i ≠ 0 ∧ (C i).natDegree=k+(s i).natDegree+(Q i).natDegree := by
    fin_cases i
    · have h := goldbachLow_odd_shape hp hZ (hs 0) (hQm 0) hk he₀
      exact ⟨h.1.ne_zero,h.2.1⟩
    · change C 1 ≠ 0 ∧ (C 1).natDegree=k+(s 1).natDegree+(Q 1).natDegree
      have h := goldbachLow_even_actual_split hp (hs 1) (hQm 1) he₁ hZ hk ht
      refine ⟨h.2.1,?_⟩
      have hd : (C 1).natDegree=(s 1).natDegree+(Q 1).natDegree+k := h.2.2.1
      rw [hd]
      omega
  have hPC (i : Fin 2) := compactLowWitnessPool_spec.mp (hPw i)
  have hPi : Function.Injective P := by
    intro i j h
    exact hρ ((hPC i).2.2.1.symm.trans ((congrArg natDegree h).trans (hPC j).2.2.1))
  have hMark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (C i)) :=
    goldbachLow_mark_simple (hPC i).1 (hPC i).2.1 (hCdeg i).1 (hMarkers i).1 (hMarkers i).2
  have hIso' (i : Fin 2) (hi : i ≠ 0) : ¬ P 0 ∣ C i := by
    have h : i=1 := by fin_cases i <;> simp_all
    rwa [h]
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  have hpdeg : (P 0).natDegree=ρ 0 := (hPC 0).2.2.1
  have hGap0 := hGap 0
  have hpdegH : H<(P 0).natDegree := by omega
  have hnoRf : ¬ P 0 ∣ Rf := compactLowFreeze_target_unit C (hPC 0).2.1 hH hpdegH hR hRh hFull
  have hnoπ : ¬ P 0 ∣ π := by
    intro hd
    have hn := natDegree_le_of_dvd hd hp.monic.ne_zero
    rw [hp.natDegree_eq,hpdeg] at hn
    omega
  have hnoL₀ : ¬ P 0 ∣ s 0*Q 0 := by
    intro hd
    apply (hPC 0).2.2.2
    exact hd.trans ⟨((s 1)^2*Q 1)*s 0,by ring⟩
  have hUnit : ¬ P 0 ∣ L 0 := by
    intro hL
    rcases (hPC 0).2.1.prime.dvd_or_dvd hL with h | h
    · rw [mul_assoc] at h
      exact ((hPC 0).2.1.prime.dvd_or_dvd h).elim hnoπ hnoL₀
    · exact hnoRf h
  have hGeom (i : Fin 2) : (C i).natDegree+H≤ℓ+(P i).natDegree := by
    have h := hGap i
    rw [(hCdeg i).2,(hPC i).2.2.1]
    unfold ℓ
    omega
  have hErase : (univ : Finset (Fin 2)).erase 0={1} := by decide
  have hTail : (∑ i ∈ univ.erase (0:Fin 2), (P i).natDegree)+H≤ℓ := by
    rw [hErase,sum_singleton,(hPC 1).2.2.1]
    unfold ℓ
    omega
  let g (x : K[X]) := f (w.val+Rf*x)
  change |wAvg (fun x : degreeLT K (m-Rf.natDegree) => g x.val)| ≤ _
  rw [←hℓ]
  refine goldbachLow_top_average (ℓ := ℓ) g ?_
  intro t
  let w₀ := w.val+Rf*(Polynomial.C t*X^ℓ)
  let Z₀ := Z+π*w₀^2
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z₀
  obtain ⟨b,hb,hEq⟩ := goldbachLow_mixed_frozen_product hp hπ hZ ha hk hk₀ s Q e hs hQm hQsq
    hπQ hπA heC he₀ he₁ ht hR hfit w t
  let c (i : Fin 2) := (C i).leadingCoeff⁻¹
  let N (i : Fin 2) := oddModulus (C i)
  let V (i : Fin 2) := Polynomial.C (c i)*U i
  let A (i : Fin 2) := Polynomial.C (c i)*L i
  have hNorm (w : K[X]) :
      (∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (N i)),
        (chiMultiPK (N i) {0} P' (splitPairK (V i+A i*w)):ℝ)) =
      (∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (C i)),
        (chiMultiPK (C i) {0} P' (splitPairK (U i+L i*w)):ℝ)) :=
    goldbachLow_finite_affine_norm C U L (fun i => (hCdeg i).1) w
  let f' (x : degreeLT K ℓ) := ∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (N i)),
    (chiMultiPK (N i) {0} P' (splitPairK (V i+A i*x.val)):ℝ)
  have hx (x : degreeLT K ℓ) : g (Polynomial.C t*X^ℓ+x.val) = (b:ℝ)*f' x := by
    unfold g
    have h : w.val+Rf*(Polynomial.C t*X^ℓ+x.val)=w₀+Rf*x.val := by unfold w₀; ring
    rw [h]
    unfold f'
    rw [hNorm x.val]
    unfold f
    exact_mod_cast hEq x
  have hAvg : wAvg (fun x : degreeLT K ℓ => g (Polynomial.C t*X^ℓ+x.val))=(b:ℝ)*wAvg f' := by
    unfold wAvg
    simp only [hx,←mul_sum,mul_div_assoc]
  have hcn (i : Fin 2) : c i ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (hCdeg i).1)
  have hN (i : Fin 2) : (N i).Monic := oddModulus_monic (hCdeg i).1
  have hNs (i : Fin 2) : sqfreePartK (N i)=sqfreePartK (C i) :=
    (goldbachEvenRow_oddModulus_support (hCdeg i).1).2.1
  have hNd (i : Fin 2) : (N i).natDegree=(C i).natDegree := by
    change (Polynomial.C (c i)*C i).natDegree=(C i).natDegree
    rw [natDegree_C_mul (hcn i)]
  have hNdiv (i : Fin 2) (q : K[X]) : q ∣ N i ↔ q ∣ C i :=
    goldbachEvenRow_dvd_scale (hcn i)
  have hNMark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (N i)) := by
    rw [hNs i]; exact hMark i
  have hNGeom (i : Fin 2) : (N i).natDegree+H≤ℓ+(P i).natDegree := by
    rw [hNd i]; exact hGeom i
  have hA : ¬ P 0 ∣ A 0 := fun hd => hUnit ((goldbachEvenRow_dvd_scale (hcn 0)).mp hd)
  have hLeaf := Part41n.marked_dilated_walsh (m:=ℓ) (J:=H) (0:Fin 2) N P V A
    hN (fun i => (hPC i).1) (fun i => (hPC i).2.1) hPi hNMark
    (fun i hi hd => hIso' i hi ((hNdiv i _).mp hd))
    ((hNdiv 0 _).mpr (hMarkers 0).1) (fun hd => (hMarkers 0).2 ((hNdiv 0 _).mp hd))
    hA hpdegH.le (by rw [hpdeg]; unfold ℓ; omega) hNGeom hTail 0 0
  rw [hpdeg] at hLeaf
  simp only [AddMonoidHom.zero_apply,add_zero,GoldbachF2tExp2CorrAux.Part1.signZ2_zero,Int.cast_one,one_mul] at hLeaf
  have hG : |wAvg f'|^(512:ℕ)≤
      2/Real.sqrt ((qK K:ℝ)^(ρ 0))+511*((qK K:ℝ)^H)⁻¹ := by
    change |wAvg f'|^(512:ℕ) ≤ 2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) +
      ((2:ℝ)^9-1)*((qK K:ℝ)^H)⁻¹ at hLeaf
    rw [show (2:ℝ)^9-1 = 511 by norm_num] at hLeaf
    exact hLeaf
  unfold compactLowCubicRate
  rw [hAvg]
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (show (0:ℝ)<512 by norm_num)).2
  rw [show (512:ℝ)=((512:ℕ):ℝ) by norm_num,Real.rpow_natCast,abs_mul]
  have hb' : |(b:ℝ)| ≤ 1 := by exact_mod_cast hb
  have hB : |(b:ℝ)| * |wAvg f'| ≤ |wAvg f'| :=
    (mul_le_mul_of_nonneg_right hb' (abs_nonneg (wAvg f'))).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB _).trans hG

end
end SuperPolyChar2.Part64

end Part64LowGoodCubic

-- Adapted for this bundle from SuperPolyChar2.Part64LowGatedCubic. See entry for licenses and changes.
section Part64LowGatedCubic
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part39a SuperPolyChar2.Part36b1b SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite42x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_gate_residue {R Rf : K[X]}
    (hR : R ∣ Rf) (π Z s Q e w x : K[X]) :
    R ∣ compactLowActualRow s Q e (Z+π*(w+Rf*x)^2) ↔
    R ∣ compactLowActualRow s Q e (Z+π*w^2) := by
  have h : compactLowActualRow s Q e (Z+π*(w+Rf*x)^2) =
      compactLowActualRow s Q e (Z+π*w^2) + (s^2*Q*π)*(Rf*x)^2 := by
    unfold compactLowActualRow
    rw [CharTwo.add_sq]
    ring
  have hdiv : R ∣ (s^2*Q*π)*(Rf*x)^2 :=
    dvd_mul_of_dvd_right ((hR.trans (dvd_mul_right Rf x)).trans (dvd_pow_self _ (by decide))) _
  rw [h]
  exact ⟨fun hh => by simpa using dvd_sub hh hdiv,fun hh => dvd_add hh hdiv⟩

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
private theorem compactLow_short_gate_mean_bound {h : K[X]} {H m : ℕ}
    (F : K[X] → K[X]) (f : K[X] → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ R ∈ compactLowShortTags h H,
      |wAvg (fun v : degreeLT K m => if R ∣ F v.val then f v.val else 0)| ≤ B) :
    |wAvg (fun v : degreeLT K m => compactLowShortGate h H (F v.val) * f v.val)| ≤
      ((monicDivisorsK h).card:ℝ)*B := by
  let S := compactLowShortTags h H
  have hEq : wAvg (fun v : degreeLT K m => compactLowShortGate h H (F v.val) * f v.val) =
      ∑ R ∈ S,(muK R:ℝ)*wAvg (fun v : degreeLT K m =>
        if R ∣ F v.val then f v.val else 0) := by
    unfold wAvg compactLowShortGate
    simp only [sum_mul]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro R _
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases h : R ∣ F v.val <;> simp [h]
  rw [hEq]
  calc
    _ ≤ ∑ R ∈ S, |(muK R:ℝ) * wAvg (fun v : degreeLT K m =>
        if R ∣ F v.val then f v.val else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,B := by
      apply sum_le_sum
      intro R hR
      rw [abs_mul, ← one_mul B]
      exact mul_le_mul (by exact_mod_cast abs_muK_le_one R) (hb R hR)
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      have hsub : S ⊆ monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hB

set_option maxHeartbeats 4000000 in
theorem goldbachLow_good_shortgate_full {a r k m H : ℕ} {π Z h : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+3 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+3 ≤ m) (hOther : ρ 1+6*H+3 ≤ m) :
    |wAvg (fun v : degreeLT K m =>
      compactLowShortGate h H (compactLowActualRow (s 0) (Q 0) (e 0) (Z+π*v.val^2)) *
      ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*v.val^2)):ℝ))| ≤
        ((monicDivisorsK h).card:ℝ)*compactLowCubicRate K (ρ 0) H := by
  let F (w : K[X]) := compactLowActualRow (s 0) (Q 0) (e 0) (Z+π*w^2)
  let g (w : K[X]) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*w^2)):ℝ)
  refine compactLow_short_gate_mean_bound F g (by unfold compactLowCubicRate; positivity) ?_
  intro R hR
  obtain ⟨hS,hRh⟩ := mem_filter.mp hR
  obtain ⟨hR',_⟩ := mem_filter.mp hS
  have hRm := ((mem_monicDivisorsK hh).mp hR').1
  let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
  let Rf := compactLowFreeze C R
  have hRf : Rf.Monic := compactLowFreeze_monic C hRm
  have hRfD : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hRm hRh hGood.2.2
  have h := Part41f.abs_box_mean_le_of_residue hRf (show Rf.natDegree ≤ m by omega)
    (fun W => if R ∣ F W then g W else 0) (compactLowCubicRate K (ρ 0) H) (fun w => by
      have hW (x : degreeLT K (m-Rf.natDegree)) : R ∣ F (w.val+Rf*x.val) ↔ R ∣ F w.val :=
        compactLow_gate_residue (dvd_lcm_right (Part41e.freezeMod C) R) π Z
          (s 0) (Q 0) (e 0) w.val x.val
      simp only [hW]
      by_cases hw : R ∣ F w.val
      · simp only [hw,ite_true]
        have hGood' := goldbachLow_mixed_good_residue hp hπ hZ ha hk hk₀ hH s Q e P ρ
          hs hQm hQsq hπQ hπA heC he₀ he₁ ht hPw hρ hRm hRh hGood hGap hRoom hOther w
        simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hGood'
      · simp only [hw,ite_false,sum_const_zero,zero_div,abs_zero]
        unfold compactLowCubicRate
        positivity)
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using h
end
end SuperPolyChar2.Part64

end Part64LowGatedCubic

-- Adapted for this bundle from SuperPolyChar2.Part64TracePrime. See entry for licenses and changes.
section Part64TracePrime
namespace SuperPolyChar2.Part64
open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem q_two_le : (2:ℝ) ≤ qK K := by
  exact_mod_cast (show 1 < qK K from Fintype.one_lt_card)

set_option maxHeartbeats 4000000 in
private theorem weighted_prime_count_le {d : ℕ} (hd : 0< d) :
    (d:ℝ)*Iq K d ≤ (qK K:ℝ)^d := by
  have h := Part63.GenericPowerTail.mangoldt_phase_prime_powers (K:=K) (fun _ => 1) d
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [mangoldt_monic_total hd] at h
  rw [h]
  change (d:ℝ)*Iq K d ≤ ∑ e∈ d.divisors, (Iq K e:ℝ)*e
  rw [mul_comm]
  exact single_le_sum (f:=fun e => (Iq K e:ℝ)*e) (fun _ _ => by positivity)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)

set_option maxHeartbeats 4000000 in
private theorem proper_le_half {r d : ℕ} (hd : d∈ r.properDivisors) : d ≤ r/2 := by
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨j,rfl⟩ := dv
  have hj : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> simp_all
  have h := Nat.mul_le_mul_left d hj
  omega

set_option maxHeartbeats 4000000 in
theorem trace_proper_power_mass (K : Type*) [Field K] [Fintype K] {r : ℕ}
    (hr : 7≤ r) :
    (∑ d∈ r.properDivisors, (d:ℝ)*Iq K d) ≤ (qK K:ℝ)^r/8 := by
  let q : ℝ := qK K
  have hq : 2 ≤ q := q_two_le (K:=K)
  have hq1 : 1 ≤ q := by linarith
  have hqp (e : ℕ) : 0≤ q^e := pow_nonneg (by linarith only [hq]) _
  have hgeom (m : ℕ) : (∑ d∈ range (m+1), q^d) ≤ 2*q^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left hq (hqp m)]
  have hhset : r.properDivisors ⊆ range (r/2+1) :=
    fun _ hd => mem_range.mpr (Nat.lt_succ_of_le (proper_le_half hd))
  calc
    _ ≤ ∑ d ∈ r.properDivisors, q^d :=
      sum_le_sum (fun _ hd => weighted_prime_count_le (Nat.pos_of_mem_properDivisors hd))
    _ ≤ ∑ d ∈ range (r/2+1), q^d :=
      sum_le_sum_of_subset_of_nonneg hhset (fun d _ _ => hqp d)
    _ ≤ 2*q^(r/2) := hgeom (r/2)
    _ ≤ _ := by
      have h16 : (16:ℝ) ≤ q^(r-r/2) := calc
        16 = (2:ℝ)^4 := by norm_num
        _ ≤ q^4 := pow_le_pow_left₀ (by norm_num) hq _
        _ ≤ _ := pow_le_pow_right₀ hq1 (by omega)
      have hfac := mul_le_mul_of_nonneg_left h16 (hqp (r/2))
      rw [← pow_add, show r/2+(r-r/2)=r by omega] at hfac
      change 2*q^(r/2) ≤ q^r/8
      linarith only [hfac]

set_option maxHeartbeats 4000000 in
def allowedTracePrimes (K : Type*) [Field K] [Fintype K] (r : ℕ) (a : K) :
    Finset K[X] := (monicIrredFinsetK K r).filter fun P => coeffTrace P ≠ a

set_option maxHeartbeats 4000000 in
private theorem trace_avoid_power_split {r : ℕ} (hr : 0< r) (a : K) :
    (∑ F∈(monics K r).filter (fun F => coeffTrace F ≠ a), (mangoldt F : ℝ)) =
      (r:ℝ)*(allowedTracePrimes K r a).card +
      ∑ d∈ r.properDivisors, ∑ P∈ monicIrredFinsetK K d,
        if coeffTrace (P^(r/d)) ≠ a then (d:ℝ) else 0 := by
  let phase : K[X] → ℝ := fun F => if coeffTrace F ≠ a then 1 else 0
  have eqmul (c : ℝ) (F : K[X]) :
      c * phase F = if coeffTrace F ≠ a then c else 0 := by simp [phase, mul_ite]
  have h := Part63.GenericPowerTail.mangoldt_phase_prime_powers phase r
  simp_rw [eqmul] at h
  rw [← sum_filter] at h
  rw [h, ← Nat.insert_self_properDivisors hr.ne', sum_insert Nat.self_notMem_properDivisors]
  simp only [Nat.div_self hr, pow_one]
  congr 1
  rw [allowedTracePrimes, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 4000000 in
theorem trace_prime_lower_strong {r : ℕ} (hr : 7≤ r) (a : K) :
    3*(qK K:ℝ)^r/(8*(r:ℝ)) ≤ (allowedTracePrimes K r a).card := by
  have rp : 0< r := by omega
  have h := trace_avoid_power_split rp a
  rw [mangoldt_avoid_trace rp a] at h
  have hu :
      (∑ d∈ r.properDivisors, ∑ P∈ monicIrredFinsetK K d,
        if coeffTrace (P^(r/d)) ≠ a then (d:ℝ) else 0) ≤ (qK K:ℝ)^r/8 := by
    apply le_trans _ (trace_proper_power_mass K hr)
    apply sum_le_sum
    intro d _
    calc
      _ ≤ ∑ _P∈ monicIrredFinsetK K d, (d:ℝ) := by
        exact sum_le_sum (fun P _ => by split_ifs <;> first | exact le_rfl | positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hq := q_two_le (K:=K)
  have hp : 0 ≤ (qK K:ℝ)^(r-1) := by positivity
  have mid := mul_le_mul_of_nonneg_left hq hp
  rw [← pow_succ, show r-1+1=r by omega] at mid
  apply (div_le_iff₀ (by positivity : 0 < 8*(r:ℝ))).mpr
  linarith only [h, hu, mid]

set_option maxHeartbeats 4000000 in
theorem p5_traceAxis_lower {r : ℕ} (hr : 7≤ r) (Q b : K[X]) :
    (qK K:ℝ)^r/(3*(r:ℝ)) ≤
      (allowedTracePrimes K r (coeffTrace Q+coeffTrace b+1)).card := by
  have rp : (0:ℝ)< r := by exact_mod_cast (show 0< r by omega)
  apply le_trans _ (trace_prime_lower_strong hr _)
  have hp : 0≤(qK K:ℝ)^r := by positivity
  apply (div_le_div_iff₀ (by positivity : 0<3*(r:ℝ)) (by positivity : 0<8*(r:ℝ))).mpr
  nlinarith only [mul_nonneg hp rp.le]

end
end SuperPolyChar2.Part64

end Part64TracePrime

-- Adapted for this bundle from SuperPolyChar2.Part64LowTraceAxes. See entry for licenses and changes.
section Part64LowTraceAxes
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def goldbachLowAxes (r : ℕ) (Q b F : K[X]) : Finset K[X] :=
  (allowedTracePrimes K r (lowForbiddenTrace Q b)).filter (fun π => ¬ π ∣ F)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_trace_prime_stats {π : K[X]} {r : ℕ} {t : K}
    (hp : π ∈ allowedTracePrimes K r t) :
    π.IsMonicOfDegree r ∧ Irreducible π ∧ coeffTrace π ≠ t := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp hp
  exact ⟨⟨hd,hm⟩,hi,ht⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_axes_stats {π Q b F : K[X]} {r : ℕ}
    (hp : π ∈ goldbachLowAxes r Q b F) :
    π.IsMonicOfDegree r ∧ Irreducible π ∧ ¬ π ∣ F ∧ coeffTrace π ≠ lowForbiddenTrace Q b := by
  obtain ⟨h,hn⟩ := mem_filter.mp hp
  obtain ⟨hm,hi,ht⟩ := goldbachLow_trace_prime_stats h
  exact ⟨hm,hi,hn,ht⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_axes_lower {r : ℕ} (hr : 7 ≤ r) {Q b F : K[X]} (hF : F ≠ 0)
    (hsize : 8*F.natDegree ≤ qK K^r) :
    (goldbachLowAxes r Q b F).Nonempty ∧ qK K^r ≤ 4*(r*(goldbachLowAxes r Q b F).card) := by
  let A := allowedTracePrimes K r (lowForbiddenTrace Q b)
  let B := A.filter (fun P => P ∣ F)
  let G := goldbachLowAxes r Q b F
  have hCount := (div_le_iff₀ (show 0 < 8*(r:ℝ) by exact_mod_cast (show 0 < 8*r by omega))).mp
    (trace_prime_lower_strong (K:=K) hr (lowForbiddenTrace Q b))
  change 3*(qK K:ℝ)^r ≤ (A.card:ℝ)*(8*(r:ℝ)) at hCount
  have hAn : 3*qK K^r ≤ 8*(r*A.card) := by
    exact_mod_cast (hCount.trans_eq (by ring : (A.card:ℝ)*(8*(r:ℝ))=8*((r:ℝ)*A.card)))
  have hB : r*B.card ≤ F.natDegree := by
    rw [Nat.mul_comm]
    exact witnessDivisorDegreeBudget A F r hF (fun P hP =>
      let h := goldbachLow_trace_prime_stats hP
      ⟨h.1.monic,h.2.1,h.1.natDegree_eq⟩)
  have hSplit : r*B.card+r*G.card = r*A.card := by
    rw [←Nat.mul_add]
    exact congrArg (r*·) (card_filter_add_card_filter_not (fun P => P ∣ F) (s:=A))
  have hG : qK K^r ≤ 4*(r*G.card) := by omega
  refine ⟨?_,hG⟩
  apply card_pos.mp
  have hq : 0 < qK K^r := pow_pos Fintype.card_pos _
  by_contra! hnot
  change G.card ≤ 0 at hnot
  have hz : G.card=0 := Nat.eq_zero_of_le_zero hnot
  rw [hz,mul_zero,mul_zero] at hG
  omega

end
end SuperPolyChar2.Part64

end Part64LowTraceAxes

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoRate. See entry for licenses and changes.
section Part63S86CaseTwoRate
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite42x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def freqDecayConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  freqConst K * (1000:ℝ)^2 * (2000:ℝ)^(FExp+YExp) *
    (FExp.factorial:ℝ)*(100:ℝ)^FExp * Real.exp (1/10)

set_option maxHeartbeats 4000000 in
private theorem cut_ratio (x t : ℝ) :
    x/((freqCut x t:ℝ)+1) ≤ 1000*(1+|t|) := by
  apply (div_le_iff₀ (by positivity)).mpr
  have H := (div_lt_iff₀ (by positivity : (0:ℝ)<1000*(1+|t|))).mp (freqCut_next x t)
  linarith only [H]

set_option maxHeartbeats 4000000 in
theorem heavy_frequency_decay {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0< n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree< n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    (δ*(n:ℝ)^2) *
      ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        (∏ P∈ irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree) *
          (∏ P∈ irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0) /
        (qK K:ℝ)^n) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        (1+|ξ|)^(FExp+1)*(1+|t|)^(YExp+1) := by
  let u := ((freqCut (δ*n) ξ : ℕ):ℝ)+1
  let v := ((freqCut n t : ℕ):ℝ)+1
  let P := 1+|ξ|
  let Q := 1+|t|
  let σ := movingSingular h
  let C := freqConst K
  let R := Real.exp (-(1:ℝ)/(25*δ))
  let S := Real.exp (1/10:ℝ)
  have nh : 0 < (n:ℝ) := by exact_mod_cast hn
  have pu : 0< u := by dsimp [u]; positivity
  have pv : 0< v := by dsimp [v]; positivity
  have pP : 0< P := by dsimp [P]; positivity
  have pQ : 0< Q := by dsimp [Q]; positivity
  have σ0 : 0≤σ := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have C0 : 0≤ C := by unfold C freqConst Part52JointBinBound.rate; positivity
  have R0 : 0≤ R := by dsimp [R]; positivity
  have S0 : 0≤ S := by dsimp [S]; positivity
  have hF : δ*n/u≤1000*P := cut_ratio (δ*n) ξ
  have hY : (n:ℝ)/v≤1000*Q := cut_ratio n t
  have n1 : (1:ℝ)≤ n := by exact_mod_cast hn
  have cutF : ((n:ℝ)+1)/u≤(2000/δ)*P := by
    have D := mul_le_mul_of_nonneg_left hF (show 0≤2/δ by positivity)
    have e1 : (2/δ)*(δ*n/u) = 2*n/u := by field_simp
    have e2 : (2/δ)*(1000*P) = (2000/δ)*P := by ring
    rw [e1,e2] at D
    exact (div_le_div_of_nonneg_right (by linarith only [n1]) pu.le).trans D
  have cutY : ((n:ℝ)+1)/v≤2000*Q := by
    have H := mul_le_mul_of_nonneg_left hY (show (0:ℝ)≤2 by norm_num)
    have e : 2*((n:ℝ)/v)=2*n/v := by ring
    rw [e] at H
    exact (div_le_div_of_nonneg_right (by linarith only [n1]) pv.le).trans
      (H.trans_eq (by ring))
  have h := actual_heavy_frequency hn hd hd1 hh h0 hadm ξ t
  have h' := mul_le_mul_of_nonneg_left h (show 0≤δ*(n:ℝ)^2 by positivity)
  apply h'.trans
  change δ*(n:ℝ)^2*((R*S)*(C*σ/(u*v)*(((n:ℝ)+1)/u)^FExp*(((n:ℝ)+1)/v)^YExp)) ≤ _
  have scalar :
      (δ*n/u)*((n:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp ≤
        (1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp) :=
    mul_le_mul (mul_le_mul (mul_le_mul hF hY (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutF _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutY _) (by positivity) (by positivity)
  have Abs := heavy_rankin_absorb FExp (x:=δ⁻¹) (by positivity)
  have ER : Real.exp (-δ⁻¹/25) = R := by unfold R; congr 1; ring
  have ES : Real.exp (-3*δ⁻¹/100) = Real.exp (-(3:ℝ)/(100*δ)) := by congr 1; ring
  rw [ER,ES] at Abs
  calc
    _ = (C*σ*R*S)*((δ*n/u)*((n:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp) := by
      field_simp
    _ ≤ (C*σ*R*S)*((1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp)) :=
      mul_le_mul_of_nonneg_left scalar (by positivity)
    _ = (C*σ*S*(1000:ℝ)^2*(2000:ℝ)^(FExp+YExp)*P^(FExp+1)*Q^(YExp+1))*(δ⁻¹^FExp*R) := by
      rw [mul_pow,mul_pow,div_eq_mul_inv,mul_pow,pow_add (2000:ℝ),pow_succ P,pow_succ Q]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left Abs (by positivity)).trans_eq
      unfold freqDecayConst C S σ P Q
      ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoRate

-- Adapted for this bundle from SuperPolyChar2.Part64PowerTail. See entry for licenses and changes.
section Part64PowerTail
namespace SuperPolyChar2.Part64

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part63.MovingPrimePower Part53AdditiveVaughanArithmetic
open scoped Classical Topology

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem weighted_power_row {r : ℕ} (hr : 0 < r) {C : ℝ} (hC : 0 < C)
    (w : K[X] → ℝ) (hw : ∀ F, |w F| ≤ C) :
    |(∑ F ∈ monics K r, Lambda F * w F) -
      ∑ F ∈ monics K r, primeMass r F * w F| ≤
      C * ((r : ℝ) * (Real.sqrt (qK K)) ^ r) := by
  let phase : K[X] → ℝ := fun F => w F / C
  have hp (F : K[X]) : |phase F| ≤ 1 := by
    dsimp only [phase]
    rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact hw F
  have h := Part63.GenericPowerTail.additive_proper_prime_power_error phase hp hr
  have e₁ : C * (∑ F ∈ monics K r, (mangoldt F : ℝ) * phase F) =
      ∑ F ∈ monics K r, Lambda F * w F := by
    rw [mul_sum]
    apply sum_congr rfl
    intro F _
    simp only [phase, Lambda]
    field_simp
  have e₂ : C * ((r : ℝ) * ∑ P ∈ monicIrredFinsetK K r, phase P) =
      ∑ F ∈ monics K r, primeMass r F * w F := by
    have e : (monics K r).filter Irreducible = monicIrredFinsetK K r := rfl
    rw [← e, sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro F _
    by_cases hi : Irreducible F
    · simp only [primeMass, ite_eq_left hi, phase]
      field_simp
    · simp [primeMass, hi]
  rw [← e₁, ← e₂, ← mul_sub, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left h hC.le

set_option maxHeartbeats 4000000 in
def mixedMangoldt (n : ℕ) (H : K[X]) : ℝ :=
  ∑ Q ∈ monics K (n - 1), if IsCoprime H Q then Lambda Q * Lambda (Q + H) else 0

set_option maxHeartbeats 4000000 in
theorem forward_gap {n : ℕ} (hn : 1 < n) {H : K[X]} (ha : Part64.Admissible n H) :
    |mixedMangoldt n H -
      ∑ Q ∈ monics K (n-1), if IsCoprime H Q then
        primeMass (n-1) Q * Lambda (Q+H) else 0| ≤
      (n:ℝ) * (((n-1:ℕ):ℝ) * (Real.sqrt (qK K)) ^ (n-1)) := by
  let w : K[X] → ℝ := fun Q =>
    if Q ∈ monics K (n-1) ∧ IsCoprime H Q then Lambda (Q+H) else 0
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw (Q : K[X]) : |w Q| ≤ n := by
    unfold w
    split
    · rename_i h
      exact Lambda_bound (by omega) (short_add_mem (by omega) ha.1 ha.2.1 h.1)
    · simp [hnp.le]
  have eq (A : K[X] → ℝ) :
      (∑ Q ∈ monics K (n-1), A Q * w Q) =
        ∑ Q ∈ monics K (n-1), if IsCoprime H Q then A Q * Lambda (Q+H) else 0 := by
    apply sum_congr rfl
    intro Q hQ
    by_cases hJ : IsCoprime H Q <;> simp [w, hJ, hQ]
  have h := weighted_power_row (r := n-1) (by omega) hnp w hw
  rw [eq, eq] at h
  exact h

end
end SuperPolyChar2.Part64

end Part64PowerTail

-- Adapted for this bundle from SuperPolyChar2.Part64PowerTailEnd. See entry for licenses and changes.
section Part64PowerTailEnd
namespace SuperPolyChar2.Part64

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part63.MovingPrimePower
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem reflect_filter_sum {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n) (f : K[X] → ℝ) :
    (∑ Q ∈ monics K (n-1), f (Q+H)) =
      ∑ G ∈ (monics K n).filter (fun G => G+H ∈ monics K (n-1)), f G := by
  have inv (Q : K[X]) : Q+H+H = Q := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine sum_bij' (fun Q _ => Q+H) (fun G _ => G+H) ?_ ?_
    (fun Q _ => inv Q) (fun G _ => inv G) (fun _ _ => rfl)
  · intro Q hQ
    exact Finset.mem_filter.mpr ⟨short_add_mem hn hm hd hQ, by rwa [inv]⟩
  · intro G hG
    exact (Finset.mem_filter.mp hG).2

set_option maxHeartbeats 4000000 in
theorem reverse_gap {n : ℕ} (hn : 1 < n) {H : K[X]} (ha : Admissible n H) :
    |(∑ Q ∈ monics K (n-1), if IsCoprime H Q then
      primeMass (n-1) Q * Lambda (Q+H) else 0) -
      ∑ Q ∈ monics K (n-1), if IsCoprime H Q then
        primeMass (n-1) Q * primeMass n (Q+H) else 0| ≤
      (((n-1:ℕ):ℝ) * (n:ℝ)) * (Real.sqrt (qK K)) ^ n := by
  let w : K[X] → ℝ := fun G =>
    if G + H ∈ monics K (n-1) ∧ IsCoprime H (G+H) then primeMass (n-1) (G+H) else 0
  have hnp : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hw (G : K[X]) : |w G| ≤ ((n-1:ℕ):ℝ) := by
    unfold w primeMass
    split
    · split <;> simp
    · simp
  have inv (P : K[X]) : P+H+H=P := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have eq (A : K[X] → ℝ) :
      (∑ G ∈ monics K n, A G * w G) =
        ∑ Q ∈ monics K (n-1), if IsCoprime H Q then primeMass (n-1) Q * A (Q+H) else 0 := by
    let f : K[X] → ℝ := fun G => if IsCoprime H (G+H) then primeMass (n-1) (G+H) * A G else 0
    calc
      _ = ∑ G ∈ (monics K n).filter (fun G => G+H ∈ monics K (n-1)), f G := by
        rw [sum_filter]
        apply sum_congr rfl
        intro G _
        by_cases hm : G+H ∈ monics K (n-1) <;>
          by_cases hj : IsCoprime H (G+H) <;> simp [w, f, hm, hj, mul_comm]
      _ = ∑ Q ∈ monics K (n-1), f (Q+H) := (reflect_filter_sum (by omega) ha.1 ha.2.1 f).symm
      _ = _ := by
        apply sum_congr rfl
        intro Q _
        simp only [f, inv]
  have h := weighted_power_row (r := n) (by omega) hnp w hw
  rw [eq, eq, ← mul_assoc] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem mixed_power_error {n : ℕ} (hn : 1 < n) {H : K[X]} (ha : Admissible n H) :
    |mixedMangoldt n H - (n : ℝ) * ((n-1:ℕ):ℝ) * Part64.count n H| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  have F := forward_gap hn ha
  have R := reverse_gap hn ha
  rw [primeMass_sum_eq_count (by omega) ha.1 ha.2.1] at R
  have scale1 : (1:ℝ) ≤ Real.sqrt (qK K) := Real.one_le_sqrt.mpr
    (by linarith [qK_cast_ge_two (K:=K)])
  have hd : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 1)
  have hp := pow_le_pow_right₀ scale1 (Nat.sub_le n 1)
  apply (abs_sub_le _ _ _).trans ((add_le_add F R).trans ?_)
  rw [pow_two, two_mul]
  simp only [mul_assoc]
  gcongr

end
end SuperPolyChar2.Part64

end Part64PowerTailEnd

