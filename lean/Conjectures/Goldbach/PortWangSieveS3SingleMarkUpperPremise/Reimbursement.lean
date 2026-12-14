import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Parameters
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Correction
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.LinearSieve

section

/- The WangSieve seed pair of the previous lower-bound problem with an
extra restriction on the presieving exponent. Uses the Brun construction
in UpperBrun of FouvryIwaniec1983GoldbachUpperBound34over9 (logtrusoul
and Goldbach-Proofs contributors, Apache-2.0). -/
noncomputable section
namespace WangSieve
open Filter Finset Dyadic2k.RI
open private FIGold.upper_brun_weights from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

theorem small_seed_pair {e u : ℝ} (he : 0 < e) (hu : 0 < u) :
    ∃ η : ℝ, 0 < η ∧ η < 1/100000 ∧ η < u ∧
      ∀ᶠ N : ℕ in atTop, ∃ aL aU, SeedPair η e N aL aU := by
  obtain ⟨M,hM,hsmall⟩ := FIGold.upper_brun_weights e he
  let η := min ((1/200000) / (M:ℝ)) (u/2)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/100000 :=
    (min_le_left _ _).trans_lt ((div_le_self (by norm_num : (0:ℝ) ≤ 1/200000) hm').trans_lt (by norm_num))
  have hηu : η < u := (min_le_right _ _).trans_lt (half_lt_self hu)
  refine ⟨η,hη,hη',hηu,?_⟩
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hz hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbudget : ⌊(N:ℝ)^η⌋₊ ^ M ≤ smallLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ ((N:ℝ)^η)^M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ ≤ (N:ℝ)^(1/200000:ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        exact Real.rpow_le_rpow_of_exponent_le h1 ((le_div_iff₀ hm).mp (min_le_left _ _))
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hp : primeSet η N ⊆ oddPrimesUpTo ⌊(N:ℝ)^η⌋₊ := filter_subset _ _
  obtain ⟨aL,aU,hs,hb,hpr,hpt,hL,hU,hV,hLU⟩ := hsmall _ _ hz hbudget _ hp
  refine ⟨aL,aU,⟨fun n hn => (hs n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hs n hn).2,fun n => (hb n).2,?_⟩,hpt,hL,hU,hV,hLU⟩
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).1)
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).2)

end WangSieve

end
end

section

/-! The auxiliary upper sieve may use a different cube cutoff in each
row. The parity estimate improves the saved density below
the old continuation threshold. -/
noncomputable section
namespace WangS3.Tariff
open Finset Filter WangSieve Dyadic2k.RI
open scoped Topology

def gross (t : Tariff) := 4/(3*t.s) + 1/10^7
def credit (t : Tariff) := (399/100)/(3*t.c)
def cost (t : Tariff) (e : ℝ) :=
  (densityLimit t.s + e) * (Real.exp e * (upperThree + e))

variable {t : Tariff} {η e : ℝ} {N : ℕ}
  {aL seed : ArithmeticFunction ℝ}

theorem s_pos (h : t.Valid) : 0 < t.s := by linarith only [h.1]
theorem c_pos (h : t.Valid) : 0 < t.c := (s_pos h).trans_le h.2.1

theorem charge_eq (t : Tariff) : t.charge = t.gross - t.credit := by
  unfold charge gross credit
  ring

theorem charge_nonneg (h : t.Valid) : 0 ≤ t.charge := by
  have hs := s_pos h
  have hc := c_pos h
  have hr : t.credit ≤ 4/(3*t.s) := by
    rw [credit,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h.2.1,hs]
  rw [charge_eq,gross]
  linarith only [hr]

theorem credit_lt (h : t.Valid) : t.credit < Parity.K * densityLimit t.c := by
  have hc := c_pos h
  rw [credit,densityLimit,Parity.K,Parity.κ]
  field_simp
  norm_num

theorem cost_zero (h : t.Valid) : t.cost 0 < t.gross := by
  have hs := s_pos h
  have he := Real.exp_pos Real.eulerMascheroniConstant
  have hh : t.cost 0 = 4/(3*t.s) := by
    rw [cost,densityLimit,upperThree,Real.exp_neg,Real.exp_zero]
    field_simp
    ring
  rw [hh,gross]
  exact lt_add_of_pos_right _ (by norm_num)

theorem eventually_cost (h : t.Valid) : ∀ᶠ e in 𝓝 (0:ℝ), t.cost e ≤ t.gross := by
  have hc : Continuous t.cost := by unfold cost; fun_prop
  exact (hc.continuousAt.eventually (gt_mem_nhds (cost_zero h))).mono fun _ h => h.le

structure Controlled (t : Tariff) (η e : ℝ) (N : ℕ) : Prop where
  save : t.credit ≤ Parity.K * densityRatio t.c N
  density : densityRatio t.s N ≤ densityLimit t.s + e
  paid : t.cost e ≤ t.gross
  upper : oddTotientMass ⌊(N:ℝ)^t.d⌋₊ (aux t η N) ≤
      rosserDensityProduct (band η t.s N) * (upperThree + e)

theorem controlled (h : t.Valid) (he : 0 < e) (hp : t.cost e ≤ t.gross) (η : ℝ) :
    ∀ᶠ N : ℕ in atTop, t.Controlled η e N := by
  have hs := s_pos h
  have hc := c_pos h
  have hc1 : t.c ≤ 1 := by linarith only [h.2.2.1]
  have hs1 := h.2.1.trans hc1
  have hlim := ((densityRatio_tendsto hc hc1).const_mul Parity.K).eventually_const_le (credit_lt h)
  filter_upwards [hlim,densityRatio_bounds hs hs1 he,
      band_upper_mass hs (by linarith only [h.2.2.2.1] : t.s*3 < t.d) he]
    with N hsave hd hu
  exact ⟨hsave,hd.2,hp,hu η⟩

theorem all_controlled {ι : Type} [Fintype ι] {T : ι → Tariff}
    (ht : ∀ l, (T l).Valid) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ,
      ∀ᶠ N : ℕ in atTop, ∀ l, (T l).Controlled η e N := by
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp
    (eventually_all.mpr fun l => eventually_cost (ht l))
  refine ⟨r/2,half_pos hr,?_⟩
  intro e he he' η
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hr,he']
  exact eventually_all.mpr fun l => controlled (ht l) he (hc hdist l) η

theorem credit_base (h : t.Valid) (hc : t.Controlled η e N) (hN : 1 < N)
    (hη : η < 1/100000) (hs : SeedPair η e N aL seed) :
    t.credit * base N ≤ (N:ℝ) * (oddTotientMass (smallLevel N) seed *
      (Parity.K * rosserDensityProduct (band η t.c N))) := by
  refine (mul_le_mul_of_nonneg_right hc.save (base_pos universal_half hN).le).trans ?_
  rw [mul_assoc,densityRatio_eq hN,← density_split hN.le ((hη.le.trans h.1).trans h.2.1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs.massV (density_band_nonneg _ _ _)) (Nat.cast_nonneg N))
    Parity.K_pos.le).trans_eq ?_
  ring

theorem gross_base (h : t.Valid) (hc : t.Controlled η e N) (hN : 1 < N)
    (he : 0 < e) (hη : η < 1/100000) (hs : SeedPair η e N aL seed) :
    (N:ℝ) * (oddTotientMass (smallLevel N) seed *
      oddTotientMass ⌊(N:ℝ)^t.d⌋₊ (aux t η N)) ≤ t.gross * base N := by
  have hbase := (base_pos universal_half hN).le
  have h3 := (add_pos upperThree_pos he).le
  have h₁ := (mul_le_mul_of_nonneg_left hc.upper ((density_nonneg η N).trans hs.massV)).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg (density_band_nonneg _ _ _) h3))
  have hmass : oddTotientMass (smallLevel N) seed *
      oddTotientMass ⌊(N:ℝ)^t.d⌋₊ (aux t η N) ≤
      rosserDensityProduct (primeSet t.s N) * (Real.exp e * (upperThree + e)) := by
    rw [← density_split hN.le (hη.le.trans h.1)]
    exact h₁.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ),← densityRatio_eq hN,mul_right_comm (densityRatio _ _)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc.density
    (mul_nonneg (Real.exp_pos e).le h3)).trans hc.paid) hbase

end WangS3.Tariff
end

end

section

/- Each live even initial segment contributes an upper sieve on its possible
smaller primes. The exact residual level is bounded by the cube of
the continuation cutoff. -/
noncomputable section
namespace WangS3.Recovery
open Finset Filter WangSieve Dyadic2k.RI WangS4 Parity
open scoped Classical Topology

variable {Q L S U X : Finset ℕ} {p q D : ℕ} {Y : ℝ}
    {B : Fin 4 → Finset ℕ → Prop} {A : Finset (Finset ℕ)}

def Earlier (Q L : Finset ℕ) := ∀ p ∈ L, ∀ q ∈ Q, q ∉ L → p < q

theorem band_order (η c : ℝ) (N : ℕ) : Earlier (largeQ η N) (band η c N) := by
  intro p hp q hq hn
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := band_mem.mp hq
  refine Nat.cast_lt (α:=ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans_lt ?_)
  exact lt_of_not_ge fun h => hn (band_mem.mpr ⟨h₁,h₂,h₃,h₄,h⟩)

def continuation (D : ℕ) (S U : Finset ℕ) := upperRosserSetWeight D (S ∪ U)

theorem Reserve.strict (h : Reserve Q L D B A) (ht : Earlier Q L)
    (hs : S ∈ A) (hp : p ∈ L) (hq : q ∈ S) : p < q :=
  ht p hp q (h.sub _ hs hq) (disjoint_left.mp (h.omitSmall S hs) hq)

theorem Reserve.stock (h : Reserve Q L D B A) (ht : Earlier Q L)
    (hP : ∀ p ∈ Q, p.Prime) (hD : ∀ p ∈ Q, p < D)
    (hs : S ∈ A) (hY : (D:ℝ) ≤ ((S.prod id:ℕ):ℝ) * Y) :
    Stock L Y (continuation D S) := by
  have hs' := h.sub S hs
  have hhd := upper_mask_data (B:=fun _ _ => False) hP hD (fun _ _ hf => hf.elim)
  have hu : continuation D S ∅ = 1 := by simpa [continuation] using h.live _ hs
  refine ⟨?_,hu,?_,?_⟩
  · intro T hT
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp [hu]
    let p := T.min' hne
    have hp : p ∈ T := T.min'_mem hne
    rw [← insert_erase hp,sum_powerset_insert (notMem_erase p T),← sum_add_distrib]
    apply sum_nonneg
    intro U hU
    have hU' := mem_powerset.mp hU
    have hmin : ∀ q ∈ S ∪ U, p < q := by
      intro q hq
      rcases mem_union.mp hq with hm|hm
      · exact h.strict ht hs (hT hp) hm
      obtain ⟨hqp,hqT⟩ := mem_erase.mp (hU' hm)
      exact lt_of_le_of_ne (T.min'_le _ hqT) hqp.symm
    have hUQ := hU'.trans ((erase_subset p T).trans (hT.trans h.low))
    have ha := hhd.pair p (h.low (hT hp)) _ (union_subset hs' hUQ) hmin
    rw [continuation,continuation,union_insert]
    linarith only [ha]
  · intro T _
    unfold continuation upperRosserSetWeight
    split_ifs <;> norm_num
  · intro T hT hn
    have hd : (S ∪ T).prod id < D := by
      unfold continuation upperRosserSetWeight at hn
      split at hn
      · next hh => exact hh.1
      exact False.elim (hn rfl)
    rw [prod_union ((h.omitSmall S hs).mono_right hT)] at hd
    have hpos : 0 < ((S.prod id:ℕ):ℝ) := by
      exact_mod_cast primeSet_prod_pos (fun _ hp => hP _ (hs' hp))
    apply le_of_mul_le_mul_left _ hpos
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr hd.le).trans hY

theorem Reserve.cover_of_union (h : Reserve Q L D (fee A) A) (ht : Earlier Q L)
    (hs : S ∈ A) (hu : U ⊆ L) :
    Covered (fee A) (S ∪ U) := by
  obtain ⟨p,hp,i,hi⟩ := h.covered hs
  refine ⟨p,mem_union_left _ hp,i,?_⟩
  have he : (S ∪ U).filter (fun z => p ≤ z) = S.filter (fun z => p ≤ z) := by
    ext q
    rw [mem_filter,mem_union,mem_filter]
    exact ⟨fun hh => ⟨hh.1.resolve_right (fun hu' =>
      (h.strict ht hs (hu hu') hp).not_ge hh.2),hh.2⟩,fun hh => ⟨Or.inl hh.1,hh.2⟩⟩
  rwa [he]

theorem Reserve.image (h : Reserve Q L D (fee A) A) (ht : Earlier Q L)
    (hx : X ⊆ Q) (hd : diff (fee A) D X ≠ 0) :
    X ∈ (A ×ˢ L.powerset).image (fun a => a.1 ∪ a.2) := by
  have hc : Covered (fee A) X := by
    by_contra hh
    exact hd (by simp [diff,mask,hh])
  obtain ⟨p,hp,_,ha⟩ := hc
  let S := X.filter (fun z => p ≤ z)
  have hs : S ∈ A := ha
  have hsX : S ⊆ X := filter_subset ..
  have hlo (q) (hq : q ∈ X \ S) : q < p :=
    lt_of_not_ge fun hr => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hr⟩)
  have hsub : X \ S ⊆ L := by
    intro u hu
    by_contra hnu
    let T := X \ S
    have hn : T.Nonempty := ⟨u,hu⟩
    let q := T.max' hn
    have hq : q ∈ T := T.max'_mem hn
    have hqX := (mem_sdiff.mp hq).1
    have hqS := (mem_sdiff.mp hq).2
    have hnl : q ∉ L := fun hm =>
      (ht q hm u (hx (mem_sdiff.mp hu).1) hnu).not_ge (T.le_max' _ hu)
    have he : X.filter (fun z => q ≤ z) = insert q S := by
      ext z
      rw [mem_filter,mem_insert]
      constructor
      · rintro ⟨hz,hqz⟩
        exact or_iff_not_imp_right.mpr fun hn =>
          le_antisymm (T.le_max' z (mem_sdiff.mpr ⟨hz,hn⟩)) hqz
      · rintro (rfl|hm)
        · exact ⟨hqX,le_rfl⟩
        exact ⟨hsX hm,(hlo _ hq).le.trans (mem_filter.mp hm).2⟩
    have hr : UpperRosserAdmissibleSet D X := by
      by_contra hh
      exact hd (by simp [diff,mask,upperRosserSetWeight,hh])
    have hodd : ¬Even (X.filter (fun z => q ≤ z)).card := by
      rw [he,card_insert_of_notMem hqS]
      exact Nat.not_even_iff_odd.mpr (h.size _ hs).add_one
    have hh := hr q hqX hodd
    rw [he,prod_insert hqS,id,show q*S.prod id*q^2=S.prod id*q^3 by ring] at hh
    exact hh.not_ge (h.stop S hs q (hx hqX) hnl)
  exact mem_image.mpr ⟨(S,X \ S),mem_product.mpr ⟨hs,mem_powerset.mpr hsub⟩,
    union_sdiff_of_subset hsX⟩

theorem Reserve.recover (h : Reserve Q L D (fee A) A)
    (hs : S ∈ A) (hu : U ⊆ L) : ((S ∪ U) \ L, (S ∪ U) ∩ L) = (S,U) := by
  have hd := disjoint_left.mp (h.omitSmall S hs)
  apply Prod.ext
  · change (S ∪ U) \ L = S
    ext p
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
      exact (mem_union.mp hm).resolve_right (fun hh => hn (hu hh))
    intro hp
    exact Finset.mem_sdiff.mpr ⟨mem_union_left U hp,hd hp⟩
  · change (S ∪ U) ∩ L = U
    ext p
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hm => hd hm h.2),fun h => ⟨Or.inr h,hu h⟩⟩

theorem Reserve.exact (h : Reserve Q L D (fee A) A) (ht : Earlier Q L) :
    avg Q phiWeight (diff (fee A) D) =
      ∑ S ∈ A, avg L phiWeight (continuation D S) * ∏ p ∈ S, phiWeight p := by
  let T := A ×ˢ L.powerset
  let z : Finset ℕ × Finset ℕ → Finset ℕ := fun a => a.1 ∪ a.2
  have hi : Set.InjOn z (↑T) := by
    rintro ⟨s,u⟩ hsu ⟨t,v⟩ htv he
    have hh := congrArg (fun X : Finset ℕ => (X \ L, X ∩ L)) he
    exact (h.recover (mem_product.mp hsu).1
      (mem_powerset.mp (mem_product.mp hsu).2)).symm.trans
      (hh.trans (h.recover (mem_product.mp htv).1 (mem_powerset.mp (mem_product.mp htv).2)))
  have hsub : T.image z ⊆ Q.powerset := by
    intro X hx
    obtain ⟨⟨s,u⟩,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact mem_powerset.mpr (union_subset (h.sub _ ha) ((mem_powerset.mp hb).trans h.low))
  unfold avg
  rw [← sum_subset hsub (by
    intro X hx hn
    have he : diff (fee A) D X = 0 := Classical.byContradiction fun hd =>
      hn (h.image ht (mem_powerset.mp hx) hd)
    rw [he,zero_mul]),sum_image hi]
  unfold T
  rw [sum_product]
  apply sum_congr rfl
  intro S hs
  rw [sum_mul]
  apply sum_congr rfl
  intro U hu
  have hc := h.cover_of_union ht hs (mem_powerset.mp hu)
  change diff (fee A) D (S ∪ U) * (∏ p ∈ S ∪ U, phiWeight p) = _
  rw [diff,mask,ite_eq_left hc,prod_union ((h.omitSmall S hs).mono_right (mem_powerset.mp hu)),
    continuation]
  ring

end WangS3.Recovery
end

end

section

/- Multiply each continuation estimate by the harmonic weight of
its initial segment and sum. Remaining unassigned losses are nonnegative by
the original pairing inequality. -/
noncomputable section
namespace WangS3.Recovery
open Finset Filter WangSieve Dyadic2k.RI WangS4 Parity
open scoped Classical

variable {Q : Finset ℕ} {D : ℕ} {ι : Type} [Fintype ι]
    {B : Fin 4 → Finset ℕ → Prop} {Y : ι → ℝ}
    {A : ι → Finset (Finset ℕ)} {C : ι → Finset ℕ}

theorem Many.sharpAverage (h : Many Q D B A C) (hp : ∀ p ∈ Q, p.Prime)
    (hd : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Even s.card)
    (hg : ∀ p ∈ Q, 0 ≤ phiWeight p ∧ phiWeight p ≤ 1)
    (ht : ∀ i, Earlier Q (C i))
    (hy : ∀ i S, S ∈ A i → (D:ℝ) ≤ ((S.prod id:ℕ):ℝ) * Y i)
    (hl : ∀ i f, Stock (C i) (Y i) f →
      K * rosserDensityProduct (C i) ≤ avg (C i) phiWeight f) :
    (∑ i, (K * rosserDensityProduct (C i)) * (∑ S ∈ A i, ∏ p ∈ S, phiWeight p)) ≤
        avg Q phiWeight (diff B D) := by
  have hf (i : ι) : (K * rosserDensityProduct (C i)) *
      (∑ S ∈ A i, ∏ p ∈ S, phiWeight p) ≤ avg Q phiWeight (diff (fee (A i)) D) := by
    have hr := h.row i
    rw [hr.exact (ht i),mul_sum]
    refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_right
      (hl i _ (hr.stock (ht i) hp hd hs (hy i _ hs))) ?_
    exact prod_nonneg fun _ hm => (hg _ (hr.sub _ hs hm)).1
  refine (sum_le_sum (fun i _ => hf i)).trans ?_
  have hh := weight_nonneg Q phiWeight hg (residual B D A)
    (fun _ hs => h.nonnegative (upper_mask_data hp hd hb) hs)
  simp only [residual,sub_mul,sum_sub_distrib,sum_mul,sub_nonneg] at hh
  unfold avg
  rw [sum_comm]
  exact hh

theorem Many.sharpMass (h : Many Q D B A C) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    (hD : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Even s.card)
    (ht : ∀ i, Earlier Q (C i))
    (hy : ∀ i S, S ∈ A i → (D:ℝ) ≤ ((S.prod id:ℕ):ℝ) * Y i)
    (hl : ∀ i f, Stock (C i) (Y i) f →
      K * rosserDensityProduct (C i) ≤ avg (C i) phiWeight f) :
    oddTotientMass D (goodUpper B Q D) +
      (∑ i, (K * rosserDensityProduct (C i)) * (∑ S ∈ A i, ∏ p ∈ S, phiWeight p)) ≤
        oddTotientMass D (rosserArithmeticWeight Q D true) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D true n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ (fun n hn => hs n (goodUpper_ne_zero hn)), oddMass_on_sets hp _ hs, add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  refine (h.sharpAverage hp hD hb hg ht hy hl).trans_eq (sum_congr rfl ?_)
  intro s hs'
  have hw := mem_powerset.mp hs'
  rw [diff,← negative_on_prod hp hw,upper_on_prod hp hw]
  ring

end WangS3.Recovery
end

end

section

/-! Compare the deleted mass and the repaired mass on exactly the same
sets before replacing the disjoint assigned sets by the original cover. -/
noncomputable section
namespace WangS3
open Finset WangSieve Dyadic2k.RI
open WangS4 (upperWeight)

variable {ι : Type} {T : ι → Tariff} {B : BadFamily} {l : ι}
  {η e c : ℝ} {k N j : ℕ} {aL seed : ArithmeticFunction ℝ}

theorem grant_portion (ht : (T l).Valid) (hg : (T l).Controlled η e N)
    (hN : 1 < N) (hη : η < 1/100000) (hs : SeedPair η e N aL seed) :
    (T l).credit * portion T B η k N j l * base N ≤
      (N:ℝ) * (markMass j N * (oddTotientMass (smallLevel N) seed *
        ((Parity.K * rosserDensityProduct (band η (T l).c N)) *
          ∑ S ∈ pieces T B η k N j l, ∏ p ∈ S, phiWeight p))) := by
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (Tariff.credit_base ht hg hN hη hs)
    (portion_nonneg _ _ _ _ _ _ _)).trans_eq ?_
  unfold portion
  ring

theorem paid_portion (ht : (T l).Valid) (hg : (T l).Controlled η e N)
    (hv : (T l).Fits η k N) (hj : j < nGrid) (hN : 1 < N) (hu : N ≤ 2^k)
    (he : 0 < e) (hη : η < 1/100000) (hs : SeedPair η e N aL seed) :
    (N:ℝ) * oddTotientMass (totalLevel k) (restored T B l η k N seed j) ≤
      (T l).credit * portion T B η k N j l * base N +
        (T l).charge * portion T B η k N j l * base N := by
  have heta : η ≤ 9/100 := by linarith only [hη]
  rw [restored_mass_eq ht hv hj hs.upper heta hN hu,Tariff.charge_eq]
  rw [mul_left_comm (N:ℝ) (portion _ _ _ _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (Tariff.gross_base ht hg hN he hη hs)
    (portion_nonneg _ _ _ _ _ _ _)).trans_eq ?_
  ring

def Certified (t : Tariff) (η : ℝ) (N : ℕ) : Prop :=
  ∀ f : Finset ℕ → ℝ, Parity.Stock (band η t.c N) ((N:ℝ)^(3*t.c)) f →
    Parity.K * rosserDensityProduct (band η t.c N) ≤
      Recovery.avg (band η t.c N) phiWeight f

variable [Fintype ι]

theorem net_mass (hu : N ≤ 2^k) (hN : 1 < N) (hη : η < 1/100000)
    (hj : j < nGrid) (hev : EvenCells B k) (hne : NonemptyCells B k) (hr : Ready η N)
    (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N)
    (hts : ∀ l, (T l).Sharp η k N) (hl : ∀ l, Certified (T l) η N)
    (hg : ∀ l, (T l).Controlled η e N) (hs : SeedPair η e N aL seed) :
    (N:ℝ) * oddTotientMass (totalLevel k) (selected B η k N seed j) +
      (∑ l, (T l).credit * portion T B η k N j l * base N) ≤
      (N:ℝ) * oddTotientMass (totalLevel k) (upperWeight η (a j) (b j) (d j) N seed) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  have hxy : 0 ≤ b j := by linarith only [ha,hb]
  have hd : 0 ≤ d j := by linarith only [(d_bounds hj).1]
  have heta : η ≤ 9/100 := by linarith only [hη]
  have hm := (many hN.le hj hev hne ht hv).sharpMass
    (Y:=fun l => (N:ℝ)^(3*(T l).c)) (fun _ hp => band_info hp)
    (hr j hj).2 (hev j hj) (fun l => Recovery.band_order η (T l).c N)
    (fun l S hS => hts l j hj S (mem_pieces.mp hS).1 (original (mem_pieces.mp hS).2)) hl
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm ((density_nonneg η N).trans hs.massV))
    (WangS4.Ordinary.mark_sum_nonneg N (a j) (b j))) (Nat.cast_nonneg (α:=ℝ) N)
  rw [selected,selectedWeight,marked_mass hs.upper heta hN hu ha hxy hd
    (bd j).le pruned_support pruned_prime,
    mass_identity hs.upper heta hN hu ha hxy hd (bd j).le]
  rw [mul_add,mul_add,mul_add,mul_sum,mul_sum,mul_sum] at h
  refine le_trans (add_le_add le_rfl (sum_le_sum (fun l _ =>
    grant_portion (B:=B) (k:=k) (j:=j) (ht l) (hg l) hN hη hs))) ?_
  exact h

theorem cell_mass (hu : N ≤ 2^k) (hN : 1 < N) (he : 0 < e) (hη : η < 1/100000)
    (hj : j < nGrid) (hev : EvenCells B k) (hne : NonemptyCells B k) (hr : Ready η N)
    (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N)
    (hts : ∀ l, (T l).Sharp η k N) (hl : ∀ l, Certified (T l) η N)
    (hg : ∀ l, (T l).Controlled η e N) (hs : SeedPair η e N aL seed) :
    (N:ℝ) * oddTotientMass (totalLevel k) (selected B η k N seed j) +
      (∑ l, (N:ℝ) * oddTotientMass (totalLevel k) (restored T B l η k N seed j)) ≤
      (N:ℝ) * oddTotientMass (totalLevel k) (upperWeight η (a j) (b j) (d j) N seed) +
      ∑ l, (T l).charge * portion T B η k N j l * base N := by
  refine (add_le_add le_rfl (sum_le_sum fun l _ =>
    paid_portion (B:=B) (ht l) (hg l) (hv l) hj hN hu he hη hs)).trans ?_
  rw [sum_add_distrib,← add_assoc]
  exact add_le_add (net_mass hu hN hη hj hev hne hr ht hv hts hl hg hs) le_rfl

set_option maxRecDepth 16384 in
theorem total_mass (hu : N ≤ 2^k) (hN : 1 < N) (he : 0 < e) (hη : η < 1/100000)
    (hev : EvenCells B k) (hne : NonemptyCells B k) (hr : Ready η N)
    (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N)
    (hts : ∀ l, (T l).Sharp η k N) (hl : ∀ l, Certified (T l) η N)
    (hg : ∀ l, (T l).Controlled η e N) (hs : SeedPair η e N aL seed)
    (ho : OrdinaryBound c η N k seed) :
    (∑ j ∈ range nGrid, (N:ℝ) * oddTotientMass (totalLevel k) (selected B η k N seed j)) +
      (∑ l, ∑ j ∈ range nGrid, (N:ℝ) *
        oddTotientMass (totalLevel k) (restored T B l η k N seed j)) ≤
      (c + bill T η k N) * base N := by
  rw [sum_comm (s := univ),← sum_add_distrib,add_mul]
  refine (sum_le_sum fun j hj => cell_mass hu hN he hη (mem_range.mp hj)
    hev hne hr ht hv hts hl hg hs).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ho ?_
  rw [sum_comm,bill,sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (portion_sum_le _ _ _ _ _ _) (Tariff.charge_nonneg (ht l)))
    (base_pos universal_half hN).le

end WangS3
end

end

section

/-! Joint estimate for the whole marked sieve. The pointwise comparison
and the main term use the same assignment at first failure. -/
noncomputable section
namespace WangS3
open Finset Filter WangSieve Dyadic2k.RI
open WangS4 (targetSum)
open FIGold (upperSum)

variable {ι : Type} [Fintype ι] {T : ι → Tariff} {B : BadFamily} {c : ℝ}

structure Bounds (T : ι → Tariff) (B : BadFamily) (c η : ℝ)
    (k N : ℕ) (seed : ArithmeticFunction ℝ) : Prop where
  point : ∀ j < nGrid, targetSum N (a j) (b j) ≤
    upperSum N (selected B η k N seed j) +
      ∑ l, upperSum N (restored T B l η k N seed j)
  mass : (∑ j ∈ range nGrid, (N:ℝ) * oddTotientMass (totalLevel k)
      (selected B η k N seed j)) +
    (∑ l, ∑ j ∈ range nGrid, (N:ℝ) * oddTotientMass (totalLevel k)
      (restored T B l η k N seed j)) ≤ (c + bill T η k N) * base N

def Available (T : ι → Tariff) (c : ℝ) : Prop :=
  ∃ e₀ η₀ : ℝ, 0 < e₀ ∧ 0 < η₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ η : ℝ, 0 < η → η < 1/100000 → η < η₀ →
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ B : BadFamily,
      EvenCells B k → NonemptyCells B k → Covers B T k → (∀ l, (T l).Fits η k N) →
      (∀ l, (T l).Sharp η k N) → ∀ aL seed, SeedPair η e N aL seed → Bounds T B c η k N seed

set_option maxRecDepth 16384 in
theorem bounds_of_rates (ht : ∀ l, (T l).Valid) (hc : thirdRate 0 < c) : Available T c := by
  obtain ⟨e₁,h₁,ho⟩ := ordinary_of_rates hc
  obtain ⟨e₂,h₂,hr⟩ := Tariff.all_controlled ht
  obtain ⟨η₀,h₀,hl⟩ := Parity.lower
  refine ⟨min e₁ e₂,η₀,lt_min h₁ h₂,h₀,?_⟩
  intro e he he' η hp hη hlt
  have hb : ∀ᶠ N : ℕ in atTop, ∀ l, Certified (T l) η N :=
    eventually_all.mpr fun l => hl η hp hlt (T l).c ((ht l).1.trans (ht l).2.1) (ht l).2.2.1
  filter_upwards [ho e he (le_min_iff.mp he').1 η hp hη,
    hr e he (le_min_iff.mp he').2 η,eventually_ready η,eventually_aux ht η,hb,eventually_gt_atTop 1]
    with N hmain hfix hready haux hcert hN k hu B hev hne hcov hfit hsharp aL seed hs
  exact ⟨fun _ hj => repaired ht hfit hcov hj hev hN hready haux (by linarith only [hη]) hs,
    total_mass hu hN he hη hev hne hready ht hfit hsharp hcert hfix hs (hmain k hu aL seed hs)⟩

set_option maxRecDepth 16384 in
theorem final_bounds (ht : ∀ l, (T l).Valid) : Available T (969438/100000) :=
  bounds_of_rates (c := 969438/100000) ht third_zero

end WangS3
end

end
