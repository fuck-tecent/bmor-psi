import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Packets
import Conjectures.Goldbach.PolynomialTripleCollisions.Columns

/-! # The arithmetic obstruction to small-height differential certificates -/

/-
SPDX-License-Identifier: Apache-2.0
The archimedean estimates use positivity for every nonempty complementary sum.
The grid and budget argument adapts BLGridBudget.budget and BLGridEnd.no_certificate
by canmeng-fu, Goldbach-Proofs 15638e9f764de930ec15a9dc857ec208f84beb09,
using the arithmetic limit results of OpenAI math,
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace ReciprocalFloor
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open Filter BLLarge BLArith
open scoped Topology Classical

variable {l : Ultrafilter ℕ} {M : ℕ → ℕ} {w : ℕ → Pt} {T : ℕ → Finset Pt}
    {E : IntermediateField ℚ (K l)}
    (L : ArithmeticLimit l (fun i => Real.log (M i)) (fun _ => ℚ) (embed E))

private lemma Family.jet_arch (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) {c : E}
    (hc : (c : K l) = recip (point l w)) (v : L.V) (hv : 1 < L.G.abs v (z 0)) :
    L.τ v = 0 ∧ Real.log (L.G.abs v (recip z - c)) + 10 * Real.log (L.G.abs v (z 0)) ≤ 0 := by
  obtain ⟨Y,hY,rfl⟩ := hy
  let Z := fun i => Y i 0
  have he : Ultrafield.mk Z = embed E (z 0) := embed_mk E (hz 0).symm
  have hInt : ∀ᶠ i in l, ∃ a : ℤ, Z i = a :=
    (A.integral.and hY).mono fun i h => h.1 _ h.2 _
  refine ⟨le_antisymm (le_of_not_gt (fun h => hv.not_ge
    (int_at_positive_step L v h he hInt))) (L.τ_nonneg v),?_⟩
  have hup := (L.val_lim v he).eventually (lt_mem_nhds (Real.log_pos hv))
  have hz' : (recip z : E).val = recip (point l Y) := by
    change E.val (recip z) = _
    simp only [recip,map_sum,map_inv₀, show ∀ j, E.val (z j) = point l Y j from hz]
  have hf : recip z - c ≠ 0 := by
    intro hh
    have hr := hz'.symm.trans ((congrArg Subtype.val (sub_eq_zero.mp hh)).trans hc)
    rw [recip_point,recip_point] at hr
    obtain ⟨i,hi,hh'⟩ := (hY.and (Germ.coe_eq.mp hr)).exists
    exact (A.pack i).ne _ hi hh'
  let U := fun i => (recip (Y i) - recip (w i)) * (Z i/2)^10
  have hu : Ultrafield.mk U = embed E ((recip z-c) * (z 0/2)^10) := by
    apply embed_mk E
    change _ = E.val ((recip z-c) * (z 0/2)^10)
    rw [map_mul, map_sub, map_pow, map_div₀, map_ofNat, show E.val (z 0) = _ from hz 0,
      show E.val (recip z) = _ from hz', show E.val c = _ from hc,recip_point,recip_point]
    let H : (ℕ → ℚ) →+* K l := Germ.coeRingHom (l : Filter ℕ)
    change H (((fun i => recip (Y i)) - (fun i => recip (w i))) * (Z / 2)^10) = _
    rw [map_mul,map_sub,map_pow,div_eq_mul_inv,map_mul]
    rfl
  have hb : L.G.abs v ((recip z-c) * (z 0/2)^10) ≤ 1 := by
    apply limit_le_one L v hu
    filter_upwards [hup,(L.proj v).eventually hY] with t ht ht'
    rcases t with ⟨i,u|u⟩
    · change u (U i) ≤ 1
      have h := (A.pack i).close _ ht'
      obtain ⟨p,hp,_,hpe,eq⟩ := (A.pack i).mem _ ht' 0
      have he' : |Z i / 2| ≤ (M i : ℚ) := by
        rw [show Z i = _ from eq,abs_of_nonneg (by positivity)]
        exact (div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm];exact_mod_cast hpe)
      have hrat : |U i| ≤ 1 := by
        unfold U
        rw [abs_mul,abs_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he' 10)
          (abs_nonneg _)).trans h
      have hm := NumberField.InfinitePlace.map_ratCast u (U i)
      rw [Rat.cast_id] at hm
      rw [hm, ← Rat.norm_cast_real, Real.norm_eq_abs]
      exact_mod_cast hrat
    · let p := Place.fin u
      have ht'' : 0 < Real.log (p.abv (Z i)) / L.scl ⟨i,p⟩ := ht
      obtain ⟨q,_,_,_,eq⟩ := (A.pack i).mem _ ht' 0
      have hu' : p.abv (Z i) ≤ 1 := by
        rw [show Z i = _ from eq]
        exact (p.isNonarchimedean (by simp [p])).apply_natCast_le_one
          (map_zero_le p.abv 1) (map_one p.abv)
      exact (ht''.not_ge (div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (p.abv.nonneg _) hu') (L.scl_pos _).le)).elim
  have h2 : L.G.abs v 2 = 1 := by simpa using L.trivial_nat v 2 (by decide)
  rw [map_mul,map_pow,map_div₀,h2, div_one] at hb
  have hm := Real.log_nonpos (mul_nonneg ((L.G.abs v).nonneg _) (pow_nonneg ((L.G.abs v).nonneg _) 10)) hb
  rw [Real.log_mul ((L.G.abs v).pos hf).ne' (pow_ne_zero _ (one_pos.trans hv).ne'),Real.log_pow] at hm
  norm_num at hm
  exact hm

private lemma Family.jet_coord_positive (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) (j : Fin 6) : 0 < z j := by
  obtain ⟨Y,hY,rfl⟩ := hy
  change (0 : K l) < (z j : K l)
  rw [hz]
  apply (Germ.coe_lt (f:=fun _ => (0:ℚ)) (g:=fun i => Y i j)).mpr
  filter_upwards [hY] with i hi
  obtain ⟨p,hp,_,_,e⟩ := (A.pack i).mem _ hi j
  rw [e]
  exact_mod_cast hp.pos

private lemma Family.jet_arch_lower (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j)
    (v : L.V) {j : Fin 6} (hv : 1 < L.G.abs v (z j)) {f : E} (hf : 1 ≤ f) :
    1 ≤ L.G.abs v f := by
  obtain ⟨Y,hY,rfl⟩ := hy
  let Z := fun i => Y i j
  have he : Ultrafield.mk Z = embed E (z j) := embed_mk E (hz j).symm
  have hup := (L.val_lim v he).eventually (lt_mem_nhds (Real.log_pos hv))
  let U := (embed E f⁻¹).rep
  have hu : Germ.ofFun U = (f⁻¹ : E).val := embed_rep E f⁻¹
  have h₁ : ∀ᶠ i in (l : Filter ℕ), (0:ℚ) ≤ U i := by
    apply (Germ.coe_le (f:=fun _ => (0:ℚ)) (g:=U)).mp
    rw [hu]
    exact (show (0 : E) ≤ f⁻¹ from inv_nonneg.mpr (zero_le_one.trans hf))
  have h₂ : ∀ᶠ i in (l : Filter ℕ), U i ≤ 1 := by
    apply (Germ.coe_le (f:=U) (g:=fun _ => (1:ℚ))).mp
    rw [hu]
    exact (show f⁻¹ ≤ (1:E) from inv_le_one_of_one_le₀ hf)
  have hb : L.G.abs v f⁻¹ ≤ 1 := by
    apply limit_le_one L v (embed_mk E hu)
    filter_upwards [hup,(L.proj v).eventually hY,(L.proj v).eventually h₁,
      (L.proj v).eventually h₂] with t ht ht' hn hl
    rcases t with ⟨i,u|u⟩
    · change u (U i) ≤ 1
      have hm := NumberField.InfinitePlace.map_ratCast u (U i)
      rw [Rat.cast_id] at hm
      rw [hm, ← Rat.norm_cast_real, Real.norm_eq_abs]
      exact_mod_cast (show |U i| ≤ 1 from (abs_of_nonneg hn).le.trans hl)
    · let p := Place.fin u
      have ht'' : 0 < Real.log (p.abv (Z i)) / L.scl ⟨i,p⟩ := ht
      obtain ⟨q,_,_,_,eq⟩ := (A.pack i).mem _ ht' j
      have hu' : p.abv (Z i) ≤ 1 := by
        rw [show Z i = _ from eq]
        exact (p.isNonarchimedean (by simp [p])).apply_natCast_le_one
          (map_zero_le p.abv 1) (map_one p.abv)
      exact (ht''.not_ge (div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (p.abv.nonneg _) hu') (L.scl_pos _).le)).elim
  rw [map_inv₀] at hb
  exact (inv_le_one₀ ((L.G.abs v).pos (one_pos.trans_le hf).ne')).mp hb

private lemma Family.jet_cross_double (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) {Y' : Six (K l)} (hy' : Y' ∈ points l T) {u : Six E} (hu : ∀ j, (u j : K l) = Y' j)
    (j k : Fin 6) : z j ≤ 2 * u k := by
  obtain ⟨Y,hY,rfl⟩ := hy
  obtain ⟨X,hX,rfl⟩ := hy'
  change E.val (z j) ≤ E.val (2 * u k)
  rw [map_mul,map_ofNat,show E.val (z j) = _ from hz j,show E.val (u k) = _ from hu k]
  change Germ.ofFun (l := (l : Filter ℕ)) (fun i => Y i j) ≤
    2 * Germ.ofFun (fun i => X i k)
  rw [←Germ.coe_ofNat,←Germ.coe_mul]
  apply Germ.coe_le.mpr
  filter_upwards [hY,hX] with i hi hi'
  obtain ⟨p,_,_,hp,e⟩ := (A.pack i).mem _ hi j
  obtain ⟨q,_,hq,_,f⟩ := (A.pack i).mem _ hi' k
  change Y i j ≤ 2 * X i k
  rw [e,f]
  exact_mod_cast hp.trans (Nat.mul_le_mul_left 2 hq.le)

private lemma Family.jet_cross_abs (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) {Y' : Six (K l)} (hy' : Y' ∈ points l T)
    {u : Six E} (hu : ∀ j, (u j : K l) = Y' j) (v : L.V)
    (j k : Fin 6) (h : 1 < L.G.abs v (z j)) : L.G.abs v (z j) ≤ L.G.abs v (u k) := by
  have hp := A.jet_coord_positive hy hz j
  have h₀ : 1 ≤ 2 * u k / z j := (one_le_div hp).mpr (A.jet_cross_double hy hz hy' hu j k)
  have h' := A.jet_arch_lower L hy hz v h h₀
  have h2 : L.G.abs v 2 = 1 := by simpa using L.trivial_nat v 2 (by decide)
  rw [map_div₀,map_mul,h2,one_mul,one_le_div (one_pos.trans h)] at h'
  exact h'

private lemma Family.jet_cross_iff (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) {Y' : Six (K l)} (hy' : Y' ∈ points l T)
    {u : Six E} (hu : ∀ j, (u j : K l) = Y' j) (v : L.V)
    (j k : Fin 6) (h : 1 < L.G.abs v (z j)) : L.G.abs v (u k) = L.G.abs v (z j) := by
  have h' := A.jet_cross_abs L hy hz hy' hu v j k h
  exact le_antisymm (A.jet_cross_abs L hy' hu hy hz v k j (h.trans_le h')) h'

private lemma Family.jet_subset
    (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) {c : E}
    (v : L.V) (hv : 1 < L.G.abs v (z 0))
    {s : ℝ} (hs : 0 < s) (he : ∀ i, L.G.abs v (z i) = Real.exp s)
    (hc : L.G.abs v (c - recip z) ≤ Real.exp (-10 * s))
    (S : Finset (Fin 6)) (hS : S ≠ Finset.univ) :
    L.G.abs v (c - ∑ i ∈ S, (z i)⁻¹) = Real.exp (-s) := by
  have hne : Sᶜ.Nonempty := by
    by_contra hn
    apply hS
    ext i
    simpa using (show i ∉ Sᶜ from fun hi => hn ⟨i,hi⟩)
  obtain ⟨j,hj⟩ := hne
  let Z := ∑ i ∈ Sᶜ, (z i)⁻¹
  have hp := A.jet_coord_positive hy hz
  have hl : (z j)⁻¹ ≤ Z :=
    Finset.single_le_sum (f:=fun i => (z i)⁻¹)
      (fun i _ => inv_nonneg.mpr (hp i).le) hj
  have h1 : 1 ≤ Z * z j := by
    simpa only [inv_mul_cancel₀ (hp j).ne'] using mul_le_mul_of_nonneg_right hl (hp j).le
  have h2 : 1 ≤ L.G.abs v (Z * z j) := A.jet_arch_lower L hy hz v hv h1
  rw [map_mul, he] at h2
  have heq : L.G.abs v Z = Real.exp (-s) := by
    apply le_antisymm
    · apply ((L.G.nonarch v).apply_sum_le_sup (s:=Sᶜ) (g:=fun i => (z i)⁻¹) ⟨j,hj⟩).trans
      apply Finset.sup'_le
      intro i _
      rw [map_inv₀, he, Real.exp_neg]
    · rw [Real.exp_neg, ←one_div, div_le_iff₀ (Real.exp_pos s)]
      exact h2
  have hlt : L.G.abs v (c - recip z) < L.G.abs v Z := by
    rw [heq]
    exact hc.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hid : c - ∑ i ∈ S, (z i)⁻¹ = (c - recip z) + Z := by
    unfold recip Z
    rw [← Finset.sum_add_sum_compl S (fun i => (z i)⁻¹)]
    abel
  rw [hid, (L.G.nonarch v).add_eq_right_of_lt (L.G.abs v).map_neg hlt, heq]

private lemma Family.jet_place
    (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    {z : Six E} (hz : ∀ j, (z j : K l) = y j) {c : E}
    (hc : (c : K l) = recip (point l w)) (v : L.V)
    {u : Prop} (hu : u → 0 < L.τ v) :
    ∃ s : ℝ, Jet.Place (L.G.abs v) z c u s ∧ s ≤ BLJacAggregate.price L.G c⁻¹ v := by
  by_cases hv : 1 < L.G.abs v (z 0)
  · let s := Real.log (L.G.abs v (z 0))
    have hs : 0 < s := Real.log_pos hv
    obtain ⟨hτ,hlog⟩ := A.jet_arch L hy hz hc v hv
    have hn : ¬u := fun h => (hu h).ne hτ.symm
    have he (i) : L.G.abs v (z i) = Real.exp s := by
      rw [Real.exp_log (one_pos.trans hv)]
      exact A.jet_cross_iff L hy hz hy hz v 0 i hv
    have hb : L.G.abs v (c - recip z) ≤ Real.exp (-10 * s) := by
      rw [(L.G.abs v).map_sub]
      by_cases h : recip z - c = 0
      · rw [h,map_zero]
        exact (Real.exp_pos _).le
      rw [← Real.log_le_iff_le_exp ((L.G.abs v).pos h)]
      unfold s
      linarith
    have hcomp := A.jet_subset L hy hz v hv hs he hb
    refine ⟨s,Or.inr ⟨hs,hn,he,hb,hcomp⟩,?_⟩
    have h0 : L.G.abs v c = Real.exp (-s) := by
      simpa using hcomp ∅ (by decide)
    unfold BLJacAggregate.price
    rw [map_inv₀,h0,Real.log_inv,Real.log_exp,neg_neg]
    exact le_max_left _ _
  · refine ⟨0,Or.inl ⟨rfl,?_⟩,le_max_right _ _⟩
    intro i
    exact le_of_not_gt fun h => hv (h.trans_eq (A.jet_cross_iff L hy hz hy hz v i 0 h).symm)

private lemma Jet.Place.pull {H E : Type} [Field H] [Field E]
    {x : Six H} {c : H} {v : AbsoluteValue E ℝ} (φ : H →+* E)
    {u : Prop} {s : ℝ} (hp : Jet.Place v (fun i => φ (x i)) (φ c) u s) :
    Jet.Place (BLRowCert.pull v φ) x c u s := by
  rcases hp with ⟨h,k⟩ | ⟨h,k,a,b,d⟩
  · exact Or.inl ⟨h,k⟩
  refine Or.inr ⟨h,k,a,?_,?_⟩
  · change v (φ _) ≤ _
    simpa only [recip,map_sub,map_sum,map_inv₀] using b
  · intro S hS
    change v (φ _) = _
    simpa only [map_sub,map_sum,map_inv₀] using d S hS

private lemma Jet.Bound.transfer {F H E J : Type} [Field F] [Field H] [Field E]
    [Algebra F H] [Algebra ℚ H] [Algebra ℚ E]
    [Fintype J] [DecidableEq J] {d : J → Derivation F H H}
    {x : Six H} {c f : H} {q a : ℕ}
    (cert : Jet.Bound d x c q a f) {v : AbsoluteValue E ℝ}
    (h₁ : IsNonarchimedean v)
    (h₂ : ∀ t : ℚ, t ≠ 0 → v (algebraMap ℚ E t) = 1)
    (φ : H →+* E)
    {u : Prop} {s t : ℝ} (hp : Jet.Place v (fun i => φ (x i)) (φ c) u s)
    (hst : s ≤ t)
    {R : ℝ} (hR : 0 ≤ R) (hu : BLRowCert.test (BLRowCert.pull v φ) d u R) :
    v (φ f) ≤ R ^ q * Real.exp ((a : ℝ) * t) := by
  have hφ : φ.comp (algebraMap ℚ H) = algebraMap ℚ E := Subsingleton.elim _ _
  refine le_trans (cert (BLRowCert.pull v φ) ?_ ?_ u s (Jet.Place.pull φ hp) R hR hu) ?_
  · intro y z
    change v (φ (y+z)) ≤ _
    rw [map_add]
    exact h₁ _ _
  · intro y hy
    change v (φ (algebraMap ℚ H y)) = 1
    rw [← RingHom.comp_apply,hφ]
    exact h₂ _ hy
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))) (pow_nonneg hR _)

end ReciprocalFloor
end

noncomputable section
namespace ReciprocalFloor
open Filter MeasureTheory MvPolynomial
open BLRowField BLBasisPick BLLarge BLRowsFrame BLPrime
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open BLRowDeriv
open scoped Classical

variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {w : ℕ → Pt}
  {S T : ℕ → Finset Pt} {θ : ℝ}
  {J I ρ : Type} {j : J → Fin 6}
  {p : ℕ → ℕ} {a : ℕ → J → ℕ}
  {F₀ F : IntermediateField ℚ (K u)} {P Q : MvPolynomial (Fin 6) F₀}
  {x : Six (K u)} {y : ρ → Six (K u)} {t₀ : I → F}
  [Fintype J] [Fintype I] [Fintype ρ]
  [DecidableEq J]

set_option maxHeartbeats 1200000 in
private theorem jet_budget (fam : Family u M w S)
    {c₀ : F₀} (cen : (c₀ : K u) = recip (point u w))
    (g : Grid u M θ S (fraction u (map (algebraMap F₀ (K u)) P)
      (map (algebraMap F₀ (K u)) Q)) j p a T)
    (hle : F₀ ≤ F) (hF : F ≤ BLHeight.growthField fam.div)
    (h₀ : IsTranscendenceBasis ℚ t₀)
    (π₀ : F) (a₀ : J → F)
    (hπ : (π₀ : K u) = Germ.ofFun (fun i => (p i : ℚ)))
    (ha : ∀ k, (a₀ k : K u) = Germ.ofFun (fun i => (a i k : ℚ)))
    (hx : Law F₀ (points u S) x) (hy : ∀ r, y r ∈ points u T)
    (hl : ∀ r, Law F₀ (points u S) (y r))
    (A : BLRowsFrame.Frame F t₀ y j)

    {f : H F₀ x} {q c : ℕ}
    (hf : f = aeval (coord F₀ x) P / aeval (coord F₀ x) Q)
    (hq : 0 < q)
    {hz : IsTranscendenceBasis F₀ (coord F₀ x ∘ j)}
    (cert : Jet.Bound (partialD hz) (coord F₀ x) (algebraMap F₀ (H F₀ x) c₀) q c f) :
    (Fintype.card ρ : ℝ) * (Fintype.card J * θ -
        c * BLArith.H M ((c₀⁻¹ : F₀) : K u) / q) ≤
      2 * ∑ i, BLArith.H M (t₀ i : K u) := by
  let hM := fam.div
  let : Countable ↥A.E := A.countable
  obtain ⟨L₀,hL⟩ := BLArith.limit_of_bounded BLUpstream.ar hM
    (A.le hF (fun r => g.point_mem hM (hy r)))
  let L := BLArith.model_of_limit L₀ hL
  let G := L₀.G
  let τ := L₀.τ
  have hd : G.DetBound ℚ τ := by
    intro I' M' hM' hM'' hI' hI'' z hi
    refine L.jac.detBound L.steps ?_ BLUpstream.iso hi
    exact Eventually.of_forall fun v z => by
      by_cases he : z = 0
      · simp [he]
      exact (L.trivial_rat v z he).le
  choose φ hφ hcommon heval using fun r => BLRowPlace.place A hle r hx (hl r)
  let inc := IntermediateField.inclusion A.hf
  let π := inc π₀
  let a' := fun k => inc (a₀ k)
  let f' := fun r => φ r f
  have ht (k : J) (r : ρ) : (A.t (.inr (k,r)) : K u) = y r (j k) := by
    rw [A.inr]
    exact A.coe_y _ _
  have he (r : ρ) : (f' r : K u) =
      eval (y r) (map (algebraMap F₀ (K u)) P) / eval (y r) (map (algebraMap F₀ (K u)) Q) := by
    rw [eval_map, eval_map]
    exact heval r f P Q hf
  have Hdata := g.to_model (π:=π) (A:=a') (f:=f') L hπ ha hy ht he
  let b := kaehlerBasis A.basis
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ A.E (A.t i) :=
    kaehlerBasis_apply A.basis
  have hc : ∀ z, BLJacColumns.common b (inc z) :=
    BLRowCert.common_field h₀ hb inc.toRingHom (fun i => (A.inl i).symm)

  let c' := inc (IntermediateField.inclusion hle c₀)
  let B' : Fin 1 → A.E := fun _ => c'⁻¹
  have hs (r : ρ) : y r ∈ points u S := points_mono g.subset (hy r)
  have hc' (v : L₀.V) (r : ρ) (R : ℝ) (hR : 0 ≤ R) (hu : BLJacGain.upper G τ v b r R) :
      G.abs v (f' r) ≤ R ^ q * Real.exp (BLJacBudget.loss G c B' v) := by
    have hcf (z : F₀) : BLJacColumns.common b (φ r (algebraMap F₀ (H F₀ x) z)) := by
      rw [hcommon]
      exact hc _
    have hv (k) : φ r (coord F₀ x (j k)) = A.t (.inr (k,r)) := by
      rw [hφ,A.inr]
    have hct : (φ r (algebraMap F₀ (H F₀ x) c₀) : K u) = recip (point u w) := by
      rw [hcommon]
      exact cen
    have hyz (i) : (φ r (coord F₀ x i) : K u) = y r i := by
      rw [hφ]
      exact A.coe_y _ _
    obtain ⟨s,hp,hs'⟩ := Family.jet_place L₀ fam (hs r) hyz hct v
      (u:=BLJacGain.restricted G τ v b) (fun h => h.1)
    have hres := Jet.Bound.transfer cert (G.nonarch v) (L.trivial_rat v) (φ r) hp hs' hR
      (BLRowCert.restrict_test hz hb (φ r) r hcf hv hu)
    rw [hcommon] at hres
    simpa only [BLJacBudget.loss, Fintype.sum_unique, B'] using hres
  have hbnd := BLJacBudget.budget hd L.steps L.trivial_rat A.basis.1 hb
    Hdata.nonzero (fun k => hc (a₀ k)) (hc π₀) Hdata.values hq Hdata.prime hc'
  have hbase : (∑ i, BLJacBudget.H G (A.t (.inl i))) =
      ∑ i, BLArith.H M (t₀ i : K u) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [A.inl]
    exact L.H_eq (inc (t₀ i))

  have hpen : (∑ i, BLJacBudget.H G (B' i)) = BLArith.H M ((c₀⁻¹ : F₀) : K u) := by
    rw [Fintype.sum_unique]
    exact L.H_eq (B' 0)
  have hm : BLJacBudget.H G π⁻¹ = θ := Hdata.mass
  rwa [hbase,hpen,hm] at hbnd

end ReciprocalFloor
end

namespace ReciprocalFloor
open Filter BLLarge BLBasisPick BLRowField BLRowsFrame BLPrime
open MvPolynomial BLRowDeriv
open scoped Classical
noncomputable section

variable {l : Ultrafilter ℕ} {M : ℕ → ℕ} {w : ℕ → Pt} {T : ℕ → Finset Pt}

theorem Setup.no_jet_cert
    (A : Setup l M w T) {x : Fin 6 → K l} (hx : x ∈ points l T)
    (hl : Law A.F (points l T) x)
    {hz : IsTranscendenceBasis A.F (coord A.F x ∘ (Subtype.val : ↥A.s → Fin 6))} :
    ¬ Jet.Available (partialD hz) (coord A.F x) (A.jetConst x) := by
  classical
  intro hB
  obtain ⟨η,hη,hs⟩ :=
    select_grid A.fam.div A.fam.large A.fam.stable A.fam.uniform A.fam.integral (Subtype.val : ↥A.s → Fin 6)
  let θ := η / 2
  have ht : 0 < θ := half_pos hη
  obtain ⟨ε,hε,hcost⟩ := BLGridEnd.choose_rate ht (BLArith.H M ((A.jetCenter⁻¹ : A.F) : K l))
  obtain ⟨q,c,hq,hc,f,hf,cert⟩ := hB ε hε
  obtain ⟨U,W,hu,hw,he⟩ := represent x f hf
  have good (u : MvPolynomial (Fin 6) A.F) (h : aeval x u ≠ 0) :
      map (algebraMap A.F (K l)) u ∉ ideal l T := by
    intro h'
    have hr := mem_vanishingIdeal_iff.mp h' x hx
    change eval x (map (algebraMap A.F (K l)) u) = 0 at hr
    rw [eval_map] at hr
    exact h hr
  obtain ⟨p,a,T,g⟩ := hs θ ht (half_lt_self hη) A.F A.le U W (good U hu) (good W hw)
  let F := g.baseField A.F
  have hle : A.F ≤ F := g.le_baseField _
  have hF : F ≤ BLHeight.growthField A.fam.div := g.baseField_le A.fam.div A.le
  have hfg : F.FG := g.baseField_fg A.fg
  let : Countable ↥F := g.baseField_countable A.fg
  obtain ⟨s,h₀⟩ := finite_basis hfg
  let π₀ : F := ⟨_,g.prime_in_base A.F⟩
  let a₀ := fun i => (⟨_, g.residue_in_base A.F i⟩ : F)
  obtain ⟨k,hk⟩ := BLJacBudget.many_rows ht (hcost _ _ hq hc)
    (B := 2 * ∑ i : ↥s, BLArith.H M (i.val : K l))
  obtain ⟨y,hy,hi,hy'⟩ := A.sample (Fin k) hle g.subset g.large
  obtain ⟨T'⟩ := BLRowsFrame.build (j:=Subtype.val) (x:=y) hfg hle h₀ hi
    (fun r => (hy' r).2.2)
  have h := jet_budget A.fam A.jetCenter_eq g hle hF h₀ π₀ a₀ rfl
    (fun _ => rfl) hl hy (fun i => (hy' i).2.1) T' he hq cert
  rw [Fintype.card_fin] at h
  have hp : 0 < Fintype.card ↥A.s := by
    rw [Fintype.card_coe]
    exact A.card
  exact (not_lt_of_ge h) (hk _ hp)

end
end ReciprocalFloor

noncomputable section
namespace ReciprocalFloor.Jet
open Finset

variable {F H J : Type} [Field F] [Field H] [Algebra F H]
  {v : AbsoluteValue H ℝ} {u : Prop} {R η : ℝ}

private lemma unitize (hv : IsNonarchimedean v) {z : H} (hz : v z < 1) :
    v (z+1) = 1 :=
  (hv.add_eq_right_of_lt v.map_neg (hz.trans_eq (map_one v).symm)).trans (map_one v)

private lemma test_diagonal [Fintype J] [DecidableEq J] (hv : IsNonarchimedean v)
    (d : J → Derivation F H H) (y : J → H)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) (hy : u → ∀ j, v (y j) ≤ 1) :
    ∃ g : J → H, (u → ∀ j, v (g j) = 1) ∧
      0 < v (Matrix.of (fun i j => d i (g j) / g j)).det := by
  let g := fun j => if v (y j) < 1 then y j + 1 else y j
  have hu (j) : 1 ≤ v (g j) := by
    dsimp [g]
    split
    · exact (unitize hv ‹_›).ge
    · exact le_of_not_gt ‹_›
  have hn (j) : g j ≠ 0 := by
    intro h
    have a := hu j
    rw [h,map_zero] at a
    exact (not_le.mpr zero_lt_one) a
  have hd' (i j) : d i (g j) = if i = j then 1 else 0 := by
    dsimp [g]
    split <;> simp only [map_add, Derivation.map_one_eq_zero,add_zero,hd]
  have hmat : (Matrix.of (fun i j => d i (g j) / g j)) =
      Matrix.diagonal (fun j => (g j)⁻¹) := by
    ext i j
    by_cases h : i = j <;> simp [hd',h]
  refine ⟨g,?_,?_⟩
  · intro h j
    dsimp [g]
    split
    · exact unitize hv ‹_›
    · exact le_antisymm (hy h j) (le_of_not_gt ‹_›)
  · rw [hmat,Matrix.det_diagonal]
    exact v.pos (prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hn j))

private lemma test_pick [Fintype J] [DecidableEq J] (hv : IsNonarchimedean v)
    (d : J → Derivation F H H) (y : J → H)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) (hy : u → ∀ j, v (y j) ≤ 1)
    (hR : BLRowCert.test v d u R) (hη : 1 < η) :
    ∃ g : J → H, (u → ∀ j, v (g j) = 1) ∧
      let L := Matrix.of (fun i j => d i (g j) / g j)
      L.det ≠ 0 ∧ v L.det ≤ R ∧ BLRowCert.test v d u (η * v L.det) := by
  let D := fun g : J → H => v (Matrix.of (fun i j => d i (g j) / g j)).det
  let S := {x : ℝ | ∃ g : J → H, (u → ∀ j, v (g j) = 1) ∧ D g = x}
  obtain ⟨a,ha,hp⟩ := test_diagonal hv d y hd hy
  have hm : D a ∈ S := ⟨a,ha,rfl⟩
  have hb : BddAbove S := by
    refine ⟨R,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact hR g hg
  have hpos : 0 < sSup S := lt_csSup_of_lt hb hm hp
  have h1 : 0 < η := zero_lt_one.trans hη
  obtain ⟨_,⟨g,hg,rfl⟩,hg'⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem hm)
    (show sSup S / η < sSup S by exact div_lt_self hpos hη)
  refine ⟨g,hg,?_,hR g hg,?_⟩
  · exact (v.pos_iff.mp ((div_pos hpos h1).trans hg'))
  · intro t ht
    exact (le_csSup hb (show D t ∈ S from ⟨t,ht,rfl⟩)).trans
      ((div_lt_iff₀' h1).mp hg').le

private lemma sumDerivation_apply (d : J → Derivation F H H) (s : Finset J) (z : H) :
    (∑ j ∈ s, d j) z = ∑ j ∈ s, d j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,add_apply,ih]

private lemma cramer_entry [Fintype J] [DecidableEq J]
    (L : Matrix J J H) (hn : L.det ≠ 0) (b : J → H) (i : J) :
    (L.updateCol i b).det = (∑ j, L⁻¹ i j * b j) * L.det := by
  let c := L⁻¹.mulVec b
  have hb : L.mulVec c = b := by
    rw [show c = L⁻¹.mulVec b from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  have hb' : (fun k => ∑ j, c j • L k j) = b := by
    rw [← hb]
    ext k
    simp [Matrix.mulVec,dotProduct,mul_comm]
  have he := L.det_updateCol_sum i c
  rw [hb',smul_eq_mul] at he
  exact he

private lemma test_dual [Fintype J] [DecidableEq J]
    (d : J → Derivation F H H) (y : J → H)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0)
    (g : J → H) (hg : u → ∀ j, v (g j) = 1)
    (L : Matrix J J H) (hL : L = Matrix.of (fun i j => d i (g j) / g j))
    (hn : L.det ≠ 0) (hR : v L.det ≤ R) (hb : BLRowCert.test v d u (η * v L.det)) :
    ∃ δ : J → Derivation F H H,
      let T := Matrix.of (fun i j => δ i (y j))
      T.det ≠ 0 ∧ v (T.det⁻¹) ≤ R ∧
      ∀ i z, (u → v z = 1) → v (δ i z / z) ≤ η := by
  let δ := fun i => ∑ j, L⁻¹ i j • d j
  have hδ (i z) : δ i z = ∑ j, L⁻¹ i j * d j z := by
    simp only [δ,sumDerivation_apply,smul_apply,smul_eq_mul]
  have hmat : Matrix.of (fun i j => δ i (y j)) = L⁻¹ := by
    ext i j
    simp [hδ,hd]
  refine ⟨δ,?_⟩
  dsimp only
  rw [hmat, Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_inv]
  refine ⟨inv_ne_zero hn,hR,?_⟩
  intro i z hz
  let f := Function.update g i z
  have hf : u → ∀ j, v (f j) = 1 := by
    intro hu j
    by_cases h : j = i
    · simpa only [f,h,Function.update_self] using hz hu
    · simpa only [f,Function.update_of_ne h] using hg hu j
  let b := fun j => d j z / z
  have he : Matrix.of (fun j k => d j (f k) / f k) = L.updateCol i b := by
    ext j k
    by_cases h : k = i
    · simp [h,b,f]
    · simp [h,hL,f,Function.update_of_ne]
  have hh := hb f hf
  rw [he,cramer_entry L hn b i,map_mul] at hh
  have hdv : (∑ j, L⁻¹ i j * b j) = δ i z / z := by
    simp only [hδ,Finset.sum_div,b,mul_div_assoc]
  rw [hdv] at hh
  exact le_of_mul_le_mul_right hh (v.pos hn)

private lemma rescale_unit {w z : H} (hw : 1 < v w) (hz : z ≠ 0) :
    ∃ n : ℤ, v (z * w^n) ≤ 1 ∧ 1 ≤ v w * v (z * w^n) := by
  have hw₀ : 0 < v w := zero_lt_one.trans hw
  obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (inv_pos.mpr (v.pos hz)) hw
  rw [zpow_add₀ hw₀.ne',zpow_one] at h₂
  refine ⟨n,?_,?_⟩
  · rw [map_mul,map_zpow₀]
    exact (mul_le_mul_of_nonneg_left h₁ (v.nonneg z)).trans (mul_inv_cancel₀ (v.pos hz).ne').le
  · rw [map_mul,map_zpow₀,mul_left_comm,mul_comm (v w),mul_comm (v z)]
    exact ((inv_lt_iff_one_lt_mul₀ (v.pos hz)).mp h₂).le

private lemma relative_gap (hv : IsNonarchimedean v) (D : Derivation F H H)
    (hd : ∀ z, v z ≤ 1 → v (D z) ≤ η)
    {w : H} (hw : 1 < v w) (hwη : v w ≤ η) (z : H) : v (D z) ≤ η^2 * v z := by
  by_cases hz : z = 0
  · simp [hz]
  have hw₀ : 0 < v w := zero_lt_one.trans hw
  have hw' := v.pos_iff.mp hw₀
  have hη : 0 < η := hw₀.trans_le hwη
  have hb (x : H) (hx : v x ≤ 1) (hl : 1 ≤ v w * v x) : v (D x / x) ≤ η^2 := by
    rw [map_div₀,div_eq_mul_inv,sq]
    have hx₀ : 0 < v x := by
      by_contra! he
      have := mul_nonpos_of_nonneg_of_nonpos hw₀.le he
      linarith
    exact mul_le_mul (hd x hx) (((inv_le_iff_one_le_mul₀ hx₀).mpr hl).trans hwη)
      (inv_nonneg.mpr (v.nonneg _)) hη.le
  have hwd : v (D w / w) ≤ η^2 := by
    have hh := hb w⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hw.le)
      (by rw [map_inv₀,mul_inv_cancel₀ hw₀.ne'])
    rw [show D w⁻¹ / w⁻¹ = -(D w / w) by rw [D.leibniz_inv,smul_eq_mul]; field_simp,
      v.map_neg] at hh
    exact hh
  obtain ⟨n,hu,hl⟩ := rescale_unit hw hz
  have hn : v (n : H) ≤ 1 := hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg
  have he : D z / z = D (z*w^n) / (z*w^n) + - ((n:H) * (D w / w)) := by
    rw [D.leibniz,D.leibniz_zpow,smul_eq_mul,smul_eq_mul,zsmul_eq_mul,
      zpow_sub₀ hw',zpow_one]
    field_simp
    ring
  rw [← div_le_iff₀ (v.pos hz),← map_div₀,he]
  apply (hv _ _).trans
  rw [v.map_neg,map_mul v]
  exact max_le (hb _ hu hl) ((mul_le_of_le_one_left (v.nonneg _) hn).trans hwd)

theorem localBasis [Fintype J] [DecidableEq J]
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (d : J → Derivation F H H) (y : J → H)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) (hy : u → ∀ j, v (y j) ≤ 1)
    (hR : BLRowCert.test v d u R) (hη : 1 < η) :
    ∃ δ : J → Derivation F H H,
      let T := Matrix.of (fun i j => δ i (y j))
      T.det ≠ 0 ∧ v (T.det⁻¹) ≤ R ∧
      ((∀ i z, v (δ i z) ≤ η^2 * v z) ∨
        (u ∧ ∀ i z, v z ≤ 1 → v (δ i z) ≤ 1)) := by
  obtain ⟨g,hg,hn,hr,hb⟩ := test_pick hv d y hd hy hR hη
  obtain ⟨δ,hδ,hδ',he⟩ := test_dual d y hd g hg _ rfl hn hr hb
  refine ⟨δ,hδ,hδ',?_⟩
  by_cases hu : u
  · have hd' (i z) (hz : v z = 1) : v (δ i z) ≤ η := by
      have := he i z (fun _ => hz)
      rwa [map_div₀,hz,div_one] at this
    have hInt (i z) (hz : v z ≤ 1) : v (δ i z) ≤ η := by
      rcases hz.eq_or_lt with he|hl
      · exact hd' i z he
      · simpa only [map_add,Derivation.map_one_eq_zero,add_zero] using hd' i (z+1) (unitize hv hl)
    by_cases hi : ∀ i z, v z ≤ 1 → v (δ i z) ≤ 1
    · exact .inr ⟨hu,hi⟩
    push Not at hi
    obtain ⟨j,z,hz,hj⟩ := hi
    exact .inl fun i => relative_gap hv (δ i) (hInt i) hj (hInt j z hz)
  · left
    intro i z
    by_cases hz : z = 0
    · simp [hz]
    have h := he i z (fun h => (hu h).elim)
    rw [map_div₀] at h
    exact (div_le_iff₀ (v.pos hz)).mp (h.trans (le_self_pow₀ hη.le (by decide)))

end ReciprocalFloor.Jet
end
