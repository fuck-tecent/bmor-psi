import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.ArxivProblems.CrossingPower.FpGrammarProject
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal8

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Grammar Diagonal.Grammar.CutDeck

namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime]

theorem fpTariff_sum {D I : Type} [Fintype I]
    (old : I → D → ℤ) (mass : I → ℕ) :
    (∑ i, fpTariff (old i) (mass i)) = fpTariff (∑ i, old i) (∑ i, mass i) := by
  funext d
  cases d with
  | inl d => simp [fpTariff]
  | inr i => by_cases h : i.val = 0 <;> simp [fpTariff, h]

theorem fp_accept_sum {D I : Type} [Fintype I]
    (G : CostGate D) (N : ℕ) (old : I → D → ℤ) (mass : I → ℕ) :
    (fpExtendGate G N).Accept 0 (∑ i, fpTariff (old i) (mass i)) ↔
      G.Accept 0 (∑ i, old i) ∧ (∑ i, mass i) ≤ N := by
  rw [fpTariff_sum, fp_accept]

namespace FpStep
variable {θ : Params} {D I : Type} [Fintype I] {b : I → ℕ}
    {U : ∀ i, CutDeck (b i) D θ.rate θ.K}
    (A : ∀ i, (U i).Catalog (D ⊕ Fin 4))
    {x : ∀ i, Fin (b i) → Bool}

abbrev Fiber (c : ∀ i, (U i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (U i).Cfg (x i)} (P : ∀ i, (U i).Exhibit (c i))
abbrev Parts := (i : I) × (P i).I
abbrev desc (s : Parts P) := (P s.1).d s.2
abbrev Choices := ∀ s : Parts P, (A s.1).J (desc P s)
abbrev alt (s : Parts P) (j : (A s.1).J (desc P s)) := (A s.1).alt _ j
abbrev Data (l : ℕ) := ∀ i, (P i).Data l

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => (A i).J ((P i).d s))).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)

theorem sum_mass : ∑ s, (desc P s).mass θ.q = volume θ.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass θ.q

theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost

theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms

theorem arity [SparseGenus] : θ.rate * ∑ s, (desc P s).k ≤ volume θ.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume θ.qpos c)

theorem volume_next (z : Choices A P) :
    volume θ.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass θ.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) θ.q (fun s => z ⟨i,s⟩)

variable (hcharge : ∀ i d j, (A i).charge d j = fpTariff d.cost (d.mass θ.q))

include hcharge in
theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) = fpTariff (bill c) (volume θ.q c) := by
  trans ∑ s : Parts P, fpTariff (desc P s).cost ((desc P s).mass θ.q)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ =>
      ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
        (Finset.sum_congr rfl fun _ _ => hcharge i _ _)
  · rw [fpTariff_sum, sum_cost, sum_mass]

include hcharge in
theorem accept_next (G : CostGate D) (N : ℕ) (z : Choices A P) :
    (fpExtendGate G N).Accept 0 (bill (nextTuple A P z)) ↔
      G.Accept 0 (bill c) ∧ volume θ.q c ≤ N := by
  rw [bill_next A P hcharge, fp_accept]

variable {A}

theorem weight_old {l : ℕ} (hs : ∀ i r, ((U i).rule r).Small l) :
    (∏ i, ((U i).weight (c i) : ZMod p)) =
      ∑ y : Data P l, ∏ s, ((desc P s).value ((y s.1).get s.2) : ZMod p) := by
  simp_rw [fun i => (P i).weight (hs i), Int.cast_sum, Int.cast_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

theorem weight_next {l : ℕ}
    (hs : ∀ i d j v, (((A i).alt d j).rule v).Small l) (z : Choices A P) :
    (∏ i, ((A i).output.weight (nextTuple A P z i) : ZMod p)) =
      ∑ y : Data P l, ∏ s, ((alt A P s (z s)).value ((y s.1).get s.2) : ZMod p) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (hs i), Int.cast_sum, Int.cast_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

theorem choices_weight {l : ℕ} (hcorrect : ∀ i, FpCatalogCorrect (p := p) (U i) (A i))
    (hold : ∀ i r, ((U i).rule r).Small l)
    (hnew : ∀ i d j v, (((A i).alt d j).rule v).Small l) :
    (∏ i, ((U i).weight (c i) : ZMod p)) =
      ∑ z : Choices A P, ∏ i, ((A i).output.weight (nextTuple A P z i) : ZMod p) := by
  rw [weight_old P hold]
  simp_rw [weight_next P hnew]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [fun s => (hcorrect s.1).exact_value (desc P s) ((y s.1).get s.2)]
  exact Fintype.prod_sum _

variable (A)

include hcharge in
theorem fiber_accept [HasOpenLift] (G : CostGate D) (N : ℕ)
    (u : Fiber A c) :
    (fpExtendGate G N).Accept 0 (bill (fun i => (u i).1)) ↔
      G.Accept 0 (bill c) ∧ volume θ.q c ≤ N := by
  let P i := Classical.choice (exhibit (c i))
  obtain ⟨z, rfl⟩ := (equiv A P).surjective u
  exact accept_next A P hcharge G N z

include hcharge in
theorem fiber_reject [HasOpenLift] (G : CostGate D) (N : ℕ)
    (hbad : ¬ (G.Accept 0 (bill c) ∧ volume θ.q c ≤ N)) (u : Fiber A c) :
    ¬ (fpExtendGate G N).Accept 0 (bill (fun i => (u i).1)) :=
  fun ha => hbad ((fiber_accept A hcharge G N u).mp ha)

include hcharge in
theorem fiber_conservation [HasOpenLift] {l : ℕ}
    (hcorrect : ∀ i, FpCatalogCorrect (p := p) (U i) (A i))
    (hold : ∀ i r, ((U i).rule r).Small l)
    (hnew : ∀ i d j v, (((A i).alt d j).rule v).Small l)
    (G : CostGate D) (N : ℕ) (ha : G.Accept 0 (bill c)) (hv : volume θ.q c ≤ N) :
    (∑ u : Fiber A c, if (fpExtendGate G N).Accept 0 (bill (fun i => (u i).1))
      then ∏ i, ((A i).output.weight (u i).1 : ZMod p) else 0) =
      ∏ i, ((U i).weight (c i) : ZMod p) := by
  let P i := Classical.choice (exhibit (c i))
  rw [← (equiv A P).sum_comp]
  change (∑ z : Choices A P,
    if (fpExtendGate G N).Accept 0 (bill (nextTuple A P z)) then
      ∏ i, ((A i).output.weight (nextTuple A P z i) : ZMod p) else 0) = _
  have hacc z := (accept_next A P hcharge G N z).mpr ⟨ha, hv⟩
  simp only [hacc, ite_true]
  exact (choices_weight P hcorrect hold hnew).symm

include hcharge in
/-- Zero old weight needs no structural volume bound. -/
theorem fiber_zero [HasOpenLift] {l : ℕ}
    (hcorrect : ∀ i, FpCatalogCorrect (p := p) (U i) (A i))
    (hold : ∀ i r, ((U i).rule r).Small l)
    (hnew : ∀ i d j v, (((A i).alt d j).rule v).Small l)
    (G : CostGate D) (N : ℕ)
    (hz : (∏ i, ((U i).weight (c i) : ZMod p)) = 0) :
    (∑ u : Fiber A c, if (fpExtendGate G N).Accept 0 (bill (fun i => (u i).1))
      then ∏ i, ((A i).output.weight (u i).1 : ZMod p) else 0) = 0 := by
  by_cases ha : G.Accept 0 (bill c) ∧ volume θ.q c ≤ N
  · exact (fiber_conservation A hcharge hcorrect hold hnew G N ha.1 ha.2).trans hz
  · exact Finset.sum_eq_zero fun u _ => ite_eq_right (fiber_reject A hcharge G N ha u)

include hcharge in
theorem global_conservation [HasOpenLift] {l : ℕ}
    (hcorrect : ∀ i, FpCatalogCorrect (p := p) (U i) (A i))
    (hold : ∀ i r, ((U i).rule r).Small l)
    (hnew : ∀ i d j v, (((A i).alt d j).rule v).Small l)
    (G : CostGate D) (N : ℕ)
    (budget : Budgeted (fun i => (U i).full) G x 0 θ.q N (fun _ => True)) :
    bundleMod (p := p) (fun i => (U i).full) G x =
      bundleMod (p := p) (fun i => (A i).output.full) (fpExtendGate G N) x := by
  rw [deck_bundleMod, deck_bundleMod, sum_pi_fiber (fun i => (A i).back)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases ha : G.Accept 0 (bill c)
  · rw [ite_eq_left ha]
    by_cases hz : (∏ i, ((U i).weight (c i) : ZMod p)) = 0
    · exact hz.trans (fiber_zero A hcharge hcorrect hold hnew G N hz).symm
    · have hw : (∏ i, (U i).weight (c i)) ≠ 0 := by
        intro he
        apply hz
        rw [← Int.cast_prod, he, Int.cast_zero]
      exact (fiber_conservation A hcharge hcorrect hold hnew G N ha
        (budget.on_deck c ha hw)).symm
  · rw [ite_eq_right ha]
    symm
    exact Finset.sum_eq_zero fun u _ => ite_eq_right
      (fiber_reject A hcharge G N (fun h => ha h.1) u)

include hcharge in
/-- Summing the exact local shrink inequality gives a single-round budget. -/
theorem bound_next [SparseGenus]
    (hshrink : ∀ i d j, 4*θ.a * ((A i).alt d j).mass θ.q ≤
      d.mass θ.q + 4*θ.a*θ.K*d.terms + θ.rate*d.k)
    (G : CostGate D) (N : ℕ) (ht : 4*θ.a*θ.K * ∑ i, b i ≤ N)
    (z : Choices A P)
    (ha : (fpExtendGate G N).Accept 0 (bill (nextTuple A P z))) :
    θ.a * volume θ.q (nextTuple A P z) ≤ N := by
  have hv := ((accept_next A P hcharge G N z).mp ha).2
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => hshrink s.1 (desc P s) (z s))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hl
  rw [sum_mass, sum_terms] at hl
  rw [volume_next]
  exact fp_joint_shrink θ.apos hl hv ht (arity P)

include hcharge in
theorem shrink [HasOpenLift] [SparseGenus]
    (hshrink : ∀ i d j, 4*θ.a * ((A i).alt d j).mass θ.q ≤
      d.mass θ.q + 4*θ.a*θ.K*d.terms + θ.rate*d.k)
    (G : CostGate D) (N : ℕ) (ht : 4*θ.a*θ.K * ∑ i, b i ≤ N)
    (u : Fiber A c)
    (ha : (fpExtendGate G N).Accept 0 (bill (fun i => (u i).1))) :
    θ.a * volume θ.q (fun i => (u i).1) ≤ N := by
  let P i := Classical.choice (exhibit (c i))
  obtain ⟨z, rfl⟩ := (equiv A P).surjective u
  exact bound_next A P hcharge hshrink G N ht z ha

include hcharge in
theorem budgeted [HasOpenLift] [SparseGenus]
    (hshrink : ∀ i d j, 4*θ.a * ((A i).alt d j).mass θ.q ≤
      d.mass θ.q + 4*θ.a*θ.K*d.terms + θ.rate*d.k)
    (G : CostGate D) (N N' : ℕ) (ht : 4*θ.a*θ.K * ∑ i, b i ≤ N)
    (hf : N ≤ θ.a * N') :
    Budgeted (fun i => (A i).output.full) (fpExtendGate G N) x 0 θ.q N'
      (fun e => e = 0) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  have hv := shrink A hcharge hshrink G N ht (c := c)
    (fun i => ⟨(pr i).cfg (u i), rfl⟩) ha
  refine ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) θ.apos, ?_⟩
  let P i := Classical.choice (exhibit (c i))
  let v : Fiber A c := fun i => ⟨(pr i).cfg (u i), rfl⟩
  obtain ⟨z, hz⟩ := (equiv A P).surjective v
  have he := bill_next A P hcharge z
  change bill (fun i => ((equiv A P z) i).1) = _ at he
  rw [hz] at he
  rw [he]
  simp [CostGate.exponent, fpExtendGate, fpTariff]

end FpStep


/- The cooled construction and its integer shrink calculation are adapted from
   TensorDiagonal8, GrammarExpand, at the requested baseline. -/
namespace FpCatalog
variable (θ : Params) {D : Type} {b : ℕ}
    {U : CutDeck b D θ.rate θ.K} {r w Z n : ℕ}

structure AltBounds {d : U.Desc} (a : Alt d) (w : ℕ) : Prop where
  size : a.size ≤ 12*d.size
  heat : ∀ v, a.heat v ≤ θ.K
  small : ∀ v, (a.rule v).Small (1000*(θ.K+1)*w)
  states : ∀ v, Nat.card (a.rule v).state ≤ 2^(1000*(a.heat v+1)*w)
  exp_zero : a.e = 0
  shrink : 4*θ.a * a.mass θ.q ≤ d.mass θ.q + 4*θ.a*θ.K*d.terms + θ.rate*d.k

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*θ.a * (cooled θ d).mass θ.q ≤ d.mass θ.q + 4*θ.a*θ.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass θ.q = ∑ v, θ.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : θ.q * (cooled θ d).mass θ.q ≤ d.mass θ.q + θ.q * θ.K := by
    change θ.q * (Multiset.tab fun v => θ.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (θ.q ^ g v + θ.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos θ.K)
  rw [mul_right_comm (4*θ.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [Params.q, mul_right_comm _ (θ.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : θ.q ≤ d.mass θ.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => θ.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega

theorem cooled_bounds (h : Ready U r Z n) (hw : 2*r ≤ w) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    AltBounds θ (cooled θ d) w where
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := (h.small (d.row v)).mono (by
    calc
      (θ.K+1)*(2*r) ≤ (θ.K+1)*w := Nat.mul_le_mul_left _ hw
      _ ≤ 1000*(θ.K+1)*w := by nlinarith)
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide) ?_)
    have hh : U.heat (d.row v)+1 ≤ 1000*(U.heat (d.row v)-1+1) := by omega
    exact Nat.mul_le_mul hh (by omega : r ≤ w)
  exp_zero := rfl
  shrink := (cooled_shrink θ d hf).trans (Nat.le_add_right _ _)

/-- A fresh branch has no terminal and every vertex has zero heat. -/
def fresh (d : U.Desc) (hd : d.terms = 0)
    (t : Patch.Piece d.k) (hs : ∀ v, (t.rule v).Small (1000*w)) : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := 0
  rule := t.rule
  cheap v := (hs v).wt
  e := 0

theorem fresh_narrow (d : U.Desc) (hd : d.terms = 0)
    (t : Patch.Piece d.k) (hs : ∀ v, (t.rule v).Small (1000*w)) :
    ∀ v, ((fresh θ d hd t hs).rule v).Small (1000*w) := hs

theorem fresh_bounds (d : U.Desc) (hd : d.terms = 0)
    (t : Patch.Piece d.k) (hs : ∀ v, (t.rule v).Small (1000*w)) :
    AltBounds θ (fresh θ d hd t hs) w where
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat _ := Nat.zero_le _
  small v := (hs v).mono (by nlinarith)
  states v := by simpa [fresh] using (hs v).card
  exp_zero := rfl
  shrink := by
    change 4*θ.a * (Multiset.tab fun _ : Fin t.n => θ.q^0).sum ≤ _
    simp only [Multiset.sum_tab, pow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have he : 4*θ.a*(3*d.k) = θ.rate*d.k := by unfold Params.rate; ring
    exact (Nat.mul_le_mul_left _ t.size).trans (he ▸ Nat.le_add_left _ _)

theorem choiceCases (h : Ready U r Z n) (hw : 2*r ≤ w)
    (patch : FpCanExpand p θ.K w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2*w) ∧
      (∀ i, AltBounds θ (a i) w) ∧
      ∀ y, (d.value y : ZMod p) = ∑ i, ((a i).value y : ZMod p) := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled θ d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds θ h hw d hf, fun y => ?_⟩
    change (d.value y : ZMod p) = ∑ _i : Fin 1, (d.value y : ZMod p)
    simp
  push Not at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small w :=
    (h.clean (d.row v) (by have := hf.2 v; omega)).mono hw
  obtain ⟨c,t,hcount,hzero,hsmall,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh θ d hd (t i) (hsmall i), hcount,
    fun i => fresh_bounds θ d hd (t i) (hsmall i), he⟩

structure Correct (U : CutDeck b D θ.rate θ.K)
    (r w Z n : ℕ) (A : U.Catalog (D ⊕ Fin 4)) : Prop where
  ready : Ready U r Z n
  count : ∀ d, A.count d ≤ 2^(2*w)
  alt : ∀ d j, AltBounds θ (A.alt d j) w
  exact : FpCatalogCorrect (p := p) U A
  charge : ∀ d j, A.charge d j = fpTariff d.cost (d.mass θ.q)

/-- Construct the actual single-round Catalog from the patch hypothesis. -/
theorem catalog (h : Ready U r Z n) (hw : 2*r ≤ w)
    (patch : FpCanExpand p θ.K w) :
    ∃ A : U.Catalog (D ⊕ Fin 4), Correct (p := p) θ U r w Z n A := by
  choose c a hc ha he using choiceCases θ h hw patch
  let A : U.Catalog (D ⊕ Fin 4) :=
    ⟨c,a, fun d _ => fpTariff d.cost (d.mass θ.q)⟩
  exact ⟨A, h, hc, ha, ⟨fun d j => (ha d j).exp_zero, he⟩, fun _ _ => rfl⟩

theorem output_tau_zero {A : U.Catalog (D ⊕ Fin 4)}
    (h : Correct (p := p) θ U r w Z n A) (G : CostGate D) (N : ℕ) :
    ∀ v, A.output.full.charge v (fpExtendGate G N).τ = 0 := by
  rintro ⟨⟨t,v⟩,state⟩
  change A.output.charge ⟨t,v⟩ (Sum.inr 1) = 0
  rcases A.charge_cases t v with he | he
  · rw [he, h.charge]
    rfl
  · rw [he]
    rfl

namespace Correct
variable {θ} {A : U.Catalog (D ⊕ Fin 4)}
    (h : Correct (p := p) θ U r w Z n A)
include h

theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12*n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12*(P.d i).size := Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)

theorem tiles (hr : r ≤ w) (hw : 12*θ.K ≤ w) :
    Nat.card A.output.R ≤ 2^(4*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans (((Nat.pow_le_pow_left (by omega) _).trans
      h.ready.vocabulary).trans (Nat.pow_le_pow_right (by decide) hr))
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2*w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ a, L.heat a ≤ t → Nat.card (L.rule a).state ≤ k) :
    Nat.card {a // L.full.heat a ≤ t} ≤ m*k := by
  let e : {a // L.full.heat a ≤ t} ≃
      ((a : {a // L.heat a ≤ t}) × (L.rule a.1).state) := {
    toFun a := ⟨⟨a.1.1,a.2⟩,a.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun a => hs _ a.2)

theorem records (hr : r ≤ w) (hw : 12*θ.K ≤ w) (t : ℕ) :
    Nat.card {a // A.output.full.heat a ≤ t} ≤ 2^((t+1)*(2048*w)) := by
  have hs (a : A.output.R) (ha : A.output.heat a ≤ t) :
      Nat.card (A.output.rule a).state ≤ 2^(1000*(t+1)*w) :=
    ((h.alt a.1.1 a.1.2).states a.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ ha))))
  refine (full_records (h.tiles hr hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem desc_mass (d : U.Desc) : d.mass θ.q ≤ θ.K*θ.q^θ.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, θ.q^θ.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right θ.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small

theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (θ.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small

theorem charge_bound (hz : θ.K*θ.q^θ.K ≤ Z)
    (d : U.Desc) (j : A.J d) (f : D ⊕ Fin 4) :
    |A.charge d j f| ≤ ((θ.K:ℤ)+2)*Z := by
  rw [h.charge]
  cases f with
  | inl f =>
    exact (h.desc_cost d f).trans (by nlinarith)
  | inr f =>
    by_cases hf : f.val = 0
    · simp only [fpTariff, Sum.elim_inr, hf, ite_true]
      rw [abs_of_nonneg (by positivity)]
      have hm : d.mass θ.q ≤ Z := (h.desc_mass d).trans hz
      have hz' : (d.mass θ.q : ℤ) ≤ Z := by exact_mod_cast hm
      exact hz'.trans (by nlinarith)
    · simp only [fpTariff, Sum.elim_inr, ite_eq_right hf, abs_zero]
      positivity

/-- The local Well invariant required to feed the next Reset. -/
theorem well [HasOpenLift] (hr : r ≤ w) (hw : 12*θ.K ≤ w)
    (hz : θ.K*θ.q^θ.K ≤ Z) :
    Well A.output.full θ.K (2048*w) ((θ.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat a := (h.alt a.1.1.1 a.1.1.2).heat a.1.2
  charge a f := by
    change |A.output.charge ⟨a.1.1,a.1.2⟩ f| ≤ _
    rcases A.charge_cases a.1.1 a.1.2 with he | he
    · rw [he]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [he, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hr hw

end Correct
/-- The extended gate preserves every zero-exponent gate invariant. -/
theorem gateOK {A : U.Catalog (D ⊕ Fin 4)}
    (h : Correct (p := p) θ U r w Z n A) {G : CostGate D} {dim S N : ℕ}
    (hg : FpGateOK U.full G dim S) (hN : N ≤ S) :
    FpGateOK A.output.full (fpExtendGate G N) (dim+4) S := by
  let := hg.finite
  refine ⟨inferInstance, ?_, ?_, fun _ => rfl, rfl, output_tau_zero θ h G N⟩
  · simpa only [Nat.card_sum, Nat.card_fin] using Nat.add_le_add_right hg.dimension 4
  · rintro (d | i)
    · exact hg.limit d
    · change |if i.val = 0 then (N:ℤ) else 0| ≤ S
      split
      · simpa using (show (N:ℤ) ≤ S by exact_mod_cast hN)
      · simp
end FpCatalog


/-- A complete single-round interface, with the incoming budget used for values. -/
theorem fp_single_round {θ : Params} {D I : Type} [Fintype I]
    [HasOpenLift] [SparseGenus] {b : I → ℕ}
    {U : ∀ i, CutDeck (b i) D θ.rate θ.K} {r w Z n N N' : ℕ}
    (hready : ∀ i, Ready (U i) r Z n) (hw : 2*r ≤ w)
    (patch : FpCanExpand p θ.K w) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool)
    (budget : Budgeted (fun i => (U i).full) G x 0 θ.q N (fun _ => True))
    (ht : 4*θ.a*θ.K * ∑ i, b i ≤ N) (hf : N ≤ θ.a*N') :
    ∃ A : ∀ i, (U i).Catalog (D ⊕ Fin 4),
      (∀ i, FpCatalog.Correct (p := p) θ (U i) r w Z n (A i)) ∧
      bundleMod (p := p) (fun i => (U i).full) G x =
        bundleMod (p := p) (fun i => (A i).output.full) (fpExtendGate G N) x ∧
      Budgeted (fun i => (A i).output.full) (fpExtendGate G N) x 0 θ.q N'
        (fun e => e = 0) := by
  choose A h using fun i => FpCatalog.catalog θ (hready i) hw patch
  have hcharge i d j := (h i).charge d j
  have hold i a : ((U i).rule a).Small (1000*(θ.K+1)*w) :=
    ((hready i).small a).mono (by
      calc
        (θ.K+1)*(2*r) ≤ (θ.K+1)*w := Nat.mul_le_mul_left _ hw
        _ ≤ 1000*(θ.K+1)*w := by nlinarith)
  have hnew i d j v := ((h i).alt d j).small v
  exact ⟨A, h, FpStep.global_conservation A hcharge (fun i => (h i).exact)
    hold hnew G N budget,
    FpStep.budgeted A hcharge (fun i d j => ((h i).alt d j).shrink) G N N' ht hf⟩

end CharPTensorPrice



