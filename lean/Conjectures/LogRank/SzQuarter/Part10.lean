import Conjectures.LogRank.SzQuarter.Part09

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleModel.Realify
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U H Z J X : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype J] [Fintype X]
  {p i : ℕ} {P S R t : ℝ} {A : Coeff p U H Z} {D : Matrix H J ℂ}
  {v : Fin p → U → ℂ}

def packedTerm (A : Coeff p U H Z) (D : Matrix H J ℂ) (v : Fin p → U → ℂ)
    (t : ℝ) (i : ℕ) (s : Finset (Fin p)) (w : Packed U p → ℝ) : Matrix (RealSpace Z) J ℝ :=
  (p.choose i : ℝ) • ((scalarCoord _ ⬝ᵥ w)^i •
    observe (((t^(p-i):ℝ):ℂ) • partialMap A s v) D (slotValues w ∘ free s))

omit [Fintype Z] in
lemma packed_line (A : Coeff p U H Z) (D : Matrix H J ℂ) (v : Fin p → U → ℂ)
    (t : ℝ) (w : Packed U p → ℝ) (a : ℝ) :
    packedEvaluation A D (packPoint t v + a • w) =
      ∑ is ∈ range (p+1) ×ˢ (univ : Finset (Fin p)).powerset,
        a^(is.1+is.2.card) • packedTerm A D v t is.1 is.2 w := by
  rw [packedEvaluation, dotProduct_add, packPoint_scalar, dotProduct_smul, smul_eq_mul, add_comm t, add_pow, observe_line, Finset.sum_smul, Finset.sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [packedTerm, observe_scale, smul_smul, mul_pow, pow_add]
  congr 1
  ring

def slotFactor (p : ℕ) := 2*(4*(p+1:ℝ))

def realFactor (p : ℕ) := (p+1:ℝ)*2^p*2^p

lemma slotFactor_ge (p : ℕ) : 2 ≤ slotFactor p := by
  unfold slotFactor
  linarith only [Nat.cast_nonneg (α := ℝ) p]

lemma realFactor_ge (p : ℕ) : 1 ≤ realFactor p := by
  have hp : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by simp) hp) hp

lemma packedTerm_bound (h : Directions A P S t v) (ha : Op (canonical A) (P*S^p))
    (hD : COp D R) (hp : 0 ≤ P) (hs : 1 ≤ S) (hi : i ≤ p) (s : Finset (Fin p)) :
    Rep (i+s.card) (packedTerm A D v t i s)
      ((2^p*P*R)*(slotFactor p*S)^(i+s.card)) := by
  have hb := h.paid ha hp hs hi s
  have hw := observe_rep hb hD (fun j => readSlot_op U (free s j))
  have hc := hw.scalePower (scalarCoord_norm _) (rfl : i+s.card=i+s.card)
  have hf := hc.scale (show 0 ≤ (p.choose i : ℝ) by positivity)
  apply hf.mono
  change (p.choose i:ℝ) * (2^i * (P*S^(i+s.card) * (slotFactor p ^ s.card * R))) ≤ _
  have ht := slotFactor_ge p
  have hr := hD.nn
  calc
    _ ≤ 2^p * (slotFactor p^i * (P*S^(i+s.card) * (slotFactor p ^ s.card * R))) :=
      mul_le_mul (choose_bound _ _) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) ht _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_add (slotFactor p)]; ring

lemma packed_caps {B : Coeff (p+p) (Packed U p) J (RealSpace Z)}
    (hB : ∀ w, atPower B w = packedEvaluation A D w)
    (h : Directions A P S t v) (ha : Op (canonical A) (P*S^p))
    (hD : COp D R) (hp : 0 ≤ P) (hs : 1 ≤ S) :
    Caps B (packPoint t v) (realFactor p*P*R) (slotFactor p*S) := by
  intro k hk
  let s := range (p+1) ×ˢ (univ : Finset (Fin p)).powerset
  have he : realFactor p*P*R*(slotFactor p*S)^k =
      s.card * ((2^p*P*R)*(slotFactor p*S)^k) := by
    simp only [s,card_product,card_range,card_powerset,card_univ,Fintype.card_fin,realFactor]
    push_cast
    ring
  have ht := slotFactor_ge p
  have hr := hD.nn
  rw [he]
  apply jet_estimate_count (s := s) (d := fun is => is.1 + is.2.card)
    (F := fun is => packedTerm A D v t is.1 is.2)
    (fun w a => (hB _).trans (packed_line A D v t w a)) hk (by positivity)
  rintro ⟨i,s⟩ hi rfl
  exact packedTerm_bound h ha hD hp hs (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).1)) _

lemma packed_card (U : Type) [Fintype U] (p : ℕ) :
    (Fintype.card (Packed U p):ℝ) = p*(2*Fintype.card U)+1 := by
  simp [Packed, RealSpace, Fintype.card_sigma, two_mul]

theorem Accepted.expressed {μ : Law X} {z : X → Word U p → ℂ} {y : X → J → ℝ}
    (h : ∀ x, 0 < μ x → Accepted A P S (z x)) (ha : Op (canonical A) (P*S^p))
    (hD : COp D R) (hp : 0 ≤ P) (hs : 1 ≤ S) (hy : Bdd μ y 1) :
    Expressed μ (p+p) (fun x => encode (cslice (canonical A) (z x) *ᵥ (D *ᵥ lift (y x))))
      (p*(2*Fintype.card U)+1) (Fintype.card J) (realFactor p*P*R) (slotFactor p*S) := by
  obtain ⟨B,_,hB⟩ := packed_rep ha hD
  unfold Accepted at h
  choose t v ht using h
  let u := fun x => if hx : 0 < μ x then packPoint (t x hx) (v x hx) else 0
  refine ⟨Packed U p,J,inferInstance,inferInstance,B,u,y,(packed_card U p).le,le_rfl,?_,hy,?_⟩
  · intro x hx
    simp only [u,dite_eq_left hx]
    exact packPoint_unit (ht x hx).1
  · intro x hx
    simp only [u,dite_eq_left hx]
    refine ⟨packed_caps hB (ht x hx).1 ha hD hp hs,?_⟩
    rw [hB, packed_value, (ht x hx).2]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Gauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U V Z I : Type} [Fintype U] [Fintype V] [Fintype Z] [Fintype I]
  {R D H m n : ℝ}

def GaugeSize (M : Gauge U) (R m : ℝ) : Prop :=
  (Fintype.card M.J:ℝ) ≤ m ∧ ∀ j, Op (M.B j) R

lemma GaugeSize.mono {M : Gauge U} (h : GaugeSize M R m) (hr : R ≤ D) (hm : m ≤ n) :
    GaugeSize M D n := ⟨h.1.trans hm,fun j => (h.2 j).mono hr⟩

lemma GaugeSize.cost {M : Gauge U} (h : GaugeSize M R m) (hm : log (2+m) ≤ n) :
    M.cost R n := ⟨(log_le_log (by positivity) (add_le_add_right h.1 _)).trans hm,
      fun j => (h.2 j).bound⟩

lemma gauge_lift {M : Gauge U} {u : U → ℝ} : M.admC (lift u) ↔ M.adm u := by
  simp only [Gauge.admC,Gauge.adm,cnorm_lift,mul_lift]

lemma gauge_scale {M : Gauge U} {u : U → ℂ} (h : M.admC u) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    M.admC (c • u) := by
  constructor
  · rw [cnorm_smul]
    exact (mul_le_of_le_one_left (cnorm_nn _) hc).trans h.1
  intro j
  rw [Matrix.mulVec_smul, cnorm_smul]
  exact (mul_le_of_le_one_left (cnorm_nn _) hc).trans (h.2 j)

lemma gauge_zero (M : Gauge U) : M.admC 0 := by simp [Gauge.admC,cnorm_zero]

def gaugeMerge (M N : Gauge U) : Gauge U where
  J := M.J ⊕ N.J
  E := Sum.elim M.E N.E
  ran j := by cases j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  B := Sum.rec M.B N.B

lemma gaugeMerge_size {M N : Gauge U} (hm : GaugeSize M R m) (hn : GaugeSize N R n) :
    GaugeSize (gaugeMerge M N) R (m+n) := by
  constructor
  · change (Fintype.card (M.J ⊕ N.J):ℝ) ≤ _
    simpa only [Fintype.card_sum,Nat.cast_add] using add_le_add hm.1 hn.1
  · rintro (j|j)
    · exact hm.2 j
    · exact hn.2 j

lemma gaugeMerge_adm {M N : Gauge U} {u : U → ℝ} (hm : M.adm u) (hn : N.adm u) :
    (gaugeMerge M N).adm u := by
  refine ⟨hm.1,?_⟩
  rintro (j|j)
  · exact hm.2 j
  · exact hn.2 j

lemma gaugeMerge_admC {M N : Gauge U} {u : U → ℂ} (h : (gaugeMerge M N).admC u) :
    M.admC u ∧ N.admC u :=
  ⟨⟨h.1,fun j => h.2 (.inl j)⟩,⟨h.1,fun j => h.2 (.inr j)⟩⟩

def gaugeFamily (M : I → Gauge U) : Gauge U where
  J := Σ i, (M i).J
  E := fun j => (M j.1).E j.2
  B := fun j => (M j.1).B j.2

lemma gaugeFamily_size {M : I → Gauge U} (hm : ∀ i, GaugeSize (M i) R m) :
    GaugeSize (gaugeFamily M) R (Fintype.card I*m) := by
  refine ⟨?_,fun j => (hm j.1).2 j.2⟩
  change (Fintype.card (Σ i, (M i).J):ℝ) ≤ _
  simp only [Fintype.card_sigma,Nat.cast_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => (hm i).1)

lemma gaugeFamily_adm {M : I → Gauge U} {u : U → ℝ}
    (hu : vnorm u ≤ 1) (h : ∀ i, (M i).adm u) : (gaugeFamily M).adm u :=
  ⟨hu,fun j => (h j.1).2 j.2⟩

lemma gaugeFamily_admC {M : I → Gauge U} {u : U → ℂ}
    (h : (gaugeFamily M).admC u) (i : I) : (M i).admC u :=
  ⟨h.1,fun j => h.2 ⟨i,j⟩⟩

def gaugeOne (A : Matrix Z U ℝ) (H : ℝ) : Gauge U where
  J := Unit
  E := fun _ => Z
  B := fun _ => H⁻¹ • A

lemma Op.divide {A : Matrix Z U ℝ} (h : Op A R) (hh : 1 ≤ H) : Op (H⁻¹ • A) R :=
  (h.scale (inv_nonneg.mpr (zero_le_one.trans hh))).mono
    (mul_le_of_le_one_left h.nn (inv_le_one_of_one_le₀ hh))

lemma gaugeOne_size {A : Matrix Z U ℝ} (h : Op A R) (hh : 1 ≤ H) :
    GaugeSize (gaugeOne A H) R 1 :=
  ⟨by change (Fintype.card Unit:ℝ) ≤ 1; simp,fun _ => h.divide hh⟩

lemma gaugeOne_adm {A : Matrix Z U ℝ} {u : U → ℝ}
    (hu : vnorm u ≤ 1) (hh : 0 < H) (ha : vnorm (A *ᵥ u) ≤ H) : (gaugeOne A H).adm u := by
  refine ⟨hu,fun _ => ?_⟩
  change vnorm ((H⁻¹ • A) *ᵥ u) ≤ 1
  rw [smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hh)]
  exact (inv_mul_le_iff₀ hh).mpr (by simpa using ha)

lemma gaugeOne_admC {A : Matrix Z U ℝ} {u : U → ℂ} (hh : 0 < H) (h : (gaugeOne A H).admC u) :
    cnorm (opC A u) ≤ H := by
  have ht : cnorm (opC (H⁻¹ • A) u) ≤ 1 := h.2 ()
  rw [opC_scale,cnorm_real_smul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh,mul_one] at ht
  exact ht

def gaugePull (M : Gauge U) (B : Matrix U V ℝ) : Gauge V where
  J := M.J
  E := M.E
  B := fun j => M.B j * B

lemma gaugePull_size {M : Gauge U} {B : Matrix U V ℝ} (h : GaugeSize M R m) (hb : Op B D) :
    GaugeSize (gaugePull M B) (R*D) m :=
  ⟨h.1,fun j : M.J => (h.2 j).comp hb⟩

lemma gaugePull_adm {M : Gauge U} {B : Matrix U V ℝ} {v : V → ℝ}
    (hv : vnorm v ≤ 1) (h : M.adm (B *ᵥ v)) : (gaugePull M B).adm v := by
  refine ⟨hv,fun j : M.J => ?_⟩
  change vnorm ((M.B j * B) *ᵥ v) ≤ 1
  rw [← mulVec_mulVec]
  exact h.2 j

lemma gaugePull_admC {M : Gauge U} {B : Matrix U V ℝ} {v : V → ℂ}
    (hb : Op B 1) (h : (gaugePull M B).admC v) : M.admC (opC B v) := by
  refine ⟨(hb.lift.eval h.1).trans (by norm_num),fun j => ?_⟩
  change cnorm (opC (M.B j) (opC B v)) ≤ 1
  rw [← opC_mul]
  exact h.2 j

lemma gauge_real_op {A : Matrix Z U ℝ} (h : COp (A.map Complex.ofReal) R) : Op A R := by
  exact h.re

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.PencilGauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {U V Z : Type} [Fintype U] [Fintype V] [Fintype Z]
  {H K D R a C M : ℝ} {L : ℕ}

def fixRight (U : Type) (v : V → ℝ) : Matrix (U × V) U ℝ :=
  Matrix.of fun i j => if i.1 = j then v i.2 else 0

omit [Fintype V] in
lemma fixRight_apply (u : U → ℝ) (v : V → ℝ) :
    fixRight U v *ᵥ u = prodVec u v := by
  funext i
  simp [fixRight,mulVec_apply,dotProduct,prodVec,mul_comm]

omit [Fintype V] in
lemma fixRight_applyC (u : U → ℂ) (v : V → ℝ) :
    opC (fixRight U v) u = pair u (lift v) := by
  funext i
  simp [opC,fixRight,mulVec_apply,dotProduct,pair,lift,mul_comm,apply_ite Complex.ofReal]

lemma fixRight_op {v : V → ℝ} (hv : vnorm v ≤ 1) (U : Type) [Fintype U] :
    Op (fixRight U v) 1 := by
  refine ⟨zero_le_one,fun u => ?_⟩
  rw [fixRight_apply, one_mul, vnorm_prod]
  exact mul_le_of_le_one_right (vnorm_nn _) hv

structure TestsPencil (N : Gauge U) (A : Matrix Z (U × V) ℝ) (H M : ℝ) : Prop where
  actual : ∀ u, vnorm u ≤ 1 → Op (slice A u) H → N.adm u
  accepted : ∀ u, N.admC u → COp (cslice A u) (M*H)

lemma TestsPencil.real {N : Gauge U} {A : Matrix Z (U × V) ℝ}
    (h : TestsPencil N A H M) {u : U → ℝ} (hu : N.adm u) : Op (slice A u) (M*H) := by
  have hc := h.accepted _ (gauge_lift.mpr hu)
  rw [cslice_lift] at hc
  exact gauge_real_op hc

lemma pencil_gauge (hcov : Cover C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card U:ℝ) ≤ K^D) (hV : (Fintype.card V:ℝ) ≤ K^D)
    (hZ : (Fintype.card Z:ℝ) ≤ K^D) {A : Matrix Z (U × V) ℝ} (hA : Op A R)
    (hH : 1 ≤ H) :
    ∃ N : Gauge U, GaugeSize N R (exp (K^a)) ∧ TestsPencil N A H (multiplier C D a) := by
  have hHp := zero_lt_one.trans_le hH
  obtain ⟨s,hs,hv,h⟩ := hcov hK hD hR ha ha' hlarge hU hV hZ _ (hA.divide hH).bound
  let N : Gauge U := {
    J := s
    E := fun _ => Z
    B := fun j => (H⁻¹ • A) * fixRight U j.val
  }
  refine ⟨N,⟨?_,fun j : s => (hA.divide hH).on_right (fixRight_op (hv _ j.property) U)⟩,
    ⟨?_,?_⟩⟩
  · change (Fintype.card s:ℝ) ≤ _
    rwa [Fintype.card_coe]
  · intro u hu hslice
    refine ⟨hu,fun j : s => ?_⟩
    change vnorm (((H⁻¹ • A) * fixRight U j.val) *ᵥ u) ≤ 1
    rw [← mulVec_mulVec, fixRight_apply, smul_mulVec, vnorm_scale, ← slice_apply,
      abs_of_pos (inv_pos.mpr hHp),inv_mul_le_iff₀ hHp]
    exact hslice.eval (hv _ j.property)
  · intro u hu
    have hc (v : V → ℝ) (hvs : v ∈ s) :
        cnorm ((H⁻¹ • A).map Complex.ofReal *ᵥ productPair u (lift v)) ≤ 4 := by
      have ht : cnorm (opC ((H⁻¹ • A) * fixRight U v) u) ≤ 1 := hu.2 ⟨v,hvs⟩
      rw [opC_mul, fixRight_applyC] at ht
      exact ht.trans (by norm_num)
    refine ⟨mul_nonneg (exp_pos _).le hHp.le, fun v => ?_⟩
    have ht : cnorm (opC (H⁻¹ • A) (pair u v)) ≤ multiplier C D a * cnorm v :=
      h u hu.1 hc v
    rw [opC_scale, cnorm_real_smul, abs_of_pos (inv_pos.mpr hHp), inv_mul_le_iff₀ hHp] at ht
    rw [cslice_apply, mul_comm _ H, mul_assoc]
    exact ht

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.PencilSlots
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U V H Z : Type} [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {p : ℕ} {A : Coeff p U H Z} {u : U → ℝ} {R P S : ℝ}

omit [Fintype V] in
lemma opC_push (e : U ≃ V) (u : U → ℂ) (v : V) :
    opC (push e) u v = u (e.symm v) := by
  simp [opC, mulVec_apply,dotProduct,push,← e.eq_symm_apply,apply_ite Complex.ofReal]

def splitWord (U : Type) (s : Finset (Fin p)) :
    Word U p ≃ Word U s.card × Word U (p-s.card) :=
  (Equiv.arrowCongr (slots s).symm (Equiv.refl U)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))

def splitRight (U V : Type) (s : Finset (Fin p)) :
    Word U p × V ≃ Word U s.card × (Word U (p-s.card) × V) :=
  ((splitWord U s).prodCongr (Equiv.refl V)).trans (Equiv.prodAssoc _ _ _)

omit [Fintype U] [Fintype V] in
lemma splitRight_apply (s : Finset (Fin p)) (w : Word U p) (v : V) :
    splitRight U V s (w,v) = (w ∘ free s,w ∘ frozen s,v) := rfl

omit [Fintype U] in
lemma cword_split (s : Finset (Fin p)) (x : Fin p → U → ℂ) (w : Word U p) :
    cword x w = cword (x ∘ free s) (w ∘ free s) *
      cword (x ∘ frozen s) (w ∘ frozen s) := by
  rw [cword_apply, ← Equiv.prod_comp (slots s), Fintype.prod_sum_type, mul_comm]
  rfl

lemma splitRight_value (s : Finset (Fin p)) (x : Fin p → U → ℂ) (v : V → ℂ) :
    opC (push (splitRight U V s)) (pair (cword x) v) =
      pair (cword (x ∘ free s)) (pair (cword (x ∘ frozen s)) v) := by
  funext z
  obtain ⟨⟨w,j⟩,rfl⟩ := (splitRight U V s).surjective z
  rw [opC_push, Equiv.symm_apply_apply, splitRight_apply]
  change cword x w * v j = _
  rw [cword_split s x, mul_assoc]
  rfl

def slotPencil (A : Coeff p U H Z) (s : Finset (Fin p)) :
    Matrix (Word U s.card × Z) (Word U p × (Word U s.card × H)) ℝ :=
  ((1 : Mat (Word U s.card)) ⊗ₖ pop (ScaleModel.canonical A) (card_sub s)) *
    push (splitRight U (Word U s.card × H) s)

lemma slotPencil_bound (h : Op (canonical A) R) (s : Finset (Fin p)) :
    Op (slotPencil A s) R := by
  unfold slotPencil
  apply Op.on_right _ (Op.push (splitRight _ _ _).injective)
  simpa only [one_mul] using (Op.one (Word U s.card)).kron (h.pop (card_sub s))

omit [Fintype Z] in
lemma slotPencil_apply (A : Coeff p U H Z) (s : Finset (Fin p))
    (x : Fin p → U → ℂ) (v : Word U s.card × H → ℂ) :
    cslice (slotPencil A s) (cword x) *ᵥ v =
      pair (cword (x ∘ free s)) (partialMap A s x *ᵥ v) := by
  rw [slotPencil, cslice_apply,opC_mul,splitRight_value,opC_kron,opC_one,partialMap,cslice_apply]

lemma slotPencil_scaled (A : Coeff p U H Z) (s : Finset (Fin p))
    (x : Fin p → U → ℂ) (v : Word U s.card × H → ℂ) (c : ℂ) :
    cnorm (cslice (slotPencil A s) (c • cword x) *ᵥ v) =
      cnorm (cword (x ∘ free s)) * cnorm ((c • partialMap A s x) *ᵥ v) := by
  rw [cslice_scale,smul_mulVec,slotPencil_apply,cnorm_smul,cnorm_pair,
    smul_mulVec,cnorm_smul,mul_left_comm]

lemma Op.unscale {A : Matrix Z U ℝ} {t : ℝ} (h : Op (t • A) R) (ht : 1 ≤ t) : Op A R := by
  refine ⟨h.nn,fun v => ?_⟩
  have hv := h.apply v
  rw [smul_mulVec, vnorm_scale, abs_of_nonneg (zero_le_one.trans ht)] at hv
  exact (le_mul_of_one_le_left (vnorm_nn _) ht).trans hv

lemma Caps.slot (h : Caps A u P S) (s : Finset (Fin p)) :
    Op (atPower (pop (ScaleModel.canonical A) (card_sub s)) u) (P*S^s.card) := by
  have hs : s.card ≤ p := by simpa using s.card_le_univ
  have hh := h s.card hs
  rw [jet_eq _ _ hs] at hh
  exact hh.unscale (by exact_mod_cast Nat.choose_pos hs)

lemma Caps.slotPencil (h : Caps A u P S) (hu : vnorm u ≤ 1) (s : Finset (Fin p)) :
    Op (slice (ScaleModel.slotPencil A s) (power p u)) (P*S^s.card) := by
  apply gauge_real_op
  rw [← cslice_lift,lift_power]
  refine ⟨(h.slot s).nn,fun v => ?_⟩
  rw [slotPencil_apply, cnorm_pair]
  refine le_trans (mul_le_of_le_one_left (cnorm_nn _)
    (cword_unit fun _ => by simpa only [Function.comp_apply, cnorm_lift] using hu)) ?_
  have he : partialMap A s (fun _ => lift u) =
      (atPower (pop (ScaleModel.canonical A) (card_sub s)) u).map Complex.ofReal := by
    rw [atPower, ← cslice_lift, lift_power]
    rfl
  rw [he]
  exact (h.slot s).lift.apply _

lemma slotPencil_recover {s : Finset (Fin p)} {c : ℂ} {x : Fin p → U → ℂ}
    (h : COp (cslice (slotPencil A s) (c • cword x)) R)
    (hx : ∀ i, cnorm (x i) = 1) : COp (c • partialMap A s x) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have hv := h.apply v
  simpa only [slotPencil_scaled,cword_norm,Function.comp_apply,hx,prod_const_one,one_mul] using hv

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.SlotGauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {p : ℕ}
  {A : Coeff p U H Z} {z : Word U p → ℂ} {v : Fin p → U → ℂ}
  {a K D R C P S M : ℝ} {L : ℕ}

def ProductWord (z : Word U p → ℂ) : Prop :=
  ∃ (c : ℝ) (v : Fin p → U → ℂ), 0 ≤ c ∧ z = (c:ℂ) • cword v

omit [Fintype U] in
lemma ProductWord.cword (v : Fin p → U → ℂ) : ProductWord (ScaleModel.cword v) :=
  ⟨1,v,zero_le_one,by simp⟩

omit [Fintype U] in
lemma ProductWord.scale (h : ProductWord z) (ha : 0 ≤ a) : ProductWord ((a:ℂ) • z) := by
  obtain ⟨c,v,hc,rfl⟩ := h
  exact ⟨a*c,v,mul_nonneg ha hc,by rw [smul_smul,Complex.ofReal_mul]⟩

lemma productWord_unit (h : ProductWord z) (hz : z ≠ 0) :
    ∃ v : Fin p → U → ℂ, (∀ i, cnorm (v i) = 1) ∧ z = (cnorm z:ℂ) • cword v := by
  obtain ⟨c,v,hc,rfl⟩ := h
  have hh : ∏ i, cnorm (v i) ≠ 0 := by
    rw [← cword_norm]
    intro he
    have hy : cword v = 0 := cnorm_eq_zero.mp he
    exact hz (by rw [hy,smul_zero])
  let u := fun i => (cnorm (v i) : ℂ)⁻¹ • v i
  refine ⟨u,fun i => ?_,?_⟩
  · unfold u
    rw [cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)]
    exact inv_mul_cancel₀ (prod_ne_zero_iff.mp hh i (mem_univ _))
  · rw [cnorm_real_smul,abs_of_nonneg hc,cword_norm]
    have hu : cword u = ((∏ i, cnorm (v i) : ℝ):ℂ)⁻¹ • cword v := by
      funext w
      simp only [cword_apply, u, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_inv_distrib,
        Complex.ofReal_prod]
    rw [hu,smul_smul,Complex.ofReal_mul,mul_inv_cancel_right₀ (by exact_mod_cast hh)]

lemma accepted_of_slotBounds (hp : 1 ≤ p) (hP : 0 ≤ P) (hs : 0 ≤ S)
    (h : ProductWord z) (hz : cnorm z ≤ 1)
    (he : ∀ s : Finset (Fin p), COp (cslice (slotPencil A s) z) (P*S^s.card)) :
    Accepted A P S z := by
  by_cases hn : z = 0
  · refine ⟨0,0,⟨le_rfl,zero_le_one,fun i => by simp [cnorm_zero],fun s => ?_⟩,?_⟩
    · rw [zero_pow (by omega : p ≠ 0), Complex.ofReal_zero, zero_smul]
      exact (COp.zero _ _).mono (by positivity)
    · rw [zero_pow (by omega : p ≠ 0), Complex.ofReal_zero, zero_smul, hn]
  obtain ⟨v,hv,hh⟩ := productWord_unit h hn
  let t := (cnorm z)^((p:ℝ)⁻¹)
  have ht : t^p = cnorm z := rpow_inv_natCast_pow (cnorm_nn _) (by omega)
  refine ⟨t,v,⟨rpow_nonneg (cnorm_nn _) _,rpow_le_one (cnorm_nn _) hz (by positivity),
    fun i => (hv i).le,fun s => ?_⟩, by rw [ht,← hh]⟩
  rw [ht]
  exact slotPencil_recover (by rw [← hh]; exact he s) hv

structure TestsSlots (N : Gauge (Word U p)) (A : Coeff p U H Z) (P S M : ℝ) : Prop where
  actual : ∀ u, vnorm u ≤ 1 → Caps A u P S → N.adm (power p u)
  accepted : ∀ z, N.admC z → ProductWord z → Accepted A (M*P) S z

lemma slot_gauge (hcov : Cover C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card (Word U p):ℝ) ≤ K^D)
    (hH : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card H ≤ K^D)
    (hZ : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card Z ≤ K^D)
    (hp : 1 ≤ p) (hP : 1 ≤ P) (hS : 1 ≤ S) (hA : Op (canonical A) R) :
    ∃ N : Gauge (Word U p), GaugeSize N R (2^p * exp (K^a)) ∧
      TestsSlots N A P S (multiplier C D a) := by
  have hf (s : Finset (Fin p)) :
      ∃ N : Gauge (Word U p), GaugeSize N R (exp (K^a)) ∧
        TestsPencil N (slotPencil A s) (P*S^s.card) (multiplier C D a) := by
    have hi : s.card ≤ p := by simpa using s.card_le_univ
    exact pencil_gauge hcov hK hD hR ha ha' hlarge hU
      (by simpa only [Fintype.card_prod,Nat.cast_mul] using hH _ hi)
      (by simpa only [Fintype.card_prod,Nat.cast_mul] using hZ _ hi)
      (slotPencil_bound hA _) (one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hS))
  choose N hn ht using hf
  refine ⟨gaugeFamily N,?_,⟨?_,?_⟩⟩
  · simpa only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
      gaugeFamily_size hn
  · intro u hu hc
    have hu' : vnorm (power p u) ≤ 1 := by
      rw [power_norm]
      exact pow_le_one₀ (vnorm_nn _) hu
    exact gaugeFamily_adm hu' fun s => (ht s).actual _ hu' (hc.slotPencil hu s)
  · intro z hz hprod
    refine accepted_of_slotBounds hp (mul_nonneg (exp_pos _).le (zero_le_one.trans hP))
      (zero_le_one.trans hS) hprod hz.1 (fun s => ?_)
    rw [mul_assoc]
    exact (ht s).accepted _ (gaugeFamily_admC hz s)

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.GroupGauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {U V G H Z : Type} [Fintype U] [Fintype V] [Fintype G] [Fintype H] [Fintype Z]
  {p : ℕ} {R P S M B m a K D C : ℝ} {L : ℕ}

def rightGauge (N : Gauge U) (G : Type) [Fintype G] : Gauge (U × G) where
  J := N.J
  E := fun j => N.E j × G
  B := fun j => N.B j ⊗ₖ (1 : Mat G)

lemma rightGauge_size {N : Gauge U} (hn : GaugeSize N R m) (G : Type) [Fintype G] :
    GaugeSize (rightGauge N G) R m := by
  refine ⟨hn.1,fun j : N.J => ?_⟩
  have h := (hn.2 j).kron (Op.one G)
  rw [mul_one] at h
  exact h

lemma rightGauge_adm {N : Gauge U} {u : U → ℝ} {g : G → ℝ}
    (hu : N.adm u) (hg : vnorm g ≤ 1) : (rightGauge N G).adm (prodVec u g) := by
  refine ⟨?_,fun j : N.J => ?_⟩
  · rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hg).trans hu.1
  · change vnorm ((N.B j ⊗ₖ (1 : Mat G)) *ᵥ prodVec u g) ≤ 1
    rw [kron_prodVec,one_mulVec,vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hg).trans (hu.2 j)

lemma rightGauge_admC {N : Gauge U} {u : U → ℂ} {g : G → ℂ}
    (h : (rightGauge N G).admC (pair u g)) : N.admC ((cnorm g:ℂ) • u) := by
  constructor
  · rw [cnorm_real_smul,abs_of_nonneg (cnorm_nn _), mul_comm, ← cnorm_pair]
    exact h.1
  intro j
  have ht : cnorm (opC (N.B j ⊗ₖ (1 : Mat G)) (pair u g)) ≤ 1 := h.2 j
  rw [opC_kron,opC_one,cnorm_pair] at ht
  rw [Matrix.mulVec_smul,cnorm_real_smul,abs_of_nonneg (cnorm_nn _),mul_comm]
  exact ht

def groupPerm (U G H : Type) : (U × G) × H ≃ U × (H × G) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl U).prodCongr (Equiv.prodComm G H))

def grouped (A : Matrix Z (U × (H × G)) ℝ) : Matrix Z ((U × G) × H) ℝ :=
  A * push (groupPerm U G H)

lemma Op.grouped {A : Matrix Z (U × (H × G)) ℝ} (ha : Op A R) :
    Op (ScaleModel.grouped A) R := ha.on_right (Op.push (groupPerm _ _ _).injective)

omit [Fintype Z] in
lemma grouped_apply (A : Matrix Z (U × (H × G)) ℝ) (u : U → ℝ) (v : H → ℝ) (g : G → ℝ) :
    slice (grouped A) (prodVec u g) *ᵥ v = slice A u *ᵥ prodVec v g := by
  rw [grouped, slice_apply, slice_apply, ← mulVec_mulVec]
  congr 1
  funext i
  rw [push_apply]
  change u i.1 * g i.2.2 * v i.2.1 = u i.1 * (v i.2.1 * g i.2.2)
  ring

omit [Fintype Z] in
lemma grouped_applyC (A : Matrix Z (U × (H × G)) ℝ) (u : U → ℂ) (v : H → ℂ) (g : G → ℂ) :
    cslice (grouped A) (pair u g) *ᵥ v = cslice A u *ᵥ pair v g := by
  rw [grouped, cslice_apply, cslice_apply, opC_mul]
  congr 1
  funext i
  rw [opC_push]
  change u i.1 * g i.2.2 * v i.2.1 = u i.1 * (v i.2.1 * g i.2.2)
  ring

def PurePair (z : Word U p × G → ℂ) : Prop :=
  ∃ (u : Word U p → ℂ) (g : G → ℂ), ProductWord u ∧ z = pair u g

omit [Fintype U] [Fintype G] in
lemma PurePair.scale {z : Word U p × G → ℂ} (h : PurePair z) (ha : 0 ≤ a) :
    PurePair ((a:ℂ) • z) := by
  obtain ⟨u,g,hp,rfl⟩ := h
  exact ⟨_,g,hp.scale ha,(pair_scale_left _ _ _).symm⟩

lemma cnorm_direction (g : G → ℂ) :
    ∃ g' : G → ℂ, cnorm g' ≤ 1 ∧ g = (cnorm g:ℂ) • g' := by
  by_cases hz : cnorm g = 0
  · exact ⟨0,by rw [cnorm_zero]; norm_num,by rw [cnorm_eq_zero.mp hz,smul_zero]⟩
  refine ⟨(cnorm g:ℂ)⁻¹ • g, ?_, ?_⟩
  · rw [cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _),
      inv_mul_cancel₀ hz]
  · rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hz),one_smul]

lemma purePair_accepted {A : Coeff p U H Z} {N : Gauge (Word U p)}
    (hn : TestsSlots N A P S M) {z : Word U p × G → ℂ}
    (h : (rightGauge N G).admC z) (hz : PurePair z) :
    ∃ (u : Word U p → ℂ) (g : G → ℂ),
      Accepted A (M*P) S u ∧ cnorm g ≤ 1 ∧ z = pair u g := by
  obtain ⟨u,g,hp,rfl⟩ := hz
  obtain ⟨w, hw, he⟩ := cnorm_direction g
  refine ⟨_, w, hn.accepted _ (rightGauge_admC h) (hp.scale (cnorm_nn _)),hw,?_⟩
  rw [pair_scale_left]
  conv_lhs => rhs; rw [he]
  ext i
  simp [pair,mul_left_comm]

variable {A : Coeff p U (H × G) Z}

structure AcceptedGroup (A : Coeff p U (H × G) Z) (P S B : ℝ)
    (z : Word U p × G → ℂ) : Prop where
  decomp : ∃ (u : Word U p → ℂ) (g : G → ℂ),
    Accepted A P S u ∧ cnorm g ≤ 1 ∧ z = pair u g
  value : COp (cslice (grouped (canonical A)) z) B

structure TestsGroup (N : Gauge (Word U p × G)) (A : Coeff p U (H × G) Z)
    (P S B M : ℝ) : Prop where
  actual : ∀ u g, vnorm u ≤ 1 → vnorm g ≤ 1 → Caps A u P S →
    Op (slice (grouped (canonical A)) (prodVec (power p u) g)) B →
      N.adm (prodVec (power p u) g)
  accepted : ∀ z, N.admC z → PurePair z → AcceptedGroup A (M*P) S (M*B) z

lemma group_gauge (hcov : Cover C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card (Word U p):ℝ) ≤ K^D)
    (hH : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card (H × G) ≤ K^D)
    (hZ : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card Z ≤ K^D)
    (hG : (Fintype.card (Word U p × G) : ℝ) ≤ K^D)
    (hH' : (Fintype.card H:ℝ) ≤ K^D)
    (hp : 1 ≤ p) (hP : 1 ≤ P) (hS : 1 ≤ S) (hB : 1 ≤ B) (hA : Op (canonical A) R) :
    ∃ N : Gauge (Word U p × G), GaugeSize N R ((2^p+1) * exp (K^a)) ∧
      TestsGroup N A P S B (multiplier C D a) := by
  obtain ⟨N,hN,hslot⟩ := slot_gauge hcov hK hD hR ha ha' hlarge hU hH hZ hp hP hS hA
  have hZ' : (Fintype.card Z:ℝ) ≤ K^D := by
    simpa [Word,Fintype.card_fun] using hZ 0 (Nat.zero_le _)
  obtain ⟨T,hT,hgroup⟩ := pencil_gauge hcov hK hD hR ha ha' hlarge hG hH' hZ'
    hA.grouped hB
  refine ⟨gaugeMerge (rightGauge N G) T, ?_,⟨?_,?_⟩⟩
  · rw [add_mul,one_mul]
    exact gaugeMerge_size (rightGauge_size hN G) hT
  · intro u g hu hg hc hv
    have hh := rightGauge_adm (hslot.actual u hu hc) hg
    exact gaugeMerge_adm hh (hgroup.actual _ hh.1 hv)
  · intro z hz hprod
    obtain ⟨h1,h2⟩ := gaugeMerge_admC hz
    exact ⟨purePair_accepted hslot h1 hprod, hgroup.accepted _ h2⟩

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.TensorGauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {V I : Type} [Fintype V] {R m : ℝ}

def withIdentity (N : Gauge V) : Gauge V where
  J := Option N.J
  E := fun j => Option.elim j V N.E
  ran j := by cases j <;> simp only [Option.elim_some,Option.elim_none] <;> infer_instance
  B j := match j with
  | none => (1 : Mat V)
  | some k => N.B k

lemma withIdentity_op {N : Gauge V} (h : GaugeSize N R m) (hr : 1 ≤ R) :
    GaugeSize (withIdentity N) R (m+1) := by
  constructor
  · change (Fintype.card (Option N.J) : ℝ) ≤ _
    simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using add_le_add_left h.1 1
  · rintro (_|j)
    · exact (Op.one V).mono hr
    · exact h.2 j

lemma withIdentity_adm {N : Gauge V} {v : V → ℝ} (h : N.adm v) :
    ∀ j, vnorm ((withIdentity N).B j *ᵥ v) ≤ 1 := by
  rintro (_|j)
  · change vnorm ((1 : Mat V) *ᵥ v) ≤ 1
    rw [one_mulVec]
    exact h.1
  · exact h.2 j

lemma withIdentity_admC (N : Gauge V) (v : V → ℂ)
    (h : ∀ j, cnorm (opC ((withIdentity N).B j) v) ≤ 1) : N.admC v := by
  refine ⟨?_,fun j => h (some j)⟩
  have he : cnorm (opC (1 : Mat V) v) ≤ 1 := h none
  rwa [opC_one] at he

def readNorm (N : Gauge V) (v : V → ℂ) (j : (withIdentity N).J) :=
  cnorm (opC ((withIdentity N).B j) v)

lemma readNorm_id (N : Gauge V) (v : V → ℂ) : readNorm N v none = cnorm v := by
  change cnorm (opC (1 : Mat V) v) = _
  rw [opC_one]

lemma readNorm_max (N : Gauge V) (v : V → ℂ) :
    ∃ j, ∀ k, readNorm N v k ≤ readNorm N v j := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (readNorm N v) ⟨none,mem_univ _⟩
  exact ⟨j,fun k => hj k (mem_univ _)⟩

variable [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]

def gaugeTensor (N : ∀ i, Gauge (U i)) : Gauge (∀ i, U i) where
  J := ∀ i, (withIdentity (N i)).J
  E := fun j => ∀ i, (withIdentity (N i)).E (j i)
  B := fun j => tensorMap (fun i => (withIdentity (N i)).B (j i))

lemma gaugeTensor_size {N : ∀ i, Gauge (U i)} (h : ∀ i, GaugeSize (N i) R m) (hr : 1 ≤ R) :
    GaugeSize (gaugeTensor N) (R^Fintype.card I) ((m+1)^Fintype.card I) := by
  have hh (i : I) := withIdentity_op (h i) hr
  constructor
  · change (Fintype.card (∀ i, (withIdentity (N i)).J):ℝ) ≤ _
    rw [Fintype.card_pi, Nat.cast_prod]
    simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ)
      (f := fun i => (Fintype.card (withIdentity (N i)).J:ℝ)) (g := fun _ => m+1)
      (fun _ _ => by positivity) (fun i _ => (hh i).1)
  · intro j
    let fi (i : I) := (withIdentity (N i)).ran (j i)
    have ht := Op.product (a := fun _ => R) (fun i => (hh i).2 (j i))
    rw [prod_const,card_univ] at ht
    exact ht

lemma gaugeTensor_adm {N : ∀ i, Gauge (U i)} {v : ∀ i, U i → ℝ}
    (h : ∀ i, (N i).adm (v i)) : (gaugeTensor N).adm (product v) := by
  refine ⟨product_unit (fun i => (h i).1),?_⟩
  intro j
  let fi (i : I) := (withIdentity (N i)).ran (j i)
  have ht := product_unit (fun i => withIdentity_adm (h i) (j i))
  rw [← tensorMap_apply] at ht
  exact ht

lemma gaugeTensor_choose {N : ∀ i, Gauge (U i)} {v : ∀ i, U i → ℂ}
    (h : (gaugeTensor N).admC (product v)) (j : ∀ i, (withIdentity (N i)).J) :
    ∏ i, readNorm (N i) (v i) (j i) ≤ 1 := by
  let B := fun i => (withIdentity (N i)).B (j i)
  have ht : cnorm ((tensorMap B).map Complex.ofReal *ᵥ product v) ≤ 1 := h.2 j
  rw [← ctensor_real,ctensor_apply,cproduct_norm] at ht
  exact ht

omit [∀ i, Fintype (U i)] [DecidableEq I] in
lemma product_scale (v : ∀ i, U i → ℂ) (c : I → ℝ) :
    product (fun i => (c i:ℂ) • v i) = ((∏ i, c i : ℝ):ℂ) • product v := by
  funext x
  simp only [product, Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod, prod_mul_distrib]

lemma spread_factor (r : I → ℝ) (hn : ∀ i, 0 ≤ r i) (hr : ∏ i, r i ≤ 1) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∏ i, c i = ∏ i, r i := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨fun _ => 1, fun _ => ⟨zero_le_one,le_rfl⟩,by simp⟩
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨fun j => if j=i then ∏ i, r i else 1, fun j => ?_, ?_⟩
    · dsimp only
      split
      · exact ⟨prod_nonneg (fun i _ => hn i), hr⟩
      · exact ⟨zero_le_one,le_rfl⟩
    · rw [prod_ite_eq' _ i (fun _ => ∏ i, r i),ite_eq_left (mem_univ _)]

lemma gaugeTensor_admC {N : ∀ i, Gauge (U i)} {v : ∀ i, U i → ℂ}
    (h : (gaugeTensor N).admC (product v)) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i ∧ (N i).admC ((c i:ℂ) • v i)) ∧
      product (fun i => (c i:ℂ) • v i) = product v := by
  choose j hj using fun i => readNorm_max (N i) (v i)
  let r := fun i => readNorm (N i) (v i) (j i)
  have hn (i : I) : 0 ≤ r i := cnorm_nn _
  have hr : ∏ i, r i ≤ 1 := gaugeTensor_choose h j
  by_cases he : ∏ i, r i = 0
  · have hv : product v = 0 := by
      rw [← cnorm_eq_zero, cproduct_norm]
      refine le_antisymm (he ▸ ?_) (prod_nonneg fun _ _ => cnorm_nn _)
      exact prod_le_prod₀ (fun i _ => cnorm_nn _) (fun i _ =>
        (readNorm_id _ _).symm.le.trans (hj i none))
    refine ⟨fun _ => 0,fun i => ⟨le_rfl,?_⟩,?_⟩
    · simpa only [Complex.ofReal_zero,zero_smul] using gauge_zero (N i)
    · rw [product_scale,hv,smul_zero]
  obtain ⟨c,hc,hcr⟩ := spread_factor r hn hr
  have hp (i : I) := (hn i).lt_of_ne (prod_ne_zero_iff.mp he i (mem_univ i)).symm
  refine ⟨fun i => c i / r i,fun i => ⟨div_nonneg (hc i).1 (hn i),?_⟩,?_⟩
  · apply withIdentity_admC
    intro k
    rw [opC_smul,cnorm_real_smul,abs_of_nonneg (div_nonneg (hc i).1 (hn i))]
    calc
      _ ≤ (c i / r i) * r i :=
        mul_le_mul_of_nonneg_left (hj i k) (div_nonneg (hc i).1 (hn i))
      _ ≤ 1 := by rw [div_mul_cancel₀ _ (hp i).ne']; exact (hc i).2
  · rw [product_scale,prod_div_distrib,hcr,div_self he,Complex.ofReal_one,one_smul]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ComplexMean
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X Z V U H : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  {μ : Law X} {R P : ℝ}

def CBdd (μ : Law X) (u : X → U → ℂ) (R : ℝ) :=
  ∀ x, 0 < μ x → cnorm (u x) ≤ R

lemma CBdd.shift {u : X → U → ℂ} {ν : Law X} {c : ℝ}
    (h : CBdd μ u R) (g : Shift μ ν c) : CBdd ν u R :=
  fun x hx => h x (g.support hx)

lemma CBdd.encode {u : X → U → ℂ} (h : CBdd μ u R) :
    Bdd μ (fun x => ScaleModel.encode (u x)) R := by
  intro x hx
  rw [encode_norm]
  exact h x hx

omit [Fintype U] in
lemma cmean_sum (μ : Law X) (f : X → U → ℂ) :
    cmean μ f = ∑ x, (μ x:ℂ) • f x := by
  funext i
  simp [cmean]

omit [Fintype U] in
lemma encode_cmean (μ : Law X) (f : X → U → ℂ) :
    encode (cmean μ f) = mean μ (fun x => encode (f x)) := by
  funext i
  cases i <;> simp [encode, cmean, mean, Complex.re_sum, Complex.im_sum]

lemma CBdd.mean {f : X → U → ℂ} (h : CBdd μ f R) : cnorm (cmean μ f) ≤ R := by
  rw [← encode_norm, encode_cmean]
  exact h.encode.mean

omit [Fintype Z] in
lemma cmean_map (μ : Law X) (A : Matrix Z U ℂ) (f : X → U → ℂ) :
    A *ᵥ cmean μ f = cmean μ (fun x => A *ᵥ f x) := by
  rw [cmean_sum,cmean_sum,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

omit [Fintype H] [Fintype Z] in
lemma cslice_mean (μ : Law X) (A : Matrix Z (U × H) ℝ) (f : X → U → ℂ) :
    cslice A (cmean μ f) = ∑ x, (μ x:ℂ) • cslice A (f x) := by
  ext i j
  simp only [cmean_sum,cslice_entry,dotProduct_sum,dotProduct_smul,Matrix.sum_apply,
    Matrix.smul_apply]

lemma cslice_mean_op {A : Matrix Z (U × H) ℝ} {f : X → U → ℂ}
    (hp : 0 ≤ P) (h : ∀ x, 0 < μ x → COp (cslice A (f x)) P) :
    COp (cslice A (cmean μ f)) P := by
  refine ⟨hp,fun v => ?_⟩
  rw [cslice_mean,Matrix.sum_mulVec]
  simp only [smul_mulVec,← cmean_sum]
  exact CBdd.mean (fun x hx => (h x hx).apply v)

def realPart (A : Matrix Z U ℂ) : Matrix Z (RealSpace U) ℝ :=
  (push (Sum.inl : Z → RealSpace Z))ᵀ * realMap A

lemma realPart_apply (A : Matrix Z U ℂ) (u : U → ℂ) :
    realPart A *ᵥ encode u = fun z => ((A *ᵥ u) z).re := by
  rw [realPart,← mulVec_mulVec,realMap_apply]
  funext z
  rw [push_tr_apply]
  rfl

lemma COp.realPart {A : Matrix Z U ℂ} (h : COp A R) :
    Op (ScaleModel.realPart A) R :=
  (Op.push Sum.inl_injective).transpose.on_left h.realMap

lemma realPart_dot (A : Matrix Z U ℂ) (u : U → ℂ) (z : Z → ℝ) :
    z ⬝ᵥ (realPart A *ᵥ encode u) = (lift z ⬝ᵥ (A *ᵥ u)).re := by
  rw [realPart_apply]
  simp [dotProduct,Complex.re_sum,lift]

def cE (μ : Law X) (f : X → ℂ) : ℂ :=
  ∑ x, (μ x:ℂ) * f x

lemma cE_real (μ : Law X) (f : X → ℂ) :
    (cE μ f).re = μ.E (fun x => (f x).re) := by
  simp [cE,Law.E,Complex.re_sum]

lemma cE_scale (μ : Law X) (a : ℂ) (f : X → ℂ) :
    cE μ (fun x => a * f x) = a * cE μ f := by
  simp only [cE,Finset.mul_sum,mul_left_comm a]

lemma real_phase {A : Matrix Z U ℂ} (h : COp A R) (μ : Law X)
    (z : X → Z → ℝ) (f : X → U → ℂ) :
    ∃ B : Matrix Z (RealSpace U) ℝ, Op B R ∧
      ‖cE μ (fun x => lift (z x) ⬝ᵥ (A *ᵥ f x))‖ =
      μ.E (fun x => z x ⬝ᵥ (B *ᵥ encode (f x))) := by
  obtain ⟨a,ha,he⟩ := scale_phase (cE μ (fun x => lift (z x) ⬝ᵥ (A *ᵥ f x)))
  refine ⟨realPart (a • A),by simpa only [ha,one_mul] using (h.smul a).realPart,?_⟩
  simp only [realPart_dot,smul_mulVec,dotProduct_smul,smul_eq_mul,← cE_real,cE_scale,
    he,Complex.ofReal_re]

def bilinear (A : Matrix Z (U × H) ℝ) :
    Matrix (RealSpace Z) (RealSpace U × RealSpace H) ℝ :=
  blockReal (A.map Complex.ofReal * (decode U ⊗ₖ decode H))

lemma Op.bilinear {A : Matrix Z (U × H) ℝ} (h : Op A R) :
    Op (ScaleModel.bilinear A) (R*4) := by
  simpa only [ScaleModel.bilinear, show (2:ℝ)*2 = 4 by norm_num] using
    (h.lift.comp ((decode_op U).kron (decode_op H))).real

omit [Fintype Z] in
lemma bilinear_apply (A : Matrix Z (U × H) ℝ) (u : U → ℂ) (v : H → ℂ) :
    bilinear A *ᵥ prodVec (encode u) (encode v) = encode (cslice A u *ᵥ v) := by
  rw [bilinear,blockReal_apply,← mulVec_mulVec,lift_pair,kron_pair,decode_encode,
    decode_encode,cslice_apply]
  rfl

lemma cnorm_decode (w : RealSpace U → ℝ) :
    cnorm (decode U *ᵥ lift w) = vnorm w := by
  rw [← encode_norm,encode_decode]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Extraction
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts

def precision (C D R ξ τ i j : ℝ) :=
  τ * (τ/R)^ξ * exp (-C*(D+i+j+1)/ξ)

structure CutBudget (K D R ξ τ i j : ℝ) (L : ℕ) : Prop where
  hk : 2 ≤ K
  hd : 1 ≤ D
  hr : 4 ≤ R
  hξ : 0 < ξ
  hξ' : ξ ≤ 1
  ht : 0 < τ
  ht' : τ ≤ 1
  large : (2+D+i+j+1/ξ+log (2*R/τ))^L ≤ log K

variable {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {W : J → Type} {S : I → Type}
  [∀ j, Fintype (W j)] [∀ i, Fintype (S i)] {α C K D R ξ τ : ℝ} {L : ℕ}

lemma extract_eq (he : Extract α C L)
    (hb : CutBudget K D R ξ τ (Fintype.card I) (Fintype.card J) L)
    (hV : (Fintype.card V:ℝ) ≤ K^D) (hU : (Fintype.card U:ℝ) ≤ K^D)
    (hW : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ)
    (ha : Op A R) (hn : N.cost R (K^(10*gaugeRate α))) (hm : M.cost R (K^(10*gaugeRate α)))
    (hp : ∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)))
    (hr : Regular μ K α v u w t)
    (ht : τ ≤ |ScaleCuts.discrepancy μ A v u w t|) :
    ∃ (ν : Law X) (u' : U → ℝ) (w' : X → ∀ j, W j → ℂ) (t' : X → ∀ i, S i → ℂ),
      Shift μ ν (K^(base/2)) ∧ N.adm u' ∧
      (∀ x, 0 < ν x → (∀ j, cnorm (w' x j) ≤ 1) ∧
        (∀ i, cnorm (t' x i) ≤ 1) ∧ M.admC (product (t' x))) ∧
      (∀ j, Stable ν K (fun x => w' x j)) ∧ Stable ν K (fun x => product (t' x)) ∧
      precision C D R ξ τ (Fintype.card I) (Fintype.card J) <
        ‖witness ν A v u' w' t'‖ := by
  have h := he (X := X) (W := W) (S := S) hb.hk hb.hd hb.hr hb.hξ hb.hξ'
    hb.ht hb.ht' hb.large hV hU
  have eqJ : (fun a b : J => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq J) := Subsingleton.elim _ _
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [eqJ,eqI] at h
  exact h hW μ A N M v u w t ha.bound hn hm hp hr ht

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Crossing
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {U V Z W H : Type} [Fintype U] [Fintype V] [Fintype Z] [Fintype W] [Fintype H]
  {R P : ℝ}

def crossing (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ) : Matrix W (V × U) ℝ :=
  Aᵀ * (L * push (Equiv.prodComm V U))

lemma Op.crossing {L : Matrix Z (U × V) ℝ} {A : Matrix Z W ℝ}
    (hl : Op L R) (ha : Op A P) : Op (ScaleModel.crossing L A) (P*R) :=
  ha.transpose.comp (hl.on_right (Op.push (Equiv.prodComm _ _).injective))

omit [Fintype W] in
lemma crossing_apply (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ)
    (v : V → ℝ) (u : U → ℝ) :
    crossing L A *ᵥ prodVec v u = Aᵀ *ᵥ (slice L u *ᵥ v) := by
  rw [crossing,← mulVec_mulVec,← mulVec_mulVec,slice_apply]
  congr 2
  ext i
  rw [push_apply]
  exact mul_comm _ _

lemma crossing_dot (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ)
    (v : V → ℝ) (u : U → ℝ) (w : W → ℝ) :
    w ⬝ᵥ (crossing L A *ᵥ prodVec v u) = v ⬝ᵥ ((slice L u)ᵀ *ᵥ (A *ᵥ w)) := by
  rw [crossing_apply,mv_dot Aᵀ,transpose_transpose,mv_dot (slice L u)ᵀ,transpose_transpose,
    dotProduct_comm]

lemma crossing_dotC (L : Matrix Z (U × V) ℝ) (A : Matrix Z W ℝ)
    (v : V → ℝ) (u : U → ℝ) (w : W → ℂ) :
    w ⬝ᵥ lift (crossing L A *ᵥ prodVec v u) =
      lift v ⬝ᵥ opC (slice L u)ᵀ (opC A w) := by
  rw [crossing_apply,← opC_lift,← opC_dot,← opC_dot,opC_lift,dotProduct_comm]

def singleSwap (U H : Type) : ((Unit → H) × U) ≃ U × H :=
  (Equiv.prodCongr (Equiv.funUnique _ _) (Equiv.refl _)).trans (Equiv.prodComm _ _)

def singleOutput (A : Matrix Z (U × H) ℝ) : Matrix Z ((Unit → H) × U) ℝ :=
  A * push (singleSwap U H)

lemma Op.singleOutput {A : Matrix Z (U × H) ℝ} (ha : Op A P) :
    Op (ScaleModel.singleOutput A) P :=
  ha.on_right (Op.push (singleSwap U H).injective)

omit [Fintype Z] in
lemma singleOutput_apply (A : Matrix Z (U × H) ℝ) (u : U → ℝ) (w : Unit → H → ℝ) :
    singleOutput A *ᵥ prodVec (product w) u = slice A u *ᵥ w () := by
  rw [singleOutput,← mulVec_mulVec,slice_apply]
  congr 1
  funext i
  rw [push_apply]
  simp only [prodVec,product,Fintype.prod_unique]
  exact mul_comm _ _

omit [Fintype Z] in
lemma singleOutput_applyC (A : Matrix Z (U × H) ℝ) (u : U → ℂ) (w : Unit → H → ℂ) :
    opC (singleOutput A) (productPair (product w) u) = cslice A u *ᵥ w () := by
  rw [singleOutput,opC_mul,cslice_apply]
  congr 1
  funext i
  rw [opC_push]
  simp only [productPair,product,Fintype.prod_unique,pair]
  exact mul_comm _ _

omit [Fintype H] in
lemma singleMixed {𝕜 : Type} [CommMonoid 𝕜] (w w' : Unit → H → 𝕜) (j : Unit) :
    mixedWord j w w' = product w := by
  funext v
  simp [mixedWord,product]

omit [Fintype Z] in
lemma opC_sub (A : Matrix Z U ℝ) (u v : U → ℂ) :
    opC A (u-v) = opC A u - opC A v :=
  Matrix.mulVec_sub _ _ _

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]

lemma single_discrepancy (μ : Law X) (L : Matrix Z (U × V) ℝ)
    (A : Matrix Z ((∀ i, T i) × H) ℝ) (v : X → V → ℝ) (u : X → U → ℝ)
    (h : X → H → ℝ) (t : X → ∀ i, T i → ℝ) :
    discrepancy μ (crossing L (singleOutput A)) v u (fun x _ => h x) t =
      μ.E (fun x => v x ⬝ᵥ ((slice L (u x))ᵀ *ᵥ (slice A (product (t x)) *ᵥ h x))) -
      μ.E (fun x => μ.E (fun y =>
        v x ⬝ᵥ ((slice L (u y))ᵀ *ᵥ (slice A (product (t y)) *ᵥ h x)))) := by
  have eqU : (fun a b : Unit => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq Unit) := Subsingleton.elim _ _
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  unfold ScaleCuts.discrepancy
  rw [eqU,eqI]
  simp only [Fintype.sum_unique,singleMixed,crossing_dot,singleOutput_apply]

lemma single_witness (μ : Law X) (L : Matrix Z (U × V) ℝ)
    (A : Matrix Z ((∀ i, T i) × H) ℝ) (v : X → V → ℝ) (u : U → ℝ)
    (w : X → Unit → H → ℂ) (t : X → ∀ i, T i → ℂ) :
    witness μ (crossing L (singleOutput A)) v u w t =
      cE μ (fun x => lift (v x) ⬝ᵥ opC (slice L u)ᵀ
        (cslice A (product (t x) - cmean μ (fun y => product (t y))) *ᵥ w x ())) := by
  have eqU : (fun a b : Unit => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq Unit) := Subsingleton.elim _ _
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  unfold witness
  rw [eqU,eqI]
  simp only [Fintype.sum_unique,singleMixed,cE]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [show (fun z => ((crossing L (singleOutput A) *ᵥ prodVec (v x) u) z : ℂ)) =
    lift (crossing L (singleOutput A) *ᵥ prodVec (v x) u) from rfl,crossing_dotC]
  simp only [opC_sub, singleOutput_applyC,cslice_sub,sub_mulVec]

lemma mixed_empty {E : Type} [Fintype E] {μ : Law X} {K r : ℝ}
    {u : X → U → ℝ} {v : X → V → ℝ} (h : Mixed μ K r u v)
    {s : X → E → ℝ} (hs : ∀ x i, s x i = 1) (hc : Fintype.card E = 1) :
    Mixed μ K r u (fun x => prodVec (s x) (v x)) := by
  let w : E → ℝ := fun _ => 1
  let A := inject w (1 : Mat V)
  have hw : vnorm w = 1 := by simp [vnorm,dotProduct,w,hc]
  have ha : Op A 1 := by
    have hh := Op.inject w V
    rw [hw] at hh
    exact hh
  have he (x : X) : A *ᵥ v x = prodVec (s x) (v x) := by
    funext i
    simp [A,inject,w,hs,mulVec_apply,dotProduct,Matrix.one_apply,prodVec]
  simpa only [one_mulVec,he] using (Op.one U).mixed ha h

lemma single_regular {J : Type} [Fintype J] [Unique J] {μ : Law X} {K α σ : ℝ}
    {v : X → V → ℝ} {h : X → H → ℝ} {u : X → (∀ i, T i) → ℝ}
    {t : X → ∀ i, T i → ℝ} (he : ∀ x, u x = product (t x))
    (hv : Scalar μ K base v) (hu : Scalar μ K base u)
    (hvh : Mixed μ K base v h)
    (hs : Spread μ v σ) (hs0 : 0 ≤ σ) (hs1 : σ * K^α ≤ 1)
    (hs2 : (Fintype.card H:ℝ) * σ ≤ (K^α)^2) :
    Regular μ K α v u (fun x (_ : J) => h x) t := by
  intro _
  refine ⟨hv,hu,fun _ => hvh,?_, σ,hs0,hs1,fun _ => hs2,hs⟩
  intro j
  have hi : IsEmpty {i : J // i ≠ j} := ⟨fun i => i.property (Subsingleton.elim ..)⟩
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [eqI]
  conv_rhs => enter [x]; rw [← he]
  apply mixed_empty (v := u) hu
  · intro x i
    simp [except,product]
  · exact Fintype.card_unique

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Project
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X Z V U H I : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  [Fintype I] {μ ν : Law X} {R P M t K δ c : ℝ}
  {A : Matrix Z (U × H) ℝ} {B : Matrix V (RealSpace Z) ℝ}
  {s : X → U → ℂ} {g : X → H → ℂ}

def response (A : Matrix Z (U × H) ℝ) (B : Matrix V (RealSpace Z) ℝ)
    (u : U → ℂ) (w : H → ℂ) : V → ℝ :=
  B *ᵥ encode (cslice A u *ᵥ w)

omit [Fintype V] in
lemma response_left (A : Matrix Z (U × H) ℝ) (B : Matrix V (RealSpace Z) ℝ)
    (u v : U → ℂ) (w : H → ℂ) :
    response A B (u-v) w = response A B u w - response A B v w := by
  rw [response,cslice_sub,Matrix.sub_mulVec,encode_sub,Matrix.mulVec_sub]
  rfl

omit [Fintype V] in
lemma response_right (A : Matrix Z (U × H) ℝ) (B : Matrix V (RealSpace Z) ℝ)
    (u : U → ℂ) (w y : H → ℂ) :
    response A B u (w-y) = response A B u w - response A B u y := by
  rw [response,Matrix.mulVec_sub,encode_sub,Matrix.mulVec_sub]
  rfl

lemma response_bound (ha : Op A R) (hb : Op B M) {u : U → ℂ} {w : H → ℂ}
    (hu : cnorm u ≤ P) (hw : cnorm w ≤ 1) : vnorm (response A B u w) ≤ M*(R*P) := by
  apply hb.eval
  rw [encode_norm]
  simpa only [mul_one] using ((ha.cslice u).mono
    (mul_le_mul_of_nonneg_left hu ha.nn)).eval hw

lemma response_stable (ha : Op A R) (hb : Op B M) (hg : CBdd ν g 1)
    (h : Stable μ K s) (hc : Shift μ ν c) (hc' : c ≤ K^(base/32)) :
    Bdd ν (fun x => response A B (s x - cmean μ s) (g x) -
      response A B (s x - cmean ν s) (g x)) (M*(R*K^(-(base/128)))) := by
  intro x hx
  dsimp only
  rw [← response_left, sub_sub_sub_cancel_left]
  apply response_bound ha hb _ (hg x hx)
  rw [← cnorm_neg, neg_sub]
  exact h ν (hc.mono hc').change

def projected (F : Matrix (RealSpace H) I ℝ) : Matrix H I ℂ :=
  decode H * F.map Complex.ofReal

lemma projected_op {F : Matrix (RealSpace H) I ℝ} (h : Op F 1) :
    COp (projected F) 2 := by
  simpa only [projected,mul_one] using (decode_op H).comp h.lift

lemma projected_apply (F : Matrix (RealSpace H) I ℝ) (w : I → ℝ) :
    encode (projected F *ᵥ lift w) = F *ᵥ w := by
  rw [projected,← mulVec_mulVec,mul_lift,encode_decode]

lemma projected_unit {F : Matrix (RealSpace H) I ℝ} (h : Op F 1) {w : I → ℝ}
    (hw : vnorm w ≤ 1) : cnorm (projected F *ᵥ lift w) ≤ 1 := by
  rw [← encode_norm,projected_apply]
  exact (h.eval hw).trans (by norm_num)

lemma projected_residual (F : Matrix (RealSpace H) I ℝ) (w : H → ℂ) :
    encode (w - projected F *ᵥ lift (Fᵀ *ᵥ encode w)) =
      (1 - F * Fᵀ) *ᵥ encode w := by
  rw [encode_sub,projected_apply,sub_mulVec,one_mulVec,mulVec_mulVec]

lemma spectral_split_eq [DecidableEq V] (μ : Law X) (f : X → V → ℝ) (hf : Bdd μ f 1)
    (ht : 0 < t) :
    ∃ (I : Type) (_ : Fintype I) (A : Matrix V I ℝ),
      (Fintype.card I : ℝ) ≤ t ∧ Op A 1 ∧ Op (1 - A * Aᵀ) 1 ∧
      Spread μ (fun x => (1 - A * Aᵀ) *ᵥ f x) t⁻¹ := by
  have hh := spectral_split μ f hf ht
  have eq : (fun a b : V => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  rwa [eq] at hh

theorem project_response (ha : Op A R) (hb : Op B M) (hg : CBdd μ g 1)
    (ht : 0 < t) (hr : M*(R*4) ≤ P)
    (hp : PairError μ (fun x => encode (s x)) (RealSpace H) V t P δ) :
    ∃ (I : Type) (_ : Fintype I) (D : Matrix H I ℂ) (y : X → I → ℝ),
      (Fintype.card I:ℝ) ≤ t ∧ COp D 2 ∧ Bdd μ y 1 ∧
      CBdd μ (fun x => D *ᵥ lift (y x)) 1 ∧
      μ.E (fun x => vnorm (response A B (s x - cmean μ s) (g x) -
        response A B (s x - cmean μ s) (D *ᵥ lift (y x)))) ≤ δ := by
  obtain ⟨I,fi,F,hi,hf,he,hg'⟩ := spectral_split_eq _ _ hg.encode ht
  let y := fun x => Fᵀ *ᵥ encode (g x)
  have hy : Bdd μ y 1 :=
    fun x hx => (hf.transpose.eval (hg.encode x hx)).trans (by norm_num : (1:ℝ)*1 ≤ 1)
  refine ⟨I,fi,projected F,y,hi,projected_op hf,hy,fun x hx => projected_unit hf (hy x hx),?_⟩
  have hd : Bdd μ (fun x => (1 - F * Fᵀ) *ᵥ encode (g x)) 1 :=
    fun x hx => (he.eval (hg.encode x hx)).trans (by norm_num : (1:ℝ)*1 ≤ 1)
  have hh := hp _ hd hg' _ ((hb.comp ha.bilinear).mono hr)
  simp only [← response_right]
  simpa only [response,← mulVec_mulVec,← encode_cmean,
    ← encode_sub,← projected_residual,bilinear_apply,y] using hh

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Response
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X Z V U H I : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  [Fintype I] {μ : Law X} {R P M S t d e : ℝ} {p q : ℕ}
  {A : Coeff p U H Z} {B : Matrix V (RealSpace Z) ℝ} {D : Matrix H I ℂ}
  {s : X → Word U p → ℂ} {g : X → H → ℂ} {y : X → I → ℝ}

lemma Accepted.bound {z : Word U p → ℂ} (h : Accepted A P S z) :
    COp (cslice (canonical A) z) P := by
  obtain ⟨t,v,hd,rfl⟩ := h
  have ht := hd.cap ∅
  rw [show P*S^(∅ : Finset (Fin p)).card = P by simp] at ht
  refine ⟨ht.nn,fun w => ?_⟩
  have he : cslice (canonical A) (cword v) *ᵥ w =
      partialMap A ∅ v *ᵥ pair (cword (v ∘ free ∅)) w := by
    simpa only [partialMap, ite_self] using cslice_subset A ∅ v v w
  rw [cslice_scale,smul_mulVec,he,← smul_mulVec]
  refine (ht.apply _).trans (mul_le_mul_of_nonneg_left ?_ ht.nn)
  rw [cnorm_pair]
  exact mul_le_of_le_one_left (cnorm_nn _) (cword_unit fun _ => hd.unit _)

lemma Expressed.neg {f : X → V → ℝ} (h : Expressed μ p f d e P S) :
    Expressed μ p (-f) d e P S := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using h.smul (-1)

lemma Expressed.sub {f g : X → V → ℝ} (hf : Expressed μ p f d e P S)
    (hg : Expressed μ p g d e P S) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 ≤ P) (hs : 0 ≤ S) :
    Expressed μ p (f-g) (2*d) (2*e) (2*P) (S*2) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg hd he hp hs

lemma expressed_response (h : ∀ x, 0 < μ x → Accepted A P S (s x))
    (ha : Op (canonical A) (P*S^p)) (hb : Op B M) (hD : COp D 2)
    (hp : 0 ≤ P) (hs : 1 ≤ S) (hy : Bdd μ y 1) :
    Expressed μ (p+p) (fun x => response (canonical A) B (s x) (D *ᵥ lift (y x)))
      (p*(2*Fintype.card U)+1) (Fintype.card I) (M*(realFactor p*P*2))
      (slotFactor p*S) :=
  (Accepted.expressed h ha hD hp hs hy).output hb

lemma expressed_mean_response {F : Matrix Z (U × H) ℝ} {z : U → ℂ}
    (ha : COp (cslice F z) P) (hb : Op B M) (hD : COp D 2)
    (hy : Bdd μ y 1) (hd : 1 ≤ d) (S : ℝ) :
    Expressed μ 0 (fun x => response F B z (D *ᵥ lift (y x))) d (Fintype.card I)
      (M*(P*2)) S := by
  apply (Expressed.linear (hb.comp (ha.comp hD).real) hy hd le_rfl S).congr
  intro x _
  rw [← mulVec_mulVec,blockReal_apply,← mulVec_mulVec]
  rfl

def responseWidth (p : ℕ) (d : ℝ) := 2*(p*(2*d)+1+1)
def responseCap (p q : ℕ) (M P : ℝ) := 2*(padFactor q * (M*(realFactor p*P*2)))
def responseSlope (p : ℕ) (S : ℝ) := (slotFactor p*S*2)*2

lemma expressed_centered (h : ∀ x, 0 < μ x → Accepted A P S (s x))
    (ha : Op (canonical A) (P*S^p)) (hb : Op B M) (hD : COp D 2)
    (hp : 0 ≤ P) (hs : 1 ≤ S) (hy : Bdd μ y 1) (hq : p+p ≤ q) :
    Expressed μ q (fun x => response (canonical A) B (s x - cmean μ s) (D *ᵥ lift (y x)))
      (responseWidth p (Fintype.card U)) (2*Fintype.card I) (responseCap p q M P)
      (responseSlope p S) := by
  have hd : 1 ≤ p*(2*(Fintype.card U:ℝ))+1 := le_add_of_nonneg_left (by positivity)
  have hs' := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ) ≤ 2).trans (slotFactor_ge p)) hs
  have hm := cslice_mean_op hp (fun x hx => (h x hx).bound)
  have hu := expressed_response h ha hb hD hp hs hy
  have hv := expressed_mean_response hm hb hD hy hd (slotFactor p*S)
  have hM := hb.nn
  have hr := realFactor_ge p
  have hP : M*(P*2) ≤ M*(realFactor p*P*2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp hr) (by norm_num)) hM
  have ht := (hv.mono le_rfl le_rfl hP (zero_le_one.trans hs') le_rfl).pad hs'
    (Nat.zero_le q)
  have hr' := padFactor_one q
  apply ((hu.pad hs' hq).sub ht (by positivity) (by positivity)
    (by positivity) (by positivity)).congr
  intro x _
  exact response_left _ _ _ _ _

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.PairPreparation
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X V U H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H]
  {μ : Law X} {P K C D R t δ ε : ℝ} {L L' : ℕ}

def PairPreparation (X U H V : Type) [Fintype X] [Fintype U] [Fintype H] [Fintype V]
    (K t P δ : ℝ) : Prop :=
  ∀ (μ : Law X) (s : X → U → ℂ), CBdd μ s 1 →
    ∃ ν, Shift μ ν (K^(base/64)) ∧
      PairError ν (fun x => encode (s x)) (RealSpace H) V t P δ

def finalRate := base / 256

lemma pair_preparation (hreg : Regularization L') (hrel : Relative C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 192/finalRate ≤ log K)
    (hl : (2+log 3+log (2*D)+1/(base/64-finalRate))^L' ≤ log K)
    (hl' : (2+D+1/finalRate+log (2*R/ε))^L ≤ log K)
    (hdU : (Fintype.card (RealSpace U):ℝ)+1 ≤ K^D)
    (hdH : (Fintype.card (RealSpace H):ℝ) ≤ K^D)
    (hdV : (Fintype.card V:ℝ) ≤ K^D)
    (ht : 0 < t) (hp : 4*P ≤ R) (hd : 0 ≤ δ)
    (hsmall : (multiplier C D finalRate)^2 *
      ((4*K^(-finalRate/6))^2 * t⁻¹ * (Fintype.card V * R^2)) + ε^2 ≤ δ^2) :
    PairPreparation X U H V K t P δ := by
  intro μ s hs
  have h0 : 0 < finalRate := by norm_num [finalRate, base]
  obtain ⟨ν,hn,hc,hs'⟩ := regularize_centered (s := base/64) hreg hK hD h0
    (by norm_num [finalRate,base]) (by norm_num [base]) hg hl hdU hs.encode
  exact ⟨ν,hn,pair_error hrel hK hD hR h0 (by norm_num [finalRate,base]) he he' hl'
    (by linarith only [hdU]) hdH hdV (hs.encode.shift hn) hc hs' (sq_nonneg _)
    ht hp hd hsmall⟩

lemma pairing_error {f g z : X → V → ℝ} (hz : Bdd μ z 1)
    (h : μ.E (fun x => vnorm (f x - g x)) ≤ δ) :
    |μ.E (fun x => z x ⬝ᵥ f x) - μ.E (fun x => z x ⬝ᵥ g x)| ≤ δ := by
  rw [← Law.E_sub]
  simp only [← dotProduct_sub]
  exact (E_abs_dot hz).trans h

lemma pairing_error_of_bdd {f g z : X → V → ℝ} (hz : Bdd μ z 1)
    (h : Bdd μ (fun x => f x - g x) δ) :
    |μ.E (fun x => z x ⬝ᵥ f x) - μ.E (fun x => z x ⬝ᵥ g x)| ≤ δ :=
  pairing_error hz (μ.E_le_of_forall_le h)

lemma keep_correlation {z f : X → V → ℝ} (hd : 0 < δ) (hp : 0 < P)
    (hz : Bdd μ z 1) (hf : Bdd μ f P) (hlo : 8*δ ≤ μ.E (fun x => z x ⬝ᵥ f x)) :
    ∃ ν : Law X, Shift μ ν (log (P/(4*δ))) ∧ ∀ x, 0 < ν x → 4*δ ≤ z x ⬝ᵥ f x := by
  apply Shift.of_gap μ _ (by positivity) hp (by linarith only [hlo])
  intro x hx
  exact (le_abs_self _).trans ((hz.dot hf x hx).trans (by linarith only [hd]))

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Postprocess
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X V U H Z : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {P S M K J R t δ : ℝ} {p q : ℕ}
  {z : X → V → ℝ} {s : X → Word U p → ℂ} {g : X → H → ℂ}
  {A : Coeff p U H Z} {B : Matrix V (RealSpace Z) ℝ}

lemma response_bdd {A : Matrix Z (U × H) ℝ} {s : X → U → ℂ}
    (ha : Op A R) (hb : Op B M) (hs : CBdd μ s 1) (hg : CBdd μ g 1) :
    Bdd μ (fun x => response A B (s x - cmean μ s) (g x)) (M*(R*2)) := by
  intro x hx
  apply response_bound ha hb _ (hg x hx)
  exact (cnorm_sub _ _).trans (by linarith only [hs.mean,hs x hx])

theorem postprocess (hprep : PairPreparation X (Word U p) H V K t J δ)
    (ht : 0 < t) (hd : 0 < δ) (hM : 0 < M) (hR : 0 < R)
    (hj : M*(R*4) ≤ J) (hcost : log (M*(R*2)/(4*δ)) + K^(base/64) ≤ K^(base/32))
    (herr : M*(R*K^(-(base/128))) ≤ δ)
    (hP : 0 ≤ P) (hS : 1 ≤ S) (hq : p+p ≤ q)
    (ha : Op (canonical A) (P*S^p)) (hA : Op (canonical A) R) (hb : Op B M)
    (hz : Bdd μ z 1) (hs : CBdd μ s 1) (hg : CBdd μ g 1)
    (h : ∀ x, 0 < μ x → Accepted A P S (s x))
    (hst : Stable μ K s)
    (hlo : 8*δ ≤ μ.E (fun x => z x ⬝ᵥ response (canonical A) B (s x - cmean μ s) (g x))) :
    ∃ (ν : Law X) (f : X → V → ℝ), Shift μ ν (K^(base/32)) ∧
      Expressed ν q f (responseWidth p (Fintype.card U)) (2*t)
        (responseCap p q M P) (responseSlope p S) ∧ δ ≤ ν.E (fun x => z x ⬝ᵥ f x) := by
  obtain ⟨ρ,hr,hhi⟩ := keep_correlation hd (by positivity : 0 < M*(R*2))
    hz (response_bdd hA hb hs hg) hlo
  obtain ⟨ν,hn,hpair⟩ := hprep ρ s (hs.shift hr)
  have hc := hr.step hn hcost
  have hz' := hz.shift hc
  have h1 := pairing_error_of_bdd hz'
    (response_stable hA hb (hg.shift hc) hst hc le_rfl)
  obtain ⟨I,fi,D,y,hi,hD,hy,_,h2⟩ :=
    project_response hA hb (hg.shift hc) ht hj hpair
  have h3 := pairing_error hz' h2
  have hr' : 0 ≤ responseSlope p S := by
    have := slotFactor_ge p
    unfold responseSlope
    positivity
  refine ⟨ν,fun x => response (canonical A) B (s x - cmean ν s) (D *ᵥ lift (y x)),hc,
    (expressed_centered (s := s) (fun x hx => h x (hc.support hx)) ha hb hD hP hS hy hq).mono
      le_rfl (by gcongr) le_rfl hr' le_rfl,?_⟩
  have h4 : 4*δ ≤ ν.E (fun x => z x ⬝ᵥ response (canonical A) B (s x - cmean μ s) (g x)) :=
    ν.le_E_of_forall_le fun x hx => hhi x (hn.support hx)
  linarith only [h4,(le_abs_self _).trans h1,(le_abs_self _).trans h3,hd,herr]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Single
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {α K C D R W B M P S σ ξ τ : ℝ} {p L : ℕ}
  {A F : Coeff p U H Z} {z v h : X → H → ℝ} {u : X → U → ℝ}

def signedCut (μ : Law X) (F A : Coeff p U H Z)
    (u : X → U → ℝ) (v h : X → H → ℝ) : ℝ :=
  μ.E (fun x => v x ⬝ᵥ
    ((averagePair μ (fun y => atPower F (u y)) (fun y => atPower A (u y)) -
      (atPower F (u x))ᵀ * atPower A (u x)) *ᵥ h x))

lemma signedCut_eq (μ : Law X) (F A : Coeff p U H Z)
    (u : X → U → ℝ) (v h : X → H → ℝ) :
    ScaleCuts.discrepancy μ (crossing F (singleOutput (canonical A)))
      v (fun x => power p (u x)) (fun x (_ : Unit) => h x)
      (fun x (_ : Fin p) => u x) = -signedCut μ F A u v h := by
  rw [single_discrepancy]
  have he (x : X) : product (fun _ : Fin p => u x) = power p (u x) := rfl
  have ha (x : X) : slice (canonical A) (power p (u x)) = atPower A (u x) :=
    canonical_power A _
  have hf (x : X) : slice F (power p (u x)) = atPower F (u x) := rfl
  simp only [he,ha,hf,signedCut,sub_mulVec,← mulVec_mulVec,dotProduct_sub,
    Law.E_sub,neg_sub,averagePair_test,mv_dot (atPower F _)ᵀ,transpose_transpose]

lemma unfold_phase {G : Mat H} {R : ℝ} {Y : X → Z → ℂ}
    {A : Matrix H Z ℝ} (hG : Op G 1) (ha : Op A R) (μ : Law X) (z : X → H → ℝ) :
    ∃ B : Matrix H (RealSpace Z) ℝ, Op B R ∧
      ‖cE μ (fun x => lift (G *ᵥ z x) ⬝ᵥ opC A (Y x))‖ =
        μ.E (fun x => z x ⬝ᵥ (B *ᵥ encode (Y x))) := by
  obtain ⟨B,hb,he⟩ := real_phase ha.lift μ (fun x => G *ᵥ z x) Y
  refine ⟨Gᵀ * B,hG.transpose.on_left hb,?_⟩
  simpa only [opC,← mulVec_mulVec,mv_dot Gᵀ,transpose_transpose] using he

lemma single_cut (he : Extract α C L)
    (hb : CutBudget K D R ξ τ p 1 L)
    (hH : (Fintype.card H:ℝ) ≤ K^D)
    (hU : (Fintype.card (Word U p):ℝ) ≤ K^D)
    (hHU : (Fintype.card H:ℝ)*Fintype.card (Word U p) ≤ K^D)
    (hA : Op (canonical A) W) (hF : Op F W) (hR : W*W ≤ R)
    {N Q : Gauge (Word U p)} (hn : N.cost R (K^(10*gaugeRate α)))
    (hq : Q.cost R (K^(10*gaugeRate α)))
    (hn' : TestsPencil N F B M) (hq' : TestsSlots Q A P S M)
    (hu : Bdd μ u 1) (hh : Bdd μ h 1) (hz : Bdd μ z 1)
    {G : Mat H} (hG : Op G 1)
    (hf : ∀ x, 0 < μ x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hv : Scalar μ K base (fun x => G *ᵥ z x))
    (hu' : Scalar μ K base (fun x => power p (u x)))
    (hvh : Mixed μ K base (fun x => G *ᵥ z x) h)
    (hs : Spread μ (fun x => G *ᵥ z x) σ) (hs0 : 0 ≤ σ)
    (hs1 : σ * K^α ≤ 1) (hs2 : (Fintype.card H:ℝ) * σ ≤ (K^α)^2)
    (ht : τ ≤ signedCut μ F A u (fun x => G *ᵥ z x) h) :
    ∃ (ν : Law X) (T : Matrix H (RealSpace Z) ℝ) (s : X → Word U p → ℂ)
      (g : X → H → ℂ), Shift μ ν (K^(base/2)) ∧ Op T (M*B) ∧ CBdd ν s 1 ∧
      CBdd ν g 1 ∧ (∀ x, 0 < ν x → Accepted A (M*P) S (s x)) ∧ Stable ν K s ∧
      precision C D R ξ τ p 1 <
        ν.E (fun x => z x ⬝ᵥ response (canonical A) T (s x - cmean ν s) (g x)) := by
  let v := fun x => G *ᵥ z x
  let t := fun x (_ : Fin p) => u x
  let w := fun x (_ : Unit) => h x
  have hcost : CutBudget K D R ξ τ (Fintype.card (Fin p)) (Fintype.card Unit) L :=
    by simpa using hb
  have hdim : (Fintype.card ((Unit → H) × Word U p):ℝ) ≤ K^D :=
    by simpa [Fintype.card_fun] using hHU
  have hreg : Regular μ K α v (fun x => power p (u x)) w t :=
    single_regular (fun _ => rfl) hv hu' hvh hs hs0 hs1 hs2
  have hth : τ ≤ |ScaleCuts.discrepancy μ (crossing F (singleOutput (canonical A))) v
      (fun x => power p (u x)) w t| := by
    unfold w t
    rw [signedCut_eq,abs_neg]
    exact ht.trans (le_abs_self _)
  obtain ⟨ν,l,g,s,hc,hl,hsg,_,hst,hlow⟩ := extract_eq he hcost hH hU hdim μ
    (crossing F (singleOutput (canonical A))) N Q v (fun x => power p (u x)) w t
    ((hF.crossing hA.singleOutput).mono hR) hn hq
    (fun x hx => ⟨(hG.eval (hz x hx)).trans (by norm_num),
      hn'.actual _ (hu.power p x hx) (hf x hx),fun _ => hh x hx,fun _ => hu x hx,
      hq'.actual _ (hu x hx) (ha x hx)⟩) hreg hth
  rw [single_witness,Fintype.card_fin,Fintype.card_unit,Nat.cast_one] at hlow
  let r := fun x => product (s x)
  let Y := fun x => cslice (canonical A) (r x - cmean ν r) *ᵥ g x ()
  obtain ⟨T,hT,heq⟩ := unfold_phase (Y := Y) hG (hn'.real hl).transpose ν z
  refine ⟨ν,T,r,fun x => g x (),hc,hT,fun x hx => (hsg x hx).2.2.1,
    fun x hx => (hsg x hx).1 (),fun x hx => hq'.accepted _ (hsg x hx).2.2
      (ProductWord.cword _), hst, ?_⟩
  exact hlow.trans_eq heq

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Stable
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X U V H Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {μ ν : Law X} {K a b R W σ t : ℝ}
  {u : X → U → ℝ} {v : X → V → ℝ}

lemma mixed_stable (h : Mixed μ K a u v) (hu : Bdd μ u 1) (hv : Bdd μ v 1)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Shift μ ν (K^(a-σ))) {A : Matrix U V ℝ} (hA : Op A R) (hR : 0 < R) :
    |ν.E (fun x => u x ⬝ᵥ (A *ᵥ v x)) - μ.E (fun x => u x ⬝ᵥ (A *ᵥ v x))| ≤
      R * (2*K^(-σ/3)) := by
  let B := R⁻¹ • A
  have hb : Op B 1 := (hA.scale (inv_nonneg.mpr hR.le)).mono (by rw [inv_mul_cancel₀ hR.ne'])
  have hh (x : X) (hx : 0 < μ x) : |u x ⬝ᵥ (B *ᵥ v x)| ≤ 4 :=
    (dot_bound _ _).trans ((mul_le_mul (hu x hx) (hb.eval (hv x hx))
      (vnorm_nn _) zero_le_one).trans (by norm_num))
  have ht := (h B hb.small).stable hh hK hσ ha hs hg.change
  simp only [B,smul_mulVec,dotProduct_smul,smul_eq_mul,Law.E_mul_left,← mul_sub,
    abs_mul,abs_of_pos (inv_pos.mpr hR)] at ht
  exact (inv_mul_le_iff₀ hR).mp ht

lemma pair_stable (h : Scalar μ K a u) (hu : Bdd μ u 1)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Shift μ ν (K^(a-σ))) {A F : Matrix Z (U × H) ℝ}
    (hA : Op A R) (hF : Op F R) (hR : 0 < R) {z y : H → ℝ}
    (hz : vnorm z ≤ 1) (hy : vnorm y ≤ 1) :
    |z ⬝ᵥ (averagePair ν (fun x => slice F (u x)) (fun x => slice A (u x)) *ᵥ y) -
      z ⬝ᵥ (averagePair μ (fun x => slice F (u x)) (fun x => slice A (u x)) *ᵥ y)| ≤
      R*R * (2*K^(-σ/3)) := by
  have hh := mixed_stable h hu hu hK hσ ha hs hg
    ((hF.on_right (fixRight_op hz U)).transpose.comp (hA.on_right (fixRight_op hy U)))
    (mul_pos hR hR)
  simpa only [← mulVec_mulVec,mv_dot ((F * fixRight U z)ᵀ),transpose_transpose,
    fixRight_apply,averagePair_test,slice_apply] using hh

variable {p : ℕ} {f : X → U → ℝ} {w y : X → H → ℝ}
  {A F : Coeff p U H Z}

def deviation (μ : Law X) (F A : Coeff p U H Z)
    (u : X → U → ℝ) (h : X → H → ℝ) (x : X) : H → ℝ :=
  (averagePair μ (fun y => atPower F (u y)) (fun y => atPower A (u y)) -
    (atPower F (u x))ᵀ * atPower A (u x)) *ᵥ h x

lemma signedCut_stable (h : Scalar μ K a (fun x => power p (f x))) (hu : Bdd μ f 1)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Shift μ ν (K^(a-σ)))
    (hA : Op (canonical A) R) (hF : Op F R) (hR : 0 < R)
    (hw : Bdd ν w 1) (hy : Bdd ν y 1) :
    ν.E (fun x => w x ⬝ᵥ deviation μ F A f y x) - signedCut ν F A f w y ≤
      R*R * (2*K^(-σ/3)) := by
  rw [signedCut, ← Law.E_sub]
  refine ν.E_le_of_forall_le fun x hx => ?_
  have ht := pair_stable h (hu.power p) hK hσ ha hs hg hA hF hR (hw x hx) (hy x hx)
  have eq (i : X) : slice (canonical A) (power p (f i)) = atPower A (f i) :=
    canonical_power A _
  simp only [eq] at ht
  simp only [deviation,sub_mulVec,dotProduct_sub,sub_sub_sub_cancel_right]
  rw [abs_sub_comm] at ht
  exact (le_abs_self _).trans ht

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Refresh
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
open scoped ComplexOrder ComplexConjugate

variable {X U H I : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype I]
  {K D a b i : ℝ} {L : ℕ} {μ : Law X}

structure RegBudget (K D a b i : ℝ) (L : ℕ) : Prop where
  hK : 2 ≤ K
  hD : 1 ≤ D
  ha : 0 < a
  hab : a < b
  hb : b ≤ 1
  large : (2+log (2+i)+log (2*D)+1/(b-a))^L ≤ log K

lemma RegBudget.mono {j : ℝ} (h : RegBudget K D a b i L)
    (hj : 0 ≤ j) (hi : j ≤ i) : RegBudget K D a b j L := by
  refine ⟨h.hK,h.hD,h.ha,h.hab,h.hb,?_⟩
  have hd := h.hD
  have hb := h.hab
  refine le_trans ?_ h.large
  gcongr
  exact add_nonneg (add_nonneg (add_nonneg (by norm_num)
    (log_nonneg (by linarith only [hj]))) (log_nonneg (by linarith only [hd]))) (by positivity)

structure Paired {V : I → Type} [∀ i, Fintype (V i)] (μ : Law X) (K a : ℝ)
    (u : ∀ i, X → V i → ℝ) : Prop where
  scalar : ∀ i, Scalar μ K a (u i)
  mixed : ∀ i j, Mixed μ K a (u i) (u j)
  linear : ∀ i, Mixed μ K a (u i) (fun _ (_ : Unit) => 1)

lemma refresh {V : I → Type} [∀ i, Fintype (V i)] (h : Regularization L)
    (hb : RegBudget K D a b i L) (hi : (Fintype.card I:ℝ) ≤ i)
    (hd : ∀ i, (Fintype.card (V i):ℝ) ≤ K^D)
    {u : ∀ i, X → V i → ℝ} (hu : ∀ i, Bdd μ (u i) 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Paired ν K a u := by
  obtain ⟨ν,hn,hs,hm,hl⟩ := h hb.hK hb.hD hb.ha hb.hab hb.hb
    (hb.mono (by positivity) hi).large hd μ u
    (fun i x hx => (hu i x hx).trans (by norm_num))
  exact ⟨ν,hn,hs,hm,hl⟩

lemma refresh_one (h : Regularization L) (hb : RegBudget K D a b i L) (hi : 1 ≤ i)
    (hd : (Fintype.card U:ℝ) ≤ K^D) {u : X → U → ℝ} (hu : Bdd μ u 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a u ∧
      Mixed ν K a u (fun _ (_ : Unit) => 1) := by
  obtain ⟨ν,hn,hh⟩ := refresh (I := Unit) (V := fun _ => U) (u := fun _ => u) h hb
    (by simpa using hi) (fun _ => hd) (fun _ => hu)
  exact ⟨ν,hn,hh.scalar (),hh.linear ()⟩

lemma refresh_three (h : Regularization L) (hb : RegBudget K D a b i L) (hi : 3 ≤ i)
    (hd : (Fintype.card U:ℝ) ≤ K^D) (hd' : (Fintype.card H:ℝ) ≤ K^D)
    {u : X → U → ℝ} {z v : X → H → ℝ} (hu : Bdd μ u 1)
    (hz : Bdd μ z 1) (hv : Bdd μ v 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a u ∧
      Scalar ν K a z ∧ Mixed ν K a z v := by
  let V := fun i : Option Bool => Option.elim i U (fun _ => H)
  let fi : ∀ i, Fintype (V i) := by
    rintro (_|i) <;> simp only [V,Option.elim_some,Option.elim_none] <;> infer_instance
  let t : ∀ i, X → V i → ℝ := fun i => match i with
    | none => u
    | some false => z
    | some true => v
  have hdV : ∀ i, (Fintype.card (V i):ℝ) ≤ K^D := by
    rintro (_|i)
    · exact hd
    · exact hd'
  have ht : ∀ i, Bdd μ (t i) 1 := by
    rintro (_|(_|_))
    · exact hu
    · exact hz
    · exact hv
  obtain ⟨ν,hn,hh⟩ := refresh (V := V) (u := t) h hb (by simpa using hi) hdV ht
  exact ⟨ν,hn,hh.scalar none,hh.scalar (some false),hh.mixed (some false) (some true)⟩

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Correction
noncomputable section
namespace LogRank.ScaleModel.Dictionary
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν ρ : Law X} {c L D B ε : ℝ}
  {S : Dictionary X V D} {a y f : X → V → ℝ}

def Weak (S : Dictionary X V D) (μ : Law X) (f : X → V → ℝ)
    (B c L ε : ℝ) : Prop :=
  ∀ ν : Law X, Shift μ ν B → ∀ z : X → V → ℝ, Bdd ν z 1 →
    (∀ x, 0 < ν x → ε / D ≤ z x ⬝ᵥ f x) →
    ∃ (ρ : Law X) (a : X → V → ℝ), Shift ν ρ c ∧ S.atom ρ a ∧
      4 * (ε / D) ≤ L * ρ.E (fun x => z x ⬝ᵥ a x)

def testCost (D c L ε : ℝ) : ℝ := log 2 + log 2 + c + log (L*D/(2*(ε/D)))

private def direction (r f : X → V → ℝ) (τ : ℝ) : X → V → ℝ :=
  fun x => (τ / (r x ⬝ᵥ f x)) • r x

private lemma direction_bdd (hD : 0 < D) (he : 0 < ε)
    (hr : Bdd ν y D) (hg : ∀ x, 0 < ν x → ε ≤ y x ⬝ᵥ f x) :
    Bdd ν (direction y f (ε/D)) 1 := by
  intro x hx
  have hp := he.trans_le (hg x hx)
  rw [direction, vnorm_scale, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hr x hx) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hD.ne', div_le_iff₀ hp, one_mul]
  exact hg x hx

private lemma direction_pair (he : 0 < ε)
    (hg : ∀ x, 0 < ν x → ε ≤ y x ⬝ᵥ f x) (x : X) (hx : 0 < ν x) :
    ε / D ≤ direction y f (ε/D) x ⬝ᵥ f x := by
  have hp := he.trans_le (hg x hx)
  rw [direction, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hp.ne']

private lemma high_case (hD : 0 < D) (he : 0 < ε) (hL : 0 < L)
    (hw : S.Weak μ f B c L ε) (hn : Shift μ ν B) (hr : Bdd ν y D)
    (hg : ∀ x, 0 < ν x → ε ≤ y x ⬝ᵥ f x) :
    ∃ (ρ : Law X) (a : X → V → ℝ),
      Shift ν ρ (c + log (L*D/(2*(ε/D)))) ∧ S.atom ρ a ∧
      ∀ x, 0 < ρ x → y x ⬝ᵥ f x ≤ y x ⬝ᵥ (L • a x) := by
  let z := direction y f (ε/D)
  have hz : Bdd ν z 1 := direction_bdd hD he hr hg
  obtain ⟨ρ, a, ht, ha, hp⟩ := hw ν hn z hz (direction_pair he hg)
  have hg' : 2*(ε/D) + 2*(ε/D) ≤ ρ.E (fun x => L * (z x ⬝ᵥ a x)) := by
    rw [Law.E_mul_left]
    linarith only [hp]
  have hm (x : X) (hx : 0 < ρ x) : L * (z x ⬝ᵥ a x) ≤ 2*(ε/D) + L*D := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    apply mul_le_mul_of_nonneg_left _ hL.le
    simpa only [one_mul] using
      (le_abs_self _).trans ((hz.shift ht).dot (S.bound ha) x hx)
  obtain ⟨σ, hs, hpair⟩ := Shift.of_gap ρ _ (by positivity) (by positivity) hg' hm
  refine ⟨σ, a, ht.trans hs, S.restrict hs ha, ?_⟩
  intro x hx
  have hd := he.trans_le (hg x ((ht.trans hs).support hx))
  have h := hpair x hx
  change 2*(ε/D) ≤ L * (direction y f (ε/D) x ⬝ᵥ a x) at h
  rw [direction, smul_dotProduct, smul_eq_mul, mul_left_comm, div_mul_eq_mul_div,
    le_div_iff₀ hd] at h
  rw [dotProduct_smul, smul_eq_mul]
  apply le_of_mul_le_mul_left _ (div_pos he hD)
  linarith only [h, mul_pos (div_pos he hD) hd]

private lemma paired (hw : S.Weak μ f B c L ε)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hc : 0 ≤ c) (he : 0 < ε) (he' : ε ≤ 1)
    (hρ : Shift μ ρ (B - log 2))
    (hy : Bdd ρ y D) :
    ∃ (σ : Law X) (a : X → V → ℝ),
      Shift ρ σ (log 2 + c + log (L*D/(2*(ε/D)))) ∧ S.atom σ a ∧
      ∀ x, 0 < σ x → y x ⬝ᵥ f x ≤ ε + y x ⬝ᵥ (L • a x) := by
  have hDp := zero_lt_one.trans_le hD
  have hLp : 0 < L := by linarith only [hL]
  let E := fun x => ε ≤ y x ⬝ᵥ f x
  by_cases hh : (2:ℝ)⁻¹ ≤ ρ.prob E
  · obtain ⟨τ, ht, hg⟩ := Shift.on_weight (by norm_num) hh
    obtain ⟨σ, a, hs, ha, h⟩ := high_case hDp he hLp hw
      (hρ.step ht (by linarith)) (hy.shift ht) hg
    refine ⟨σ, a, ht.step hs (by linarith), ha, ?_⟩
    exact fun x hx => (h x hx).trans (le_add_of_nonneg_left he.le)
  · have hl : (2:ℝ)⁻¹ ≤ ρ.prob (fun x => ¬E x) := by
      rw [Stretched.prob_not]
      linarith
    obtain ⟨τ, ht, hg⟩ := Shift.on_weight (by norm_num) hl
    have hlog : 0 ≤ log (L*D/(2*(ε/D))) := by
      apply log_nonneg
      rw [one_le_div (by positivity)]
      exact mul_le_mul hL ((div_le_self he.le hD).trans (he'.trans hD))
        (by positivity) hLp.le
    refine ⟨τ, 0, ht.mono (by linarith only [hc,hlog]), S.zero τ, ?_⟩
    intro x hx
    simpa only [Pi.zero_apply, smul_zero, dotProduct_zero, add_zero] using
      (le_of_not_ge (hg x hx))

theorem correction_fit (hw : S.Weak μ f B c L ε)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hc : 0 ≤ c) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : Bdd μ f D) (hb : expense D L ε (testCost D c L ε) + 2*log 2 ≤ B) :
    ∃ (ν : Law X) (y : X → V → ℝ), Shift μ ν B ∧ S.Mix ν L (count D L ε) y ∧
      Bdd ν (f-y) (2*√ε) := by
  have hDp := zero_lt_one.trans_le hD
  have hLp : 0 < L := by linarith only [hL]
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have htc : 0 ≤ testCost D c L ε := by
    have hlog : 0 ≤ log (L*D/(2*(ε/D))) := by
      apply log_nonneg
      rw [one_le_div (by positivity)]
      exact mul_le_mul hL ((div_le_self he.le hD).trans (he'.trans hD))
        (by positivity) hLp.le
    unfold testCost
    linarith only [hlog,h2,hc]
  obtain ⟨ν, y, hn, hm, hr, hs⟩ := S.fit hD hLp.le he he' htc hf
  let E := fun x => (f x-y x) ⬝ᵥ (f x-y x) ≤ 4*ε
  by_cases hh : (2:ℝ)⁻¹ ≤ ν.prob E
  · obtain ⟨ρ, ht, hg⟩ := Shift.on_weight (by norm_num) hh
    refine ⟨ρ, y, hn.step ht (by linarith only [hb,h2]), hm.shift ht, ?_⟩
    intro x hx
    rw [vnorm_iff (by positivity), mul_pow, sq_sqrt he.le, Pi.sub_apply]
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact hg x hx
  have hl : (2:ℝ)⁻¹ ≤ ν.prob (fun x => ¬E x) := by
    rw [Stretched.prob_not]
    linarith
  obtain ⟨ρ, ht, hg⟩ := Shift.on_weight (by norm_num) hl
  have ht' : Shift μ ρ (B - log 2) := hn.step ht (by linarith only [hb])
  obtain ⟨σ, a, ha, hat, hpair⟩ := paired hw hD hL hc he he' ht' (hr.shift ht)
  have hp := hs σ (ht.step ha (by unfold testCost; linarith)) a hat
  have hlo : 3*ε ≤ σ.E (fun x => (f x-y x) ⬝ᵥ (L • a x-y x)) := by
    refine σ.le_E_of_forall_le fun x hx => ?_
    have hh := hpair x hx
    have he₁ := lt_of_not_ge (hg x (ha.support hx))
    change 4*ε < (f x-y x) ⬝ᵥ (f x-y x) at he₁
    simp only [Pi.sub_apply] at hh
    rw [dotProduct_sub] at he₁ ⊢
    linarith only [hh, he₁]
  exfalso
  linarith only [hp,hlo,he]

end LogRank.ScaleModel.Dictionary
end

-- LogRank.ScaleModel.Allowance
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

structure Allowance where
  q : ℕ
  d : ℝ
  e : ℝ
  P : ℝ
  S : ℝ
  hd : 1 ≤ d
  he : 1 ≤ e
  hP : 1 ≤ P
  hS : 1 ≤ S

variable {X V H : Type} [Fintype X] [Fintype V] [Fintype H]
  {μ ν : Law X} {f g z : X → V → ℝ} {D N P S d e L R c ε : ℝ} {n : ℕ}
namespace Allowance
variable (a : Allowance)

def term (μ : Law X) (f : X → V → ℝ) : Prop :=
  Expressed μ a.q f a.d a.e a.P a.S

lemma admit_term (h : Expressed μ a.q f d e P S)
    (hd : d ≤ a.d) (he : e ≤ a.e) (hp : P ≤ a.P) (hs : 0 ≤ S) (hs' : S ≤ a.S) :
    a.term μ f :=
  h.mono hd he hp hs hs'

lemma admit_linear {A : Matrix V H ℝ} {y : X → H → ℝ}
    (ha : Op A P) (hy : Bdd μ y 1) (hd : 2 ≤ a.d) (he : (Fintype.card H:ℝ) ≤ a.e)
    (hp : padFactor a.q*P ≤ a.P) (hs : 2 ≤ a.S) :
    a.term μ (fun x => A *ᵥ y x) := by
  have ht := (Expressed.linear ha hy (le_rfl : (1:ℝ) ≤ 1) he 1).pad le_rfl
    (Nat.zero_le a.q)
  exact a.admit_term ht (by linarith) le_rfl hp (by norm_num) (by linarith)

def dict (X V : Type) [Fintype X] [Fintype V] (D : ℝ) (hD : 0 ≤ D) : Dictionary X V D where
  atom μ f := a.term μ f ∧ Bdd μ f D
  bound := fun h => h.2
  restrict := fun hc h => ⟨Expressed.shift h.1 hc,h.2.shift hc⟩
  zero μ := ⟨Expressed.zero μ a.q V (zero_le_one.trans a.hd) (zero_le_one.trans a.he)
    (zero_le_one.trans a.hP) (zero_le_one.trans a.hS),fun x _ => by simpa using hD⟩

abbrev full (X V : Type) [Fintype X] [Fintype V] := a.dict X V a.P (zero_le_one.trans a.hP)
abbrev unit (X V : Type) [Fintype X] [Fintype V] := a.dict X V 1 zero_le_one

lemma full_iff : (a.full X V).atom μ f ↔ a.term μ f :=
  ⟨fun h => h.1,fun h => ⟨h,Expressed.bdd h⟩⟩

lemma contractive {hD : 0 ≤ D} : (a.dict X V D hD).Contractive := by
  intro μ f h A ha
  exact ⟨Expressed.contract h.1 ha,fun x hx => (vnorm_small ha _).trans (h.2 x hx)⟩

lemma aggregate {hD : 0 ≤ D} (h : (a.dict X V D hD).Mix μ L n f)
    (hl : 0 < L) (hn : 1 ≤ N) (hn' : (n:ℝ) ≤ N) :
    Expressed μ a.q f (N*a.d) (N*a.e) (L*a.P) (a.S*N) := by
  obtain ⟨k,hk,w,g,hw,hw',hg,he⟩ := h
  have hh := Expressed.weighted (f := g) (zero_le_one.trans a.hd)
    (zero_le_one.trans a.he) (zero_le_one.trans a.hP) (zero_le_one.trans a.hS) hl hn
    (by rw [Fintype.card_fin]; exact (Nat.cast_le.mpr hk).trans hn') hw hw'
    (fun i => (hg i).1)
  exact hh.congr fun x _ => he x

def Orthogonal (μ : Law X) (z : X → V → ℝ) (c ε : ℝ) : Prop :=
  ∀ ν : Law X, Shift μ ν c → ∀ f, (a.unit X V).atom ν f →
    |ν.E (fun x => z x ⬝ᵥ f x)| ≤ ε

variable {a}

lemma Orthogonal.shift {b r : ℝ} (h : a.Orthogonal μ z c ε) (hn : Shift μ ν b)
    (hc : b+r ≤ c) : a.Orthogonal ν z r ε :=
  fun ρ hρ => h ρ (hn.step hρ hc)

lemma Orthogonal.test (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c)
    (he : Expressed ν a.q f a.d a.e (R*a.P) a.S)
    (hf : Bdd ν f R) (hr : 0 < R) :
    |ν.E (fun x => z x ⬝ᵥ f x)| ≤ R * ε := by
  have ht : a.term ν (R⁻¹ • f) := by
    unfold term
    simpa only [abs_of_pos (inv_pos.mpr hr), inv_mul_cancel_left₀ hr.ne'] using he.smul R⁻¹
  have hb : Bdd ν (R⁻¹ • f) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'] using hf.smul R⁻¹
  have hh := h ν hn _ ⟨ht,hb⟩
  simp only [Pi.smul_apply,dotProduct_smul,smul_eq_mul,Law.E_mul_left,
    abs_mul,abs_of_pos (inv_pos.mpr hr)] at hh
  exact (inv_mul_le_iff₀ hr).mp hh

end Allowance

lemma count_ge (D L ε : ℝ) : 1 ≤ (Dictionary.count D L ε:ℝ) := by
  exact_mod_cast Nat.succ_pos _

end LogRank.ScaleModel
end
