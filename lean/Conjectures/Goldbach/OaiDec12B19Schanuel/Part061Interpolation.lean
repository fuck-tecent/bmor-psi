import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part050Truncation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.ShearSplit
section

/-!
# Shear tests under rectangular splits
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit

open Circuit.BundleLabels
private lemma labelProd {A : StateSpace} {V W Ω : Type} (f : Ω → V × W) (x : A V) (y : A W) :
    label f (Wiring.pack x y) = label (fun ω => (f ω).1) x * label (fun ω => (f ω).2) y := rfl

namespace StateSpace

variable {A : StateSpace}
variable {X Y B C D E : Type}
variable [AddCommGroup Y] [AddCommGroup D] [AddCommGroup E]

private lemma zipShear (e : X ≃ B × C) (d : Y ≃+ D × E)
    (f : X → Y) (g : B → D) (h : C → E)
    (H : ∀ x, d (f x) = (g (e x).1, h (e x).2)) (p : X × Y) :
    zipChart e d.toEquiv (shear f p) =
      (shear g (zipChart e d.toEquiv p).1, shear h (zipChart e d.toEquiv p).2) := by
  change (((e p.1).1,(d (p.2 - f p.1)).1), (e p.1).2,(d (p.2 - f p.1)).2) = _
  rw [map_sub, H]
  rfl

lemma displacement_unzip [Facts] (e : X ≃ B × C) (d : Y ≃+ D × E)
    (f : X → Y) (g : B → D) (h : C → E)
    (H : ∀ x, d (f x) = (g (e x).1, h (e x).2))
    (x : A X) (y : A Y) :
    displacement g (gradeQuotient e x) (gradeQuotient d.toEquiv y) ^ 2 +
    displacement h (gradeKernel e x) (gradeKernel d.toEquiv y) ^ 2 ≤
    displacement f x y ^ 2 := by
  let z := zipChart e d.toEquiv
  have hZ (q k) : z (shear f (z.symm (q,k))) = (shear g q,shear h k) := by
    unfold z
    rw [zipShear e d f g h H, Equiv.apply_symm_apply]
  have l := dist_grade z (run (shear f) ((Wiring.pack x y))) ((Wiring.pack x y))
  rw [gradeQuotient_run z z _ _ _ hZ, gradeKernel_run z z _ _ _ hZ, gradeQuotient_zip, gradeKernel_zip] at l
  exact l

lemma displacement_pair (e : X ≃ B × C) (d : Y ≃+ D × E)
    (f : X → Y) (g : B → D) (h : C → E)
    (H : ∀ x, d (f x) = (g (e x).1, h (e x).2))
    (b : A B) (c : A C) (p : A D) (q : A E) :
    displacement f (run e.symm ((Wiring.pack b c))) (run d.toEquiv.symm ((Wiring.pack p q))) ^ 2 =
      displacement g b p ^ 2 + displacement h c q ^ 2 := by
  let z := zipChart e d.toEquiv
  have hZ : ((GateSystem.seq (shear f) z) : (GateSystem.Gate (X × Y) (GateSystem.pair (B × D) (C × E)))) = (GateSystem.seq z (GateSystem.par (shear g) (shear h))) :=
    Equiv.ext (zipShear _ _ _ _ _ H)
  have hr : run z ((Wiring.pack (run e.symm ((Wiring.pack b c))) (run d.toEquiv.symm ((Wiring.pack p q))))) =
      (Wiring.pack (((Wiring.pack b p))) (((Wiring.pack c q)))) := by
    apply BundleLabels.label_injective
    have h1 (ω : (B × D) × C × E) : e (z.symm ω).1 = (ω.1.1, ω.2.1) :=
      e.apply_symm_apply _
    have h2 (ω : (B × D) × C × E) : d (z.symm ω).2 = (ω.1.2, ω.2.2) :=
      d.apply_symm_apply _
    simp [labelProd, h1, h2]
    ac_rfl
  rw [displacement, ← dist_run z, ← run_seq, hZ, run_seq, hr, run_par, sq_pack]
  rfl

lemma displacement_pack
    (g : B → D) (h : C → E)
    (b : A B) (c : A C) (p : A D) (q : A E) :
    displacement (Prod.map g h) ((Wiring.pack b c)) ((Wiring.pack p q)) ^ 2 =
      displacement g b p ^ 2 + displacement h c q ^ 2 := by
  rw [← displacement_pair (Equiv.refl _) (AddEquiv.refl _) (Prod.map g h) _ _ (fun _ => rfl)]
  congr 2
  · exact (run_id _).symm
  · exact (run_id _).symm

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tensor
section

/-!
# Reindexing and tensor products of tight states
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

namespace StateSpace
variable {A : StateSpace}

def busReindex (e : ι ≃ κ) (x : A (ComplexDigits n ι)) : A (ComplexDigits n κ) :=
  run (ComplexDigits.reindex n e).toEquiv x

def busTensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) : A (ComplexDigits n (ι ⊕ κ)) :=
  run (ComplexDigits.binary n ι κ).toEquiv.symm ((Wiring.pack x y))

@[simp] lemma label_busReindex {Ω : Type} (f : Ω → ComplexDigits n κ) (e : ι ≃ κ)
    (x : A (ComplexDigits n ι)) :
    label f (busReindex e x) = label (fun a i => f a (e i)) x :=
  label_run ..

@[simp] lemma label_busTensor {Ω : Type} (f : Ω → ComplexDigits n (ι ⊕ κ))
    (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    label f (busTensor x y) = label (fun a i => f a (.inl i)) x *
      label (fun a j => f a (.inr j)) y := by
  rw [busTensor, label_run, label_pack]
  rfl

@[simp] lemma dist_busReindex (e : ι ≃ κ) (x y : A (ComplexDigits n ι)) :
    dist (busReindex e x) (busReindex e y) = dist x y :=
  dist_run ..

lemma sq_busTensor (x y : A (ComplexDigits n ι)) (a b : A (ComplexDigits n κ)) :
    dist (busTensor x a) (busTensor y b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 := by
  rw [busTensor, busTensor, dist_run, sq_pack]

lemma dist_busTensor_le (x y : A (ComplexDigits n ι)) (a b : A (ComplexDigits n κ)) :
    dist (busTensor x a) (busTensor y b) ≤ dist x y + dist a b := by
  rw [busTensor, busTensor, dist_run]
  exact dist_pack_le ..

lemma busReindex_anchor [Finite ι] [Finite κ] (e : ι ≃ κ) (t : ℝ) :
    busReindex e (A.anchor (ComplexDigits n ι) t) = A.anchor _ t :=
  A.run_anchor ..

lemma busTensor_anchor [Finite ι] [Finite κ] (t : ℝ) :
    busTensor (A.anchor (ComplexDigits n ι) t) (A.anchor (ComplexDigits n κ) t) = A.anchor _ t := by
  rw [busTensor, ← anchor_prod, run_anchor]

end StateSpace

namespace Microstates

variable (d : Microstates)

lemma busReindex_splice (e : ι ≃ κ) (h : n = p + q)
    (x : d.A (ComplexDigits p ι)) (y : d.A (ComplexDigits q ι)) :
    busReindex e (d.splice h x y) = d.splice h (busReindex e x) (busReindex e y) := by
  apply label_injective
  simp [splice, labelProd]
  rfl

lemma busTensor_splice (h : n = p + q)
    (x : d.A (ComplexDigits p ι)) (y : d.A (ComplexDigits q ι))
    (a : d.A (ComplexDigits p κ)) (b : d.A (ComplexDigits q κ)) :
    busTensor (d.splice h x y) (d.splice h a b) =
    d.splice h (busTensor x a) (busTensor y b) := by
  apply label_injective
  simp [splice, labelProd]
  exact mul_mul_mul_comm ..

variable [Finite ι] [Finite κ]

lemma busReindex_step (e : ι ≃ κ) :
    busReindex e (d.step ι n) = d.step κ n := by
  rw [step, step, busReindex_splice, busReindex_anchor, busReindex_anchor]

lemma busTensor_step :
    busTensor (d.step ι n) (d.step κ n) = d.step (ι ⊕ κ) n := by
  rw [step, step, step, busTensor_splice, busTensor_anchor, busTensor_anchor]

lemma grow_reindex (e : ι ≃ κ) (x : d.A (Board r ι)) (n : ℕ) :
    d.grow (busReindex e x) n = busReindex e (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busReindex_splice, busReindex_splice, busReindex_anchor, busReindex_anchor]
  · rw [busReindex_step]

lemma grow_tensor (x : d.A (Board r ι)) (y : d.A (Board r κ)) (n : ℕ) :
    d.grow (busTensor x y) n = busTensor (d.grow x n) (d.grow y n) := by
  unfold grow extendDigits
  split
  · rw [busTensor_splice, busTensor_splice, busTensor_anchor, busTensor_anchor]
  · rw [busTensor_step]

@[simp] lemma lowTest_busReindex (e : ι ≃ κ) (t) (x : d.A (Board n ι)) :
    d.lowTest t (busReindex e x) = d.lowTest t x := by
  rw [lowTest, cold, ← busReindex_anchor e]
  refine displacement_run _ _ _ (ComplexDigits.reindex _ e) ?_ _ _
  intro; rfl

@[simp] lemma highTest_busReindex (e : ι ≃ κ) (t) (x : d.A (Board n ι)) :
    d.highTest t (busReindex e x) = d.highTest t x := by
  rw [highTest, hot, ← busReindex_anchor e]
  refine displacement_run _ _ _ (ComplexDigits.reindex _ e) ?_ _ _
  intro; rfl

lemma lowTest_busTensor (t) (x : d.A (Board n ι)) (y : d.A (Board n κ)) :
    d.lowTest t (busTensor x y) ^ 2 = d.lowTest t x ^ 2 + d.lowTest t y ^ 2 := by
  rw [lowTest, cold, ← busTensor_anchor]
  exact displacement_pair _ (ComplexDigits.binary ..) _ _ _ (fun _ => rfl) _ _ _ _

lemma highTest_busTensor (t) (x : d.A (Board n ι)) (y : d.A (Board n κ)) :
    d.highTest t (busTensor x y) ^ 2 = d.highTest t x ^ 2 + d.highTest t y ^ 2 := by
  rw [highTest, hot, ← busTensor_anchor]
  exact displacement_pair _ (ComplexDigits.binary ..) _ _ _ (fun _ => rfl) _ _ _ _

private lemma smallHyp {a b c : ℕ → ℝ} (ha : Tendsto a filt (𝓝 0))
    (hb : Tendsto b filt (𝓝 0)) (hc : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2) :
    Tendsto c filt (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [← hc, Real.sqrt_sq_eq_abs] using ((ha.pow 2).add (hb.pow 2)).sqrt

variable {d} {f : d.Series ι} {g : d.Series κ}

lemma Tight.reindex (hf : d.Tight f) (e : ι ≃ κ) :
    d.Tight (fun n => busReindex e (f n)) where
  low h := by simpa using hf.low h
  high h := by simpa using hf.high h

lemma Tight.tensor (hf : d.Tight f) (hg : d.Tight g) :
    d.Tight (fun n => busTensor (f n) (g n)) where
  low h := smallHyp (hf.low h) (hg.low h) (fun _ => lowTest_busTensor ..)
  high h := smallHyp (hf.high h) (hg.high h) (fun _ => highTest_busTensor ..)

variable [Facts]

lemma Fine.reindex (hf : d.Fine f) (e : ι ≃ κ) :
    d.Fine (fun n => busReindex e (f n)) where
  tight := hf.tight.reindex e
  caps := hf.caps.mono (fun _ h => h.run (ComplexDigits.reindex _ e))
  near := by
    obtain ⟨r,h⟩ := hf.near
    exact ⟨r,h.mono (fun n hn => by rwa [← d.busReindex_step e, dist_busReindex])⟩

lemma Fine.tensor (hf : d.Fine f) (hg : d.Fine g) :
    d.Fine (fun n => busTensor (f n) (g n)) where
  tight := hf.tight.tensor hg.tight
  caps := (hf.caps.and hg.caps).mono (fun _ h => (h.1.pack h.2).run (ComplexDigits.binary ..).symm)
  near := by
    obtain ⟨r,h⟩ := hf.near
    obtain ⟨s,k⟩ := hg.near
    refine ⟨r+s,(h.and k).mono fun _ l => ?_⟩
    rw [← busTensor_step]
    exact (dist_busTensor_le ..).trans (add_le_add l.1 l.2)

variable (d)

/-- Transport a pad state by reindexing the wires. -/
def reindex (e : ι ≃ κ) (x : d.Pad ι) : d.Pad κ :=
  (x.fine.reindex e).pad

/-- Tensor two pad states, on a sum of wires. -/
def tensor (x : d.Pad ι) (y : d.Pad κ) : d.Pad (ι ⊕ κ) :=
  (x.fine.tensor y.fine).pad

variable {d} {x : d.Pad ι} {y : d.Pad κ}

lemma Realizes.reindex (hx : Realizes f x) (e : ι ≃ κ) :
    Realizes (fun n => busReindex e (f n)) (d.reindex e x) :=
  (x.fine.reindex e).realizes.congr_dist (by
    simpa using (x.realizes.eq_iff hx).mp rfl)

lemma Realizes.tensor (hx : Realizes f x) (hy : Realizes g y) :
    Realizes (fun n => busTensor (f n) (g n)) (d.tensor x y) :=
  (x.fine.tensor y.fine).realizes.congr_dist
    (smallHyp ((x.realizes.eq_iff hx).mp rfl) ((y.realizes.eq_iff hy).mp rfl)
      (fun _ => sq_busTensor ..))

variable (d)

@[simp] lemma dist_reindex (e : ι ≃ κ) (x y : d.Pad ι) :
    dist (d.reindex e x) (d.reindex e y) = dist x y :=
  tendsto_nhds_unique ((x.realizes.reindex e).dist (y.realizes.reindex e))
    (by simpa using x.realizes.dist y.realizes)

lemma isometry_reindex (e : ι ≃ κ) : Isometry (d.reindex e) :=
  Isometry.of_dist_eq (d.dist_reindex e)

lemma sq_tensor (x y : d.Pad ι) (a b : d.Pad κ) :
    dist (d.tensor x a) (d.tensor y b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 :=
  tendsto_nhds_unique
    (((x.realizes.tensor a.realizes).dist (y.realizes.tensor b.realizes)).pow 2)
    ((((x.realizes.dist y.realizes).pow 2).add ((a.realizes.dist b.realizes).pow 2)).congr
      (fun _ => (sq_busTensor ..).symm))

lemma dist_embed_reindex (e : ι ≃ κ) (x : d.A (Board n ι)) (y : d.Pad ι) :
    dist (d.embed (busReindex e x)) (d.reindex e y).val = dist (d.embed x) y.val :=
  tendsto_nhds_unique ((d.lim_embed _).dist (y.realizes.reindex e))
    (((d.lim_embed x).dist y.realizes).congr (fun _ => by rw [grow_reindex, dist_busReindex]))

lemma sq_embed_tensor (x : d.A (Board n ι)) (y : d.A (Board n κ))
    (a : d.Pad ι) (b : d.Pad κ) :
    dist (d.embed (busTensor x y)) (d.tensor a b).val ^ 2 =
      dist (d.embed x) a.val ^ 2 + dist (d.embed y) b.val ^ 2 :=
  tendsto_nhds_unique (((d.lim_embed _).dist (a.realizes.tensor b.realizes)).pow 2)
    ((((d.lim_embed x).dist a.realizes).pow 2 |>.add
      (((d.lim_embed y).dist b.realizes).pow 2)).congr
      (fun _ => by rw [grow_tensor, sq_busTensor]))

/-! ## Tensor coherence

For coherence proofs, `apply d.address_injective` then simplify `address` of each expression,
giving an equality to prove in a commutative monoid.
-/

variable {Ω : Type}

abbrev Station (Ω : Type) :=
  LimitLabel filt (fun _ => d.A.S) (fun n => Board n Ω)

/-- Address a pad state with wire names from `Ω`. -/
def address (s : ι → Ω) (x : d.Pad ι) : d.Station Ω :=
  limitLabel _ _ (fun _ w i => w (s i)) x.rep

omit [Facts] in
lemma address_injective : Function.Injective (d.address (id : ι → ι)) :=
  fun x y h => (x.realizes.eq_iff y.realizes).mpr (limitLabel_inj h)

variable {d} in
omit [Facts] in
lemma Realizes.address (hx : Realizes f x) (s : ι → Ω) :
    d.address s x = limitLabel _ _ (fun _ w i => w (s i)) f :=
  limitLabel_congr _ ((x.realizes.eq_iff hx).mp rfl)

@[simp] lemma address_reindex (s : κ → Ω) (e : ι ≃ κ) (x : d.Pad ι) :
    d.address s (d.reindex e x) = d.address (fun i => s (e i)) x := by
  rw [(x.realizes.reindex e).address, address]
  simp [limitLabel]

@[simp] lemma address_tensor (s : ι ⊕ κ → Ω) (x : d.Pad ι) (y : d.Pad κ) :
    d.address s (d.tensor x y) =
      d.address (fun i => s (.inl i)) x * d.address (fun j => s (.inr j)) y := by
  rw [(x.realizes.tensor y.realizes).address, address, address]
  simp only [limitLabel, label_busTensor, ← map_mul]
  rfl

variable [Finite α] [Finite β]

@[simp] lemma reindex_refl (x : d.Pad ι) : d.reindex (.refl _) x = x := by
  apply d.address_injective
  rw [address_reindex]; rfl

lemma reindex_trans (e : ι ≃ κ) (g : κ ≃ α) (x : d.Pad ι) :
    d.reindex (e.trans g) x = d.reindex g (d.reindex e x) := by
  apply d.address_injective
  simp

@[simp] lemma reindex_symm (e : ι ≃ κ) (x : d.Pad ι) :
    d.reindex e.symm (d.reindex e x) = x := by
  simp [← reindex_trans]

@[simp] lemma reindex_symm' (e : ι ≃ κ) (y : d.Pad κ) :
    d.reindex e (d.reindex e.symm y) = y := d.reindex_symm e.symm y

lemma reindex_tensor (e : ι ≃ α) (g : κ ≃ β) (x : d.Pad ι) (y : d.Pad κ) :
    d.reindex (e.sumCongr g) (d.tensor x y) = d.tensor (d.reindex e x) (d.reindex g y) := by
  apply d.address_injective
  simp

lemma tensor_comm (x : d.Pad ι) (y : d.Pad κ) :
    d.reindex (Equiv.sumComm ..) (d.tensor x y) = d.tensor y x := by
  apply d.address_injective
  simp [mul_comm]

lemma tensor_assoc (x : d.Pad ι) (y : d.Pad κ) (z : d.Pad α) :
    d.reindex (Equiv.sumAssoc ..) (d.tensor (d.tensor x y) z) =
      d.tensor x (d.tensor y z) := by
  apply d.address_injective
  simp [mul_assoc]

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.FiniteTensor
section

/-!
# Finite tensor products of tight states
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

variable {S : α → Type} {Ω : Type}

namespace Microstates

def unpeel (i : α) (S : α → Type) :
    S i ⊕ (Σ j : {j // j ≠ i}, S j) ≃ Sigma S :=
  Equiv.ofBijective (Sum.elim (Sigma.mk i) fun j => ⟨j.1.1, j.2⟩) (by
    constructor
    · rintro (x|⟨⟨j,hj⟩,x⟩) (y|⟨⟨k,hk⟩,y⟩) h
      · cases h; rfl
      · exact (hk (congrArg Sigma.fst h).symm).elim
      · exact (hj (congrArg Sigma.fst h)).elim
      · cases h; rfl
    · rintro ⟨j,x⟩
      by_cases h : j = i
      · subst j; exact ⟨.inl x,rfl⟩
      · exact ⟨.inr ⟨⟨j,h⟩,x⟩,rfl⟩)

@[simp] lemma unpeel_inl (i : α) (x : S i) :
    unpeel i S (.inl x) = ⟨i,x⟩ := rfl

@[simp] lemma unpeel_inr (i : α) (y : Σ j : {j // j ≠ i}, S j) :
    unpeel i S (.inr y) = ⟨y.1.1, y.2⟩ := rfl

end Microstates

namespace StateSpace
variable {A : StateSpace}

def digitTensorFamily [Finite α] (x : ∀ i, A (ComplexDigits n (S i))) : A (ComplexDigits n (Sigma S)) :=
  run (ComplexDigits.sigma n S).toEquiv.symm (packPi x)

lemma label_digitTensorFamily [Fintype α] (s : Ω → ComplexDigits n (Sigma S)) (x : ∀ i, A (ComplexDigits n (S i))) :
    label s (digitTensorFamily x) = ∏ i, label (fun a j => s a ⟨i,j⟩) (x i) := by
  rw [digitTensorFamily, label_run, label_packPi]
  rfl

lemma digitTensorFamily_splitAt [Finite α] (x : ∀ i, A (ComplexDigits n (S i))) (i : α) :
    digitTensorFamily x = busReindex (Microstates.unpeel i S) (busTensor (x i)
      (digitTensorFamily (fun j : {j // j ≠ i} => x j))) := by
  classical
  let := Fintype.ofFinite α
  apply label_injective
  rw [label_digitTensorFamily, label_busReindex, label_busTensor, label_digitTensorFamily,
    Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

lemma sq_digitTensorFamily [Fintype α] (x y : ∀ i, A (ComplexDigits n (S i))) :
    dist (digitTensorFamily x) (digitTensorFamily y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [digitTensorFamily, digitTensorFamily, dist_run, sq_packPi]

end StateSpace

namespace Microstates

variable (d : Microstates)

section Empty
variable [Finite ι] [IsEmpty ι]

local instance {V W : Type} [Subsingleton V] [Subsingleton W] :
    Subsingleton (GateSystem.pair V W) := inferInstanceAs (Subsingleton (V × W))
instance : Subsingleton (d.Pad ι) where
  allEq x y := x.realizes.unique (Subsingleton.elim y.rep x.rep ▸ y.realizes)

lemma address_empty (s : ι → Ω) (x : d.Pad ι) : d.address s x = 1 := by
  rw [address, limitLabel, ← map_one (cut ..)]
  congr 1
  funext n
  exact label_eq.mpr ⟨Equiv.ofUnique _ Unit, fun _ => rfl, Subsingleton.elim ..⟩

lemma fine_empty [Facts] (f : d.Series ι) : d.Fine f where
  near := Subsingleton.elim f (d.step ι) ▸ UL.Near.refl _
  caps := .of_forall (fun n => by
    rw [Subsingleton.elim (f n) (d.cold _)]
    exact caps_anchor _ le_rfl d.ok)
  tight := {
    low := fun _ => tendsto_const_nhds.congr (fun _ => (dist_eq_zero.mpr (Subsingleton.elim ..)).symm)
    high := fun _ => tendsto_const_nhds.congr (fun _ => (dist_eq_zero.mpr (Subsingleton.elim ..)).symm)
  }

end Empty

variable [∀ i, Finite (S i)]

lemma grow_tensorFamily [fi : Finite α] (x : ∀ i, d.A (Board r (S i))) (n : ℕ) :
    d.grow (digitTensorFamily x) n = digitTensorFamily (fun i => d.grow (x i) n) := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    conv_rhs => rw [digitTensorFamily_splitAt _ i]
    rw [digitTensorFamily_splitAt x i, grow_reindex, grow_tensor, ih]

variable {d} [Facts]

lemma Fine.tensorFamily [fi : Finite α] {f : ∀ i, d.Series (S i)} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorFamily (fun i => f i n)) := by
  induction α, fi using nary_induction_fin with
  | empty => exact d.fine_empty _
  | peel α i ih =>
    conv => enter [2, n]; rw [digitTensorFamily_splitAt _ i]
    exact ((h i).tensor (ih (fun j => h j))).reindex _

variable (d)

/-- Finite tensor of pad states. -/
def tensorFamily [Finite α] (x : ∀ i, d.Pad (S i)) : d.Pad (Sigma S) :=
  (Fine.tensorFamily (fun i => (x i).fine)).pad

variable {d} in
lemma Realizes.tensorFamily [Finite α] {f : ∀ i, d.Series (S i)} {x : ∀ i, d.Pad (S i)}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorFamily (fun i => f i n)) (d.tensorFamily x) := by
  apply (Fine.tensorFamily (fun i => (x i).fine)).realizes.congr_dist
  let := Fintype.ofFinite α
  simpa [← sq_digitTensorFamily, Real.sqrt_sq dist_nonneg] using
    (tendsto_finsetSum Finset.univ (fun i _ => (((x i).realizes.eq_iff (h i)).mp rfl).pow 2)).sqrt

lemma sq_tensorFamily [Fintype α] (x y : ∀ i, d.Pad (S i)) :
    dist (d.tensorFamily x) (d.tensorFamily y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 :=
  tendsto_nhds_unique
    (((Realizes.tensorFamily (fun i => (x i).realizes)).dist
      (Realizes.tensorFamily (fun i => (y i).realizes))).pow 2)
    ((tendsto_finsetSum _ (fun i _ => ((x i).realizes.dist (y i).realizes).pow 2)).congr
      (fun _ => (sq_digitTensorFamily ..).symm))

lemma sq_embed_tensorFamily [Fintype α] (x : ∀ i, d.A (Board r (S i))) (y : ∀ i, d.Pad (S i)) :
    dist (d.embed (digitTensorFamily x)) (d.tensorFamily y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 :=
  tendsto_nhds_unique
    (((d.lim_embed _).dist (Realizes.tensorFamily (fun i => (y i).realizes))).pow 2)
    ((tendsto_finsetSum _ (fun i _ => ((d.lim_embed (x i)).dist (y i).realizes).pow 2)).congr
      (fun _ => by rw [grow_tensorFamily, sq_digitTensorFamily]))

@[simp] lemma address_tensorFamily [Fintype α] (s : Sigma S → Ω) (x : ∀ i, d.Pad (S i)) :
    d.address s (d.tensorFamily x) = ∏ i, d.address (fun j => s ⟨i,j⟩) (x i) := by
  rw [(Realizes.tensorFamily (fun i => (x i).realizes)).address]
  simp only [limitLabel, address, label_digitTensorFamily, ← map_prod]
  congr 1
  funext n
  rw [Finset.prod_apply]

lemma tensorFamily_splitAt [Finite α] (x : ∀ i, d.Pad (S i)) (i : α) :
    d.tensorFamily x = d.reindex (unpeel i S)
      (d.tensor (x i) (d.tensorFamily (fun j : {j // j ≠ i} => x j))) := by
  classical
  let := Fintype.ofFinite α
  apply d.address_injective
  simp
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

end Microstates

namespace StateSpace

variable {A : StateSpace}

/-- Assemble finite states on a product. -/
def digitTensorRows [Finite α] (x : α → A (ComplexDigits n ι)) : A (ComplexDigits n (α × ι)) :=
  run (ComplexDigits.curry n α ι).toEquiv.symm (packPi x)

lemma digitTensorRows_eq [Finite α] (x : α → A (ComplexDigits n ι)) :
    digitTensorRows x = busReindex (Equiv.sigmaEquivProd α ι)
      (digitTensorFamily x) := by
  apply label_injective
  rw [digitTensorRows, label_busReindex, digitTensorFamily, label_run, label_run]
  rfl

end StateSpace

namespace Microstates

variable (d : Microstates) [Finite ι]

lemma grow_tensorRows [Finite α] (x : α → d.A (Board r ι)) (n : ℕ) :
    d.grow (digitTensorRows x) n = digitTensorRows (fun i => d.grow (x i) n) := by
  rw [digitTensorRows_eq, grow_reindex, grow_tensorFamily, ← digitTensorRows_eq]

variable [Facts]

/-- Assemble pad states on a product. -/
def tensorRows [Finite α] (x : α → d.Pad ι) : d.Pad (α × ι) :=
  d.reindex (Equiv.sigmaEquivProd α ι) (d.tensorFamily x)

variable {d}

lemma Realizes.tensorRows [Finite α] {f : α → d.Series ι} {x : α → d.Pad ι}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorRows (fun i => f i n)) (d.tensorRows x) := by
  simp_rw [digitTensorRows_eq]
  exact (Realizes.tensorFamily h).reindex _

lemma Fine.tensorRows [Finite α] {f : α → d.Series ι} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorRows (fun i => f i n)) := by
  simp_rw [digitTensorRows_eq]
  exact (Fine.tensorFamily h).reindex _

variable (d) [Fintype α]

lemma sq_tensorRows (x y : α → d.Pad ι) :
    dist (d.tensorRows x) (d.tensorRows y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [tensorRows, tensorRows, dist_reindex, sq_tensorFamily]

lemma sq_embed_tensorRows (x : α → d.A (Board r ι)) (y : α → d.Pad ι) :
    dist (d.embed (digitTensorRows x)) (d.tensorRows y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 := by
  rw [digitTensorRows_eq, tensorRows, dist_embed_reindex, sq_embed_tensorFamily]

@[simp] lemma address_tensorRows (s : α × ι → Ω) (x : α → d.Pad ι) :
    d.address s (d.tensorRows x) = ∏ i, d.address (fun j => s (i,j)) (x i) := by
  rw [tensorRows, address_reindex, address_tensorFamily]
  rfl

end Microstates

namespace StateSpace

variable {A : StateSpace}

/-- Assemble finite single-wire states. -/
def digitTensorScalars [Finite α] (x : α → A (ComplexDigits n Unit)) : A (ComplexDigits n α) :=
  run (ComplexDigits.singles n α).toEquiv.symm (packPi x)

lemma digitTensorScalars_eq [Finite α] (x : α → A (ComplexDigits n Unit)) :
    digitTensorScalars x = busReindex ((Equiv.sigmaEquivProd α Unit).trans (Equiv.prodPUnit α))
      (digitTensorFamily x) := by
  apply label_injective
  rw [digitTensorScalars, label_busReindex, digitTensorFamily, label_run, label_run]
  rfl

end StateSpace

namespace Microstates

variable (d : Microstates)

lemma grow_tensorScalars [Finite α] (x : α → d.A (Board r Unit)) (n : ℕ) :
    d.grow (digitTensorScalars x) n = digitTensorScalars (fun i => d.grow (x i) n) := by
  rw [digitTensorScalars_eq, grow_reindex, grow_tensorFamily, ← digitTensorScalars_eq]

variable [Facts]

/-- Assemble pad single-wire states. -/
def tensorScalars [Finite α] (x : α → d.Pad Unit) : d.Pad α :=
  d.reindex ((Equiv.sigmaEquivProd α Unit).trans (Equiv.prodPUnit α)) (d.tensorFamily x)

variable {d}

lemma Realizes.tensorScalars [Finite α] {f : α → d.Series Unit} {x : α → d.Pad Unit}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorScalars (fun i => f i n)) (d.tensorScalars x) := by
  simp_rw [digitTensorScalars_eq]
  exact (Realizes.tensorFamily h).reindex _

lemma Fine.tensorScalars [Finite α] {f : α → d.Series Unit} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorScalars (fun i => f i n)) := by
  simp_rw [digitTensorScalars_eq]
  exact (Fine.tensorFamily h).reindex _

variable (d) [Fintype α]

lemma sq_tensorScalars (x y : α → d.Pad Unit) :
    dist (d.tensorScalars x) (d.tensorScalars y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [tensorScalars, tensorScalars, dist_reindex, sq_tensorFamily]

lemma sq_embed_tensorScalars (x : α → d.A (Board r Unit)) (y : α → d.Pad Unit) :
    dist (d.embed (digitTensorScalars x)) (d.tensorScalars y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 := by
  rw [digitTensorScalars_eq, tensorScalars, dist_embed_reindex, sq_embed_tensorFamily]

@[simp] lemma address_tensorScalars (s : α → Ω) (x : α → d.Pad Unit) :
    d.address s (d.tensorScalars x) = ∏ i, d.address (fun _ => s i) (x i) := by
  rw [tensorScalars, address_reindex, address_tensorFamily]
  rfl

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Convexity
section

/-!
# Convexity of tight states

The tight states form a closed subset of the ultralimit, stable under
geodesics and disk interpolation. They inherit completeness and the CAT(0)
inequality.
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

namespace Microstates
open StateSpace

section WMaps

variable {A : StateSpace} {X Y : Type}

lemma wMap_pack_left (x : A X) : WMap (fun y : A Y => (Wiring.pack x y)) where
  continuous := (isometry_pack_left _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ x) u v h

lemma wMap_pack_right (y : A Y) : WMap (fun x : A X => (Wiring.pack x y)) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ y) v h

end WMaps

section Stable

variable {X Y : Type 1}
  [MetricSpace X] [Space X] [WSpace X]
  [MetricSpace Y] [Space Y] [WSpace Y]

private def Stable (s : Set X) : Prop := Geoconvex s ∧ WClosed s ∧ IsClosed s

private lemma Stable.inter {s t : Set X} (h : Stable s) (k : Stable t) : Stable (s ∩ t) :=
  ⟨h.1.inter k.1,
    fun a ha => ⟨h.2.1 a (fun z => (ha z).1), k.2.1 a (fun z => (ha z).2)⟩,
    h.2.2.inter k.2.2⟩

private lemma Stable.iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, Stable (s i)) :
    Stable (⋂ i, s i) :=
  ⟨Geoconvex.iInter fun i => (h i).1,
    fun a ha => Set.mem_iInter.mpr fun i =>
      (h i).2.1 a (fun z => Set.mem_iInter.mp (ha z) i),
    isClosed_iInter fun i => (h i).2.2⟩

private lemma stable_dist {f g : X → Y} (if' : Isometry f) (ig : Isometry g)
    (wf : WMap f) (wg : WMap g) (ε : ℝ) :
    Stable {x | dist (f x) (g x) ≤ ε} := by
  refine ⟨?_, ?_, isClosed_le (wf.continuous.dist wg.continuous) continuous_const⟩
  · intro a ha b hb t
    simp only [Set.mem_ofPred_eq, if'.map_chord, ig.map_chord]
    exact (dist_chord_le ..).trans
      ((add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left hb t.2.1)).trans (le_of_eq (by ring)))
  · intro a ha
    let fa : C(Circle, Y) := ⟨_, wf.continuous.comp a.continuous⟩
    let ga : C(Circle, Y) := ⟨_, wg.continuous.comp a.continuous⟩
    have hk := lipschitz_wCenter.dist_le_mul fa ga
    rw [NNReal.coe_one, one_mul] at hk
    simp only [Set.mem_ofPred_eq, wf.map a fa (fun _ => rfl), wg.map a ga (fun _ => rfl)]
    exact hk.trans ((ContinuousMap.dist_le
      (le_trans dist_nonneg (ha 1))).mpr ha)
end Stable

variable (d : Microstates) {ι : Type} [Finite ι]

private lemma stable_probe (n t : ℕ) (ε : ℝ) :
    Stable {x : d.A (Board n ι) | d.lowTest t x ≤ ε ∧ d.highTest t x ≤ ε} := by
  refine Stable.inter (s := {x | d.lowTest t x ≤ ε}) (t := {x | d.highTest t x ≤ ε}) ?_ ?_
  · exact stable_dist ((isometry_run (shear (tiny n t ι))).comp (isometry_pack_left (d.cold _)))
      (isometry_pack_left (d.cold _)) ((PreservesInterpolation.wMap_run _).comp (wMap_pack_left _))
      (wMap_pack_left _) ε
  · exact stable_dist
      ((isometry_run (shear (coarse n t ι))).comp (isometry_pack_right (d.hot _)))
      (isometry_pack_right (d.hot _)) ((PreservesInterpolation.wMap_run _).comp (wMap_pack_right _))
      (wMap_pack_right _) ε

private lemma stable_limSet {s : ∀ n, Set (d.A (Board n ι))} (hs : ∀ n, Stable (s n)) :
    Stable (UL.limSet s : Set (d.Ambient ι)) :=
  have h := Eventually.of_forall (f := filt) (fun n => (hs n).1)
  ⟨UL.geoconvex_limSet h, UL.wClosed_limSet h (.of_forall fun n => (hs n).2.1),
    UL.isClosed_limSet _⟩

private lemma tightSet_eq :
    d.tightSet ι = UL.limSet (fun _ => {x | d.Capped x}) ∩
      ⋂ t, ⋂ (_ : Probe t), ⋂ ε, ⋂ (_ : 0 < ε),
        UL.limSet (fun n => {x | d.lowTest (t n) x ≤ ε ∧ d.highTest (t n) x ≤ ε}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨f, hf, hf'⟩
    refine ⟨⟨_, hf, hf'.caps⟩, fun t ht ε hε => ⟨_, hf, ?_⟩⟩
    filter_upwards [(hf'.tight.low ht).eventually_lt_const hε,
      (hf'.tight.high ht).eventually_lt_const hε] with n hl hh
    exact ⟨hl.le, hh.le⟩
  · rintro ⟨⟨f, hf, hcap⟩, h⟩
    have main (t) (ht : Probe t) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in filt, d.lowTest (t n) (f n) < ε ∧ d.highTest (t n) (f n) < ε := by
      obtain ⟨g, hg, hg'⟩ := h t ht (ε/2) (half_pos hε)
      filter_upwards [hg', ((hf.eq_iff hg).mp rfl).eventually_lt_const
        (show 0 < ε/4 by positivity)] with n hs he
      obtain ⟨a,b⟩ := hs
      exact ⟨lt_of_le_of_lt (lowTest_le _ _ _ (g n)) (by linarith only [a, he]),
        lt_of_le_of_lt (highTest_le _ _ _ (g n)) (by linarith only [b, he])⟩
    exact ⟨_, hf, hf.bounded, hcap,
      (fun {t} ht => tendsto_order.2
        ⟨fun _ hb => .of_forall fun _ => hb.trans_le (lowTest_nonneg ..),
          fun ε hε => (main t ht ε hε).mono fun _ h => h.1⟩),
      (fun {t} ht => tendsto_order.2
        ⟨fun _ hb => .of_forall fun _ => hb.trans_le (highTest_nonneg ..),
          fun ε hε => (main t ht ε hε).mono fun _ h => h.2⟩)⟩

section
variable [StateSpace.Facts]

omit [Finite ι] in
private lemma stable_caps (n) : Stable {x : d.A (Board n ι) | d.Capped x} :=
  ⟨fun _ ha _ hb t => Caps.chord ha hb t, caps_wCenter, isClosed_caps _ _⟩

private lemma stable_tightSet : Stable (d.tightSet ι) := by
  rw [tightSet_eq]
  exact Stable.inter (stable_limSet d (stable_caps d)) (Stable.iInter fun _ =>
    Stable.iInter fun _ => Stable.iInter fun _ => Stable.iInter fun _ =>
      stable_limSet d (fun _ => stable_probe ..))

lemma geoconvex_tightSet : Geoconvex (d.tightSet ι) := (stable_tightSet d).1
lemma wClosed_tightSet : WClosed (d.tightSet ι) := (stable_tightSet d).2.1
lemma isClosed_tightSet : IsClosed (d.tightSet ι) := (stable_tightSet d).2.2

instance : CompleteSpace (d.Pad ι) := (isClosed_tightSet d).completeSpace_coe
instance : Space (d.Pad ι) := (geoconvex_tightSet d).space
instance : WSpace (d.Pad ι) := (wClosed_tightSet d).space
instance : DiskSpace (d.Pad ι) := (wClosed_tightSet d).disk

variable {d}

lemma Pad.wMap_val : WMap (Pad.val (d := d) (ι := ι)) :=
  (wClosed_tightSet d).wMap_val

lemma Pad.val_chord (x y : d.Pad ι) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  Pad.isometry_val.map_chord x y t

lemma Realizes.chord {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) (t : I) :
    Realizes (fun n => chord (f n) (g n) t) (chord x y t) := by
  rw [Realizes, Pad.val_chord]
  exact UL.Lim.chord hx hy tendsto_const_nhds
end

variable {d}

/-- Continuous convergence test formulation. -/
def RealizesC {K : Type*} [TopologicalSpace K]
    (f : ∀ n, C(K, d.A (Board n ι))) (x : C(K, d.Pad ι)) : Prop :=
  ∀ ⦃s : ℕ → K⦄ ⦃t⦄, Tendsto s filt (𝓝 t) → Realizes (fun n => f n (s n)) (x t)

section
variable [StateSpace.Facts]

lemma RealizesC.wCenter {f : ∀ n, C(Circle, d.A (Board n ι))} {x : C(Circle, d.Pad ι)}
    (h : RealizesC f x) :
    Realizes (fun n => wCenter (f n)) (wCenter x) := by
  let v : C(Circle, d.Ambient ι) := ⟨_, Pad.continuous_val.comp x.continuous⟩
  rw [Realizes, Pad.wMap_val.map x v (fun _ => rfl)]
  exact UL.LimC.wCenter h

lemma exists_realizesC_caps {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (x : C(K, d.Pad ι)) :
    ∃ f, RealizesC f x ∧ ∀ᶠ n in filt, ∀ t, d.Capped (f n t) := by
  let v : C(K, d.Ambient ι) := ⟨_, Pad.continuous_val.comp x.continuous⟩
  exact UL.exists_limC_mem (.of_forall fun n => (stable_caps d n).1) v (fun t =>
    ⟨_, (x t).realizes, (x t).fine.caps⟩)

end

lemma exists_realizesC {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (x : C(K, d.Pad ι)) : ∃ f, RealizesC f x :=
  UL.exists_limC ⟨_, Pad.continuous_val.comp x.continuous⟩

variable (d) {p q n r : ℕ}

lemma wMap_extendDigits (h : n = p+r+q) : WMap (d.extendDigits (ι := ι) p q h) :=
  (PreservesInterpolation.wMap_run _).comp ((wMap_pack_right _).comp
    ((PreservesInterpolation.wMap_run _).comp (wMap_pack_left _)))

lemma wMap_grow (r n) : WMap (fun x : d.A (Board r ι) => d.grow x n) := by
  by_cases h : r ≤ n
  · simpa only [grow_eq _ h] using (d.wMap_extendDigits (ι := ι) (p := n-r) (q := n-r)
      (r := r+r) (n := n+n) (by omega))
  · simp only [grow, dite_eq_right h]
    refine ⟨continuous_const, fun a b hb => ?_⟩
    have e : ContinuousMap.const _ (d.step ι n) = b := ContinuousMap.ext hb
    rw [← e, wCenter_const]

lemma wMap_embed : WMap (d.embed (r := r) (ι := ι)) := by
  refine ⟨d.isometry_embed.continuous, fun a b hab => ?_⟩
  let v (n) : C(Circle, d.A (Board n ι)) :=
    ⟨_, (d.wMap_grow r n).continuous.comp a.continuous⟩
  have h : UL.LimC (fun n => v n) b := by
    intro s t ht
    rw [← hab]
    apply (d.lim_embed _).congr_dist
    have h := tendsto_const_nhds (x := a t) |>.dist ((a.continuous.tendsto t).comp ht)
    rw [dist_self] at h
    exact h.congr' ((eventually_large r).mono fun _ h => (d.dist_grow h ..).symm)
  exact ((d.lim_embed _).congr
    (.of_forall fun n => (d.wMap_grow r n).map a (v n) (fun _ => rfl))).unique h.wCenter

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Grading
section

/-!
# Splitting by grading

This asymmetric construction is an ℓ² contraction retracting the tensor map.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

variable [Facts]

namespace StateSpace
variable {A : StateSpace}

def busQ (x : A (ComplexDigits n (ι ⊕ κ))) : A (ComplexDigits n ι) :=
  gradeQuotient (ComplexDigits.binary ..).toEquiv x

def busK (x : A (ComplexDigits n (ι ⊕ κ))) : A (ComplexDigits n κ) :=
  gradeKernel (ComplexDigits.binary ..).toEquiv x

@[simp] lemma busQ_tensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    busQ (busTensor x y) = x := gradeQuotient_pack ..

@[simp] lemma busK_tensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    busK (busTensor x y) = y := gradeKernel_pack ..

lemma dist_busQ (x y : A (ComplexDigits n (ι ⊕ κ))) :
    dist (busQ x) (busQ y) ≤ dist x y := dist_gradeQuotient ..

lemma dist_busK (x y : A (ComplexDigits n (ι ⊕ κ))) :
    dist (busK x) (busK y) ≤ dist x y := dist_gradeKernel ..

end StateSpace

namespace Microstates
variable (d : Microstates)

lemma busQ_splice (h : n = p + q)
    (x : d.A (ComplexDigits p (ι ⊕ κ))) (y : d.A (ComplexDigits q (ι ⊕ κ))) :
    busQ (d.splice h x y) = d.splice h (busQ x) (busQ y) := by
  rw [busQ, splice,
    gradeQuotient_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
      _ _ (ComplexDigits.chart p q h ι).symm (ComplexDigits.chart p q h κ).symm (fun _ _ => rfl),
    gradeQuotient_zip]
  rfl

lemma busK_splice (h : n = p + q)
    (x : d.A (ComplexDigits p (ι ⊕ κ))) (y : d.A (ComplexDigits q (ι ⊕ κ))) :
    busK (d.splice h x y) = d.splice h (busK x) (busK y) := by
  rw [busK, splice,
    gradeKernel_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
      _ _ (ComplexDigits.chart p q h ι).symm (ComplexDigits.chart p q h κ).symm (fun _ _ => rfl),
    gradeKernel_zip]
  rfl

variable [Finite ι] [Finite κ]

lemma busQ_step : busQ (d.step (ι ⊕ κ) n) = d.step ι n := by
  rw [← busTensor_step, busQ_tensor]

lemma busK_step : busK (d.step (ι ⊕ κ) n) = d.step κ n := by
  rw [← busTensor_step, busK_tensor]

lemma grow_busQ (x : d.A (Board r (ι ⊕ κ))) (n) :
    d.grow (busQ x) n = busQ (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busQ_splice, busQ_splice]
    simp [busQ, cold, hot, gradeQuotient_anchor]
  · rw [busQ_step]

lemma grow_busK (x : d.A (Board r (ι ⊕ κ))) (n) :
    d.grow (busK x) n = busK (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busK_splice, busK_splice]
    simp [busK, cold, hot, gradeKernel_anchor]
  · rw [busK_step]

omit [Facts] in
private lemma compPair {a b c : ℝ} (hc : 0 ≤ c) (h : a^2 + b^2 ≤ c^2) :
    a ≤ c ∧ b ≤ c :=
  ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg b)).trans h) hc,
   le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg a)).trans h) hc⟩

lemma lowTest_splitGrade (x : d.A (Board n (ι ⊕ κ))) (t) :
    d.lowTest t (busQ x) ≤ d.lowTest t x ∧ d.lowTest t (busK x) ≤ d.lowTest t x := by
  apply compPair (lowTest_nonneg ..)
  have l := displacement_unzip (ComplexDigits.binary _ ι κ).toEquiv (ComplexDigits.binary _ ι κ)
    (tiny n t _) (tiny n t _) (tiny n t _) (fun _ => rfl) (d.cold _) x
  rw [cold, gradeQuotient_anchor, gradeKernel_anchor] at l
  exact l

lemma highTest_splitGrade (x : d.A (Board n (ι ⊕ κ))) (t) :
    d.highTest t (busQ x) ≤ d.highTest t x ∧ d.highTest t (busK x) ≤ d.highTest t x := by
  apply compPair (highTest_nonneg ..)
  have l := displacement_unzip (ComplexDigits.binary _ ι κ).toEquiv (ComplexDigits.binary _ ι κ)
    (coarse n t _) (coarse n t _) (coarse n t _) (fun _ => rfl) x (d.hot _)
  rw [hot, gradeQuotient_anchor, gradeKernel_anchor] at l
  exact l

variable {d} {f : d.Series (ι ⊕ κ)}

lemma Tight.leftGrade (hf : d.Tight f) : d.Tight (fun n => busQ (f n)) where
  low h := squeeze_zero (fun _ => lowTest_nonneg ..) (fun _ => (lowTest_splitGrade ..).1) (hf.low h)
  high h := squeeze_zero (fun _ => highTest_nonneg ..) (fun _ => (highTest_splitGrade ..).1) (hf.high h)

lemma Fine.leftGrade (hf : d.Fine f) : d.Fine (fun n => busQ (f n)) where
  tight := hf.tight.leftGrade
  caps := hf.caps.mono (fun _ h => h.gradeQuotient (.of_addEquiv (ComplexDigits.binary ..)))
  near := by
    obtain ⟨a,h⟩ := hf.near
    refine ⟨a,h.mono (fun n l => ?_)⟩
    exact (congrArg (dist (busQ (f n))) (d.busQ_step (ι:=ι) (κ:=κ)).symm).trans_le
      ((dist_busQ ..).trans l)

lemma Tight.rightGrade (hf : d.Tight f) : d.Tight (fun n => busK (f n)) where
  low h := squeeze_zero (fun _ => lowTest_nonneg ..) (fun _ => (lowTest_splitGrade ..).2) (hf.low h)
  high h := squeeze_zero (fun _ => highTest_nonneg ..) (fun _ => (highTest_splitGrade ..).2) (hf.high h)

lemma Fine.rightGrade (hf : d.Fine f) : d.Fine (fun n => busK (f n)) where
  tight := hf.tight.rightGrade
  caps := hf.caps.mono (fun _ h => h.gradeKernel (.of_addEquiv (ComplexDigits.binary ..)))
  near := by
    obtain ⟨a,h⟩ := hf.near
    refine ⟨a,h.mono (fun n l => ?_)⟩
    exact (congrArg (dist (busK (f n))) (d.busK_step (ι:=ι) (κ:=κ)).symm).trans_le
      ((dist_busK ..).trans l)

variable (d) in
/-- Split by grading. -/
def splitGrade (x : d.Pad (ι ⊕ κ)) : d.Pad ι × d.Pad κ :=
  (x.fine.leftGrade.pad, x.fine.rightGrade.pad)

variable {x : d.Pad (ι ⊕ κ)}

lemma Realizes.leftGrade (hx : Realizes f x) :
    Realizes (fun n => busQ (f n)) (d.splitGrade x).1 :=
  x.fine.leftGrade.realizes.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_busQ ..) ((x.realizes.eq_iff hx).mp rfl))

lemma Realizes.rightGrade (hx : Realizes f x) :
    Realizes (fun n => busK (f n)) (d.splitGrade x).2 :=
  x.fine.rightGrade.realizes.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_busK ..) ((x.realizes.eq_iff hx).mp rfl))

lemma Realizes.splitGrade_eq {y : d.Pad ι} {z : d.Pad κ} {g : d.Series ι} {h : d.Series κ}
    (hx : Realizes f x) (hy : Realizes g y) (hz : Realizes h z)
    (hq : ∀ n, busQ (f n) = g n) (hk : ∀ n, busK (f n) = h n) :
    d.splitGrade x = (y,z) :=
  Prod.ext
    (hx.leftGrade.unique (hy.congr (.of_forall (fun n => (hq n).symm))))
    (hx.rightGrade.unique (hz.congr (.of_forall (fun n => (hk n).symm))))

variable (d)

@[simp] lemma splitGrade_tensor (x : d.Pad ι) (y : d.Pad κ) :
    d.splitGrade (d.tensor x y) = (x,y) :=
  (x.realizes.tensor y.realizes).splitGrade_eq x.realizes y.realizes
    (fun _ => busQ_tensor ..) (fun _ => busK_tensor ..)

lemma sq_splitGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).1 (d.splitGrade y).1 ^ 2 + dist (d.splitGrade x).2 (d.splitGrade y).2 ^ 2 ≤ dist x y ^ 2 :=
  le_of_tendsto_of_tendsto'
    (((x.realizes.leftGrade.dist y.realizes.leftGrade).pow 2).add
      ((x.realizes.rightGrade.dist y.realizes.rightGrade).pow 2))
    ((x.realizes.dist y.realizes).pow 2)
    (fun _ => dist_grade ..)

lemma dist_leftGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).1 (d.splitGrade y).1 ≤ dist x y :=
  (compPair dist_nonneg (d.sq_splitGrade x y)).1

lemma dist_rightGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).2 (d.splitGrade y).2 ≤ dist x y :=
  (compPair dist_nonneg (d.sq_splitGrade x y)).2

lemma sq_embed_splitGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busQ x)) (d.splitGrade y).1.val ^ 2 +
    dist (d.embed (busK x)) (d.splitGrade y).2.val ^ 2 ≤
    dist (d.embed x) y.val ^ 2 :=
  le_of_tendsto_of_tendsto'
    ((((d.lim_embed _).dist y.realizes.leftGrade).pow 2).add
      (((d.lim_embed _).dist y.realizes.rightGrade).pow 2))
    (((d.lim_embed x).dist y.realizes).pow 2)
    (fun _ => by rw [grow_busQ, grow_busK]; exact dist_grade ..)

lemma dist_embed_leftGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busQ x)) (d.splitGrade y).1.val ≤ dist (d.embed x) y.val :=
  (compPair dist_nonneg (d.sq_embed_splitGrade x y)).1

lemma dist_embed_rightGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busK x)) (d.splitGrade y).2.val ≤ dist (d.embed x) y.val :=
  (compPair dist_nonneg (d.sq_embed_splitGrade x y)).2

variable [Finite α] [Finite β]

lemma splitGrade_reindex (e : ι ≃ α) (h : κ ≃ β) (x : d.Pad (ι ⊕ κ)) :
    d.splitGrade (d.reindex (e.sumCongr h) x) =
      (d.reindex e (d.splitGrade x).1, d.reindex h (d.splitGrade x).2) :=
  (x.realizes.reindex _).splitGrade_eq (x.realizes.leftGrade.reindex _) (x.realizes.rightGrade.reindex _)
    (fun _ => gradeQuotient_run _ _ _ _ (ComplexDigits.reindex _ h).toEquiv (by intros; rfl) _)
    (fun _ => gradeKernel_run _ _ _ (ComplexDigits.reindex _ e).toEquiv _ (by intros; rfl) _)

lemma splitGrade_zip (x : d.Pad (ι ⊕ κ)) (y : d.Pad (α ⊕ β)) :
    d.splitGrade (d.reindex (Equiv.sumSumSumComm ..) (d.tensor x y)) =
      (d.tensor (d.splitGrade x).1 (d.splitGrade y).1, d.tensor (d.splitGrade x).2 (d.splitGrade y).2) := by
  refine ((x.realizes.tensor y.realizes).reindex _).splitGrade_eq
    (x.realizes.leftGrade.tensor y.realizes.leftGrade)
    (x.realizes.rightGrade.tensor y.realizes.rightGrade) ?_ ?_
  · intro n
    rw [busQ, busReindex, busTensor, ← run_seq,
      gradeQuotient_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
        _ _ (ComplexDigits.binary _ ι α).toEquiv.symm (ComplexDigits.binary _ κ β).toEquiv.symm,
      gradeQuotient_zip]
    · rfl
    · intro q k; exact Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
        (funext fun | .inl _ => rfl | .inr _ => rfl)
  · intro n
    rw [busK, busReindex, busTensor, ← run_seq,
      gradeKernel_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
        _ _ (ComplexDigits.binary _ ι α).toEquiv.symm (ComplexDigits.binary _ κ β).toEquiv.symm,
      gradeKernel_zip]
    · rfl
    · intro q k; exact Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
        (funext fun | .inl _ => rfl | .inr _ => rfl)

/-- Swap just the left summands between two copies. -/
def swapLeft (ι κ : Type) : Equiv.Perm ((ι ⊕ κ) ⊕ (ι ⊕ κ)) :=
  ((Equiv.sumComm ι κ).sumCongr (.refl _)).trans <|
  (Equiv.sumSumSumComm ..).trans <|
  ((Equiv.sumComm κ ι).sumCongr (.refl _))

lemma split_of_swapLeft (x : d.Pad (ι ⊕ κ))
    (h : d.reindex (swapLeft ι κ) (d.tensor x x) = d.tensor x x) :
    x = d.tensor (d.splitGrade x).1 (d.splitGrade x).2 := by
  let y := d.reindex (Equiv.sumComm ..) x
  have hy : d.reindex (Equiv.sumSumSumComm ..) (d.tensor y x) = d.tensor y x := by
    rw [swapLeft, reindex_trans, reindex_trans, reindex_tensor, reindex_refl] at h
    apply (d.isometry_reindex ((Equiv.sumComm κ ι).sumCongr (.refl _))).injective
    rw [h, reindex_tensor, reindex_refl]
    exact congrArg (fun z => d.tensor z x) (d.reindex_symm (Equiv.sumComm ..) x).symm
  have hz := d.splitGrade_zip y x
  rw [hy, splitGrade_tensor] at hz
  obtain ⟨a,b,hx⟩ : ∃ a b, x = d.tensor a b := ⟨_,_,congrArg Prod.snd hz⟩
  rw [hx, splitGrade_tensor]

lemma splitGrade_tensorFamily {J : Type} [fi : Finite J]
    {S T : J → Type} [∀ j, Finite (S j)] [∀ j, Finite (T j)]
    (x : ∀ j, d.Pad (S j ⊕ T j)) :
    d.splitGrade (d.reindex (Equiv.sigmaSumDistrib S T) (d.tensorFamily x)) =
      (d.tensorFamily (fun j => (d.splitGrade (x j)).1), d.tensorFamily (fun j => (d.splitGrade (x j)).2)) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel J j ih =>
    let y := d.reindex (Equiv.sigmaSumDistrib ..)
      (d.tensorFamily (fun k : {k // k ≠ j} => x k))
    have h : d.reindex (Equiv.sigmaSumDistrib S T) (d.tensorFamily x) =
        d.reindex ((unpeel j S).sumCongr (unpeel j T))
          (d.reindex (Equiv.sumSumSumComm ..) (d.tensor (x j) y)) := by
      let := Fintype.ofFinite J
      rw [tensorFamily_splitAt _ x j]
      apply d.address_injective
      simp only [y, address_reindex, address_tensor, address_tensorFamily]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine congrArg (fun s => d.address s _) ?_
        funext a; cases a <;> rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        refine congrArg (fun s => d.address s _) ?_
        funext a; cases a <;> rfl
    rw [h, splitGrade_reindex, splitGrade_zip, ih]
    exact congrArg₂ Prod.mk
      (d.tensorFamily_splitAt (fun j => (d.splitGrade (x j)).1) j).symm
      (d.tensorFamily_splitAt (fun j => (d.splitGrade (x j)).2) j).symm

lemma splitGrade_tensorRows (x : α → d.Pad (ι ⊕ κ)) :
    d.splitGrade (d.reindex (Equiv.prodSumDistrib ..) (d.tensorRows x)) =
      (d.tensorRows (fun i => (d.splitGrade (x i)).1), d.tensorRows (fun i => (d.splitGrade (x i)).2)) := by
  have e : (Equiv.sigmaEquivProd α (ι ⊕ κ)).trans (Equiv.prodSumDistrib ..) =
      (Equiv.sigmaSumDistrib ..).trans
        ((Equiv.sigmaEquivProd α ι).sumCongr (Equiv.sigmaEquivProd α κ)) :=
    Equiv.ext fun | ⟨_,.inl _⟩ => rfl | ⟨_,.inr _⟩ => rfl
  rw [tensorRows, ← reindex_trans, e, reindex_trans, splitGrade_reindex, splitGrade_tensorFamily]
  rfl

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.LinearAction
section

/-!
# GL action on pads

Wire convention. The elementary upper shear maps labels by a lower
shear (rounded and wrapped; minus sign). General GL needn't explicitly
act on labels, only on the pad states.

Public API with assembly node `Microstates.GLAction`; for construction/proof guide
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Microstates

open OAI.Analysis.MatrixNorm

open CAT Circuit Matrix Filter
open scoped Topology

variable (d : Microstates)

/-- Concrete permutation realizing action of an upper unipotent shear. -/
def upGate (n : ℕ) {ι κ : Type} [Fintype ι]
    (F : Matrix ι κ ℂ) : Equiv.Perm (Board n (ι ⊕ κ)) :=
  let e := (ComplexDigits.binary (n+n) ι κ).toEquiv
  e.trans ((shear (ComplexDigits.round Fᵀ)).trans e.symm)

/-- Action data for the assembly interface. -/
structure GLData [StateSpace.Facts] [Ready] where
  act {ι κ : Type} [Finite ι] [Finite κ] : Matrix ι κ ℂ → d.Pad κ → d.Pad ι
  one {ι : Type} [Finite ι] [DecidableEq ι] (x : d.Pad ι) :
    act (1 : Matrix ι ι ℂ) x = x
  mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ}
      {C : Matrix κ μ ℂ} {C' : Matrix μ κ ℂ} (hA : InversePair A A') (hC : InversePair C C')
      (x : d.Pad μ) :
    act (A * C) x = act A (act C x)
  pmat {ι κ : Type} [Finite ι] [Finite κ] [DecidableEq ι] (e : ι ≃ κ) (x : d.Pad ι) :
    act (e.pmat ℂ) x = d.reindex e x
  isometry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} (hA : InversePair A A') :
    Isometry (act A)
  wMap {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} (hA : InversePair A A') :
    WMap (act A)
  continuousAt {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} (hA : InversePair A A') (x : d.Pad κ) :
    ContinuousAt (fun p => act p.1 p.2) (A, x)
  tensor {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} {C : Matrix μ ν ℂ} {C' : Matrix ν μ ℂ}
      (hA : InversePair A A') (hC : InversePair C C') (x : d.Pad κ) (y : d.Pad ν) :
    act (fromBlocks A 0 0 C) (d.tensor x y) = d.tensor (act A x) (act C y)
  splitGrade {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} {C : Matrix μ ν ℂ} {C' : Matrix ν μ ℂ}
      (hA : InversePair A A') (hC : InversePair C C') (z : d.Pad (κ ⊕ ν)) :
    d.splitGrade (act (fromBlocks A 0 0 C) z) =
      (act A (d.splitGrade z).1, act C (d.splitGrade z).2)
  upper {ι κ : Type} [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
      (F : Matrix ι κ ℂ) {f : d.Series (ι ⊕ κ)} {x : d.Pad (ι ⊕ κ)}
      (hx : Realizes f x) :
    Realizes (fun n => run (upGate n F) (f n)) (act (fromBlocks 1 F 0 1) x)

/-- Assembly interface. -/
class GLAction : Prop where
  exists_data [StateSpace.Facts] [Ready] (d : Microstates) : Nonempty d.GLData

variable [StateSpace.Facts] [Ready] {ι κ μ ν : Type}

open Classical in
/-- Action of a wire matrix, specified when invertible.
See below for its properties (with `[Microstates.GLAction]`). -/
def gl [Finite ι] [Finite κ] (A : Matrix ι κ ℂ) (x : d.Pad κ) : d.Pad ι :=
  if h : Nonempty d.GLData then h.some.act A x else Classical.ofNonempty

variable [GLAction]

lemma gl_eq [Finite ι] [Finite κ] :
    (d.gl : Matrix ι κ ℂ → d.Pad κ → d.Pad ι) = (GLAction.exists_data d).some.act := by
  funext A x
  exact dite_eq_left (GLAction.exists_data d)

lemma gl_pmat [Finite ι] [Finite κ] [DecidableEq ι] (e : ι ≃ κ) (x : d.Pad ι) :
    d.gl (e.pmat ℂ) x = d.reindex e x := by
  rw [gl_eq, GLData.pmat]

lemma gl_one [Finite ι] [DecidableEq ι] (x : d.Pad ι) :
    d.gl (1 : Matrix ι ι ℂ) x = x := by
  rw [gl_eq, GLData.one]

lemma Realizes.gl_upper {d : Microstates} [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    {f : d.Series (ι ⊕ κ)} {x : d.Pad (ι ⊕ κ)} (hx : Realizes f x) (F : Matrix ι κ ℂ) :
    Realizes (fun n => run (upGate n F) (f n)) (d.gl (fromBlocks 1 F 0 1) x) := by
  rw [gl_eq]
  exact GLData.upper _ F hx

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
  {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ}
  {C : Matrix μ ν ℂ} {C' : Matrix ν μ ℂ}

lemma gl_mul {B : Matrix κ μ ℂ} {B' : Matrix μ κ ℂ}
    (hA : InversePair A A') (hB : InversePair B B') (x : d.Pad μ) :
    d.gl (A * B) x = d.gl A (d.gl B x) := by
  simp only [gl_eq]
  exact GLData.mul _ hA hB x

lemma isometry_gl (hA : InversePair A A') : Isometry (d.gl A) := by
  rw [gl_eq]
  exact GLData.isometry _ hA

lemma dist_gl (hA : InversePair A A') (x y : d.Pad κ) :
    dist (d.gl A x) (d.gl A y) = dist x y :=
  (d.isometry_gl hA).dist_eq ..

lemma wMap_gl (hA : InversePair A A') : WMap (d.gl A) := by
  rw [gl_eq]
  exact GLData.wMap _ hA

lemma continuousAt_gl (hA : InversePair A A') (x : d.Pad κ) :
    ContinuousAt (fun p => d.gl p.1 p.2) (A, x) := by
  rw [gl_eq]
  exact GLData.continuousAt _ hA x

lemma gl_tensor (hA : InversePair A A') (hC : InversePair C C') (x : d.Pad κ) (y : d.Pad ν) :
    d.gl (fromBlocks A 0 0 C) (d.tensor x y) = d.tensor (d.gl A x) (d.gl C y) := by
  simp only [gl_eq]
  exact GLData.tensor _ hA hC x y

lemma splitGrade_gl (hA : InversePair A A') (hC : InversePair C C') (z : d.Pad (κ ⊕ ν)) :
    d.splitGrade (d.gl (fromBlocks A 0 0 C) z) =
      (d.gl A (d.splitGrade z).1, d.gl C (d.splitGrade z).2) := by
  simp only [gl_eq]
  exact GLData.splitGrade _ hA hC z

lemma gl_gl (hA : InversePair A A') (x : d.Pad ι) : d.gl A (d.gl A' x) = x := by
  rw [← gl_mul _ hA hA.symm, hA.right, gl_one]

lemma bijective_gl (hA : InversePair A A') : Function.Bijective (d.gl A) :=
  ⟨(d.isometry_gl hA).injective, fun x => ⟨_, d.gl_gl hA x⟩⟩

lemma tendsto_gl (hA : InversePair A A') {T : Type*} {l : Filter T}
    {F : T → Matrix ι κ ℂ} {f : T → d.Pad κ} {x : d.Pad κ}
    (hF : Tendsto F l (𝓝 A)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun t => d.gl (F t) (f t)) l (𝓝 (d.gl A x)) :=
  (d.continuousAt_gl hA x).tendsto.comp (hF.prodMk_nhds hf)

omit [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν] in
lemma gl_submatrix [Finite μ] [Finite ν] (hA : InversePair A A')
    (e : μ ≃ ι) (f : ν ≃ κ) (x : d.Pad ν) :
    d.gl (A.submatrix e f) x = d.reindex e.symm (d.gl A (d.reindex f x)) := by
  classical
  let := Fintype.ofFinite μ
  let := Fintype.ofFinite ν
  have E : A.submatrix e f = e.symm.pmat ℂ * (A * f.pmat ℂ) := by
    rw [Equiv.mul_pmat, Equiv.pmat_mul]
    rfl
  rw [E, gl_mul _ (.pmat _) (hA.mul (.pmat _)), gl_mul _ hA (.pmat _), gl_pmat, gl_pmat]

omit [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν] in
lemma gl_reindex [Finite μ] [Finite ν] (hA : InversePair A A')
    (e : ι ≃ μ) (f : κ ≃ ν) (x : d.Pad ν) :
    d.gl (Matrix.reindex e f A) x = d.reindex e (d.gl A (d.reindex f.symm x)) :=
  d.gl_submatrix hA e.symm f.symm x

end OAI.NumberTheory.Transcendence.Schanuel.Microstates

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Interpolation
section

/-!
# Interpolation of tensor products of tight states
-/

noncomputable section
open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

namespace Microstates

variable [Finite ι] [Finite κ] {K : Type*} [TopologicalSpace K]
variable (d : Microstates) [Facts]

lemma wMap_of_realizes {f : d.Pad ι → d.Pad κ}
    (g : ∀ n, d.A (Board n ι) → d.A (Board n κ))
    (hc : Continuous f) (hg : ∀ n, WMap (g n))
    (h : ∀ ⦃a x⦄, Realizes a x → Realizes (fun n => g n (a n)) (f x)) :
    WMap f where
  continuous := hc
  map x y he := by
    obtain ⟨a,ha⟩ := exists_realizesC x
    let b (n) : C(Circle, d.A (Board n κ)) :=
      ⟨_, (hg n).continuous.comp (a n).continuous⟩
    have hb : RealizesC b y := by
      intro s t ht
      rw [← he]
      exact h (ha ht)
    exact (h ha.wCenter).unique (hb.wCenter.congr
      (.of_forall fun n => ((hg n).map (a n) (b n) (fun _ => rfl)).symm))

lemma continuous_reindex (e : ι ≃ κ) : Continuous (d.reindex e) :=
  (d.isometry_reindex e).continuous

lemma wMap_reindex (e : ι ≃ κ) : WMap (d.reindex e) :=
  d.wMap_of_realizes (fun _ => busReindex e) (d.continuous_reindex e)
    (fun _ => PreservesInterpolation.wMap_run _) (fun _ _ h => h.reindex e)

lemma reindex_chord (e : ι ≃ κ) (x y : d.Pad ι) (t : I) :
    d.reindex e (chord x y t) = chord (d.reindex e x) (d.reindex e y) t :=
  (d.isometry_reindex e).map_chord ..

lemma tensor_chord (x y : d.Pad ι) (a b : d.Pad κ) (t : I) :
    d.tensor (chord x y t) (chord a b t) = chord (d.tensor x a) (d.tensor y b) t := by
  refine ((x.realizes.chord y.realizes t).tensor (a.realizes.chord b.realizes t)).unique
    (((x.realizes.tensor a.realizes).chord (y.realizes.tensor b.realizes) t).congr
      (.of_forall fun n => ?_))
  simp only [busTensor, ← run_chord]
  exact congrArg _ (chord_pack (x.rep n) (y.rep n) (a.rep n) (b.rep n) t)

lemma continuous_tensor {x : K → d.Pad ι} {y : K → d.Pad κ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun k => d.tensor (x k) (y k)) := by
  rw [continuous_iff_continuousAt]
  intro k
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa [← sq_tensor, Real.sqrt_sq dist_nonneg] using
    ((((hx.tendsto k).dist tendsto_const_nhds (b:=x k)).pow 2).add
      (((hy.tendsto k).dist tendsto_const_nhds (b:=y k)).pow 2)).sqrt

lemma wMap_tensor : WMap₂ (d.tensor (ι:=ι) (κ:=κ)) where
  continuous := d.continuous_tensor continuous_fst continuous_snd
  map x y z h := by
    obtain ⟨a,ha⟩ := exists_realizesC x
    obtain ⟨b,hb⟩ := exists_realizesC y
    let c (n) : C(Circle, d.A (Board n ι × Board n κ)) :=
      ⟨_, PreservesInterpolation.wMap_pack.continuous.comp ((a n).continuous.prodMk (b n).continuous)⟩
    let e (n) := (ComplexDigits.binary (n+n) ι κ).toEquiv.symm
    let v (n) : C(Circle, d.A (Board n (ι ⊕ κ))) :=
      ⟨_, (PreservesInterpolation.wMap_run (e n)).continuous.comp (c n).continuous⟩
    have hv : RealizesC v z := by
      intro s t ht
      rw [← h]
      exact (ha ht).tensor (hb ht)
    refine (ha.wCenter.tensor hb.wCenter).unique (hv.wCenter.congr (.of_forall fun n => ?_))
    exact ((congrArg (run (e n)) (PreservesInterpolation.wMap_pack.map (a n) (b n) (c n) (fun _ => rfl))).trans
      ((PreservesInterpolation.wMap_run (e n)).map (c n) (v n) (fun _ => rfl))).symm

variable [fi : Finite α] {S : α → Type} [∀ i, Finite (S i)]

lemma tensorFamily_chord (x y : ∀ i, d.Pad (S i)) (t : I) :
    d.tensorFamily (fun i => chord (x i) (y i) t) = chord (d.tensorFamily x) (d.tensorFamily y) t := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    rw [tensorFamily_splitAt _ _ i, ih, tensor_chord, reindex_chord, tensorFamily_splitAt _ x i, tensorFamily_splitAt _ y i]

lemma continuous_tensorFamily {x : K → ∀ i, d.Pad (S i)}
    (hx : ∀ i, Continuous (fun k => x k i)) :
    Continuous (fun k => d.tensorFamily (x k)) := by
  induction α, fi using nary_induction_fin with
  | empty => exact continuous_of_indiscreteTopology
  | peel α i ih =>
    conv => enter [1,k]; rw [tensorFamily_splitAt _ _ i]
    exact (d.continuous_reindex _).comp (d.continuous_tensor (hx i) (ih (fun j => hx j)))

lemma tensorFamily_wCenter (x : ∀ i, C(Circle, d.Pad (S i))) (v : C(Circle, d.Pad (Sigma S)))
    (h : ∀ z, d.tensorFamily (fun i => x i z) = v z) :
    d.tensorFamily (fun i => wCenter (x i)) = wCenter v := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    let r : C(Circle, d.Pad (Σ j : {j // j ≠ i}, S j)) :=
      ⟨fun z => d.tensorFamily (fun j => x j z), d.continuous_tensorFamily (fun j => (x j).continuous)⟩
    let t : C(Circle, d.Pad (S i ⊕ _)) :=
      ⟨_, d.continuous_tensor (x i).continuous r.continuous⟩
    rw [tensorFamily_splitAt _ _ i, ih (fun j => x j) r (fun _ => rfl),
      d.wMap_tensor.map (x i) r t (fun _ => rfl)]
    exact (d.wMap_reindex _).map t v (fun z =>
      (d.tensorFamily_splitAt (fun j => x j z) i).symm.trans (h z))

lemma tensorRows_chord (x y : α → d.Pad ι) (t : I) :
    d.tensorRows (fun i => chord (x i) (y i) t) = chord (d.tensorRows x) (d.tensorRows y) t := by
  unfold tensorRows
  rw [tensorFamily_chord, reindex_chord]

lemma continuous_tensorRows {x : K → α → d.Pad ι}
    (hx : ∀ i, Continuous (fun k => x k i)) :
    Continuous (fun k => d.tensorRows (x k)) :=
  (d.continuous_reindex _).comp (d.continuous_tensorFamily hx)

lemma tensorRows_wCenter (x : α → C(Circle, d.Pad ι)) (v : C(Circle, d.Pad (α × ι)))
    (h : ∀ z, d.tensorRows (fun i => x i z) = v z) :
    d.tensorRows (fun i => wCenter (x i)) = wCenter v := by
  let r : C(Circle, d.Pad (Σ _ : α, ι)) :=
    ⟨fun z => d.tensorFamily (fun i => x i z), d.continuous_tensorFamily (fun i => (x i).continuous)⟩
  rw [tensorRows, d.tensorFamily_wCenter x r (fun _ => rfl)]
  exact (d.wMap_reindex _).map r v h

lemma tensorScalars_chord (x y : α → d.Pad Unit) (t : I) :
    d.tensorScalars (fun i => chord (x i) (y i) t) = chord (d.tensorScalars x) (d.tensorScalars y) t := by
  unfold tensorScalars
  rw [tensorFamily_chord, reindex_chord]

lemma continuous_tensorScalars {x : K → α → d.Pad Unit}
    (hx : ∀ i, Continuous (fun k => x k i)) :
    Continuous (fun k => d.tensorScalars (x k)) :=
  (d.continuous_reindex _).comp (d.continuous_tensorFamily hx)

lemma tensorScalars_wCenter (x : α → C(Circle, d.Pad Unit)) (v : C(Circle, d.Pad α))
    (h : ∀ z, d.tensorScalars (fun i => x i z) = v z) :
    d.tensorScalars (fun i => wCenter (x i)) = wCenter v := by
  let r : C(Circle, d.Pad (Σ _ : α, Unit)) :=
    ⟨fun z => d.tensorFamily (fun i => x i z), d.continuous_tensorFamily (fun i => (x i).continuous)⟩
  rw [tensorScalars, d.tensorFamily_wCenter x r (fun _ => rfl)]
  exact (d.wMap_reindex _).map r v h

lemma lipschitz_splitGrade : LipschitzWith 1 (d.splitGrade (ι:=ι) (κ:=κ)) :=
  .of_dist_le_mul (fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact max_le (d.dist_leftGrade x y) (d.dist_rightGrade x y))

lemma continuous_splitGrade : Continuous (d.splitGrade (ι:=ι) (κ:=κ)) :=
  d.lipschitz_splitGrade.continuous

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end
