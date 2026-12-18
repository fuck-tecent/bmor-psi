import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part037

open MvPolynomial

namespace Port322
section Source446
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma combine
    {I J A R P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] (φ : R →+* P) (j : J)
    (x : I → J) (z : J → P)
    (B : I → R) (L : A → R) (d : A → J → R)
    (h : ∀ t, (∑ a, L a * d a t) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B i else 0) :
    z j - ∑ i, φ (B i) * z (x i) =
      ∑ a, φ (L a) * ∑ t, φ (d a t) * z t := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, h]
  simp_rw [map_sub, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite]
variable {I J A R P C₀ : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] [CommRing C₀] {p m : ℕ} [Fact p.Prime]
    [CharP P p]
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma residuals
    (H : EnergyFiltration P)
    (φ : let _wr := @W.ringData.{0}; C₀ →+* W p (m+1) P) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (b : ℝ) (hb : 1 ≤ b)
    (F : A → MvPolynomial J C₀) (hd : ∀ a, (F a).totalDegree ≤ b)
    (x : I → J) (z : J → W p (m+1) P) (he : let _wr := @W.ringData.{0}; ∀ a, eval₂Hom φ z (F a) = 0)
    (hz : ∀ j, H.has b (W.base (z j)))
    (hx : ∀ i (n : Fin m),
      H.has (price p (moveCost b) (i, n)) ((z (x i)).slot n.succ))
    (B : J → I → P) (hB : ∀ j i, H.has b (B j i))
    (L : J → A → P) (hL : ∀ j a, H.has b (L j a))
    (heq : let _wr := @W.ringData.{0}; ∀ j t, (∑ a, L j a * W.base (eval₂Hom φ z (pderiv t (F a)))) =
      (if t = j then (1 : P) else 0) - ∑ i, if t = x i then B j i else 0) :
    ∀ (l : Fin (m+1)),
      let q := (p : ℝ) ^ l.val
      let w := moveCost b * shiftRate l.val
      let Fr := iterateFrobenius P p l.val
      (∀ j, H.has ((b+w)*q) ((z j).slot l)) ∧
      (0 < l.val → ∀ j, H.has ((w - 3*b)*q)
        ((z j).slot l - ∑ i, Fr (B j i) * (z (x i)).slot l)) := by
  let _wr := @W.ringData.{0}
  have hb0 : 0 ≤ b := by linarith
  have hmc : 0 ≤ moveCost b := by unfold moveCost; positivity
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro q w Fr
    by_cases h : l = 0
    · subst l
      simpa [q, w, shiftRate, W.base_apply] using hz
    have hl : 0 < l.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    let sym (j) := ∑ i, Fr (B j i) * (z (x i)).slot l
    have err (j) : H.has ((w - 3*b)*q) ((z j).slot l - sym j) := by
      unfold sym
      rw [combine Fr j x (fun t => (z t).slot l) (B j) (L j)
        (fun a t => W.base (eval₂Hom φ z (pderiv t (F a)))) (heq j)]
      refine H.sum fun a _ => ?_
      have r := slot_residual H φ hc (F a) b (hd a) l hl (moveCost b) b hmc hb0 z
        (fun i n hn => (ih n hn).1 i)
      dsimp only at r
      rw [he a, W.slot_zero, zero_sub] at r
      have r' := H.neg r
      rw [neg_neg] at r'
      refine H.weaken (H.mul (H.pow (hL j a) (p ^ l.val)) r') ?_
      dsimp [w, q, moveCost]
      push_cast
      exact le_of_eq (by ring)
    refine ⟨fun j => ?_, fun _ => err⟩
    rw [← sub_add_cancel ((z j).slot l) (sym j)]
    refine H.add (H.weaken (err j) ?_) (H.sum fun i _ => ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by unfold q; positivity)
    · obtain ⟨n, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      refine H.weaken (H.mul (H.pow (hB j i) (p ^ n.succ.val)) (hx i n)) ?_
      have sh : shiftRate (n.val + 1) = 2*(n.val : ℝ)+1 := by
        unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val + 1 by omega)
      dsimp [w, q, price]
      rw [sh]
      push_cast
      exact le_of_eq (by ring)
end
section
variable {k : Type} [Field k] [Algebra k R] [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma undo [DecidableEq I] (S : Finset R) (b : ℝ) (hb : 1 ≤ b) (D : ℕ)
    (M : Matrix I I R) (ls : List (Matrix I I R))
    (hls : ls.prod = M) (hl : ∀ G ∈ ls, SmallMatrix k S b G)
    (N : Matrix I I R) (inv : M*N = 1) (hN : ∀ i j, N i j ∈ cost k S b)
    (v : I × Fin m → PosPoly I m R)
    (herr : ∀ i n, ((costFil k S).poly (price p (moveCost b))).has
      (price p (moveCost b) (i, n) - 2*b*(p : ℝ)^(n.val+1))
      (v (i, n) - mix p M X (i, n))) :
    AdmitsPath k S p D (moveCost b) (ls.length+1) v M := by
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  have err (s : I × Fin m) :
      H.has (price p (moveCost b) s - 1) (mix p N v s - X s) := by
    have xm : mix p N (mix p M X) s = X s := by
      rw [← mix_mul, mul_eq_one_comm.mp inv, mix_one]
    rw [← xm]
    rw [mix, mix, ← Finset.sum_sub_distrib]
    refine H.sum fun j _ => ?_
    rw [← mul_sub]
    refine H.weaken (H.mul
      ((costFil k S).poly_C _ (pow_mem_cost (hN s.1 j) (p ^ (s.2.val+1))))
      (herr j s.2)) ?_
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have h : 1 ≤ b * (p : ℝ)^(s.2.val+1) :=
      one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hp)
    dsimp [price]
    push_cast
    linarith only [h]
  have mc : b ≤ moveCost b := by unfold moveCost; nlinarith
  have path := path_of_unitriangular k S p D b (moveCost b) (by linarith) mc
    (mix p N v) err ls hl
  rw [hls, ← mix_mul, inv, mix_one] at path
  exact path
end
end OAI.NumberTheory.Vojta.Geometry.Jacobian
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem implicitWittTransition : ImplicitWittTransition := by
  unfold ImplicitWittTransition
  intro _wr I J A _ _ _ _ _ p m _ k R _ _ _ _
    S b hb F hd c hc x y z he hz hx B hB L hL hid g hg M hM N hmn hN ls hls hl D
  let P := PosPoly I m R
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  let ι : R →+* P := C
  let φ : W p (m+1) k →+* W p (m+1) P := W.map (ι.comp (algebraMap k R))
  let evalBase := eval₂Hom ((algebraMap k R).comp W.base) c
    (σ := J) (R := W p (m+1) k)
  have heval (f) : W.base (eval₂Hom φ z f) = ι (evalBase f) := by
    suffices W.base.comp (eval₂Hom φ z) = ι.comp evalBase from DFunLike.congr_fun this f
    apply MvPolynomial.ringHom_ext
    · intro; simp [evalBase, φ, W.base_apply, W.slot_map]
    · intro; simp [evalBase, hz]; rfl
  have step := residuals H φ
    (fun _ _ => (costFil k S).poly_C _ (algebraMap_mem_cost le_rfl _))
    b hb F hd x z he
    (fun j => by rw [hz]; exact (costFil k S).poly_C _ (hc j))
    (fun i n => by rw [hx]; exact (costFil k S).poly_X _ _)
    (fun j i => ι (B j i)) (fun j i => (costFil k S).poly_C _ (hB j i))
    (fun j a => ι (L j a)) (fun j a => (costFil k S).poly_C _ (hL j a))
    (fun j t => by
      simp only [heval, ← map_mul, ← map_sum]
      dsimp only [evalBase]
      rw [hid]; simp [apply_ite])
  refine undo S b hb D M ls hls hl N hmn hN _ ?_
  intro i n
  have e := (step n.succ).2 (Nat.zero_lt_succ _) (y i)
  simp only [hx] at e
  have emix : mix p M X (i, n) =
      ι (g i ^ (p ^ (n.val+1))) *
        ∑ j, iterateFrobenius P p n.succ.val (ι (B (y i) j)) * X (j, n) := by
    simp only [mix, hM, map_mul, mul_assoc]
    refine Eq.trans ?_ (Finset.mul_sum ..).symm
    simp [iterateFrobenius_def, ι]
  rw [emix]
  change H.has _ (ι (g i ^ (p ^ (n.val+1))) * _ - ι _ * _)
  rw [← mul_sub]
  refine H.weaken (H.mul ((costFil k S).poly_C _ (pow_mem_cost (hg i) (p ^ (n.val+1)))) e) ?_
  have sh : shiftRate (n.val+1) = 2*(n.val : ℝ)+1 := by
    unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val+1 by omega)
  simp only [price, Fin.val_succ, sh, Nat.cast_pow]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end Source446
section Source447
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.ABC.Witt
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ChartRep (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
    (δ : ℝ) (D : ℕ) {m p : ℕ} [Fact p.Prime]
    (F : WP I (m + 1) (ZMod p)) : Prop :=
  let _wr := @W.ringData.{0}
  ∃ f : WP (I ⊕ I) (m + 1) (ZMod p),
    (∀ i j, (Sum.inl i, j) ∈ f.vars → j = 0) ∧
    Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f ∧
    (∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f) ∧
    ∀ (R : Type) [CommRing R] [CharP R p] [Algebra (ZMod p) R]
      (x y : I → W p (m + 1) R),
      IsUnit (W.base (MvPolynomial.aeval x Z)) →
      (∀ i, MvPolynomial.aeval x (N i) = MvPolynomial.aeval x Z * y i) →
      (W.base (MvPolynomial.aeval x Z)) ^ (2 * Fintype.card I * D) *
        waeval (Sum.elim x y) f =
      (W.base (MvPolynomial.aeval x (clearedJacobian Z N))) ^ D *
        waeval x F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasChartPoly {A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (δ : ℝ) (m D p : ℕ) [Fact p.Prime] : Prop :=
  ∃ F : WP I (m + 1) (ZMod p), F ≠ 0 ∧ Deg (wt p) (((Fintype.card I : ℝ) + 1) * D) F ∧
    ∀ a, ChartRep Z (N a) δ D F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RationalCertificate : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m ≥ M, ∃ T₀ : ℕ, 0 < T₀ ∧
      ∀ T : ℕ, T₀ ∣ T → 0 < T →
      ∀ᶠ p : ℕ in Filter.atTop, ∀ _ : Fact p.Prime, HasChartPoly Z N δ m (T * p ^ m) p
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end Source447
section Source448
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma map_transvection (φ : T →+* R) (i j : I) (a : T) :
    φ.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (φ a) := by
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_single]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Elementary.map (φ : T →+* R) {s : Set T} (s' : Set R)
    (h : ∀ x ∈ s, φ x ∈ s') {G : Matrix I I T} (hG : Elementary s G) :
    Elementary s' (φ.mapMatrix G) := by
  rcases hG with ⟨d, rfl, hd⟩ | ⟨i, j, x, hne, rfl, hx⟩
  · exact Or.inl ⟨fun i => Units.map φ.toMonoidHom (d i), Matrix.diagonal_map (map_zero φ),
      fun i => ⟨h _ (hd i).1, h _ (hd i).2⟩⟩
  · exact Or.inr ⟨i, j, φ x, hne, map_transvection .., h _ hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_spread (M : Matrix I I K) (h : M.det ≠ 0) :
    ∃ (S : Finset K) (l : ℕ), ∀ {T : Type} [CommRing T]
      (ι : T →+* K) (_ : Function.Injective ι) (s : Set T) (_ : ↑S ⊆ ι '' s),
      ∃ ls : List (Matrix I I T), ls.length = l ∧ ι.mapMatrix ls.prod = M ∧
        ∀ G ∈ ls, Elementary s G := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨Finset.univ.image d ∪ Finset.univ.image (fun i => (d i)⁻¹), 1, ?_⟩
    intro T _ ι hι s hs
    choose x hx ex using fun i => show d i ∈ ι '' s from hs (by simp)
    choose y hy ey using fun i => show (d i)⁻¹ ∈ ι '' s from hs (by simp)
    have eq i : x i * y i = 1 := hι (by
      rw [map_mul, ex, ey, map_one, mul_inv_cancel₀ (hd i (Finset.mem_univ _))])
    refine ⟨[Matrix.diagonal x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ι)]
      simp only [ex]
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inl ⟨fun i => Units.mkOfMulEqOne _ _ (eq i), rfl, fun i => ⟨hx i, hy i⟩⟩
  · intro t
    refine ⟨{t.c}, 1, ?_⟩
    intro T _ ι _ s hs
    obtain ⟨x, hx, e⟩ := hs (Finset.mem_singleton_self _)
    refine ⟨[Matrix.transvection t.i t.j x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, map_transvection, e]; rfl
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inr ⟨_, _, _, t.hij, rfl, hx⟩
  · intro A B _ _ ihA ihB
    obtain ⟨SA, lA, ha⟩ := ihA
    obtain ⟨SB, lB, hb⟩ := ihB
    refine ⟨SA ∪ SB, lA + lB, ?_⟩
    intro T _ ι hι s hs
    rw [Finset.coe_union, Set.union_subset_iff] at hs
    obtain ⟨as, la, ea, ha⟩ := ha ι hι s hs.1
    obtain ⟨bs, lb, eb, hb⟩ := hb ι hι s hs.2
    exact ⟨as ++ bs, by rw [List.length_append, la, lb],
      by rw [List.prod_append, map_mul, ea, eb],
      fun _ h' => (List.mem_append.mp h').elim (ha _) (hb _)⟩
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end Source448
section Source449
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]
section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    Matrix I I R :=
  Matrix.of fun i j => (q ^ 2) * f (Z * pderiv j (N i) - N i * pderiv j Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    (jac Z N f q).det = q ^ (2 * Fintype.card I) * f (clearedJacobian Z N) := by
  rw [clearedJacobian, f.map_det, pow_mul, ← Matrix.det_smul]
  congr 1
omit [Fintype I] [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma map_jac {T R : Type} [CommRing T] [CommRing R]
    (f : MvPolynomial I ℤ →+* T) (q : T) (φ : T →+* R) :
    (jac Z N f q).map φ = jac Z N (φ.comp f) (φ q) := by
  ext
  simp [jac]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GoodChart
    (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial I ℤ →+* R) (G : Finset R) (b : ℝ) (l : ℕ) : Prop :=
  ∃ q : R, f Z * q = 1 ∧ q ∈ cost k G b ∧
    (∀ i, f (X i) ∈ cost k G b) ∧
    (∀ i, f (N i) * q ∈ cost k G b) ∧
    (∀ i j, jac Z N f q i j ∈ cost k G b) ∧
    (∃ B, jac Z N f q * B = 1 ∧ ∀ i j, B i j ∈ cost k G b) ∧
    ∃ ls : List (Matrix I I R), ls.length = l ∧ ls.prod = jac Z N f q ∧
      ∀ A ∈ ls, SmallMatrix k G b A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma goodChart_spread {K : Type} [Field K] (u : MvPolynomial I ℤ →+* K)
    (hZ : u Z ≠ 0) (hJ : u (clearedJacobian Z N) ≠ 0) :
    ∃ (S : Finset K) (l : ℕ),
    ∀ {T k R : Type} [CommRing T] [Field k] [CommRing R] [Algebra k R]
      (ι : T →+* K) (_ : Function.Injective ι) (t : MvPolynomial I ℤ →+* T)
      (_ : ι.comp t = u) (φ : T →+* R) (G : Finset R) (b : ℝ)
      (_ : ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ cost k G b),
      GoodChart Z N k (φ.comp t) G b l := by
  classical
  let q := (u Z)⁻¹
  let M := jac Z N u q
  have hd : M.det ≠ 0 := by
    rw [det_jac]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hZ)) hJ
  obtain ⟨S, l, h⟩ := factor_spread M hd
  let entry (A : Matrix I I K) := Finset.univ.image fun i : I × I => A i.1 i.2
  have ment (A : Matrix I I K) i j : A i j ∈ entry A :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  let S' := insert q (S ∪ entry M ∪ entry M⁻¹ ∪
    Finset.univ.image (fun i => u (X i)) ∪ Finset.univ.image (fun i => u (N i) * q))
  refine ⟨S', l, ?_⟩
  intro T k R _ _ _ _ ι hι t ht φ G b lifts
  obtain ⟨r, hr, hr'⟩ := lifts q (by simp [S'])
  have mem (a : T) (ha : ι a ∈ S') : φ a ∈ cost k G b := by
    obtain ⟨a', h', h''⟩ := lifts _ ha
    rwa [← hι h']
  have htu (P) : ι (t P) = u P := DFunLike.congr_fun ht P
  have hM : (jac Z N t r).map ι = M := by rw [map_jac, ht, hr]
  refine ⟨φ r, ?_, hr', ?_, ?_, ?_⟩
  · have : t Z * r = 1 := hι (by rw [map_mul, htu, hr, mul_inv_cancel₀ hZ, map_one])
    rw [RingHom.comp_apply, ← map_mul, this, map_one]
  · exact fun i => mem _ (by rw [htu]; simp [S'])
  · intro i
    rw [RingHom.comp_apply, ← map_mul]
    apply mem
    rw [map_mul, htu, hr]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  rw [← map_jac]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply mem
    change (jac Z N t r).map ι i j ∈ S'
    rw [hM]
    simp [S', ment]
  · choose c hc hc' using fun i j => lifts (M⁻¹ i j) (by simp [S', ment])
    have hic : (Matrix.of c).map ι = M⁻¹ := Matrix.ext hc
    have : jac Z N t r * Matrix.of c = 1 :=
      Matrix.map_injective hι (by
        beta_reduce
        rw [Matrix.map_mul, hM, hic, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
        simp)
    exact ⟨(Matrix.of c).map φ, by rw [← Matrix.map_mul, this]; simp, hc'⟩
  · let s := {x | φ x ∈ cost k G b}
    have inc : ↑S ⊆ ι '' s := by
      intro a ha
      change a ∈ S at ha
      obtain ⟨x, hxa, hxc⟩ := lifts a (by simp [S', ha])
      exact ⟨x, hxc, hxa⟩
    obtain ⟨as, la, ea, ha⟩ := h ι hι s inc
    rw [Matrix.map_injective hι (hM.trans ea.symm)]
    refine ⟨as.map φ.mapMatrix, by rw [List.length_map, la], (map_list_prod _ _).symm, ?_⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    exact (ha B hB).map φ _ (fun _ => id)
end chart
section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Clears (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧ ∀ a ∈ cost k G t,
    ∃ P, u P = q * a ∧ (P.totalDegree : ℝ) ≤ d * t
omit [Fintype I] [DecidableEq I] in
open scoped Pointwise in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma clears_of_gens [NoZeroDivisors R] (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) (q : R) (hq : q ≠ 0)
    (h : ∀ a ∈ insert 1 (G : Set R), ∃ P, u P = q * a ∧ P.totalDegree ≤ d) :
    Clears u G d := by
  have prod (n : ℕ) (a) (ha : a ∈ (insert 1 (G : Set R)) ^ n) :
      ∃ P, u P = q ^ n * a ∧ P.totalDegree ≤ d * n := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, Set.mem_one] at ha
      exact ⟨1, by simp [ha], by simp⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      obtain ⟨P, hu, hd⟩ := ih x hx
      obtain ⟨P', hu', hd'⟩ := h y hy
      refine ⟨P * P', ?_, ?_⟩
      · rw [map_mul, hu, hu', mul_mul_mul_comm, pow_succ]
      · rw [Nat.mul_succ]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  intro t ht
  refine ⟨q ^ ⌊t⌋₊, pow_ne_zero _ hq, ?_⟩
  have le : cost k G t ≤
      ((restrictTotalDegree I k (d * ⌊t⌋₊)).map u.toLinearMap).comap
        (LinearMap.mulLeft k (q ^ ⌊t⌋₊)) := by
    rw [cost_eq_pow ht, Submodule.span_pow, Submodule.span_le]
    rintro a ha
    obtain ⟨P, hu, hd⟩ := prod _ a ha
    exact ⟨P, (mem_restrictTotalDegree ..).mpr hd, hu⟩
  intro a ha
  obtain ⟨P, hd, hu⟩ := le ha
  replace hd := (mem_restrictTotalDegree I (d * ⌊t⌋₊) P).mp hd
  exact ⟨P, hu, (Nat.cast_le.mpr hd).trans
    (by rw [Nat.cast_mul]; gcongr; exact Nat.floor_le ht)⟩
end clearing
open Filter
omit [Fintype I] [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma survives (P : MvPolynomial I ℤ) (h : P ≠ 0) :
    ∀ᶠ p : ℕ in atTop, map (Int.castRingHom (ZMod p)) P ≠ 0 := by
  have : ∃ e, P.coeff e ≠ 0 := by
    by_contra! hn
    exact h (MvPolynomial.ext _ _ (by simp [hn]))
  obtain ⟨e, he⟩ := this
  filter_upwards [eventually_gt_atTop (P.coeff e).natAbs] with p hp heq
  replace heq := congrArg (fun P => P.coeff e) heq
  rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
  exact hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero heq he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def integral {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (u : MvPolynomial I k →ₐ[k] R) : MvPolynomial I ℤ →+* R :=
  u.toRingHom.comp (map (Int.castRingHom k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_totalDegree_le {σ R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Model {K : Type} [Field K] (v : MvPolynomial I ℤ →+* K) (S : Finset K)
    {k R : Type} [Field k] [Field R] [Algebra k R] (u : MvPolynomial I k →ₐ[k] R) (G : Finset R)
    : Prop :=
  ∃ (T : Type) (_ : CommRing T) (t : MvPolynomial I ℤ →+* T)
    (ι : T →+* K) (φ : T →+* R),
    Function.Injective ι ∧ ι.comp t = v ∧ φ.comp t = integral u ∧
    ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ G
open scoped nonZeroDivisors
omit [Fintype I] [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma models (K : Type) [Field K] [Algebra (MvPolynomial I ℤ) K]
    [IsFractionRing (MvPolynomial I ℤ) K] (S : Finset K) :
    ∃ d : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
      (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
      ∃ G : Finset R, G.card ≤ S.card ∧ Clears u G d ∧ Model (algebraMap _ K) S u G := by
  classical
  obtain ⟨⟨P, hP⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (MvPolynomial I ℤ)⁰ (fun a : S => (a : K))
  let v := algebraMap (MvPolynomial I ℤ) K
  simp only [Algebra.smul_def] at h
  choose Q hQ using show ∀ a : S, ∃ Q, v Q = v P * a from h
  refine ⟨max P.totalDegree (Finset.univ.sup fun a => (Q a).totalDegree), ?_⟩
  have hp0 := nonZeroDivisors.ne_zero hP
  filter_upwards [survives P hp0] with p hp
  intro _ R _ _ u hu
  let f := integral u
  have hfp : f P ≠ 0 := (map_ne_zero_iff _ hu).mpr hp
  let g (a : S) := f (Q a) / f P
  refine ⟨Finset.univ.image g, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · apply clears_of_gens _ _ _ _ hfp
    rintro _ (rfl | ha)
    · exact ⟨_, (mul_one _).symm, (map_totalDegree_le _ _).trans (le_max_left ..)⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_, (mul_div_cancel₀ _ hfp).symm,
      (map_totalDegree_le _ _).trans
        ((Finset.le_sup (f := fun a => (Q a).totalDegree) (Finset.mem_univ a)).trans
          (le_max_right ..))⟩
  have hv : Function.Injective v := IsFractionRing.injective ..
  have hvp := (map_ne_zero_iff v hv).mpr hp0
  let T := Localization.Away P
  let t := algebraMap (MvPolynomial I ℤ) T
  let ι : T →+* K := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr hvp)
  let φ : T →+* R := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr hfp)
  have hi A : ι (t A) = v A := IsLocalization.Away.lift_eq ..
  have hf A : φ (t A) = f A := IsLocalization.Away.lift_eq ..
  refine ⟨T, inferInstance, t, ι, φ, ?_, DFunLike.ext _ _ hi, DFunLike.ext _ _ hf, ?_⟩
  · apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers P)
    intro A hA
    change ι (t A) = 0 at hA
    rw [hi, ← map_zero v] at hA
    rw [hv hA, map_zero]
  intro a ha
  let r := IsLocalization.Away.invSelf P * t (Q ⟨a, ha⟩)
  have hr : t P * r = t (Q ⟨a, ha⟩) := by
    dsimp only [r, t]
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  refine ⟨r, mul_left_cancel₀ hvp ?_, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩⟩
  · conv_lhs => rw [← hi P, ← map_mul, hr, hi]
    exact hQ ⟨a, ha⟩
  · dsimp only [g]
    rw [div_eq_iff hfp, mul_comm]
    rw [← hf, ← hf P, ← map_mul, hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma goodCharts {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (hZ : Z ≠ 0) (hJ : ∀ a, clearedJacobian Z (N a) ≠ 0) (b : ℝ) (hb : 1 ≤ b) :
    ∃ (d C : ℕ) (l : A → ℕ),
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
        (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
        ∃ G : Finset R, G.card ≤ C ∧ Clears u G d ∧
          ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a) := by
  classical
  let K := FractionRing (MvPolynomial I ℤ)
  let v := algebraMap (MvPolynomial I ℤ) K
  have hv P : v P ≠ 0 ↔ P ≠ 0 := map_ne_zero_iff v (IsFractionRing.injective ..)
  choose S l hs using fun a => goodChart_spread Z (N a) v ((hv _).mpr hZ) ((hv _).mpr (hJ a))
  obtain ⟨d, hd⟩ := models (I := I) K (Finset.univ.biUnion S)
  refine ⟨d, (Finset.univ.biUnion S).card, l, ?_⟩
  filter_upwards [hd] with p hp
  intro _ R _ _ u hu
  obtain ⟨G, hG, hc, T, _, t, ι, φ, hi, hv, hf, lifts⟩ := hp R u hu
  refine ⟨G, hG, hc, ?_⟩
  intro a
  rw [← hf]
  apply hs a ι hi t hv
  intro x hx
  obtain ⟨r, hr, hr'⟩ := lifts x (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩)
  exact ⟨r, hr, cost_mono hb (gen_mem_cost hr')⟩
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end Source449
section Source450
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {I : Type} {p m : ℕ} [Fact p.Prime]
variable {R S : Type} [CommRing R] [CommRing S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma int_eval
    (x : I → R) (φ : R →+* S) (f : MvPolynomial I ℤ →+* S)
    (h : ∀ i, φ (x i) = f (X i)) (P : MvPolynomial I ℤ) :
    φ (aeval x P) = f P := by
  have : φ.toIntAlgHom.comp (aeval x) = f.toIntAlgHom :=
    MvPolynomial.algHom_ext (fun i => by rw [AlgHom.comp_apply, aeval_X]; exact h i)
  exact DFunLike.congr_fun this P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma map_waeval [Algebra (ZMod p) R] [Algebra (ZMod p) S]
    (x : I → W p (m+1) R) (x' : I → W p (m+1) S)
    (φ : R →+* S) (h : ∀ i, W.map φ (x i) = x' i)
    (P : WP I (m+1) (ZMod p)) :
    φ (waeval x P) = waeval x' P := by
  let f : R →ₐ[ZMod p] S := ⟨φ, DFunLike.congr_fun (Subsingleton.elim
    (φ.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) S))⟩
  have : f.comp (waeval x) = waeval x' := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, n⟩
    rw [AlgHom.comp_apply, waeval, aeval_X, waeval, aeval_X]
    change φ ((x i).slot n) = _
    rw [← W.slot_map, h]
  exact DFunLike.congr_fun this P
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OnGraph (x y : I → W p (m+1) R) : Prop :=
  let _wr := @W.ringData.{0}
  IsUnit (W.base (aeval x Z)) ∧ ∀ i, aeval x (N i) = aeval x Z * y i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    (x y : I → W p (m+1) R) : R :=
  let _wr := @W.ringData.{0}
  W.base (aeval x Z) ^ (2 * Fintype.card I * D) * waeval (Sum.elim x y) G -
    W.base (aeval x (clearedJacobian Z N)) ^ D * waeval x F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma map_diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    [Algebra (ZMod p) S] [CharP S p]
    (φ : R →+* S) (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    {x y : I → W p (m+1) R} (h : OnGraph Z N x y)
    {x' y' : I → W p (m+1) S} (h' : OnGraph Z N x' y')
    (hx : ∀ i, W.map φ (x i) = x' i) :
    φ (diff Z N D F G x y) = diff Z N D F G x' y' := by
  let _wr := @W.ringData.{0}
  have hh (P : MvPolynomial I ℤ) : W.map φ (aeval x P) = aeval x' P :=
    int_eval x (W.map φ) (aeval x').toRingHom (by simpa using hx) P
  have hy i : W.map φ (y i) = y' i := by
    apply ((W.isUnit_iff _).mpr h'.1).mul_right_inj.mp
    rw [← h'.2, ← hh, ← map_mul, ← h.2, hh]
  have hh' (P : MvPolynomial I ℤ) :
      φ (W.base (aeval x P)) = W.base (aeval x' P) := by
    rw [← hh]
    rfl
  unfold diff
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hh', hh',
    map_waeval _ _ _ hx, map_waeval _ (Sum.elim x' y')]
  exact fun j => by cases j with
    | inl i => exact hx i
    | inr i => exact hy i
section symbolic
variable [Algebra (ZMod p) R] (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def symbolic (m : ℕ) (i : I) : W p (m+1) (PosPoly I m R) :=
  W.mk (Fin.cases (C (u (X i))) (fun n => X (i, n)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma symbolic_base (i : I) :
    W.base (symbolic u m i) = C (u (X i)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma symbolic_slot (i : I) (n : Fin m) :
    (symbolic u m i).slot n.succ = X (i, n) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma integral_X (i : I) : integral u (X i) = u (X i) := by simp [integral]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma symbolic_base_eval (m : ℕ) (P : MvPolynomial I ℤ) :
    let _wr := @W.ringData.{0}
    W.base (aeval (symbolic u m) P) = C (integral u P) :=
  let _wr := @W.ringData.{0}
  int_eval _ W.base (C.comp (integral u)) (by simp [symbolic_base, integral_X]) P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma symbolic_graph [CharP R p] (h : IsUnit (integral u Z)) (m : ℕ) :
    ∃ y, OnGraph Z N (symbolic u m) y := by
  let _wr := @W.ringData.{0}
  have h' : IsUnit (W.base (aeval (symbolic u m) Z)) := by
    rw [symbolic_base_eval]
    exact h.map C
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff _).mpr h')
  exact ⟨fun i => a * aeval (symbolic u m) (N i), h',
    fun i => by rw [← mul_assoc, ha, one_mul]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma symbolic_ext (φ : PosPoly I m R →+* S) (x : I → W p (m+1) S)
    (hb : ∀ i, φ (C (u (X i))) = W.base (x i))
    (hn : ∀ i n, φ (X (i, n)) = (x i).slot n.succ) (i : I) :
    W.map φ (symbolic u m i) = x i :=
  W.ext (Fin.cases (hb i) (hn i))
variable [Fintype I] [DecidableEq I] [Algebra (ZMod p) S]
  (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
  {y : I → W p (m+1) (PosPoly I m R)}
  (hy : OnGraph Z N (symbolic u m) y)
include hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma diff_descend [CharP R p] (v : MvPolynomial I (ZMod p) →ₐ[ZMod p] S)
    {ys : I → W p (m+1) (PosPoly I m S)} (hs : OnGraph Z N (symbolic v m) ys)
    (φ : S →+* R) (hi : Function.Injective φ) (h : ∀ P, φ (v P) = u P)
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G (symbolic v m) ys = 0 := by
  apply map_injective φ hi
  rw [map_zero, map_diff Z N _ D F G hs hy, h0]
  apply symbolic_ext
  · simp [h, symbolic_base]
  · simp [symbolic_slot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma diff_specialize [CharP S p]
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (φ : R →+* S) (h : ∀ i, φ (u (X i)) = W.base (x' i))
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let ψ : PosPoly I m R →+* S := eval₂Hom φ (fun j => (x' j.1).slot j.2.succ)
  rw [← map_diff Z N ψ D F G hy hs, h0, map_zero]
  exact symbolic_ext _ _ _ (by simpa [ψ]) (by simp [ψ])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma diff_universal [CharP S p] [CharP R p] [Nontrivial R]
    (hu : Function.Injective u) (hzu : IsUnit (integral u Z))
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let _wr := @W.ringData.{0}
  let w : MvPolynomial I (ZMod p) →ₐ[ZMod p] S := aeval (fun i => W.base (x' i))
  have hw : W.base (aeval x' Z) = integral w Z :=
    int_eval _ _ _ (by simp [integral_X, w]) _
  have hzw : IsUnit (integral w Z) := hw ▸ hs.1
  let z := map (Int.castRingHom (ZMod p)) Z
  let T := Localization.Away z
  let v := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) T
  have hzv : IsUnit (integral v Z) := IsLocalization.Away.algebraMap_isUnit z
  let ι : T →+* R := IsLocalization.Away.lift z (g := u.toRingHom) hzu
  let φ : T →+* S := IsLocalization.Away.lift z (g := w.toRingHom) hzw
  have hi P : ι (v P) = u P := IsLocalization.Away.lift_eq ..
  have hf P : φ (v P) = w P := IsLocalization.Away.lift_eq ..
  have inj : Function.Injective ι := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers z)
    intro P hP
    change ι (v P) = 0 at hP
    rw [hi, ← map_zero u] at hP
    rw [hu hP, map_zero]
  have : Nontrivial T := ι.domain_nontrivial
  have : CharP T p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) T) p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨yT, hT⟩ := symbolic_graph Z N v hzv m
  apply diff_specialize Z N v D F G hT hs φ (by simp [hf, w])
  exact diff_descend Z N u D F G hy v hT ι inj hi h0
end symbolic
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma int_eval_map (φ : S →+* R) (c : I → R) (P : MvPolynomial I ℤ) :
    eval₂Hom φ c (map (Int.castRingHom S) P) = aeval c P := by
  change eval₂ φ c _ = eval₂ (algebraMap ℤ R) c P
  rw [eval₂_map, Subsingleton.elim (φ.comp _) (algebraMap ℤ R)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equations (i : I) : MvPolynomial (I ⊕ I) ℤ :=
  rename Sum.inl Z * X (Sum.inr i) - rename Sum.inl (N i)
variable [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def clift (f : MvPolynomial I ℤ →+* R) (q : R) : I ⊕ I → R :=
  Sum.elim (fun i => f (X i)) (fun i => f (N i) * q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Blift (M : Matrix I I R) : I ⊕ I → I → R :=
  Sum.elim (fun i j => if j = i then 1 else 0) (fun i => M i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Llift (q : R) : I ⊕ I → I → R :=
  Sum.elim (fun _ _ => 0) (fun i j => if j = i then q else 0)
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma jacobian (f : MvPolynomial I ℤ →+* R) (q : R) (hq : f Z * q = 1)
    (j t : I ⊕ I) :
    (∑ a, Llift q j a * aeval (clift N f q) (pderiv t (equations Z N a))) =
      (if t = j then (1 : R) else 0) -
        ∑ i, if t = Sum.inl i then Blift (jac Z N f q) j i else 0 := by
  rcases j with j|j
  · cases t <;> simp [Blift, Llift]
  have he (P) : aeval (clift N f q) (rename Sum.inl P) = f P := by
    rw [aeval_rename]
    exact int_eval _ (RingHom.id _) f (fun _ => rfl) P
  have hc i : clift N f q (Sum.inr i) = f (N i) * q := rfl
  simp only [Llift, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [equations, map_sub, pderiv_mul, pderiv_X, Pi.single_apply]
  rcases t with i|i
  · rw [pderiv_rename Sum.inl_injective, pderiv_rename Sum.inl_injective]
    simp [Blift, jac, he, hc]
    linear_combination q * f (pderiv i (N j)) * hq
  · have he' (P : MvPolynomial I ℤ) :
        pderiv (Sum.inr i) (rename Sum.inl P) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      simpa using vars_rename _ _ h
    rw [he', he']
    by_cases e : i = j
    · simp [e, he, mul_comm q, hq]
    · simp [e, Ne.symm e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def positive (y : I → W p (m+1) S) (j : I × Fin m) : S :=
  (y j.1).slot j.2.succ
variable [CharP R p] [Algebra (ZMod p) R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma path (h : ImplicitWittTransition)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (G : Finset R) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a, (equations Z N a).totalDegree ≤ b) (l : ℕ)
    (hg : GoodChart Z N (ZMod p) (integral u) G b l)
    (m D : ℕ) :
    ∃ ls : List (Module.End R (PosPoly I m R)), ls.length ≤ l + 1 ∧
      (∀ t ∈ ls, Move (ZMod p) G p D (moveCost b) t) ∧ IsUnit (integral u Z) ∧
      ∃ y, OnGraph Z N (symbolic u m) y ∧
        ∀ g, C (integral u Z) ^ (2 * Fintype.card I * D) * aeval (positive y) g =
          C (integral u (clearedJacobian Z N)) ^ D * ls.prod g := by
  let _wr := @W.ringData.{0}
  let f := integral u
  obtain ⟨q, hq, hqc, hx, hY, hM, ⟨B, hm, hB⟩, ls, hl, hp, hs⟩ := hg
  have hz : IsUnit (integral u Z) := isUnit_iff_exists_inv.mpr ⟨q, hq⟩
  obtain ⟨y, hy⟩ := symbolic_graph Z N u hz m
  let M := jac Z N f q
  let F (a) := map (Int.castRingHom (W p (m+1) (ZMod p))) (equations Z N a)
  let z := Sum.elim (symbolic u m) y
  have hu : positive y = fun (i, n) => C ((1 : R) ^ (p ^ (n.val + 1))) *
      (z (Sum.inr i)).slot n.succ := by
    funext ⟨i, n⟩
    simp [positive, z]
  have one : (1 : R) ∈ cost (ZMod p) G b := one_mem_cost (zero_le_one.trans hb)
  have H : AdmitsPath (ZMod p) G p D (moveCost b) (l+1) (positive y) M := by
    rw [hu, ← hl]
    refine h G b hb F ?_ (clift N f q) ?_ Sum.inl Sum.inr z ?_ ?_
      (fun i n => symbolic_slot u i n)
      (Blift M) ?_ (Llift q) ?_ ?_ (fun _ => 1) (fun _ => one)
      M (fun i j => (one_mul _).symm) B hm hB ls hp hs D
    · exact fun i => (Nat.cast_le.mpr (map_totalDegree_le _ _)).trans (hd i)
    · rintro (i|i)
      · exact hx i
      · exact hY i
    · intro i
      dsimp only [F]
      rw [int_eval_map, equations, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.mpr (hy.2 i).symm
    · rintro (i|i)
      · rw [clift, Sum.elim_inl]
        dsimp only [f]
        rw [integral_X]
        rfl
      · change W.base (y i) = C (integral u (N i) * q)
        have hh := congrArg W.base (hy.2 i)
        rw [map_mul, symbolic_base_eval, symbolic_base_eval] at hh
        rw [map_mul, hh, mul_right_comm, ← map_mul, hq, map_one, one_mul]
    · rintro (i|i) j
      · rw [Blift, Sum.elim_inl]
        split
        · exact one
        · exact Submodule.zero_mem _
      · exact hM _ _
    · rintro (i|i) j
      · exact Submodule.zero_mem _
      · rw [Llift, Sum.elim_inr]
        split
        · exact hqc
        · exact Submodule.zero_mem _
    · intro j t
      simp only [F, pderiv_map, int_eval_map]
      exact jacobian Z N f q hq j t
  obtain ⟨path, hlen, moves, eval⟩ := H
  refine ⟨path, hlen, moves, hz, y, hy, ?_⟩
  have eq : (integral u Z) ^ (2 * Fintype.card I) * M.det = integral u (clearedJacobian Z N) := by
    dsimp only [M, f]
    rw [det_jac, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  intro g
  rw [eval, ← mul_assoc, ← map_pow, ← map_mul, pow_mul _ _ D, ← mul_pow, eq, map_pow]
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end Source450
section Source451
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition
variable {I : Type} [Fintype I] {m p : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma decompose_weight (v : I → ℝ) (e : Exps I m) :
    Finsupp.weight (fun j => v j.1 * (p : ℝ) ^ (j.2.val + 1)) e =
    ∑ i, v i * rowWt p i e := by
  classical
  simp only [rowWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [mul_ite, mul_left_comm]
variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma present
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (d : ℕ) (q : R)
    (hq : ∀ a ∈ cost (ZMod p) G (ε * D), ∃ P, u P = q * a ∧
      (P.totalDegree : ℝ) ≤ d * (ε * D))
    (g : PosPoly I m R) (hg : Typical (ZMod p) G p D ε g)
    {J : Type} (x y : I → J) (z : J → W p (m+1) (PosPoly I m R))
    (hz : ∀ i, W.base (z (x i)) = C (u (X i))) :
    ∃ F : WP J (m+1) (ZMod p),
      (∀ k ∈ F.vars, k.2 = 0 ∨ k.1 ∈ Set.range y) ∧
      waeval z F = C q * aeval (positive (z ∘ y)) g ∧
      ∀ (v : J → ℝ) (_ : ∀ j, 0 ≤ v j) (c : ℝ) (_ : 0 ≤ c) (_ : ∀ i, v (x i) ≤ c),
        Deg (scaledWt p v) (c * (d * (ε * D)) +
          (∑ i, v (y i)) * ((1 + ε) * D)) F := by
  choose P hP hd using fun e => hq _ (hg.coeff_mem e)
  let xb (i) : J × Fin (m+1) := (x i, 0)
  let yp (j : I × Fin m) : J × Fin (m+1) := (y j.1, j.2.succ)
  refine ⟨∑ e ∈ g.support, rename xb (P e) * rename yp (monomial e 1), ?_, ?_, ?_⟩
  · classical
    intro k hk
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hk)
    rcases Finset.mem_union.mp (vars_mul _ _ he) with h|h
    · obtain ⟨_, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inl rfl
    · obtain ⟨j, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inr ⟨j.1, rfl⟩
  · conv_rhs => rw [g.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    have base : (waeval z).comp (rename xb) =
        (IsScalarTower.toAlgHom (ZMod p) R (PosPoly I m R)).comp u :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, rename_X, waeval, aeval_X]
        exact hz i
    have he : waeval z (rename xb (P e)) = C (u (P e)) :=
      DFunLike.congr_fun base (P e)
    rw [map_mul, he, hP, map_mul, waeval, aeval_rename, aeval_monomial, aeval_monomial,
      map_one, one_mul, mul_assoc]
    rfl
  · intro v hv c hc hx
    apply Deg.sum
    intro e he
    apply Deg.mul
    · exact (((Deg.total _).mono (hd e)).scaled hc).rename
        (by simpa [xb, scaledWt, wt] using hx)
    · let w (j : I × Fin m) := v (y j.1) * (p : ℝ) ^ (j.2.val + 1)
      refine (Deg.monomial (w := w) ?_).rename (fun _ => le_refl _)
      rw [show Finsupp.weight w e = _ from decompose_weight (v ∘ y) e, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hv _)
      linarith [(abs_le.mp (hg.wt e he i)).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate [DecidableEq I] {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a i, (equations Z (N a) i).totalDegree ≤ b)
    (d D : ℕ) (δ : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ δ) (hε₂ : d * ε ≤ δ)
    (hε₃ : ((d : ℝ) + Fintype.card I) * ε ≤ 1)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (hu : Function.Injective u)
    (l : A → ℕ) (hclear : Clears u G d)
    (hcharts : ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a))
    (L : ℕ) (hL : G.card ≤ L) (hA : Fintype.card A ≤ L) (hl : ∀ a, l a + 1 ≤ L)
    (hi : ImplicitWittTransition) (hc : AtScale I m p D L (moveCost b) ε) :
    HasChartPoly Z N δ m D p := by
  let _wr := @W.ringData.{0}
  have : CharP R p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) R) p (Fact.out (p := p.Prime)).ne_zero
  choose ls len moves hzu y hy twist using fun a =>
    Transition.path Z (N a) hi u G b hb (hd a) (l a) (hcharts a) m D
  obtain ⟨f, hf, htyp, charts⟩ := hc _ G hL hA ls (fun a => (len a).trans (hl a)) moves
  obtain ⟨q, hq, clear⟩ := hclear (ε * D) (by positivity)
  obtain ⟨F, _, evalF, degF⟩ := present u d q clear f htyp id id
    (symbolic u m) (symbolic_base u)
  have hx : positive (symbolic u m ∘ id) = X :=
    funext fun ⟨i, n⟩ => symbolic_slot u i n
  rw [hx, aeval_X_left_apply] at evalF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at evalF
    exact (mul_ne_zero (C_ne_zero.mpr hq) hf) evalF.symm
  · have hw : wt p = scaledWt p (fun _ : I => 1) (s := m+1) := by
      funext; simp [scaledWt]
    rw [hw]
    apply (degF _ (fun _ => zero_le_one) 1 zero_le_one (fun _ => le_rfl)).mono
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hε₃ (Nat.cast_nonneg (α := ℝ) D)]
  intro a
  obtain ⟨g, hg, hgf⟩ := charts a
  obtain ⟨F', varsF', evalF', degF'⟩ := present u d q clear g hg Sum.inl Sum.inr
    (Sum.elim (symbolic u m) (y a)) (symbolic_base u)
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro i j h
    simpa using varsF' _ h
  · refine (degF' _ ?_ 1 zero_le_one (fun _ => le_rfl)).mono ?_
    · rintro (_|_)
      · exact zero_le_one
      · exact le_rfl
    · simpa [← mul_assoc] using
        (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg (α := ℝ) D))
  · intro i
    refine (degF' _ ?_ 0 le_rfl ?_).mono ?_
    · intro; split <;> norm_num
    · simp
    · simpa using (mul_le_mul_of_nonneg_right (add_le_add_right hε₁ 1)
        (Nat.cast_nonneg (α := ℝ) D))
  · intro S _ _ _ xs ys hxs hys
    refine sub_eq_zero.mp (diff_universal Z (N a) u D F F' (hy a) hu (hzu a)
      (show OnGraph Z (N a) xs ys from ⟨hxs, hys⟩) ?_)
    rw [Transition.diff, symbolic_base_eval, symbolic_base_eval, evalF, evalF']
    have : Sum.elim (symbolic u m) (y a) ∘ Sum.inr = y a := rfl
    rw [this, mul_left_comm _ (C q), twist a g, hgf,
      mul_left_comm (C q), sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rationalCertificate (hi : ImplicitWittTransition) (hc : LongJets) :
    RationalCertificate := by
  intro I A _ _ _ _ Z N hZ hJ δ hδ M
  let deg (j : A × I) := (equations Z (N j.1) j.2).totalDegree
  let b := ((Finset.univ.sup deg : ℕ) : ℝ) + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd a i : (equations Z (N a) i).totalDegree ≤ b :=
    (Nat.cast_le.mpr (Finset.le_sup (f := deg) (Finset.mem_univ (a, i)))).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨d, C, l, hgood⟩ := goodCharts Z N hZ hJ b hb
  let L := max (max C (Fintype.card A)) (Finset.univ.sup l + 1)
  have hl a : l a + 1 ≤ L :=
    (Nat.succ_le_succ (Finset.le_sup (f := l) (Finset.mem_univ a))).trans (le_max_right ..)
  let ε := min δ 1 / ((d : ℝ) + Fintype.card I + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hbound (t : ℝ) (ht : t ≤ (d : ℝ) + Fintype.card I + 1) : t * ε ≤ min δ 1 := by
    refine (mul_le_mul_of_nonneg_right ht hε.le).trans ?_
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hm : 0 ≤ moveCost b := by
    have : 0 ≤ b := zero_le_one.trans hb
    unfold moveCost; positivity
  obtain ⟨m₀, h⟩ := hc I L (moveCost b) hm ε hε
  let m := max M m₀
  obtain ⟨T₀, hscale⟩ := h m (le_max_right ..)
  refine ⟨m, le_max_left .., T₀ + 1, Nat.succ_pos _, ?_⟩
  intro T div hT
  filter_upwards [hgood] with p hp
  intro inst
  have hcount : AtScale I m p ((T * p ^ m : ℕ) : ℝ) L (moveCost b) ε := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hscale T p (Nat.le_of_succ_le (Nat.le_of_dvd hT div)) inst.out.pos
  let R := FractionRing (MvPolynomial I (ZMod p))
  let u := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) R
  have hu : Function.Injective u := IsFractionRing.injective _ _
  obtain ⟨G, hG, clear, charts⟩ := hp R u hu
  refine certificate Z N b hb hd d _ δ hε ?_ ?_ ?_ u hu l clear charts L
    (hG.trans (le_max_of_le_left (le_max_left ..)))
    (le_max_of_le_left (le_max_right ..)) hl hi hcount
  · simpa using (hbound 1 (by linarith)).trans (min_le_left ..)
  · exact (hbound _ (by linarith)).trans (min_le_left ..)
  · exact (hbound _ (by linarith)).trans (min_le_right ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rationalCertificate_direct : RationalCertificate :=
  rationalCertificate implicitWittTransition Count.long_jets
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end Source451
end Port322
namespace Port322
section Source246
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators
variable {K S : Type} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Outline (H : Price K Plane) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  unit : ∃ i j, dist (b i) (b j) = 1
  U : Set (Price K B)
  nhds : letI := @Price.topologyData; U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : Raw K (B ⊕ X)
  live : letI := @Obj.monoidZeroData; scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    letI := @Obj.monoidZeroData; Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Good {H : Price K Plane} (w : Outline H) (s : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : letI := @Price.funData; letI := @Device.tiles; q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : letI := @Price.funData; letI := @Device.tiles; p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    letI := @Price.funData; letI := @Outline.fintype; ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W, q (d.place i W) = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Square (H : Price K Plane) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → Plane)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Amplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ),
    ∃ H : Price K Plane, H.d = dist ∧ Square H ∧
      ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj
end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end Source246
section Source247
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {K : Type} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev LocalIndex (K : Type) [Field K] := Option (K →+* ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DyadicBound (a : ℝ) (x : K) : Prop :=
  ∃ (k : ℤ), k ≤ a ∧ ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ k * d)
namespace DyadicBound
variable {x y : K} {a b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (hx : DyadicBound a x) (h : a ≤ b) : DyadicBound b x := by
  obtain ⟨k, hk, d⟩ := hx
  exact ⟨k, hk.trans h, d⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero : DyadicBound a (0 : K) :=
  ⟨⌊a⌋, Int.floor_le _, 1, odd_one, by simp [isIntegral_zero]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_int (h : IsIntegral ℤ x) : DyadicBound 0 x :=
  ⟨0, by simp, 1, odd_one, by simpa⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma neg (hx : DyadicBound a x) : DyadicBound a (-x) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  exact ⟨k, hk, d, hd, by rw [neg_mul, neg_mul]; exact h.neg⟩
variable [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul (hx : DyadicBound a x) (hy : DyadicBound b y) :
    DyadicBound (a+b) (x*y) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  obtain ⟨l, hl, e, he, h'⟩ := hy
  refine ⟨k+l, by rw [Int.cast_add]; exact add_le_add hk hl, d*e, hd.mul he, ?_⟩
  rw [zpow_add₀ (by norm_num), Nat.cast_mul, mul_mul_mul_comm x y,
    mul_mul_mul_comm (x * _) (y * _)]
  exact h.mul h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma at_floor (hx : DyadicBound a x) :
    ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ ⌊a⌋ * d) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  have := Int.le_floor.mpr hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊a⌋ = k + n := ⟨(⌊a⌋-k).toNat, by omega⟩
  refine ⟨d, hd, ?_⟩
  rw [hn, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_right_comm]
  exact h.mul ((show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (B:=K) 2).pow _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add (hx : DyadicBound a x) (hy : DyadicBound a y) : DyadicBound a (x+y) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  obtain ⟨e, he, h'⟩ := hy.at_floor
  refine ⟨⌊a⌋, Int.floor_le _, d*e, hd.mul he, ?_⟩
  rw [add_mul, add_mul, Nat.cast_mul, ← mul_assoc, mul_comm (d:K) e, ← mul_assoc (y * _)]
  exact (h.mul (isIntegral_natCast _)).add (h'.mul (isIntegral_natCast _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, DyadicBound a (f i)) :
    DyadicBound a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma int_floor (hx : DyadicBound a x) (hi : IsIntegral ℤ x) :
    IsIntegral ℤ (x * 2 ^ ⌊a⌋) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  let n := (-⌊a⌋).toNat
  have co := (Nat.coprime_two_right.mpr hd).pow_right n
  have h' : IsIntegral ℤ (x * 2 ^ ⌊a⌋ * (2:K)^n) := by
    rw [mul_assoc, ← zpow_natCast (2:K) n, ← zpow_add₀ (by norm_num)]
    refine hi.mul ?_
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊a⌋ + n by unfold n; omega)
    rw [hm, zpow_natCast]
    simpa using isIntegral_natCast (B:=K) (2^m)
  have e := Nat.gcd_eq_gcd_ab d (2^n)
  rw [co] at e
  have e' := congrArg (Int.cast : ℤ → K) e
  push_cast at e'
  rw [← mul_one (x * _), e', mul_add, ← mul_assoc, ← mul_assoc (x * _) ((2:K)^n)]
  exact (h.mul (isIntegral_intCast _)).add (h'.mul (isIntegral_intCast _))
end DyadicBound
section
variable [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ σ : K →+* ℂ, (u (some σ) + u none)) / (2 * Fintype.card (K →+* ℂ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  unfold tax
  rw [div_eq_iff (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tax_add (u v : LocalIndex K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  unfold tax
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  unfold tax
  simp only [← mul_add, ← Finset.mul_sum, mul_div_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tax_neg_iff (u : LocalIndex K → ℝ) :
    tax u < 0 ↔ ∑ σ, (u (some σ) + u none) < 0 := by
  rw [tax, div_lt_iff₀ (by positivity), zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem prod_lb (y : K) (hi : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ y‖ := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ y‖)
      (fun τ => ‖τ y‖) (fun _ => rfl),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  let z : NumberField.RingOfIntegers K := ⟨y, hi⟩
  rw [show y = z from rfl, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr
    (show z ≠ 0 from fun h => hy (congrArg Subtype.val h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exit_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2:ℝ) ^ (u (some σ)))
    (hd : DyadicBound (u none) x) : x = 0 := by
  by_contra hx
  refine lt_irrefl (1:ℝ) <| lt_of_le_of_lt
    (prod_lb _ (hd.int_floor hi) (mul_ne_zero hx (zpow_ne_zero _ (by norm_num)))) ?_
  have h : (2:ℝ) ^ (∑ σ, (u (some σ) + u none)) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((tax_neg_iff _).mp hu)
  rw [Real.rpow_sum_of_pos (by norm_num)] at h
  refine lt_of_le_of_lt (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => ?_) h
  rw [map_mul, norm_mul, map_zpow₀, map_ofNat, norm_zpow, Complex.norm_ofNat,
    ← Real.rpow_intCast, Real.rpow_add (by norm_num)]
  exact mul_le_mul (ha σ)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
    (by positivity) (by positivity)
end
variable {X Y : Type} [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | none => ∀ x, DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2
namespace LocalBound
variable {t : LocalIndex K} {σ : K →+* ℂ} {a b : ℝ} {v w : X → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero : LocalBound t (0 : X → K) a := by
  cases t with
  | none => exact fun x => DyadicBound.zero
  | some => simp [LocalBound, sq_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg (h : LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | none => exact fun x => (h x).neg
  | some => simpa [LocalBound] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | none => exact fun x => (h x).mono e
  | some =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | none => exact fun x => h _
  | some =>
    simp only [LocalBound, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry (h : LocalBound (some σ) v a) (x) :
    ‖σ (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)
variable [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | none => exact fun _ => (h _).mul (k _)
  | some =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add (h : LocalBound t v a) (k : LocalBound t w a) :
    LocalBound t (v+w) (a+1) := by
  cases t with
  | none => exact fun x => ((h x).add (k x)).mono (by linarith)
  | some σ =>
    simp only [LocalBound, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z+u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]
end LocalBound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)
omit [Fintype X] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))
open NumberField in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clear [NumberField K] (v : X → K) :
    ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IntegralEntries.fits [NumberField K] {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, LocalBound t v a := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun σ : K →+* ℂ => ∑ x, ‖σ (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (_|σ)
  · exact fun x => (DyadicBound.of_int (h x)).mono (by positivity)
  · simp only [LocalBound, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | none => exact fun _ => DyadicBound.of_int isIntegral_one
  | some => simp [LocalBound]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LocalBound.pow [CharZero K] {t : LocalIndex K} {v : X → K} {a}
    (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp [tpow_apply], Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    have eq : tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end Source247
section Source248
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev WeightTest (K S : Type) [Field K] := Obj K S → ℤ → Prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LocalExpansion (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  let _dw := @Obj.monoidZeroData
  IntegralEntries v ∧ ∃ u : LocalIndex K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, LocalBound t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SpanBound (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, LocalExpansion L (y i) (a + bits X) b W
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasSpanBound (r : Obj K S) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → SpanBound L v a b W
variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : WeightTest K S}
namespace LocalExpansion
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : LocalExpansion L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : LocalExpansion L v a' b' W' := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, j, e, g⟩ := h t
  exact ⟨I, tI, hi.trans (two_mono eb), w, j, e,
    fun i => ⟨(g i).1, fun h => ew _ _ ((g i).2 h)⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trivial (hv : IntegralEntries v) (h : ∀ t, LocalBound t v a)
    (hw : W (Raw.of L v).obj 0) : LocalExpansion L v a 0 W := by
  refine ⟨hv, (fun _ => a), (tax_const a).le, fun t => ?_⟩
  exact ⟨Unit, inferInstance, by simp, (fun _ => v), (fun _ => 0),
    by simp, fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod (hv : LocalExpansion L v a b W) (hz : LocalExpansion M z a' b' W')
    (hw : letI := @Obj.monoidZeroData; ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    LocalExpansion (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨hv, u, hu, h⟩ := hv
  obtain ⟨hz, u', hu', h'⟩ := hz
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, e, g⟩ := h t
  obtain ⟨J, tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × J, inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)), (fun p => i p.1 + j p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum, tmul_apply]
  · dsimp only
    rw [Int.cast_add, add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x * y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap (h : LocalExpansion L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    LocalExpansion M (v ∘ e) a b W := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, f, g⟩ := h t
  refine ⟨I, tI, hi, (fun k => w k ∘ e), i, fun y => f _, fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g k).2
end LocalExpansion
namespace SpanBound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero : SpanBound L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simp; positivity, Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : SpanBound L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : SpanBound L v a' b' W' := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e,
    fun i => (g i).mono (by gcongr) eb ew⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod [Nonempty X] [Nonempty Y]
    (hv : SpanBound L v a b W) (hz : SpanBound M z a' b' W')
    (hw : letI := @Obj.monoidZeroData; ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    SpanBound (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨I, tI, hi, c, w, e, g⟩ := hv
  obtain ⟨J, tJ, hj, c', w', e', g'⟩ := hz
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod, add_add_add_comm]
    exact (g _).prod (g' _) hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap (h : SpanBound L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    SpanBound M (v ∘ e) a b W := by
  obtain ⟨I, tI, hi, c, y, f, g⟩ := h
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem liquid (h : SpanBound L v a b W) :
    HasSpanBound (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero
end SpanBound
namespace HasSpanBound
variable {x y : Obj K S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : HasSpanBound x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : HasSpanBound x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero : letI := @Obj.monoidZeroData; HasSpanBound (0 : Obj K S) a b W := by
  let _dw := @Obj.monoidZeroData
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact SpanBound.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one (hw : letI := @Obj.monoidZeroData; W 1 0) : letI := @Obj.monoidZeroData; HasSpanBound (1 : Obj K S) 0 0 W := by
  let _dw := @Obj.monoidZeroData
  apply SpanBound.liquid (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial (fun _ => isIntegral_one) (fun _ => LocalBound.unit _) hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul (hx : HasSpanBound x a b W) (hy : HasSpanBound y a' b' W')
    (hw : letI := @Obj.monoidZeroData; ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    letI := @Obj.monoidZeroData; HasSpanBound (x*y) (a+a') (b+b') W'' := by
  let _dw := @Obj.monoidZeroData
  let _dr := @Raw.finite
  by_cases e : x*y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid
end HasSpanBound
section LocalFinite
open Filter
variable {I : Type*} {V : I → WeightTest K S} {l : Filter I}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LocalExpansion.finite_mono (h : LocalExpansion L v a b W)
    (ew : letI := @Obj.monoidZeroData; ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, LocalExpansion L v a b (V i) := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨hv, u, hu, h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t,
    fun k => ⟨(g t k).1, gi t k⟩⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasSpanBound.finite_mono {x : Obj K S} (h : HasSpanBound x a b W)
    (ew : letI := @Obj.monoidZeroData; ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, HasSpanBound x a b (V i) := by
  let _dw := @Obj.monoidZeroData
  let _dr := @Raw.finite
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J, tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact SpanBound.liquid (L:=r.lay) (v:=r.val) ⟨J, tJ, hi, c, y, e, gi⟩
end LocalFinite
section DiskExit
variable {c : ℝ} {A : Set (Obj K S)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LocalExpansion.exit (h : LocalExpansion L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0)
    (hw : letI := @Obj.monoidZeroData; ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (LocalIndex K) + b) L v := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add, rpow_bits]
    calc
      _ ≤ ∑ t, ((R t).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : LocalIndex K, (2:ℝ)^b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y hy
    obtain ⟨t, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hj, hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simp_rw [e t, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x, f x * w t i x = 0) ∨ LocalBound t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h|h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b+c+bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      linarith only [hu, hneg]
    · intro σ
      let t := some σ
      rw [eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2:ℝ)^(bits X) * (2^c * 2^(u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h|h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2:ℝ)^c * 2^(u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2:ℝ)^b * (2^(bits X) * (2^c * 2^(u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add, two_add, two_add]; dsimp [t]; ring
    · rw [eq none]
      apply DyadicBound.sum
      intro i _
      rcases hterm none i with h|h
      · rw [h]; exact DyadicBound.zero
      refine DyadicBound.sum _ _ fun x _ =>
        ((DyadicBound.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb, hc, bits_nonneg X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem SpanBound.exit (h : SpanBound L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0)
    (hw : letI := @Obj.monoidZeroData; ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (LocalIndex K) + b)) L v := by
  obtain ⟨I, tI, hi, d, y, e, g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i, ((R i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2:ℝ)^(bits (LocalIndex K) + b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
end DiskExit
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end Source248
section Source249
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def charge (d n : ℕ) : ℝ :=
  d * bits (Fin (n+1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_nonneg (d n) : 0 ≤ charge d n :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_add (d e n) :
    charge (d+e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_charge (d n) :
    (2:ℝ) ^ charge d n = ↑(n+1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_charge_le (d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp ((two_charge d n).le.trans hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)
variable {σ : K →+* ℂ}
omit [NumberField K] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem entry_act (d : X × Y → ℤ) (v : X → K) (z : ℂ) (y) :
    z * σ (act d v y) = ∑ x, (z * σ (v x)) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fits_act_none (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound none v a) : LocalBound none (act d v) a := by
  intro y
  refine DyadicBound.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (DyadicBound.of_int (isIntegral_intCast (B:=K) (d (x, y))))
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fits_scaled {v : X → K} (a g : ℝ) :
    LocalBound (some σ) v (g+a) ↔
      ∑ x, ‖↑((2:ℝ)^(-a)) * σ (v x)‖ ^ 2 ≤ ((2:ℝ)^g) ^ 2 := by
  simp only [LocalBound, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num), inv_pow, inv_mul_le_iff₀ (by positivity), two_add,
    mul_pow, mul_comm (((2:ℝ)^g) ^ 2)]
variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem liquid_of_tintable {a b c : ℝ}
    (h : LocalExpansion L v a b W)
    (stable : letI := @Obj.monoidZeroData; ∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tintable :
      ∀ (E : Type) [Fintype E] (f : E → X → ℂ),
        ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (2:ℝ) ^ c ∧
        ∃ (p : B → K) (d : B → X × Y → ℤ),
        (∀ y, z y = ∑ i, p i * act (d i) v y) ∧
        ∀ i, (L.prod M).Pure (d i) ∧
          ∑ e, ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2 ≤
            Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2) :
    HasSpanBound (Raw.of M z).obj (a + (bits (K →+* ℂ) + b)) (b+c) W := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : K →+* ℂ, I (some σ)
  let wt (e : E) : ℝ := u (some e.1) + j (some e.1) e.2
  let f (e : E) (x : X) : ℂ :=
    ↑((2:ℝ)^(-wt e)) * e.1 (w (some e.1) e.2 x)
  obtain ⟨B, tB, hB, p, d, ez, h⟩ := tintable E f
  let r := bits (K →+* ℂ) + b
  let extra := bits Y + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2:ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ:=e.1) (wt e) 0 (v:=w (some e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2:ℝ)^extra)^2 := by
    calc
      _ ≤ (2:ℝ)^extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  apply SpanBound.liquid
  refine ⟨B, tB, hB.trans (two_mono (le_add_of_nonneg_left hb)), p,
    (fun i => act (d i) v), ez, fun i => ?_⟩
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨I t, tI t, (hi t).trans (two_mono (le_add_of_nonneg_right hc)),
    (fun k => act (d i) (w t k)), j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | none => exact (fits_act_none _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | some σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2:ℝ)^(-(u (some σ)+ j (some σ) k))) *
          σ (w (some σ) k x) = f ⟨σ, k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f:=fun e =>
        ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩:E))
  · have rel : Obj.Res (Raw.of L (w t k)).obj
        (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem liquid_power [Fintype S] [Nonempty X]
    (res : L.Res v M z) :
    letI := @Obj.monoidZeroData; ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : WeightTest K S),
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj ^ n)
        (a + (bits (K →+* ℂ) + b)) (b + charge d n) W := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S,
    fun n a b W hb stable h => ?_⟩
  rw [←Raw.power_obj]
  refine liquid_of_tintable (M:=M.pow n) (z:=tpow z n) h stable hb (charge_nonneg ..) ?_
  intro E tE f
  obtain ⟨B, tB, hB, p, d, e, pure⟩ := benign_power hm n f
  refine ⟨B, tB, by rw [two_charge]; exact_mod_cast hB, p, d, fun y => ?_, pure⟩
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum, tpow_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..
universe u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure WeightedPrices (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i
variable {I : Type u}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def WeightedPrices.within (P : WeightedPrices K S I) (b : I → ℝ) : WeightTest K S :=
  let _df := @Price.funData
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PowerBound (P : WeightedPrices K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  let _dw := @Obj.monoidZeroData
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n : ℕ, LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      (P.within (fun i => n * b i))
namespace PowerBound
variable {P : WeightedPrices K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero : letI := @Obj.monoidZeroData; PowerBound P (0 : Obj K S) a b := fun h => (h rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (h : PowerBound P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma res (h : PowerBound P x a b) (rel : x.Res y) :
    PowerBound P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h (rel.ne hy)
  exact ⟨X, tX, L, v, r.trans rel, g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem via_obj {α β}
    (eq : (Raw.of L v).obj = (Raw.of M z).obj)
    (ne : letI := @Obj.monoidZeroData; (Raw.of L v).obj ≠ 0)
    (h : LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul (hx : PowerBound P x a b) (hy : PowerBound P y a' b') :
    letI := @Obj.monoidZeroData; PowerBound P (x*y) (a+a') (fun i => b i + b' i) := by
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _df := @Price.funData
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c+d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj, Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i, hy i, (P.price i).mul_le x y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_fits (hv : IntegralEntries v) (g : ∀ t, LocalBound t v a) :
    letI := @Price.funData; PowerBound P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  let _dw := @Obj.monoidZeroData
  let _df := @Price.funData
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine LocalExpansion.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one : letI := @Obj.monoidZeroData; PowerBound P (1 : Obj K S) 0 (fun _ => 0) := by
  let _dw := @Obj.monoidZeroData
  refine (of_fits (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => LocalBound.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, PowerBound P (x j) (a j) (b j)) :
    letI := @Obj.monoidZeroData; PowerBound P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  let _dw := @Obj.monoidZeroData
  induction t using Finset.induction_on with
  | empty => simpa using (one (P:=P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow (h : PowerBound P x a b) (n : ℕ) :
    letI := @Obj.monoidZeroData; PowerBound P (x^n) (n*a) (fun i => n * b i) := by
  let _dw := @Obj.monoidZeroData
  induction n with
  | zero => simpa using (one (P:=P))
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crude (x : Obj K S) :
    letI := @Price.funData; ∃ a, ∀ {T : Type} {J : Type u} (P : WeightedPrices K T J) (f : S → T),
      PowerBound P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  let _dr := @Raw.finite
  let _df := @Price.funData
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel : x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv : y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L:=L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem liquidity_core [Fintype S] (h : PowerBound P x a b) (hx : letI := @Obj.monoidZeroData; x ≠ 0) :
    letI := @Obj.monoidZeroData; ∃ d, ∀ n : ℕ,
      let e := bits (K →+* ℂ) + charge d n
      HasSpanBound (x^n) (n*a + e) e (P.within (fun i => n * b i)) := by
  let _dw := @Obj.monoidZeroData
  let _dr := @Raw.finite
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c+d, fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j, Obj.Res r s → P.within (fun i => n * b i) r j →
      s ≠ 0 → P.within (fun i => n * b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  linarith only [charge_nonneg d n]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma liquid [Finite S] (h : PowerBound P x a b) :
    ∃ e, HasSpanBound x (a+e) e (P.within b) := by
  let _dw := @Obj.monoidZeroData
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨0, HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  exact ⟨bits (K →+* ℂ) + charge d 1, by simpa using g 1⟩
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma liquid_pow [Finite S] (h : PowerBound P x a b) {ε : ℝ} (he : 0 < ε) :
    letI := @Obj.monoidZeroData; ∃ n : ℕ, 0 < n ∧
      HasSpanBound (x^n) (n*a + ε*n) (ε*n) (P.within (fun i => n * b i)) := by
  let _dw := @Obj.monoidZeroData
  by_cases hx : x = 0
  · exact ⟨1, by decide, by rw [hx, pow_one]; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (bits (K →+* ℂ) / (ε/2)))
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le : bits (K →+* ℂ) + charge d n ≤ ε*n := by
    linarith only [(div_le_iff₀ (half_pos he)).mp hn, cn]
  exact ⟨n, np, (g n).mono (by gcongr) le (fun _ _ => id)⟩
end PowerBound
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end Source249
section Source250
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]
variable {t : LocalIndex K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma LocalBound.sum [CharZero K] {v : Y → X → K} {a : ℝ}
    (h : ∀ y, LocalBound t (v y) a) :
    LocalBound t (∑ y, v y) (a + bits Y) := by
  cases t with
  | none =>
    intro x
    rw [Finset.sum_apply]
    exact (DyadicBound.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | some σ =>
    have entry (x : X) :
        ‖σ ((∑ y, v y) x)‖ ^ 2 ≤ 2 ^ bits Y * ∑ y, ‖σ (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply, map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun y => ‖σ (v y x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, two_add,
      mul_pow, pow_two ((2:ℝ)^bits Y), mul_assoc]
    gcongr
    exact card_le_rpow_bits _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DyadicBound.prod [CharZero K] {I : Type*} (s : Finset I)
    (a : I → ℝ) (v : I → K) (h : ∀ i, DyadicBound (a i) (v i)) :
    DyadicBound (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .of_int isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma LocalBound.pi [CharZero K] [DecidableEq Y] {v : Y → X → K} {a : Y → ℝ}
    (h : ∀ y, LocalBound t (v y) (a y)) :
    LocalBound t (tpi v) (∑ y, a y) := by
  cases t with
  | none => exact fun x => .prod _ _ _ (fun y => h y _)
  | some σ =>
    simp only [LocalBound, tpi_apply, map_prod, norm_prod,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun y _ => h y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop :=
  let _dw := @Obj.monoidZeroData
  let _df := @Price.funData
  x ≠ 0 → p x ≤ b
variable {p : Price K S} {x : Obj K S} {b b' : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma AtMost.zero : letI := @Obj.monoidZeroData; AtMost p 0 b := fun h => (h rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    letI := @Obj.monoidZeroData; AtMost p (∏ i, x i) (∑ i, b i) := by
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _dt := @Obj.nontrivialData
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  let _dw := @Obj.monoidZeroData
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h
variable [Laws]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  let _dw := @Obj.monoidZeroData
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tally [DecidableEq Y] {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_le {n : ℕ} (a : Bool → Fin (n+1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f, rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool, Real.rpow_neg_one]; norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PowerBound.binary [NumberField K]
    {D : Type*} {P : WeightedPrices K S D} {v : X → K} {u : LocalIndex K → ℝ}
    {a : ℝ} {b : D → ℝ}
    (hv : IntegralEntries v) (hg : L.supp ⊆ Set.range g) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k * j i)) :
    PowerBound P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨w, j, eq, e⟩ := split t
  let T := Bool → Fin (n+1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ _ := fiber_le r
  constructor
  · have each (f : F) : LocalBound t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using LocalBound.pi (fun i => (e (f.val i)).1)
    exact (LocalBound.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end Source250
section Source251
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure PriceDefect (p : Price K S) where
  tile : Obj K S
  live : letI := @Obj.monoidZeroData; tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1}
      (f : S → T) (P : WeightedPrices K T I) (scale err : I → ℝ) :
    letI := @Price.funData; (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    PowerBound P (Obj.map f tile) (-1)
      (fun i => scale i * (p tile - 20) + 2 * err i)
variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma discount_binary (hn : letI := @Obj.monoidZeroData; (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (split : letI := @Price.funData; ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty (PriceDefect p) := by
  let _dw := @Obj.monoidZeroData
  let _df := @Price.funData
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a : LocalIndex K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_, hn, insert bit (Finset.univ.image F), _, hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine PowerBound.binary hv supp hu (fun t => ⟨w t, j t, eq t, fun i =>
    ⟨(h t i).1, fun k live => ?_⟩⟩)
  have width : (P.price k).width f ≤ scale k * p.width id + err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx : x ≠ 0 := fun e => live (by rw [e, map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t,i), Finset.mem_univ _, rfl⟩))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cost_other (e : X → K)
    (h : letI := @Price.funData; AtMost p (Raw.of L (v-e)).obj (p (Raw.of L v).obj)) :
    letI := @Price.funData; p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  let _dw := @Obj.monoidZeroData
  let _df := @Price.funData
  have rel : Obj.Res (Raw.of L (v-e)).obj (Raw.of L (-(v-e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v-e) = (fun i => (v-e) i * (-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v-e))).obj := by rw [← sub_eq_add_neg, sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n : (Raw.of L (v-e)).obj = 0
      · rw [n, p.zero]; exact p.nonneg _
      · exact h n
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FiniteObstruction (K S : Type) [Field K] [NumberField K] (p : Price K S) : Prop :=
  let _df := @Price.funData
  ∀ {X} [Fintype X] (L : Layout S X) (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a : LocalIndex K → ℝ), tax a < 0 → ∀ δ : ℝ, 0 < δ →
      ¬ ∀ᶠ n : ℕ in atTop, ∀ t, ∃ e, LocalBound t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n * (p (Raw.of L v).obj - δ))
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_large {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a / c))] with _ hn
  exact (div_le_iff₀ hc).mp hn
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fits_shift (hv : IntegralEntries v) (a : LocalIndex K → ℝ) :
    ∃ C : ℕ, (0:ℝ) < C ∧ ∀ t, LocalBound t v (a t + C) := by
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C, (le_max_right ..).trans_lt hc, fun t => (hb t).mono
    (by have h : b - a t ≤ m := hm ⟨t,rfl⟩
        linarith only [h, (le_max_left ..).trans hc.le])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K S p := by
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _df := @Price.funData
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  let r := δ/2 / C
  have hr : 0 < r := div_pos (half_pos hd) hc
  have rC : r * C = δ / 2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M, hM⟩ := (eventually_large hr (20 + 2 * p.width id)).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and
    ((eventually_large (neg_pos.mpr ha) (M+3)).and
    (eventually_large (half_pos hd) (20 + p.width id)))).exists
  have block : (Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj ^ n :=
    (Raw.of L v).power_obj n
  have live : (Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n * a t + ((M:ℝ)+2)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e, he, low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n*C else -(M:ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only), fun _ => ?_⟩
    have weak : AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
    refine ⟨?_, low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α:=ℝ) M]
    · rw [block, p.pow, mul_left_comm r, rC]
      linarith only [room]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end Source251
end Port322

