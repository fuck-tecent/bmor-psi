import Conjectures.Erdos.P389.Part035


                
section
open Finset Filter Polynomial
noncomputable section

variable {α : Type*} {ι : Type} [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Strong (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) : Prop :=
  ∀ r χ, G.WTest r χ → ∀ m : ℕ, 0 < m → ∀ C : ℝ, 0 ≤ C →
    ∀ᶠ X in (U : Filter α), ∀ P : Polynomial ℝ, (∀ t : ℝ, P.eval t = χ (g X t)) →
      ∀ a : ℤ, C < |(m:ℝ)*P.coeff r - a| * (N X : ℝ)^r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.wtest [Fintype ι] {χ : (ι → ℝ) → ℝ} (hχ : G.Horiz χ)
    (hne : χ ≠ 0) : ∃ r, G.WTest r χ := by
  let S := univ.filter (fun i => χ (Pi.single i 1) ≠ 0)
  have hS : S.Nonempty := by
    by_contra hn
    have hh : E396RPoly G.w 0 χ := hχ.poly_bounded (fun i _ => by
      by_contra h'
      exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩)
    exact hne (funext fun x => (hh.agree x 0 (fun j hj => False.elim
      ((G.pos j).not_ge hj))).trans hχ.zero)
  obtain ⟨i,hi,hi'⟩ := S.exists_max_image G.w hS
  have hp : E396RPoly G.w (G.w i) χ := hχ.poly_bounded (fun j hj => by
    by_contra h'
    exact hj.not_ge (hi' j (mem_filter.mpr ⟨mem_univ _,h'⟩)))
  obtain ⟨c,hc⟩ := hχ.rat_value (e396_ratPoint_single i)
  refine ⟨G.w i,hp,hχ.zero,⟨i,rfl,c,?_,?_⟩,?_⟩
  · intro hzero
    exact (mem_filter.mp hi).2 (by rw [← hc,hzero,Rat.cast_zero])
  · intro x t
    rw [hp.top_add G.pos x _ (G.single_low i t),hχ.zero,sub_zero,
      hp.agree _ (G.epow (Pi.single i 1) t)
        (fun j hj => (G.epow_single_low i t j hj).symm),hχ.epow,hc,mul_comm]
  · simp only [E396BiPoly,hχ.law,add_sub_cancel_left,sub_self]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.noFlat [Fintype ι] (hg : G.Strong U N g) :
    G.NoFlat U N g := by
  intro χ hχ hne P hp hfl
  obtain ⟨r,hr⟩ := hχ.wtest hne
  obtain ⟨q,C,hq,hc,h⟩ := hfl
  obtain ⟨X,hX,hX'⟩ := (h.and (hg r χ hr q hq C hc)).exists
  obtain ⟨a,ha⟩ := hX r hr.pos
  exact ha.not_gt (hX' (P X) (hp X) a)
end
end

               
section
open Filter
noncomputable section

variable {α : Type*} {ι κ μ : Type} {G : E396Nil ι} {H : E396Nil κ} {K : E396Nil μ}
    {U : Ultrafilter α} {N : α → ℕ} {a b : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Slow (U : Ultrafilter α) (N : α → ℕ) (f : α → ℝ → ℝ) :=
  ∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X in (U : Filter α),
    ∀ t : ℝ, |t| ≤ R*N X → |f X t| ≤ B

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396GridRat (U : Ultrafilter α) (f : α → ℝ → ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ X in (U : Filter α), ∀ n : ℤ, e396_clear D (f X n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.slow {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ} {rat : Bool}
    (hf : E396WPoly rat w d f) (ha : ∀ i, E396Slow U N (fun X t => a X t i)) :
    E396Slow U N (fun X t => f (a X t)) := by
  intro R hR
  induction hf with
  | const x _ => exact ⟨|x|,abs_nonneg _,Eventually.of_forall fun _ _ _ => le_rfl⟩
  | var i => exact ha i R hR
  | add _ _ h₁ h₂ =>
    obtain ⟨B,hB,h⟩ := h₁
    obtain ⟨C,hC,h'⟩ := h₂
    exact ⟨B+C,by positivity,(h.and h').mono fun X hx t ht =>
      (abs_add_le _ _).trans (add_le_add (hx.1 t ht) (hx.2 t ht))⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨B,hB,h⟩ := h₁
    obtain ⟨C,hC,h'⟩ := h₂
    exact ⟨B*C,by positivity,(h.and h').mono fun X hx t ht => by
      rw [abs_mul]
      exact mul_le_mul (hx.1 t ht) (hx.2 t ht) (abs_nonneg _) hB⟩
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.gridRat {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : E396RPoly w d f) (ha : ∀ i, E396GridRat U (fun X t => a X t i)) :
    E396GridRat U (fun X t => f (a X t)) := by
  induction hf with
  | const x hx =>
    obtain ⟨q,rfl⟩ := hx rfl
    exact ⟨q.den,q.den_pos,Eventually.of_forall fun _ _ => .rat q⟩
  | var i => exact ha i
  | add _ _ h₁ h₂ =>
    obtain ⟨B,hB,h⟩ := h₁
    obtain ⟨C,hC,h'⟩ := h₂
    exact ⟨B*C,by positivity,(h.and h').mono fun X hx n =>
      ((hx.1 n).mono (dvd_mul_right _ _)).add ((hx.2 n).mono (dvd_mul_left _ _))⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨B,hB,h⟩ := h₁
    obtain ⟨C,hC,h'⟩ := h₂
    exact ⟨B*C,by positivity,(h.and h').mono fun X hx n => (hx.1 n).mul (hx.2 n)⟩
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Smooth (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ) (a : α → ℝ → ι → ℝ) :=
  (∀ X, G.Seq (a X)) ∧ ∀ i, E396Slow U N (fun X t => a X t i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Rational (G : E396Nil ι) (U : Ultrafilter α) (a : α → ℝ → ι → ℝ) :=
  (∀ X, G.Seq (a X)) ∧ ∀ i, E396GridRat U (fun X t => a X t i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.zero : G.Smooth U N (fun _ _ => 0) :=
  ⟨fun _ => G.seq_const _,fun _ _ _ => ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.zero : G.Rational U (fun _ _ => 0) :=
  ⟨fun _ => G.seq_const _,fun _ => ⟨1,by decide,Eventually.of_forall fun _ _ => .zero 1⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.mul (ha : G.Smooth U N a) (hb : G.Smooth U N b) :
    G.Smooth U N (fun X t => G.mul (a X t) (b X t)) := by
  refine ⟨fun X => (ha.1 X).group_mul (hb.1 X),fun i => ?_⟩
  exact (G.mul_poly i).slow (a:=fun X t => Sum.elim (a X t) (b X t))
    (Sum.rec (fun j => ha.2 j) fun j => hb.2 j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.mul (ha : G.Rational U a) (hb : G.Rational U b) :
    G.Rational U (fun X t => G.mul (a X t) (b X t)) := by
  refine ⟨fun X => (ha.1 X).group_mul (hb.1 X),fun i => ?_⟩
  exact (G.mul_poly i).gridRat (a:=fun X t => Sum.elim (a X t) (b X t))
    (Sum.rec (fun j => ha.2 j) fun j => hb.2 j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.inv {g : ℝ → ι → ℝ} (h : G.Seq g) : G.Seq (fun t => G.inv (g t)) :=
  h.map G.inv_poly.real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.inv (ha : G.Smooth U N a) :
    G.Smooth U N (fun X t => G.inv (a X t)) :=
  ⟨fun X => (ha.1 X).inv,fun i => (G.inv_poly i).slow ha.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.inv (ha : G.Rational U a) :
    G.Rational U (fun X t => G.inv (a X t)) :=
  ⟨fun X => (ha.1 X).inv,fun i => (G.inv_poly i).gridRat ha.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.map {T : G.Morphism H} (ha : G.Smooth U N a) (hT : T.Filtered) :
    H.Smooth U N (fun X t => T.F (a X t)) :=
  ⟨fun X => (ha.1 X).map hT.real,fun i => (hT i).slow ha.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.map {T : G.Morphism H} (ha : G.Rational U a) (hT : T.Filtered) :
    H.Rational U (fun X t => T.F (a X t)) :=
  ⟨fun X => (ha.1 X).map hT.real,fun i => (hT i).gridRat ha.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.chain (T : G.Morphism H) {S : H.Morphism K} (hS : S.Filtered)
    (hT : T.Filtered) : G.Morphism K where
  F x := S.F (T.F x)
  mul x y := by rw [T.mul,S.mul]
  poly i := ⟨K.w i,(hS i).comp hT⟩
end
end

             
section
open Finset Filter Function Polynomial
noncomputable section

variable {α : Type*} {ι κ μ : Type} {G : E396Nil ι} {H : E396Nil κ} {K : E396Nil μ}
    {U : Ultrafilter α} {N : α → ℕ} {a b : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Factor (G : E396Nil ι) (H : E396Nil κ)
    (U : Ultrafilter α) (N : α → ℕ) (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ) :=
  ∃ (T : H.Morphism G) (l r : α → ℝ → ι → ℝ), T.Filtered ∧ T.Integral ∧
    G.Smooth U N l ∧ G.Rational U r ∧
    ∀ᶠ X in (U : Filter α), ∀ t, g X t = G.mul (G.mul (l X t) (T.F (h X t))) (r X t)

variable {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {k : α → ℝ → μ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Refines (G : E396Nil ι) (H : E396Nil κ)
    (U : Ultrafilter α) (N : α → ℕ) (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ) :=
  ∃ (T : H.Morphism G) (l r : α → ℝ → ι → ℝ), T.Filtered ∧ T.Integral ∧
    Injective T.F ∧ G.Smooth U N l ∧ G.Rational U r ∧
    ∀ᶠ X in (U : Filter α), ∀ t, g X t = G.mul (G.mul (l X t) (T.F (h X t))) (r X t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Refines.factor (hs : G.Refines H U N g h) : G.Factor H U N g h := by
  obtain ⟨T,l,r,hT,hi,_,hl,hr,he⟩ := hs
  exact ⟨T,l,r,hT,hi,hl,hr,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Refines.refl : G.Refines G U N g g :=
  ⟨Morphism.ident G,_,_,Morphism.filtered_ident G,Morphism.integral_ident G,
    injective_id,Smooth.zero,Rational.zero,Eventually.of_forall fun _ _ => by rw [G.zero_mul,G.mul_zero]; rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Refines.trans (hh : G.Refines H U N g h) (hk : H.Refines K U N h k) :
    G.Refines K U N g k := by
  obtain ⟨T,l,r,hT,hTi,hJ,hl,hr,hg⟩ := hh
  obtain ⟨S,u,v,hS,hSi,hI,hu,hv,hh⟩ := hk
  refine ⟨S.chain hT hS,_,_,fun i => (hT i).comp hS,fun x hx => hTi _ (hSi x hx),
    hJ.comp hI,hl.mul (hu.map hT),(hv.map hT).mul hr,?_⟩
  filter_upwards [hg,hh] with X hx hy t
  rw [hx,hy,T.mul,T.mul]
  simp only [G.assoc,Morphism.chain]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.refl : G.Factor G U N g g :=
  ⟨Morphism.ident G,_,_,Morphism.filtered_ident G,Morphism.integral_ident G,
    Smooth.zero,Rational.zero,Eventually.of_forall fun _ _ => by rw [G.zero_mul,G.mul_zero]; rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.trans (hh : G.Factor H U N g h) (hk : H.Factor K U N h k) :
    G.Factor K U N g k := by
  obtain ⟨T,l,r,hT,hTi,hl,hr,hg⟩ := hh
  obtain ⟨S,u,v,hS,hSi,hu,hv,hh⟩ := hk
  refine ⟨S.chain hT hS,_,_,fun i => (hT i).comp hS,fun x hx => hTi _ (hSi x hx),
    hl.mul (hu.map hT),(hv.map hT).mul hr,?_⟩
  filter_upwards [hg,hh] with X hx hy t
  rw [hx,hy,T.mul,T.mul]
  simp only [G.assoc,Morphism.chain]

variable [Fintype ι] [DecidableEq ι] {r d : ℕ} {χ : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.drop (hw : ∀ i, G.w i ≤ d) (hχ : G.WTest r χ) :
    ∃ (κ : Type) (_ : Fintype κ) (H : E396Nil κ) (T : H.Morphism G),
      T.Filtered ∧ T.Integral ∧ Injective T.F ∧ (∀ i, H.w i ≤ d) ∧ (∑ i, H.w i) < (∑ i, G.w i) ∧
      ∀ (g : ℝ → ι → ℝ), G.Seq g →
        ∀ Q : Polynomial ℝ, Q.natDegree ≤ r-1 → (∀ t, Q.eval t = χ (g t)) →
          (r = 1 → χ (g 0) = 0) →
          ∃ h : ℝ → κ → ℝ, H.Seq h ∧ ∀ t, g t = T.F (h t) := by
  by_cases hr : 1 < r
  · obtain ⟨i,hi,c,hc,hs⟩ := hχ.slope
    subst r
    obtain ⟨H,A,E,_,hh,he⟩ :=
      G.lower (i:=i) (ℓ:=G.w i-1) (by omega) (by omega) hχ.poly hχ.zero hc hs hχ.defect
    have hw' (l) : H.w l ≤ G.w l := by
      by_cases h : l=i
      · simp [hh,h]
      simp [hh,h]
    let T : H.Morphism G := ⟨A.F,A.mul,fun j => ⟨_,A.poly j⟩⟩
    refine ⟨ι,inferInstance,H,T,A.poly,A.int,A.F.injective,fun l => (hw' l).trans (hw l),?_,?_⟩
    · exact sum_lt_sum (fun l _ => hw' l) ⟨i,mem_univ _,by rw [hh,update_self]; omega⟩
    intro g hg Q hQ hv _
    refine ⟨fun t => A.F.symm (g t),?_,fun t => (A.F.apply_symm_apply _).symm⟩
    intro l
    by_cases h : l=i
    · subst l
      refine ⟨C ((E:ℝ)⁻¹) * Q,?_,?_⟩
      · rw [hh,update_self]
        exact natDegree_mul_le.trans (by simpa using hQ)
      · intro t
        simp [he,hv]
    rw [hh,update_of_ne h]
    obtain ⟨R,hR,hr⟩ := hg.apply_poly (A.inv_poly l).real
    exact ⟨R,hR,fun t => (hr t).symm⟩
  have hr' : r=1 := by have := hχ.pos; omega
  subst r
  obtain ⟨i,hi,c,hc,hs⟩ := hχ.slope
  obtain ⟨K,A,hw',ha,hker⟩ :=
    G.kernel_slot (i:=i) (by rw [hi]; exact hχ.poly) hχ.zero hc hs (G.weight_one_additive hχ.poly hχ.zero)
  let H := K.zeroSlot i ha
  have hp : E396WMap true H.w G.w (fun x => A.F (e396_slot_put i x)) :=
    A.poly.comp (e396_slot_put_poly i K.w)
  let T : H.Morphism G := ⟨fun x => A.F (e396_slot_put i x),fun x y => by
    change A.F (e396_slot_put i (e396_slot_del i _)) = _
    rw [e396_slot_put_del (K.slot_zero_mul i ha _ _),A.mul],fun j => ⟨_,hp j⟩⟩
  have hh (j) : H.w j = G.w j.val := congrFun hw' _
  refine ⟨_,inferInstance,H,T,hp,fun x hx => A.int _ (e396_slot_put_int hx),
    ?_,fun l => (hh l).trans_le (hw _),?_,?_⟩
  · intro x y he
    simpa only [e396_slot_del_put] using congrArg (e396_slot_del i) (A.F.injective he)
  · simp only [hh]
    exact G.subset_weight_drop i
  intro g hg Q hQ hv hz
  have h0 (t : ℝ) : χ (g t) = 0 := by
    have hc : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQ
    have he := hv 0
    rw [hc,eval_C,hz rfl] at he
    rw [← hv,hc,eval_C,he]
  refine ⟨fun t => e396_slot_del i (A.F.symm (g t)),?_,fun t => ?_⟩
  · have hf : E396WMap false G.w K.w A.F.symm := by rw [hw']; exact A.inv_poly.real
    exact fun j => hg.map hf j.val
  change _ = A.F (e396_slot_put i _)
  rw [e396_slot_put_del (hker _ (h0 t)),A.F.apply_symm_apply]
end
end

               
section
open Finset Filter Polynomial
noncomputable section

variable {α : Type*} {ι κ μ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {a b : α → ℝ → ι → ℝ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {r d : ℕ}

variable [DecidableEq ι] {i : ι} {χ : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.seq_monomial (hi : G.w i = r) (u v : ℝ) :
    G.Seq (fun t => Pi.single i (u*t^r+v)) := by
  intro l
  by_cases h : l=i
  · subst l
    exact ⟨C u * X ^ r + C v,by
      rw [hi]
      exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by simp)) (by simp)),fun t => by simp⟩
  exact ⟨0,by simp,fun _ => by simp [h]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.smooth_slot (hi : G.w i = r) {u v : α → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ᶠ X in (U : Filter α), |u X| *(N X : ℝ)^r ≤ A)
    (hv : ∀ᶠ X in (U : Filter α), |v X| ≤ 1) :
    G.Smooth U N (fun X t => Pi.single i (u X*t^r+v X)) := by
  refine ⟨fun X => seq_monomial hi _ _,?_⟩
  intro l R hR
  refine ⟨A*R^r+1,by positivity,?_⟩
  filter_upwards [hu,hv] with Y hu hv t ht
  try dsimp only
  by_cases hl : l=i
  · subst l
    rw [Pi.single_eq_same]
    refine (abs_add_le _ _).trans (add_le_add ?_ hv)
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |u Y| *(R*N Y)^r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ht _) (abs_nonneg _)
      _ = |u Y| *(N Y:ℝ)^r * R^r := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [Pi.single_eq_of_ne hl,abs_zero]
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rational_slot (hi : G.w i = r) (u : ℚ) (z v : α → ℤ) :
    G.Rational U (fun X t => Pi.single i ((u:ℝ)*z X*t^r+v X)) := by
  refine ⟨fun X => seq_monomial hi _ _,?_⟩
  intro l
  refine ⟨u.den,u.den_pos,Eventually.of_forall fun Y n => ?_⟩
  try dsimp only
  by_cases hl : l=i
  · subst l
    rw [Pi.single_eq_same]
    refine ⟨u.num * z Y * n^r + u.den*v Y,?_⟩
    push_cast
    have hu : (u.num:ℝ) = (u.den:ℝ)*(u:ℝ) := by
      exact_mod_cast (Rat.den_mul_eq_num u).symm
    rw [hu]
    ring
  rw [Pi.single_eq_of_ne hl]
  exact .zero _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.defect_seq (hχ : G.WTest r χ)
    {f g : ℝ → ι → ℝ} (hf : G.Seq f) (hg : G.Seq g) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ r-1 ∧
      ∀ t, Q.eval t = χ (G.mul (f t) (g t)) - χ (f t) - χ (g t) := by
  let v : Unit → ℕ := fun _ => 1
  have ht : E396APoly v 1 (fun t => t ()) := .var (w:=v) ()
  exact ((E396WPoly.real hχ.defect).comp ((hf.poly ht).pair (hg.poly ht))).diag_polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.kill (hχ : G.WTest r χ)
    {c : ℚ} (hi : G.w i = r) (hs : ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t)
    {g : ℝ → ι → ℝ} (hg : G.Seq g) {P : Polynomial ℝ} (hP : P.natDegree ≤ r)
    (he : ∀ t : ℝ, P.eval t = χ (g t)) {u v y z : ℝ}
    (hu : (c:ℝ)*(u+y) = -P.coeff r) (hv : (c:ℝ)*(v+z) = -χ (g 0)) :
    let a := fun t => Pi.single i (u*t^r+v)
    let b := fun t => Pi.single i (y*t^r+z)
    let l := fun t => G.mul (G.mul (a t) (g t)) (b t)
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ r-1 ∧ (∀ t, Q.eval t = χ (l t)) ∧
      (r = 1 → χ (l 0) = 0) := by
  intro a b l
  have hA (t : ℝ) : χ (a t) = c*(u*t^r+v) := by
    simpa only [zero_add,hχ.zero] using hs 0 (u*t^r+v)
  have hB (t : ℝ) : χ (b t) = c*(y*t^r+z) := by
    simpa only [zero_add,hχ.zero] using hs 0 (y*t^r+z)
  have ha : G.Seq a := seq_monomial hi _ _
  have hb : G.Seq b := seq_monomial hi _ _
  obtain ⟨A,hA',ha'⟩ := hχ.defect_seq ha hg
  obtain ⟨B,hB',hb'⟩ := hχ.defect_seq (ha.group_mul hg) hb
  let Q := P - C (P.coeff r) * X^r
  have hQ : Q.natDegree ≤ r-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [Q,coeff_sub,coeff_C_mul_X_pow]
    by_cases h : n=r
    · simp [h]
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega)),ite_eq_right h,sub_zero]
  refine ⟨Q + C ((c:ℝ)*(v+z)) + A + B,?_,?_,?_⟩
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le hQ (by rw [natDegree_C]; omega))) hA')) hB')
  · intro t
    simp only [Q,l,eval_add,eval_sub,eval_C,eval_mul,eval_pow,eval_X,he,ha',hb',hA,hB]
    linear_combination -(t^r)*hu
  intro hr
  have hpoly : E396RPoly G.w 1 χ := hr ▸ hχ.poly
  have hadd := G.weight_one_additive hpoly hχ.zero
  unfold l
  rw [hadd,hadd,hA,hB,zero_pow hχ.pos.ne']
  linear_combination hv
end
end

               
section
open Finset Filter Polynomial
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N : α → ℕ} {d : ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.factor_smaller (hw : ∀ i, G.w i ≤ d) (hg : ∀ X, G.Seq (g X))
    (hne : ¬ G.Strong U N g) :
    ∃ (κ : Type) (_ : Fintype κ) (H : E396Nil κ) (h : α → ℝ → κ → ℝ),
      (∀ i, H.w i ≤ d) ∧ (∑ i, H.w i) < (∑ i, G.w i) ∧ (∀ X, H.Seq (h X)) ∧ G.Refines H U N g h := by
  classical
  unfold Strong at hne
  simp only [not_forall] at hne
  obtain ⟨r,χ,h⟩ := hne
  obtain ⟨hχ,m,hm,B,hB,hf⟩ := h
  obtain ⟨κ,hκ,H,T,hT,hTi,hJ,hW,hS,hd⟩ := hχ.drop hw
  obtain ⟨i,hi,c,hc,hs⟩ := hχ.slope
  choose P hP he using fun X => (hg X).apply_poly hχ.poly.real
  let z (X : α) : ℤ := ⌊(m:ℝ)*(P X).coeff r + 1/2⌋
  have hz : ∀ᶠ X in (U : Filter α),
      |(m:ℝ)*(P X).coeff r - z X| * (N X : ℝ)^r ≤ B := by
    filter_upwards [Ultrafilter.eventually_not.mpr hf] with X hX
    push Not at hX
    obtain ⟨Q,hQ,a,ha⟩ := hX
    have hQ' : Q = P X := Polynomial.funext fun t => (hQ t).trans (he X t).symm
    rw [hQ'] at ha
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ha
    let x := (m:ℝ)*(P X).coeff r
    have hl : (z X:ℝ) ≤ x+1/2 := Int.floor_le _
    have hu : x+1/2 < (z X:ℝ)+1 := Int.lt_floor_add_one _
    rcases lt_trichotomy a (z X) with h|h|h
    · have h' : (a:ℝ)+1 ≤ z X := by exact_mod_cast h
      exact abs_le.mpr ⟨by linarith [le_abs_self (x-a)],by linarith [le_abs_self (x-a)]⟩
    · rw [h]
    · have h' : (z X:ℝ)+1 ≤ a := by exact_mod_cast h
      exact abs_le.mpr ⟨by linarith [neg_le_abs (x-a)],by linarith [neg_le_abs (x-a)]⟩
  let q := -((m:ℚ)*c)⁻¹
  let u (X : α) := (q:ℝ)*((m:ℝ)*(P X).coeff r - z X)
  let w (X : α) := -χ (g X 0) / c
  let v (X : α) := w X - ⌊w X⌋
  let L (X : α) (t : ℝ) : ι → ℝ := Pi.single i (u X*t^r+v X)
  let R (X : α) (t : ℝ) : ι → ℝ := Pi.single i ((q:ℝ)*z X*t^r+⌊w X⌋)
  have hl : G.Smooth U N L := by
    refine smooth_slot hi (A:=|(q:ℝ)| * B) (by positivity) ?_ ?_
    · filter_upwards [hz] with X hX
      dsimp only [u]
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    · exact Eventually.of_forall fun X => by
        dsimp only [v]
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (w X)]
  have hr : G.Rational U R := rational_slot hi q z (fun X => ⌊w X⌋)
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hx (X) : ∃ h : ℝ → κ → ℝ, H.Seq h ∧ ∀ t,
      G.mul (G.mul (L X t) (g X t)) (R X t) = T.F (h t) := by
    have hu : (c:ℝ)*(u X+(q:ℝ)*z X) = -(P X).coeff r := by
      unfold u q
      push_cast
      field_simp
      ring
    have hv : (c:ℝ)*(v X+⌊w X⌋) = -χ (g X 0) := by
      unfold v
      rw [sub_add_cancel]
      unfold w
      field_simp
    obtain ⟨Q,hQ,hq,hq'⟩ := hχ.kill hi hs (hg X) (hP X) (he X) hu hv
    exact hd _ (((hl.1 X).group_mul (hg X)).group_mul (hr.1 X)) Q hQ hq hq'
  choose h hh he' using hx
  refine ⟨κ,hκ,H,h,hW,hS,hh,T,_,_,hT,hTi,hJ,hl.inv,hr.inv,Eventually.of_forall fun X t => ?_⟩
  rw [← he',← G.assoc,← G.assoc,G.inv_mul,G.zero_mul,G.mul_inv_right]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.prepare_strong (hw : ∀ i, G.w i ≤ d) (hg : ∀ X, G.Seq (g X)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (H : E396Nil κ) (h : α → ℝ → κ → ℝ),
      (∀ i, H.w i ≤ d) ∧ H.Strong U N h ∧ (∀ X, H.Seq (h X)) ∧ G.Refines H U N g h := by
  classical
  generalize he : (∑ i, G.w i) = k
  induction k using Nat.strong_induction_on generalizing ι with
  | ind k ih =>
    by_cases h : G.Strong U N g
    · exact ⟨ι,inferInstance,inferInstance,G,g,hw,h,hg,.refl⟩
    obtain ⟨κ,hκ,H,y,hW,hS,hy,hf⟩ := E396Nil.factor_smaller hw hg h
    obtain ⟨μ,hμ,hδ,A,z,hw',hs,hz,hf'⟩ := ih _ (hS.trans_eq he) hW hy rfl
    exact ⟨μ,hμ,hδ,A,z,hw',hs,hz,hf.trans hf'⟩
end
end

                   
section
open Filter

                                                                           
                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_coprime_dilate {u v : ℕ} {a b : ℤ} {x B W : ℝ}
    (hu : 0 < u) (hc : u.Coprime v) (hw : 0 ≤ W) (hl : 2*B*u*v < W)
    (ha : |x*u - a| * W ≤ B*u) (hb : |x*v - b| * W ≤ B*v) :
    ∃ z : ℤ, |x-z| * W ≤ B := by
  have he : |(b:ℝ)*u - a*v| < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hw
    rw [one_mul]
    calc
      _ = |(x*u-a)*v - (x*v-b)*u| * W := by
        rw [show (x*u-a)*v - (x*v-b)*u = (b:ℝ)*u - a*v by ring]
      _ ≤ (|(x*u-a)*v| + |(x*v-b)*u|) * W :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) hw
      _ = |x*u-a| * W * v + |x*v-b| * W * u := by
        rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
        ring
      _ ≤ B*u*v + B*v*u := by gcongr
      _ = 2*B*u*v := by ring
      _ < W := hl
  have hz : b*(u:ℤ) = a*v := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast he))
  have hd : (u:ℤ) ∣ a*v := hz ▸ dvd_mul_left _ _
  obtain ⟨z,hz'⟩ := hc.isCoprime.dvd_of_dvd_mul_right hd
  refine ⟨z,le_of_mul_le_mul_right ?_ (show 0 < (u:ℝ) by positivity)⟩
  rw [hz',Int.cast_mul,Int.cast_natCast, mul_comm (u:ℝ), ← sub_mul,abs_mul,Nat.abs_cast] at ha
  exact (le_of_eq (mul_right_comm _ _ _)).trans ha



                                                                  
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_unique_dilate {r k N : ℕ} {x B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hk : 2*B < (2:ℝ)^k) (hf : ∀ z : ℤ, B < |x-z| * (N:ℝ)^r) :
    ∃ e : ℕ, ∀ p : ℕ, p.Prime → p^(k+2*r) ≤ N → p ≠ e →
      ∀ a : ℤ, B*(p:ℝ)^r < |x*(p:ℝ)^r - a| * (N:ℝ)^r := by
  let bad (p : ℕ) := p.Prime ∧ p^(k+2*r) ≤ N ∧
    ∃ a : ℤ, |x*(p:ℝ)^r - a| * (N:ℝ)^r ≤ B*(p:ℝ)^r
  have hsmall (p : ℕ) (hp : p.Prime) (hs : p^(k+2*r) ≤ N) :
      2*B*(p:ℝ)^r*(p:ℝ)^r < (N:ℝ)^r := by
    have hu : 2*B < (p:ℝ)^k := hk.trans_le
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _)
    have hpos : 0 < p := hp.pos
    calc
      _ < (p:ℝ)^k * (p:ℝ)^r * (p:ℝ)^r := by gcongr
      _ = (p:ℝ)^(k+2*r) := by rw [← pow_add,← pow_add,two_mul,add_assoc]
      _ ≤ (N:ℝ)^r := by exact_mod_cast hs.trans (Nat.le_self_pow hr.ne' _)
  by_cases he : ∃ e, bad e
  · obtain ⟨e,he,hse,b,hb⟩ := he
    refine ⟨e,?_⟩
    intro p hp hsp hne a
    by_contra! ha
    have hl : 2*B*(p:ℝ)^r*(e:ℝ)^r < (N:ℝ)^r := by
      rcases le_total p e with h|h
      · exact lt_of_le_of_lt (by gcongr) (hsmall e he hse)
      exact lt_of_le_of_lt (by gcongr) (hsmall p hp hsp)
    obtain ⟨z,hz⟩ := e396_prime_coprime_dilate (x:=x) (B:=B) (W:=(N:ℝ)^r)
      (a:=a) (b:=b) (pow_pos hp.pos r) (((Nat.coprime_primes hp he).mpr hne).pow r r)
      (by positivity) (by simpa only [Nat.cast_pow] using hl)
      (by simpa only [Nat.cast_pow] using ha) (by simpa only [Nat.cast_pow] using hb)
    exact (hf z).not_ge hz
  refine ⟨0,?_⟩
  intro p hp hsp _ a
  exact lt_of_not_ge (fun ha => he ⟨p,hp,hsp,a,ha⟩)




                                                                         
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_dilate {α β : Type*} {U : Filter α} {V : Filter β}
    {π : β → α} {p M : β → ℕ} {N : α → ℕ} {x : α → ℝ} {r : ℕ} {L C : ℝ}
    (hr : 0 < r) (hπ : Tendsto π V U) (hp : ∀ᶠ Y in V, (p Y).Prime)
    (hs : ∀ k : ℕ, ∀ᶠ Y in V, p Y ^ k ≤ N (π Y))
    (ha : ∀ f : α → ℕ, ∀ᶠ Y in V, p Y ≠ f (π Y))
    (hL : 0 ≤ L) (hM : ∀ᶠ Y in V, (N (π Y) : ℝ) ≤ L * p Y * M Y) (hC : 0 ≤ C)
    (hf : ∀ᶠ X in U, ∀ z : ℤ, C * L^r < |x X-z| * (N X:ℝ)^r) :
    ∀ᶠ Y in V, ∀ a : ℤ, C < |x (π Y)*(p Y:ℝ)^r-a| * (M Y:ℝ)^r := by
  let B := C * L^r
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near (x:=2*B+1) (by linarith) (by norm_num : (1:ℝ)<2)
  have hk : 2*B < (2:ℝ)^(j+1) := by linarith
  choose! e he using fun X (hX : ∀ z : ℤ, B < |x X-z| * (N X:ℝ)^r) =>
    e396_prime_unique_dilate hr hB hk hX
  filter_upwards [hπ.eventually hf,hp,hs (j+1+2*r),ha e,hM] with Y hX hpY hsY haY hMY
  intro a
  by_contra! h
  have hb := he (π Y) hX (p Y) hpY hsY haY a
  apply hb.not_ge
  calc
    _ ≤ |x (π Y)*(p Y:ℝ)^r-a| * (L * p Y * M Y)^r := by gcongr
    _ = (|x (π Y)*(p Y:ℝ)^r-a| * (M Y:ℝ)^r)*L^r*(p Y:ℝ)^r := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ C*L^r*(p Y:ℝ)^r := by gcongr
end

                    
section
open Filter Polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_strong_affine_coeff {r : ℕ} {a b : ℝ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ r) (hb : b ≠ 0)
    (he : ∀ t, Q.eval t = P.eval (a+b*t)) : Q.coeff r = P.coeff r * b^r := by
  have hh : Q = (P.taylor a).comp (C b * X) := by
    apply Polynomial.funext
    intro t
    rw [eval_comp,eval_mul,eval_C,eval_X,taylor_eval,he,add_comm]
  have hdeg : (P.taylor a).natDegree ≤ r := by rwa [natDegree_taylor]
  rw [hh,(e396_test_coeff _ _ hdeg _ hb).2]
  rcases hP.eq_or_lt with h|h
  · rw [← h,coeff_taylor_natDegree,leadingCoeff]
  rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt
    (by simpa only [natDegree_taylor] using h : (P.taylor a).natDegree < r)]

                                                                      
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.prime_reparam {α β : Type*} {ι : Type} [DecidableEq ι]
    {G : E396Nil ι} {U : Ultrafilter α} {V : Ultrafilter β} {π : β → α}
    {p M : β → ℕ} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {L : ℝ}
    (hf : G.Strong U N g) (hg : ∀ᶠ X in (U : Filter α), G.Seq (g X))
    (hπ : Tendsto π (V : Filter β) (U : Filter α))
    (hp : ∀ᶠ Y in (V : Filter β), (p Y).Prime)
    (hs : ∀ k : ℕ, ∀ᶠ Y in (V : Filter β), p Y ^ k ≤ N (π Y))
    (ha : ∀ f : α → ℕ, ∀ᶠ Y in (V : Filter β), p Y ≠ f (π Y))
    (hL : 0 ≤ L) (hM : ∀ᶠ Y in (V : Filter β), (N (π Y) : ℝ) ≤ L * p Y * M Y)
    (a : β → ℝ) :
    G.Strong V M (fun Y t => g (π Y) (a Y + (p Y : ℝ)*t)) := by
  intro r χ hχ m hm C hC
  choose! P hP he using fun X (hX : G.Seq (g X)) => hX.apply_poly hχ.poly.real
  have he' : ∀ᶠ X in (U : Filter α), ∀ z : ℤ,
      C*L^r < |(m:ℝ)*(P X).coeff r-z| * (N X:ℝ)^r := by
    filter_upwards [hf r χ hχ m hm (C*L^r) (by positivity),hg] with X hfX hgX
    exact hfX (P X) (he X hgX)
  have hh := e396_prime_dilate (x:=fun X => (m:ℝ)*(P X).coeff r) hχ.pos
    hπ hp hs ha hL hM hC he'
  filter_upwards [hπ.eventually hg,hh,hp] with Y hgY hY hpY
  intro Q hQ z
  have hc := e396_strong_affine_coeff (a:=a Y) (b:=(p Y:ℝ))
    (hP (π Y) hgY) (by exact_mod_cast hpY.ne_zero)
    (Q:=Q) (fun t => (hQ t).trans (he (π Y) hgY _).symm)
  rw [hc,← mul_assoc]
  exact hY z
end

               
section
noncomputable section

variable {ι κ μ : Type} {A : E396Nil ι} {G : E396Nil κ}
    {w : ι → ℕ} {v : κ → ℕ} {d : ℕ} {rat : Bool}

                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396UMap (rat : Bool) (w : ι → ℕ) (p : (ι → ℝ) → κ → ℝ) :=
  ∀ i, ∃ d, E396WPoly rat w d (fun x => p x i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.comp_any {f : (κ → ℝ) → ℝ} {p : (ι → ℝ) → κ → ℝ}
    (hf : E396WPoly rat v d f) (hp : E396UMap rat w p) :
    ∃ r, E396WPoly rat w r (fun x => f (p x)) := by
  induction hf with
  | const a ha => exact ⟨0,.const a ha⟩
  | var i => exact hp i
  | add _ _ h₁ h₂ =>
    obtain ⟨r,hr⟩ := h₁
    obtain ⟨s,hs⟩ := h₂
    exact ⟨max r s,(hr.mono (le_max_left _ _)).add (hs.mono (le_max_right _ _))⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨r,hr⟩ := h₁
    obtain ⟨s,hs⟩ := h₂
    exact ⟨_,hr.mul hs⟩
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.any {p : (ι → ℝ) → κ → ℝ}
    (hp : E396WMap rat w v p) : E396UMap rat w p := fun i => ⟨_,hp i⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UMap.comp {p : (ι → ℝ) → κ → ℝ} {q : (κ → ℝ) → μ → ℝ}
    (hq : E396UMap rat v q) (hp : E396UMap rat w p) :
    E396UMap rat w (fun x => q (p x)) :=
  fun i => (hq i).choose_spec.comp_any hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UMap.pair {p : (ι → ℝ) → κ → ℝ} {q : (ι → ℝ) → μ → ℝ}
    (hp : E396UMap rat w p) (hq : E396UMap rat w q) :
    E396UMap rat w (fun x => Sum.elim (p x) (q x)) := by
  rintro (i|i)
  · exact hp i
  · exact hq i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UMap.ratPoint {p : (ι → ℝ) → κ → ℝ}
    (hp : E396UMap true w p) {x : ι → ℝ} (hx : e396_ratPoint x) :
    e396_ratPoint (p x) := fun i => (hp i).choose_spec.rat_value hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mprod_any (G : E396Nil κ) {p q : (ι → ℝ) → κ → ℝ}
    (hp : E396UMap true w p) (hq : E396UMap true w q) :
    E396UMap true w (fun x => G.mul (p x) (q x)) :=
  G.mul_poly.any.comp (hp.pair hq)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_any (G : E396Nil κ) {t : (ι → ℝ) → ℝ} {z : κ → ℝ}
    (hz : e396_ratPoint z) (ht : E396RPoly w d t) :
    E396UMap true w (fun x => G.epow z (t x)) := by
  have he := G.epow_poly (rat:=true) (c:=z) (fun _ => hz) (r:=1)
    (fun j hj => False.elim (Nat.not_lt.mpr (G.pos j) hj))
    (E396WPoly.var (w:=fun _ : Unit => 1) ())
  exact he.any.comp (p:=fun x _ => t x) (w:=w) (fun _ => ⟨_,ht⟩)

variable (a : A.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.any : E396UMap true A.w a.F := a.poly

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.ratPoint {x : ι → ℝ} (hx : e396_ratPoint x) :
    e396_ratPoint (a.F x) := a.any.ratPoint hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.epow_int (x : ι → ℝ) (z : ℤ) :
    a.F (A.epow x z) = G.epow (a.F x) z := by
  induction z using Int.induction_on with
  | zero => rw [Int.cast_zero,A.epow_zero,G.epow_zero,a.zero]
  | succ n ih => rw [A.epow_succ,G.epow_succ,a.mul,ih]
  | pred n ih =>
    have h := A.epow_succ x (-↑n-1)
    have h' := G.epow_succ (a.F x) (-↑n-1)
    rw [sub_add_cancel] at h h'
    rw [h,h',a.mul] at ih
    simpa only [G.mul_inv_right] using congrArg (fun y => G.mul y (G.inv (a.F x))) ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.epow (x : ι → ℝ) (t : ℝ) :
    a.F (A.epow x t) = G.epow (a.F x) t := by
  let v : Unit → ℕ := fun _ => 1
  have he := A.epow_poly (rat:=false) (c:=x) (by simp) (r:=1)
    (fun j hj => False.elim (Nat.not_lt.mpr (A.pos j) hj))
    (E396WPoly.var (w:=v) ())
  have he' := G.epow_poly (rat:=false) (c:=a.F x) (by simp) (r:=1)
    (fun j hj => False.elim (Nat.not_lt.mpr (G.pos j) hj))
    (E396WPoly.var (w:=v) ())
  funext i
  obtain ⟨d,hd⟩ := a.poly i
  have h := (hd.real.comp he).mono (le_max_left d (G.w i))
  have h' := (he' i).mono (le_max_right d (G.w i))
  exact congrFun (h.int_ext h' (fun y hy => by
    obtain ⟨z,hz⟩ := hy ()
    dsimp only
    rw [← hz,a.epow_int])) (fun _ => t)
end
end

                  
section
noncomputable section

open Finset

variable {ι κ : Type} {A : E396Nil ι} {G : E396Nil κ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mul_top_change (G : E396Nil κ) (i : κ)
    {x y u v : κ → ℝ} (hx : ∀ j, G.w j < G.w i → x j = u j)
    (hy : ∀ j, G.w j < G.w i → y j = v j) :
    G.mul x y i = G.mul u v i + (x i - u i) + (y i - v i) := by
  let z := Sum.elim u v
  let w := Sum.elim (x-u) (y-v)
  have he := (G.mul_poly i).top_add (by rintro (j|j) <;> exact G.pos j)
    z w (by
      rintro (j|j) hj
      · exact sub_eq_zero.mpr (hx j hj)
      · exact sub_eq_zero.mpr (hy j hj))
  change G.mul (u+(x-u)) (v+(y-v)) i =
    G.mul u v i + (G.mul (x-u) (y-v) i - G.mul 0 0 i) at he
  rw [add_comm u,sub_add_cancel,add_comm v,sub_add_cancel,G.zero_mul,G.triangular (x-u) (y-v) i
    (fun j hj => sub_eq_zero.mpr (hy j hj)),Pi.zero_apply,sub_zero,← add_assoc] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inv_mul_top (G : E396Nil κ) (i : κ)
    {x y : κ → ℝ} (h : ∀ j, G.w j < G.w i → y j = x j) :
    G.mul (G.inv x) y i = y i - x i := by
  rw [G.mul_top_change i (u:=G.inv x) (fun _ _ => rfl) h,
    G.inv_mul,Pi.zero_apply,sub_self,add_zero,zero_add]

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Morphism.Partial (a : A.Morphism G) (S : Finset κ)
    (R : (κ → ℝ) → ι → ℝ) : Prop where
  ord : ∀ j ∉ S, ∀ k ∈ S, G.w j ≤ G.w k
  poly : E396UMap true G.w R
  pres : ∀ y, ∀ j ∉ S, a.F (R y) j = y j
  vanish : ∀ y, (∀ j ∉ S, y j = 0) → R y = 0

variable {a : A.Morphism G} {S : Finset κ} {R : (κ → ℝ) → ι → ℝ} {i : κ}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Partial.previous (h : a.Partial S R)
    {j k : κ} (hj : G.w j < G.w k) (hk : k ∉ S) : j ∉ S :=
  fun hj' => hj.not_ge (h.ord k hk j hj')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Partial.difference (h : a.Partial S R)
    {x y : ι → ℝ} (he : ∀ j ∉ S, a.F x j = a.F y j) :
    ∀ j ∉ S, a.F (A.mul (A.inv x) y) j = 0 := by
  intro j hj
  rw [a.mul,a.inv,G.inv_mul_top _ (fun k hk => (he k (h.previous hk hj)).symm),
    he j hj,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Partial.rational (h : a.Partial S R)
    (hx : ∃ x, (∀ j ∉ S, a.F x j = 0) ∧ a.F x i ≠ 0) :
    ∃ x, e396_ratPoint x ∧ (∀ j ∉ S, a.F x j = 0) ∧ a.F x i ≠ 0 := by
  let Q : (ι → ℝ) → ι → ℝ := fun x => A.mul (A.inv (R (a.F x))) x
  have hp : E396UMap true A.w Q :=
    A.mprod_any (A.inv_poly.any.comp (h.poly.comp a.any)) (E396WMap.id (w:=A.w)).any
  have hq (x : ι → ℝ) : ∀ j ∉ S, a.F (Q x) j = 0 := h.difference (h.pres (a.F x))
  obtain ⟨x,hx,hne⟩ := hx
  obtain ⟨d,hd⟩ := a.any.comp hp i
  by_contra! hnone
  have hz := congrFun (hd.int_ext .zero (fun z hz => hnone _ (hp.ratPoint hz.toRat) (hq z))) x
  have h0 := h.vanish _ hx
  dsimp only [Q] at hz
  rw [h0,show A.inv 0 = 0 by simpa [A.mul_zero] using A.inv_mul 0,A.zero_mul] at hz
  exact hne hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Partial.obstruction [DecidableEq κ] (h : a.Partial S R)
    (hi : i ∈ S) (hle : ∀ j ∈ S, G.w i ≤ G.w j)
    (hn : ∀ x, (∀ j ∉ S, a.F x j = 0) → a.F x i = 0) :
    ∃ χ, G.Horiz χ ∧ (∃ x, χ x ≠ 0) ∧ ∀ x, χ (a.F x) = 0 := by
  let χ := fun y : κ → ℝ => y i - a.F (R y) i
  have hh (j : κ) (hj : G.w j < G.w i) : j ∉ S :=
    fun hj' => hj.not_ge (hle j hj')
  have hp (x y : ι → ℝ) (he : ∀ j ∉ S, a.F x j = a.F y j) :
      a.F y i = a.F x i := by
    have e := hn _ (h.difference he)
    rw [a.mul,a.inv,G.inv_mul_top _ (fun j hj => (he j (hh j hj)).symm)] at e
    exact sub_eq_zero.mp e
  have hu (x : ι → ℝ) : χ (a.F x) = 0 :=
    sub_eq_zero.mpr (hp _ x (h.pres (a.F x)))
  refine ⟨χ,⟨?_,?_⟩,⟨Pi.single i 1,?_⟩,hu⟩
  · obtain ⟨d,hd⟩ := a.any.comp h.poly i
    exact ⟨max (G.w i) d,((E396WPoly.var (w:=G.w) i).mono (le_max_left _ _)).sub
      (hd.mono (le_max_right _ _))⟩
  · intro y z
    have he : a.F (R (G.mul y z)) i = a.F (A.mul (R y) (R z)) i := by
      apply hp
      intro j hj
      rw [a.mul,h.pres _ j hj,G.mul_top_change j (u:=y) (v:=z)
        (fun k hk => h.pres _ k (h.previous hk hj)) (fun k hk => h.pres _ k (h.previous hk hj)),
        h.pres _ j hj,h.pres _ j hj,sub_self,sub_self,add_zero,add_zero]
    unfold χ
    rw [he,a.mul,G.mul_top_change i (u:=y) (v:=z) (x:=a.F (R y)) (y:=a.F (R z))
      (fun j hj => h.pres _ j (hh j hj)) (fun j hj => h.pres _ j (hh j hj))]
    ring
  · have hz := h.vanish (Pi.single i 1)
      (fun j hj => Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj hi) _)
    simp [χ,hz,a.zero]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Partial.extend [DecidableEq κ] (h : a.Partial S R)
    (hi : i ∈ S) (hle : ∀ j ∈ S, G.w i ≤ G.w j)
    (hx : ∃ x, (∀ j ∉ S, a.F x j = 0) ∧ a.F x i ≠ 0) :
    ∃ R', a.Partial (S.erase i) R' := by
  obtain ⟨x,hx,hz,hne⟩ := h.rational hx
  obtain ⟨q,hq⟩ := a.ratPoint hx i
  let t (y : κ → ℝ) := (y i - a.F (R y) i) * ((q⁻¹:ℚ):ℝ)
  let R' (y : κ → ℝ) := A.mul (R y) (A.epow x (t y))
  have hl (j : κ) (hj : G.w j < G.w i) : a.F x j = 0 :=
    hz j (fun hj' => hj.not_ge (hle j hj'))
  have he (y : κ → ℝ) (j : κ) (hj : G.w j ≤ G.w i) :
      a.F (R' y) j = a.F (R y) j + t y * a.F x j := by
    unfold R'
    rw [a.mul,a.epow,G.triangular _ _ j (fun k hk => by
      have hk' := hk.trans_le hj
      rw [G.epow_low_real hl _ k hk'.le,hl _ hk',MulZeroClass.mul_zero]),
      G.epow_low_real hl _ j hj]
  refine ⟨R',⟨?_,?_,?_,?_⟩⟩
  · intro j hj k hk
    by_cases hji : j = i
    · exact hji ▸ hle _ (mem_erase.mp hk).2
    exact h.ord j (fun hj' => hj (mem_erase.mpr ⟨hji,hj'⟩)) k (mem_erase.mp hk).2
  · obtain ⟨d,hd⟩ := a.any.comp h.poly i
    have ht : E396RPoly G.w (max (G.w i) d) t :=
      (((E396WPoly.var (w:=G.w) i).mono (le_max_left _ _)).sub
        (hd.mono (le_max_right _ _))).mul (.ratCast (d:=0) _)
    exact A.mprod_any h.poly (A.epow_any hx ht)
  · intro y j hj
    by_cases hji : j = i
    · rw [hji,he _ _ le_rfl]
      unfold t
      rw [Rat.cast_inv,hq]
      field_simp
      ring
    have hj' : j ∉ S := fun k => hj (mem_erase.mpr ⟨hji,k⟩)
    rw [he _ _ (h.ord j hj' i hi),hz j hj',MulZeroClass.mul_zero,add_zero,h.pres _ j hj']
  · intro y hy
    have hR := h.vanish y (fun j hj => hy j (fun k => hj (mem_erase.mp k).2))
    unfold R' t
    rw [hR,hy i (notMem_erase i S),a.zero,Pi.zero_apply,sub_zero,MulZeroClass.zero_mul,A.epow_zero,A.mul_zero]
end
end

                  
section
noncomputable section

open Finset Function

variable {ι κ : Type} {A : E396Nil ι} {G : E396Nil κ} (a : A.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.dichotomy [Finite κ] :
    (∃ χ, G.Horiz χ ∧ (∃ x, χ x ≠ 0) ∧ ∀ x, χ (a.F x) = 0) ∨
    (∃ R, (∀ i, ∃ d, E396RPoly G.w d (fun y => R y i)) ∧ RightInverse R a.F) := by
  classical
  by_cases h : ∃ χ, G.Horiz χ ∧ (∃ x, χ x ≠ 0) ∧ ∀ x, χ (a.F x) = 0
  · exact .inl h
  right
  let := Fintype.ofFinite κ
  suffices hh : ∀ S : Finset κ, ∀ R, a.Partial S R →
      ∃ R', (∀ i, ∃ d, E396RPoly G.w d (fun y => R' y i)) ∧ RightInverse R' a.F by
    exact hh univ (fun _ => 0)
      ⟨by simp,fun _ => ⟨_,.zero (d:=0)⟩,by simp,fun y _ => rfl⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro R hR
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hle⟩ := S.exists_min_image G.w hn
      have hx : ∃ x, (∀ j ∉ S, a.F x j = 0) ∧ a.F x i ≠ 0 := by
        by_contra! hnone
        exact h (hR.obstruction hi hle hnone)
      obtain ⟨R',hR'⟩ := hR.extend hi hle hx
      exact ih (S.erase i) (erase_ssubset hi) R' hR'
    exact ⟨R,hR.poly,fun y => funext fun i => hR.pres y i (fun hi => hn ⟨i,hi⟩)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.obstruction [Finite κ] (h : ¬ Surjective a.F) :
    ∃ χ, G.Horiz χ ∧ (∃ x, χ x ≠ 0) ∧ ∀ x, χ (a.F x) = 0 :=
  a.dichotomy.resolve_right (by rintro ⟨R,_,hR⟩; exact h hR.surjective)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.rightInverse [Finite κ] (h : Surjective a.F) :
    ∃ R, (∀ i, ∃ d, E396RPoly G.w d (fun y => R y i)) ∧ RightInverse R a.F := by
  refine a.dichotomy.resolve_left ?_
  rintro ⟨χ,_,⟨y,hne⟩,hz⟩
  obtain ⟨x,rfl⟩ := h y
  exact hne (hz x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.inverse [Finite κ] (h : Bijective a.F) :
    ∃ b : G.Morphism A, RightInverse b.F a.F ∧ LeftInverse b.F a.F := by
  obtain ⟨R,hp,hR⟩ := a.rightInverse h.2
  have hh (x y) : R (G.mul x y) = A.mul (R x) (R y) := by
    apply h.1
    rw [hR _,a.mul,hR _,hR _]
  exact ⟨⟨R,hh,hp⟩,hR,fun x => h.1 (hR _)⟩
end
end

               
section
noncomputable section

open Finset Function

variable {ι κ : Type} {A : E396Nil ι} {G : E396Nil κ} (a : A.Morphism G)

                                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.filtered_rightInverse [Finite κ] [DecidableEq κ] (hf : a.Filtered)
    (h : ∀ i, ∃ x, e396_ratPoint x ∧ (∀ j, A.w j < G.w i → x j = 0) ∧
      (∀ j, G.w j ≤ G.w i → a.F x j = (Pi.single i (1:ℝ) : κ → ℝ) j)) :
    ∃ R, E396WMap true G.w A.w R ∧ RightInverse R a.F := by
  let := Fintype.ofFinite κ
  suffices hh : ∀ S : Finset κ, (∀ j ∉ S, ∀ k ∈ S, G.w j ≤ G.w k) →
      ∀ R, E396WMap true G.w A.w R → (∀ y, ∀ j ∉ S, a.F (R y) j = y j) →
      ∃ R', E396WMap true G.w A.w R' ∧ RightInverse R' a.F by
    exact hh univ (by simp) _ .zero (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS R hp hr
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hle⟩ := S.exists_min_image G.w hn
      obtain ⟨x,hx,hl,he⟩ := h i
      let t (y : κ → ℝ) := y i - a.F (R y) i
      let R' (y : κ → ℝ) := A.mul (R y) (A.epow x (t y))
      have ht : E396RPoly G.w (G.w i) t := (E396WPoly.var i).sub ((hf i).comp hp)
      have hp' : E396WMap true G.w A.w R' :=
        A.mprod hp (A.epow_poly (fun _ => hx) hl ht)
      have hz (j : κ) (hj : G.w j < G.w i) : a.F x j = 0 :=
        (he j hj.le).trans (G.single_low i 1 j hj)
      refine ih (S.erase i) (erase_ssubset hi) ?_ R' hp' ?_
      · intro j hj k hk
        by_cases hji : j = i
        · exact hji ▸ hle _ (mem_erase.mp hk).2
        exact hS j (fun hj' => hj (mem_erase.mpr ⟨hji,hj'⟩)) k (mem_erase.mp hk).2
      · intro y j hj
        have hj' : j ≠ i → j ∉ S := fun hji k => hj (mem_erase.mpr ⟨hji,k⟩)
        have hw : G.w j ≤ G.w i := by
          by_cases hji : j = i
          · rw [hji]
          exact hS j (hj' hji) i hi
        unfold R'
        rw [a.mul,a.epow,G.triangular _ _ j (fun k hk => by
          have hk' := hk.trans_le hw
          rw [G.epow_low_real hz _ k hk'.le,hz _ hk',MulZeroClass.mul_zero]),
          G.epow_low_real hz _ j hw,he j hw]
        by_cases hji : j = i
        · simp [t,hji]
        simp [hji,hr y j (hj' hji)]
    exact ⟨R,hp,fun y => funext fun i => hr y i (fun hi => hn ⟨i,hi⟩)⟩
end
end

                  
section
noncomputable section

open Function

variable {ι κ μ : Type} {A : E396Nil ι} {G : E396Nil κ} {w : ι → ℕ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.linearization {f : (ι → ℝ) → ℝ} (hf : E396RPoly w d f) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ v, e396_ratPoint v → ∃ q : ℚ, (q:ℝ) = L v) ∧
      ∀ p : ℝ → ι → ℝ, p 0 = 0 → ∀ v, (∀ i, HasDerivAt (fun t => p t i) (v i) 0) →
        HasDerivAt (fun t => f (p t)) (L v) 0 := by
  induction hf with
  | const a _ =>
    exact ⟨0,fun _ _ => ⟨0,by simp⟩,fun p _ v _ => hasDerivAt_const _ a⟩
  | var i =>
    exact ⟨LinearMap.proj i,fun v hv => hv i,fun _ _ _ hv => hv i⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨L,hL,hL'⟩ := h₁
    obtain ⟨M,hM,hM'⟩ := h₂
    refine ⟨L + M,?_,fun p hp v hv => (hL' p hp v hv).add (hM' p hp v hv)⟩
    intro v hv
    obtain ⟨a,ha⟩ := hL _ hv
    obtain ⟨b,hb⟩ := hM _ hv
    exact ⟨a+b,by rw [Rat.cast_add,ha,hb,LinearMap.add_apply]⟩
  | @mul d e f g hf hg h₁ h₂ =>
    obtain ⟨L,hL,hL'⟩ := h₁
    obtain ⟨M,hM,hM'⟩ := h₂
    refine ⟨g 0 • L + f 0 • M,?_,?_⟩
    · intro v hv
      obtain ⟨a,ha⟩ := hL _ hv
      obtain ⟨b,hb⟩ := hM _ hv
      obtain ⟨c,hc⟩ := hf.rat_value e396_intPoint_zero.toRat
      obtain ⟨d,hd⟩ := hg.rat_value e396_intPoint_zero.toRat
      exact ⟨d*a+c*b,by
        rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,ha,hb,hc,hd,LinearMap.add_apply,
          LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]⟩
    · intro p hp v hv
      simpa only [hp,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm (L v)] using!
        (hL' p hp v hv).mul (hM' p hp v hv)
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Tangent (p : (ι → ℝ) → κ → ℝ) (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : Prop where
  ratPoint : ∀ {v}, e396_ratPoint v → e396_ratPoint (L v)
  curve : ∀ c : ℝ → ι → ℝ, c 0 = 0 → ∀ v, (∀ i, HasDerivAt (fun t => c t i) (v i) 0) →
    ∀ j, HasDerivAt (fun t => p (c t) j) (L v j) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UMap.linearization {p : (ι → ℝ) → κ → ℝ} (hp : E396UMap true w p) :
    ∃ L, E396Tangent p L := by
  choose L hL hL' using fun i => (hp i).choose_spec.linearization
  exact ⟨LinearMap.pi L,fun {_} hv i => hL i _ hv,fun c hc v hv i => hL' i c hc v hv⟩

variable {p : (ι → ℝ) → κ → ℝ} {q : (κ → ℝ) → μ → ℝ}
   {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} {M : (κ → ℝ) →ₗ[ℝ] (μ → ℝ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.comp (hM : E396Tangent q M) (hL : E396Tangent p L) (hp : p 0 = 0) :
    E396Tangent (fun x => q (p x)) (M.comp L) := by
  refine ⟨fun {_} hv => hM.ratPoint (hL.ratPoint hv),?_⟩
  intro c hc v hv
  exact hM.curve (fun t => p (c t)) (by rw [hc,hp]) _ (hL.curve c hc v hv)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.line (hL : E396Tangent p L) (v : ι → ℝ) (j : κ) :
    HasDerivAt (fun t : ℝ => p (t • v) j) (L v j) 0 := by
  refine hL.curve (fun t => t • v) (by simp) _ ?_ j
  intro i
  simpa only [Pi.smul_apply,smul_eq_mul,one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (v i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.leftInverse {q : (κ → ℝ) → ι → ℝ}
    {M : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)} (hM : E396Tangent q M) (hL : E396Tangent p L)
    (hp : p 0 = 0) (h : LeftInverse q p) : LeftInverse M L := by
  intro v
  funext i
  have hd := (hM.comp hL hp).line v i
  simp only [h _,Pi.smul_apply,smul_eq_mul,LinearMap.comp_apply] at hd
  exact hd.unique (by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i))
end
end

                 
section
noncomputable section

open Function

variable {ι κ : Type} {A : E396Nil ι} {G : E396Nil κ} {w : ι → ℕ} {d r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.high_line {f : (ι → ℝ) → ℝ} (hf : E396RPoly w d f) (hw : ∀ i, 0 < w i)
    {v : ι → ℝ} (h : ∀ j, w j < d → v j = 0) (t : ℝ) :
    f (t • v) = f 0 + t * (f v - f 0) := by
  induction hf with
  | const _ _ => simp
  | var i => simp
  | add _ _ h₁ h₂ =>
    dsimp only
    rw [h₁ h,h₂ h]
    ring
  | @mul d e f g hf hg h₁ h₂ =>
    dsimp only
    rw [h₁ (fun i hi => h i (by omega)),h₂ (fun i hi => h i (by omega))]
    by_cases hd : d = 0
    · have he := hf.agree v 0 (fun i hi => by have := hw i; omega)
      rw [he]; ring
    · have he := hg.agree v 0 (fun i hi => h i (by omega))
      rw [he]; ring
  | mono _ h' ih => exact ih fun i hi => h i (hi.trans_le h')

variable {f : (ι → ℝ) → κ → ℝ} {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.high_eq (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) {v : ι → ℝ} (h : ∀ j, A.w j < r → v j = 0) (i : κ) (hi : G.w i ≤ r) :
    L v i = f v i := by
  have he (t : ℝ) : f (t • v) i = t * f v i := by
    simpa [h0] using (hf i).high_line A.pos (v:=v) (fun j hj => h j (hj.trans_le hi)) t
  have hd := hL.line v i
  simp only [he] at hd
  exact hd.unique (by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (f v i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.high_zero (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) {v : ι → ℝ} (h : ∀ j, A.w j < r → v j = 0) (i : κ) (hi : G.w i < r) :
    L v i = 0 := by
  rw [hL.high_eq hf h0 h i hi.le]
  exact ((hf i).agree v 0 (fun j hj => h j (hj.trans_lt hi))).trans (congrFun h0 i)
end
end

                  
section
noncomputable section

open Finset Function

variable {ι κ : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_levelMap (w : ι → ℕ) (d : ℕ) :
    ({i // d < w i} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : d < w i then x ⟨i,h⟩ else 0
  map_add' x y := by
    funext j
    by_cases h : d < w j <;> simp [h]
  map_smul' c x := by
    funext j
    by_cases h : d < w j <;> simp [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_levelMap_zero (w : ι → ℕ) (d : ℕ) (x : {i // d < w i} → ℝ) (i : ι)
    (hi : w i < d+1) : e396_levelMap w d x i = 0 := by
  have hn : ¬d < w i := by omega
  simp [e396_levelMap,hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_levelMap_apply (w : ι → ℕ) (d : ℕ) (x : {i // d < w i} → ℝ) (i : {i // d < w i}) :
    e396_levelMap w d x i.val = x i := by simp [e396_levelMap,i.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_levelRank [Fintype ι] (w : ι → ℕ) (d : ℕ) : ℕ := Fintype.card {i // d < w i}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_levelRank_sum [Fintype ι] (w : ι → ℕ) {B : ℕ} (hB : ∀ i, w i ≤ B) :
    (∑ d ∈ range B, e396_levelRank w d) = ∑ i, w i := by
  simp only [e396_levelRank,Fintype.card_subtype,Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he : (range B).filter (fun d => d < w i) = range (w i) := by
    ext d
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le (hB i))
  rw [← Finset.card_filter,he,card_range]

variable {A : E396Nil ι} {G : E396Nil κ} {f : (ι → ℝ) → κ → ℝ}
    {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.levelRestrict (A : E396Nil ι) (G : E396Nil κ)
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (d : ℕ) :
    ({i // d < A.w i} → ℝ) →ₗ[ℝ] ({j // d < G.w j} → ℝ) :=
  LinearMap.pi fun j => (LinearMap.proj j.val).comp (L.comp (e396_levelMap A.w d))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.level_eq (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) (d : ℕ) (x : {i // d < A.w i} → ℝ) :
    e396_levelMap G.w d (A.levelRestrict G L d x) = L (e396_levelMap A.w d x) := by
  funext j
  by_cases hj : d < G.w j
  · exact e396_levelMap_apply _ _ _ ⟨j,hj⟩
  have hj' : G.w j < d + 1 := by omega
  rw [e396_levelMap_zero _ _ _ _ hj',hL.high_zero hf h0 (e396_levelMap_zero A.w d x) j hj']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.level_injective (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) (hi : Injective L) (d : ℕ) : Injective (A.levelRestrict G L d) := by
  intro x y he
  have hh := congrArg (e396_levelMap G.w d) he
  rw [hL.level_eq hf h0,hL.level_eq hf h0] at hh
  funext i
  rw [← e396_levelMap_apply _ _ x i,hi hh,e396_levelMap_apply]

variable [Fintype ι] [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.level_le (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) (hi : Injective L) (d : ℕ) :
    e396_levelRank A.w d ≤ e396_levelRank G.w d := by
  simpa only [e396_levelRank,Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (hL.level_injective hf h0 hi d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.weight_le (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) (hi : Injective L) : (∑ i, A.w i) ≤ ∑ j, G.w j := by
  let B := max (univ.sup A.w) (univ.sup G.w)
  have ha (i : ι) : A.w i ≤ B :=
    (le_sup (s:=univ) (f:=A.w) (mem_univ i)).trans (le_max_left _ _)
  have hg (j : κ) : G.w j ≤ B :=
    (le_sup (s:=univ) (f:=G.w) (mem_univ j)).trans (le_max_right _ _)
  rw [← e396_levelRank_sum A.w ha,← e396_levelRank_sum G.w hg]
  exact sum_le_sum fun d _ => hL.level_le hf h0 hi d


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.level_surjective (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) (hi : Injective L) (hw : (∑ i, A.w i) = ∑ j, G.w j) (d : ℕ) :
    Surjective (A.levelRestrict G L d) := by
  let B := max (d+1) (max (univ.sup A.w) (univ.sup G.w))
  have hd : d ∈ range B := mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_left _ _))
  have ha (i : ι) : A.w i ≤ B :=
    (le_sup (s:=univ) (f:=A.w) (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hg (j : κ) : G.w j ≤ B :=
    (le_sup (s:=univ) (f:=G.w) (mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [← e396_levelRank_sum A.w ha,← e396_levelRank_sum G.w hg] at hw
  have he := (sum_eq_sum_iff_of_le (fun n _ => hL.level_le hf h0 hi n)).mp hw d hd
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (hL.level_injective hf h0 hi d)
  simpa only [e396_levelRank,Module.finrank_pi] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.high_reflect (hL : E396Tangent f L) (hf : E396WMap true A.w G.w f)
    (h0 : f 0 = 0) (hi : Injective L) (hw : (∑ i, A.w i) = ∑ j, G.w j)
    {r : ℕ} {v : ι → ℝ} (h : ∀ j, G.w j < r → L v j = 0) (i : ι) (hi' : A.w i < r) :
    v i = 0 := by
  let d := r-1
  have hr : r = d+1 := by unfold d; omega
  let y (j : {j // d < G.w j}) := L v j.val
  have he : e396_levelMap G.w d y = L v := by
    funext j
    by_cases hj : d < G.w j
    · exact e396_levelMap_apply G.w d y ⟨j,hj⟩
    rw [e396_levelMap_zero _ _ _ _ (by omega),h j (by omega)]
  obtain ⟨x,hx⟩ := hL.level_surjective hf h0 hi hw d y
  rw [← hx,hL.level_eq hf h0] at he
  rw [← hi he,e396_levelMap_zero _ _ _ _ (by omega)]
end
end

                  
section
noncomputable section

open Finset Function

variable {ι κ : Type} [Fintype κ] {A : E396Nil ι} {G : E396Nil κ}
    (a : A.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.tangent_bijective (h : Bijective a.F) :
    ∃ L, E396Tangent a.F L ∧ Bijective L := by
  obtain ⟨b,hb,hb'⟩ := a.inverse h
  obtain ⟨L,hL⟩ := a.any.linearization
  obtain ⟨M,hM⟩ := b.any.linearization
  refine ⟨L,hL,(hM.leftInverse hL a.zero hb').injective,fun y => ⟨M y,?_⟩⟩
  exact hL.leftInverse hM b.zero hb y

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.card_eq (h : Bijective a.F) : Fintype.card ι = Fintype.card κ := by
  obtain ⟨L,_,hL⟩ := a.tangent_bijective h
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective L hL).finrank_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.weight_le (hf : a.Filtered) (h : Bijective a.F) :
    (∑ i, A.w i) ≤ ∑ j, G.w j := by
  obtain ⟨L,hL,hi⟩ := a.tangent_bijective h
  exact hL.weight_le hf a.zero hi.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.filtered_inverse (hf : a.Filtered) (h : Bijective a.F)
    (hw : (∑ i, A.w i) = ∑ j, G.w j) :
    ∃ b : G.Morphism A, b.Filtered ∧ RightInverse b.F a.F ∧ LeftInverse b.F a.F := by
  classical
  obtain ⟨b,hb,hb'⟩ := a.inverse h
  obtain ⟨L,hL⟩ := a.any.linearization
  obtain ⟨M,hM⟩ := b.any.linearization
  have hi := (hM.leftInverse hL a.zero hb').injective
  have hs (i : κ) : ∃ x, e396_ratPoint x ∧ (∀ j, A.w j < G.w i → x j = 0) ∧
      (∀ j, G.w j ≤ G.w i → a.F x j = (Pi.single i (1:ℝ) : κ → ℝ) j) := by
    let x := M (Pi.single i 1)
    have he : L x = Pi.single i 1 := hL.leftInverse hM b.zero hb _
    have hx : ∀ j, A.w j < G.w i → x j = 0 := hL.high_reflect hf a.zero hi hw
      (v:=x) (by rw [he]; exact G.single_low i 1)
    exact ⟨x,hM.ratPoint (e396_ratPoint_single i),hx,fun j hj =>
      (hL.high_eq hf a.zero hx j hj).symm.trans (congrFun he j)⟩
  obtain ⟨R,hp,hR⟩ := a.filtered_rightInverse hf hs
  have he : b.F = R := funext fun y => h.1 ((hb y).trans (hR y).symm)
  exact ⟨b,show E396WMap true G.w A.w b.F from he.symm ▸ hp,hb,hb'⟩
end
end

             
section
                                                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.KerLine {ι κ : Type} {H : E396Nil ι} {G : E396Nil κ}
    (T : H.Morphism G) (j : ι) (γ : ℝ → ι → ℝ) : Prop where
  poly : E396WMap true (fun _ : Unit => H.w j) H.w (fun x => γ (x ()))
  mul : ∀ t s, γ (t+s) = H.mul (γ t) (γ s)
  zero : γ 0 = 0
  coord : ∀ t, γ t j = t
  low : ∀ i, H.w i < H.w j → ∀ t, γ t i = 0
  central : ∀ t x, H.mul (γ t) x = H.mul x (γ t)
  ker : ∀ t, T.F (γ t) = 0
end

            
section
open Finset Function

section

variable {ι κ : Type} {H : E396Nil ι} {G : E396Nil κ} (T : H.Morphism G)

                                                                                       
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.rat_kernel (S : (κ → ℝ) → ι → ℝ)
    (hS : E396UMap true G.w S) (hr : RightInverse S T.F) (hni : ¬ Injective T.F) :
    ∃ x, e396_ratPoint x ∧ T.F x = 0 ∧ x ≠ 0 := by
  let Q : (ι → ℝ) → ι → ℝ := fun x => H.mul (H.inv (S (T.F x))) x
  have hp : E396UMap true H.w Q :=
    H.mprod_any (H.inv_poly.any.comp (hS.comp T.any)) E396WMap.id.any
  have hq (x) : T.F (Q x) = 0 := by
    unfold Q
    rw [T.mul,T.inv,hr _,G.inv_mul]
  by_contra! h
  have hz (x : ι → ℝ) : Q x = 0 := by
    funext i
    obtain ⟨d,hd⟩ := hp i
    exact congrFun (hd.int_ext .zero (fun y hy => congrFun (h (Q y) (hp.ratPoint hy.toRat) (hq y)) i)) x
  have hh (x : ι → ℝ) : x = S (T.F x) := by
    simpa only [Q,H.mul_inv_cancel,H.mul_zero] using congrArg (H.mul (S (T.F x))) (hz x)
  apply hni
  intro x y he
  exact (hh x).trans ((congrArg S he).trans (hh y).symm)

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.last_kernel
    (hn : ∃ x, e396_ratPoint x ∧ T.F x = 0 ∧ x ≠ 0) :
    ∃ j x, e396_ratPoint x ∧ T.F x = 0 ∧ x j ≠ 0 ∧
      (∀ i, H.w i < H.w j → x i = 0) ∧
      ∀ y, e396_ratPoint y → T.F y = 0 → (∀ i, H.w i ≤ H.w j → y i = 0) → y = 0 := by
  classical
  let A (j : ι) := ∃ x, e396_ratPoint x ∧ T.F x = 0 ∧ x j ≠ 0 ∧
      (∀ i, H.w i < H.w j → x i = 0)
  let J := univ.filter A
  have hJ (x : ι → ℝ) (hx : e396_ratPoint x) (hk : T.F x = 0) (hne : x ≠ 0) :
      ∃ j ∈ J, x j ≠ 0 := by
    let B := univ.filter fun i => x i ≠ 0
    have hB : B.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨j,hj,hmin⟩ := B.exists_min_image H.w hB
    have hne' := (mem_filter.mp hj).2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,x,hx,hk,hne',fun i hi =>
      by_contradiction fun hh => hi.not_ge (hmin i (mem_filter.mpr ⟨mem_univ _,hh⟩))⟩,hne'⟩
  obtain ⟨x,hx,hk,hne⟩ := hn
  obtain ⟨i,hi,_⟩ := hJ x hx hk hne
  obtain ⟨j,hj,hmax⟩ := J.exists_max_image H.w ⟨i,hi⟩
  obtain ⟨z,hz,hk',hne',hl⟩ := (mem_filter.mp hj).2
  refine ⟨j,z,hz,hk',hne',hl,?_⟩
  intro y hy hk'' hlow
  by_contra hny
  obtain ⟨a,ha,hne''⟩ := hJ y hy hk'' hny
  exact hne'' (hlow a (hmax _ ha))

end
end

                
section
open Finset Function

section

variable {ι κ : Type} {H : E396Nil ι} {G : E396Nil κ} (T : H.Morphism G) {j : ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rational_mul (H : E396Nil ι) {x y : ι → ℝ}
    (hx : e396_ratPoint x) (hy : e396_ratPoint y) : e396_ratPoint (H.mul x y) := by
  have hz : e396_ratPoint (Sum.elim x y) := by
    rintro (i|i)
    · exact hx i
    · exact hy i
  exact H.mul_poly.any.ratPoint hz

                                                                           
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.last_unique
    (hlast : ∀ y, e396_ratPoint y → T.F y = 0 → (∀ i, H.w i ≤ H.w j → y i = 0) → y = 0)
    {x y : ι → ℝ} (hx : e396_ratPoint x) (hy : e396_ratPoint y)
    (ht : T.F x = T.F y) (hl : ∀ i, H.w i ≤ H.w j → x i = y i) : x = y := by
  have hh : H.mul (H.inv x) y = 0 := by
    refine hlast _ (H.rational_mul (H.inv_poly.any.ratPoint hx) hy) ?_ ?_
    · rw [T.mul,T.inv,ht,G.inv_mul]
    intro i hi
    rw [H.inv_mul_top _ (fun k hk => (hl k (hk.le.trans hi)).symm),hl i hi,sub_self]
  simpa only [H.mul_inv_cancel,H.mul_zero] using congrArg (H.mul x) hh.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.last_central
    (hlast : ∀ y, e396_ratPoint y → T.F y = 0 → (∀ i, H.w i ≤ H.w j → y i = 0) → y = 0)
    {x y : ι → ℝ} (hx : e396_ratPoint x) (hy : e396_ratPoint y)
    (hk : T.F x = 0) (hl : ∀ i, H.w i < H.w j → x i = 0) : H.mul x y = H.mul y x := by
  refine T.last_unique hlast (H.rational_mul hx hy) (H.rational_mul hy hx) ?_ ?_
  · rw [T.mul,T.mul,hk,G.zero_mul,G.mul_zero]
  intro i hi
  have h (k : ι) (hk : H.w k < H.w i) : x k = 0 := hl _ (hk.trans_le hi)
  rw [H.mul_top_change i (u:=0) (v:=y) h (fun _ _ => rfl),H.zero_mul,
    Pi.zero_apply,sub_zero,sub_self,add_zero,H.triangular y x i h]

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.last_line_central
    (hlast : ∀ y, e396_ratPoint y → T.F y = 0 → (∀ i, H.w i ≤ H.w j → y i = 0) → y = 0)
    {γ : ℝ → ι → ℝ}
    (hp : E396WMap true (fun _ : Unit => H.w j) H.w (fun x => γ (x ())))
    (hk : ∀ t, T.F (γ t) = 0) (hl : ∀ i, H.w i < H.w j → ∀ t, γ t i = 0)
    (t : ℝ) (x : ι → ℝ) : H.mul (γ t) x = H.mul x (γ t) := by
  let v := Sum.elim (fun _ : Unit => H.w j) H.w
  have ha : E396WMap true v H.w (fun z => γ (z (Sum.inl ()))) := hp.comp .fst
  have hb : E396WMap true v H.w (fun z => z ∘ Sum.inr) := .snd
  funext i
  have he := (H.mprod ha hb i).int_ext (H.mprod hb ha i) (fun z hz =>
    congrFun (T.last_central hlast (ha.any.ratPoint hz.toRat) (hb.any.ratPoint hz.toRat)
      (hk _) (fun a h => hl a h _)) i)
  exact congrFun he (Sum.elim (fun _ => t) x)

end
end

               
section
open Function

section

variable {ι κ : Type} {H : E396Nil ι} {G : E396Nil κ} (T : H.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_one (H : E396Nil ι) (x : ι → ℝ) : H.epow x 1 = x := by
  simpa only [zero_add,Int.cast_one,Int.cast_zero,H.epow_zero,H.zero_mul] using H.epow_succ x 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.epow_kernel {x : ι → ℝ} (hk : T.F x = 0) (t : ℝ) :
    T.F (H.epow x t) = 0 := by
  rw [T.epow,hk]
  funext i
  rw [G.epow_low_real (c:=0) (r:=G.w i) (fun _ _ => rfl) _ _ le_rfl,Pi.zero_apply]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.ker_epow [Fintype ι] (S : (κ → ℝ) → ι → ℝ)
    (hS : E396UMap true G.w S) (hr : RightInverse S T.F) (hni : ¬ Injective T.F) :
    ∃ (j : ι) (x : ι → ℝ), e396_ratPoint x ∧ x j = 1 ∧ T.F x = 0 ∧
      (∀ y, H.mul x y = H.mul y x) ∧ E396Nil.KerLine T j (H.epow x) := by
  obtain ⟨j,z,hz,hk,hj,hl,hlast⟩ := T.last_kernel (T.rat_kernel S hS hr hni)
  let x := H.epow z (z j)⁻¹
  have hx : e396_ratPoint x := by
    have hu : e396_ratPoint (fun _ : Unit => (z j)⁻¹) := by
      obtain ⟨q,hq⟩ := hz j
      exact fun _ => ⟨q⁻¹,by rw [Rat.cast_inv,hq]⟩
    exact (H.epow_poly (fun _ => hz) hl
      (E396WPoly.var (rat:=true) (w:=fun _ : Unit => H.w j) ())).any.ratPoint hu
  have hxj : x j = 1 := by
    unfold x
    rw [H.epow_low_real hl _ _ le_rfl,inv_mul_cancel₀ hj]
  have hxk : T.F x = 0 := T.epow_kernel hk _
  have hxl (i : ι) (hi : H.w i < H.w j) : x i = 0 := by
    unfold x
    rw [H.epow_low_real hl _ _ hi.le,hl i hi]
    ring
  have hp := H.epow_poly (fun _ => hx) hxl
    (E396WPoly.var (rat:=true) (w:=fun _ : Unit => H.w j) ())
  have hlow (i : ι) (hi : H.w i < H.w j) (t : ℝ) : H.epow x t i = 0 := by
    rw [H.epow_low_real hxl _ _ hi.le,hxl i hi]
    ring
  have hh := T.last_line_central hlast (γ:=H.epow x) hp (T.epow_kernel hxk) hlow
  refine ⟨j,x,hx,hxj,hxk,?_,hp,H.epow_add x,H.epow_zero x,?_,hlow,hh,T.epow_kernel hxk⟩
  · simpa only [H.epow_one] using hh 1
  intro t
  rw [H.epow_low_real hxl _ _ le_rfl,hxj,mul_one]

                                                                   
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.ker_line [Fintype ι] (S : (κ → ℝ) → ι → ℝ)
    (hS : E396UMap true G.w S) (hr : RightInverse S T.F) (hni : ¬ Injective T.F) :
    ∃ j γ, E396Nil.KerLine T j γ := by
  obtain ⟨j,x,_,_,_,_,h⟩ := T.ker_epow S hS hr hni
  exact ⟨j,H.epow x,h⟩

end
end

                 
section
open Function
noncomputable section

variable {ι : Type} [Fintype ι] (G : E396Nil ι)

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rescaleBase : ℕ :=
  (e396_scale_mul_int (M:=G.mul) G.mul_poly G.zero_mul G.mul_zero).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescaleBase_pos : 0 < G.rescaleBase :=
  (e396_scale_mul_int (M:=G.mul) G.mul_poly G.zero_mul G.mul_zero).choose_spec.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rescaleDegree (d : ℕ) : ℕ := G.rescaleBase * max d 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescaleDegree_pos (d : ℕ) : 0 < G.rescaleDegree d :=
  Nat.mul_pos G.rescaleBase_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescaleDegree_dvd {d : ℕ} (hd : 0 < d) : d ∣ G.rescaleDegree d := by
  rw [rescaleDegree,max_eq_left hd]
  exact dvd_mul_left _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescale_exists (d : ℕ) :
    ∃ (H : E396Nil ι) (C : G.Cover H), H.w = G.w ∧
      ∀ x, C.F x = (G.rescaleDegree d:ℝ) • x := by
  let D := G.rescaleDegree d
  have hD : 0 < D := G.rescaleDegree_pos d
  have h : G.rescaleBase ∣ D := dvd_mul_right _ _
  have hm := (e396_scale_mul_int (M:=G.mul) G.mul_poly G.zero_mul G.mul_zero).choose_spec.2 D hD h
  let F := e396_dilate_equiv ι hD
  have hf : E396WMap true G.w G.w F := E396WMap.id.scale_nat D
  have hg : E396WMap true G.w G.w F.symm := E396WMap.id.scale_inv D
  have hz : F 0 = 0 := smul_zero (D:ℝ)
  have hi (x) (hx : e396_intPoint x) : e396_intPoint (F x) := by
    intro i
    obtain ⟨n,he⟩ := hx i
    exact ⟨D*n,by simp [F,e396_dilate_equiv,he]⟩
  have hb (x) (hx : e396_intPoint x) : e396_intPoint (F.symm ((D:ℝ) • x)) := by
    change e396_intPoint (F.symm (F x))
    rwa [Equiv.symm_apply_apply]
  obtain ⟨H,C,hw,hC⟩ := G.cover_make G.w G.pos F hz hf hf hg
    (hg.comp (G.mprod (hf.comp .fst) (hf.comp .snd))) (hg.comp (G.minv hf)) hm hi ⟨D,hD,hb⟩
  exact ⟨H,C,hw,fun x => by rw [hC]; rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rescale (d : ℕ) : E396Nil ι := (G.rescale_exists d).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rescaleCover (d : ℕ) : G.Cover (G.rescale d) :=
  (G.rescale_exists d).choose_spec.choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescale_weight (d : ℕ) : (G.rescale d).w = G.w :=
  (G.rescale_exists d).choose_spec.choose_spec.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescaleCover_apply (d : ℕ) (x : ι → ℝ) :
    (G.rescaleCover d).F x = (G.rescaleDegree d:ℝ) • x :=
  (G.rescale_exists d).choose_spec.choose_spec.2 x
end
end

                
section
open Function Finset
noncomputable section

variable {ι κ β : Type} {H : E396Nil ι} {G : E396Nil κ} (T : H.Morphism G)

                                                                       
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.packetShift (y : κ → ℝ) (x : ι → ℝ) : κ → ℝ :=
  G.mul (G.inv y) (G.mul (T.F x) y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.packetShift_poly (hT : T.Filtered) {y : κ → ℝ}
    (hy : e396_ratPoint y) : E396WMap true H.w G.w (T.packetShift y) := by
  have hc : E396WMap true H.w G.w (fun _ => y) := .const _ (fun _ => hy)
  exact G.mprod (G.minv hc) (G.mprod hT hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.packetShift_zero (y : κ → ℝ) : T.packetShift y 0 = 0 := by
  rw [packetShift,T.zero,G.zero_mul,G.inv_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.packetShift_mul (y : κ → ℝ) (x z : ι → ℝ) :
    G.mul (T.F (H.mul x z)) y = G.mul (G.mul (T.F x) y) (T.packetShift y z) := by
  rw [packetShift,T.mul,G.assoc,G.assoc,G.mul_inv_cancel]

variable [Fintype ι] [Fintype κ] [Fintype β]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.packet_lattice (hT : T.Filtered)
    (y : β → κ → ℝ) (hy : ∀ b, e396_ratPoint (y b)) (L : ℕ) (hL : 0 < L) :
    ∃ D : ℕ, 0 < D ∧ L ∣ D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∀ b z, e396_intPoint z →
      e396_intPoint (T.packetShift (y b) ((H.rescaleCover d).F z)) := by
  choose K hK h using fun b =>
    (T.packetShift_poly hT (hy b)).scale_int (T.packetShift_zero (y b))
  refine ⟨L * ∏ b, K b, Nat.mul_pos hL (prod_pos fun b _ => hK b),dvd_mul_right _ _,?_⟩
  intro d hd hD b z hz
  have he : K b * 1 ∣ H.rescaleDegree d := by
    rw [mul_one]
    exact (dvd_prod_of_mem K (mem_univ b)).trans
      ((dvd_mul_left _ L).trans (hD.trans (H.rescaleDegree_dvd hd)))
  rw [H.rescaleCover_apply]
  simpa only [Nat.cast_one,inv_one,one_smul] using h b (H.rescaleDegree d) 1 he z hz

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.packet_map (d : ℕ) (y : κ → ℝ)
    (hi : ∀ z, e396_intPoint z → e396_intPoint (T.packetShift y ((H.rescaleCover d).F z))) :
    ∃ π : (H.rescale d).Space → G.Space, Continuous π ∧ ∀ x,
      π ((H.rescale d).proj x) = G.proj (G.mul (T.F ((H.rescaleCover d).F x)) y) := by
  let R := H.rescaleCover d
  let F (x : ι → ℝ) := G.proj (G.mul (T.F (R.F x)) y)
  have hc : Continuous F := G.continuous_proj.comp (G.continuous_mul.comp
    ((T.continuous.comp (continuous_pi fun i => (R.poly i).continuous)).prodMk continuous_const))
  have hh (x z) (hz : (H.rescale d).rel x z) : F x = F z := by
    obtain ⟨b,hb,rfl⟩ := ((H.rescale d).rel_iff x z).mp hz
    unfold F
    rw [R.mul,T.packetShift_mul,G.proj_mul_int _ (hi b hb)]
  exact ⟨Quotient.lift F hh,(H.rescale d).quotient_proj.continuous_iff.mpr hc,fun _ => rfl⟩

                                                                   
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.packet (hT : T.Filtered)
    (y : β → κ → ℝ) (hy : ∀ b, e396_ratPoint (y b)) (L : ℕ) (hL : 0 < L) :
    ∃ D : ℕ, 0 < D ∧ L ∣ D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∀ b,
      ∃ π : (H.rescale d).Space → G.Space, Continuous π ∧ ∀ x,
        π ((H.rescale d).proj x) = G.proj (G.mul (T.F ((H.rescaleCover d).F x)) (y b)) := by
  obtain ⟨D,hD,hLD,h⟩ := T.packet_lattice hT y hy L hL
  exact ⟨D,hD,hLD,fun d hd he b => T.packet_map d _ (h d hd he b)⟩
end
end

                  
section
open Function
noncomputable section

variable {ι κ μ : Type} {H : E396Nil ι} {G : E396Nil κ}
    {v : μ → ℕ} {π : (ι → ℝ) → μ → ℝ} {S : (μ → ℝ) → ι → ℝ}

                                                                             
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.quotient_make (H : E396Nil ι) (hv : ∀ i, 0 < v i)
    (hπ : E396WMap true H.w v π) (hs : E396WMap true v H.w S)
    (hz : S 0 = 0) (hr : RightInverse S π)
    (hm : ∀ x y, π (H.mul (S (π x)) (S (π y))) = π (H.mul x y))
    (hi : ∀ x y, e396_intPoint x → e396_intPoint y → e396_intPoint (π (H.mul (S x) (S y)))) :
    ∃ (Q : E396Nil μ) (q : H.Morphism Q), Q.w = v ∧ q.F = π ∧ q.Filtered := by
  let M (x y) := π (H.mul (S x) (S y))
  let I x := π (H.inv (S x))
  have h0 : π 0 = 0 := by simpa only [hz] using hr 0
  have hl (x) : M 0 x = x := by unfold M; rw [hz,H.zero_mul,hr x]
  have hr' (x) : M x 0 = x := by unfold M; rw [hz,H.mul_zero,hr x]
  have hm' (x y) : M (π x) (π y) = π (H.mul x y) := hm x y
  have ha (x y z) : M (M x y) z = M x (M y z) := by
    have hh := hm' (H.mul (S x) (S y)) (S z)
    have hh' := hm' (S x) (H.mul (S y) (S z))
    rw [hr z,H.assoc] at hh
    rw [hr x] at hh'
    exact hh.trans hh'.symm
  have hL (x) : M (I x) x = 0 := by
    have he := hm' (H.inv (S x)) (S x)
    rwa [hr x,H.inv_mul,h0] at he
  have hR (x) : M x (I x) = 0 := by
    have he := hm' (S x) (H.inv (S x))
    rwa [hr x,H.mul_inv,h0] at he
  have hmP : E396WMap true (Sum.elim v v) v (fun z => M (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    hπ.comp (H.mprod (hs.comp .fst) (hs.comp .snd))
  have hiP : E396WMap true v v I := hπ.comp (H.minv hs)
  let Q : E396Nil μ := ⟨v,hv,M,I,ha,hl,hr',hL,hR,hmP,hiP,fun {x y} => hi x y,
    fun {x} hx => e396_scale_inverse_int (M:=M) hmP hv hl hi hx (hR x)⟩
  let q : H.Morphism Q := ⟨π,fun x y => (hm' x y).symm,fun i => ⟨v i,hπ i⟩⟩
  exact ⟨Q,q,rfl,rfl,hπ⟩

                                                                             
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.quotient_scale [Fintype μ] (H : E396Nil ι) (hv : ∀ i, 0 < v i)
    (hπ : E396WMap true H.w v π) (hs : E396WMap true v H.w S)
    (hz : S 0 = 0) (hr : RightInverse S π)
    (hm : ∀ x y, π (H.mul (S (π x)) (S (π y))) = π (H.mul x y)) :
    ∃ (Q : E396Nil μ) (q : H.Morphism Q) (D : ℕ), 0 < D ∧ Q.w = v ∧
      (∀ x, q.F x = (D:ℝ)⁻¹ • π x) ∧ q.Filtered := by
  let M (x y) := π (H.mul (S x) (S y))
  have hl (x) : M 0 x = x := by unfold M; rw [hz,H.zero_mul,hr x]
  have hr' (x) : M x 0 = x := by unfold M; rw [hz,H.mul_zero,hr x]
  have hmP : E396WMap true (Sum.elim v v) v (fun z => M (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    hπ.comp (H.mprod (hs.comp .fst) (hs.comp .snd))
  obtain ⟨D,hD,hi⟩ := e396_scale_mul_int (M:=M) hmP hl hr'
  have hn : (D:ℝ) ≠ 0 := by positivity
  obtain ⟨Q,q,hw,hq,hf⟩ := H.quotient_make hv (hπ.scale_inv D) (hs.comp (.scale_nat .id D))
    (by rw [smul_zero,hz])
    (fun x => by rw [hr _,inv_smul_smul₀ hn])
    (fun x y => by rw [smul_inv_smul₀ hn,smul_inv_smul₀ hn,hm])
    (hi D hD dvd_rfl)
  exact ⟨Q,q,D,hD,hw,fun x => congrFun hq x,hf⟩
end
end

               
section
open Function
noncomputable section

variable {ι κ : Type} {H : E396Nil ι} {G : E396Nil κ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}

                                                                           
                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.lineSlice (H : E396Nil ι) (j : ι) (γ : ℝ → ι → ℝ)
    (x : ι → ℝ) (i : {i // i ≠ j}) : ℝ := H.mul x (γ (-(x j))) i.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.slice_poly (h : E396Nil.KerLine T j γ) :
    E396WMap true H.w (fun i : {i // i ≠ j} => H.w i.val) (H.lineSlice j γ) := by
  have he : E396WMap true H.w (fun _ : Unit => H.w j) (fun x _ => -(x j)) :=
    fun _ => (E396WPoly.var j).neg
  exact fun i => H.mprod .id (h.poly.comp he) i.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.slice_pivot (h : E396Nil.KerLine T j γ)
    (x : ι → ℝ) (s : ℝ) : H.mul x (γ s) j = x j + s := by
  rw [H.triangular x (γ s) j (fun i hi => h.low _ hi s),h.coord]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.slice_eq (h : E396Nil.KerLine T j γ) (x : ι → ℝ) (s : ℝ) :
    H.lineSlice j γ (H.mul x (γ s)) = H.lineSlice j γ x := by
  ext i
  simp only [E396Nil.lineSlice,h.slice_pivot,H.assoc,← h.mul]
  rw [show s + -(x j + s) = -(x j) by ring]

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_insert_zero (j : ι) (x : {i // i ≠ j} → ℝ) (i : ι) : ℝ :=
  if hi : i ≠ j then x ⟨i,hi⟩ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_insert_zero_poly (w : ι → ℕ) (j : ι) :
    E396WMap true (fun i : {i // i ≠ j} => w i.val) w (e396_insert_zero j) := by
  intro i
  by_cases hi : i ≠ j
  · simp only [e396_insert_zero,dite_eq_left hi]
    exact E396WPoly.var (w:=fun a : {i // i ≠ j} => w a.val) ⟨i,hi⟩
  simp only [e396_insert_zero,dite_eq_right hi]
  exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_insert_zero_int (j : ι) (x : {i // i ≠ j} → ℝ) (hx : e396_intPoint x) :
    e396_intPoint (e396_insert_zero j x) := by
  intro i
  by_cases hi : i ≠ j
  · simpa only [e396_insert_zero,dite_eq_left hi] using hx ⟨i,hi⟩
  exact ⟨0,by simp [e396_insert_zero,hi]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.slice_right (h : E396Nil.KerLine T j γ) :
    Function.RightInverse (e396_insert_zero j) (H.lineSlice j γ) := by
  intro x
  ext i
  simp [E396Nil.lineSlice,e396_insert_zero,h.zero,H.mul_zero,i.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.slice_full (h : E396Nil.KerLine T j γ) (x : ι → ℝ) :
    e396_insert_zero j (H.lineSlice j γ x) = H.mul x (γ (-(x j))) := by
  ext i
  by_cases hi : i ≠ j
  · simp [e396_insert_zero,hi,E396Nil.lineSlice]
  obtain rfl : i = j := by simpa using hi
  simp [e396_insert_zero,h.slice_pivot]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.slice_product (h : E396Nil.KerLine T j γ) (x y : ι → ℝ) :
    H.lineSlice j γ (H.mul (e396_insert_zero j (H.lineSlice j γ x))
      (e396_insert_zero j (H.lineSlice j γ y))) = H.lineSlice j γ (H.mul x y) := by
  rw [h.slice_full,h.slice_full,← H.assoc,h.slice_eq,H.assoc,h.central,← H.assoc,h.slice_eq]
end
end

                
section
open Function
noncomputable section

variable {ι κ μ : Type} {H : E396Nil ι} {G : E396Nil κ} {Q : E396Nil μ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}
    {q : H.Morphism Q} {S : (μ → ℝ) → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.factor (h : E396Nil.KerLine T j γ) (hT : T.Filtered)
    (hs : E396WMap true Q.w H.w S) (hr : RightInverse S q.F)
    (he : ∀ x, ∃ t, S (q.F x) = H.mul x (γ t)) :
    ∃ u : Q.Morphism G, u.Filtered ∧ (∀ x, u.F x = T.F (S x)) ∧ (∀ x, u.F (q.F x) = T.F x) := by
  have hh (x : ι → ℝ) : T.F (S (q.F x)) = T.F x := by
    obtain ⟨t,ht⟩ := he x
    rw [ht,T.mul,h.ker,G.mul_zero]
  have hm (x y) : T.F (S (Q.mul x y)) = G.mul (T.F (S x)) (T.F (S y)) := by
    have hh' := hh (H.mul (S x) (S y))
    rwa [q.mul,hr x,hr y,T.mul] at hh'
  have hf : E396WMap true Q.w G.w (fun x => T.F (S x)) :=
    E396WMap.comp hT hs
  exact ⟨⟨fun x => T.F (S x),hm,fun i => ⟨G.w i,hf i⟩⟩,hf,fun _ => rfl,hh⟩

                                                                      
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.quotient [Fintype ι] [DecidableEq ι] (h : E396Nil.KerLine T j γ)
    (hT : T.Filtered) :
    ∃ (Q : E396Nil {i // i ≠ j}) (q : H.Morphism Q) (S : ({i // i ≠ j} → ℝ) → ι → ℝ)
      (u : Q.Morphism G), (∀ i, Q.w i = H.w i.val) ∧ q.Filtered ∧ E396WMap true Q.w H.w S ∧
        Function.RightInverse S q.F ∧ (∀ x, e396_intPoint x → e396_intPoint (S x)) ∧
        (∀ x, ∃ t, S (q.F x) = H.mul x (γ t)) ∧ u.Filtered ∧
        (∀ x, u.F x = T.F (S x)) ∧ (∀ x, u.F (q.F x) = T.F x) := by
  have hz : e396_insert_zero j 0 = 0 := by ext i; simp [e396_insert_zero]
  obtain ⟨Q,q,D,hD,hw,hq,hf⟩ :=
    H.quotient_scale (fun i : {i // i ≠ j} => H.pos i.val) h.slice_poly
      (e396_insert_zero_poly H.w j) hz h.slice_right h.slice_product
  let S := fun x : {i // i ≠ j} → ℝ => e396_insert_zero j ((D:ℝ) • x)
  have hn : (D:ℝ) ≠ 0 := by positivity
  have hs : E396WMap true Q.w H.w S := by
    rw [hw]
    exact (e396_insert_zero_poly H.w j).comp (.scale_nat .id D)
  have hr : RightInverse S q.F := by
    intro x
    unfold S
    rw [hq,h.slice_right _,inv_smul_smul₀ hn]
  have hi (x) (hx : e396_intPoint x) : e396_intPoint (S x) := by
    refine e396_insert_zero_int j _ ?_
    intro i
    obtain ⟨n,he⟩ := hx i
    exact ⟨D*n,by simp [he]⟩
  have he (x) : ∃ t, S (q.F x) = H.mul x (γ t) := by
    refine ⟨-(x j),?_⟩
    unfold S
    rw [hq,smul_inv_smul₀ hn,h.slice_full]
  obtain ⟨u,hu,hu',hu''⟩ := h.factor hT hs hr he
  exact ⟨Q,q,S,u,fun i => congrFun hw i,hf,hs,hr,hi,he,hu,hu',hu''⟩
end
end

                 
section
open Function
noncomputable section

variable {ι κ μ : Type} {H : E396Nil ι} {G : E396Nil κ} {Q : E396Nil μ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}
    {q : H.Morphism Q} {S : (μ → ℝ) → ι → ℝ}

                                                                          
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.descend (h : E396Nil.KerLine T j γ)
    (hs : E396WMap true Q.w H.w S) (hr : RightInverse S q.F)
    (hi : ∀ x, e396_intPoint x → e396_intPoint (S x))
    (he : ∀ x, ∃ t, S (q.F x) = H.mul x (γ t))
    {Y : Type*} [TopologicalSpace Y] (F : H.Space → Y) (hF : Continuous F)
    (hinv : ∀ (t : ℝ) (x : H.Space), F (H.act (γ t) x) = F x) :
    ∃ B : Q.Space → Y, Continuous B ∧ ∀ x, B (Q.proj (q.F x)) = F (H.proj x) := by
  have hh (x : ι → ℝ) : F (H.proj (S (q.F x))) = F (H.proj x) := by
    obtain ⟨t,ht⟩ := he x
    rw [ht,← h.central,← H.act_proj,hinv]
  have hw (x y : μ → ℝ) (hxy : Q.rel x y) : F (H.proj (S x)) = F (H.proj (S y)) := by
    obtain ⟨z,hz,rfl⟩ := (Q.rel_iff x y).mp hxy
    have hu := hh (H.mul (S x) (S z))
    rw [q.mul,hr x,hr z,H.proj_mul_int _ (hi _ hz)] at hu
    exact hu.symm
  exact ⟨Quotient.lift (fun x => F (H.proj (S x))) hw,
    Q.quotient_proj.continuous_iff.mpr (hF.comp (H.continuous_proj.comp
      (continuous_pi fun i => (hs i).continuous))),hh⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Filtered.lattice [Fintype μ] (hq : q.Filtered) :
    ∃ M : ℕ, 0 < M ∧ ∀ x, e396_intPoint x → e396_intPoint (q.F ((M:ℝ) • x)) := by
  obtain ⟨M,hM,h⟩ := E396WMap.scale_int hq q.zero
  refine ⟨M,hM,fun x hx => ?_⟩
  simpa only [Nat.cast_one,inv_one,one_smul] using h M 1 (by simp) x hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Filtered.rescale [Fintype ι] [Fintype μ] (hq : q.Filtered) :
    ∃ D : ℕ, 0 < D ∧ ∀ g : ℝ → ι → ℝ, H.Seq g →
      ∀ p : ℕ, H.Period g p → Q.Period (fun t => q.F (g (D*t))) p := by
  obtain ⟨M,hM,h⟩ := hq.lattice
  obtain ⟨D,hD,hh⟩ := H.cover_period M hM
  refine ⟨D,hD,?_⟩
  intro g hg p hp n
  obtain ⟨z,hz,he⟩ := hh g hg p hp (D*n)
  have hu := h z hz
  rw [← he,q.mul,q.inv,← Q.proj_eq_iff,← mul_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast] at hu
  exact hu.symm

                                                                      
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Filtered.restore [Fintype ι] [Fintype μ] (hq : q.Filtered) :
    ∃ D : ℕ, ∀ p : ℕ, p.Prime → D < p → ∃ a : ℤ,
      ∀ g : ℝ → ι → ℝ, H.Seq g → H.Period g p →
        Q.Seq (fun t => q.F (g (a*t))) ∧ Q.Period (fun t => q.F (g (a*t))) p ∧
        ∀ n : ℤ, H.proj (g (a*n:ℤ)) = H.proj (g n) := by
  obtain ⟨D,hD,h⟩ := hq.rescale
  refine ⟨D,?_⟩
  intro p hp hlarge
  have hc : Nat.Coprime D p := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h =>
    hlarge.not_ge (Nat.le_of_dvd hD h))
  obtain ⟨a,b,he⟩ := hc.isCoprime
  refine ⟨a*D,?_⟩
  intro g hg hper
  refine ⟨?_,?_,hper.mod_mul (b:=b) he⟩
  · have hm : H.Seq (fun t => g ((a*D:ℤ)*t)) := by simpa using hg.reparam (a*D:ℤ) 0
    exact hm.map (E396WMap.real hq)
  · have hm := (h g hg p hper).mul a
    simpa only [Int.cast_mul,Int.cast_natCast,mul_assoc,mul_left_comm (D:ℝ)] using hm
end
end

                 
section
open Finset Matrix
open scoped Matrix

variable {I : Type} [Fintype I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomMul {K₀ K : ℤ} {n : ℕ} {P Q : Matrix I I ℤ}
    (h₀ : 0 ≤ K₀) (hK : 1 ≤ K) (h : (Fintype.card I:ℤ)*K₀ ≤ K)
    (hp : ∀ i j, |P i j| ≤ K₀) (hq : ∀ i j, |Q i j| ≤ K^n) (i j : I) :
    |(P*Q) i j| ≤ K^(n+1) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ l, |P i l * Q l j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : I, K₀ * K^n := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hp i l) (hq l j) (abs_nonneg _) h₀
    _ = (Fintype.card I:ℤ)*K₀*K^n := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h (pow_nonneg (by omega) _)

variable [LinearOrder I] {u v C D k : ℕ} {j : I → ℕ} {T P : Matrix I I ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MonomLeft (v C D k : ℕ) (T : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i l => -(T i l + if l = i then (C:ℤ) else 0) * D * v^k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MonomRight (u v C k : ℕ) (j : I → ℕ) (P : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i l => P i l * C * ((u:ℤ)^(j l) * v^(k-j l))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomLeft_dot (v C D k : ℕ) (T : Matrix I I ℤ) (i : I) (x : I → ℚ) :
    e396LiftDot (e396MonomLeft v C D k T) i x =
      -(D:ℚ)*v^k*((C:ℚ)*x i + e396LiftDot T i x) := by
  have he (l : I) : ((e396MonomLeft v C D k T i l):ℚ) * x l =
      -(D:ℚ)*v^k*((T i l:ℚ) * x l + if l = i then (C:ℚ)*x l else 0) := by
    rw [e396MonomLeft,Matrix.of_apply]
    split_ifs <;> push_cast <;> ring
  simp only [e396LiftDot,he,← mul_sum,sum_add_distrib]
  simp [add_comm]

omit [LinearOrder I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomRight_dot (u C : ℕ) (P : Matrix I I ℤ)
    (hv : 0 < v) (hj : ∀ l, 1 ≤ j l ∧ j l ≤ k) (i : I) (y : I → ℚ) :
    e396LiftDot (e396MonomRight u v C k j P) i y =
      (C:ℚ)*v^k*e396LiftDot P i (fun l => ((u:ℚ)/v)^(j l)*y l) := by
  have he (l : I) : (u:ℚ)^(j l) * v^(k-j l) = (v:ℚ)^k * ((u:ℚ)/v)^(j l) := by
    rw [div_pow]
    have h : (v:ℚ)^k = (v:ℚ)^(k-j l) * v^(j l) := by
      rw [←pow_add,Nat.sub_add_cancel (hj l).2]
    rw [h,mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]
  rw [e396LiftDot,e396LiftDot,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [e396MonomRight,Matrix.of_apply]
  push_cast
  rw [he l]
  ring

omit [Fintype I] [LinearOrder I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomRight_dvd (u v C k : ℕ) (P : Matrix I I ℤ)
    (hj : ∀ l, 1 ≤ j l ∧ j l ≤ k) (i l : I) :
    (u:ℤ) ∣ e396MonomRight u v C k j P i l :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (ne_of_gt (show 0 < j l from (hj l).1))) _) _

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomLeft_upper (v C D k : ℕ) (hT : ∀ i l, i ≤ l → T i l = 0)
    (i l : I) (h : i < l) : e396MonomLeft v C D k T i l = 0 := by
  simp [e396MonomLeft,hT i l h.le,h.ne']

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomLeft_diag (v C D k : ℕ) (hT : ∀ i l, i ≤ l → T i l = 0) (i : I) :
    e396MonomLeft v C D k T i i = -(C:ℤ)*D*v^k := by
  simp [e396MonomLeft,hT i i le_rfl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Monom_three {a b d q B : ℤ} {k : ℕ}
    (hB : 0 ≤ B) (ha : |a| ≤ q*B) (hb : |b| ≤ B) (hd : |d| ≤ B^k) :
    |a*b*d| ≤ q*B^(k+2) := by
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    hd (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans ha) hB)).trans_eq ?_
  ring

omit [Fintype I] [LinearOrder I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomRight_bound {B : ℤ} (hu : (u:ℤ) ≤ B) (hv : (v:ℤ) ≤ B)
    (hC : (C:ℤ) ≤ B) (hj : ∀ l, 1 ≤ j l ∧ j l ≤ k)
    (hp : ∀ i l, |P i l| ≤ B) (i l : I) :
    |e396MonomRight u v C k j P i l| ≤ B^(k+2) := by
  have hB := (Int.natCast_nonneg u).trans hu
  rw [e396MonomRight,Matrix.of_apply]
  refine (e396Monom_three (q:=1) hB (by simpa using hp i l) (by simpa using hC) ?_).trans_eq
    (one_mul _)
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg u) hu _)
    (pow_le_pow_left₀ (Int.natCast_nonneg v) hv _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le (hj l).2]

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomLeft_bound {B : ℤ} (hv : (v:ℤ) ≤ B)
    (hC : (C:ℤ) ≤ B) (hD : (D:ℤ) ≤ B)
    (ht : ∀ i l, |T i l| ≤ B) (i l : I) :
    |e396MonomLeft v C D k T i l| ≤ 2*B^(k+2) := by
  have hB := (Int.natCast_nonneg v).trans hv
  rw [e396MonomLeft,Matrix.of_apply]
  refine e396Monom_three hB ?_ (by simpa using hD) ?_
  · rw [abs_neg,two_mul]
    refine (abs_add_le _ _).trans (add_le_add (ht i l) ?_)
    split_ifs
    · simpa using hC
    simpa using hB
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Int.natCast_nonneg v) hv _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomRhs_bound {B r : ℤ} (hv : (v:ℤ) ≤ B)
    (hD : (D:ℤ) ≤ B) (hr : |r| ≤ B) :
    |r*D*v^k| ≤ B^(k+2) := by
  have hB := (Int.natCast_nonneg v).trans hv
  refine (e396Monom_three (q:=1) hB (by simpa using hr) (by simpa using hD) ?_).trans_eq
    (one_mul _)
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Int.natCast_nonneg v) hv _


variable {V A J N : Type} [Group N] {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N}

                                                                      
                                                                     
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.monom_linear (F : H.Features I) (f : E396LiftAction N)
    {r : I → ℤ} (hv : 0 < v) (hC : 0 < C) (hD : 0 < D)
    (hj : ∀ i, 1 ≤ j i ∧ j i ≤ k) (hT : ∀ i l, i ≤ l → T i l = 0)
    (hc : ∀ z, H.clip z = 1 → ∀ i, (C:ℚ)*F.val (f.correction H z) i =
      r i + C*F.val z i + e396LiftDot T i (F.val z))
    (ha : ∀ z, H.clip z = 1 → ∀ i, (D:ℚ)*F.val (f.act z) i =
      e396LiftDot P i (fun l => ((u:ℚ)/v)^(j l)*F.val z l)) :
    ∃ L : F.Linear f,
      (∀ i l, i < l → (u:ℤ) ∣ (L.left + L.right) i l) ∧
      (∀ i, (L.left + L.right) i i ≡ -(C:ℤ)*D*v^k [ZMOD u]) ∧
      ∀ B : ℤ, (u:ℤ) ≤ B → (v:ℤ) ≤ B → (C:ℤ) ≤ B → (D:ℤ) ≤ B →
        (∀ i l, |T i l| ≤ B) → (∀ i l, |P i l| ≤ B) → (∀ i, |r i| ≤ B) →
        (∀ i l, |(L.left + L.right) i l| ≤ 3*B^(k+2)) ∧
        (∀ i, |L.rhs i| ≤ 3*B^(k+2)) ∧ (∀ i l t, |L.pair i l t| ≤ 3*B^(k+2)) := by
  let L : F.Linear f :=
    { scale := (C:ℤ)*D*v^k
      nz := by positivity
      left := e396MonomLeft v C D k T
      right := e396MonomRight u v C k j P
      rhs := fun i => r i * D * v^k
      equation := by
        intro z y hz hy i
        rw [e396MonomLeft_dot,e396MonomRight_dot _ _ _ hv hj,← ha y hy i]
        push_cast
        linear_combination -(D:ℚ)*v^k * hc z hz i }
  refine ⟨L,?_,?_,?_⟩
  · intro i l h
    change (u:ℤ) ∣ e396MonomLeft v C D k T i l + e396MonomRight u v C k j P i l
    rw [e396MonomLeft_upper _ _ _ _ hT i l h,zero_add]
    exact e396MonomRight_dvd _ _ _ _ _ hj _ _
  · intro i
    change e396MonomLeft v C D k T i i + e396MonomRight u v C k j P i i ≡ _ [ZMOD u]
    rw [e396MonomLeft_diag _ _ _ _ hT i]
    simpa only [add_zero] using
      (e396MonomRight_dvd u v C k P hj i i).modEq_zero_int.add_left (-(C:ℤ)*D*v^k)
  intro B hu hv' hC' hD' ht hp hr
  have hB := (Int.natCast_nonneg v).trans hv'
  have hb : 0 ≤ B^(k+2) := pow_nonneg hB _
  have hl (i l : I) : |L.left i l| ≤ 2*B^(k+2) := e396MonomLeft_bound hv' hC' hD' ht i l
  have hq (i l : I) : |L.right i l| ≤ B^(k+2) := e396MonomRight_bound hu hv' hC' hj hp i l
  have hr' (i : I) : |L.rhs i| ≤ 3*B^(k+2) :=
    (e396MonomRhs_bound (k:=k) hv' hD' (hr i)).trans (by omega)
  refine ⟨fun i l => ?_,hr',?_⟩
  · rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (hl _ _) (hq _ _)).trans (by omega))
  intro i l t
  cases l <;> cases t
  · change |-L.rhs i| ≤ _
    rw [abs_neg]
    exact hr' i
  · exact (hq i _).trans (by omega)
  · exact (hl i _).trans (by omega)
  · change |(0:ℤ)| ≤ _
    rw [abs_zero]
    omega
end

              
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B K : ℕ} {a δ ε η L : ℝ} {S : Finset ℤ}
    {U : Type} [Fintype U] {T : U → ℝ} {F G : U → AddCircle L → ℂ}

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_flex_profile (T : U → ℝ) (D : U → ℕ) (W : U → ℝ → ℕ → ℂ)
    (F : U → AddCircle L → ℂ) (n : ℕ) : ℂ :=
  ∑ i, e396_mellin_mean (T i) (fun h => W i h (n % D i) *
    (conj (F i ((Real.log n + h : ℝ) : AddCircle L)) * F i ((Real.log n + h : ℝ) : AddCircle L)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_flex_average {ι : Type} (I : Finset ι) (t : ℝ) (c : ι → ℝ → ℂ) (d : ι → ℂ)
    (hm : ∀ i ∈ I, IntegrableOn (c i) (Set.Ioc 0 t)) :
    e396_mellin_mean t (fun h => ∑ i ∈ I, c i h * d i) =
    ∑ i ∈ I, e396_mellin_mean t (c i) * d i := by
  unfold e396_mellin_mean
  rw [integral_finsetSum _ (fun i hi => (hm i hi).mul_const _),mul_sum]
  exact sum_congr rfl fun _ _ => by rw [integral_mul_const,mul_assoc]

variable [Fact (0 < L)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_flex_small (hF : e396_mellin_L2 F) (hL : 1 ≤ L) (hT : ∀ i, 0 < T i)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : U → ℝ → ℕ → ℂ) (hW : ∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) :
    e396_MellinSmall X a δ (e396_flex_profile T D W (e396_mellin_truncate S F)) := by
  let I := (univ : Finset U) ×ˢ (S ×ˢ S)
  let d (v : U × ℤ × ℤ) := D v.1
  let t (v : U × ℤ × ℤ) := ((v.2.2:ℝ) - v.2.1) / L
  let c (v : U × ℤ × ℤ) (r : ℕ) (h : ℝ) :=
    W v.1 h r * conj (e396_mellin_coeff F v.2.1 v.1) * e396_mellin_coeff F v.2.2 v.1 *
      lowDigitChar (t v * h)
  let b (v : U × ℤ × ℤ) :=
    ‖e396_mellin_coeff F v.2.1 v.1‖ * ‖e396_mellin_coeff F v.2.2 v.1‖
  let C (v : U × ℤ × ℤ) (r : ℕ) := e396_mellin_mean (T v.1) (c v r)
  have he : e396_flex_profile T D W (e396_mellin_truncate S F) =
      fun n => ∑ v ∈ I, C v (n % d v) * lowDigitChar (t v * Real.log n) := by
    funext n
    rw [e396_flex_profile,show I = _ from rfl,sum_product]
    refine sum_congr rfl fun i _ => ?_
    have hi (v : ℤ × ℤ) (_ : v ∈ S ×ˢ S) :
        IntegrableOn (c (i,v) (n % d (i,v))) (Set.Ioc 0 (T i)) := by
      have ht : Continuous (fun h => lowDigitChar (t (i,v) * h)) := by
        unfold lowDigitChar
        fun_prop
      exact (((hm i _ (Nat.mod_lt n (hD i).1)).mul_const _).mul_const _).mul_bdd
        ht.aestronglyMeasurable (ae_of_all _ (fun h => (lowDigitChar_norm _).le))
    refine Eq.trans ?_ (e396_flex_average (S ×ˢ S) (T i) (fun v => c (i,v) (n % d (i,v)))
      (fun v => lowDigitChar (t (i,v) * Real.log n)) hi)
    refine congrArg (e396_mellin_mean (T i)) (funext fun h => ?_)
    rw [sum_product,e396_mellin_truncate,e396_mellin_project_apply]
    exact e396_mellin_pair_sum S (fourierCoeff (F i)) _ _ _ _
  rw [he]
  refine e396_MellinSmall.periodic I d t C b ?_ ?_ ?_
  · intro v hv
    have hu := mem_product.mp (mem_product.mp hv).2
    exact ⟨(hD _).1,(hD _).2,e396_mellin_freq_bound hL hK hS hu.1 hu.2⟩
  · intro v _ r hr
    refine e396_mellin_mean_norm (hT _) _ fun h hh => ?_
    simp only [c,b,norm_mul,Complex.norm_conj,lowDigitChar_norm,mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (hW _ h hh _ hr)) (norm_nonneg _)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (e396_mellin_energy_upper S hF)
      (Nat.cast_nonneg S.card)).trans hE)
    simp only [I,b,sum_product,e396_mellin_vec]
    conv_rhs => rhs; rw [sum_comm]
    rw [mul_sum]
    exact sum_le_sum fun i _ => e396_mellin_pair_cost S (fun k => e396_mellin_coeff F k i)
end
end

                
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B K : ℕ} {a δ ε η L : ℝ} {S : Finset ℤ}
    {U : Type} [Fintype U] {T : U → ℝ} {F G : U → AddCircle L → ℂ}

variable [Fact (0 < L)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_flex_profile_dist (hX : 0 < X) (hT : ∀ i, (X:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1) (hl : 1 ≤ L)
    (hL : Real.log B + 1 ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hG : e396_mellin_L2 G)
    (D : U → ℕ) (hD : ∀ i, 0 < D i)
    (W : U → ℝ → ℕ → ℂ) (hW : ∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) (hη : 0 < η) :
    lowDigitRAvg X B (fun n => ‖e396_flex_profile T D W F n - e396_flex_profile T D W G n‖) ≤
      (2*L/lowDigitHarm X B) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - G)) := by
  let f (A : U → AddCircle L → ℂ) (i : U) (n : ℕ) :=
    e396_mellin_mean (T i) (fun h => W i h (n % D i) *
      (conj (A i ((Real.log n + h : ℝ) : AddCircle L)) * A i ((Real.log n + h : ℝ) : AddCircle L)))
  calc
    _ ≤ lowDigitRAvg X B (fun n => ∑ i, ‖f F i n - f G i n‖) := by
      refine lowDigitRAvg_mono fun n _ => ?_
      rw [e396_flex_profile,e396_flex_profile,← sum_sub_distrib]
      exact norm_sum_le _ _
    _ = ∑ i, lowDigitRAvg X B (fun n => ‖f F i n - f G i n‖) := by
      simp only [lowDigitRAvg,mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      rw [e396_mellin_energy,e396_mellin_energy,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hc := e396_mellin_profile_dist hX (hT i).1 ((hT i).2.trans hl)
        ((add_le_add le_rfl (hT i).2).trans hL)
        (F:=fun _ : Unit => F i) (G:=fun _ : Unit => G i)
        (fun _ => hF i) (fun _ => hG i) (fun _ => D i) (fun _ => hD i)
        (fun h _ => W i h) (fun h hh _ => hW i h hh) (fun _ => hm i) hη
      simpa only [e396_mellin_profile,e396_mellin_diagonal,Fintype.sum_unique,e396_mellin_energy,
        Pi.sub_apply] using hc


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_flex_return_mean (hX : 0 < X) (hT : ∀ i, (X:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1)
    (hL : Real.log (e396_B X) + 1 ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hl : 1 ≤ L)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : U → ℝ → ℕ → ℂ) (hW : ∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (hη : 0 < η) (φ : ℕ → ℂ) (herr : lowDigitRAvg X (e396_B X)
      (fun n => ‖φ n - e396_flex_profile T D W F n‖) ≤ ε) :
    ∃ Z, e396_MellinSmall X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤
      ε + (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - e396_mellin_truncate S F)) := by
  have hp (i : U) : 0 < T i := (by positivity : 0 < (X:ℝ)⁻¹).trans_le (hT i).1
  refine ⟨_, e396_flex_small hF hl hp hK hS hE D hD W hW hm,?_⟩
  exact (e396_mellin_l1_triangle φ _ _).trans (add_le_add herr
    (e396_flex_profile_dist hX hT hl hL hF (e396_mellin_truncate_L2 S F)
      D (fun i => (hD i).1) W hW hm hη))
end
end
