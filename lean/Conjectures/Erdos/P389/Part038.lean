import Conjectures.Erdos.P389.Part037


            
section
open Polynomial Finset

variable {ι : Type} {w : ι → ℕ} {D H d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.jet_rat {x : E396JetIdx w → ℝ} (hx : E396JetHeight w D H x)
    (hw : ∀ i, w i ≤ d) :
    ∃ P : ι → ℚ[X], (∀ i, (P i).natDegree ≤ w i) ∧
      (∀ i j, ∃ z : ℤ, (z:ℚ) = (D:ℚ)^d * (P i).coeff j ∧ |z| ≤ ((D:ℤ)*H)^d) ∧
      ∀ i t, ((P i).map (algebraMap ℚ ℝ)).eval t = e396_jet_curve w x t i := by
  obtain ⟨z,hz⟩ := hx.numerators (d:=d) (fun j => hw j.1)
  have hD : 0 < D := hx.posD
  let c (j : E396JetIdx w) := (z j : ℚ) / (D:ℚ)^d
  have hc (j : E396JetIdx w) : algebraMap ℚ ℝ (c j) = x j := by
    change (↑(c j):ℝ) = _
    unfold c
    push_cast
    rw [(hz j).1]
    field_simp
  let P (i : ι) := ∑ j : Fin (w i+1), C (c ⟨i,j⟩) * X^j.val
  have hdeg (i : ι) : (P i).natDegree ≤ w i := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  refine ⟨P,hdeg,?_,?_⟩
  · intro i j
    by_cases hj : j ≤ w i
    · let r : Fin (w i+1) := ⟨j,Nat.lt_succ_of_le hj⟩
      have hh : (P i).coeff j = c ⟨i,r⟩ := by
        simp only [P,finsetSum_coeff,coeff_C_mul_X_pow]
        rw [sum_eq_single r]
        · simp [r]
        · intro l _ hl
          exact ite_eq_right (fun he => hl (Fin.ext he.symm))
        · simp
      refine ⟨z ⟨i,r⟩,?_,(hz _).2⟩
      rw [hh]
      unfold c
      field_simp
    · rw [coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt (not_le.mp hj))]
      exact ⟨0,by simp,by simp; positivity⟩
  · intro i t
    simp only [P,Polynomial.map_sum,Polynomial.map_mul,map_C,hc,Polynomial.map_pow,
      map_X,e396_jet_curve,e396_jet_expand]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.rat_coeff_zero {x : ι → ℝ} (hx : E396WHeight w D H x)
    (hw : ∀ i, w i ≤ d) {P : ι → ℚ[X]}
    (he : ∀ i, ((P i).map (algebraMap ℚ ℝ)).eval 0 = x i) :
    ∀ i, ∃ z : ℤ, (z:ℚ) = (D:ℚ)^d * (P i).coeff 0 ∧ |z| ≤ ((D:ℤ)*H)^d := by
  obtain ⟨z,hz⟩ := hx.numerators hw
  intro i
  refine ⟨z i,?_,(hz i).2⟩
  have hh := (hz i).1
  rw [← he i,← coeff_zero_eq_eval_zero,coeff_map] at hh
  change (z i : ℝ) = (D:ℝ)^d * (↑((P i).coeff 0):ℝ) at hh
  exact_mod_cast hh

                                                                    
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.path_gamma_rat {κ α : Type} [Fintype ι] [Fintype κ]
    (G : E396Nil ι) {Φ : κ → (ι → ℝ) → ι → ℝ}
    (hΦ : ∀ i, E396WMap true G.w G.w (Φ i)) (hw : ∀ i, G.w i ≤ d) :
    ∃ M : ℕ, 0 < M ∧ ∀ (D H : ℕ), 0 < D → 0 < H →
      ∀ (j : α → κ) (a b : α → ℕ) (p : α → E396JetIdx G.w → ℝ) (l : List α),
      (∀ i ∈ l, 0 < a i ∧ b i ≤ 2*a i ∧ E396JetHeight G.w D H (p i)) →
      let E := M^l.length*D
      let F := E*(l.map a).prod
      let B := M^l.length*H
      ∃ P : ι → ℚ[X], (∀ i, (P i).natDegree ≤ G.w i) ∧
        (∀ i j, ∃ z : ℤ, (z:ℚ) = (F:ℚ)^d * (P i).coeff j ∧ |z| ≤ ((F:ℤ)*B)^d) ∧
        (∀ i, ∃ z : ℤ, (z:ℚ) = (E:ℚ)^d * (P i).coeff 0 ∧ |z| ≤ ((E:ℤ)*B)^d) ∧
        ∀ i t, ((P i).map (algebraMap ℚ ℝ)).eval t = e396_path_gamma G Φ j a b p l t i := by
  obtain ⟨M,hM,h⟩ := G.path_gamma_bounds (α:=α) hΦ
  refine ⟨M,hM,fun D H hD hH j a b p l hl => ?_⟩
  obtain ⟨⟨z,hz,he⟩,h0⟩ := h D H hD hH j a b p l hl
  obtain ⟨P,hP,hc,hp⟩ := hz.jet_rat hw
  have he' (i t) := (hp i t).trans (congrFun (he t) i)
  exact ⟨P,hP,hc,h0.rat_coeff_zero hw (fun i => he' i 0),he'⟩
end

                 
section
open Polynomial Finset

variable {V A J N κ : Type} [Group N]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    (C : H.Coordinates n k M)

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Coordinates.JetLift
    (Φ : κ → (Fin n → ℝ) → Fin n → ℝ) (D Hgt : ℕ) where
  hΦ : ∀ i, E396WMap true C.group.w C.group.w (Φ i)
  hw : ∀ i, C.group.w i ≤ k
  hM : 0 < M
  upper : ∀ p, C.label p ≤ 2*M
  hD : 0 < D
  hHgt : 0 < Hgt
  j : V → E396LiftLabel A J → κ
  jr : V → E396LiftLabel A J → κ
  γ : V → E396LiftLabel A J → E396JetIdx C.group.w → ℝ
  rev : ∀ x a, G.ok x a → ∀ u, Φ (jr x a) (Φ (j x a) u) = u
  rev' : ∀ x a, G.ok x a → ∀ u, Φ (j x a) (Φ (jr x a) u) = u
  morph : ∀ x a, G.ok x a → ∀ u v, Φ (j x a) (C.group.mul u v) =
    C.group.mul (Φ (j x a) u) (Φ (j x a) v)
  act : ∀ x a, G.ok x a → ∀ u q, e396LiftEval C.coord ((H.edge x a).act u) q =
    Φ (j x a) (e396LiftEval C.coord u ((C.label a.2.1:ℚ)/C.label a.1*q))
  factor : ∀ x a, G.ok x a → ∀ q, e396LiftEval C.coord (H.edge x a).factor q =
    e396_jet_curve C.group.w (γ x a) ((q:ℝ)/C.label a.1)
  height : ∀ x a, G.ok x a → E396JetHeight C.group.w D Hgt (γ x a)

                                                                 
                                                       
inductive E396LiftTransport.EdgeRatio (H : E396LiftTransport G N) (π : A → ℕ) :
    E396LiftAction N → ℕ → ℕ → Prop
  | fwd {x a} (h : G.ok x a) : EdgeRatio H π (H.edge x a) (π a.1) (π a.2.1)
  | rev {x a} (h : G.ok x a) : EdgeRatio H π (H.edge x a).back (π a.2.1) (π a.1)

inductive E396LiftTransport.WordRatio (H : E396LiftTransport G N) (π : A → ℕ) :
    ℕ → E396LiftAction N → ℕ → ℕ → Prop
  | nil : WordRatio H π 0 (E396LiftAction.empty N) 1 1
  | cons {t f g a b c d} (h : H.EdgeRatio π f a b) (i : WordRatio H π t g c d) :
      WordRatio H π (t+1) (f.join g) (a*c) (b*d)

variable {C} {π : A → ℕ} {a b c d s t : ℕ} {f g : E396LiftAction N} {x y : V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.EdgeRatio.back (h : H.EdgeRatio π f a b) :
    H.EdgeRatio π f.back b a := by
  cases h with
  | fwd h => exact .rev h
  | rev h => rw [E396LiftAction.back_back]; exact .fwd h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.EdgeRatio.word (h : H.EdgeRatio π f a b) :
    H.WordRatio π 1 f a b := by
  simpa only [E396LiftAction.join_empty,mul_one] using
    E396LiftTransport.WordRatio.cons h .nil

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.WordRatio.join (h : H.WordRatio π s f a b)
    (h' : H.WordRatio π t g c d) : H.WordRatio π (s+t) (f.join g) (a*c) (b*d) := by
  induction h with
  | nil => rwa [E396LiftAction.empty_join,zero_add,one_mul,one_mul]
  | cons ha hi ih =>
    rw [E396LiftAction.join_assoc,Nat.succ_add,mul_assoc,mul_assoc]
    exact .cons ha ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.WordRatio.back (h : H.WordRatio π s f a b) :
    H.WordRatio π s f.back b a := by
  induction h with
  | nil => rw [E396LiftAction.back_empty]; exact .nil
  | @cons t f g a b c d ha hi ih =>
    rw [E396LiftAction.back_join,mul_comm b d,mul_comm a c]
    exact ih.join ha.back.word

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Link.ratio (π : A → ℕ) (h : H.Link x y f) :
    ∃ a b, H.EdgeRatio π f a b := by
  rcases h with ⟨l,hl,rfl,rfl⟩|⟨l,hl,rfl,rfl⟩
  · exact ⟨_,_,.fwd hl⟩
  exact ⟨_,_,.rev hl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Chain.ratio (π : A → ℕ) (h : H.Chain s x y f) :
    ∃ a b, H.WordRatio π s f a b := by
  induction h with
  | nil => exact ⟨_,_,.nil⟩
  | cons ha hi ih =>
    obtain ⟨a,b,he⟩ := ha.ratio π
    obtain ⟨c,d,hc⟩ := ih
    exact ⟨_,_,.cons he hc⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.pathRatio (H : E396LiftTransport G N) (π : A → ℕ)
    {S : Finset V} {w : E396LiftList A J} (hw : G.walk S x w) :
    H.WordRatio π w.length (H.path x w) (e396LiftPrimeProd π (w.map Prod.fst))
      (e396LiftPrimeProd π (w.map (fun a => a.2.1))) := by
  induction w generalizing x with
  | nil => exact .nil
  | cons a w ih => exact .cons (.fwd hw.2.1) (ih hw.2.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.loopRatio (H : E396LiftTransport G N) (π : A → ℕ)
    {S : Finset V} {w v : E396LiftList A J} (hw : G.walk S x w) (hv : G.walk S x v) :
    H.WordRatio π (w.length+v.length) (H.Loop x w v) (e396LiftNumerator π v w)
      (e396LiftNumerator π w v) := by
  unfold e396LiftNumerator
  rw [mul_comm (e396LiftPrimeProd π (v.map (fun a => a.2.1)))]
  exact (H.pathRatio π hw).join (H.pathRatio π hv).back
end

                  
section
open Polynomial Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    (G : E396Nil ι) {Φ : κ → (ι → ℝ) → ι → ℝ}
    (hΦ : ∀ i, E396WMap true G.w G.w (Φ i))
    {D H k M : ℕ}

include hΦ in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetReverse :
    ∃ L : ℕ, 0 < L ∧ ∀ (D H : ℕ) (u : E396JetIdx G.w → ℝ), E396JetHeight G.w D H u →
      ∀ i, ∃ v, E396JetHeight G.w (L*D) (L*H) v ∧
        ∀ t, e396_jet_curve G.w v t = Φ i (G.inv (e396_jet_curve G.w u t)) := by
  obtain ⟨K,hK,hi⟩ := G.jet_inv_height
  obtain ⟨J,hJ,hj⟩ := E396WMap.jet_height G.pos hΦ
  refine ⟨J*K,Nat.mul_pos hJ hK,fun D H u hu i => ?_⟩
  obtain ⟨y,hy,he⟩ := hi D H u hu
  obtain ⟨v,hv,hv'⟩ := hj i _ _ y hy
  exact ⟨v,by simpa only [mul_assoc] using hv,fun t => by rw [hv',he]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.jetRevRate := (G.jetReverse hΦ).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetRevRate_pos : 0 < G.jetRevRate hΦ := (G.jetReverse hΦ).choose_spec.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396JetAtom (κ : Type) (w : ι → ℕ) where
  j : κ
  a : ℕ
  b : ℕ
  γ : E396JetIdx w → ℝ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetAtom.Good {w : ι → ℕ} (M D H : ℕ) (e : E396JetAtom κ w) : Prop :=
  0 < e.a ∧ e.a ≤ 2*M ∧ e.b ≤ 2*e.a ∧ E396JetHeight w D H e.γ

omit [Fintype ι] [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetAtom.products {w : ι → ℕ} {l : List (E396JetAtom κ w)}
    (hl : ∀ e ∈ l, E396JetAtom.Good M D H e) :
    0 < (l.map E396JetAtom.a).prod ∧ (l.map E396JetAtom.a).prod ≤ (2*M)^l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨hp,hu⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    obtain ⟨ha,hb,_⟩ := hl e (by simp)
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact ⟨Nat.mul_pos ha hp,Nat.mul_le_mul hb hu⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetAtoms (hw : ∀ i, G.w i ≤ k) :
    ∃ K : ℕ, 0 < K ∧ ∀ (M D H : ℕ), 0 < D → 0 < H →
      ∀ l : List (E396JetAtom κ G.w),
        (∀ e ∈ l, E396JetAtom.Good M (G.jetRevRate hΦ*D) (G.jetRevRate hΦ*H) e) →
      let E := K^l.length*D
      let F := E*(l.map E396JetAtom.a).prod
      let B := K^l.length*H
      ∃ P : ι → ℚ[X], (∀ i, (P i).natDegree ≤ G.w i) ∧
        (∀ i j, ∃ z : ℤ, (z:ℚ) = (F:ℚ)^k * (P i).coeff j ∧ |z| ≤ ((F:ℤ)*B)^k) ∧
        (∀ i, ∃ z : ℤ, (z:ℚ) = (E:ℚ)^k * (P i).coeff 0 ∧ |z| ≤ ((E:ℤ)*B)^k) ∧
        ∀ i t, ((P i).map (algebraMap ℚ ℝ)).eval t =
          e396_path_gamma G Φ E396JetAtom.j E396JetAtom.a E396JetAtom.b E396JetAtom.γ l t i := by
  obtain ⟨J,hJ,h⟩ := G.path_gamma_rat (α:=E396JetAtom κ G.w) hΦ hw
  let L := G.jetRevRate hΦ
  have hL : 0 < L := G.jetRevRate_pos hΦ
  refine ⟨J*L,Nat.mul_pos hJ hL,fun M D H hD hH l hl => ?_⟩
  have hb (e : E396JetAtom κ G.w) (he : e ∈ l) : 0 < e.a ∧ e.b ≤ 2*e.a ∧
      E396JetHeight G.w (L^l.length*D) (L^l.length*H) e.γ := by
    obtain ⟨ha,_,hb,hc⟩ := hl e he
    have ht : 0 < l.length := List.length_pos_of_mem he
    have hd : L ∣ L^l.length := dvd_pow_self _ ht.ne'
    exact ⟨ha,hb,hc.mono (by positivity) (mul_dvd_mul hd dvd_rfl)
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos hL _) hd))⟩
  simpa only [mul_pow (a:=J) (b:=L),mul_assoc J,
    mul_assoc (J^l.length) (L^l.length)] using
    h _ _ (by positivity : 0 < L^l.length*D) (by positivity : 0 < L^l.length*H)
      E396JetAtom.j E396JetAtom.a E396JetAtom.b E396JetAtom.γ l hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.jetRate (hw : ∀ i, G.w i ≤ k) := (G.jetAtoms hΦ hw).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetRate_pos (hw : ∀ i, G.w i ≤ k) : 0 < G.jetRate hΦ hw :=
  (G.jetAtoms hΦ hw).choose_spec.1
end

                 
section
open Polynomial Finset

variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.revAct {l : E396LiftLabel A J}
    (hl : G.ok x l) (u : N) (q : ℚ) :
    e396LiftEval C.coord ((H.edge x l).back.act u) q =
      Φ (R.jr x l) (e396LiftEval C.coord u ((C.label l.1:ℚ)/C.label l.2.1*q)) := by
  have ha := (C.primes l.1).1.pos
  have hb := (C.primes l.2.1).1.pos
  have h := R.act x l hl ((H.edge x l).act.symm u) ((C.label l.1:ℚ)/C.label l.2.1*q)
  rw [MulEquiv.apply_symm_apply,show (C.label l.2.1:ℚ)/C.label l.1 *
    ((C.label l.1:ℚ)/C.label l.2.1*q) = q by field_simp] at h
  rw [h,R.rev x l hl]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.oneAtom (hf : H.EdgeRatio C.label f a b) :
    let L := C.group.jetRevRate R.hΦ
    ∃ e : E396JetAtom κ C.group.w, e.a = a ∧ e.b = b ∧
      e.Good M (L*D) (L*Hgt) ∧
      (∀ u q, e396LiftEval C.coord (f.act u) q =
        Φ e.j (e396LiftEval C.coord u ((e.b:ℚ)/e.a*q))) ∧
      ∀ q : ℚ, e396LiftEval C.coord f.factor q =
        e396_jet_curve C.group.w e.γ ((1/(e.a:ℝ))*q) := by
  intro L
  have hL : 0 < L := C.group.jetRevRate_pos R.hΦ
  have hub (a b : A) := (R.upper b).trans (Nat.mul_le_mul_left 2 (C.primes a).2)
  cases hf with
  | @fwd x l hl =>
    refine ⟨⟨R.j x l,_,_,R.γ x l⟩,rfl,rfl,?_,R.act x l hl,?_⟩
    · exact ⟨(C.primes _).1.pos,R.upper _,hub _ _,(R.height x l hl).mono
        (Nat.mul_pos hL R.hD) (dvd_mul_left _ _) (Nat.le_mul_of_pos_left Hgt hL)⟩
    intro q
    rw [R.factor x l hl]
    simp only [div_eq_inv_mul,mul_one]
  | @rev x l hl =>
    obtain ⟨p,hp,he⟩ := (C.group.jetReverse R.hΦ).choose_spec.2 _ _ _
      (R.height x l hl) (R.jr x l)
    refine ⟨⟨R.jr x l,_,_,p⟩,rfl,rfl,?_,R.revAct hl,?_⟩
    · exact ⟨(C.primes _).1.pos,R.upper _,hub _ _,hp⟩
    intro q
    have ha := (C.primes l.1).1.pos
    have hb := (C.primes l.2.1).1.pos
    change e396LiftEval C.coord ((H.edge x l).back.act ((H.edge x l).factor⁻¹)) q =
      e396_jet_curve C.group.w p ((1/(C.label l.2.1:ℝ))*q)
    rw [R.revAct hl,C.inv,R.factor x l hl,he]
    push_cast
    rw [show (C.label l.1 / (C.label l.2.1:ℝ) * q) / C.label l.1 =
      (1 / (C.label l.2.1:ℝ)) * q by field_simp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.pack (hf : H.WordRatio C.label s f a b) :
    let L := C.group.jetRevRate R.hΦ
    ∃ l : List (E396JetAtom κ C.group.w), l.length = s ∧ (l.map E396JetAtom.a).prod = a ∧
      (∀ e ∈ l, E396JetAtom.Good M (L*D) (L*Hgt) e) ∧
      ∀ q : ℚ, e396LiftEval C.coord f.factor q = e396_path_gamma C.group Φ E396JetAtom.j
        E396JetAtom.a E396JetAtom.b E396JetAtom.γ l (q:ℝ) := by
  induction hf with
  | nil => exact ⟨[],rfl,rfl,by simp,fun q => C.one q⟩
  | @cons t f g a b c d h i ih =>
    obtain ⟨e,he,_,h₁,h₂,h₃⟩ := R.oneAtom h
    obtain ⟨l,hl,hl',hl'',h₄⟩ := ih
    refine ⟨e::l,by simp [hl],by simp [he,hl'],?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h₁
      exact hl'' _ hr
    intro q
    change e396LiftEval C.coord (f.act g.factor * f.factor) q = _
    rw [C.mul,h₂,h₃,h₄,e396_path_gamma]
    push_cast
    rfl
end

                   
section
open Polynomial Finset

variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.JetLift.rate :=
  C.group.jetRate R.hΦ R.hw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.rate_pos : 0 < R.rate :=
  C.group.jetRate_pos R.hΦ R.hw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.wordRat (hf : H.WordRatio C.label s f a b) :
    0 < a ∧ a ≤ (2*M)^s ∧
    let E := R.rate^s*D
    let F := E*a
    let B := R.rate^s*Hgt
    (∀ i j, ∃ z : ℤ, (z:ℚ) = (F:ℚ)^k * (C.coord f.factor i).coeff j ∧
      |z| ≤ ((F:ℤ)*B)^k) ∧
    (∀ i, ∃ z : ℤ, (z:ℚ) = (E:ℚ)^k * (C.coord f.factor i).coeff 0 ∧
      |z| ≤ ((E:ℤ)*B)^k) := by
  obtain ⟨l,hl,ha,hg,he⟩ := R.pack hf
  obtain ⟨hp,hu⟩ := E396JetAtom.products hg
  rw [ha] at hp
  rw [ha,hl] at hu
  obtain ⟨P,_,hc,hz,he'⟩ := (C.group.jetAtoms R.hΦ R.hw).choose_spec.2 M D Hgt
    R.hD R.hHgt l hg
  have hP : P = C.coord f.factor := by
    funext i
    apply Polynomial.funext
    intro q
    have hh : (↑((P i).eval q):ℝ) = e396LiftEval C.coord f.factor q i := by
      rw [he q,← he' i (q:ℝ)]
      exact (eval_map_apply (p:=P i) (algebraMap ℚ ℝ) q).symm
    exact_mod_cast (show (↑((P i).eval q):ℝ) = ↑((C.coord f.factor i).eval q) from hh)
  rw [hP,hl,ha] at hc
  rw [hP,hl] at hz
  exact ⟨hp,hu,hc,hz⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.chainRat (hf : H.Chain s x y f) :
    ∃ a : ℕ, 0 < a ∧ a ≤ (2*M)^s ∧
    let E := R.rate^s*D
    let F := E*a
    let B := R.rate^s*Hgt
    (∀ i j, ∃ z : ℤ, (z:ℚ) = (F:ℚ)^k * (C.coord f.factor i).coeff j ∧
      |z| ≤ ((F:ℤ)*B)^k) ∧
    (∀ i, ∃ z : ℤ, (z:ℚ) = (E:ℚ)^k * (C.coord f.factor i).coeff 0 ∧
      |z| ≤ ((E:ℤ)*B)^k) := by
  obtain ⟨a,b,h⟩ := hf.ratio C.label
  exact ⟨a,R.wordRat h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.pathRat (x : V)
    {S : Finset V} {w : E396LiftList A J} (hw : G.walk S x w) :
    let a := e396LiftPrimeProd C.label (w.map Prod.fst)
    let s := w.length
    0 < a ∧ a ≤ (2*M)^s ∧
    let E := R.rate^s*D
    let F := E*a
    let B := R.rate^s*Hgt
    (∀ i j, ∃ z : ℤ, (z:ℚ) = (F:ℚ)^k * (C.coord (H.path x w).factor i).coeff j ∧
      |z| ≤ ((F:ℤ)*B)^k) ∧
    (∀ i, ∃ z : ℤ, (z:ℚ) = (E:ℚ)^k * (C.coord (H.path x w).factor i).coeff 0 ∧
      |z| ≤ ((E:ℤ)*B)^k) :=
  R.wordRat (H.pathRatio C.label hw)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.loopRat (x : V)
    {S : Finset V} {w v : E396LiftList A J} (hw : G.walk S x w) (hv : G.walk S x v) :
    let a := e396LiftNumerator C.label v w
    let s := w.length+v.length
    0 < a ∧ a ≤ (2*M)^s ∧
    let E := R.rate^s*D
    let F := E*a
    let B := R.rate^s*Hgt
    (∀ i j, ∃ z : ℤ, (z:ℚ) = (F:ℚ)^k * (C.coord (H.Loop x w v).factor i).coeff j ∧
      |z| ≤ ((F:ℤ)*B)^k) ∧
    (∀ i, ∃ z : ℤ, (z:ℚ) = (E:ℚ)^k * (C.coord (H.Loop x w v).factor i).coeff 0 ∧
      |z| ≤ ((E:ℤ)*B)^k) :=
  R.wordRat (H.loopRatio C.label hw hv)
end

                 
section
                                                                   
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetCost (μ n k t : ℕ) := μ^((16+(4*k+5)*n)*t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_le {μ n k Q : ℕ} (h : μ^((16+(4*k+5)*n)*2048) ≤ Q) (t : ℕ) :
    (e396JetCost μ n k t)^2048 ≤ Q^t := by
  unfold e396JetCost
  rw [← pow_mul,mul_right_comm,pow_mul]
  exact Nat.pow_le_pow_left h _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetDen (r D k t : ℕ) := (r^(3*t)*D)^k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetError (a t : ℕ) := 2*a^(3*t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetCells (r D a k t : ℕ) := e396JetDen r D k t * e396JetError a t + 1

variable {μ t k j l a b c r D P L U M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_mul (ha : a ≤ μ^(j*t)) (hb : b ≤ μ^(l*t)) :
    a*b ≤ μ^((j+l)*t) := by
  rw [add_mul,pow_add]
  exact Nat.mul_le_mul ha hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_pow (ha : a ≤ μ^(j*t)) (k : ℕ) :
    a^k ≤ μ^(j*k*t) := by
  rw [mul_right_comm,pow_mul]
  exact Nat.pow_le_pow_left ha _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_plus (hm : 2 ≤ μ) (ht : 0 < t) (ha : a ≤ μ^(j*t)) :
    a+1 ≤ μ^((j+1)*t) := by
  apply Nat.succ_le_of_lt
  exact ha.trans_lt (pow_lt_pow_right₀ (by omega : 1 < μ)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) ht))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_base (ht : 0 < t) (ha : a ≤ μ) :
    a ≤ μ^(1*t) := by
  rw [one_mul]
  exact ha.trans (Nat.le_self_pow ht.ne' _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_tags (hm : 2 ≤ μ) (ht : 0 < t)
    (hP : P ≤ μ) (hL : L ≤ μ) (hU : U ≤ μ) :
    P * (6*L*t+1) * (U^(6*t)+1) ≤ μ^(16*t) := by
  have h₁ : 6 ≤ μ^(3*t) :=
    (by decide : 6 ≤ 2^3).trans ((Nat.pow_le_pow_left hm _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ ht)))
  have h₂ : t ≤ μ^(1*t) := by
    rw [one_mul]
    exact (Nat.lt_two_pow_self (n:=t)).le.trans (Nat.pow_le_pow_left hm t)
  have h₃ := e396JetCost_plus hm ht
    (e396JetCost_mul (e396JetCost_mul h₁ (e396JetCost_base ht hL)) h₂)
  have h₄ := e396JetCost_plus hm ht (Nat.pow_le_pow_left hU (6*t))
  exact (e396JetCost_mul (e396JetCost_mul (e396JetCost_base ht hP) h₃) h₄).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by decide)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_cells (hm : 2 ≤ μ) (ht : 0 < t)
    (hr : r ≤ μ) (hD : D ≤ μ) (ha : a ≤ μ) (k : ℕ) :
    e396JetCells r D a k t ≤ μ^((4*k+5)*t) := by
  have h₁ := e396JetCost_mul (Nat.pow_le_pow_left hr (3*t)) (e396JetCost_base ht hD)
  have h₂ := e396JetCost_mul (e396JetCost_base ht hm) (Nat.pow_le_pow_left ha (3*t))
  exact e396JetCost_plus hm ht (e396JetCost_mul (e396JetCost_pow h₁ k) h₂)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_budget (hm : 2 ≤ μ) (ht : 0 < t)
    (hP : P ≤ μ) (hL : L ≤ μ) (hU : U ≤ μ)
    (hr : r ≤ μ) (hD : D ≤ μ) (ha : a ≤ μ) (k n : ℕ) :
    P * (6*L*t+1) * (U^(6*t)+1) * (e396JetCells r D a k t)^n ≤ e396JetCost μ n k t :=
  e396JetCost_mul (e396JetCost_tags hm ht hP hL hU)
    (e396JetCost_pow (e396JetCost_cells hm ht hr hD ha k) n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_size (hm : 2 ≤ M) (ht : 0 < t) (ha : a ≤ M) (k : ℕ) :
    2^k * e396JetError a t < M^((10*k+5)*t) := by
  have h₁ := e396JetCost_pow (e396JetCost_base ht hm) k
  have h₂ := e396JetCost_mul (e396JetCost_base ht hm) (Nat.pow_le_pow_left ha (3*t))
  exact (e396JetCost_mul h₁ h₂).trans_lt (pow_lt_pow_right₀ (by omega : 1 < M)
    (Nat.mul_lt_mul_of_pos_right (by omega) ht))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_denom (hm : 2 ≤ M) (ht : 0 < t) (hr : r ≤ M) (hD : D ≤ M)
    {s : ℕ} (hs : s ≤ 3*t) (hb : b ≤ (2*M)^s) (k : ℕ) :
    (r^s*D*b)^k ≤ M^((10*k+5)*t) := by
  have h₁ := e396JetCost_mul ((Nat.pow_le_pow_left hr _).trans
    (Nat.pow_le_pow_right (by omega) hs)) (e396JetCost_base ht hD)
  have h₂ : 2*M ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
  have h₃ : b ≤ M^(6*t) := by
    refine hb.trans ((Nat.pow_le_pow_left h₂ s).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (e396JetCost_pow (e396JetCost_mul h₁ h₃) k).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
end

                   
section
variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

variable {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.zero (hf : H.Chain s x y f)
    (hs : s ≤ 3*t) (i : Fin n) : ∃ z : ℤ,
      (z:ℚ) = (e396JetDen R.rate D k t:ℚ) * (C.coord f.factor i).coeff 0 := by
  obtain ⟨_,_,_,_,hz⟩ := R.chainRat hf
  obtain ⟨z,hz,_⟩ := hz i
  have hd : (R.rate^s*D)^k ∣ e396JetDen R.rate D k t :=
    pow_dvd_pow_of_dvd (mul_dvd_mul (pow_dvd_pow _ hs) dvd_rfl) k
  obtain ⟨b,hb⟩ := hd
  refine ⟨z*b,?_⟩
  rw [hb]
  push_cast at hz ⊢
  rw [hz]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.clear (hm : 2 ≤ M)
    (hr : R.rate ≤ M) (hD : D ≤ M) (hf : H.Chain s x y f)
    (ht : 0 < t) (hs : s ≤ 3*t) (i : Fin n) :
    ∃ B : ℕ, 0 < B ∧ B ≤ M^((10*k+5)*t) ∧ ∀ j : ℕ, ∃ z : ℤ,
      (z:ℚ) = B * (C.coord f.factor i).coeff j := by
  obtain ⟨a,ha,ha',hc,_⟩ := R.chainRat hf
  refine ⟨(R.rate^s*D*a)^k,pow_pos (Nat.mul_pos
    (Nat.mul_pos (pow_pos R.rate_pos _) R.hD) ha) _,e396JetCost_denom hm ht hr hD hs ha' k,?_⟩
  intro j
  obtain ⟨z,hz,_⟩ := hc i j
  exact ⟨z,by rw [Nat.cast_pow]; exact hz⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetCost_positive {r a : ℕ} (hr : 0 < r) (hd : 0 < D) (k t : ℕ) :
    0 < e396JetDen r D k t ∧ 0 ≤ (e396JetError a t:ℚ) ∧
      (e396JetDen r D k t:ℚ) * e396JetError a t < e396JetCells r D a k t := by
  refine ⟨by unfold e396JetDen; positivity,by positivity,?_⟩
  exact_mod_cast (Nat.lt_succ_self (e396JetDen r D k t * e396JetError a t))
end

                 
section
open Finset

variable {ι κ μ : Type} {w : ι → ℕ} {v : κ → ℕ} {rat : Bool} {F : (ι → ℝ) → κ → ℝ}
    {H B : ℝ} {x : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wsize.mono (hx : e396_wsize w H x) (hH : 0 ≤ H) (h : H ≤ B) :
    e396_wsize w B x := fun i => (hx i).trans (pow_le_pow_left₀ hH h _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wsize.zero (w : ι → ℕ) (hH : 0 ≤ H) : e396_wsize w H 0 :=
  fun i => by simp only [Pi.zero_apply,abs_zero]; exact pow_nonneg hH _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.arch_bound [Fintype κ] (hF : E396WMap rat w v F) (hv : ∀ i, 0 < v i) :
    ∃ L : ℕ, 0 < L ∧ ∀ H : ℝ, 1 ≤ H → ∀ x, e396_wsize w H x →
      e396_wsize v ((L:ℝ)*H) (F x) := by
  choose L hL he using fun i => (hF i).arch
  let K := ∏ i, L i
  have hK : 0 < K := prod_pos fun i _ => hL i
  refine ⟨K,hK,fun H hH x hx i => ?_⟩
  have hk : L i ≤ K := Nat.le_of_dvd hK (dvd_prod_of_mem _ (mem_univ i))
  refine (he i H hH x hx).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.trans (Nat.le_self_pow (hv i).ne' K))
    (pow_nonneg (by linarith only [hH]) _)

variable [Fintype ι] [Fintype μ] (G : E396Nil ι)
    {Φ : μ → (ι → ℝ) → ι → ℝ} (hΦ : ∀ i, E396WMap true G.w G.w (Φ i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.ArchControl (G : E396Nil ι) (Φ : μ → (ι → ℝ) → ι → ℝ)
    (L : ℕ) : Prop where
  pos : 0 < L
  mul : ∀ H : ℝ, 1 ≤ H → ∀ x y, e396_wsize G.w H x → e396_wsize G.w H y →
    e396_wsize G.w ((L:ℝ)*H) (G.mul x y)
  inv : ∀ H : ℝ, 1 ≤ H → ∀ x, e396_wsize G.w H x → e396_wsize G.w ((L:ℝ)*H) (G.inv x)
  map : ∀ i H, 1 ≤ H → ∀ x, e396_wsize G.w H x → e396_wsize G.w ((L:ℝ)*H) (Φ i x)

include hΦ in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.arch_control : ∃ L, G.ArchControl Φ L := by
  obtain ⟨U,hU,hu⟩ := G.mul_poly.arch_bound G.pos
  obtain ⟨J,hJ,hj⟩ := G.inv_poly.arch_bound G.pos
  choose P hP hp using fun i => (hΦ i).arch_bound G.pos
  let K := ∏ i, P i
  have hK : 0 < K := prod_pos fun i _ => hP i
  let L := U*J*K
  have hL : 0 < L := by unfold L; positivity
  have mono {H : ℝ} {x : ι → ℝ} {c : ℕ} (hc : c ∣ L) (h : 1 ≤ H)
      (hx : e396_wsize G.w ((c:ℝ)*H) x) : e396_wsize G.w ((L:ℝ)*H) x := by
    have h' : 0 ≤ H := zero_le_one.trans h
    exact hx.mono (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hL hc) h')
  refine ⟨L,hL,?_,?_,?_⟩
  · intro H h x y hx hy
    exact mono ((dvd_mul_right U J).trans (dvd_mul_right _ K)) h
      (hu H h (Sum.elim x y) (by rintro (i|i); exact hx i; exact hy i))
  · intro H h x hx
    exact mono ((dvd_mul_left J U).trans (dvd_mul_right _ K)) h (hj H h x hx)
  · intro i H h x hx
    exact mono ((dvd_prod_of_mem P (mem_univ i)).trans (dvd_mul_left K (U*J))) h
      (hp i H h x hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.jetArchRate := (G.arch_control hΦ).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetArchControl : G.ArchControl Φ (G.jetArchRate hΦ) :=
  (G.arch_control hΦ).choose_spec
end

               
section
open Polynomial Finset

variable {ι κ : Type} {w : ι → ℕ} {v : κ → ℕ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396RJCurve (P : ι → ℚ[X]) (t : ℚ) (i : ι) : ℝ := ((P i).eval t : ℚ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396RJCurve_ext {P Q : ι → ℚ[X]} (h : ∀ t, e396RJCurve P t = e396RJCurve Q t) :
    P = Q := by
  funext i
  apply Polynomial.funext
  intro t
  exact Rat.cast_injective (α:=ℝ) (congrFun (h t) i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.rjet {f : (ι → ℝ) → ℝ} (hf : E396RPoly w d f) (P : ι → ℚ[X])
    (hd : ∀ i, (P i).natDegree ≤ w i) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d ∧
      ∀ t : ℚ, (↑(Q.eval t) : ℝ) = f (e396RJCurve P t) := by
  induction hf with
  | const a ha =>
    obtain ⟨q,rfl⟩ := ha rfl
    exact ⟨C q,by simp,fun _ => by simp⟩
  | var i => exact ⟨P i,hd i,fun _ => rfl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨Q,hQ,hq⟩ := h₁
    obtain ⟨R,hR,hr⟩ := h₂
    exact ⟨Q+R,(natDegree_add_le _ _).trans (max_le hQ hR),
      fun t => by simp only [eval_add,Rat.cast_add,hq,hr]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨Q,hQ,hq⟩ := h₁
    obtain ⟨R,hR,hr⟩ := h₂
    exact ⟨Q*R,natDegree_mul_le.trans (Nat.add_le_add hQ hR),
      fun t => by simp only [eval_mul,Rat.cast_mul,hq,hr]⟩
  | mono _ h h₁ =>
    obtain ⟨Q,hQ,hq⟩ := h₁
    exact ⟨Q,hQ.trans h,hq⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.rjet {F : (ι → ℝ) → κ → ℝ} (hF : E396WMap true w v F) (P : ι → ℚ[X])
    (hd : ∀ i, (P i).natDegree ≤ w i) :
    ∃ Q : κ → ℚ[X], (∀ i, (Q i).natDegree ≤ v i) ∧
      ∀ t : ℚ, e396RJCurve Q t = F (e396RJCurve P t) := by
  choose Q hQ he using fun i => (hF i).rjet P hd
  exact ⟨Q,hQ,fun t => funext fun i => he i t⟩

                                                                           
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJets (G : E396Nil ι) (N : Type) [Group N] where
  coord : N → ι → ℚ[X]
  sep : Function.Injective coord
  degree : ∀ z i, (coord z i).natDegree ≤ G.w i
  full : ∀ P : ι → ℚ[X], (∀ i, (P i).natDegree ≤ G.w i) → ∃ z, coord z = P
  one : ∀ t, e396RJCurve (coord 1) t = 0
  mul : ∀ x y t, e396RJCurve (coord (x*y)) t =
    G.mul (e396RJCurve (coord x) t) (e396RJCurve (coord y) t)
  inv : ∀ x t, e396RJCurve (coord x⁻¹) t = G.inv (e396RJCurve (coord x) t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjets (G : E396Nil ι) : ∃ (N : Type) (_ : Group N), Nonempty (G.RJets N) := by
  let N := {P : ι → ℚ[X] // ∀ i, (P i).natDegree ≤ G.w i}
  let c : N → ι → ℚ[X] := Subtype.val
  let z : N := ⟨0,fun _ => by simp⟩
  have hz (t : ℚ) : e396RJCurve (c z) t = 0 := by
    funext i
    simp [e396RJCurve,c,z]
  have hmu (x y : N) : ∃ u : N, ∀ t : ℚ, e396RJCurve (c u) t =
      G.mul (e396RJCurve (c x) t) (e396RJCurve (c y) t) := by
    obtain ⟨P,hP,h⟩ := G.mul_poly.rjet (Sum.elim (c x) (c y))
      (by rintro (i|i); exact x.property i; exact y.property i)
    exact ⟨⟨P,hP⟩,h⟩
  have hin (x : N) : ∃ u : N, ∀ t : ℚ, e396RJCurve (c u) t =
      G.inv (e396RJCurve (c x) t) := by
    obtain ⟨P,hP,h⟩ := G.inv_poly.rjet (c x) x.property
    exact ⟨⟨P,hP⟩,h⟩
  choose mu hm using hmu
  choose ri hi using hin
  have ext (x y : N) (h : ∀ t, e396RJCurve (c x) t = e396RJCurve (c y) t) :
      x = y := Subtype.ext (e396RJCurve_ext h)
  letI : Group N :=
    { mul := mu
      one := z
      inv := ri
      mul_assoc := fun x y w => ext (mu (mu x y) w) (mu x (mu y w))
        (fun t => by rw [hm,hm,hm,hm,G.assoc])
      one_mul := fun x => ext (mu z x) x (fun t => by rw [hm,hz,G.zero_mul])
      mul_one := fun x => ext (mu x z) x (fun t => by rw [hm,hz,G.mul_zero])
      inv_mul_cancel := fun x => ext (mu (ri x) x) z (fun t => by rw [hm,hi,hz,G.inv_mul]) }
  exact ⟨N,inferInstance,⟨c,Subtype.val_injective,fun x => x.property,
    fun P hP => ⟨⟨P,hP⟩,rfl⟩,hz,hm,hi⟩⟩
end

               
section
open Finset Polynomial
noncomputable section

variable {ι κ N : Type} [Group N] {w : ι → ℕ} {v : κ → ℕ} {G : E396Nil ι}
    (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rjet_expand_coeff (x : E396JetIdx w → ℝ) (j : E396JetIdx w) :
    (e396_jet_expand w x j.1).coeff j.2.val = x j := by
  simp only [e396_jet_expand,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single j.2]
  · simp
  · intro l _ hl
    exact ite_eq_right (fun he => hl (Fin.ext he.symm))
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rjet_curve_ext {x y : E396JetIdx w → ℝ}
    (h : ∀ t : ℚ, e396_jet_curve w x t = e396_jet_curve w y t) : x = y := by
  funext j
  have he : e396_jet_expand w x j.1 = e396_jet_expand w y j.1 := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (Rat.cast_injective (α:=ℝ))).mono ?_)
    rintro _ ⟨t,rfl⟩
    exact congrFun (h t) j.1
  rw [← e396_rjet_expand_coeff x j,he,e396_rjet_expand_coeff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.curve (z : N) : ℚ → ι → ℝ := e396RJCurve (R.coord z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.jet (z : N) (j : E396JetIdx G.w) : ℝ :=
  ↑((R.coord z j.1).coeff j.2.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.ext {x y : N} (h : ∀ t : ℚ, R.curve x t = R.curve y t) : x = y :=
  R.sep (e396RJCurve_ext h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.curve_one (t : ℚ) : R.curve 1 t = 0 := R.one t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.curve_mul (x y : N) (t : ℚ) :
    R.curve (x*y) t = G.mul (R.curve x t) (R.curve y t) := R.mul x y t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.curve_inv (x : N) (t : ℚ) :
    R.curve x⁻¹ t = G.inv (R.curve x t) := R.inv x t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.coord_one (i : ι) : R.coord 1 i = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_zero]
  have h := congrFun (R.one t) i
  simp only [e396RJCurve,Pi.zero_apply] at h
  exact_mod_cast h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.jet_one : R.jet 1 = 0 := by
  funext j
  simp [jet,R.coord_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.expand_jet (z : N) (i : ι) :
    e396_jet_expand G.w (R.jet z) i = (R.coord z i).map (algebraMap ℚ ℝ) := by
  apply Polynomial.funext
  intro t
  let P := fun i => (R.coord z i).map (algebraMap ℚ ℝ)
  have he : R.jet z = (fun j : E396JetIdx G.w => (P j.1).coeff j.2.val) := by
    funext j
    dsimp only [P]
    rw [coeff_map]
    rfl
  rw [he]
  exact e396_jet_expand_truncate G.w P
    (fun l => natDegree_map_le.trans (R.degree z l)) i t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.curve_jet (z : N) (t : ℚ) :
    e396_jet_curve G.w (R.jet z) t = R.curve z t := by
  funext i
  rw [e396_jet_curve,R.expand_jet]
  exact (eval_map_apply (p:=R.coord z i) (algebraMap ℚ ℝ) t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.jet_inj : Function.Injective R.jet := by
  intro x y he
  apply R.ext
  intro t
  rw [← R.curve_jet,← R.curve_jet,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.jet_full (x : E396JetIdx G.w → ℚ) :
    ∃ z, R.jet z = fun j => (x j:ℝ) := by
  let P (i : ι) := ∑ j : Fin (G.w i+1), C (x ⟨i,j⟩) * X^j.val
  have hd (i : ι) : (P i).natDegree ≤ G.w i := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  obtain ⟨z,hz⟩ := R.full P hd
  refine ⟨z,?_⟩
  apply e396_rjet_curve_ext
  intro t
  funext i
  rw [e396_jet_curve,R.expand_jet,hz]
  simp only [P,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
    map_X,e396_jet_curve,e396_jet_expand]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.jet_of_height {D H : ℕ} {x : E396JetIdx G.w → ℝ}
    (hx : E396JetHeight G.w D H x) : ∃ z, R.jet z = x := by
  choose q hq using fun j => (hx.den j).rational (pow_pos hx.posD _)
  obtain ⟨z,hz⟩ := R.jet_full q
  exact ⟨z,hz.trans (funext hq)⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.can_scale (r : ℚ) (z : N) :
    ∃ y, R.coord y = fun i => (R.coord z i).comp (C r * X) := by
  apply R.full
  intro i
  rw [natDegree_comp]
  have hc : (C r * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  simpa only [Nat.mul_one] using Nat.mul_le_mul (R.degree z i) hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.scale (r : ℚ) (z : N) : N := (R.can_scale r z).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.coord_scale (r : ℚ) (z : N) (i : ι) :
    R.coord (R.scale r z) i = (R.coord z i).comp (C r * X) :=
  congrFun (R.can_scale r z).choose_spec i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.curve_scale (r : ℚ) (z : N) (t : ℚ) :
    R.curve (R.scale r z) t = R.curve z (r*t) := by
  funext i
  simp only [curve,e396RJCurve,R.coord_scale,eval_comp,eval_mul,eval_C,eval_X]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.coeff_scale (r : ℚ) (z : N) (i : ι) (j : ℕ) :
    (R.coord (R.scale r z) i).coeff j = (R.coord z i).coeff j * r^j := by
  rw [R.coord_scale,comp_C_mul_X_coeff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.scale_one (z : N) : R.scale 1 z = z := by
  apply R.ext
  intro t
  rw [R.curve_scale,one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.scale_comp (r s : ℚ) (z : N) :
    R.scale r (R.scale s z) = R.scale (r*s) z := by
  apply R.ext
  intro t
  rw [R.curve_scale,R.curve_scale,R.curve_scale,mul_comm r s,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.scale_mu (r : ℚ) (x y : N) :
    R.scale r (x*y) = R.scale r x * R.scale r y := by
  apply R.ext
  intro t
  rw [R.curve_scale,R.curve_mul,R.curve_mul,R.curve_scale,R.curve_scale]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.clip : N →* N where
  toFun := R.scale 0
  map_mul' := R.scale_mu 0
  map_one' := R.ext (fun t => by rw [R.curve_scale,R.curve_one,R.curve_one])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.curve_clip (z : N) (t : ℚ) :
    R.curve (R.clip z) t = R.curve z 0 := by
  change R.curve (R.scale 0 z) t = _
  rw [R.curve_scale,show (0:ℚ)*t = 0 by simp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.clip_idem (z : N) : R.clip (R.clip z) = R.clip z := by
  apply R.ext
  intro t
  rw [R.curve_clip,R.curve_clip,R.curve_clip]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.clip_iff (z : N) : R.clip z = 1 ↔ R.curve z 0 = 0 := by
  refine ⟨fun h => ?_,fun h => R.ext (fun t => ?_)⟩
  · rw [← R.curve_clip z 0,h,R.curve_one]
  rw [R.curve_clip,h,R.curve_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.dilation : ℚˣ →* MulAut N where
  toFun := fun r =>
    { toFun := R.scale (r:ℚ)
      invFun := R.scale (↑r⁻¹:ℚ)
      left_inv := fun z => by rw [R.scale_comp,Units.inv_mul,R.scale_one]
      right_inv := fun z => by rw [R.scale_comp,Units.mul_inv,R.scale_one]
      map_mul' := R.scale_mu (r:ℚ) }
  map_one' := by
    ext z
    exact R.scale_one z
  map_mul' := fun r s => by
    ext z
    exact (R.scale_comp (r:ℚ) (s:ℚ) z).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.dilate (r : ℚˣ) (z : N) : R.dilation r z = R.scale (r:ℚ) z := rfl
end
end

                  
section
open Finset Polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.jet_dense {ι N : Type} [Group N] {G : E396Nil ι}
    (S : G.RJets N) : DenseRange S.jet := by
  have hd : DenseRange (fun x : E396JetIdx G.w → ℚ => fun j => (x j:ℝ)) :=
    DenseRange.piMap (X:=fun _ => ℚ) (Y:=fun _ => ℝ)
      (f:=fun _ x => (x:ℝ)) (fun _ => Rat.denseRange_cast)
  refine hd.mono ?_
  rintro _ ⟨x,rfl⟩
  exact S.jet_full x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jet_curve_continuous {ι : Type} (w : ι → ℕ) (q : ℝ) :
    Continuous (fun x => e396_jet_curve w x q) := by
  apply continuous_pi
  intro i
  simp only [e396_jet_curve,e396_jet_expand,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact continuous_finsetSum _ (fun j _ => (continuous_apply _).mul continuous_const)

variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.ratio (C : H.Coordinates n k M)
    (a : E396LiftLabel A J) := (C.label a.2.1:ℚ)/C.label a.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.ratio_ne_zero (C : H.Coordinates n k M)
    (a : E396LiftLabel A J) : C.ratio a ≠ 0 :=
  div_ne_zero (by exact_mod_cast (C.primes _).1.ne_zero)
    (by exact_mod_cast (C.primes _).1.ne_zero)

                                                                      
                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Coordinates.JetLift.Errors (K : ℕ) where
  pos : 0 < K
  jets : C.group.RJets N
  coord : jets.coord = C.coord
  lhs : V → E396JetIdx C.group.w → ℝ
  start : V → ℚ
  stride : V → ℚ
  radius : V → ℚ → ℝ
  lower : ∀ x q, 1 ≤ radius x q
  upper : ∀ x (j : ℕ), j ≤ k → radius x (start x + stride x * j) ≤ K
  near : ∀ x a, G.ok x a → ∀ q,
    radius (G.step x a) (C.ratio a * q) ≤ K * radius x q ∧
    radius x q ≤ K * radius (G.step x a) (C.ratio a * q)
  step : ∀ x a, G.ok x a → ∀ q : ℚ, ∃ E, e396_wsize C.group.w (K * radius x q) E ∧
    e396_jet_curve C.group.w (lhs x) q = C.group.mul E (C.group.mul
      (Φ (R.j x a) (e396_jet_curve C.group.w (lhs (G.step x a)) (↑(C.ratio a * q):ℝ)))
      (e396LiftEval C.coord (H.edge x a).factor q))

variable {R} {K : ℕ} (E : R.Errors K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.JetLift.Errors.curve (x : V) (q : ℚ) :=
  e396_jet_curve C.group.w (E.lhs x) q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.Coordinates.JetLift.Errors.Extends (f : MulAut N) (q : ℚ)
    (A : (E396JetIdx C.group.w → ℝ) → Fin n → ℝ) : Prop :=
  Continuous A ∧ ∀ z, A (E.jets.jet z) = e396LiftEval C.coord (f z) q

                                                                    
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.JetLift.Errors.rhs (y : V)
    (f : MulAut N) (q : ℚ) : Fin n → ℝ := by
  classical
  exact if h : ∃ A, E.Extends f q A then h.choose (E.lhs y) else 0

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.Errors.rhs_eq {f : MulAut N} {q : ℚ}
    {B : (E396JetIdx C.group.w → ℝ) → Fin n → ℝ} (hb : E.Extends f q B) (y : V) :
    E.rhs y f q = B (E.lhs y) := by
  have h : ∃ A, E.Extends f q A := ⟨B,hb⟩
  have he : h.choose = B := E.jets.jet_dense.equalizer h.choose_spec.1 hb.1
    (funext fun z => (h.choose_spec.2 z).trans (hb.2 z).symm)
  rw [rhs,dite_eq_left h,he]

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.Errors.initial (q : ℚ) :
    E.Extends (MulEquiv.refl N) q (fun u => e396_jet_curve C.group.w u q) := by
  refine ⟨e396_jet_curve_continuous _ _,fun z => ?_⟩
  dsimp only
  rw [E.jets.curve_jet,E396Nil.RJets.curve,E.coord]
  rfl
end

                       
section
variable {ι κ : Type} {G : E396Nil ι} {Φ : κ → (ι → ℝ) → ι → ℝ}
    {L K s : ℕ} (h : G.ArchControl Φ L) {r r' : ℝ} {e u : ι → ℝ}

include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ArchControl.forward (hK : 0 < K) (hr : 1 ≤ r)
    (he : e396_wsize G.w (K*r) e) :
    e396_wsize G.w (((L:ℝ)*K)^2*r) e := by
  have hL : 0 < L := h.pos
  have hh : K ≤ (L*K)^2 :=
    (Nat.le_mul_of_pos_left K hL).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hr' := zero_le_one.trans hr
  exact he.mono (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hr')

include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ArchControl.reverse (hK : 0 < K)
    (hr' : 1 ≤ r') (hm : r' ≤ K*r) (i : κ)
    (he : e396_wsize G.w (K*r') e) :
    e396_wsize G.w (((L:ℝ)*K)^2*r) (Φ i (G.inv e)) := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast h.pos
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hz : 1 ≤ (K:ℝ)*r' := one_le_mul_of_one_le_of_one_le hK' hr'
  have hu := one_le_mul_of_one_le_of_one_le hL hz
  have hv := one_le_mul_of_one_le_of_one_le hL hu
  refine (h.map i _ hu _ (h.inv _ hz _ he)).mono (zero_le_one.trans hv) ?_
  have hL' := zero_le_one.trans hL
  have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (L:ℝ)*L*K)
  exact (le_of_eq (by ring) : (L:ℝ)*(L*(K*r')) ≤ (L:ℝ)*L*K*r').trans
    (hh.trans_eq (by ring))

include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ArchControl.advance (hK : 0 < K) (hr : 1 ≤ r)
    (hr' : 1 ≤ r') (hm : r' ≤ K*r) (i : κ)
    (he : e396_wsize G.w (((L:ℝ)*K)^2*r) e)
    (hu : e396_wsize G.w (((L:ℝ)*(L*K)^2)^s*r') u) :
    e396_wsize G.w (((L:ℝ)*(L*K)^2)^(s+1)*r) (G.mul e (Φ i u)) := by
  let P := ((L:ℝ)*K)^2
  let A := (L:ℝ)*P
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast h.pos
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk := one_le_mul_of_one_le_of_one_le hL hK'
  have hP : 1 ≤ P := one_le_pow₀ hk
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hL hP
  have hAs := one_le_pow₀ hA (n:=s)
  have hAc := one_le_mul_of_one_le_of_one_le hAs hr'
  have hAp := one_le_mul_of_one_le_of_one_le hAs (one_le_mul_of_one_le_of_one_le hP hr)
  have h₁ : e396_wsize G.w (A^s*(P*r)) e :=
    he.mono (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hP hr))
      (le_mul_of_one_le_left (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hP hr)) hAs)
  have h₂ : e396_wsize G.w (A^s*(P*r)) (Φ i u) := by
    refine (h.map i _ hAc u hu).mono
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hL hAc)) ?_
    have hL' := zero_le_one.trans hL
    have hr₀ := zero_le_one.trans hr
    have hAs' := zero_le_one.trans hAs
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hAs'
    refine (mul_le_mul_of_nonneg_left hm hL').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : 2 ≠ 0)) hr₀
  change e396_wsize G.w (A^(s+1)*r) _
  rw [pow_succ,show A^s * A * r = L * (A^s*(P*r)) by unfold A; ring]
  exact h.mul _ hAp e _ h₁ h₂
end

                 
section
open Finset

variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.revMorph {l : E396LiftLabel A J}
    (hl : G.ok x l) (u v : Fin n → ℝ) :
    Φ (R.jr x l) (C.group.mul u v) =
      C.group.mul (Φ (R.jr x l) u) (Φ (R.jr x l) v) := by
  refine (Function.LeftInverse.injective (R.rev x l hl)) ?_
  rw [R.rev' x l hl,R.morph x l hl,R.rev' x l hl,R.rev' x l hl]

variable {R} {K : ℕ} (E : R.Errors K)

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.Errors.backward {l : E396LiftLabel A J}
    (hl : G.ok x l) (q : ℚ) (e : Fin n → ℝ)
    (he : E.curve x ((C.ratio l)⁻¹*q) = C.group.mul e (C.group.mul
      (Φ (R.j x l) (E.curve (G.step x l) q))
      (e396LiftEval C.coord (H.edge x l).factor ((C.ratio l)⁻¹*q)))) :
    E.curve (G.step x l) q = C.group.mul (Φ (R.jr x l) (C.group.inv e)) (C.group.mul
      (Φ (R.jr x l) (E.curve x ((C.ratio l)⁻¹*q)))
      (e396LiftEval C.coord (H.edge x l).back.factor q)) := by
  have hh : e396LiftEval C.coord (H.edge x l).back.factor q =
      Φ (R.jr x l) (C.group.inv
        (e396LiftEval C.coord (H.edge x l).factor ((C.ratio l)⁻¹*q))) := by
    change e396LiftEval C.coord ((H.edge x l).back.act ((H.edge x l).factor⁻¹)) q = _
    rw [R.revAct hl,C.inv,E396LiftTransport.Coordinates.ratio,inv_div]
  rw [hh,← R.revMorph hl,← R.revMorph hl,← C.group.assoc,he,
    C.group.inv_mul_cancel,C.group.mul_inv_right,R.rev x l hl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.Errors.link (h : H.Link x y f) (q : ℚ) :
    let L := C.group.jetArchRate R.hΦ
    ∃ (i : κ) (q' : ℚ) (e : Fin n → ℝ),
      E.radius y q' ≤ K * E.radius x q ∧
      e396_wsize C.group.w (((L:ℝ)*K)^2 * E.radius x q) e ∧
      (∀ u v, Φ i (C.group.mul u v) = C.group.mul (Φ i u) (Φ i v)) ∧
      (∀ z, e396LiftEval C.coord (f.act z) q = Φ i (e396LiftEval C.coord z q')) ∧
      E.curve x q = C.group.mul e (C.group.mul
        (Φ i (E.curve y q')) (e396LiftEval C.coord f.factor q)) := by
  intro L
  have hL : C.group.ArchControl Φ L := C.group.jetArchControl R.hΦ
  rcases h with ⟨l,hl,rfl,rfl⟩|⟨l,hl,rfl,rfl⟩
  · obtain ⟨e,he,he'⟩ := E.step x l hl q
    exact ⟨R.j x l,C.ratio l*q,e,(E.near x l hl q).1,hL.forward E.pos (E.lower x q) he,
      R.morph x l hl,fun z => R.act x l hl z q,he'⟩
  obtain ⟨e,he,he'⟩ := E.step y l hl ((C.ratio l)⁻¹*q)
  have hn := E.near y l hl ((C.ratio l)⁻¹*q)
  rw [mul_inv_cancel_left₀ (C.ratio_ne_zero l)] at hn he'
  refine ⟨R.jr y l,(C.ratio l)⁻¹*q,_,hn.2,
    hL.reverse E.pos (E.lower y _) hn.2 (R.jr y l) he,R.revMorph hl,?_,E.backward hl q e he'⟩
  intro z
  rw [R.revAct hl,E396LiftTransport.Coordinates.ratio,inv_div]
end

                  
section
open Finset

variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

variable {R} {K : ℕ} (E : R.Errors K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.Errors.chain (h : H.Chain s x y f) (q : ℚ) :
    let L := C.group.jetArchRate R.hΦ
    ∃ (B : (E396JetIdx C.group.w → ℝ) → Fin n → ℝ) (e : Fin n → ℝ),
      E.Extends f.act q B ∧
      e396_wsize C.group.w (((L:ℝ)*(L*K)^2)^s * E.radius x q) e ∧
      E.curve x q = C.group.mul e (C.group.mul
        (B (E.lhs y)) (e396LiftEval C.coord f.factor q)) := by
  induction h generalizing q with
  | nil x =>
    refine ⟨_,0,E.initial q,e396_wsize.zero _ ?_,?_⟩
    · simpa only [pow_zero,one_mul] using zero_le_one.trans (E.lower x q)
    simp only [E396LiftAction.empty,C.one,C.group.mul_zero,C.group.zero_mul,curve]
  | @cons t x y z f g hl hi ih =>
    obtain ⟨i,r,e,hr,he,hm,ha,h₁⟩ := E.link hl q
    obtain ⟨B,u,hB,hu,h₂⟩ := ih r
    have hg := C.group.jetArchControl R.hΦ
    refine ⟨Φ i ∘ B,_,?_,hg.advance E.pos (E.lower x q) (E.lower y r) hr i he hu,?_⟩
    · refine ⟨(continuous_pi (fun j => (R.hΦ i j).continuous)).comp hB.1,fun v => ?_⟩
      change Φ i (B (E.jets.jet v)) = e396LiftEval C.coord (f.act (g.act v)) q
      rw [hB.2,ha]
    change E.curve x q = C.group.mul _ (C.group.mul (Φ i (B (E.lhs z)))
      (e396LiftEval C.coord (f.act g.factor * f.factor) q))
    rw [h₁,h₂,hm,hm,C.mul,ha]
    simp only [C.group.assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.JetLift.errRate (K : ℕ) :=
  let L := C.group.jetArchRate R.hΦ
  (L * (L*K)^2 * K)^k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.errRate_pos (hK : 0 < K) : 0 < R.errRate K := by
  have hL := (C.group.jetArchControl R.hΦ).pos
  unfold errRate
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.JetLift.Errors.sample {t : ℕ}
    (h : H.Chain s x y f) (ht : 0 < t) (hst : s ≤ t)
    (j : ℕ) (hj : j ≤ k) :
    let q := E.start x + E.stride x * j
    ∃ e, (∀ i, |e i| ≤ (R.errRate K:ℝ)^t) ∧ E.curve x q = C.group.mul e
      (C.group.mul (E.rhs y f.act q) (e396LiftEval C.coord f.factor q)) := by
  intro q
  obtain ⟨B,e,hB,he,h₁⟩ := E.chain h q
  refine ⟨e,?_,by rw [E.rhs_eq hB]; exact h₁⟩
  let L := C.group.jetArchRate R.hΦ
  let A := (L:ℝ)*(L*K)^2
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (C.group.jetArchControl R.hΦ).pos
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast E.pos
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hL
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL hK))
  have hr : 1 ≤ A^s * E.radius x q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (E.lower x q)
  have hh : A^s * E.radius x q ≤ (A*K)^t := by
    rw [mul_pow A (K:ℝ)]
    exact mul_le_mul (pow_le_pow_right₀ hA hst)
      ((E.upper x j hj).trans (le_self_pow₀ hK ht.ne')) (zero_le_one.trans (E.lower x q))
      (zero_le_one.trans (one_le_pow₀ hA))
  intro i
  have hc := (he i).trans ((pow_le_pow_right₀ hr (R.hw i)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hr) hh k))
  rw [← pow_mul,mul_comm t,pow_mul] at hc
  unfold errRate
  push_cast
  exact hc
end

               
section
open Finset

                                                                    
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_color {α : Type} {k : ℕ} (W : α → Finset α)
    (hW : ∀ x, (W x).card ≤ k) :
    ∃ c : α → Fin (k+1), ∀ x, ∀ y ∈ W x, x ∈ W y → c x = c y → x = y := by
  classical
  have wf : WellFounded (@WellOrderingRel α) := WellOrderingRel.isWellOrder.wf
  let A (x : α) (f : ∀ y, WellOrderingRel y x → Fin (k+1)) (y : α) :=
    if h : WellOrderingRel y x then f y h else 0
  have ok (x : α) (f : ∀ y, WellOrderingRel y x → Fin (k+1)) :
      ∃ v, v ∉ (W x).image (A x f) := by
    by_contra! h
    have hc : (univ : Finset (Fin (k+1))).card ≤ k :=
      (card_le_card (show univ ⊆ (W x).image (A x f) from fun i _ => h i)).trans
        (card_image_le.trans (hW x))
    simp at hc
  let B (x : α) (f : ∀ y, WellOrderingRel y x → Fin (k+1)) := (ok x f).choose
  let c := wf.fix (C:=fun _ => Fin (k+1)) B
  have hh (x : α) (y : α) (hy : y ∈ W x) (h : WellOrderingRel y x) : c x ≠ c y := by
    have ht : c x ∉ (W x).image (A x fun z _ => c z) := by
      change wf.fix B x ∉ _
      rw [WellFounded.fix_eq]
      exact (ok x _).choose_spec
    intro he
    apply ht
    exact mem_image.mpr ⟨y,hy,by simp [A,h,he]⟩
  refine ⟨c,fun x y hy hx he => ?_⟩
  rcases trichotomous (r:=WellOrderingRel) x y with h|h|h
  · exact False.elim (hh y x hx h he.symm)
  · exact h
  · exact False.elim (hh x y hy h he)

                                                                 
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_translate_color {α : Type} [Group α] (W : Finset α)
    {k : ℕ} (hW : W.card ≤ k) :
    ∃ c : α → Fin (k*k+1), ∀ a, ∀ b ∈ W, ∀ d ∈ W, c (a*b) = c (a*d) → a*b = a*d := by
  classical
  let U (x : α) := (W ×ˢ W).image fun t => x * t.1⁻¹ * t.2
  obtain ⟨c,hc⟩ := e396_lift_color U (k:=k*k) fun _ =>
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hW hW)
  have he (a b d : α) (hb : b ∈ W) (hd : d ∈ W) : a*d ∈ U (a*b) :=
    mem_image.mpr ⟨(b,d),mem_product.mpr ⟨hb,hd⟩,by simp⟩
  exact ⟨c,fun a b hb d hd => hc _ _ (he a b d hb hd) (he a d b hd hb)⟩
end

               
section
open Finset

variable {V A J S : Type} [CommGroup S] {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftScale (π : A → S) (w : E396LiftList A J) : S :=
  (w.map fun a => π a.2.1 / π a.1).prod

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftScale_nil (π : A → S) : e396LiftScale (J:=J) π [] = 1 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftScale_cons (π : A → S) (a : E396LiftLabel A J) (w : E396LiftList A J) :
    e396LiftScale π (a :: w) = π a.2.1 / π a.1 * e396LiftScale π w := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftScale_ofFn (π : A → S) (w : E396LiftWord A J t) :
    e396LiftScale π (List.ofFn w) = ∏ i, π (w i).2.1 / π (w i).1 := by
  rw [e396LiftScale,List.map_ofFn,List.prod_ofFn]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftCrossScale (π : A → S) (w : E396LiftList A J)
    (d : e396_liftData V A J t) : S :=
  (e396LiftScale π (List.ofFn d.2.2.1))⁻¹ *
    (e396LiftScale π w * e396LiftScale π (List.ofFn d.2.2.2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_liftSame.crossScale [DecidableEq A] (π : A → S) (w : E396LiftList A J)
    {d e : e396_liftData V A J t} (h : e396_liftSame d e) :
    e396LiftCrossScale π w d = e396LiftCrossScale π w e := by
  have he (f : e396_liftData V A J t) : e396LiftCrossScale π w f =
      e396LiftScale π w * ∏ i,
        ((π (f.2.2.2 i).2.1 / π (f.2.2.2 i).1) /
         (π (f.2.2.1 i).2.1 / π (f.2.2.1 i).1)) := by
    rw [e396LiftCrossScale,prod_div_distrib,e396LiftScale_ofFn,e396LiftScale_ofFn]
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he d,he e]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [(h.2.1 i).1,(h.2.1 i).2.2.1]
  by_cases hi : i ∈ e396_liftMiss d
  · rw [(h.2.2 i hi).2.1,(h.2.2 i hi).2.2]
  have hd := e396_liftMatch.mp hi
  rw [h.1] at hi
  have hv := e396_liftMatch.mp hi
  rw [hd.1,hd.2,hv.1,hv.2]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = (π (e.2.2.2 i).1)⁻¹ * π (e.2.2.1 i).1 := by
      rw [mul_comm (π (d.2.1 i)),mul_assoc,← mul_assoc (π (d.2.1 i)),mul_comm (π (d.2.1 i)),
        mul_assoc _ (π (d.2.1 i)),mul_inv_cancel,mul_one]
    _ = _ := by
      rw [mul_comm (π (e.2.1 i)),mul_assoc,← mul_assoc (π (e.2.1 i)),mul_comm (π (e.2.1 i)),
        mul_assoc _ (π (e.2.1 i)),mul_inv_cancel,mul_one]
end

                   
section
open Finset
open scoped Pointwise

variable {V A J N S : Type} [Group N] [CommGroup S]
    {G : E396LiftGraph V (E396LiftLabel A J)} {H : E396LiftTransport G N} {t : ℕ}

                                                                    
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Dilations (H : E396LiftTransport G N)
    (S : Type) [CommGroup S] where
  label : A → S
  dilation : S →* MulAut N
  maps : Finset (MulAut N)
  one : 1 ∈ maps
  inv : ∀ f ∈ maps, f⁻¹ ∈ maps
  comm : ∀ f ∈ maps, ∀ s, Commute f (dilation s)
  step : ∀ x a, G.ok x a → ∃ f ∈ maps,
    (H.edge x a).act = (dilation (label a.2.1 / label a.1) * f : MulAut N)

variable (C : H.Dilations S)

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Dilations.path {U : Finset V} {x : V} {w : E396LiftList A J}
    (hw : G.walk U x w) :
    ∃ f ∈ C.maps ^ w.length, f⁻¹ ∈ C.maps ^ w.length ∧
      (∀ s, Commute f (C.dilation s)) ∧
      (H.path x w).act = (C.dilation (e396LiftScale C.label w) * f : MulAut N) := by
  induction w generalizing x with
  | nil =>
    refine ⟨1,one_mem_pow C.one,by rw [inv_one]; exact one_mem_pow C.one,
      fun _ => Commute.one_left _,?_⟩
    rw [e396LiftScale_nil,map_one,mul_one]
    rfl
  | cons a w ih =>
    obtain ⟨f,hf,hf',hc,he⟩ := ih hw.2.2
    obtain ⟨g,hg,hg'⟩ := C.step x a hw.2.1
    refine ⟨g*f,?_,?_,fun s => (C.comm g hg s).mul_left (hc s),?_⟩
    · rw [List.length_cons,pow_succ']
      exact mem_mul.mpr ⟨_,hg,_,hf,rfl⟩
    · rw [List.length_cons,pow_succ,mul_inv_rev]
      exact mem_mul.mpr ⟨_,hf',_,C.inv g hg,rfl⟩
    change ((H.edge x a).act : MulAut N) * (H.path (G.step x a) w).act = _
    rw [he,hg',e396LiftScale_cons,map_mul]
    rw [mul_assoc,← mul_assoc g,(C.comm g hg _).eq,mul_assoc,mul_assoc]

variable [Fintype V] {Q : H.law.Chart} {w : E396LiftList A J}
    {d e : e396_liftData V A J t}

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Dilations.cross
    (hw : w.length ≤ t) (hd : H.law.triple Q w d) :
    ∃ f ∈ C.maps ^ (3*t),
      (H.cross w d).2.2.act = (C.dilation (e396LiftCrossScale C.label w d) * f : MulAut N) := by
  obtain ⟨f,hf,_,hc,he⟩ := C.path hd.1.1
  obtain ⟨g,_,hg,hc',he'⟩ := C.path hd.2.1.1
  obtain ⟨k,hk,_,_,he''⟩ := C.path hd.2.2.1
  rw [List.length_ofFn] at hg hk
  refine ⟨g⁻¹ * (f*k),?_,?_⟩
  · rw [show 3*t = t+(t+t) by omega,pow_add,pow_add]
    exact mem_mul.mpr ⟨_,hg,_,mem_mul.mpr
      ⟨_,pow_subset_pow (Subset.refl _) C.one hw hf,_,hk,rfl⟩,rfl⟩
  change ((H.path d.1 (List.ofFn d.2.2.1)).act : MulAut N)⁻¹ *
    (((H.path d.1 w).act : MulAut N) * (H.path (G.finish d.1 w) (List.ofFn d.2.2.2)).act) = _
  rw [he',he,he'',e396LiftCrossScale,map_mul,map_mul,map_inv,mul_inv_rev]
  let a := C.dilation (e396LiftScale C.label (List.ofFn d.2.2.1))
  let b := C.dilation (e396LiftScale C.label w)
  let c := C.dilation (e396LiftScale C.label (List.ofFn d.2.2.2))
  change g⁻¹ * a⁻¹ * (b*f*(c*k)) = a⁻¹ * (b*c) * (g⁻¹*(f*k))
  have hs : Commute g⁻¹ (a⁻¹ * (b*c)) :=
    ((hc' _).inv_right.mul_right ((hc' _).mul_right (hc' _))).inv_left
  have ht : Commute f c := hc _
  rw [mul_assoc b,← mul_assoc f,ht.eq,mul_assoc c,← mul_assoc b,mul_assoc g⁻¹,
    ← mul_assoc a⁻¹,← mul_assoc g⁻¹,hs.eq,mul_assoc]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Dilations.tag [DecidableEq A] (t : ℕ) :
    ∃ c : MulAut N → Fin (C.maps.card^(6*t)+1),
      ∀ (Q : H.law.Chart) (w : E396LiftList A J), w.length ≤ t →
      ∀ d e : e396_liftData V A J t, H.law.triple Q w d → H.law.triple Q w e →
      e396_liftSame d e → c (H.cross w d).2.2.act = c (H.cross w e).2.2.act →
      (H.cross w d).2.2.act = (H.cross w e).2.2.act := by
  classical
  rw [show 6*t = 3*t+3*t by omega,pow_add]
  obtain ⟨c,hc⟩ := e396_lift_translate_color (C.maps^(3*t)) card_pow_le
  refine ⟨c,?_⟩
  intro Q w hw d e hd he hr h
  obtain ⟨f,hf,hf'⟩ := C.cross hw hd
  obtain ⟨g,hg,hg'⟩ := C.cross hw he
  rw [hf',hg',hr.crossScale C.label w] at h ⊢
  exact hc _ _ hf _ hg h
end

                  
section
open Finset

variable {V A J N : Type} [Group N]
    {G : E396LiftGraph V (E396LiftLabel A J)} {H : E396LiftTransport G N} {t P T : ℕ}

                                                                  
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftGraph.Locations (G : E396LiftGraph V (E396LiftLabel A J))
    (P T : ℕ) where
  pos : V → ℤ
  port : V → Fin P
  inj : ∀ x y, pos x = pos y → port x = port y → x = y
  label : A → ℤ
  step : ∀ x a, G.ok x a →
    |pos (G.step x a) - pos x - (label a.2.1 - label a.1)| ≤ (T:ℤ)

variable (C : G.Locations P T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Locations.scale (p : A) : Multiplicative ℤ := Multiplicative.ofAdd (C.label p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Locations.path {U : Finset V} {x : V} {w : E396LiftList A J}
    (hw : G.walk U x w) :
    |C.pos (G.finish x w) - C.pos x - Multiplicative.toAdd (e396LiftScale C.scale w)| ≤
      (T:ℤ)*w.length := by
  induction w generalizing x with
  | nil => simp only [G.finish_nil,e396LiftScale_nil,toAdd_one,
      sub_self,abs_zero,List.length_nil,Nat.cast_zero,mul_zero,le_refl]
  | cons a w ih =>
    have h := add_le_add (C.step x a hw.2.1) (ih hw.2.2)
    rw [G.finish_cons,e396LiftScale_cons,toAdd_mul,toAdd_div,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    change |C.pos _ - C.pos _ - (C.label a.2.1 - C.label a.1 + _)| ≤ _
    rw [show C.pos (G.finish (G.step x a) w) - C.pos x -
          (C.label a.2.1 - C.label a.1 + Multiplicative.toAdd (e396LiftScale C.scale w)) =
        (C.pos (G.step x a) - C.pos x - (C.label a.2.1 - C.label a.1)) +
        (C.pos (G.finish (G.step x a) w) - C.pos (G.step x a) -
          Multiplicative.toAdd (e396LiftScale C.scale w)) by ring]
    exact (abs_add_le _ _).trans (h.trans_eq (by ring))

variable [Fintype V] {Q : H.law.Chart} {w : E396LiftList A J}
    {d e : e396_liftData V A J t}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Locations.cross (hw : w.length ≤ t) (hd : H.law.triple Q w d) :
    |C.pos (H.cross w d).2.1 - C.pos (H.cross w d).1 -
      Multiplicative.toAdd (e396LiftCrossScale C.scale w d)| ≤ 3*(T:ℤ)*t := by
  have ha := C.path hd.1.1
  have hb := C.path hd.2.1.1
  have hc := C.path hd.2.2.1
  rw [List.length_ofFn] at hb hc
  have he := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hw) (Int.natCast_nonneg T)
  simp only [e396LiftCrossScale,toAdd_mul,toAdd_inv,
    E396LiftTransport.cross,E396LiftTransport.key]
  rw [abs_le]
  exact ⟨by linarith only [he,(abs_le.mp ha).1,(abs_le.mp hb).2,(abs_le.mp hc).1],
    by linarith only [he,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hc).2]⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Locations.near [DecidableEq A] (hw : w.length ≤ t)
    (hd : H.law.triple Q w d) (he : H.law.triple Q w e)
    (hr : e396_liftSame d e) (hx : (H.cross w d).1 = (H.cross w e).1) :
    |C.pos (H.cross w d).2.1 - C.pos (H.cross w e).2.1| ≤ 6*(T:ℤ)*t := by
  have ha := C.cross hw hd
  have hb := C.cross hw he
  rw [hx,hr.crossScale C.scale w] at ha
  rw [abs_le]
  exact ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2],
    by linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1]⟩

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Locations.unique (x y : V)
    (h : |C.pos x - C.pos y| ≤ 6*(T:ℤ)*t)
    (he : ((C.port x, (C.pos x:ZMod (6*T*t+1)))) = ((C.port y,(C.pos y:ZMod (6*T*t+1))))) :
    x = y := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj he
  refine C.inj x y (sub_eq_zero.mp ?_) hp
  have hd : ((6*T*t+1:ℕ):ℤ) ∣ C.pos x - C.pos y :=
    Int.modEq_zero_iff_dvd.mp (by simpa using
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp hq).sub_right (C.pos y))
  by_contra hn
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at hl
  have he' := Int.ofNat_le.mpr hl
  rw [Int.natCast_natAbs] at he'
  push_cast at he'
  omega
end

              
section
open Finset
open scoped Pointwise

variable {V A J N S : Type} [Group N] [CommGroup S]
    {G : E396LiftGraph V (E396LiftLabel A J)} {H : E396LiftTransport G N} {t : ℕ}
    {P T : ℕ} [Fintype V] [DecidableEq A]
    (C : H.Dilations S) (B : G.Locations P T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.Dilations.tags (P T t : ℕ) :=
  P * (6*T*t+1) * (C.maps.card^(6*t)+1)

include B in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Dilations.codes (t : ℕ) :
    ∃ c : E396LiftKey V N → Fin (C.tags P T t),
      ∀ (Q : H.law.Chart) (w : E396LiftList A J), w.length ≤ t →
      ∀ d e : e396_liftData V A J t, H.law.triple Q w d → H.law.triple Q w e →
      e396_liftSame d e → (H.cross w d).1 = (H.cross w e).1 →
      c (H.cross w d) = c (H.cross w e) → (H.cross w d).2.1 = (H.cross w e).2.1 ∧
        (H.cross w d).2.2.act = (H.cross w e).2.2.act := by
  classical
  obtain ⟨f,hf⟩ := C.tag t
  let E := (Fin P × ZMod (6*T*t+1)) × Fin (C.maps.card^(6*t)+1)
  have he : Fintype.card E = C.tags P T t := by
    simp only [E,tags,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  let e := Fintype.equivFinOfCardEq he
  refine ⟨fun z => e ((B.port z.2.1, B.pos z.2.1),f z.2.2.act), ?_⟩
  intro Q w hw d g hd hg hr hx hc
  obtain ⟨hy,ha⟩ := Prod.mk.inj (e.injective hc)
  exact ⟨B.unique _ _ (B.near hw hd hg hr hx) hy,hf Q w hw d g hd hg hr ha⟩
end

                   
section
variable {V A J N κ : Type} [Group N] [Fintype κ]
    {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {n k M D Hgt : ℕ}
    {C : H.Coordinates n k M} {Φ : κ → (Fin n → ℝ) → Fin n → ℝ}
    (R : C.JetLift Φ D Hgt)
    {a b s : ℕ} {f : E396LiftAction N} {x y : V}

variable {K P L T Z μ : ℕ} {S : Type} [CommGroup S] [Fintype V] [DecidableEq A]

                                                              
                                                                       
              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.JetLift.makeSample
    (E : R.Errors K) (U : H.Dilations S) (B : G.Locations P L)
    (hT : 0 < T) (hZ : 12*(10*k+5) ≤ Z^4)
    (hm : 2 ≤ μ) (hM : μ ≤ M) (hP : P ≤ μ) (hL : L ≤ μ) (hu : U.maps.card ≤ μ)
    (hr : R.rate ≤ μ) (hd : D ≤ μ) (he : R.errRate K ≤ μ)
    (hw : ∀ x, (M:ℚ)^(3*(10*k+5)*T) ≤ E.stride x) :
    C.Sample T (Z^4) (e396JetCost μ n k) where
  power := 10*k+5
  batch := hZ
  min := R.hM
  tags := U.tags P L
  tag t := (U.codes B t).choose
  L := e396JetCells R.rate D (R.errRate K) k
  m := e396JetDen R.rate D k
  bound t := e396JetError (R.errRate K) t
  start := E.start
  stride := E.stride
  wide x := ⟨(one_le_pow₀ (by exact_mod_cast R.hM : 1 ≤ (M:ℚ))).trans (hw x),hw x⟩
  positive t _ := e396JetCost_positive R.rate_pos R.hD k t
  budget t ht := e396JetCost_budget hm (hT.trans_le ht) hP hL hu hr hd he k n
  size t ht := by
    exact_mod_cast e396JetCost_size (hm.trans hM) (hT.trans_le ht) (he.trans hM) k
  lhs := E.curve
  rhs := E.rhs
  codes t _ := (U.codes B t).choose_spec
  zero := by
    intro t ht Q w hw d hd i
    exact R.zero (E396LiftTransport.chain_cross hd) (by omega) i
  clear := by
    intro t ht Q w hs d hq i
    obtain ⟨b,hb,hb',hc⟩ := R.clear (hm.trans hM) (hr.trans hM) (hd.trans hM)
      (E396LiftTransport.chain_cross hq) (hT.trans_le ht) (by omega) i
    exact ⟨b,hb,hb',fun j _ _ => hc j⟩
  real := by
    intro t ht Q w hs d hq j hj
    obtain ⟨e,he',hh⟩ := E.sample (E396LiftTransport.chain_cross hq)
      (t:=3*t) (by omega) (by omega) j hj
    refine ⟨e,fun i => (he' i).trans_eq ?_,hh⟩
    unfold e396JetError
    push_cast
    ring
end

               
section
open Polynomial Finset Filter

variable {p a D n : ℕ} {u v : ℚ} {s : Bool} {P Q : ℚ[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.of_clear (hp : p.Prime) (hd : ¬ p ∣ D)
    (hu : e396_clear D (u:ℝ)) : E396LiftIntegral p u := by
  obtain ⟨z,hz⟩ := hu
  have he : (((D:ℤ):ℚ)) * u = z := by rw [Int.cast_natCast]; exact_mod_cast hz.symm
  have hh : u.den ∣ D := by exact_mod_cast e396_lift_den_mul he
  exact E396LiftIntegral.of_den hp (fun h => hd (h.trans hh))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.ratio (hp : p.Prime) (hd : ¬ p ∣ D) (a : ℕ) :
    E396LiftIntegral p ((a:ℚ)/D) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun he => hd (he ▸ dvd_zero _))
  apply E396LiftIntegral.of_clear hp hd
  refine ⟨a,?_⟩
  push_cast
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.natInv (hp : p.Prime) (hd : ¬ p ∣ D) :
    E396LiftIntegral p ((D:ℚ)⁻¹) := by
  simpa using E396LiftIntegral.ratio hp hd 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.zero (hp : p.Prime) : E396LiftIntegral p 0 :=
  ⟨0,E396LiftRes.zero hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.one (hp : p.Prime) : E396LiftIntegral p 1 :=
  ⟨1,by simpa using E396LiftRes.int hp 1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.add (hp : p.Prime) (hu : E396LiftIntegral p u)
    (hv : E396LiftIntegral p v) : E396LiftIntegral p (u+v) :=
  ⟨_,E396LiftRes.add hp hu.res hv.res⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.sub (hp : p.Prime) (hu : E396LiftIntegral p u)
    (hv : E396LiftIntegral p v) : E396LiftIntegral p (u-v) :=
  ⟨_,E396LiftRes.sub hp hu.res hv.res⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.mul (hp : p.Prime) (hu : E396LiftIntegral p u)
    (hv : E396LiftIntegral p v) : E396LiftIntegral p (u*v) :=
  ⟨_,E396LiftRes.mul hp hu.res hv.res⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.pow (hp : p.Prime) (hu : E396LiftIntegral p u) (n : ℕ) :
    E396LiftIntegral p (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one hp
  | succ n ih => rw [pow_succ]; exact ih.mul hp hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.sum {ι : Type} (hp : p.Prime) (t : Finset ι) {x : ι → ℚ}
    (h : ∀ i ∈ t, E396LiftIntegral p (x i)) : E396LiftIntegral p (∑ i ∈ t, x i) :=
  ⟨_,E396LiftRes.sum hp _ (A:=fun i => e396LiftResidue p (x i)) (fun i hi => (h i hi).res)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.natRatio (hd : ¬ p ∣ D) : E396LiftRes p ((p:ℚ)/D) 0 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun he => hd (he ▸ dvd_zero _))
  exact ⟨D,1,by exact_mod_cast hd,by simp [ne_of_gt hD]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.mul_left_zero (hp : p.Prime) (hu : E396LiftRes p u 0)
    (hv : E396LiftIntegral p v) : E396LiftRes p (u*v) 0 := by
  simpa using E396LiftRes.mul hp hu hv.res

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.mul_right_zero (hp : p.Prime) (hu : E396LiftIntegral p u)
    (hv : E396LiftRes p v 0) : E396LiftRes p (u*v) 0 := by
  simpa using E396LiftRes.mul hp hu.res hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.pow_zero (hp : p.Prime) (hu : E396LiftRes p u 0) (hn : 0 < n) :
    E396LiftRes p (u^n) 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    exact E396LiftRes.mul_right_zero hp ((show E396LiftIntegral p u from ⟨0,hu⟩).pow hp n) hu

                                                                   
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396RJLocal (p : ℕ) (s : Bool) (P : ℚ[X]) : Prop where
  integral : ∀ j, E396LiftIntegral p (P.coeff j)
  strong : s = true → ∀ j, 0 < j → E396LiftRes p (P.coeff j) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396RJLocal.const (hp : p.Prime) (hu : E396LiftIntegral p u) :
    E396RJLocal p s (C u) := by
  constructor
  · intro j
    cases j with
    | zero => simpa using hu
    | succ j => simp only [coeff_C,Nat.succ_ne_zero,↓reduceIte]; exact .zero hp
  intro _ j hj
  rw [coeff_C,ite_eq_right (ne_of_gt hj)]
  exact .zero hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396RJLocal.add (hp : p.Prime) (hP : E396RJLocal p s P)
    (hQ : E396RJLocal p s Q) : E396RJLocal p s (P+Q) := by
  constructor
  · intro j
    rw [coeff_add]
    exact (hP.integral j).add hp (hQ.integral j)
  intro hs j hj
  rw [coeff_add]
  simpa using E396LiftRes.add hp (hP.strong hs j hj) (hQ.strong hs j hj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396RJLocal.mul (hp : p.Prime) (hP : E396RJLocal p s P)
    (hQ : E396RJLocal p s Q) : E396RJLocal p s (P*Q) := by
  constructor
  · intro j
    rw [coeff_mul]
    exact E396LiftIntegral.sum hp _ (fun x _ => (hP.integral _).mul hp (hQ.integral _))
  intro hs j hj
  rw [coeff_mul]
  have h (x : ℕ × ℕ) (hx : x ∈ antidiagonal j) :
      E396LiftRes p (P.coeff x.1 * Q.coeff x.2) 0 := by
    have := mem_antidiagonal.mp hx
    by_cases h : 0 < x.1
    · exact E396LiftRes.mul_left_zero hp (hP.strong hs _ h) (hQ.integral _)
    exact E396LiftRes.mul_right_zero hp (hP.integral _) (hQ.strong hs _ (by omega))
  simpa only [sum_const_zero] using E396LiftRes.sum hp _ (A:=fun _ => 0) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396RJLocal.scale (hp : p.Prime) (hP : E396RJLocal p s P)
    (hu : E396LiftIntegral p u) : E396RJLocal p s (P.comp (C u * X)) := by
  constructor
  · intro j
    rw [comp_C_mul_X_coeff]
    exact (hP.integral j).mul hp (hu.pow hp j)
  intro hs j hj
  rw [comp_C_mul_X_coeff]
  exact E396LiftRes.mul_left_zero hp (hP.strong hs j hj) (hu.pow hp j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396RJLocal.drop (hp : p.Prime) (hP : E396RJLocal p s P)
    (hu : E396LiftRes p u 0) : E396RJLocal p true (P.comp (C u * X)) := by
  refine ⟨(hP.scale hp ⟨0,hu⟩).integral,?_⟩
  intro _ j hj
  rw [comp_C_mul_X_coeff]
  exact E396LiftRes.mul_right_zero hp (hP.integral j) (hu.pow_zero hp hj)
end

              
section
open Polynomial Finset Filter

variable {ι κ μ N : Type} [Group N] {w : ι → ℕ} {v : κ → ℕ} {d p : ℕ}
    {s : Bool} {G : E396Nil ι}

                                                                    
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.rjet_good {f : (ι → ℝ) → ℝ} (hf : E396RPoly w d f) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s P, (∀ i : ι, E396RJLocal p s (P i)) →
      ∃ Q : ℚ[X], E396RJLocal p s Q ∧
        ∀ t : ℚ, (↑(Q.eval t) : ℝ) = f (e396RJCurve P t) := by
  induction hf with
  | const a ha =>
    obtain ⟨q,rfl⟩ := ha rfl
    filter_upwards [eventually_gt_atTop q.den] with p hp hprime s P hP
    have hu := E396LiftIntegral.of_den (u:=q) hprime
      (fun h => hp.not_ge (Nat.le_of_dvd q.den_pos h))
    exact ⟨C q,.const hprime hu,fun _ => by simp⟩
  | var i =>
    exact Eventually.of_forall fun _ _ _ P hP => ⟨P i,hP i,fun _ => rfl⟩
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁,h₂] with p h₁ h₂ hp s P hP
    obtain ⟨Q,hQ,hq⟩ := h₁ hp s P hP
    obtain ⟨R,hR,hr⟩ := h₂ hp s P hP
    exact ⟨Q+R,hQ.add hp hR,fun t => by simp only [eval_add,Rat.cast_add,hq,hr]⟩
  | mul _ _ h₁ h₂ =>
    filter_upwards [h₁,h₂] with p h₁ h₂ hp s P hP
    obtain ⟨Q,hQ,hq⟩ := h₁ hp s P hP
    obtain ⟨R,hR,hr⟩ := h₂ hp s P hP
    exact ⟨Q*R,hQ.mul hp hR,fun t => by simp only [eval_mul,Rat.cast_mul,hq,hr]⟩
  | mono _ _ h₁ => exact h₁

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396RJGood (F : (ι → ℝ) → κ → ℝ) (p : ℕ) : Prop :=
  ∀ (s : Bool) (P : ι → ℚ[X]) (Q : κ → ℚ[X]), (∀ i, E396RJLocal p s (P i)) →
    (∀ t, e396RJCurve Q t = F (e396RJCurve P t)) → ∀ i, E396RJLocal p s (Q i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.rjet_good [Fintype κ] {F : (ι → ℝ) → κ → ℝ}
    (hF : E396WMap true w v F) : ∀ᶠ p : ℕ in atTop, p.Prime → E396RJGood F p := by
  filter_upwards [eventually_all.mpr (fun i => (hF i).rjet_good)] with p h hp s P Q hP he i
  obtain ⟨q,hq,h⟩ := h i hp s P hP
  have heq : Q i = q := by
    apply Polynomial.funext
    intro t
    exact Rat.cast_injective (α:=ℝ) ((congrFun (he t) i).trans (h t).symm)
  exact heq.symm ▸ hq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJGood (G : E396Nil ι) (p : ℕ) : Prop where
  prime : p.Prime
  mul : E396RJGood (fun z => G.mul (z ∘ Sum.inl) (z ∘ Sum.inr)) p
  inv : E396RJGood G.inv p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjGood [Fintype ι] (G : E396Nil ι) :
    ∀ᶠ p : ℕ in atTop, p.Prime → G.RJGood p := by
  filter_upwards [G.mul_poly.rjet_good,G.inv_poly.rjet_good] with p hm hi h
  exact ⟨h,hm h,hi h⟩

variable (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.sub (hp : G.RJGood p) (s : Bool) : Subgroup N where
  carrier := {z | ∀ i, E396RJLocal p s (R.coord z i)}
  one_mem' := by
    intro i
    rw [R.coord_one]
    simpa using E396RJLocal.const (s:=s) hp.prime (E396LiftIntegral.zero hp.prime)
  mul_mem' {x y} hx hy :=
    hp.mul s (Sum.elim (R.coord x) (R.coord y)) (R.coord (x*y))
      (by rintro (i|i); exact hx i; exact hy i) (R.mul x y)
  inv_mem' {x} hx := hp.inv s (R.coord x) (R.coord x⁻¹) hx (R.inv x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.mem_sub {hp : G.RJGood p} {z : N} :
    z ∈ R.sub hp s ↔ ∀ i, E396RJLocal p s (R.coord z i) := Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.strong_sub (hp : G.RJGood p) : R.sub hp true ≤ R.sub hp false := by
  intro z hz
  exact R.mem_sub.mpr (fun i => ⟨(R.mem_sub.mp hz i).integral,by simp⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.sub_scale {hp : G.RJGood p} {z : N} {r : ℚ}
    (hr : E396LiftIntegral p r) (hz : z ∈ R.sub hp s) :
    R.scale r z ∈ R.sub hp s := by
  refine R.mem_sub.mpr (fun i => ?_)
  rw [R.coord_scale]
  exact (R.mem_sub.mp hz i).scale hp.prime hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.sub_drop {hp : G.RJGood p} {z : N} {r : ℚ}
    (hr : E396LiftRes p r 0) (hz : z ∈ R.sub hp s) :
    R.scale r z ∈ R.sub hp true := by
  refine R.mem_sub.mpr (fun i => ?_)
  rw [R.coord_scale]
  exact (R.mem_sub.mp hz i).drop hp.prime hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.sub_clip (hp : G.RJGood p) (z : N) (hz : z ∈ R.sub hp false) :
    R.clip z ∈ R.sub hp true :=
  R.sub_drop (E396LiftRes.zero hp.prime) hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.sub_height {hp : G.RJGood p} {D H : ℕ} {z : N} (hD : ¬ p ∣ D)
    (hz : E396JetHeight G.w D H (R.jet z)) : z ∈ R.sub hp false := by
  refine R.mem_sub.mpr (fun i => ⟨fun j => ?_,by simp⟩)
  by_cases hj : j ≤ G.w i
  · exact E396LiftIntegral.of_clear hp.prime (D:=D^G.w i) (fun h => hD (hp.prime.dvd_of_dvd_pow h))
      (hz.den ⟨i,⟨j,Nat.lt_succ_of_le hj⟩⟩)
  rw [coeff_eq_zero_of_natDegree_lt ((R.degree z i).trans_lt (not_le.mp hj))]
  exact E396LiftIntegral.zero hp.prime
end

                  
section
open Finset Filter
noncomputable section

                                                                       
                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJAlphabet {ι : Type} (G : E396Nil ι) (κ : Type) where
  m : κ → G.Morphism G
  filtered : ∀ i, (m i).Filtered
  rev : κ → κ
  inv : ∀ i x, (m (rev i)).F ((m i).F x) = x
  inv' : ∀ i x, (m i).F ((m (rev i)).F x) = x

variable {ι κ N : Type} [Group N] {G : E396Nil ι} (P : G.RJAlphabet κ)
    (R : G.RJets N) {p : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.Φ (i : κ) := (P.m i).F

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.hΦ (i : κ) : E396WMap true G.w G.w (P.Φ i) :=
  P.filtered i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.can_lift (i : κ) (z : N) :
    ∃ u, ∀ t : ℚ, R.curve u t = P.Φ i (R.curve z t) := by
  obtain ⟨Q,hQ,h⟩ := (P.hΦ i).rjet (R.coord z) (R.degree z)
  obtain ⟨u,hu⟩ := R.full Q hQ
  exact ⟨u,by rw [← hu] at h; exact h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.lift (i : κ) (z : N) := (P.can_lift R i z).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.curve_lift (i : κ) (z : N) (t : ℚ) :
    R.curve (P.lift R i z) t = P.Φ i (R.curve z t) :=
  (P.can_lift R i z).choose_spec t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.aut (i : κ) : MulAut N where
  toFun := P.lift R i
  invFun := P.lift R (P.rev i)
  left_inv := fun z => by
    apply R.ext
    intro t
    rw [P.curve_lift,P.curve_lift]
    exact P.inv i _
  right_inv := fun z => by
    apply R.ext
    intro t
    rw [P.curve_lift,P.curve_lift]
    exact P.inv' i _
  map_mul' := fun x y => by
    apply R.ext
    intro t
    rw [P.curve_lift,R.curve_mul,R.curve_mul,P.curve_lift,P.curve_lift]
    exact (P.m i).mul _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.curve_aut (i : κ) (z : N) (t : ℚ) :
    R.curve (P.aut R i z) t = P.Φ i (R.curve z t) := P.curve_lift R i z t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.aut_inv (i : κ) : (P.aut R i)⁻¹ = P.aut R (P.rev i) := by
  ext z
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.aut_comm (i : κ) (r : ℚˣ) :
    Commute (P.aut R i) (R.dilation r) := by
  ext z
  change P.aut R i (R.scale (r:ℚ) z) = R.scale (r:ℚ) (P.aut R i z)
  apply R.ext
  intro t
  rw [P.curve_aut,R.curve_scale,R.curve_scale,P.curve_aut]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.aut_base (i : κ) (z : N) :
    R.clip z = 1 ↔ R.clip (P.aut R i z) = 1 := by
  rw [R.clip_iff,R.clip_iff,P.curve_aut]
  unfold Φ
  refine ⟨fun h => h ▸ (P.m i).zero,fun h => ?_⟩
  rw [← P.inv i (R.curve z 0),h,(P.m _).zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJAlphabet.Good (p : ℕ) : Prop where
  group : G.RJGood p
  maps : ∀ i, E396RJGood (P.Φ i) p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.good [Fintype κ] [Fintype ι] :
    ∀ᶠ p : ℕ in atTop, p.Prime → P.Good p := by
  filter_upwards [G.rjGood,eventually_all.mpr (fun i => (P.hΦ i).rjet_good)] with p h g hp
  exact ⟨h hp,fun i => g i hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.aut_sub (hp : P.Good p) (i : κ) {z : N} {s : Bool}
    (hz : z ∈ R.sub hp.group s) : P.aut R i z ∈ R.sub hp.group s :=
  hp.maps i s (R.coord z) (R.coord (P.aut R i z)) (R.mem_sub.mp hz) (P.curve_aut R i z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.transport (i : κ) (r : ℚˣ) : MulAut N :=
  R.dilation r * P.aut R i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.curve_transport (i : κ) (r : ℚˣ) (z : N) (t : ℚ) :
    R.curve (P.transport R i r z) t = P.Φ i (R.curve z ((r:ℚ)*t)) := by
  change R.curve (R.scale (r:ℚ) (P.aut R i z)) t = _
  rw [R.curve_scale,P.curve_aut]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.transport_base (i : κ) (r : ℚˣ) (z : N) :
    R.clip z = 1 ↔ R.clip (P.transport R i r z) = 1 := by
  rw [P.aut_base R i z,R.clip_iff,R.clip_iff,P.curve_transport,P.curve_aut,show (r:ℚ)*0 = 0 by simp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.transport_sub (hp : P.Good p) (i : κ) {z : N} {s : Bool}
    {r : ℚˣ} (hr : E396LiftIntegral p (r:ℚ)) (hz : z ∈ R.sub hp.group s) :
    P.transport R i r z ∈ R.sub hp.group s :=
  R.sub_scale hr (P.aut_sub R hp i hz)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.transport_back_sub (hp : P.Good p) (i : κ) {z : N} {s : Bool}
    {r : ℚˣ} (hr : E396LiftIntegral p (↑r⁻¹:ℚ)) (hz : z ∈ R.sub hp.group s) :
    (P.transport R i r).symm z ∈ R.sub hp.group s :=
  P.aut_sub R hp (P.rev i) (R.sub_scale hr hz)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.transport_drop (hp : P.Good p) (i : κ) {z : N} {s : Bool}
    {r : ℚˣ} (hr : E396LiftRes p (r:ℚ) 0) (hz : z ∈ R.sub hp.group s) :
    P.transport R i r z ∈ R.sub hp.group true :=
  R.sub_drop hr (P.aut_sub R hp i hz)
end
end

               
section
open Finset Filter
noncomputable section

                                                                      
                                                                     
                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJGraph {V A J κ : Type} {n : ℕ} {G : E396Nil (Fin n)}
    (P : G.RJAlphabet κ) (W : E396LiftGraph V (E396LiftLabel A J)) (k M D Hgt : ℕ) where
  ordered : Monotone G.w
  hw : ∀ i, G.w i ≤ k
  label : A → ℕ
  hinj : Function.Injective label
  primes : ∀ p, (label p).Prime
  lower : ∀ p, M ≤ label p
  upper : ∀ p, label p ≤ 2*M
  hM : 0 < M
  hD : 0 < D
  hHgt : 0 < Hgt
  j : V → E396LiftLabel A J → κ
  γ : V → E396LiftLabel A J → E396JetIdx G.w → ℝ
  height : ∀ x a, W.ok x a → E396JetHeight G.w D Hgt (γ x a)

variable {V A J κ N : Type} [Group N] {n k M D Hgt : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.fill (x : E396JetIdx G.w → ℝ) : N := by
  classical
  exact if h : ∃ z, R.jet z = x then h.choose else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.fill_eq {x : E396JetIdx G.w → ℝ}
    (hx : E396JetHeight G.w D Hgt x) : R.jet (R.fill x) = x := by
  unfold fill
  rw [dite_eq_left (R.jet_of_height hx)]
  exact (R.jet_of_height hx).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJGraph.Ready : Prop where
  den : ∀ p, ¬B.label p ∣ D
  good : ∀ p, P.Good (B.label p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.ready [Fintype κ] (hD : D < M)
    (hM : ∀ p ≥ M, Nat.Prime p → P.Good p) : B.Ready :=
  ⟨fun p h => hD.not_ge ((B.lower p).trans (Nat.le_of_dvd B.hD h)),
    fun p => hM _ (B.lower p) (B.primes p)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.away {a b : A} (h : a ≠ b) : ¬B.label b ∣ B.label a :=
  fun hd => h (B.hinj ((Nat.prime_dvd_prime_iff_eq (B.primes b) (B.primes a)).mp hd).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.unit (p : A) : ℚˣ :=
  Units.mk0 (B.label p:ℚ) (by exact_mod_cast (B.primes p).ne_zero)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.ratio (a : E396LiftLabel A J) : ℚˣ :=
  B.unit a.2.1 / B.unit a.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.ratio_coe (a : E396LiftLabel A J) :
    (B.ratio a:ℚ) = (B.label a.2.1:ℚ) / B.label a.1 := by
  simp [ratio,unit]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.ratio_coe_inv (a : E396LiftLabel A J) :
    (↑(B.ratio a)⁻¹:ℚ) = (B.label a.1:ℚ) / B.label a.2.1 := by
  rw [Units.val_inv_eq_inv_val,B.ratio_coe,inv_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.edge (x : V) (a : E396LiftLabel A J) : E396LiftAction N where
  act := P.transport R (B.j x a) (B.ratio a)
  factor := R.scale (B.label a.1:ℚ)⁻¹ (R.fill (B.γ x a))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.edge_act (x : V) (a : E396LiftLabel A J) (z : N) (t : ℚ) :
    R.curve ((B.edge R x a).act z) t =
      P.Φ (B.j x a) (R.curve z ((B.label a.2.1:ℚ)/B.label a.1*t)) := by
  rw [edge,P.curve_transport,B.ratio_coe]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.edge_factor {x : V} {a : E396LiftLabel A J}
    (ha : W.ok x a) (t : ℚ) :
    R.curve (B.edge R x a).factor t =
      e396_jet_curve G.w (B.γ x a) ((t:ℝ)/B.label a.1) := by
  rw [edge,R.curve_scale,← R.curve_jet,R.fill_eq (B.height x a ha)]
  push_cast
  rw [div_eq_mul_inv,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.factor_sub (h : B.Ready) {x : V} {a : E396LiftLabel A J}
    (ha : W.ok x a) (p : A) (hap : a.1 ≠ p) :
    (B.edge R x a).factor ∈ R.sub (h.good p).group false := by
  have hh := B.height x a ha
  have he : E396JetHeight G.w D Hgt (R.jet (R.fill (B.γ x a))) := by
    rwa [R.fill_eq hh]
  exact R.sub_scale (E396LiftIntegral.natInv (B.primes p) (B.away hap))
    (R.sub_height (h.den p) he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.transport (h : B.Ready) : E396LiftTransport W N where
  edge := B.edge R
  U := fun p => R.sub (h.good p).group false
  L := fun p => R.sub (h.good p).group true
  sub := fun p => R.strong_sub (h.good p).group
  clip := R.clip
  idem := R.clip_idem
  clip_mem := fun p => R.sub_clip (h.good p).group
  regular := by
    intro x a ha p h₁ h₂
    have hu : E396LiftIntegral (B.label p) (B.ratio a:ℚ) := by
      rw [B.ratio_coe]
      exact .ratio (B.primes p) (B.away h₁) _
    have hv : E396LiftIntegral (B.label p) (↑(B.ratio a)⁻¹:ℚ) := by
      rw [B.ratio_coe_inv]
      exact .ratio (B.primes p) (B.away h₂) _
    exact ⟨fun z hz => P.transport_sub R (h.good p) _ hu hz,
      fun z hz => P.transport_back_sub R (h.good p) _ hv hz,
      fun z hz => P.transport_sub R (h.good p) _ hu hz,
      fun z hz => P.transport_back_sub R (h.good p) _ hv hz,
      B.factor_sub R h ha p h₁⟩
  drop := by
    intro x a ha he
    have hu : E396LiftRes (B.label a.2.1) (B.ratio a:ℚ) 0 := by
      rw [B.ratio_coe]
      exact E396LiftRes.natRatio (B.away he)
    exact ⟨fun z hz => P.transport_drop R (h.good a.2.1) _ hu hz,
      B.factor_sub R h ha _ he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.coord (h : B.Ready) : (B.transport R h).Coordinates n k M where
  group := G
  ordered := B.ordered
  label := B.label
  hinj := B.hinj
  primes := fun p => ⟨B.primes p,B.lower p⟩
  coord := R.coord
  sep := R.sep
  degree := fun z i => (R.degree z i).trans (B.hw i)
  one := R.one
  mul := R.mul
  inv := R.inv
  strong := fun p z hz i j hj _ _ he =>
    (((R.mem_sub (hp:=(h.good p).group)).mp hz i).strong rfl j hj).dvd_clear (B.primes p) he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.lift (h : B.Ready) : (B.coord R h).JetLift P.Φ D Hgt where
  hΦ := P.hΦ
  hw := B.hw
  hM := B.hM
  upper := B.upper
  hD := B.hD
  hHgt := B.hHgt
  j := B.j
  jr := fun x a => P.rev (B.j x a)
  γ := B.γ
  rev := fun x a _ => P.inv _
  rev' := fun x a _ => P.inv' _
  morph := fun x a _ => (P.m (B.j x a)).mul
  act := fun x a _ => B.edge_act R x a
  factor := fun _ _ ha => B.edge_factor R ha
  height := B.height


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.maps [Fintype κ] (P : G.RJAlphabet κ) (R : G.RJets N) :
    Finset (MulAut N) := by
  classical
  exact insert 1 (univ.image (P.aut R))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.map_bound [Fintype κ] (P : G.RJAlphabet κ) (R : G.RJets N) :
    (P.maps R).card ≤ Fintype.card κ + 1 := by
  classical
  unfold maps
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (le_of_eq card_univ)) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.dilations [Fintype κ] (h : B.Ready) :
    (B.transport R h).Dilations ℚˣ where
  label := B.unit
  dilation := R.dilation
  maps := P.maps R
  one := by
    classical
    exact mem_insert_self _ _
  inv := by
    classical
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · rw [inv_one]
      exact mem_insert_self _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    rw [P.aut_inv]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  comm := by
    classical
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact fun _ => Commute.one_left _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact P.aut_comm R i
  step := by
    classical
    intro x a _
    exact ⟨P.aut R (B.j x a),mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),rfl⟩
end
end

                   
section
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396JetRadius (x H q : ℝ) := 1 + |q-x|/H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRadius_lower {H : ℝ} (h : 0 < H) (x q : ℝ) : 1 ≤ e396JetRadius x H q :=
  le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRadius_sample {H s x : ℝ} (h : 1 ≤ s) (hH : s ≤ H)
    {j k : ℕ} (hj : j ≤ k) :
    e396JetRadius x H ((⌊x⌋:ℝ)+s*j) ≤ (k:ℝ)+2 := by
  have hp : 0 < H := zero_lt_one.trans_le (h.trans hH)
  have he : |(⌊x⌋:ℝ)-x| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one x],by linarith only [Int.floor_le x]⟩
  have hu : |(⌊x⌋:ℝ)+s*j-x| ≤ ((k:ℝ)+1)*H := by
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    have hj' : s*(j:ℝ) ≤ H*(k:ℝ) := mul_le_mul hH (by exact_mod_cast hj) (by positivity) hp.le
    have hs := zero_le_one.trans h
    rw [abs_of_nonneg (by positivity : 0 ≤ s*(j:ℝ))]
    linarith only [he,hj',h,hH]
  unfold e396JetRadius
  linarith only [(div_le_iff₀ hp).mpr hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRadius_move {H I K r x y q : ℝ} (hH : 0 < H) (hI : 0 < I)
    (hr : |r| ≤ 2) (hw : H ≤ K*I) (hc : |y-r*x| ≤ 2*K*I) :
    e396JetRadius y I (r*q) ≤ (2*K+1)*e396JetRadius x H q := by
  let d := |q-x|/H
  have hd : 0 ≤ d := by unfold d; positivity
  have hh : |r*q-y| ≤ (2*K*d+2*K)*I := by
    have he := abs_add_le (r*(q-x)) (r*x-y)
    rw [mul_sub,sub_add_sub_cancel,← mul_sub,abs_mul,abs_sub_comm (r*x)] at he
    have hu := mul_le_mul_of_nonneg_right hw hd
    rw [show H*d = |q-x| by unfold d; field_simp] at hu
    exact he.trans ((add_le_add (mul_le_mul hr hu (abs_nonneg _) (by norm_num)) hc).trans_eq
      (by ring))
  have hu := (div_le_iff₀ hI).mpr hh
  change 1 + |r*q-y|/I ≤ (2*K+1)*(1+d)
  linarith only [hu,hd]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRadius_near {H I K r x y : ℝ} (hH : 0 < H) (hI : 0 < I)
    (hr : |r| ≤ 2) (hr' : |r⁻¹| ≤ 2) (hr₀ : r ≠ 0)
    (hw : H ≤ K*I) (hw' : I ≤ K*H) (hc : |y-r*x| ≤ K*I) (hc' : |y-r*x| ≤ K*H)
    (q : ℝ) :
    e396JetRadius y I (r*q) ≤ (2*K+1)*e396JetRadius x H q ∧
    e396JetRadius x H q ≤ (2*K+1)*e396JetRadius y I (r*q) := by
  refine ⟨e396JetRadius_move hH hI hr hw (by linarith only [hc,abs_nonneg (y-r*x)]),?_⟩
  have hh : |x-r⁻¹*y| ≤ 2*K*H := by
    rw [show x-r⁻¹*y = r⁻¹*(r*x-y) by rw [mul_sub,inv_mul_cancel_left₀ hr₀],
      abs_mul,abs_sub_comm (r*x),mul_assoc]
    exact mul_le_mul hr' hc' (abs_nonneg _) (by norm_num)
  simpa only [inv_mul_cancel_left₀ hr₀] using
    e396JetRadius_move (q:=r*q) hI hH hr' hw' hh
end

                        
section
open Finset
noncomputable section

variable {V A J κ N : Type} [Group N] {n k M D Hgt : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.realRatio (a : E396LiftLabel A J) :=
  (B.label a.2.1:ℝ) / B.label a.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.realRatio_bound (a : E396LiftLabel A J) :
    |B.realRatio a| ≤ 2 ∧ |(B.realRatio a)⁻¹| ≤ 2 ∧ B.realRatio a ≠ 0 := by
  have hb (p q : A) : |(B.label p:ℝ)/B.label q| ≤ 2 := by
    simpa only [Nat.cast_ofNat] using e396_ratio_size (B.primes q).pos
      ((B.upper p).trans (Nat.mul_le_mul_left 2 (B.lower q)))
  unfold realRatio
  rw [inv_div]
  exact ⟨hb _ _,hb _ _,div_ne_zero (by exact_mod_cast (B.primes _).ne_zero)
    (by exact_mod_cast (B.primes _).ne_zero)⟩

                                                                    
                                                                     
                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJGraph.Observation (K T : ℕ) where
  center : V → ℝ
  width : V → ℝ
  g : V → E396JetIdx G.w → ℝ
  wide : ∀ x, (M:ℝ)^(3*(10*k+5)*T) ≤ width x
  near : ∀ x a, W.ok x a →
    let y := W.step x a
    width x ≤ K * width y ∧ width y ≤ K * width x ∧
    |center y - B.realRatio a * center x| ≤ K * width y ∧
    |center y - B.realRatio a * center x| ≤ K * width x
  step : ∀ x a, W.ok x a → ∀ q : ℝ, ∃ E,
    e396_wsize G.w (K * e396JetRadius (center x) (width x) q) E ∧
    e396_jet_curve G.w (g x) q = G.mul E (G.mul
      (P.Φ (B.j x a) (e396_jet_curve G.w (g (W.step x a)) (B.realRatio a*q)))
      (e396_jet_curve G.w (B.γ x a) (q/B.label a.1)))

variable {B} {K T : ℕ} (O : B.Observation K T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Observation.width_pos (x : V) : 0 < O.width x :=
  (pow_pos (by exact_mod_cast B.hM : 0 < (M:ℝ)) _).trans_le (O.wide x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Observation.r (x : V) (q : ℚ) :=
  e396JetRadius (O.center x) (O.width x) q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Observation.radius_lower (x : V) (q : ℚ) : 1 ≤ O.r x q :=
  e396JetRadius_lower (O.width_pos x) _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Observation.radius_upper (x : V) (j : ℕ) (hj : j ≤ k) :
    O.r x ((⌊O.center x⌋:ℚ) + (M:ℚ)^(3*(10*k+5)*T)*j) ≤ ((2*K+k+2:ℕ):ℝ) := by
  unfold r
  push_cast
  have hs : 1 ≤ (M:ℝ)^(3*(10*k+5)*T) := one_le_pow₀ (by exact_mod_cast B.hM)
  exact (e396JetRadius_sample hs (O.wide x) hj).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) K])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Observation.radius_near (x : V) (a : E396LiftLabel A J)
    (ha : W.ok x a) (q : ℚ) :
    let q' := (B.label a.2.1:ℚ)/B.label a.1*q
    O.r (W.step x a) q' ≤ ((2*K+k+2:ℕ):ℝ) * O.r x q ∧
    O.r x q ≤ ((2*K+k+2:ℕ):ℝ) * O.r (W.step x a) q' := by
  obtain ⟨hr,hr',hr₀⟩ := B.realRatio_bound a
  obtain ⟨ha,hb,hc,hd⟩ := O.near x a ha
  have hh := e396JetRadius_near (O.width_pos x) (O.width_pos (W.step x a))
    hr hr' hr₀ ha hb hc hd q
  have hl : 2*(K:ℝ)+1 ≤ ((2*K+k+2:ℕ):ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have h₁ := hh.1.trans (mul_le_mul_of_nonneg_right hl
    (zero_le_one.trans (O.radius_lower x q)))
  have h₂ := hh.2.trans (mul_le_mul_of_nonneg_right hl
    (zero_le_one.trans (e396JetRadius_lower (O.width_pos _) _ _)))
  intro q'
  unfold r q'
  push_cast at h₁ h₂ ⊢
  exact ⟨h₁,h₂⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Observation.errors (R : G.RJets N) (h : B.Ready) :
    (B.lift R h).Errors (2*K+k+2) where
  pos := by omega
  jets := R
  coord := rfl
  lhs := O.g
  start x := (⌊O.center x⌋:ℚ)
  stride _ := (M:ℚ)^(3*(10*k+5)*T)
  radius := O.r
  lower := O.radius_lower
  upper := O.radius_upper
  near := O.radius_near
  step := by
    intro x a ha q
    obtain ⟨e,he,he'⟩ := O.step x a ha q
    have hr : 0 ≤ O.r x q := zero_le_one.trans (O.radius_lower _ _)
    refine ⟨e,he.mono (mul_nonneg (Nat.cast_nonneg _) hr)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show K ≤ 2*K+k+2 by omega)) hr),?_⟩
    change e396_jet_curve G.w (O.g x) q = G.mul e (G.mul
      (P.Φ (B.j x a) (e396_jet_curve G.w (O.g (W.step x a))
        (↑((B.label a.2.1:ℚ)/B.label a.1*q):ℝ))) (R.curve (B.edge R x a).factor q))
    rw [B.edge_factor R ha]
    push_cast
    exact he'


variable [Fintype κ] [Fintype V] [DecidableEq A] {c l μ Z : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.errRate (P : G.RJAlphabet κ) (k K : ℕ) :=
  let L := G.jetArchRate P.hΦ
  let L' := 2*K+k+2
  (L * (L*L')^2 * L')^k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Observation.sample (R : G.RJets N) (h : B.Ready)
    (loc : W.Locations c l) (hT : 0 < T) (hZ : 12*(10*k+5) ≤ Z^4)
    (hm : 2 ≤ μ) (hM : μ ≤ M) (hc : c ≤ μ) (hl : l ≤ μ) (hu : Fintype.card κ + 1 ≤ μ)
    (hr : G.jetRate P.hΦ B.hw ≤ μ) (hd : D ≤ μ) (he : P.errRate k K ≤ μ) :
    (B.coord R h).Sample T (Z^4) (e396JetCost μ n k) :=
  (B.lift R h).makeSample (O.errors R h) (B.dilations R h) loc hT hZ hm hM hc hl
    ((P.map_bound R).trans hu) hr hd he (fun _ => le_rfl)
end
end

                     
section
open Filter Finset

variable {w : E396Window} {F : w.A} {H M : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {κ : Type} [Fintype κ] {n k T : ℕ} {G : E396Nil (Fin n)}

                                                                     
                                                                    
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_sample (hQ : w.StableBand F H M Q) (P : G.RJAlphabet κ)
    (hw : ∀ i, G.w i ≤ k) (hT : 0 < T) (D₀ K c l : ℕ) :
    ∀ᶠ X in w.base, let Z := Nat.log 2 X
      (∀ t, (e396JetCost Z n k t)^2048 ≤ (Q X).card^t) ∧
      (∀ {V A J N : Type} [Group N] [Fintype V] [DecidableEq A]
        {W : E396LiftGraph V (E396LiftLabel A J)} {D Hgt : ℕ}
        (B : E396Nil.RJGraph P W k (M X) D Hgt), D ≤ D₀ → (R : G.RJets N) →
        W.Locations c l → B.Observation K T →
        ∃ h : B.Ready, Nonempty ((B.coord R h).Sample T (Z^4) (e396JetCost Z n k))) := by
  obtain ⟨p,hp⟩ := eventually_atTop.1 P.good
  let C := 12*(10*k+5) + p + c + l + (Fintype.card κ+1) + G.jetRate P.hΦ hw +
    D₀ + P.errRate k K + 1
  filter_upwards [hQ.lift_growth 1,hQ.lift_growth ((16+(4*k+5)*n)*2048),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop C)] with X hm hg hZ
  let Z := Nat.log 2 X
  have hm' : Z ≤ M X := by simpa only [pow_one] using hm.2.2.1
  have hZ' : 12*(10*k+5) ≤ Z^4 :=
    (show 12*(10*k+5) ≤ Z by unfold Z; unfold C at hZ; omega).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  refine ⟨e396JetCost_le hg.2.2.2.1,?_⟩
  intro V A J N _ _ _ W D Hgt B hd R loc O
  change C ≤ Z at hZ
  unfold C at hZ
  have h : B.Ready := B.ready (by omega) (fun q hq => hp q (by omega))
  exact ⟨h,⟨O.sample R h loc hT hZ' hm.2.1 hm' (by omega) (by omega) (by omega)
    (show G.jetRate P.hΦ hw ≤ Z by omega) (by omega) (by omega)⟩⟩
end

                 
section
open Finset
noncomputable section

                                                               
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftGraph.Grid {V A J : Type}
    (W : E396LiftGraph V (E396LiftLabel A J)) (π : A → ℕ) (c X H : ℕ) where
  pos : 0 < H
  top : H ≤ X
  node : V → ℕ
  port : V → Fin c
  inside : ∀ x, node x ∈ e396_grid_nodes X H
  inj : ∀ x y, node x = node y → port x = port y → x = y
  jump : ∀ x a, W.ok x a → ∃ u : ℤ, |u| ≤ 1 ∧
    (node (W.step x a):ℤ) = node x + e396_grid_jump X H (π a.1) (π a.2.1) u

variable {V A J : Type} {W : E396LiftGraph V (E396LiftLabel A J)}
    {π : A → ℕ} {c X H M : ℕ} (L : W.Grid π c X H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Grid.loc : W.Locations c 1 where
  pos x := L.node x
  port := L.port
  inj x y h := L.inj x y (by exact_mod_cast h)
  label p := e396_grid_label X H (π p)
  step := by
    intro x a ha
    obtain ⟨u,hu,he⟩ := L.jump x a ha
    rw [he,e396_grid_jump]
    push_cast
    rw [add_sub_cancel_left,add_sub_cancel_left]
    exact hu

include L in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.card [Fintype V] : Fintype.card V ≤ X/H*c := by
  let f (x : V) : Fin (X/H) × Fin c := (⟨L.node x,mem_range.mp (L.inside x)⟩,L.port x)
  have hi : Function.Injective f := by
    intro x y he
    exact L.inj x y (congrArg Fin.val (Prod.mk.inj he).1) (Prod.mk.inj he).2
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Grid.center (x : V) := e396_grid_node X H (L.node x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.range (x : V) :
    (X:ℝ) ≤ L.center x ∧ L.center x ≤ 2*X :=
  e396_grid_node_range L.pos L.top (mem_range.mp (L.inside x)).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.close (hp : ∀ p, (π p).Prime) (hu : ∀ p, π p ≤ 2*M)
    (hl : ∀ p, M ≤ π p) (x : V) (a : E396LiftLabel A J) (ha : W.ok x a) :
    |L.center (W.step x a) - (π a.2.1:ℝ)/π a.1 * L.center x| ≤ 16*H := by
  obtain ⟨u,hu',he⟩ := L.jump x a ha
  exact e396_grid_jump_node L.pos L.top (L.inside x) (L.inside (W.step x a))
    (hp _).pos (hp _).pos ((hu _).trans (Nat.mul_le_mul_left 2 (hl _))) hu' he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.geometric (hp : ∀ p, (π p).Prime) (hu : ∀ p, π p ≤ 2*M)
    (hl : ∀ p, M ≤ π p) (U : Finset V) :
    W.geometric U π L.center (16*H) := by
  intro x hx a ha hy
  rw [mul_comm (L.center x)]
  exact L.close hp hu hl x a ha
end
end
