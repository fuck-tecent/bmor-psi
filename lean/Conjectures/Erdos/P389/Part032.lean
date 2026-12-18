import Conjectures.Erdos.P389.Part031


                
section
open Polynomial Finset

variable {ι : Type} {G : E396Nil ι} {g h : ℝ → ι → ℝ} {r p : ℕ}

                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_eval_unit_poly {P : ℝ[X]} (hp : P.natDegree ≤ r) :
    E396APoly (fun _ : Unit => 1) r (fun x => P.eval (x ())) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  refine E396WPoly.sum _ (fun j (x : Unit → ℝ) => P.coeff j * x () ^ j) ?_
  intro j hj
  refine ((E396WPoly.num (w:=fun _ : Unit => 1) (d:=0) (P.coeff j)).mul
    ((E396WPoly.var (w:=fun _ : Unit => 1) ()).pow j)).mono ?_
  rw [zero_add,one_mul]
  exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_top_degree {P : ℝ[X]} (hp : P.natDegree ≤ r) (hr : 0 < r)
    (a b : ℝ) : (P.comp (C a * X + C b) - C (a^r) * P).natDegree ≤ r - 1 := by
  let Q : ℝ[X] := C a * X + C b
  have hQ : Q.natDegree ≤ 1 := by
    unfold Q
    rw [natDegree_add_C]
    exact natDegree_mul_le.trans (by simp)
  have hc : (P.comp Q).natDegree ≤ r := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp hQ).trans (by simp)
  change (P.comp Q - C (a^r) * P).natDegree ≤ r - 1
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub,coeff_C_mul]
  by_cases hn' : r < n
  · rw [coeff_eq_zero_of_natDegree_lt (hc.trans_lt hn'),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn'),mul_zero,sub_zero]
  have en : n = r := by omega
  subst n
  rcases hp.eq_or_lt with he|hl
  · by_cases ha : a = 0
    · simp [Q,ha,coeff_C,hr.ne',zero_pow hr.ne']
    have hdeg : Q.natDegree = 1 := by
      unfold Q
      rw [natDegree_add_C,natDegree_C_mul_X a ha]
    have hlead : Q.leadingCoeff = a := by
      rw [leadingCoeff,hdeg]
      simp [Q]
    have h := P.coeff_comp_degree_mul_degree (show Q.natDegree ≠ 0 by omega)
    rw [hlead,Polynomial.leadingCoeff,he,hdeg,mul_one] at h
    rw [h,mul_comm,sub_self]
  · have hl' : (P.comp Q).natDegree < r := by
      rw [natDegree_comp]
      exact lt_of_le_of_lt ((Nat.mul_le_mul_left P.natDegree hQ).trans (by rw [mul_one])) hl
    rw [coeff_eq_zero_of_natDegree_lt hl',coeff_eq_zero_of_natDegree_lt hl,mul_zero,sub_zero]

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.SameTop (G : E396Nil ι) (g h : ℝ → ι → ℝ) :=
  ∀ i, E396APoly (fun _ : Unit => 1) (G.w i - 1) (fun x => g (x ()) i - h (x ()) i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.unitPoly (hg : G.Seq g) :
    E396WMap false (fun _ : Unit => 1) G.w (fun x => g (x ())) :=
  hg.poly (E396WPoly.var (w:=fun _ : Unit => 1) ())

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.SameTop.trans {k : ℝ → ι → ℝ}
    (h₁ : G.SameTop g h) (h₂ : G.SameTop h k) : G.SameTop g k := by
  intro i
  simpa only [sub_add_sub_cancel] using (h₁ i).add (h₂ i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.SameTop.seq (h₁ : G.SameTop g h) (hg : G.Seq g) : G.Seq h := by
  intro i
  have ha := (hg.unitPoly i).sub ((h₁ i).mono (Nat.sub_le _ _))
  simp only [sub_sub_cancel] at ha
  obtain ⟨P,hP,hval⟩ := ha.diag_polynomial
  exact ⟨P,hP,fun t => (hval t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.SameTop.sub_poly (h₁ : G.SameTop g h) (hg : G.Seq g)
    {χ : (ι → ℝ) → ℝ} (hχ : E396APoly G.w r χ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ r-1 ∧ ∀ t : ℝ, Q.eval t = χ (g t) - χ (h t) := by
  have hdiff := hχ.diff (t:=1) hg.unitPoly (h₁.seq hg).unitPoly
    (by intro i hi; exact (Nat.not_lt.mpr (G.pos i) hi).elim) (fun i _ => h₁ i)
  exact hdiff.diag_polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.SameTop.coeff_eq (h₁ : G.SameTop g h) (hg : G.Seq g)
    {χ : (ι → ℝ) → ℝ} (hχ : E396APoly G.w r χ) (hr : 0 < r)
    {P Q : ℝ[X]} (hP : ∀ t : ℝ, P.eval t = χ (g t)) (hQ : ∀ t : ℝ, Q.eval t = χ (h t)) :
    P.coeff r = Q.coeff r := by
  obtain ⟨R,hR,hval⟩ := h₁.sub_poly hg hχ
  have he : P-Q = R := Polynomial.funext fun t => by rw [eval_sub,hP,hQ,hval]
  rw [← sub_eq_zero,← coeff_sub,he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.affine_top (hg : G.Seq g) (a b : ℝ) :
    G.SameTop (fun t => g (a*t+b)) (fun t i => a^G.w i * g t i) := by
  intro i
  obtain ⟨P,hP,hval⟩ := hg i
  simp_rw [hval]
  simpa only [eval_sub,eval_comp,eval_add,eval_X,eval_mul,eval_C] using
    e396_eval_unit_poly (e396_affine_top_degree hP (G.pos i) a b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.left_top (hg : G.Seq g) (u : ι → ℝ) :
    G.SameTop (fun t => G.mul u (g t)) g := by
  have ha : E396WMap false (fun _ : Unit => 1) G.w (fun _ => u) := .const _ (by simp)
  have hb : E396WMap false (fun _ : Unit => 1) G.w (fun _ => 0) := .zero
  intro i
  have hd := (G.mul_poly i).real.diff (t:=1) (ha.pair hg.unitPoly) (hb.pair hg.unitPoly)
    (by rintro (a|a) h <;> exact (Nat.not_lt.mpr (G.pos a) h).elim)
    (by
      rintro (a|a) _
      · exact E396WPoly.num (u a - 0)
      · change E396APoly _ _ (fun x => g (x ()) a - g (x ()) a)
        simp only [sub_self]
        exact .zero)
  change E396APoly _ _ (fun x => G.mul u (g (x ())) i - G.mul 0 (g (x ())) i) at hd
  simpa only [G.zero_mul] using hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.right_top (hg : G.Seq g) (z : ι → ℝ) :
    G.SameTop (fun t => G.mul (g t) z) g := by
  intro i
  have hd := G.diff_mul (t:=1) (c:=z) (f:=fun x => x i) (rat:=false)
    (by simp) (by intro a h; exact (Nat.not_lt.mpr (G.pos a) h).elim) (.var i)
  exact hd.comp hg.unitPoly

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.translated_affine_top (hg : G.Seq g) (u z : ι → ℝ) (a b : ℝ) :
    G.SameTop (fun t => G.mul u (G.mul (g (a*t+b)) z))
      (fun t i => a^G.w i * g t i) :=
  (((hg.reparam a b).group_mul (G.seq_const z)).left_top u).trans
    (((hg.reparam a b).right_top z).trans (hg.affine_top a b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.translated_affine (hper : G.Period g p) (u : ι → ℝ)
    {z : ι → ℝ} (hz : e396_intPoint z) (a b : ℤ) :
    G.Period (fun t => G.mul u (G.mul (g (a*t+b)) z)) p := by
  intro n
  have he := hper.periodic.zsmul a (a*n+b)
  change G.proj (g (a*n+b+a • (p:ℤ):ℤ)) = G.proj (g (a*n+b:ℤ)) at he
  rw [zsmul_eq_mul,Int.cast_id,show a*n+b+a*p = a*(n+p)+b by ring] at he
  rw [Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_add,Int.cast_mul] at he
  simp only [Int.cast_add,Int.cast_natCast]
  rw [← G.assoc u _ z,← G.assoc u _ z,G.proj_mul_int _ hz,G.proj_mul_int _ hz]
  obtain ⟨c,hc,he⟩ := (G.proj_eq_mul _ _).mp he
  rw [← he,← G.assoc,G.proj_mul_int _ hc]
end

                 
section
open Finset

                                                                   
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Shape (α : Type) where
  top : Finset (Finset α)
  base : Finset (Finset α)
  down : ∀ ⦃U T⦄, U ⊆ T → T ∈ top → U ∈ top
  down_base : ∀ ⦃U T⦄, U ⊆ T → T ∈ base → U ∈ base

variable {α ι : Type} [DecidableEq α]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.kernel (Ω Δ : E396Shape α) : E396Shape α where
  top := Ω.top
  base := Ω.base ∪ Δ.top
  down := Ω.down
  down_base := fun _ _ h hu => mem_union.mpr ((mem_union.mp hu).imp
    (Ω.down_base h) (Δ.down h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.free (s : Finset (Finset α))
    (h : ∀ ⦃U T⦄, U ⊆ T → T ∈ s → U ∈ s) : E396Shape α :=
  ⟨s,∅,h,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.rooted (s : Finset (Finset α))
    (h : ∀ ⦃U T⦄, U ⊆ T → T ∈ s → U ∈ s) : E396Shape α where
  top := s
  base := {∅}
  down := h
  down_base := by
    intro U T hu ht
    rw [mem_singleton] at ht
    rw [mem_singleton]
    exact Subset.antisymm (ht ▸ hu) (empty_subset _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.cube [Fintype α] (root : Bool) : E396Shape α :=
  if root then E396Shape.rooted univ (by simp) else E396Shape.free univ (by simp)

variable (G : E396Nil ι) (Ω : E396Shape α)

                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.Coord :=
  {p : Finset α × ι // p.1 ∈ Ω.top ∧ p.1 ∉ Ω.base ∧ p.1.card ≤ G.w p.2}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configWeight (p : G.Coord Ω) := G.w p.val.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.faceCoeff (u : G.Coord Ω → ℝ) (S : Finset α) (i : ι) : ℝ :=
  if h : S ∈ Ω.top ∧ S ∉ Ω.base ∧ S.card ≤ G.w i then u ⟨(S,i),h⟩ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.evalFace (u : G.Coord Ω → ℝ) (T : Finset α) (i : ι) : ℝ :=
  ∑ S ∈ T.powerset, G.faceCoeff Ω u S i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.recover (c : Finset α → ι → ℝ) (p : G.Coord Ω) : ℝ :=
  e389Coef (fun S => c S p.val.2) p.val.1
end

                
section
open Finset
noncomputable section

variable {α : Type} [DecidableEq α]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_dirCoef (r : ℕ) (m : ℤ) (d : α → ℤ) (S : Finset α) :=
  e389Coef (fun T => ((m + ∑ a ∈ T, d a : ℤ):ℝ)^r) S

omit [DecidableEq α] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dirCoef_empty (r : ℕ) (m : ℤ) (d : α → ℤ) :
    e396_dirCoef r m d ∅ = (m:ℝ)^r := by simp [e396_dirCoef,e389Coef]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dirCoef_insert (r : ℕ) (m : ℤ) (d : α → ℤ) {S : Finset α}
    {a : α} (ha : a ∉ S) :
    e396_dirCoef r m d (insert a S) =
      ∑ j ∈ range r, (d a:ℝ)^(r-j) * (r.choose j:ℝ) * e396_dirCoef j m d S := by
  have he (T : Finset α) (hT : T ∈ S.powerset) :
      ((m + ∑ b ∈ insert a T, d b : ℤ):ℝ)^r - ((m + ∑ b ∈ T, d b : ℤ):ℝ)^r =
        ∑ j ∈ range r, (d a:ℝ)^(r-j) * (r.choose j:ℝ) *
          ((m + ∑ b ∈ T, d b : ℤ):ℝ)^j := by
    have hne : a ∉ T := fun h => ha (mem_powerset.mp hT h)
    rw [sum_insert hne,add_comm (d a),← add_assoc,Int.cast_add,add_pow,sum_range_succ]
    simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
    refine sum_congr rfl fun j _ => ?_
    ring
  unfold e396_dirCoef
  rw [e389Coef_insert _ ha]
  unfold e389Coef
  simp_rw [mul_sum]
  rw [sum_comm (s:=range r)]
  refine sum_congr rfl fun T hT => ?_
  rw [he T hT,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dir_coef_degree (r : ℕ) (m : ℤ) (d : α → ℤ) (S : Finset α) (h : r < S.card) :
    e389Coef (fun T => ((m + ∑ a ∈ T, d a : ℤ):ℝ)^r) S = 0 := by
  change e396_dirCoef r m d S = 0
  induction S using Finset.induction_on generalizing r with
  | empty => simp at h
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at h
    rw [e396_dirCoef_insert r m d ha]
    refine sum_eq_zero fun j hj => ?_
    rw [ih j ((mem_range.mp hj).trans_le (Nat.le_of_lt_succ h)),mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dirCoef_support (r : ℕ) (m : ℤ) {d : α → ℤ} {S : Finset α}
    {a : α} (ha : a ∈ S) (hd : d a = 0) : e396_dirCoef r m d S = 0 := by
  rw [← insert_erase ha,e396_dirCoef_insert _ _ _ (notMem_erase _ _)]
  refine sum_eq_zero fun j hj => ?_
  rw [hd,Int.cast_zero,zero_pow (Nat.sub_pos_of_lt (mem_range.mp hj)).ne',zero_mul,zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dirCoef_nonneg (r : ℕ) {m : ℤ} (hm : 0 ≤ m) {d : α → ℤ}
    (hd : ∀ a, 0 ≤ d a) (S : Finset α) : 0 ≤ e396_dirCoef r m d S := by
  induction S using Finset.induction_on generalizing r with
  | empty => rw [e396_dirCoef_empty]; positivity
  | @insert a S ha ih =>
    rw [e396_dirCoef_insert _ _ _ ha]
    refine sum_nonneg fun j _ => mul_nonneg ?_ (ih j)
    have := hd a
    positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dirCoef_pos (r : ℕ) {m : ℤ} (hm : 0 ≤ m) {d : α → ℤ}
    (hd : ∀ a, 0 ≤ d a) {S : Finset α} (hp : ∀ a ∈ S, 0 < d a)
    (hr : S.card ≤ r) (hs : S = ∅ → r = 0 ∨ 0 < m) :
    0 < e396_dirCoef r m d S := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    rw [e396_dirCoef_empty]
    rcases hs rfl with rfl | h <;> positivity
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hr
    rw [e396_dirCoef_insert _ _ _ ha]
    have hn := hp a (mem_insert_self _ _)
    refine sum_pos' (fun j _ => mul_nonneg (by positivity)
      (e396_dirCoef_nonneg j hm hd S)) ⟨S.card,mem_range.mpr hr,?_⟩
    have hc := Nat.choose_pos (show S.card ≤ r by omega)
    exact mul_pos (by positivity) (ih S.card (fun b hb => hp b (mem_insert_of_mem hb))
      le_rfl (fun h => Or.inl (h ▸ card_empty)))
end
end

                 
section
open Finset
noncomputable section

variable {ι : Type} {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wdilate (w : ι → ℕ) (q : ℤ) (x : ι → ℝ) (i : ι) := (q:ℝ)^(w i) * x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.int_const_mul (hf : E396RPoly w d f) (q : ℤ) :
    E396RPoly w d (fun x => (q:ℝ) * f x) := by
  simpa only [Rat.cast_intCast,Nat.zero_add] using
    (E396WPoly.ratCast (d:=0) (q:ℚ)).mul hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.int_pow_mul (hf : E396RPoly w d f) (q : ℤ) (r : ℕ) :
    E396RPoly w d (fun x => (q:ℝ)^r * f x) := by
  simpa only [Int.cast_pow] using hf.int_const_mul (q^r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdilate_map (w : ι → ℕ) (q : ℤ) : E396WMap true w w (e396_wdilate w q) :=
  fun i => (E396WPoly.var i).int_pow_mul q (w i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.dilate_error (hf : E396RPoly w d f) (hw : ∀ i, 0 < w i) (q : ℤ) :
    E396RPoly w (d-1) (fun x => (q:ℝ)^d * f x - f (e396_wdilate w q x)) := by
  induction hf with
  | const _ _ => simp only [pow_zero,one_mul,sub_self]; exact .zero
  | var i => simp only [e396_wdilate,sub_self]; exact .zero
  | add _ _ h₁ h₂ =>
    simpa only [mul_add,add_sub_add_comm] using h₁.add h₂
  | @mul d e f g hf hg ihf ihg =>
    have hL : E396RPoly w (d+e-1) (fun x =>
        ((q:ℝ)^d * f x - f (e396_wdilate w q x)) * ((q:ℝ)^e * g x)) := by
      by_cases h : d = 0
      · subst d
        have h0 (x) := hf.agree x (e396_wdilate w q x) (fun i hi => by have := hw i; omega)
        simp only [pow_zero,one_mul,sub_eq_zero.mpr (h0 _),zero_mul]
        exact .zero
      exact .mono (ihf.mul (hg.int_pow_mul q e)) (by omega)
    have hR : E396RPoly w (d+e-1) (fun x =>
        f (e396_wdilate w q x) * ((q:ℝ)^e * g x - g (e396_wdilate w q x))) := by
      by_cases h : e = 0
      · subst e
        have h0 (x) := hg.agree x (e396_wdilate w q x) (fun i hi => by have := hw i; omega)
        simp only [pow_zero,one_mul,sub_eq_zero.mpr (h0 _),mul_zero]
        exact .zero
      exact .mono ((hf.comp (e396_wdilate_map w q)).mul ihg) (by omega)
    convert hL.add hR using 1
    ext x
    rw [pow_add]
    ring
  | @mono d e f hf hle ih =>
    rcases hle.eq_or_lt with rfl | h
    · exact ih
    exact .mono ((hf.int_pow_mul q e).sub (hf.comp (e396_wdilate_map w q))) (by omega)
end
end

                
section
open Finset
noncomputable section

variable {α ι : Type} (G : E396Nil ι) (Ω : E396Shape α)
    (m : ℤ) (d : α → ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.dir (x : ι → ℝ) : G.Coord Ω → ℝ :=
  G.recover Ω (fun T => e396_wdilate G.w (m+∑a∈T,d a) x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_apply (x : ι → ℝ) (p : G.Coord Ω) :
    G.dir Ω m d x p = e396_dirCoef (G.w p.val.2) m d p.val.1 * x p.val.2 := by
  simp only [dir,recover,e396_wdilate,e396_dirCoef,e389Coef,sum_mul,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_zero : G.dir Ω m d 0 = 0 := by
  ext p
  simp only [G.dir_apply,Pi.zero_apply,MulZeroClass.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_add (x y : ι → ℝ) :
    G.dir Ω m d (x+y) = G.dir Ω m d x + G.dir Ω m d y := by
  ext p
  simp only [G.dir_apply,Pi.add_apply,mul_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_smul (t : ℝ) (x : ι → ℝ) :
    G.dir Ω m d (t • x) = t • G.dir Ω m d x := by
  ext p
  simp only [G.dir_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm t]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_poly : E396WMap true G.w (G.configWeight Ω) (G.dir Ω m d) := by
  intro p
  simp only [G.dir_apply,e396_dirCoef,e389Coef,sum_mul]
  refine E396WPoly.sum _ (fun T x => (-1:ℝ)^(p.val.1.card - T.card) *
    ((m+∑ a ∈ T,d a:ℤ):ℝ)^(G.w p.val.2) * x p.val.2) ?_
  intro T _
  simpa only [E396Nil.configWeight,Int.cast_neg,Int.cast_one,mul_assoc] using
    (((E396WPoly.var (w:=G.w) p.val.2).int_pow_mul (m+∑ a ∈ T,d a) (G.w p.val.2)).int_pow_mul
      (-1) (p.val.1.card - T.card))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_single_low [DecidableEq ι] (i : ι) (t : ℝ)
    (p : G.Coord Ω) (hp : G.configWeight Ω p < G.w i) :
    G.dir Ω m d (Pi.single i t) p = 0 := by
  rw [G.dir_apply,Pi.single_eq_of_ne (show p.val.2 ≠ i by
    intro he
    exact hp.ne (congrArg G.w he)),MulZeroClass.mul_zero]
end
end

                   
section
open Finset

variable {α ι : Type} [DecidableEq α]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sum_coef (f : Finset α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powerset, e389Coef f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [e389Coef]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha,ih]
    calc
      _ = f s + ∑ t ∈ s.powerset, e389Coef (fun u => f (insert a u) - f u) t := by
        congr 1
        exact sum_congr rfl fun t ht => e389Coef_insert f (fun h => ha ((mem_powerset.mp ht) h))
      _ = _ := by rw [ih]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_coef_sum (f : Finset α → ℝ) (s : Finset α) :
    e389Coef (fun t => ∑ u ∈ t.powerset, f u) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [e389Coef]
  | @insert a s ha ih =>
    rw [e389Coef_insert _ ha,← ih (fun u => f (insert a u))]
    unfold e389Coef
    refine sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha ((mem_powerset.mp ht) h)
    dsimp only
    rw [sum_powerset_insert hat]
    ring

variable (G : E396Nil ι) (Ω : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.faceCoeff_apply (u : G.Coord Ω → ℝ) (p : G.Coord Ω) :
    G.faceCoeff Ω u p.val.1 p.val.2 = u p := by
  rcases p with ⟨⟨S,i⟩,hp⟩
  exact dite_eq_left hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_zero (T : Finset α) : G.evalFace Ω 0 T = 0 := by
  ext i
  simp [evalFace,faceCoeff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_base (u : G.Coord Ω → ℝ) {T : Finset α} (hT : T ∈ Ω.base) :
    G.evalFace Ω u T = 0 := by
  ext i
  apply sum_eq_zero
  intro S hs
  have hh := Ω.down_base (mem_powerset.mp hs) hT
  simp [faceCoeff,hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.recover_evalFace (u : G.Coord Ω → ℝ) :
    G.recover Ω (G.evalFace Ω u) = u := by
  ext p
  unfold recover evalFace
  rw [e396_coef_sum, G.faceCoeff_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_ext {u v : G.Coord Ω → ℝ}
    (h : ∀ T ∈ Ω.top, G.evalFace Ω u T = G.evalFace Ω v T) : u = v := by
  rw [← G.recover_evalFace Ω u,← G.recover_evalFace Ω v]
  ext p
  unfold recover e389Coef
  apply sum_congr rfl
  intro S hs
  dsimp only
  rw [h S (Ω.down (mem_powerset.mp hs) p.property.1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_recover (c : Finset α → ι → ℝ)
    (hb : ∀ T ∈ Ω.base, c T = 0)
    (hd : ∀ T ∈ Ω.top, ∀ i, G.w i < T.card → e389Coef (fun S => c S i) T = 0)
    (T : Finset α) (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.recover Ω c) T = c T := by
  ext i
  refine Eq.trans ?_ (e396_sum_coef (fun S => c S i) T)
  apply sum_congr rfl
  intro S hs
  have ht := Ω.down (mem_powerset.mp hs) hT
  unfold faceCoeff
  split
  · rfl
  · rename_i h
    symm
    by_cases hS : S ∈ Ω.base
    · apply sum_eq_zero
      intro U hu
      dsimp only
      simp [hb U (Ω.down_base (mem_powerset.mp hu) hS)]
    · exact hd S ht i (lt_of_not_ge (fun e => h ⟨ht,hS,e⟩))
end

                 
section
open Finset

variable {α β ι : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sum_powerset_map {M : Type*} [AddCommMonoid M]
    (e : β ↪ α) (T : Finset β) (g : Finset α → M) :
    ∑ S ∈ (T.map e).powerset, g S = ∑ U ∈ T.powerset, g (U.map e) := by
  symm
  refine sum_bij (fun U _ => U.map e)
    (fun U hu => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu)))
    (fun _ _ _ _ he => map_injective _ he) ?_ (fun _ _ => rfl)
  intro S hs
  have hh := mem_powerset.mp hs
  have he : (S.preimage e e.injective.injOn).map e = S := by
    refine Subset.antisymm (map_subset_iff_subset_preimage.mpr (subset_refl _)) ?_
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp (hh ha)
    exact mem_map.mpr ⟨b,mem_preimage.mpr ha,rfl⟩
  exact ⟨_,mem_powerset.mpr (map_subset_map.mp (he ▸ hh : _)),he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_face_emb (T : Finset α) : Fin T.card ↪ α :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_face_emb_univ (T : Finset α) : univ.map (e396_face_emb T) = T := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (T.equivFin.symm j).property
  · intro hi
    refine mem_map.mpr ⟨T.equivFin ⟨i,hi⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨i,hi⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_coef_map_delta {k : ℕ} (e : Fin k ↪ α) (f : Finset α → ℝ) :
    e389Coef f (univ.map e) = e396_wdelta (fun z : Unit → ℝ => z ())
      (fun S _ => f (S.map e)) := by
  rw [e389Coef,e396_sum_powerset_map]
  simp only [card_map,card_univ,Fintype.card_fin,e396_wdelta]

variable [DecidableEq α] (G : E396Nil ι) (Ω : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_weighted (u : G.Coord Ω → ℝ) (k : ℕ) (e : Fin k ↪ α) :
    E396WCube G.w (fun S => G.evalFace Ω u (S.map e)) := by
  refine ⟨fun S => G.faceCoeff Ω u (S.map e),?_,?_⟩
  · intro S i hi
    simp [faceCoeff,not_le.mpr hi]
  · intro S
    ext i
    simp only [evalFace,e396_sum_powerset_map,Finset.sum_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_recover_cube (c : Finset α → ι → ℝ)
    (hb : ∀ T ∈ Ω.base, c T = 0)
    (hd : ∀ k (e : Fin k ↪ α), E396WCube G.w (fun S => c (S.map e)))
    (T : Finset α) (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.recover Ω c) T = c T := by
  refine G.evalFace_recover Ω c hb ?_ T hT
  intro U _ i hi
  rw [← e396_face_emb_univ U, e396_coef_map_delta]
  exact (hd _ (e396_face_emb U)).delta_zero i hi
end

             
section
open Finset Polynomial
noncomputable section

variable {α ι : Type} (G : E396Nil ι) (Ω : E396Shape α) (g : ℝ → ι → ℝ)
    (x : ℤ) (h : α → ℤ) (m : ℤ) (d : α → ℤ) (y z : ι → ℝ)

                                                                  
                                                                  
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configLine (t : ℝ) : G.Coord Ω → ℝ :=
  G.recover Ω (fun T => G.mul (G.inv y) (G.mul
    (g (((m+∑a∈T,d a:ℤ):ℝ)*t + ((x+∑a∈T,h a:ℤ):ℝ))) z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.recover_unit_poly {c : ℝ → Finset α → ι → ℝ}
    (p : G.Coord Ω) {r : ℕ}
    (hc : ∀ T, E396APoly (fun _ : Unit => 1) r (fun u => c (u ()) T p.val.2)) :
    E396APoly (fun _ : Unit => 1) r (fun u => G.recover Ω (c (u ())) p) := by
  refine E396WPoly.sum _ (fun T u => (-1:ℝ)^(p.val.1.card - T.card) *
    c (u ()) T p.val.2) ?_
  intro T _
  simpa only [zero_add] using (E396WPoly.num (w:=fun _ : Unit => 1) (d:=0)
    ((-1:ℝ)^(p.val.1.card - T.card))).mul (hc T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.recover_sub (c e : Finset α → ι → ℝ) (p : G.Coord Ω) :
    G.recover Ω c p - G.recover Ω e p =
      G.recover Ω (fun T => c T - e T) p := by
  simp only [recover,e389Coef,Pi.sub_apply,mul_sub,sum_sub_distrib]

variable [DecidableEq α]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_configLine (hg : G.Seq g)
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    (hy : ∅ ∈ Ω.base → y = G.mul (g x) z)
    (t : ℝ) (T : Finset α) (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.configLine Ω g x h m d y z t) T =
      G.mul (G.inv y) (G.mul (g (((m+∑a∈T,d a:ℤ):ℝ)*t + ((x+∑a∈T,h a:ℤ):ℝ))) z) := by
  unfold configLine
  refine G.evalFace_recover_cube Ω _ ?_ ?_ T hT
  · intro U hU
    obtain rfl := hΩ U hU
    simp [hm hU,hy hU,G.inv_mul]
  intro k e
  have hs := (G.seq_const (G.inv y)).group_mul (hg.group_mul (G.seq_const z))
  have he (S : Finset (Fin k)) :
      ((m+∑a∈S.map e,d a:ℤ):ℝ)*t + ((x+∑a∈S.map e,h a:ℤ):ℝ) =
      ((m:ℝ)*t + x) + ∑ i ∈ S, ((d (e i):ℝ)*t + h (e i)) := by
    simp only [sum_map,Int.cast_add,Int.cast_sum,sum_add_distrib,← sum_mul]
    ring
  simp_rw [he]
  exact hs.weighted _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.proj_evalFace_configLine (hg : G.Seq g)
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    (hy : ∅ ∈ Ω.base → y = G.mul (g x) z) (hz : e396_intPoint z)
    (n : ℤ) (T : Finset α) (hT : T ∈ Ω.top) :
    G.proj (G.mul y (G.evalFace Ω (G.configLine Ω g x h m d y z n) T)) =
      G.proj (g (x+m*n+∑a∈T,(h a+d a*n):ℤ)) := by
  rw [G.evalFace_configLine Ω g x h m d y z hg hΩ hm hy n T hT,
    G.mul_inv_cancel,G.proj_mul_int _ hz]
  congr 2
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sum,sum_add_distrib,← sum_mul]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configLine_origin [Finite ι] :
    ∃ y z, (∅ ∈ Ω.base → y = G.mul (g x) z) ∧ e396_intPoint z ∧
      (∀ i, 0 ≤ y i ∧ y i < 1) ∧ (∅ ∉ Ω.base → y = 0 ∧ z = 0) := by
  by_cases he : ∅ ∈ Ω.base
  · obtain ⟨z,hz,hb⟩ := G.lattice_cover (g x)
    exact ⟨_,z,fun _ => rfl,hz,hb,fun h => (h he).elim⟩
  · exact ⟨0,0,fun h => (he h).elim,e396_intPoint_zero,fun _ => ⟨le_rfl,zero_lt_one⟩,
      fun _ => ⟨rfl,rfl⟩⟩
end
end

                      
section
open Finset

variable {α ι κ : Type} [DecidableEq α] (G : E396Nil ι) (Ω : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.faceCoeff_poly {rat : Bool} (T : Finset α) :
    E396WMap rat (G.configWeight Ω) G.w (fun u => G.faceCoeff Ω u T) := by
  intro i
  by_cases h : T ∈ Ω.top ∧ T ∉ Ω.base ∧ T.card ≤ G.w i
  · simp only [faceCoeff,dite_eq_left h]
    exact E396WPoly.var (w:=G.configWeight Ω) ⟨(T,i),h⟩
  · simp only [faceCoeff,dite_eq_right h]
    exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_poly {rat : Bool} (T : Finset α) :
    E396WMap rat (G.configWeight Ω) G.w (fun u => G.evalFace Ω u T) := by
  intro i
  exact E396WPoly.sum T.powerset (fun U u => G.faceCoeff Ω u U i)
    (fun U _ => G.faceCoeff_poly Ω U i)

omit [DecidableEq α] in
                                                                 
                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.recover_poly {v : κ → ℕ} {rat : Bool}
    (c : (κ → ℝ) → Finset α → ι → ℝ)
    (hc : ∀ T ∈ Ω.top, E396WMap rat v G.w (fun x => c x T)) :
    E396WMap rat v (G.configWeight Ω) (fun x => G.recover Ω (c x)) := by
  intro p
  apply E396WPoly.sum p.val.1.powerset
    (fun T x => (-1:ℝ)^(p.val.1.card - T.card) * c x T p.val.2)
  intro T ht
  have hcoef : E396WPoly rat v 0 (fun _ => (-1:ℝ)^(p.val.1.card - T.card)) := by
    simpa using E396WPoly.ratCast (w:=v) (rat:=rat) (d:=0) ((-1:ℚ)^(p.val.1.card - T.card))
  have hd := hc T (Ω.down (mem_powerset.mp ht) p.property.1) p.val.2
  exact .mono (hcoef.mul hd) (by simp [configWeight])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.faceCoeff_int {u : G.Coord Ω → ℝ} (hu : e396_intPoint u) (T : Finset α) :
    e396_intPoint (G.faceCoeff Ω u T) := by
  intro i
  unfold faceCoeff
  split
  · exact hu _
  · exact ⟨0,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_int {u : G.Coord Ω → ℝ} (hu : e396_intPoint u) (T : Finset α) :
    e396_intPoint (G.evalFace Ω u T) := by
  intro i
  choose z hz using fun S => G.faceCoeff_int Ω hu S i
  refine ⟨∑ S ∈ T.powerset, z S, ?_⟩
  rw [Int.cast_sum]
  exact sum_congr rfl fun S _ => hz S

omit [DecidableEq α] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.recover_int {c : Finset α → ι → ℝ}
    (hc : ∀ T ∈ Ω.top, e396_intPoint (c T)) : e396_intPoint (G.recover Ω c) := by
  intro p
  choose z hz using fun (S : Finset α) (hS : S ∈ p.val.1.powerset) =>
    hc S (Ω.down (mem_powerset.mp hS) p.property.1) p.val.2
  refine ⟨∑ S ∈ p.val.1.powerset.attach,
    (-1:ℤ)^(p.val.1.card - S.val.card) * z S.val S.property,?_⟩
  rw [Int.cast_sum,recover,e389Coef]
  conv_rhs => rw [← sum_attach]
  apply sum_congr rfl
  intro S _
  rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,hz]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_int_iff (u : G.Coord Ω → ℝ) :
    e396_intPoint u ↔ ∀ T ∈ Ω.top, e396_intPoint (G.evalFace Ω u T) := by
  refine ⟨fun hu T _ => G.evalFace_int Ω hu T,fun h => ?_⟩
  simpa only [G.recover_evalFace] using G.recover_int Ω h
end

                 
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι) (Ω : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configMul (u v : G.Coord Ω → ℝ) : G.Coord Ω → ℝ :=
  G.recover Ω (fun T => G.mul (G.evalFace Ω u T) (G.evalFace Ω v T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configInv (u : G.Coord Ω → ℝ) : G.Coord Ω → ℝ :=
  G.recover Ω (fun T => G.inv (G.evalFace Ω u T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_configMul (u v : G.Coord Ω → ℝ) (T : Finset α)
    (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.configMul Ω u v) T = G.mul (G.evalFace Ω u T) (G.evalFace Ω v T) := by
  apply G.evalFace_recover_cube Ω _ _ _ T hT
  · intro U hu
    rw [G.evalFace_base Ω u hu,G.evalFace_base Ω v hu,G.zero_mul]
  · intro k e
    exact G.cubeProduct_of_poly k _ _ (G.evalFace_weighted Ω u k e) (G.evalFace_weighted Ω v k e)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_configInv (u : G.Coord Ω → ℝ) (T : Finset α)
    (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.configInv Ω u) T = G.inv (G.evalFace Ω u T) := by
  apply G.evalFace_recover_cube Ω _ _ _ T hT
  · intro U hu
    rw [G.evalFace_base Ω u hu]
    exact (G.mul_zero _).symm.trans (G.inv_mul 0)
  · intro k e
    exact G.cube_inv (G.evalFace_weighted Ω u k e)

                                                                     
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.config : E396Nil (G.Coord Ω) where
  w := G.configWeight Ω
  pos p := G.pos p.val.2
  mul := G.configMul Ω
  inv := G.configInv Ω
  assoc := by
    intro x y z
    apply G.evalFace_ext Ω
    intro T ht
    simp only [G.evalFace_configMul Ω _ _ T ht,G.assoc]
  zero_mul := by
    intro x
    apply G.evalFace_ext Ω
    intro T ht
    rw [G.evalFace_configMul Ω _ _ T ht,G.evalFace_zero,G.zero_mul]
  mul_zero := by
    intro x
    apply G.evalFace_ext Ω
    intro T ht
    rw [G.evalFace_configMul Ω _ _ T ht,G.evalFace_zero,G.mul_zero]
  inv_mul := by
    intro x
    apply G.evalFace_ext Ω
    intro T ht
    rw [G.evalFace_configMul Ω _ _ T ht,G.evalFace_configInv Ω _ T ht,G.inv_mul,G.evalFace_zero]
  mul_inv := by
    intro x
    apply G.evalFace_ext Ω
    intro T ht
    rw [G.evalFace_configMul Ω _ _ T ht,G.evalFace_configInv Ω _ T ht,G.mul_inv,G.evalFace_zero]
  mul_poly := by
    apply G.recover_poly Ω (fun z T =>
      G.mul (G.evalFace Ω (z ∘ Sum.inl) T) (G.evalFace Ω (z ∘ Sum.inr) T))
    intro T _
    exact G.mprod ((G.evalFace_poly Ω T).comp .fst) ((G.evalFace_poly Ω T).comp .snd)
  inv_poly := by
    apply G.recover_poly Ω (fun z T => G.inv (G.evalFace Ω z T))
    intro T _
    exact G.minv (G.evalFace_poly Ω T)
  int_mul := by
    intro x y hx hy
    exact G.recover_int Ω (fun T _ => G.int_mul (G.evalFace_int Ω hx T) (G.evalFace_int Ω hy T))
  int_inv := by
    intro x hx
    exact G.recover_int Ω (fun T _ => G.int_inv (G.evalFace_int Ω hx T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_mul (u v : G.Coord Ω → ℝ) (T : Finset α) (hT : T ∈ Ω.top) :
    G.evalFace Ω ((G.config Ω).mul u v) T = G.mul (G.evalFace Ω u T) (G.evalFace Ω v T) :=
  G.evalFace_configMul Ω u v T hT

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_inv (u : G.Coord Ω → ℝ) (T : Finset α) (hT : T ∈ Ω.top) :
    G.evalFace Ω ((G.config Ω).inv u) T = G.inv (G.evalFace Ω u T) :=
  G.evalFace_configInv Ω u T hT

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_proj_eq (u v : G.Coord Ω → ℝ) :
    (G.config Ω).proj u = (G.config Ω).proj v ↔
      ∀ T ∈ Ω.top, G.proj (G.evalFace Ω u T) = G.proj (G.evalFace Ω v T) := by
  rw [(G.config Ω).proj_eq_iff,G.config_int_iff]
  apply forall_congr'
  intro T
  apply forall_congr'
  intro hT
  rw [G.evalFace_mul Ω _ _ T hT,G.evalFace_inv Ω _ T hT,G.proj_eq_iff]

end
end

                  
section
open Finset Polynomial
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι) (Ω : E396Shape α) (g : ℝ → ι → ℝ)
    (x : ℤ) (h : α → ℤ) (m : ℤ) (d : α → ℤ) (y z : ι → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configLine_seq (hg : G.Seq g) :
    (G.config Ω).Seq (G.configLine Ω g x h m d y z) := by
  intro i
  have hseq (T : Finset α) :=
    (G.seq_const (G.inv y)).group_mul
      ((hg.reparam ((m+∑a∈T,d a:ℤ):ℝ) ((x+∑a∈T,h a:ℤ):ℝ)).group_mul (G.seq_const z))
  obtain ⟨P,hP,hval⟩ := (G.recover_unit_poly Ω
    (c:=fun t T => G.mul (G.inv y) (G.mul
      (g (((m+∑a∈T,d a:ℤ):ℝ)*t + ((x+∑a∈T,h a:ℤ):ℝ))) z))
    i (r:=G.w i.val.2) (fun T => (hseq T).unitPoly i.val.2)).diag_polynomial
  exact ⟨P,hP,fun t => (hval t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configLine_period {p : ℕ} (hg : G.Seq g) (hp : G.Period g p)
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    (hy : ∅ ∈ Ω.base → y = G.mul (g x) z) (hz : e396_intPoint z) :
    (G.config Ω).Period (G.configLine Ω g x h m d y z) p := by
  intro n
  rw [G.config_proj_eq]
  intro T hT
  rw [G.evalFace_configLine Ω g x h m d y z hg hΩ hm hy _ T hT,
    G.evalFace_configLine Ω g x h m d y z hg hΩ hm hy _ T hT]
  exact hp.translated_affine (G.inv y) hz (m+∑a∈T,d a) (x+∑a∈T,h a) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configLine_sameTop (hg : G.Seq g) :
    (G.config Ω).SameTop (G.configLine Ω g x h m d y z) (fun t => G.dir Ω m d (g t)) := by
  intro i
  simp only [configLine,dir,G.recover_sub]
  refine G.recover_unit_poly Ω
    (c:=fun t T => G.mul (G.inv y) (G.mul
      (g (((m+∑a∈T,d a:ℤ):ℝ)*t + ((x+∑a∈T,h a:ℤ):ℝ))) z) -
        e396_wdilate G.w (m+∑a∈T,d a) (g t)) i ?_
  intro T
  exact hg.translated_affine_top (G.inv y) z (m+∑a∈T,d a:ℤ) (x+∑a∈T,h a:ℤ) i.val.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configLine_coeff_eq (hg : G.Seq g)
    {η : (G.Coord Ω → ℝ) → ℝ} {r : ℕ} (hη : E396APoly (G.config Ω).w r η)
    (hr : 0 < r) {P Q : ℝ[X]}
    (hP : ∀ t : ℝ, P.eval t = η (G.configLine Ω g x h m d y z t))
    (hQ : ∀ t : ℝ, Q.eval t = η (G.dir Ω m d (g t))) :
    P.coeff r = Q.coeff r :=
  (G.configLine_sameTop Ω g x h m d y z hg).coeff_eq
    (G.configLine_seq Ω g x h m d y z hg) hη hr hP hQ

open Filter

variable {G Ω m d}

                                                                      
                                                                   
                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.configLine [DecidableEq ι] {w : E396Window}
    {f : ℕ → ℝ → ι → ℝ} (hbal : G.Balanced w f)
    {η : (G.Coord Ω → ℝ) → ℝ} {r : ℕ} (hη : E396APoly (G.config Ω).w r η)
    (ht : G.WTest r (fun x => η (G.dir Ω m d x))) (l : ℕ) (hl : 0 < l) :
    ∀ᶠ X in w.base, G.Seq (f X) →
      ∀ (x : ℤ) (h : α → ℤ) (y z : ι → ℝ) (P : Polynomial ℝ),
      (∀ t : ℝ, P.eval t = η (G.configLine Ω (f X) x h m d y z t)) →
      ∀ a : ℤ, (l:ℝ)*P.coeff r ≠ a := by
  obtain ⟨i,hi,_⟩ := ht.slope
  have hr : 0 < r := hi ▸ G.pos i
  filter_upwards [hbal r _ ht l hl] with X hb
  intro hg x h y z P hP
  obtain ⟨Q,_,hQ⟩ := hg.apply_poly ht.poly.real
  rw [G.configLine_coeff_eq Ω (f X) x h m d y z hg hη hr hP hQ]
  exact hb Q hQ
end
end

             
section
open Polynomial Finset Filter

variable {ι : Type} {G : E396Nil ι} {χ : (ι → ℝ) → ℝ}
  {p D q r : ℕ} {u C : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.gap (h : e396_clear D u) (hD : 0 < D)
    (z : ℤ) (hne : (q:ℝ) * u ≠ z) : 1 ≤ D * |(q:ℝ) * u - z| := by
  obtain ⟨a,ha⟩ := h
  have he : (D:ℝ) * ((q:ℝ) * u - z) = ((q*a-D*z:ℤ):ℝ) := by
    push_cast
    rw [ha]
    ring
  have hn : (q*a-D*z:ℤ) ≠ 0 := by
    have ht := mul_ne_zero (show (D:ℝ) ≠ 0 by positivity) (sub_ne_zero.mpr hne)
    rw [he] at ht
    exact_mod_cast ht
  rw [← abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D),← abs_mul,he]
  exact_mod_cast (show 1 ≤ |(q*a-D*z:ℤ)| by have := abs_pos.mpr hn; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.period_gap (hr : 0 < r) (hD : 0 < D) (h : e396_clear (D*p) u)
    (hp : 0 < p) (hC : C*D < p) (z : ℤ) (hne : (q:ℝ) * u ≠ z) :
    C < |(q:ℝ)*u-z| * ((p^2 : ℕ):ℝ)^r := by
  have hb := h.gap (Nat.mul_pos hD hp) z hne
  rw [Nat.cast_mul] at hb
  have he : C < |(q:ℝ)*u-z| * (p:ℝ)^2 := by
    apply lt_of_mul_lt_mul_right _ (show (D:ℝ) ≥ 0 by positivity)
    refine hC.trans_le ?_
    have he := mul_le_mul_of_nonneg_left hb (show (p:ℝ) ≥ 0 by positivity)
    linarith
  refine he.trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have hs : (1:ℝ) ≤ (p:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp)
  rw [Nat.cast_pow]
  simpa only [pow_one] using pow_le_pow_right₀ hs (show 1 ≤ r from hr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.period_coeff (hχ : G.Horiz χ)
    (hc : E396APoly G.w r χ) (hr : 0 < r) :
    ∃ D : ℕ, 0 < D ∧ ∀ (p : ℕ) (g : ℝ → ι → ℝ), G.Seq g → G.Period g p →
    ∀ P : Polynomial ℝ, (∀ t, P.eval t = χ (g t)) → e396_clear (D*p) (P.coeff r) := by
  obtain ⟨k,hk⟩ := hχ.poly
  obtain ⟨K,hK,h⟩ := hk.den
  refine ⟨K * r.factorial, Nat.mul_pos hK (Nat.factorial_pos _),?_⟩
  intro p g hg hp P hP
  obtain ⟨Q,hQ,hq⟩ := hg.apply_poly hc
  have he : P=Q := Polynomial.funext fun t => (hP t).trans (hq t).symm
  apply e396_clear.period_coeff hr (he.symm ▸ hQ)
  intro n
  obtain ⟨y,hy,hy'⟩ := (G.proj_eq_mul _ _).mp (hp n).symm
  rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast] at hy'
  rw [hP,hP,← hy',hχ.law,add_sub_cancel_left]
  have hw : e396_wden G.w 1 y := by
    intro i
    simpa [e396_clear] using hy i
  simpa using h 1 y hw
end

            
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι) (Ω : E396Shape α)
    (m : ℤ) (d : α → ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_dir (x : ι → ℝ)
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    (T : Finset α) (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.dir Ω m d x) T = e396_wdilate G.w (m + ∑a∈T,d a) x := by
  refine G.evalFace_recover Ω (fun T => e396_wdilate G.w (m + ∑a∈T,d a) x) ?_ ?_ T hT
  · intro U hU
    obtain rfl := hΩ U hU
    ext i
    simp [hm hU,e396_wdilate,zero_pow (G.pos i).ne']
  intro U _ i hi
  simp only [e396_wdilate,e389Coef,← mul_assoc,← sum_mul]
  rw [← e389Coef,e396_dir_coef_degree _ _ _ _ hi,MulZeroClass.zero_mul]

variable {κ : Type} {v : κ → ℕ} {a b : (κ → ℝ) → G.Coord Ω → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.recover_diff_poly (p : G.Coord Ω) {r : ℕ}
    (h : ∀ T ∈ Ω.top, E396RPoly v r (fun x =>
      G.evalFace Ω (a x) T p.val.2 - G.evalFace Ω (b x) T p.val.2)) :
    E396RPoly v r (fun x => a x p - b x p) := by
  have he (x : κ → ℝ) : a x p - b x p =
      ∑ T ∈ p.val.1.powerset, (-1:ℝ)^(p.val.1.card - T.card) *
        (G.evalFace Ω (a x) T p.val.2 - G.evalFace Ω (b x) T p.val.2) := by
    simp only [mul_sub,sum_sub_distrib]
    exact congrArg₂ (· - ·) (congrFun (G.recover_evalFace Ω (a x)) p).symm
      (congrFun (G.recover_evalFace Ω (b x)) p).symm
  simp_rw [he]
  refine E396WPoly.sum _ (fun T x => (-1:ℝ)^(p.val.1.card - T.card) *
    (G.evalFace Ω (a x) T p.val.2 - G.evalFace Ω (b x) T p.val.2)) ?_
  intro T hT
  simpa only [Int.cast_neg,Int.cast_one] using
    (h T (Ω.down (mem_powerset.mp hT) p.property.1)).int_pow_mul (-1) (p.val.1.card-T.card)
end
end

            
section
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {χ : (ι → ℝ) → ℝ} {r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.top_index (hχ : G.Horiz χ) (hne : χ ≠ 0) :
    ∃ i : ι, E396RPoly G.w (G.w i) χ ∧ χ (Pi.single i 1) ≠ 0 := by
  let S := univ.filter (fun i => χ (Pi.single i 1) ≠ 0)
  have hs : S.Nonempty := by
    by_contra hn
    have hu := hχ.poly_bounded (d:=0) (fun i _ => by
      by_contra hi
      exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    exact hne (funext fun x => (hu.agree x 0 fun i hi => (not_lt.mpr hi (G.pos i)).elim).trans
      hχ.zero)
  obtain ⟨i,hi,hu⟩ := S.exists_max_image G.w hs
  exact ⟨i,hχ.poly_bounded (fun j hj => by
    by_contra hn
    exact hj.not_ge (hu j (mem_filter.mpr ⟨mem_univ _,hn⟩))),(mem_filter.mp hi).2⟩

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.top_smul (hχ : G.Horiz χ) (hp : E396RPoly G.w r χ)
    (x : ι → ℝ) (hx : ∀ i, G.w i < r → x i = 0) (t : ℝ) :
    χ (t • x) = t * χ x := by
  rw [← hχ.epow]
  exact hp.agree _ _ fun i hi => (G.epow_low_real hx t i hi).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.top_sum (hχ : G.Horiz χ) (hp : E396RPoly G.w r χ)
    (x : ι → ℝ) (hx : ∀ i, G.w i < r → x i = 0) :
    χ x = ∑ i, x i * χ (Pi.single i 1) := by
  have he (S : Finset ι) :
      χ (∑ i ∈ S, Pi.single i (x i)) = ∑ i ∈ S, x i * χ (Pi.single i 1) := by
    induction S using Finset.induction_on with
    | empty => simp [hχ.zero]
    | @insert i S hi ih =>
      have hz (j) (hj : G.w j < r) : (Pi.single i (x i) : ι → ℝ) j = 0 := by
        by_cases h : j = i
        · subst j
          simp [hx i hj]
        simp [h]
      have hmul : χ (Pi.single i (x i)) = x i * χ (Pi.single i 1) := by
        by_cases h : G.w i < r
        · simp [hx i h,hχ.zero]
        rw [← hχ.top_smul hp (Pi.single i 1) (fun j hj =>
          G.single_low i 1 j (hj.trans_le (le_of_not_gt h))) (x i)]
        congr 1
        ext j
        by_cases h : j = i <;> simp [h]
      rw [sum_insert hi,sum_insert hi,add_comm (Pi.single i (x i) : ι → ℝ),hp.top_add G.pos _ _ hz,
        hχ.zero,sub_zero,ih,hmul,add_comm]
  have heq : ∑ i, (Pi.single i (x i) : ι → ℝ) = x := by
    ext i
    simp [Finset.sum_apply]
  simpa only [heq] using he univ
end
end

                
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι) (Ω : E396Shape α)
    (m : ℤ) (d : α → ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_error (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    (p : G.Coord Ω) :
    E396BiPoly true G.w ((G.config Ω).w p - 1) (fun x y =>
      G.dir Ω m d (G.mul x y) p - (G.config Ω).mul (G.dir Ω m d x) (G.dir Ω m d y) p) := by
  let a := fun z : ι ⊕ ι → ℝ => G.dir Ω m d (G.mul (z ∘ Sum.inl) (z ∘ Sum.inr))
  let b := fun z : ι ⊕ ι → ℝ =>
    (G.config Ω).mul (G.dir Ω m d (z ∘ Sum.inl)) (G.dir Ω m d (z ∘ Sum.inr))
  apply G.recover_diff_poly Ω (a:=a) (b:=b) p
  intro T hT
  simp only [a,b,G.evalFace_mul Ω _ _ T hT,G.evalFace_dir Ω m d _ hΩ hm T hT]
  exact (G.mul_poly p.val.2).dilate_error (by rintro (i|i) <;> exact G.pos i) (m+∑a∈T,d a)

variable {G Ω m d} {η : (G.Coord Ω → ℝ) → ℝ} {r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.dir_defect (hη : (G.config Ω).Horiz η)
    (hp : E396RPoly (G.config Ω).w r η)
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0) (d : α → ℤ) :
    E396BiPoly true G.w (r-1) (fun x y =>
      η (G.dir Ω m d (G.mul x y)) - η (G.dir Ω m d x) - η (G.dir Ω m d y)) := by
  have ha := (G.dir_poly Ω m d).comp G.mul_poly
  have hb : E396WMap true (Sum.elim G.w G.w) (G.config Ω).w
      (fun z => (G.config Ω).mul (G.dir Ω m d (z ∘ Sum.inl)) (G.dir Ω m d (z ∘ Sum.inr))) :=
    (G.config Ω).mprod ((G.dir_poly Ω m d).comp .fst) ((G.dir_poly Ω m d).comp .snd)
  have he := hp.diff (t:=1) ha hb
    (fun p h => (not_lt.mpr ((G.config Ω).pos p) h).elim)
    (fun p _ => G.dir_error Ω m d hΩ hm p)
  unfold E396BiPoly
  simpa only [hη.law,sub_add_eq_sub_sub] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.dir_test [DecidableEq ι] (hη : (G.config Ω).Horiz η)
    (hp : E396RPoly (G.config Ω).w r η)
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    (i : ι) (hi : G.w i = r) (hne : η (G.dir Ω m d (Pi.single i 1)) ≠ 0) :
    G.WTest r (fun x => η (G.dir Ω m d x)) := by
  subst r
  have hc : E396RPoly G.w (G.w i) (fun x => η (G.dir Ω m d x)) := hp.comp (G.dir_poly Ω m d)
  have hz : η (G.dir Ω m d 0) = 0 := by rw [G.dir_zero,hη.zero]
  refine ⟨hc,hz,?_,hη.dir_defect hp hΩ hm d⟩
  obtain ⟨c,hc'⟩ := hc.rat_value (e396_ratPoint_single i)
  refine ⟨i,rfl,c,?_,?_⟩
  · intro h
    exact hne (by rw [← hc',h,Rat.cast_zero])
  intro x t
  have hs : (Pi.single i t : ι → ℝ) = t • Pi.single i (1:ℝ) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [hc.top_add G.pos x _ (G.single_low i t),hz,sub_zero,hs,G.dir_smul,
    hη.top_smul hp _ (G.dir_single_low Ω m d i 1),hc',mul_comm t]
end
end

                  
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] [Fintype α] [Fintype ι] [DecidableEq ι]
    {G : E396Nil ι} {Ω : E396Shape α} {η : (G.Coord Ω → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.min_top (hη : (G.config Ω).Horiz η) (hne : η ≠ 0) :
    ∃ p : G.Coord Ω, E396RPoly (G.config Ω).w (G.w p.val.2) η ∧ η (Pi.single p 1) ≠ 0 ∧
      ∀ q : G.Coord Ω, q.val.2 = p.val.2 → η (Pi.single q 1) ≠ 0 → p.val.1.card ≤ q.val.1.card := by
  classical
  obtain ⟨u,hp,hu⟩ := hη.top_index hne
  let S := univ.filter (fun q : G.Coord Ω => q.val.2 = u.val.2 ∧ η (Pi.single q 1) ≠ 0)
  obtain ⟨p,hpS,hmin⟩ := S.exists_min_image (fun q => q.val.1.card)
    ⟨u,mem_filter.mpr ⟨mem_univ _,rfl,hu⟩⟩
  obtain ⟨hi,hp'⟩ := (mem_filter.mp hpS).2
  exact ⟨p,by rw [hi]; exact hp,hp',fun q hq hq' =>
    hmin q (mem_filter.mpr ⟨mem_univ _,hq.trans hi,hq'⟩)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.dir_single (hη : (G.config Ω).Horiz η) (hne : η ≠ 0) :
    ∃ (m : ℤ) (d : α → ℤ) (i : ι), (∅ ∈ Ω.base → m = 0) ∧
      E396RPoly (G.config Ω).w (G.w i) η ∧ η (G.dir Ω m d (Pi.single i 1)) ≠ 0 := by
  classical
  obtain ⟨p,hp,hne,hmin⟩ := hη.min_top hne
  let d := fun a => if a ∈ p.val.1 then (1:ℤ) else 0
  let m := if p.val.1 = ∅ then (1:ℤ) else 0
  have hm : ∅ ∈ Ω.base → m = 0 := by
    intro h
    have hh : p.val.1 ≠ ∅ := by
      intro he
      exact p.property.2.1 (by rwa [he])
    simp [m,hh]
  have hx : 0 < e396_dirCoef (G.w p.val.2) m d p.val.1 := by
    apply e396_dirCoef_pos _ _ _ _ p.property.2.2
    · intro he
      simp [m,he]
    · unfold m
      split <;> norm_num
    · intro a
      unfold d
      split <;> norm_num
    · intro a ha
      simp [d,ha]
  refine ⟨m,d,p.val.2,hm,hp,?_⟩
  rw [hη.top_sum hp _ (G.dir_single_low Ω m d p.val.2 1),sum_eq_single p]
  · rw [G.dir_apply,Pi.single_eq_same,mul_one]
    exact mul_ne_zero hx.ne' hne
  · intro q _ hqp
    by_cases h : η (Pi.single q 1) = 0
    · simp [h]
    rw [G.dir_apply]
    by_cases hi : q.val.2 = p.val.2
    · have hnot : ¬ q.val.1 ⊆ p.val.1 := by
        intro hs
        exact hqp (Subtype.ext (Prod.ext (eq_of_subset_of_card_le hs (hmin q hi h)) hi))
      obtain ⟨a,ha,ha'⟩ := not_subset.mp hnot
      simp only [e396_dirCoef_support _ _ ha (show d a = 0 by simp [d,ha']),
        MulZeroClass.zero_mul]
    simp [Pi.single_eq_of_ne hi]
  · simp
end
end

                
section
open Finset Filter Polynomial
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_blend (n m : ℤ) (t : ℤ) : ℤ := n + (m-n)*t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blend_left (n m : ℤ) : e396_blend n m 0 = n := by simp [e396_blend]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blend_right (n m : ℤ) : e396_blend n m 1 = m := by simp [e396_blend]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blend_same (n t : ℤ) : e396_blend n n t = n := by simp [e396_blend]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blend_sum {α : Type} (m m' : ℤ) (d d' : α → ℤ) (T : Finset α) (t : ℤ) :
    e396_blend m m' t + ∑ a ∈ T, e396_blend (d a) (d' a) t =
      e396_blend (m+∑a∈T,d a) (m'+∑a∈T,d' a) t := by
  simp only [e396_blend,sum_add_distrib,← sum_mul,sum_sub_distrib]
  ring

variable {α ι : Type} (G : E396Nil ι) (Ω : E396Shape α) (m m' : ℤ) (d d' : α → ℤ)
    (x : ι → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.dirLine (z : Unit → ℝ) (p : G.Coord Ω) : ℝ :=
  ∑ T ∈ p.val.1.powerset, (-1:ℝ)^(p.val.1.card - T.card) *
    ((((m+∑a∈T,d a:ℤ):ℝ) + (((m'+∑a∈T,d' a:ℤ):ℝ) - ((m+∑a∈T,d a:ℤ):ℝ))*z ())^
      (G.w p.val.2) * x p.val.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dirLine_int (t : ℤ) :
    G.dirLine Ω m m' d d' x (fun _ => (t:ℝ)) =
      G.dir Ω (e396_blend m m' t) (fun a => e396_blend (d a) (d' a) t) x := by
  ext p
  simp only [dirLine,dir,recover,e396_wdilate,e389Coef,e396_blend_sum]
  simp only [e396_blend,
    Int.cast_add,Int.cast_mul,Int.cast_sub]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dirLine_map :
    E396WMap false (fun _ : Unit => 1) (G.configWeight Ω) (G.dirLine Ω m m' d d' x) := by
  intro p
  unfold dirLine
  apply E396WPoly.sum
  intro T _
  have h (a b : ℝ) : E396APoly (fun _ : Unit => 1) 1 (fun z => a + b*z ()) :=
    .add (.num _) (.mul (.num (d:=0) _) (.var (w:=fun _ => 1) ()))
  have hp := (h ((m+∑a∈T,d a:ℤ):ℝ)
    (((m'+∑a∈T,d' a:ℤ):ℝ) - ((m+∑a∈T,d a:ℤ):ℝ))).pow (G.w p.val.2)
  rw [Nat.one_mul] at hp
  simpa only [Nat.zero_add,Nat.add_zero,configWeight] using
    (E396WPoly.num (d:=0) ((-1:ℝ)^(p.val.1.card - T.card))).mul
      (hp.mul (.num (d:=0) (x p.val.2)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dirLine_nonzero {r : ℕ} {η : (G.Coord Ω → ℝ) → ℝ}
    (hp : E396RPoly (G.configWeight Ω) r η)
    (hne : η (G.dir Ω m d x) ≠ 0 ∨ η (G.dir Ω m' d' x) ≠ 0) :
    ∀ᶠ t : ℤ in atTop, η (G.dir Ω (e396_blend m m' t)
      (fun a => e396_blend (d a) (d' a) t) x) ≠ 0 := by
  obtain ⟨P,_,hP⟩ := (hp.real.comp (G.dirLine_map Ω m m' d d' x)).diag_polynomial
  have he (t : ℤ) : P.eval (t:ℝ) = η (G.dir Ω (e396_blend m m' t)
      (fun a => e396_blend (d a) (d' a) t) x) :=
    (hP _).trans (congrArg η (G.dirLine_int Ω m m' d d' x t))
  have hz : P ≠ 0 := by
    intro hz
    rcases hne with hn | hn
    · exact hn (by simpa [hz,e396_blend_left] using (he 0).symm)
    · exact hn (by simpa [hz,e396_blend_right] using (he 1).symm)
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (P.eventually_atTop_not_isRoot hz)]
    with t ht
  rw [← he]
  exact ht
end
end

                
section
open Finset Filter
noncomputable section

variable {α ι : Type} [DecidableEq α] [Fintype α] [Fintype ι] [DecidableEq ι]
    (G : E396Nil ι) (Ω : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_avoid (S : Finset ((G.Coord Ω → ℝ) → ℝ))
    (h : ∀ η ∈ S, (G.config Ω).Horiz η ∧ η ≠ 0) :
    ∃ (m : ℤ) (d : α → ℤ), (∅ ∈ Ω.base → m = 0) ∧ ∀ η ∈ S, ∃ i : ι,
      E396RPoly (G.config Ω).w (G.w i) η ∧ η (G.dir Ω m d (Pi.single i 1)) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ => 0,fun _ => rfl,by simp⟩
  | @insert η S ha ih =>
    obtain ⟨m,d,hm,hu⟩ := ih (fun θ hθ => h θ (mem_insert_of_mem hθ))
    obtain ⟨hη,hne⟩ := h η (mem_insert_self _ _)
    obtain ⟨m',d',i,hm',hi,hi'⟩ := hη.dir_single hne
    have H (θ) (hθ : θ ∈ S) : ∀ᶠ t : ℤ in atTop, ∃ j : ι,
        E396RPoly (G.config Ω).w (G.w j) θ ∧ θ (G.dir Ω (e396_blend m m' t)
          (fun a => e396_blend (d a) (d' a) t) (Pi.single j 1)) ≠ 0 := by
      obtain ⟨j,hj,hj'⟩ := hu θ hθ
      filter_upwards [G.dirLine_nonzero Ω m m' d d' (Pi.single j 1) hj (Or.inl hj')] with t ht
      exact ⟨j,hj,ht⟩
    obtain ⟨t,ht,ht'⟩ := ((G.dirLine_nonzero Ω m m' d d' (Pi.single i 1) hi (Or.inr hi')).and
      ((eventually_all_finset S).mpr H)).exists
    refine ⟨e396_blend m m' t,(fun a => e396_blend (d a) (d' a) t),fun h => by rw [hm h,hm' h,e396_blend_same],fun θ hθ => ?_⟩
    rcases mem_insert.mp hθ with rfl | he
    · exact ⟨i,hi,ht⟩
    exact ht' θ he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.dir_many (hΩ : ∀ T ∈ Ω.base, T = ∅)
    (S : Finset ((G.Coord Ω → ℝ) → ℝ)) (h : ∀ η ∈ S, (G.config Ω).Horiz η ∧ η ≠ 0) :
    ∃ (m : ℤ) (d : α → ℤ), (∅ ∈ Ω.base → m = 0) ∧ ∀ η ∈ S, ∃ r : ℕ,
      E396APoly (G.config Ω).w r η ∧ G.WTest r (fun x => η (G.dir Ω m d x)) := by
  obtain ⟨m,d,hm,hu⟩ := G.dir_avoid Ω S h
  refine ⟨m,d,hm,fun η hη => ?_⟩
  obtain ⟨i,hi,hne⟩ := hu η hη
  exact ⟨G.w i,hi.real,(h η hη).1.dir_test hi hΩ hm i rfl hne⟩

end
end

              
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} (G : E396Nil ι) {𝕜 : Type} [RCLike 𝕜]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_axis (i : ι) (t : ℝ) (j : ι) := if j = i then t else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_continuous_axis (i : ι) : Continuous (e396_axis i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i <;> simp [e396_axis,h] <;> fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_axis_int (i : ι) : e396_intPoint (e396_axis i 1) := by
  intro j
  by_cases h : j = i
  · exact ⟨1,by simp [e396_axis,h]⟩
  · exact ⟨0,by simp [e396_axis,h]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.slide (a : ι → ℝ) : C(G.Space,𝕜) →L[𝕜] C(G.Space,𝕜) :=
  ContinuousMap.compCLM 𝕜 𝕜 ⟨G.act a,G.continuous_act_left a⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slide_apply (a : ι → ℝ) (f : C(G.Space,𝕜)) (x : G.Space) :
    G.slide a f x = f (G.act a x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slide_continuous (f : C(G.Space,𝕜)) :
    Continuous (fun a : ι → ℝ => G.slide a f) :=
  (ContinuousMap.curry (show C((ι → ℝ) × G.Space,𝕜) from
    ⟨_,f.continuous.comp G.continuous_act⟩)).continuous

variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slide_norm (a : ι → ℝ) (f : C(G.Space,𝕜)) :
    (have := G.instCompact; ‖G.slide a f‖ ≤ ‖f‖) :=
  have := G.instCompact
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => f.norm_coe_le_norm _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slide_int (i : ι) (f : C(G.Space,𝕜)) :
    (have := G.instCompact; IntervalIntegrable (fun t => G.slide (e396_axis i t) f) volume 0 1) :=
  have := G.instCompact
  ((G.slide_continuous f).comp (e396_continuous_axis i)).intervalIntegrable _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.haarStep (i : ι) : C(G.Space,𝕜) →L[𝕜] C(G.Space,𝕜) :=
  have := G.instCompact
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t : ℝ in 0..1, G.slide (e396_axis i t) f
      map_add' := by
        intro f g
        simp only [map_add]
        exact intervalIntegral.integral_add (G.slide_int i f) (G.slide_int i g)
      map_smul' := by
        intro a f
        simp only [map_smul, RingHom.id_apply]
        exact intervalIntegral.integral_smul _ _ }
    1 (by
      intro f
      rw [one_mul]
      simpa only [sub_zero,abs_one,mul_one] using!
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a:=0) (b:=1) (fun t _ => G.slide_norm (e396_axis i t) f)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_apply (i : ι) (f : C(G.Space,𝕜)) (x : G.Space) :
    G.haarStep i f x = ∫ t : ℝ in 0..1, f (G.act (e396_axis i t) x) :=
  have := G.instCompact
  ((ContinuousMap.evalCLM 𝕜 x).intervalIntegral_comp_comm (G.slide_int i f)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_norm (i : ι) (f : C(G.Space,𝕜)) :
    (have := G.instCompact; ‖G.haarStep i f‖ ≤ ‖f‖) := by
  have := G.instCompact
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  rw [G.haarStep_apply]
  simpa only [sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (fun t _ => f.norm_coe_le_norm (G.act (e396_axis i t) x)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_fixed (i : ι) (f : C(G.Space,𝕜))
    (hf : ∀ t, G.slide (e396_axis i t) f = f) : G.haarStep i f = f := by
  have := G.instCompact
  change (∫ t : ℝ in 0..1, G.slide (e396_axis i t) f) = f
  simp only [hf,intervalIntegral.integral_const,sub_zero,one_smul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_preserve (i : ι) (L : C(G.Space,𝕜) →L[𝕜] 𝕜)
    (hL : ∀ t f, L (G.slide (e396_axis i t) f) = L f) (f : C(G.Space,𝕜)) :
    L (G.haarStep i f) = L f := by
  have := G.instCompact
  change L (∫ t : ℝ in 0..1, G.slide (e396_axis i t) f) = L f
  rw [← L.intervalIntegral_comp_comm (G.slide_int i f)]
  simp only [hL,intervalIntegral.integral_const,sub_zero,one_smul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_clm {𝕜' : Type} [RCLike 𝕜']
    (i : ι) (f : C(G.Space,𝕜)) (L : 𝕜 →L[ℝ] 𝕜') (g : C(G.Space,𝕜'))
    (hg : ∀ x, g x = L (f x)) (x : G.Space) : G.haarStep i g x = L (G.haarStep i f x) := by
  rw [G.haarStep_apply,G.haarStep_apply]
  simp only [hg]
  exact L.intervalIntegral_comp_comm ((f.continuous.comp
    ((G.continuous_act_right x).comp (e396_continuous_axis i))).intervalIntegrable _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_nonneg (i : ι) (f : C(G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x)
    (x : G.Space) : 0 ≤ G.haarStep i f x := by
  rw [G.haarStep_apply]
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => hf _)
end
end

               
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} (G : E396Nil ι) {𝕜 : Type} [RCLike 𝕜]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Upper (S : Finset ι) : Prop :=
  ∀ i ∉ S, ∀ j ∈ S, G.w i ≤ G.w j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.ConstOff (S : Finset ι) (f : C(G.Space,𝕜)) : Prop :=
  ∀ x y, (∀ j ∉ S, x j = y j) → f (G.proj x) = f (G.proj y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mul_change (x y a b : ι → ℝ) (i : ι)
    (ha : ∀ j, G.w j < G.w i → a j = 0)
    (hb : ∀ j, G.w j < G.w i → b j = 0) :
    G.mul (x+a) (y+b) i = G.mul x y i + (a i + b i) := by
  have he := (G.mul_poly i).top_add (by rintro (j|j) <;> exact G.pos j)
    (Sum.elim x y) (Sum.elim a b)
    (by rintro (j|j) hj; exact ha j hj; exact hb j hj)
  change G.mul (x+a) (y+b) i = G.mul x y i + (G.mul a b i - G.mul 0 0 i) at he
  rwa [G.zero_mul,Pi.zero_apply,sub_zero,G.triangular a b i hb] at he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.left_axis (x : ι → ℝ) (t : ℝ) {i j : ι} (h : G.w j ≤ G.w i) :
    G.mul (e396_axis i t) x j = x j + e396_axis i t j := by
  have H := G.mul_change 0 x (e396_axis i t) 0 j
    (fun k hk => ite_eq_right (by intro hki; subst k; omega)) (fun _ _ => rfl)
  simpa only [zero_add,add_zero,G.zero_mul,Pi.zero_apply] using H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.right_axis (x : ι → ℝ) (t : ℝ) {i j : ι} (h : G.w j ≤ G.w i) :
    G.mul x (e396_axis i t) j = x j + e396_axis i t j :=
  G.triangular x _ _ (fun k hk => ite_eq_right (by intro hki; subst k; omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.agree_mul {S : Finset ι} (hS : G.Upper S)
    {x y : ι → ℝ} (he : ∀ j ∉ S, x j = y j) (z : ι → ℝ) :
    ∀ j ∉ S, G.mul x z j = G.mul y z j := by
  intro j hj
  have h := G.mul_change x z (y-x) 0 j (fun k hk => sub_eq_zero.mpr
    (he k (fun h => hk.not_ge (hS j hj k h))).symm) (fun _ _ => rfl)
  simpa only [add_sub_cancel, add_zero, Pi.sub_apply, he j hj, sub_self, Pi.zero_apply]
    using h.symm

variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_slide {S : Finset ι} {i : ι} (hS : G.Upper S)
    (hi : ∀ j ∉ S, G.w j ≤ G.w i)
    {f : C(G.Space,𝕜)} (hf : G.ConstOff S f) (z : ι → ℝ) :
    G.haarStep i (G.slide z f) = G.slide z (G.haarStep i f) := by
  ext x
  obtain ⟨x,rfl⟩ := G.proj_surjective x
  rw [G.slide_apply,G.haarStep_apply,G.haarStep_apply]
  congr 1
  funext t
  rw [G.slide_apply,← G.act_mul,← G.act_mul,G.act_proj,G.act_proj]
  apply hf
  apply G.agree_mul hS
  intro j hj
  rw [G.left_axis _ _ (hi j hj),G.right_axis _ _ (hi j hj)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_proj {S : Finset ι} {i : ι}
    (hi : ∀ j ∉ S, G.w j ≤ G.w i)
    {f : C(G.Space,𝕜)} (hf : G.ConstOff S f) (x : ι → ℝ) :
    G.haarStep i f (G.proj x) = ∫ t : ℝ in 0..1, f (G.proj (x + e396_axis i t)) := by
  rw [G.haarStep_apply]
  congr 1
  funext t
  rw [G.act_proj]
  exact hf _ _ (fun j hj => G.left_axis _ _ (hi j hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarStep_increases {S : Finset ι} {i : ι}
    (hi : ∀ j ∉ S, G.w j ≤ G.w i)
    {f : C(G.Space,𝕜)} (hf : G.ConstOff S f) :
    G.ConstOff (insert i S) (G.haarStep i f) := by
  intro x y he
  rw [G.haarStep_proj hi hf, G.haarStep_proj hi hf]
  let F (t : ℝ) := f (G.proj (x + e396_axis i t))
  have hp : Periodic F 1 := by
    intro t
    unfold F
    conv_rhs => rw [← G.proj_mul_int _ (e396_axis_int i)]
    apply hf
    intro j hj
    rw [G.right_axis _ _ (hi j hj)]
    by_cases h : j = i <;> simp [e396_axis,h,add_assoc]
  let z := y i - x i
  have hh : ∀ t, f (G.proj (y + e396_axis i t)) = F (z+t) := by
    intro t
    apply hf
    intro j hj
    by_cases h : j = i
    · subst j
      simp only [Pi.add_apply, e396_axis, ↓reduceIte,z]
      ring
    simp [e396_axis,h,he j (by simp [h,hj])]
  simp_rw [hh]
  rw [intervalIntegral.integral_comp_add_left F,add_zero]
  simpa only [zero_add] using hp.intervalIntegral_add_eq 0 z
end
end

              
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} (G : E396Nil ι) {𝕜 : Type} [RCLike 𝕜]
variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.haarList : List ι → C(G.Space,𝕜) →L[𝕜] C(G.Space,𝕜)
  | [] => ContinuousLinearMap.id 𝕜 _
  | i::l => (G.haarStep i).comp (E396Nil.haarList l)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarList_cons (i : ι) (l : List ι) (f : C(G.Space,𝕜)) :
    G.haarList (i::l) f = G.haarStep i (G.haarList l f) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarList_norm (l : List ι) (f : C(G.Space,𝕜)) :
    (have := G.instCompact; ‖G.haarList l f‖ ≤ ‖f‖) := by
  have := G.instCompact
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact (G.haarStep_norm i _).trans ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarList_fixed (l : List ι) (f : C(G.Space,𝕜))
    (hf : ∀ i ∈ l, ∀ t, G.slide (e396_axis i t) f = f) : G.haarList l f = f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [G.haarList_cons, ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))]
    exact G.haarStep_fixed i _ (hf i List.mem_cons_self)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarList_preserve (l : List ι) (L : C(G.Space,𝕜) →L[𝕜] 𝕜)
    (hL : ∀ i ∈ l, ∀ t f, L (G.slide (e396_axis i t) f) = L f) (f : C(G.Space,𝕜)) :
    L (G.haarList l f) = L f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [G.haarList_cons,G.haarStep_preserve i L (hL i List.mem_cons_self)]
    exact ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarList_clm {𝕜' : Type} [RCLike 𝕜']
    (l : List ι) (f : C(G.Space,𝕜)) (L : 𝕜 →L[ℝ] 𝕜') (g : C(G.Space,𝕜'))
    (hg : ∀ x, g x = L (f x)) (x : G.Space) : G.haarList l g x = L (G.haarList l f x) := by
  induction l generalizing x with
  | nil => exact hg x
  | cons i l ih => exact G.haarStep_clm i _ L _ ih x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haarList_nonneg (l : List ι) (f : C(G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x)
    (x : G.Space) : 0 ≤ G.haarList l f x := by
  induction l generalizing x with
  | nil => exact hf x
  | cons i l ih => exact G.haarStep_nonneg i _ ih x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.sorted_averages (S : Finset ι) (hS : G.Upper S) :
    ∃ l : List ι, (∀ i ∈ l, i ∈ S) ∧
      ∀ {K : Type} [RCLike K] (f : C(G.Space,K)),
        G.ConstOff S (G.haarList l f) ∧
        ∀ a, G.haarList l (G.slide a f) = G.slide a (G.haarList l f) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hmin⟩ := S.exists_min_image G.w h
    have hT : G.Upper (S.erase i) := by
      intro a ha b hb
      by_cases he : a = i
      · exact he.symm ▸ hmin b (mem_of_mem_erase hb)
      exact hS a (fun h => ha (mem_erase.mpr ⟨he,h⟩)) b (mem_of_mem_erase hb)
    have hnext (j) (hj : j ∉ S.erase i) : G.w j ≤ G.w i := by
      by_cases he : j = i
      · rw [he]
      exact hS j (fun h => hj (mem_erase.mpr ⟨he,h⟩)) i hi
    obtain ⟨l,hl,H⟩ := ih (S.erase i) (erase_ssubset hi) hT
    refine ⟨i::l, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hi
      · exact mem_of_mem_erase (hl a ha)
    intro K inst f
    obtain ⟨hf,he⟩ := H f
    constructor
    · simpa only [insert_erase hi, haarList_cons] using! G.haarStep_increases hnext hf
    intro a
    rw [G.haarList_cons, G.haarList_cons, he, G.haarStep_slide hT hnext hf]
  · refine ⟨[], by simp, ?_⟩
    intro K inst f
    refine ⟨?_,fun _ => rfl⟩
    intro x y he
    rw [show x = y from funext (fun j => he j (fun hj => h ⟨j,hj⟩))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.avgUpper (S : Finset ι) (hS : G.Upper S) :
    C(G.Space,𝕜) →L[𝕜] C(G.Space,𝕜) :=
  G.haarList (G.sorted_averages S hS).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgUpper_constant (S : Finset ι) (hS : G.Upper S) (f : C(G.Space,𝕜)) :
    G.ConstOff S (G.avgUpper S hS f) :=
  ((G.sorted_averages S hS).choose_spec.2 f).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.avgUpper_slide (S : Finset ι) (hS : G.Upper S) (f : C(G.Space,𝕜)) (a : ι → ℝ) :
    G.avgUpper S hS (G.slide a f) = G.slide a (G.avgUpper S hS f) :=
  ((G.sorted_averages S hS).choose_spec.2 f).2 a
end
end

             
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {ι κ : Type} (G : E396Nil ι) {𝕜 : Type} [RCLike 𝕜]
variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.allAxes (ι : Type) [Finite ι] := @Finset.univ ι (Fintype.ofFinite ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mem_allAxes (i : ι) : i ∈ E396Nil.allAxes ι := by
  let := Fintype.ofFinite ι
  exact mem_univ i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.upper_all : G.Upper (E396Nil.allAxes ι) :=
  fun i hi => (hi (E396Nil.mem_allAxes i)).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.haar : C(G.Space,𝕜) →L[𝕜] 𝕜 :=
  (ContinuousMap.evalCLM 𝕜 (G.proj 0)).comp (G.avgUpper _ G.upper_all)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_value (f : C(G.Space,𝕜)) (x : G.Space) :
    G.avgUpper _ G.upper_all f x = G.haar f := by
  obtain ⟨x,rfl⟩ := G.proj_surjective x
  exact G.avgUpper_constant _ G.upper_all f x 0 (fun i hi => (hi (E396Nil.mem_allAxes i)).elim)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_act (f : C(G.Space,𝕜)) (a : ι → ℝ) :
    G.haar (G.slide a f) = G.haar f := by
  rw [← G.haar_value _ (G.proj 0),G.avgUpper_slide, G.slide_apply, G.haar_value]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_const (c : 𝕜) : G.haar (ContinuousMap.const _ c) = c := by
  rw [← G.haar_value _ (G.proj 0)]
  unfold avgUpper
  rw [G.haarList_fixed _ _ (fun _ _ _ => rfl)]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_one : G.haar (1 : C(G.Space,𝕜)) = 1 :=
  G.haar_const (1:𝕜)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_norm (f : C(G.Space,𝕜)) :
    (have := G.instCompact; ‖G.haar f‖ ≤ ‖f‖) := by
  have := G.instCompact
  rw [← G.haar_value _ (G.proj 0)]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans (G.haarList_norm _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_bound (f : C(G.Space,𝕜)) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    ‖G.haar f‖ ≤ C :=
  have := G.instInhabited
  have := G.instCompact
  (G.haar_norm f).trans (f.norm_le_of_nonempty.mpr h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_nonneg (f : C(G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ G.haar f := by
  rw [← G.haar_value _ (G.proj 0)]
  exact G.haarList_nonneg _ f hf _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_mono {f g : C(G.Space,ℝ)} (h : ∀ x, f x ≤ g x) :
    G.haar f ≤ G.haar g := by
  rw [← sub_nonneg, ← map_sub]
  exact G.haar_nonneg _ (fun x => sub_nonneg.mpr (h x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_clm {𝕜' : Type} [RCLike 𝕜'] (f : C(G.Space,𝕜))
    (L : 𝕜 →L[ℝ] 𝕜') (g : C(G.Space,𝕜')) (hg : ∀ x, g x = L (f x)) :
    G.haar g = L (G.haar f) := by
  rw [← G.haar_value _ (G.proj 0),← G.haar_value f (G.proj 0)]
  exact G.haarList_clm _ f L g hg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_conj (f g : C(G.Space,ℂ)) (hg : ∀ x, g x = conj (f x)) :
    G.haar g = conj (G.haar f) :=
  G.haar_clm f Complex.conjCLE.toContinuousLinearMap g hg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_re (f : C(G.Space,ℂ)) (g : C(G.Space,ℝ)) (hg : ∀ x, g x = (f x).re) :
    G.haar g = (G.haar f).re :=
  G.haar_clm f Complex.reCLM g hg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_unique (L : C(G.Space,𝕜) →L[𝕜] 𝕜) (h1 : L 1 = 1)
    (hL : ∀ f a, L (G.slide a f) = L f) (f : C(G.Space,𝕜)) : L f = G.haar f := by
  have he : G.avgUpper _ G.upper_all f = G.haar f • (1 : C(G.Space,𝕜)) := by
    ext x
    simp [G.haar_value]
  have h : L (G.avgUpper _ G.upper_all f) = L f :=
    G.haarList_preserve _ L (fun _ _ _ g => hL g _) f
  rw [he,map_smul,h1,smul_eq_mul,mul_one] at h
  exact h.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_push {H : E396Nil κ} [Finite κ] (φ : C(G.Space,H.Space))
    (hφ : ∀ b, ∃ a, ∀ x, φ (G.act a x) = H.act b (φ x)) (f : C(H.Space,𝕜)) :
    G.haar (f.comp φ) = H.haar f := by
  let L : C(H.Space,𝕜) →L[𝕜] 𝕜 := G.haar.comp (ContinuousMap.compCLM 𝕜 𝕜 φ)
  apply H.haar_unique L (G.haar_one (𝕜:=𝕜))
  intro g b
  obtain ⟨a,ha⟩ := hφ b
  have he : (H.slide b g).comp φ = G.slide a (g.comp φ) := by
    ext x
    change g (H.act b (φ x)) = g (φ (G.act a x))
    rw [ha]
  change G.haar ((H.slide b g).comp φ) = G.haar (g.comp φ)
  rw [he,G.haar_act]
end
end

                    
section
open Filter Finset Topology
open scoped BigOperators

variable {α : Type*} {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Distributed (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) : Prop :=
  ∀ f : C(G.Space,ℝ), Tendsto (fun X => 𝔼 n ∈ range (N X), f (G.proj (g X n)))
    (U : Filter α) (𝓝 (G.haar f))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Ready (G : E396Nil ι) (U : Ultrafilter α) : Prop :=
  ∀ (N : α → ℕ) (g : α → ℝ → ι → ℝ), Tendsto N (U : Filter α) atTop →
    (∀ X, G.Seq (g X)) → G.NoFlat U N g → G.Distributed U N g
end

                
section
open Filter Finset Topology
noncomputable section

                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.diagonal_finite (w : E396Window) {β δ : Type} [Countable β]
    (good : δ → Prop) (hgood : ∃ d, good d) (R : ℕ → β → δ → Prop)
    (h : ∀ F : Finset β, ∀ᶠ X in w.base, ∃ d, good d ∧ ∀ b ∈ F, R X b d) :
    ∃ d : ℕ → δ, (∀ X, good (d X)) ∧ ∀ b, ∀ᶠ X in w.base, R X b (d X) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat β
  let F (k : ℕ) := (range k).preimage e he.injOn
  obtain ⟨k,hk,hk'⟩ := w.diagonal (fun k X => ∃ d, good d ∧ ∀ b ∈ F k, R X b d)
    (fun k => h (F k))
  obtain ⟨y,hy⟩ := hgood
  have hh (X) : ∃ d, good d ∧ ((∃ d, good d ∧ ∀ b ∈ F (k X), R X b d) →
      ∀ b ∈ F (k X), R X b d) := by
    by_cases h : ∃ d, good d ∧ ∀ b ∈ F (k X), R X b d
    · obtain ⟨d,hg,hr⟩ := h
      exact ⟨d,hg,fun _ => hr⟩
    exact ⟨y,hy,fun h' => (h h').elim⟩
  choose d hd hd' using hh
  refine ⟨d,hd,fun b => ?_⟩
  filter_upwards [hk',hk.eventually (eventually_gt_atTop (e b))] with X hx he
  exact hd' X hx b (mem_preimage.mpr (mem_range.mpr he))

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
    {G : E396Nil ι} {Ω : E396Shape α} {g : ℕ → ℝ → ι → ℝ} {w : E396Window}
    {p : ℕ → ℕ} {m : ℤ} {d : α → ℤ}

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.lineGood (G : E396Nil ι) (Ω : E396Shape α) (g : ℝ → ι → ℝ) (p : ℕ)
    (η : (G.Coord Ω → ℝ) → ℝ) (q C : ℕ) (m : ℤ) (d : α → ℤ) : Prop :=
  ∀ (x : ℤ) (h : α → ℤ) (y z : ι → ℝ), (∅ ∈ Ω.base → y = G.mul (g x) z) → e396_intPoint z →
    ∀ P : Polynomial ℝ, (∀ t, P.eval t = η (G.configLine Ω g x h m d y z t)) →
      ∃ r : ℕ, 1 ≤ r ∧ ∀ a : ℤ, (C:ℝ) < |((q:ℝ)+1)*P.coeff r-a| * ((p^2 : ℕ):ℝ)^r

omit [Fintype α] [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.lineGood (hbal : G.Balanced w g)
    (ht : Tendsto p w.base atTop) (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (p X))
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hm : ∅ ∈ Ω.base → m = 0)
    {η : (G.Coord Ω → ℝ) → ℝ} (hη : (G.config Ω).Horiz η)
    {r : ℕ} (hpoly : E396APoly (G.config Ω).w r η)
    (htest : G.WTest r (fun x => η (G.dir Ω m d x))) (q C : ℕ) :
    ∀ᶠ X in w.base, G.lineGood Ω (g X) (p X) η q C m d := by
  obtain ⟨i,hi,_⟩ := htest.slope
  have hr : 0 < r := hi ▸ G.pos i
  obtain ⟨D,hD,hden⟩ := hη.period_coeff hpoly hr
  filter_upwards [ht.eventually (eventually_gt_atTop (C*D)),
    hbal.configLine hpoly htest (q+1) (by omega)] with X hsize hx
  intro x h y z hy hz P hP
  have he := hden (p X) _ (G.configLine_seq Ω (g X) x h m d y z (hg X))
    (G.configLine_period Ω (g X) x h m d y z (hg X) (hp X) hΩ hm hy hz) P hP
  refine ⟨r,hr,fun a => ?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using e396_clear.period_gap hr hD he (by omega)
    (show (C:ℝ)*D < p X by exact_mod_cast hsize) a (hx (hg X) x h y z P hP a)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.choose_line (hbal : G.Balanced w g)
    (ht : Tendsto p w.base atTop) (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (p X))
    (hΩ : ∀ T ∈ Ω.base, T = ∅) :
    ∃ (m : ℕ → ℤ) (d : ℕ → α → ℤ), (∀ X, ∅ ∈ Ω.base → m X = 0) ∧
      ∀ η, (G.config Ω).Horiz η → η ≠ 0 → ∀ q C : ℕ,
        ∀ᶠ X in w.base, G.lineGood Ω (g X) (p X) η q C (m X) (d X) := by
  classical
  let β := {η : (G.Coord Ω → ℝ) → ℝ // (G.config Ω).Horiz η} × ℕ × ℕ
  let δ := ℤ × (α → ℤ)
  let good (b : δ) := ∅ ∈ Ω.base → b.1 = 0
  let R (X : ℕ) (b : β) (u : δ) := b.1.val ≠ 0 →
    G.lineGood Ω (g X) (p X) b.1.val b.2.1 b.2.2 u.1 u.2
  have hh (F : Finset β) : ∀ᶠ X in w.base, ∃ d, good d ∧ ∀ b ∈ F, R X b d := by
    let S := (F.image (fun b => b.1.val)).filter (· ≠ 0)
    have hs (η) (h : η ∈ S) : (G.config Ω).Horiz η ∧ η ≠ 0 := by
      obtain ⟨hb,hne⟩ := mem_filter.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      exact ⟨a.1.property,hne⟩
    obtain ⟨m,d,hm,he⟩ := G.dir_many Ω hΩ S hs
    have hu (b) (hb : b ∈ F) : ∀ᶠ X in w.base, R X b (m,d) := by
      by_cases hn : b.1.val = 0
      · exact Eventually.of_forall (fun _ h => (h hn).elim)
      obtain ⟨r,hr,hχ⟩ := he _ (mem_filter.mpr ⟨mem_image_of_mem _ hb,hn⟩)
      exact (hbal.lineGood ht hg hp hΩ hm b.1.property hr hχ b.2.1 b.2.2).mono fun _ h _ => h
    exact ((eventually_all_finset F).mpr hu).mono fun _ h => ⟨(m,d),hm,h⟩
  have := (G.config Ω).instCountableHoriz
  obtain ⟨u,hu,hu'⟩ := w.diagonal_finite good ⟨(0,0),fun _ => rfl⟩ R hh
  refine ⟨fun X => (u X).1,fun X => (u X).2,hu,?_⟩
  intro η hη hn q C
  exact (hu' (⟨η,hη⟩,q,C)).mono fun _ h => h hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.nonflat_line (hbal : G.Balanced w g)
    (ht : Tendsto p w.base atTop) (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (p X))
    (hΩ : ∀ T ∈ Ω.base, T = ∅) :
    ∃ (m : ℕ → ℤ) (d : ℕ → α → ℤ), (∀ X, ∅ ∈ Ω.base → m X = 0) ∧
    ∀ (x : ℕ → ℤ) (h : ℕ → α → ℤ) (y z : ℕ → ι → ℝ),
      (∀ X, ∅ ∈ Ω.base → y X = G.mul (g X (x X)) (z X)) → (∀ X, e396_intPoint (z X)) →
      (G.config Ω).NoFlat w.u (fun X => p X ^2)
        (fun X => G.configLine Ω (g X) (x X) (h X) (m X) (d X) (y X) (z X)) := by
  obtain ⟨m,d,hm,hn⟩ := hbal.choose_line ht hg hp hΩ
  refine ⟨m,d,hm,?_⟩
  intro x h y z hy hz η hη hne P hP hf
  obtain ⟨q,C,hq,_,hflat⟩ := hf
  obtain ⟨B,hB⟩ := exists_nat_gt C
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨X,hX,hX'⟩ := (hflat.and (hn η hη hne a B)).exists
  obtain ⟨r,hr,hr'⟩ := hX' (x X) (h X) (y X) (z X) (hy X) (hz X) (P X) (hP X)
  obtain ⟨b,hb⟩ := hX r hr
  rw [Nat.cast_succ] at hb
  exact (hB.trans (hr' b)).not_ge hb
end
end

              
section
open Function
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Hom {ι κ : Type} (G : E396Nil ι) (H : E396Nil κ) where
  raw : (ι → ℝ) → κ → ℝ
  cont : Continuous raw
  mul : ∀ x y, raw (G.mul x y) = H.mul (raw x) (raw y)
  int : ∀ {x}, e396_intPoint x → e396_intPoint (raw x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Exact {α ι κ : Type} (K : E396Nil α) (G : E396Nil ι) (H : E396Nil κ) where
  inc : K.Hom G
  res : G.Hom H
  sec : (κ → ℝ) → ι → ℝ
  cont : Continuous sec
  int : ∀ {x}, e396_intPoint x → e396_intPoint (sec x)
  right : ∀ x, res.raw (sec x) = x
  ker : ∀ x, res.raw x = 0 ↔ ∃ z, inc.raw z = x

variable {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ} (φ : G.Hom H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.zero : φ.raw 0 = 0 := by
  have h := φ.mul 0 0
  rw [G.zero_mul] at h
  have e := H.inv_mul_cancel (φ.raw 0) (φ.raw 0)
  rw [← h,H.inv_mul] at e
  exact e.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.inv (x : ι → ℝ) : φ.raw (G.inv x) = H.inv (φ.raw x) := by
  rw [← H.inv_mul_cancel (φ.raw x) (φ.raw (G.inv x)),← φ.mul,G.mul_inv,φ.zero,H.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Hom.map : C(G.Space,H.Space) where
  toFun := Quotient.lift (fun x => H.proj (φ.raw x)) (by
    intro x y he
    rw [H.proj_eq_iff, ← φ.inv, ← φ.mul]
    exact φ.int he)
  continuous_toFun := G.quotient_proj.continuous_iff.mpr (H.continuous_proj.comp φ.cont)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.map_proj (x : ι → ℝ) : φ.map (G.proj x) = H.proj (φ.raw x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.map_act (a : ι → ℝ) (x : G.Space) :
    φ.map (G.act a x) = H.act (φ.raw a) (φ.map x) := by
  obtain ⟨x,rfl⟩ := G.proj_surjective x
  rw [G.act_proj,φ.map_proj,φ.map_proj,H.act_proj,φ.mul]
end
end

                    
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι) (Ω Δ : E396Shape α)

                                                                    
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.restrict (u : G.Coord Ω → ℝ) (p : G.Coord Δ) : ℝ :=
  G.faceCoeff Ω u p.val.1 p.val.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.restrict_poly {rat : Bool} :
    E396WMap rat (G.config Ω).w (G.config Δ).w (G.restrict Ω Δ) :=
  fun p => G.faceCoeff_poly Ω p.val.1 p.val.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.restrict_cont : Continuous (G.restrict Ω Δ) :=
  continuous_pi fun p => (G.restrict_poly Ω Δ (rat:=true) p).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.restrict_int {u : G.Coord Ω → ℝ} (hu : e396_intPoint u) :
    e396_intPoint (G.restrict Ω Δ u) :=
  fun p => G.faceCoeff_int Ω hu p.val.1 p.val.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.restrict_right (h : Δ.top ⊆ Ω.top) (hb : Ω.base ⊆ Δ.base)
    (u : G.Coord Δ → ℝ) : G.restrict Ω Δ (G.restrict Δ Ω u) = u := by
  ext p
  have hp := p.property
  have hh : p.val.1 ∈ Ω.top ∧ p.val.1 ∉ Ω.base ∧ p.val.1.card ≤ G.w p.val.2 :=
    ⟨h hp.1,fun hs => hp.2.1 (hb hs),hp.2.2⟩
  change G.faceCoeff Ω _ _ _ = _
  rw [faceCoeff,dite_eq_left hh]
  exact G.faceCoeff_apply Δ u p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_restrict_of_zero (u : G.Coord Ω → ℝ)
    (hb : ∀ S ∈ Δ.base, G.evalFace Ω u S = 0) (T : Finset α) (hT : T ∈ Δ.top) :
    G.evalFace Δ (G.restrict Ω Δ u) T = G.evalFace Ω u T := by
  ext i
  apply sum_congr rfl
  intro S hs
  have hS := Δ.down (mem_powerset.mp hs) hT
  rw [faceCoeff]
  split
  · rfl
  · rename_i hnot
    by_cases hw : S.card ≤ G.w i
    · have hsb : S ∈ Δ.base := by_contra fun hn => hnot ⟨hS,hn,hw⟩
      have hh : e389Coef (fun U => G.evalFace Ω u U i) S = 0 := by
        apply sum_eq_zero
        intro U hu
        simp [hb U (Δ.down_base (mem_powerset.mp hu) hsb)]
      unfold evalFace at hh
      rw [e396_coef_sum] at hh
      exact hh.symm
    · simp [faceCoeff,hw]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_restrict (_h : Δ.top ⊆ Ω.top) (hb : Δ.base ⊆ Ω.base)
    (u : G.Coord Ω → ℝ) (T : Finset α) (hT : T ∈ Δ.top) :
    G.evalFace Δ (G.restrict Ω Δ u) T = G.evalFace Ω u T :=
  G.evalFace_restrict_of_zero Ω Δ u (fun _ hs => G.evalFace_base Ω u (hb hs)) T hT

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.restrictHom (h : Δ.top ⊆ Ω.top) (hb : Δ.base ⊆ Ω.base) :
    (G.config Ω).Hom (G.config Δ) where
  raw := G.restrict Ω Δ
  cont := G.restrict_cont Ω Δ
  int := G.restrict_int Ω Δ
  mul := by
    intro x y
    apply G.evalFace_ext Δ
    intro T ht
    rw [G.evalFace_restrict Ω Δ h hb _ _ ht,G.evalFace_mul Ω _ _ _ (h ht),
      G.evalFace_mul Δ _ _ _ ht,G.evalFace_restrict Ω Δ h hb _ _ ht,
      G.evalFace_restrict Ω Δ h hb _ _ ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.restrict_zero_iff (h : Δ.top ⊆ Ω.top) (hb : Δ.base ⊆ Ω.base)
    (u : G.Coord Ω → ℝ) :
    G.restrict Ω Δ u = 0 ↔ ∀ T ∈ Δ.top, G.evalFace Ω u T = 0 := by
  constructor
  · intro hu T ht
    rw [← G.evalFace_restrict Ω Δ h hb u T ht,hu,G.evalFace_zero]
  · intro hu
    apply G.evalFace_ext Δ
    intro T ht
    rw [G.evalFace_restrict Ω Δ h hb u T ht,hu T ht,G.evalFace_zero]

end
end

                 
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι) (Ω Δ : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configKernel (h : Δ.top ⊆ Ω.top) (hb : Δ.base ⊆ Ω.base)
    (u : G.Coord Ω → ℝ) :
    G.restrict Ω Δ u = 0 ↔
      ∃ z, G.restrict (Ω.kernel Δ) Ω z = u := by
  rw [G.restrict_zero_iff Ω Δ h hb]
  have hk : (Ω.kernel Δ).top = Ω.top := rfl
  have hb' : Ω.base ⊆ (Ω.kernel Δ).base := subset_union_left
  constructor
  · intro hu
    refine ⟨G.restrict Ω (Ω.kernel Δ) u,?_⟩
    apply G.evalFace_ext Ω
    intro T ht
    rw [G.evalFace_restrict (Ω.kernel Δ) Ω hk.ge hb' _ _ ht]
    apply G.evalFace_restrict_of_zero Ω (Ω.kernel Δ) u _ T ht
    intro S hs
    rcases mem_union.mp hs with hs|hs
    · exact G.evalFace_base Ω u hs
    · exact hu S hs
  · rintro ⟨z,rfl⟩ T ht
    rw [G.evalFace_restrict (Ω.kernel Δ) Ω hk.ge hb' _ _ (h ht)]
    exact G.evalFace_base (Ω.kernel Δ) z (mem_union_right _ ht)

                                                                      
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configExact (h : Δ.top ⊆ Ω.top) (hb : Δ.base = Ω.base) :
    E396Nil.Exact (G.config (Ω.kernel Δ)) (G.config Ω) (G.config Δ) where
  inc := G.restrictHom (Ω.kernel Δ) Ω (subset_refl _) subset_union_left
  res := G.restrictHom Ω Δ h hb.le
  sec := G.restrict Δ Ω
  cont := G.restrict_cont Δ Ω
  int := G.restrict_int Δ Ω
  right := G.restrict_right Ω Δ h hb.ge
  ker := G.configKernel Ω Δ h hb.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.evalHom (T : Finset α) (hT : T ∈ Ω.top) : (G.config Ω).Hom G where
  raw := fun u => G.evalFace Ω u T
  cont := continuous_pi fun i => (G.evalFace_poly Ω (rat:=true) T i).continuous
  int := fun h => G.evalFace_int Ω h T
  mul := fun x y => G.evalFace_mul Ω x y T hT

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configMap : C((G.config Ω).Space, (T : Ω.top) → G.Space) where
  toFun := fun x T => (G.evalHom Ω T.val T.property).map x
  continuous_toFun := continuous_pi fun T => (G.evalHom Ω T.val T.property).map.continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configMap_proj (u : G.Coord Ω → ℝ) (T : Ω.top) :
    G.configMap Ω ((G.config Ω).proj u) T = G.proj (G.evalFace Ω u T.val) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configMap_injective : Function.Injective (G.configMap Ω) := by
  intro x y he
  obtain ⟨u,rfl⟩ := (G.config Ω).proj_surjective x
  obtain ⟨v,rfl⟩ := (G.config Ω).proj_surjective y
  exact (G.config_proj_eq Ω u v).mpr fun T ht => congrFun he ⟨T,ht⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configMap_embedding [Finite α] [Finite ι] :
    Topology.IsClosedEmbedding (G.configMap Ω) :=
  have := G.instT2
  have := (G.config Ω).instCompact
  (G.configMap Ω).continuous.isClosedEmbedding (G.configMap_injective Ω)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configMap_compact [Finite α] [Finite ι] :
    IsCompact (Set.range (G.configMap Ω)) :=
  have := (G.config Ω).instCompact
  isCompact_range (G.configMap Ω).continuous

end
end

              
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_line_uniform {A : ℕ → Type} [∀ X, Nonempty (A X)] {V : Type} [TopologicalSpace V]
    {l : Filter ℕ} {a : V} {f : ∀ X, A X → V}
    (h : ∀ s : ∀ X, A X, Tendsto (fun X => f X (s X)) l (𝓝 a)) {U : Set V} (hu : U ∈ 𝓝 a) :
    ∀ᶠ X in l, ∀ b, f X b ∈ U := by
  classical
  have hh (X) : ∃ b, (∀ c, f X c ∈ U) ∨ f X b ∉ U := by
    by_cases h : ∀ c, f X c ∈ U
    · exact ⟨Classical.arbitrary (A X),Or.inl h⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,Or.inr hb⟩
  choose s hs using hh
  exact ((h s).eventually hu).mono (fun X hX => (hs X).resolve_right (not_not.mpr hX))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_line_mean {A : ℕ → Type} [∀ X, Fintype (A X)] [∀ X, Nonempty (A X)]
    {l : Filter ℕ} {a : ℝ} {f : ∀ X, A X → ℝ}
    (h : ∀ s : ∀ X, A X, Tendsto (fun X => f X (s X)) l (𝓝 a)) :
    Tendsto (fun X => 𝔼 b, f X b) l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [e396_line_uniform h (Metric.ball_mem_nhds a (half_pos hε))] with X hX
  rw [Real.dist_eq]
  have hb : ∀ b, |f X b - a| ≤ ε/2 := by
    intro b
    simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp (hX b)).le
  have he := (abs_expect_le univ (fun b => f X b - a)).trans
    (expect_le_expect (g:=fun _ => ε/2) (fun b _ => hb b))
  simp only [expect_sub_distrib,Fintype.expect_const] at he
  exact he.trans_lt (half_lt_self hε)

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
    {G : E396Nil ι} {Ω : E396Shape α} {g : ℕ → ℝ → ι → ℝ} {w : E396Window}
    {p : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.lineMean (hbal : G.Balanced w g)
    (ht : Tendsto p w.base atTop) (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (p X))
    (hΩ : ∀ T ∈ Ω.base, T = ∅) (hr : (G.config Ω).Ready w.u) :
    ∃ (m : ℕ → ℤ) (d : ℕ → α → ℤ), (∀ X, ∅ ∈ Ω.base → m X = 0) ∧
    ∀ (x : ℕ → ℤ) (h : ℕ → α → ℤ) (y z : ℕ → ι → ℝ),
      (∀ X, ∅ ∈ Ω.base → y X = G.mul (g X (x X)) (z X)) → (∀ X, e396_intPoint (z X)) →
      (G.config Ω).Distributed w.u (fun X => p X ^2)
        (fun X => G.configLine Ω (g X) (x X) (h X) (m X) (d X) (y X) (z X)) := by
  obtain ⟨m,d,hm,hu⟩ := hbal.nonflat_line ht hg hp hΩ
  refine ⟨m,d,hm,fun x h y z hy hz => hr _ _ ?_ (fun X =>
    G.configLine_seq Ω _ _ _ _ _ _ _ (hg X)) (hu x h y z hy hz)⟩
  exact tendsto_atTop_mono (fun X => Nat.le_self_pow (by decide : 2 ≠ 0) _) ht
end
end

              
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α ι : Type} [DecidableEq α] {p : ℕ} [NeZero p] {G : E396Nil ι}
    {Ω : E396Shape α} {g : ℝ → ι → ℝ}

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configValue (G : E396Nil ι) (Ω : E396Shape α) (g : ℝ → ι → ℝ)
    (x : ZMod p) (h : α → ZMod p) : Ω.top → G.Space :=
  fun T => G.proj (g (x + ∑ a ∈ T.val, h a).val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.configRead (G : E396Nil ι) (Ω : E396Shape α)
    (y : ι → ℝ) : C((G.config Ω).Space, (T : Ω.top) → G.Space) where
  toFun := fun u T => G.act y (G.configMap Ω u T)
  continuous_toFun := continuous_pi fun T => (G.continuous_act_left y).comp
    ((continuous_apply T).comp (G.configMap Ω).continuous)

omit [NeZero p] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configRead_zero (G : E396Nil ι) (Ω : E396Shape α) :
    G.configRead Ω 0 = G.configMap Ω := by
  ext u T
  exact G.act_zero _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configRead_line (hg : G.Seq g) (hp : G.Period g p)
    (hΩ : ∀ T ∈ Ω.base, T = ∅)
    (x : ZMod p) (h : α → ZMod p) (m : ℤ) (d : α → ℤ) (y z : ι → ℝ)
    (hm : ∅ ∈ Ω.base → m = 0) (hy : ∅ ∈ Ω.base → y = G.mul (g x.val) z)
    (hz : e396_intPoint z) (n : ℕ) :
    G.configRead Ω y ((G.config Ω).proj
      (G.configLine Ω g x.val (fun a => (h a).val) m d y z n)) =
      G.configValue Ω g (x + (m:ZMod p)*(n:ZMod p)) (h + fun a => (d a : ZMod p)*n) := by
  funext T
  have hy' : ∅ ∈ Ω.base → y = G.mul (g (x.val:ℤ)) z := by simpa only [Int.cast_natCast] using hy
  have he := G.proj_evalFace_configLine Ω g x.val (fun a => (h a).val) m d y z
    hg hΩ hm hy' hz n T.val T.property
  rw [Int.cast_natCast] at he
  refine he.trans (E396Nil.periodic_proj_val hp ?_).symm
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val,
    Pi.add_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_line_translate {A : Type} [AddCommGroup A] [Fintype A] [Nonempty A]
    {N : ℕ} (hn : 0 < N) (f : A → ℝ) (s : ℕ → A) :
    (𝔼 b, 𝔼 n ∈ range N, f (b + s n)) = 𝔼 b, f b := by
  rw [expect_comm]
  have hs (n) : (𝔼 b, f (b + s n)) = 𝔼 b, f b :=
    Fintype.expect_equiv (Equiv.addRight (s n)) _ _ (fun _ => rfl)
  simp_rw [hs]
  exact expect_const (by simpa using hn.ne') _

variable [Fintype α] [Fintype ι] [DecidableEq ι] {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {f : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.free (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : Ω.base = ∅) (hr : (G.config Ω).Ready w.u)
    (F : C((T : Ω.top) → G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 x : ZMod (P X), 𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h))
      w.base (𝓝 ((G.config Ω).haar (F.comp (G.configMap Ω)))) := by
  have h₀ : ∀ T ∈ Ω.base, T = ∅ := by simp [hΩ]
  obtain ⟨m,d,hm,hu⟩ := hbal.lineMean ht hg hp h₀ hr
  let A (X : ℕ) := ZMod (P X) × (α → ZMod (P X))
  let Y (X : ℕ) (u : A X) := F (G.configValue Ω (f X) u.1 u.2)
  let S (X : ℕ) (n : ℕ) : A X := ((m X:ZMod (P X))*n,fun a => (d X a : ZMod (P X))*n)
  have he (X : ℕ) :
      (𝔼 x : ZMod (P X), 𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h)) =
        𝔼 u : A X, 𝔼 n ∈ range (P X^2), Y X (u + S X n) := by
    rw [e396_line_translate (by have := NeZero.pos (P X); positivity)]
    rw [← univ_product_univ,expect_product]
  simp_rw [he]
  refine e396_line_mean (fun u => ?_)
  have hu' := hu (fun X => (u X).1.val) (fun X a => ((u X).2 a).val)
    0 0 (by simp [hΩ]) (fun _ => e396_intPoint_zero)
    (F.comp (G.configMap Ω))
  refine hu'.congr' (Eventually.of_forall ?_)
  intro X
  apply expect_congr rfl
  intro n _
  have hx := G.configRead_line (hg X) (hp X) h₀ (u X).1 (u X).2 (m X) (d X) 0 0
    (hm X) (by simp [hΩ]) e396_intPoint_zero n
  rw [G.configRead_zero] at hx
  exact congrArg F hx
end
end

               
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {α ι κ : Type} {K : E396Nil α} {G : E396Nil ι} {H : E396Nil κ}
  {𝕜 : Type} [RCLike 𝕜]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Hom.orbit (φ : K.Hom G) (a : ι → ℝ) : C(K.Space,G.Space) :=
  ⟨fun z => G.act a (φ.map z), (G.continuous_act_left a).comp φ.map.continuous⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.orbit_apply (φ : K.Hom G) (a : ι → ℝ) (z : K.Space) :
    φ.orbit a z = G.act a (φ.map z) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.orbit_proj (φ : K.Hom G) (a : ι → ℝ) (z : α → ℝ) :
    φ.orbit a (K.proj z) = G.proj (G.mul a (φ.raw z)) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Hom.orbit_act (φ : K.Hom G) (a : ι → ℝ) (b : α → ℝ) (z : K.Space) :
    φ.orbit a (K.act b z) = G.act (G.mul (G.mul a (φ.raw b)) (G.inv a)) (φ.orbit a z) := by
  rw [φ.orbit_apply,φ.orbit_apply,φ.map_act,← G.act_mul,← G.act_mul,
    G.assoc _ (G.inv a), G.inv_mul,G.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.ker_inc (D : E396Nil.Exact K G H) (z : α → ℝ) :
    D.res.raw (D.inc.raw z) = 0 := (D.ker _).mpr ⟨_,rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.ker_conj (D : E396Nil.Exact K G H)
    (a : ι → ℝ) {b : ι → ℝ} (hb : D.res.raw b = 0) :
    D.res.raw (G.mul (G.mul a b) (G.inv a)) = 0 := by
  rw [D.res.mul,D.res.mul,D.res.inv,hb,H.mul_zero,H.mul_inv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.orbit_res (D : E396Nil.Exact K G H) (a : ι → ℝ) (z : K.Space) :
    D.res.map (D.inc.orbit a z) = D.res.map (G.proj a) := by
  obtain ⟨z,rfl⟩ := K.proj_surjective z
  rw [D.inc.orbit_proj,D.res.map_proj,D.res.map_proj,D.res.mul,D.ker_inc,H.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.orbit_fiber (D : E396Nil.Exact K G H)
    (a : ι → ℝ) (x : G.Space) (hx : D.res.map x = D.res.map (G.proj a)) :
    ∃ z, D.inc.orbit a z = x := by
  obtain ⟨x,rfl⟩ := G.proj_surjective x
  obtain ⟨b,hb,he⟩ := (H.proj_eq_mul _ _).mp hx
  let y := G.mul x (D.sec b)
  have hy : D.res.raw y = D.res.raw a := by
    unfold y
    rw [D.res.mul,D.right]
    exact he
  have h := (D.ker (G.mul (G.inv a) y)).mp (by rw [D.res.mul,D.res.inv,hy,H.inv_mul])
  obtain ⟨z,hz⟩ := h
  refine ⟨K.proj z,?_⟩
  rw [D.inc.orbit_proj,hz,G.mul_inv_cancel]
  exact G.proj_mul_int x (D.int hb)

variable [Finite α] [Finite ι] [Finite κ]

omit [Finite κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.average_lift (D : E396Nil.Exact K G H)
    (a : ι → ℝ) (L : C(G.Space,𝕜) →L[𝕜] 𝕜)
    (hL : ∀ b, D.res.raw b = 0 → ∀ g, L (G.slide b g) = L g)
    (f : C(G.Space,𝕜)) (l : List α) :
    ∃ g : C(G.Space,𝕜), L g = L f ∧
      g.comp (D.inc.orbit a) = K.haarList l (f.comp (D.inc.orbit a)) := by
  induction l with
  | nil => exact ⟨f,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    let B (t : ℝ) := G.mul (G.mul a (D.inc.raw (e396_axis i t))) (G.inv a)
    have hB : Continuous B := G.continuous_mul.comp
      ((G.continuous_mul.comp (continuous_const.prodMk
        (D.inc.cont.comp (e396_continuous_axis i)))).prodMk continuous_const)
    let F (t : ℝ) := G.slide (B t) g
    have := G.instCompact
    have hF : IntervalIntegrable F volume 0 1 :=
      ((G.slide_continuous g).comp hB).intervalIntegrable _ _
    refine ⟨∫ t in (0:ℝ)..1, F t,?_,?_⟩
    · have h : ∀ t, L (F t) = L g :=
        fun t => hL _ (D.ker_conj a (D.ker_inc _)) _
      rw [← L.intervalIntegral_comp_comm hF]
      simp only [h,intervalIntegral.integral_const,sub_zero,one_smul,hg]
    · rw [K.haarList_cons,← hg']
      ext z
      rw [K.haarStep_apply]
      change (ContinuousMap.evalCLM 𝕜 (D.inc.orbit a z)) (∫ t in (0:ℝ)..1, F t) = _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hF]
      simp only [ContinuousMap.evalCLM_apply,ContinuousMap.comp_apply,D.inc.orbit_act,F,
        G.slide_apply,B]

omit [Finite κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.orbit_unique (D : E396Nil.Exact K G H)
    (a : ι → ℝ) (L : C(G.Space,𝕜) →L[𝕜] 𝕜)
    (hL : ∀ b, D.res.raw b = 0 → ∀ g, L (G.slide b g) = L g)
    (hfib : ∀ g c, (∀ x, D.res.map x = D.res.map (G.proj a) → g x = c) → L g = c)
    (f : C(G.Space,𝕜)) : L f = K.haar (f.comp (D.inc.orbit a)) := by
  obtain ⟨g,hg,hg'⟩ := D.average_lift a L hL f
    (K.sorted_averages _ K.upper_all).choose
  rw [← hg]
  apply hfib
  intro x hx
  obtain ⟨z,rfl⟩ := D.orbit_fiber a x hx
  exact (congrArg (fun u : C(K.Space,𝕜) => u z) hg').trans (K.haar_value _ z)

omit [Finite κ] [Finite ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.orbit_invariant (D : E396Nil.Exact K G H)
    (a : ι → ℝ) {b : ι → ℝ} (hb : D.res.raw b = 0) (f : C(G.Space,𝕜)) :
    K.haar ((G.slide b f).comp (D.inc.orbit a)) = K.haar (f.comp (D.inc.orbit a)) := by
  obtain ⟨z,hz⟩ := (D.ker _).mp (D.ker_conj (G.inv a) hb)
  rw [G.inv_inv] at hz
  have he : (G.slide b f).comp (D.inc.orbit a) = K.slide z (f.comp (D.inc.orbit a)) := by
    ext x
    simp only [ContinuousMap.comp_apply, G.slide_apply,K.slide_apply,
      D.inc.orbit_act,hz,← G.assoc a (G.mul (G.inv a) b) a,G.mul_inv_right,
      G.mul_inv_cancel]
  rw [he,K.haar_act]

omit [Finite κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.orbit_eq (D : E396Nil.Exact K G H) {a b : ι → ℝ}
    (h : D.res.map (G.proj a) = D.res.map (G.proj b)) (f : C(G.Space,𝕜)) :
    K.haar (f.comp (D.inc.orbit a)) = K.haar (f.comp (D.inc.orbit b)) := by
  apply D.orbit_unique b (K.haar.comp (ContinuousMap.compCLM 𝕜 𝕜 (D.inc.orbit a)))
  · intro c hc g
    exact D.orbit_invariant a hc g
  intro g c hg
  have h' : g.comp (D.inc.orbit a) = ContinuousMap.const _ c := by
    ext z
    exact hg _ ((D.orbit_res a z).trans h)
  change K.haar (g.comp (D.inc.orbit a)) = c
  rw [h',K.haar_const]
end
end

                     
section
open Filter Finset Topology Function MeasureTheory
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {α ι κ : Type} {K : E396Nil α} {G : E396Nil ι} {H : E396Nil κ}
  {𝕜 : Type} [RCLike 𝕜] [Finite α] [Finite ι] [Finite κ]
  (D : E396Nil.Exact K G H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Exact.avgFn (f : C(G.Space,𝕜)) : C(H.Space,𝕜) where
  toFun := Quotient.lift (fun b => K.haar (f.comp (D.inc.orbit (D.sec b)))) (by
    intro b c h
    apply D.orbit_eq
    rw [D.res.map_proj,D.res.map_proj,D.right,D.right]
    exact (H.proj_eq _ _).mpr h)
  continuous_toFun := by
    let F : C((κ → ℝ) × K.Space,𝕜) :=
      ⟨_,f.continuous.comp (G.continuous_act.comp
        ((D.cont.comp continuous_fst).prodMk (D.inc.map.continuous.comp continuous_snd)))⟩
    exact H.quotient_proj.continuous_iff.mpr (K.haar.continuous.comp F.curry.continuous)

omit [Finite κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avgFn_proj (f : C(G.Space,𝕜)) (x : κ → ℝ) :
    D.avgFn f (H.proj x) = K.haar (f.comp (D.inc.orbit (D.sec x))) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Exact.avg : C(G.Space,𝕜) →L[𝕜] C(H.Space,𝕜) :=
  have := G.instCompact
  have := H.instCompact
  LinearMap.mkContinuous
    { toFun := D.avgFn
      map_add' := by
        intro f g
        ext x
        obtain ⟨x,rfl⟩ := H.proj_surjective x
        simp only [ContinuousMap.add_apply,D.avgFn_proj]
        exact map_add K.haar (f.comp _) (g.comp _)
      map_smul' := by
        intro a f
        ext x
        obtain ⟨x,rfl⟩ := H.proj_surjective x
        simp only [ContinuousMap.smul_apply,D.avgFn_proj,RingHom.id_apply]
        exact map_smul K.haar a (f.comp _) }
    1 (by
      intro f
      rw [one_mul]
      change ‖D.avgFn f‖ ≤ ‖f‖
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      obtain ⟨x,rfl⟩ := H.proj_surjective x
      rw [D.avgFn_proj]
      exact K.haar_bound _ (fun z => f.norm_coe_le_norm _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_proj (f : C(G.Space,𝕜)) (b : κ → ℝ) :
    D.avg f (H.proj b) = K.haar (f.comp (D.inc.orbit (D.sec b))) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_lift (f : C(G.Space,𝕜)) (a : ι → ℝ) :
    D.avg f (D.res.map (G.proj a)) = K.haar (f.comp (D.inc.orbit a)) := by
  rw [D.res.map_proj,D.avg_proj]
  apply D.orbit_eq
  rw [D.res.map_proj,D.res.map_proj,D.right]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_unique (q : H.Space) (L : C(G.Space,𝕜) →L[𝕜] 𝕜)
    (hL : ∀ b, D.res.raw b = 0 → ∀ g, L (G.slide b g) = L g)
    (hfib : ∀ g c, (∀ x, D.res.map x = q → g x = c) → L g = c)
    (f : C(G.Space,𝕜)) : L f = D.avg f q := by
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  rw [D.avg_proj]
  apply D.orbit_unique _ L hL _ f
  rwa [D.res.map_proj,D.right]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_support (f : C(G.Space,𝕜)) (q : H.Space) (c : 𝕜)
    (he : ∀ x, D.res.map x = q → f x = c) : D.avg f q = c := by
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  have h : f.comp (D.inc.orbit (D.sec q)) = ContinuousMap.const _ c := by
    ext z
    apply he
    rw [D.orbit_res,D.res.map_proj,D.right]
  rw [D.avg_proj,h,K.haar_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_slide (f : C(G.Space,𝕜)) (a : ι → ℝ) :
    D.avg (G.slide a f) = H.slide (D.res.raw a) (D.avg f) := by
  ext q
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  rw [H.slide_apply, H.act_proj, D.avg_proj]
  have e : H.proj (H.mul (D.res.raw a) q) = D.res.map (G.proj (G.mul a (D.sec q))) := by
    rw [D.res.map_proj,D.res.mul,D.right]
  rw [e,D.avg_lift]
  congr 1
  ext z
  exact congrArg f (G.act_mul a (D.sec q) (D.inc.map z)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_invariant (f : C(G.Space,𝕜)) {a : ι → ℝ}
    (ha : D.res.raw a = 0) : D.avg (G.slide a f) = D.avg f := by
  rw [D.avg_slide,ha]
  ext x
  simp only [H.slide_apply,H.act_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_one : D.avg (1 : C(G.Space,𝕜)) = 1 := by
  ext q
  exact D.avg_support _ q 1 (fun _ _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_norm (f : C(G.Space,𝕜)) :
    (have := G.instCompact; have := H.instCompact; ‖D.avg f‖ ≤ ‖f‖) := by
  have := G.instCompact
  have := H.instCompact
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  obtain ⟨x,rfl⟩ := H.proj_surjective x
  rw [D.avg_proj]
  exact K.haar_bound _ (fun z => f.norm_coe_le_norm _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_bound (f : C(G.Space,𝕜)) (q : H.Space) {C : ℝ}
    (h : ∀ x, D.res.map x = q → ‖f x‖ ≤ C) : ‖D.avg f q‖ ≤ C := by
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  rw [D.avg_proj]
  apply K.haar_bound
  intro z
  exact h _ (by rw [D.orbit_res,D.res.map_proj,D.right])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_nonneg (f : C(G.Space,ℝ)) (q : H.Space)
    (h : ∀ x, D.res.map x = q → 0 ≤ f x) : 0 ≤ D.avg f q := by
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  rw [D.avg_proj]
  apply K.haar_nonneg
  intro z
  exact h _ (by rw [D.orbit_res,D.res.map_proj,D.right])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_conj (f g : C(G.Space,ℂ)) (hg : ∀ x, g x = conj (f x)) (q : H.Space) :
    D.avg g q = conj (D.avg f q) := by
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  rw [D.avg_proj,D.avg_proj]
  exact K.haar_conj _ _ (fun _ => hg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_pull (f : C(H.Space,𝕜)) : D.avg (f.comp D.res.map) = f := by
  ext q
  exact D.avg_support _ q _ (fun _ h => congrArg f h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_pull_mul (f : C(H.Space,𝕜)) (g : C(G.Space,𝕜)) :
    D.avg (f.comp D.res.map * g) = f * D.avg g := by
  ext q
  obtain ⟨q,rfl⟩ := H.proj_surjective q
  rw [ContinuousMap.mul_apply,D.avg_proj,D.avg_proj]
  have e : (f.comp D.res.map * g).comp (D.inc.orbit (D.sec q)) =
      f (H.proj q) • g.comp (D.inc.orbit (D.sec q)) := by
    ext z
    simp only [ContinuousMap.comp_apply,ContinuousMap.mul_apply,D.orbit_res,
      D.res.map_proj,D.right,ContinuousMap.smul_apply,smul_eq_mul]
  rw [e,map_smul,smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_haar (f : C(G.Space,𝕜)) :
    H.haar (D.avg f) = G.haar f := by
  apply G.haar_unique (H.haar.comp D.avg)
  · rw [ContinuousLinearMap.comp_apply,D.avg_one,H.haar_one]
  intro g a
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,D.avg_slide,H.haar_act]
end
end
