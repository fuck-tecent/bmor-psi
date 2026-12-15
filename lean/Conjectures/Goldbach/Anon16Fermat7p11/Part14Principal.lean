import Conjectures.Goldbach.Anon16Fermat7p11.Part14Cut

noncomputable section
namespace F711.HeightData.Geo
open Polynomial

open scoped Classical

/-!
### Local evaluation by successive division

Write H(P) = max(1, |x(P)|). We keep the chart denominators in the
inequalities and square the bounds, so no square roots in the value group
are needed. The Gauss norm of the polynomial norm of u is the square of
its largest coefficient size. Multiplying by H(P) to the pole order gives
`scale`, which is multiplicative and bounds the squared evaluation.

The generators through Q are the two-coordinate minors of the embedding.
At a common point we take their first derivatives. The product of the
largest jets through Q and its conjugate is computed in `pairEq` by
dividing products of generators by X - x(Q). This works also on the chart
at infinity, where the degree-ten quotient has a dominant leading term.

For each zero Q of a section, multiply by the best generator through the
conjugate of Q and divide by X - x(Q). The quotient retains all remaining
orders, including repeats. This performs the interpolation one occurrence
at a time. The bound for the conjugate section and the factored norm force
equality in the resulting estimate.
-/
namespace Principal
open Gauss Valuative
variable (W : Place)

def H (P : Pt) : W.val.ValueGroup := max 1 (W.val.valuation P.1)

lemma H1 (P : Pt) : 1 ≤ H W P := le_max_left _ _
lemma Hpos (P : Pt) : 0 < H W P := zero_lt_one.trans_le (H1 W P)
lemma Hx (P : Pt) : W.val.valuation P.1 ≤ H W P := le_max_right _ _
@[simp] lemma Hmate (P : Pt) : H W (mate P) = H W P := rfl

abbrev baseMap := liftF.comp (ground K)

lemma groundVal (x : K) : W.val.valuation (baseMap x) ≤ 1 :=
  (W.val.valuation_le_one_iff _).mpr (W.property x)

lemma groundUnit {x : K} (hx : x ≠ 0) : W.val.valuation (baseMap x) = 1 := by
  by_contra h
  have h' := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    ((groundVal W x).lt_of_ne h) (groundVal W x⁻¹) zero_le zero_lt_one
  rw [← map_mul,← map_mul,mul_inv_cancel₀ hx,map_one,map_one,one_mul] at h'
  exact lt_irrefl _ h'

lemma natVal {n : ℕ} (hn : n ≠ 0) : W.val.valuation (n : L) = 1 := by
  simpa only [map_natCast] using groundUnit W (Nat.cast_ne_zero.mpr hn)

lemma twoVal : W.val.valuation (2 : L) = 1 := by simpa using natVal W (n := 2) (by decide)

lemma cfVal (p : K[X]) (i : ℕ) : W.val.valuation ((curve p).coeff i) ≤ 1 := by
  rw [curve,coeff_map]
  exact groundVal W _

lemma lcVal {p : K[X]} (hp : p ≠ 0) : W.val.valuation (curve p).leadingCoeff = 1 := by
  rw [curve,leadingCoeff_map]
  exact groundUnit W (leadingCoeff_ne_zero.mpr hp)

lemma sizeC (x : L) : polySize W.val (C x) = W.val.valuation x := by
  rw [polySize_fin W.val (d := 0) (by simp)]
  simp

lemma size0 : polySize W.val 0 = 0 := by simpa using sizeC W 0

lemma valEval (f : L[X]) (P : Pt) :
    W.val.valuation (f.eval P.1) ≤ polySize W.val f * H W P ^ f.natDegree := by
  obtain ⟨_,_,h⟩ := poly_peak W.val f
  rw [eval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i hi
  rw [map_mul,map_pow]
  exact mul_le_mul' (h.le i) ((pow_le_pow_left₀ zero_le (Hx W P) i).trans
    (pow_le_pow_right₀ (H1 W P) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))

lemma valLarge (f : L[X]) (P : Pt) (hP : 1 < H W P)
    (hf : polySize W.val f ≤ W.val.valuation f.leadingCoeff) (hn : f.leadingCoeff ≠ 0) :
    W.val.valuation (f.eval P.1) = W.val.valuation f.leadingCoeff * H W P ^ f.natDegree := by
  have hx : H W P = W.val.valuation P.1 := max_eq_right (by
    have h := lt_max_iff.mp hP
    exact (h.resolve_left (lt_irrefl _)).le)
  obtain ⟨_,_,h⟩ := poly_peak W.val f
  rw [eval_eq_sum_range, Valuation.map_sum_eq_of_lt W.val.valuation
    (j := f.natDegree) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [map_mul,map_pow,hx]; rfl
  intro i hi
  simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_singleton] at hi
  rw [map_mul,map_pow,map_mul,map_pow,← hx]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ((h.le i).trans hf)
    (pow_lt_pow_right₀ hP (by omega : i < f.natDegree)) zero_le (W.val.valuation.pos_iff.mpr hn)

lemma curveSize (p : K[X]) : polySize W.val (curve p) ≤ 1 := by
  obtain ⟨i,_,h⟩ := poly_peak W.val (curve p)
  exact h.hit.ge.trans (cfVal W p i)

variable {p : K[X]} {P Q : Pt}

lemma yVal (hd : p.natDegree = 11) (hP : onCurve p P) : W.val.valuation P.2 ^ 2 ≤ H W P ^ 11 := by
  rw [← map_pow,hP.2]
  refine (valEval W _ _).trans ?_
  rw [curve,natDegree_map,hd]
  exact mul_le_of_le_one_left' (curveSize W p)

def scale (p : K[X]) (P : Pt) (u : Bin) : W.val.ValueGroup :=
  polySize W.val (normPoly p u) * H W P ^ (normPoly p u).natDegree

lemma normMul (p : K[X]) (u v : Bin) :
    normPoly p (mul p u v) = normPoly p u * normPoly p v := by
  unfold normPoly mul
  dsimp
  ring

lemma scaleMul (p : K[X]) (P : Pt) (u v : Bin) :
    scale W p P (mul p u v) = scale W p P u * scale W p P v := by
  unfold scale
  rw [normMul,polySize_mul]
  by_cases a : normPoly p u = 0
  · simp [a,size0]
  by_cases b : normPoly p v = 0
  · simp [b,size0]
  rw [natDegree_mul a b,pow_add]
  ac_rfl

lemma normSize (hd : p.natDegree = 11) (u : Bin) :
    polySize W.val (normPoly p u) =
      max (polySize W.val u.1) (polySize W.val u.2) ^ 2 :=
  polySize_norm W.val _ _ _ (by rw [curve,natDegree_map,hd]) (cfVal W p)
    (lcVal W (fun e => by simp [e] at hd))

lemma evalBound (hd : p.natDegree = 11) (hP : onCurve p P) (u : Bin) :
    W.val.valuation (test (curve p) u P 0) ^ 2 ≤ scale W p P u := by
  let a := max (polySize W.val u.1) (polySize W.val u.2)
  have aux (f : L[X]) (h : polySize W.val f ≤ a) :
      W.val.valuation (f.eval P.1) ^ 2 ≤ a^2 * H W P ^ (2*f.natDegree) := by
    rw [Nat.mul_comm,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ zero_le ((valEval W f P).trans (mul_le_mul' h le_rfl)) _
  simp only [test,iter,scale,normSize W hd,norm_degree hd]
  refine (pow_le_pow_left₀ zero_le (W.val.valuation.map_add _ _) 2).trans ?_
  rw [max_pow_of_nonneg zero_le zero_le]
  refine max_le ((aux u.1 (le_max_left _ _)).trans (mul_le_mul' le_rfl
    (pow_le_pow_right₀ (H1 W P) (le_max_left _ _)))) ?_
  by_cases h : u.2 = 0
  · simp [h]
  rw [map_mul,mul_pow,ite_eq_right h]
  refine (mul_le_mul' (yVal W hd hP) (aux u.2 (le_max_right _ _))).trans ?_
  rw [mul_left_comm,← pow_add]
  exact mul_le_mul' le_rfl (pow_le_pow_right₀ (H1 W P) (le_max_right _ _))

def term (a : L) : Axis → Bin
  | .inl i => (C a * X ^ i.val,0)
  | .inr _ => (0,C a)

def line (Q : Pt) (i : Axis × Axis) : Bin :=
  term (embedPt Q i.2) i.1 - term (embedPt Q i.1) i.2

lemma lineEval (p : K[X]) (P Q : Pt) (i : Axis × Axis) :
    test (curve p) (line Q i) P 0 = wedge P Q i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [test,iter,wedge,line,term,embedPt] <;> ring

lemma lineVan (p : K[X]) (Q : Pt) (i : Axis × Axis) : van p Q (line Q i) 1 := by
  intro k hk
  rw [show k = 0 by omega,lineEval]
  simp [wedge]

lemma termBound (hd : p.natDegree = 11) (hQ : onCurve p Q) (i j : Axis) :
    let t := term (embedPt Q i) j
    (polySize W.val t.1)^2 ≤ H W Q ^ 11 ∧ (polySize W.val t.2)^2 ≤ H W Q ^ 11 ∧
      t.1.natDegree ≤ 5 ∧ t.2.natDegree ≤ 0 := by
  have a : W.val.valuation (embedPt Q i) ^ 2 ≤ H W Q ^ 11 := by
    cases i with
    | inl k =>
      rw [embedPt,map_pow,← pow_mul]
      exact (pow_le_pow_left₀ zero_le (Hx W Q) _).trans
        (pow_le_pow_right₀ (H1 W Q) (by omega))
    | inr => exact yVal W hd hQ
  cases j with
  | inl k =>
    have hx : polySize W.val (X ^ k.val) = 1 := by
      have he : polySize W.val X = 1 := by simpa using polySize_X_sub_C W.val 0
      generalize k.val = n
      induction n with
      | zero => simpa using sizeC W 1
      | succ n ih => rw [pow_succ,polySize_mul,ih,he,mul_one]
    simp only [term,polySize_mul,sizeC,hx,mul_one,size0,natDegree_zero]
    refine ⟨a,by simp,?_,le_rfl⟩
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C,natDegree_X_pow]
    omega
  | inr => simpa [term,size0,sizeC] using a

lemma subSize {f g : L[X]} {r : W.val.ValueGroup} (a : polySize W.val f ^ 2 ≤ r)
    (b : polySize W.val g ^ 2 ≤ r) : polySize W.val (f-g)^2 ≤ r := by
  obtain ⟨_,_,hf⟩ := poly_peak W.val f
  obtain ⟨_,_,hg⟩ := poly_peak W.val g
  obtain ⟨i,_,h⟩ := poly_peak W.val (f-g)
  rw [← h.hit,coeff_sub]
  refine (pow_le_pow_left₀ zero_le (W.val.valuation.map_sub _ _) 2).trans ?_
  rw [max_pow_of_nonneg zero_le zero_le]
  exact max_le ((pow_le_pow_left₀ zero_le (hf.le i) _).trans a)
    ((pow_le_pow_left₀ zero_le (hg.le i) _).trans b)

lemma lineSize (hd : p.natDegree = 11) (hQ : onCurve p Q) (i : Axis × Axis) :
    polySize W.val (normPoly p (line Q i)) ≤ H W Q ^ 11 ∧
    (normPoly p (line Q i)).natDegree ≤ 11 := by
  obtain ⟨a,b,c,d⟩ := termBound W hd hQ i.2 i.1
  obtain ⟨e,f,g,h⟩ := termBound W hd hQ i.1 i.2
  rw [normSize W hd,norm_degree hd,max_pow_of_nonneg zero_le zero_le]
  refine ⟨max_le (subSize W a e) (subSize W b f),?_⟩
  have l : (line Q i).1.natDegree ≤ 5 := (natDegree_sub_le _ _).trans (max_le c g)
  have r : (line Q i).2.natDegree ≤ 0 := (natDegree_sub_le _ _).trans (max_le d h)
  split <;> omega

lemma lineScale (hd : p.natDegree = 11) (hQ : onCurve p Q) (P : Pt) (i : Axis × Axis) :
    scale W p P (line Q i) ≤ (H W Q * H W P)^11 := by
  obtain ⟨a,b⟩ := lineSize W hd hQ i
  rw [mul_pow]
  exact mul_le_mul' a (pow_le_pow_right₀ (H1 W P) b)

def lin (Q : Pt) : Bin := (X-C Q.1,0)

lemma linScale (p : K[X]) (P Q : Pt) : scale W p P (lin Q) = (H W Q * H W P)^2 := by
  simp only [scale,normPoly,lin,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    natDegree_pow,natDegree_X_sub_C,Nat.mul_one,mul_pow]
  rw [pow_two (X-C Q.1),polySize_mul,polySize_X_sub_C,← pow_two]
  rfl

lemma divide (hQ : onCurve p Q) {u : Bin} (a : van p Q u 1) (b : van p (mate Q) u 1) :
    ∃ t, u = mul p (lin Q) t := by
  have l := a 0 (by decide)
  have r := b 0 (by decide)
  simp only [test,iter,mate] at l r
  have h : u.2.eval Q.1 = 0 := by
    let := charF
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:L) ≠ 0) hQ.1)
    linear_combination l - r
  rw [h,mul_zero,add_zero] at l
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.mpr (show IsRoot u.1 Q.1 from l)
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot u.2 Q.1 from h)
  exact ⟨(f,g),by apply Prod.ext <;> simp [mul,lin,hf,hg]⟩

def eps (P Q : Pt) : ℕ := if P = Q then 1 else 0

/-- Absolute value of the first nonzero jet of X - x(Q) at P. -/
def D (P Q : Pt) : W.val.ValueGroup := if P.1 = Q.1 then W.val.valuation P.2 else W.val.valuation (P.1-Q.1)

lemma splitX (hP : onCurve p P) (hQ : onCurve p Q) :
    eps P Q + eps P (mate Q) = if P.1 = Q.1 then 1 else 0 := by
  let := charF
  by_cases h : P.1 = Q.1
  · have e : P.2^2 = Q.2^2 := by rw [hP.2,h,hQ.2]
    have hn : mate Q ≠ Q := fun he => hQ.1 (neg_eq_self.mp (congrArg Prod.snd he))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
    · rw [Prod.ext h a]; simp [eps,Ne.symm hn]
    have he : P = mate Q := Prod.ext h a
    rw [he]; simp [eps,hn,show (mate Q).1 = Q.1 from rfl]
  have a : P ≠ Q := fun e => h (congrArg Prod.fst e)
  have b : P ≠ mate Q := fun e => h (show P.1 = (mate Q).1 from congrArg Prod.fst e)
  simp [eps,a,b,h]

lemma linOrd (hP : onCurve p P) (hQ : onCurve p Q) :
    orderAt (curve p) (lin Q) P (eps P Q + eps P (mate Q)) ∧
    W.val.valuation (test (curve p) (lin Q) P (eps P Q + eps P (mate Q))) = D W P Q := by
  rw [splitX hP hQ,D]
  split
  · rename_i e
    have he : test (curve p) (lin Q) P 1 = 2 * P.2 := by
      simp [test,iter,lin,mul_comm]
    refine ⟨⟨?_,?_⟩,by rw [he,map_mul,twoVal,one_mul]⟩
    · let := charF
      rw [he]; exact mul_ne_zero two_ne_zero hP.1
    intro i hi
    simp [show i = 0 by omega,test,iter,lin,e]
  rename_i e
  simp [orderAt,test,iter,lin,sub_ne_zero.mpr e]

lemma van0 (p : K[X]) (P : Pt) (u : Bin) : van p P u 0 := fun _ h => by omega

lemma leadVal {u v : Bin} {m n : ℕ} (hP : onCurve p P)
    (a : van p P u m) (b : van p P v n) :
    W.val.valuation (test (curve p) (mul p u v) P (m+n)) =
      W.val.valuation (test (curve p) u P m) * W.val.valuation (test (curve p) v P n) := by
  rw [leading hP a b,map_mul,map_mul,natVal W (Nat.choose_pos (Nat.le_add_right m n)).ne',
    one_mul]

lemma vanishLine (p : K[X]) (P Q : Pt) (i : Axis × Axis) :
    van p P (line Q i) (eps P Q) := by
  rw [eps]
  split
  · subst P; exact lineVan _ _ _
  exact van0 _ _ _

def jets (p : K[X]) (P Q : Pt) (i : Axis × Axis) : L :=
  test (curve p) (line Q i) P (eps P Q)

def E (p : K[X]) (P Q : Pt) : W.val.ValueGroup :=
  W.val.valuation (jets p P Q (pick W (jets p P Q)))

lemma jetsLe (p : K[X]) (P Q : Pt) (i : Axis × Axis) :
    W.val.valuation (jets p P Q i) ≤ E W p P Q := pick_le W _ i

lemma jetPair (hP : onCurve p P) (hQ : onCurve p Q) (i j : Axis × Axis)
    (t : Bin) (e : mul p (line Q i) (line (mate Q) j) = mul p (lin Q) t) :
    W.val.valuation (jets p P Q i) * W.val.valuation (jets p P (mate Q) j) =
    D W P Q * W.val.valuation (test (curve p) t P 0) := by
  obtain ⟨a,b⟩ := linOrd W hP hQ
  unfold jets
  rw [← leadVal W hP (vanishLine _ _ _ _) (vanishLine _ _ _ _),e,← b]
  have hv := leadVal W hP (u := lin Q) (m := eps P Q + eps P (mate Q)) a.2 (van0 p P t)
  rw [Nat.add_zero] at hv
  exact hv

lemma pairUpper (hd : p.natDegree = 11) (hP : onCurve p P) (hQ : onCurve p Q) :
    E W p P Q * E W p P (mate Q) ≤ D W P Q * (H W Q * H W P)^10 := by
  let i := pick W (jets p P Q)
  let j := pick W (jets p P (mate Q))
  obtain ⟨t,ht⟩ := divide hQ
    (van.mul' hQ (lineVan p Q i) (van0 p Q (line (mate Q) j)))
    (van.mul' (mate_on hQ) (van0 _ _ _) (lineVan _ _ _))
  unfold E
  rw [jetPair W hP hQ i j t ht]
  apply mul_le_mul' le_rfl
  apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
  refine (evalBound W hd hP t).trans ?_
  apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos (Hpos W Q) (Hpos W P)) 2)).mp
  rw [← linScale W p P Q,← scaleMul,← ht,scaleMul,linScale]
  refine (mul_le_mul' (lineScale W hd hQ P i) (lineScale W hd (mate_on hQ) P j)).trans ?_
  rw [Hmate,← pow_add,← pow_mul,← pow_add]

def vert (k : Fin 6) : Axis × Axis := (.inr (),.inl k)
def horiz : Axis × Axis := (.inl 1,.inl 0)

lemma horizEq (Q : Pt) : line Q horiz = lin Q := by
  simp [line,horiz,term,embedPt,lin,Prod.mk_sub_mk]

lemma vertEq (Q : Pt) (k : Fin 6) :
    line Q (vert k) = (-C Q.2 * X^k.val,C (Q.1^k.val)) := by
  simp [line,vert,term,embedPt,Prod.mk_sub_mk]

lemma vertNorm (p : K[X]) (Q : Pt) (k : Fin 6) :
    mul p (line Q (vert k)) (line (mate Q) (vert k)) =
      (-normPoly p (line Q (vert k)),0) := by
  rw [vertEq,vertEq]
  simp only [mate,mul,normPoly,map_neg]
  apply Prod.ext <;> dsimp <;> ring

lemma vertLower (hP : onCurve p P) (hQ : onCurve p Q) (k : Fin 6)
    (g : L[X]) (hg : normPoly p (line Q (vert k)) = (X-C Q.1)*g)
    (he : W.val.valuation (g.eval P.1) = (H W Q * H W P)^10) :
    D W P Q * (H W Q * H W P)^10 ≤ E W p P Q * E W p P (mate Q) := by
  have a : mul p (line Q (vert k)) (line (mate Q) (vert k)) =
      mul p (lin Q) (-g,0) := by
    rw [vertNorm,hg]; simp [mul,lin]
  have b := jetPair W hP hQ _ _ _ a
  simp only [test,iter,eval_neg,eval_zero,mul_zero,add_zero,Valuation.map_neg,he] at b
  rw [← b]
  exact mul_le_mul' (jetsLe W _ _ _ _) (jetsLe W _ _ _ _)

lemma vertDiv (hd : p.natDegree = 11) (hQ : onCurve p Q) (k : Fin 6) :
    ∃ g : L[X], normPoly p (line Q (vert k)) = (X-C Q.1)*g ∧
      polySize W.val g ≤ H W Q ^ 10 := by
  have h : X-C Q.1 ∣ normPoly p (line Q (vert k)) := by
    rw [dvd_iff_isRoot,IsRoot.def,vertEq]
    simp only [normPoly,eval_sub,eval_pow,eval_mul,eval_C,eval_neg,eval_X,← hQ.2]
    ring
  obtain ⟨g,hg⟩ := h
  refine ⟨g,hg,?_⟩
  have b := (lineSize W hd hQ (vert k)).1
  rw [hg,polySize_mul,polySize_X_sub_C] at b
  apply (mul_le_mul_iff_right₀ (Hpos W Q)).mp
  rw [← pow_succ']
  exact b

/-- Near infinity use the minor with y and either 1 or x⁵. After
division the degree-ten coefficient attains the Gauss norm. -/
lemma largeLower (hd : p.natDegree = 11) (hP : onCurve p P) (hQ : onCurve p Q)
    (hx : 1 < H W P) :
    D W P Q * (H W Q * H W P)^10 ≤ E W p P Q * E W p P (mate Q) := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 6, W.val.valuation (Q.1 ^ k.val) ^ 2 = H W Q ^ 10 := by
    rcases le_total (W.val.valuation Q.1) 1 with h|h
    · exact ⟨0, by simp [H,max_eq_left h]⟩
    exact ⟨5,by rw [map_pow,← pow_mul,H,max_eq_right h]; rfl⟩
  obtain ⟨g,hg,hs⟩ := vertDiv W hd hQ k
  apply vertLower W hP hQ k g hg
  have hn : Q.1 ^ k.val ≠ 0 := by
    intro e
    simp [e] at hk
    exact (pow_ne_zero 10 (Hpos W Q).ne') hk.symm
  have hp : p ≠ 0 := fun e => by simp [e] at hd
  have hc : curve p ≠ 0 := by simpa [curve] using hp
  let u := line Q (vert k)
  have hr : (curve p * u.2^2).natDegree = 11 := by
    simp only [u,vertEq]
    rw [natDegree_mul hc (pow_ne_zero _ (C_ne_zero.mpr hn)),natDegree_pow,
      natDegree_C,curve,natDegree_map,hd]
  have hl : (u.1^2).natDegree < (curve p * u.2^2).natDegree := by
    rw [hr,natDegree_pow]
    have hu : u.1.natDegree ≤ 5 := by
      simp only [u,vertEq]
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_neg,natDegree_C,natDegree_X_pow]
      omega
    omega
  have hdeg : (normPoly p u).natDegree = 11 :=
    (natDegree_sub_eq_right_of_natDegree_lt hl).trans hr
  have he : W.val.valuation g.leadingCoeff = H W Q ^ 10 := by
    have hc' : (normPoly p u).leadingCoeff = g.leadingCoeff := by
      rw [show normPoly p u = _ from hg,leadingCoeff_mul,(monic_X_sub_C _).leadingCoeff,one_mul]
    rw [← hc',normPoly,leadingCoeff_sub_of_degree_lt' (degree_lt_degree hl),
      leadingCoeff_mul,leadingCoeff_pow,Valuation.map_neg,map_mul,lcVal W hp,one_mul]
    rw [show u.2 = C (Q.1^k.val) from (congrArg Prod.snd (vertEq Q k)),leadingCoeff_C,map_pow,hk]
  have hn' : g.leadingCoeff ≠ 0 := W.val.valuation.ne_zero_iff.mp
    (he.trans_ne (pow_ne_zero _ (Hpos W Q).ne'))
  have hdg : g.natDegree = 10 := by
    rw [show normPoly p u = _ from hg,natDegree_mul (X_sub_C_ne_zero _)
      (leadingCoeff_ne_zero.mp hn'),natDegree_X_sub_C] at hdeg
    omega
  rw [valLarge W g P hx (hs.trans he.ge) hn',he,hdg,mul_pow]

lemma smallEval (f : L[X]) (hP : H W P = 1) (hf : polySize W.val f ≤ 1) :
    W.val.valuation (f.eval P.1) ≤ 1 := by
  simpa only [hP,one_pow,mul_one] using (valEval W f P).trans
    (mul_le_mul' hf (le_refl _))

lemma smooth (hp : Irreducible p) (hQ : onCurve p Q)
    (hx : H W Q = 1) (hy : W.val.valuation Q.2 < 1) :
    W.val.valuation ((derivative (curve p)).eval Q.1) = 1 := by
  obtain ⟨a,b,e⟩ := hp.separable
  have he : curve a * curve p + curve b * derivative (curve p) = 1 := by
    simp only [curve,derivative_map,← Polynomial.map_mul,← Polynomial.map_add,e,
      Polynomial.map_one]
  have ht := congrArg (eval Q.1) he
  simp only [eval_add,eval_mul,eval_one,← hQ.2] at ht
  have l : W.val.valuation ((curve a).eval Q.1 * Q.2^2) < 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left' (smallEval W _ hx (curveSize W a))).trans_lt
      (pow_lt_one₀ zero_le hy (by decide))
  have r : W.val.valuation ((derivative (curve p)).eval Q.1) ≤ 1 := by
    rw [curve,derivative_map]
    exact smallEval W _ hx (curveSize W _)
  apply r.eq_of_not_lt
  intro h
  have u : W.val.valuation ((curve b).eval Q.1 * (derivative (curve p)).eval Q.1) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (smallEval W _ hx (curveSize W b))).trans_lt h
  have w := W.val.valuation.map_add_lt l u
  rw [ht,map_one] at w
  exact lt_irrefl _ w

lemma closeUnit (g : L[X]) (hP : H W P = 1) (hQ : H W Q = 1)
    (hg : polySize W.val g ≤ 1) (h : W.val.valuation (g.eval Q.1) = 1) (hx : W.val.valuation (P.1 - Q.1) < 1) :
    W.val.valuation (g.eval P.1) = 1 := by
  obtain ⟨t,ht⟩ := dvd_iff_isRoot.mpr (show IsRoot (g-C (g.eval Q.1)) Q.1 by
    simp [IsRoot.def])
  have hs : polySize W.val t ≤ 1 := by
    have a : polySize W.val (g-C (g.eval Q.1)) ^ 2 ≤ 1 :=
      subSize W (pow_le_one₀ zero_le hg) (by rw [sizeC,h,one_pow])
    rw [ht,polySize_mul,polySize_X_sub_C,show max 1 (W.val.valuation Q.1) = 1 from hQ,one_mul] at a
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp (by simpa using a)
  apply Eq.trans _ h
  apply W.val.valuation.map_eq_of_sub_lt
  rw [h,← eval_C (a := g.eval Q.1) (x := P.1),← eval_sub,ht,eval_mul,eval_sub,eval_X,eval_C,map_mul]
  exact (mul_le_of_le_one_right' (smallEval W _ hP hs)).trans_lt hx

lemma normZero (p : K[X]) (Q : Pt) :
    normPoly p (line Q (vert 0)) = C Q.2 ^ 2 - curve p := by
  rw [vertEq]
  simp [normPoly]

lemma farLower (hd : p.natDegree = 11) (hP : onCurve p P) (hQ : onCurve p Q)
    (hx : H W P = 1) (hy : 1 < H W Q) :
    D W P Q * (H W Q * H W P)^10 ≤ E W p P Q * E W p P (mate Q) := by
  obtain ⟨g,hg,_⟩ := vertDiv W hd hQ 0
  apply vertLower W hP hQ 0 g hg
  have hp : p ≠ 0 := fun e => by simp [e] at hd
  have hc := lcVal W hp
  have h : W.val.valuation Q.2 ^ 2 = H W Q ^ 11 := by
    rw [← map_pow,hQ.2,valLarge W _ _ hy ((curveSize W p).trans hc.ge)
      (W.val.valuation.ne_zero_iff.mp (hc.trans_ne one_ne_zero)),hc,one_mul,
      curve,natDegree_map,hd]
  have he := congrArg (eval P.1) hg
  rw [normZero,eval_sub,eval_pow,eval_C,eval_mul,eval_sub,eval_X,eval_C] at he
  have hh : W.val.valuation ((curve p).eval P.1) < W.val.valuation (Q.2^2) := by
    rw [map_pow,h]
    exact (smallEval W _ hx (curveSize W p)).trans_lt (one_lt_pow₀ hy (by decide))
  have hv := W.val.valuation.map_sub_eq_of_lt_left hh
  have hq : H W Q = W.val.valuation Q.1 := max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le
  have h' : W.val.valuation P.1 < W.val.valuation Q.1 := (Hx W P).trans_lt (hx.trans_lt (hy.trans_eq hq))
  rw [he,map_mul,W.val.valuation.map_sub_eq_of_lt_right h',← hq,map_pow,h] at hv
  apply (mul_left_cancel₀ (Hpos W Q).ne')
  rw [hv,hx,mul_one,← pow_succ']

lemma mixedLower (hP : onCurve p P) (hQ : onCurve p Q) (i : Axis × Axis) :
    D W P Q * W.val.valuation (wedge P Q i) ≤ E W p P Q * E W p P (mate Q) ∧
    D W P Q * W.val.valuation (wedge P (mate Q) i) ≤ E W p P Q * E W p P (mate Q) := by
  have h := jetPair W hP hQ i horiz (line Q i) (by
    rw [horizEq]; simp [mul,lin,mate,mul_comm])
  have k := jetPair W hP hQ horiz i (line (mate Q) i) (by rw [horizEq])
  rw [lineEval] at h k
  rw [← h,← k]
  exact ⟨mul_le_mul' (jetsLe W _ _ _ _) (jetsLe W _ _ _ _),
    mul_le_mul' (jetsLe W _ _ _ _) (jetsLe W _ _ _ _)⟩

/-- In the integral chart the only case left by the coordinate
differences is a common branch residue. There the divided difference
is a unit by separability. -/
lemma pairEq (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (hQ : onCurve p Q) :
    E W p P Q * E W p P (mate Q) = D W P Q * (H W Q * H W P)^10 := by
  refine le_antisymm (pairUpper W hd hP hQ) ?_
  rcases (H1 W P).eq_or_lt with a|a
  case inr => exact largeLower W hd hP hQ a
  rcases (H1 W Q).eq_or_lt with b|b
  case inr => exact farLower W hd hP hQ a.symm b
  by_cases h : W.val.valuation (P.1 - Q.1) < 1 ∧ W.val.valuation Q.2 < 1
  · obtain ⟨g,hg,hs⟩ := vertDiv W hd hQ 0
    apply vertLower W hP hQ 0 g hg
    rw [normZero] at hg
    have he := congrArg (fun f : L[X] => (derivative f).eval Q.1) hg
    simp [derivative_mul,derivative_pow] at he
    rw [← a,← b,one_mul,one_pow]
    apply closeUnit W g a.symm b.symm (by simpa [← b] using hs) _ h.1
    rw [← he,Valuation.map_neg,smooth W hp hQ b.symm h.2]
  rw [← a,← b,one_mul,one_pow]
  have x := (mixedLower W hP hQ horiz).1
  have y := mixedLower W hP hQ (vert 0)
  simp [wedge,horiz,vert,embedPt,mate] at x y
  by_cases e : W.val.valuation (P.1-Q.1) < 1
  · have u : 1 ≤ W.val.valuation Q.2 := le_of_not_gt (fun l => h ⟨e,l⟩)
    have v : 1 ≤ max (W.val.valuation (P.2 - Q.2)) (W.val.valuation (P.2 - -Q.2)) := by
      have t := W.val.valuation.map_sub (P.2 - -Q.2) (P.2 - Q.2)
      rw [show P.2 - -Q.2 - (P.2-Q.2) = 2*Q.2 by ring,map_mul,twoVal,one_mul,max_comm] at t
      exact u.trans t
    rcases le_max_iff.mp v with v|v
    · exact (mul_le_mul' le_rfl v).trans y.1
    exact (mul_le_mul' le_rfl v).trans (by simpa [mate] using y.2)
  exact (mul_le_mul' le_rfl (le_of_not_gt e)).trans x

lemma mateNe (hP : onCurve p P) : P ≠ mate P := by
  let := charF
  exact fun e => hP.1 (neg_eq_self.mp (congrArg Prod.snd e.symm))

lemma mateE (hP : onCurve p P) :
    E W p P (mate P) = W.val.valuation P.2 * H W P ^ 5 := by
  have a (i : Axis × Axis) : jets p P (mate P) i = wedge P (mate P) i := by
    rw [jets,eps,ite_eq_right (mateNe hP),lineEval]
  have b (i : Fin 6) : W.val.valuation (wedge P (mate P) (vert i)) = W.val.valuation P.2 * W.val.valuation P.1 ^ i.val := by
    have e : wedge P (mate P) (vert i) = 2 * (P.2 * P.1 ^ i.val) := by
      simp [wedge,vert,embedPt,mate]; ring
    rw [e,map_mul,twoVal,one_mul,map_mul,map_pow]
  apply le_antisymm
  · unfold E
    rw [a]
    generalize pick W (jets p P (mate P)) = i
    have h (i : Fin 6) : W.val.valuation (wedge P (mate P) (vert i)) ≤ W.val.valuation P.2 * H W P ^ 5 := by
      rw [b]
      exact mul_le_mul' le_rfl ((pow_le_pow_left₀ zero_le (Hx W P) _).trans
        (pow_le_pow_right₀ (H1 W P) (by omega)))
    rcases i with ⟨i,j⟩
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [wedge,embedPt,mate]
      | inr j =>
        rw [wedge,W.val.valuation.map_sub_swap]
        simpa only [wedge,vert,mul_comm] using h i
    | inr i =>
      cases j with
      | inl j => exact h j
      | inr j => simp [wedge,embedPt,mate,mul_comm]
  rcases le_total (W.val.valuation P.1) 1 with h|h
  · have u := jetsLe W p P (mate P) (vert 0)
    rw [a,b] at u
    simpa [H,max_eq_left h] using u
  have u := jetsLe W p P (mate P) (vert 5)
  rw [a,b] at u
  exact (by rw [H,max_eq_right h]; exact u)

def B (P Q : Pt) : W.val.ValueGroup := ((localPair Q P).toMul W).val

lemma Bpos (P Q : Pt) : 0 < B W P Q :=
  lt_of_le_of_ne zero_le (Ne.symm ((localPair Q P).toMul W).ne_zero)

lemma diagE (hp : Irreducible p) (hd : p.natDegree = 11) (hP : onCurve p P) :
    E W p P P = H W P ^ 15 := by
  have e := pairEq W hp hd hP hP
  rw [mateE W hP,D,ite_eq_left rfl,← pow_two,← pow_mul] at e
  apply mul_right_cancel₀ (mul_ne_zero (W.val.valuation.ne_zero_iff.mpr hP.1)
    (pow_ne_zero 5 (Hpos W P).ne'))
  rw [e,mul_left_comm,← pow_add]

lemma evalLogs (l : Logs) (n : ℕ) :
    (((n • l : Logs).toMul W).val) = ((l.toMul W).val)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,pow_succ,← ih]; rfl

lemma Eeq (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (Q : Pt) :
    E W p P Q = B W P Q * (H W Q * H W P)^5 := by
  rw [B,localPair_comm,localPair]
  by_cases h : P = Q
  · subst Q
    rw [ite_eq_left rfl,diagE W hp hd hP,evalLogs,← pow_two,← pow_mul]
    change H W P ^ 15 = H W P ^ 5 * H W P ^ (2*5)
    rw [← pow_add]
  rw [ite_eq_right h]
  have he : jets p P Q = wedge P Q := by
    funext i
    rw [jets,eps,ite_eq_right h,lineEval]
  rw [E,he,← peak_val W (wedge_ne h),mul_comm (H W Q)]
  have ha := evalLogs W (xlog P.1 + xlog Q.1) 5
  change _ = (H W P * H W Q)^5 at ha
  rw [← ha,← Units.val_mul]
  exact congrArg (fun l : Logs => (l.toMul W).val) (sub_add_cancel _ _).symm

lemma Beq (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (hQ : onCurve p Q) :
    B W P Q * B W P (mate Q) = D W P Q := by
  have h := pairEq W hp hd hP hQ
  rw [Eeq W hp hd hP,Eeq W hp hd hP,Hmate,mul_mul_mul_comm,← pow_add] at h
  exact mul_right_cancel₀ (pow_ne_zero 10 (mul_pos (Hpos W Q) (Hpos W P)).ne') h

lemma vanishCancel {u v : Bin} {m n : ℕ} (hP : onCurve p P)
    (a : orderAt (curve p) u P m) (b : van p P (mul p u v) (m+n)) :
    van p P v n := by
  intro k hk
  by_contra he
  obtain ⟨i,hi,ho⟩ := smaller (p := p) (P := P) (u := v) (m := k)
    (fun h => he (h k (by omega)))
  exact (product_order hP a ho).1 (b _ (by omega))

lemma countCons (R Q : Pt) (A : Divisor) :
    (Q ::ₘ A).count R = eps R Q + A.count R := by
  rw [Multiset.count_cons,add_comm]; rfl

include W in
lemma stepVan {u t : Bin} (hQ : onCurve p Q) {A : Divisor}
    (hu : ∀ R, onCurve p R → van p R u ((Q ::ₘ A).count R))
    (i : Axis × Axis) (e : mul p u (line (mate Q) i) = mul p (lin Q) t)
    (R : Pt) (hR : onCurve p R) : van p R t (A.count R) := by
  apply vanishCancel hR (linOrd W hR hQ).1
  rw [← e,add_right_comm,← countCons]
  exact van.mul' hR (hu R hR) (vanishLine _ _ _ _)

lemma stepVal (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (hQ : onCurve p Q) {u t : Bin} {A : Divisor}
    (hu : van p P u ((Q ::ₘ A).count P)) (ht : van p P t (A.count P))
    (e : mul p u (line (mate Q) (pick W (jets p P (mate Q)))) = mul p (lin Q) t) :
    W.val.valuation (test (curve p) u P ((Q ::ₘ A).count P)) * (H W Q * H W P)^5 =
      W.val.valuation (test (curve p) t P (A.count P)) * B W P Q := by
  have a := leadVal W hP hu (vanishLine p P (mate Q) (pick W (jets p P (mate Q))))
  have b := leadVal W hP (show van p P (lin Q) (eps P Q + eps P (mate Q))
    from (linOrd W hP hQ).1.2) ht
  have h : (Q ::ₘ A).count P + eps P (mate Q) = eps P Q + eps P (mate Q) + A.count P := by
    rw [countCons,add_right_comm]
  rw [e,h,b,(linOrd W hP hQ).2] at a
  change _ = _ * E W p P (mate Q) at a
  rw [Eeq W hp hd hP,Hmate,← Beq W hp hd hP hQ] at a
  apply mul_right_cancel₀ (Bpos W P (mate Q)).ne'
  rw [mul_right_comm, mul_assoc,← a]
  ac_rfl

lemma stepScale (hd : p.natDegree = 11) (hQ : onCurve p Q) (P : Pt)
    {u t : Bin} {i : Axis × Axis} (e : mul p u (line (mate Q) i) = mul p (lin Q) t) :
    scale W p P t ≤ scale W p P u * (H W Q * H W P)^9 := by
  have h := lineScale W hd (mate_on hQ) P i
  rw [Hmate] at h
  apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos (Hpos W Q) (Hpos W P)) 2)).mp
  rw [← linScale W p P Q,← scaleMul,← e,scaleMul,linScale,mul_left_comm,← pow_add]
  exact mul_le_mul' le_rfl h

def volume (A : Divisor) (P : Pt) : W.val.ValueGroup := (A.map fun Q => H W Q * H W P).prod

def pairingVal (A : Divisor) (P : Pt) : W.val.ValueGroup := ((atPoint A P).toMul W).val

lemma pairingCons (Q : Pt) (A : Divisor) (P : Pt) :
    pairingVal W (Q ::ₘ A) P = B W P Q * pairingVal W A P := by
  unfold pairingVal atPoint
  rw [Multiset.map_cons,Multiset.sum_cons]; rfl

lemma volumeCons (Q : Pt) (A : Divisor) (P : Pt) :
    volume W (Q ::ₘ A) P = H W Q * H W P * volume W A P := by
  simp [volume]

lemma volumePos (A : Divisor) (P : Pt) : 0 < volume W A P := by
  induction A using Multiset.induction_on with
  | empty => simp [volume]
  | cons Q A ih =>
    rw [volumeCons]
    exact mul_pos (mul_pos (Hpos W Q) (Hpos W P)) ih

lemma combineBound {x y a b r s c d : W.val.ValueGroup} (hr : 0 < r)
    (h : x * r^5 = y * b) (k : d ≤ c * r^9) (j : y^2 * s ≤ d * a^2) :
    x^2 * (r*s) ≤ c * (b*a)^2 := by
  apply (mul_le_mul_iff_left₀ (pow_pos hr 9)).mp
  calc
    _ = (x * r^5)^2 * s := by
      rw [mul_pow,← pow_mul,show 5*2 = 1+9 by decide,pow_add,pow_one]; ac_rfl
    _ = (y^2*s)*b^2 := by rw [h,mul_pow]; ac_rfl
    _ ≤ (c*r^9*a^2)*b^2 := mul_le_mul' (j.trans (mul_le_mul' k le_rfl)) le_rfl
    _ = _ := by rw [mul_pow]; ac_rfl

/-- Newton division at one occurrence at a time. The multiplier through
the opposite sheet is chosen by the largest evaluation jet at P. -/
lemma bound (hp : Irreducible p) (hd : p.natDegree = 11) (hP : onCurve p P)
    (A : Divisor) (ha : ∀ Q ∈ A, onCurve p Q) (u : Bin)
    (hu : ∀ R, onCurve p R → van p R u (A.count R)) :
    W.val.valuation (test (curve p) u P (A.count P))^2 * volume W A P ≤ scale W p P u * pairingVal W A P ^ 2 := by
  induction A using Multiset.induction_on generalizing u with
  | empty => simpa [volume,pairingVal,atPoint] using evalBound W hd hP u
  | cons Q A ih =>
    have hQ := ha Q (Multiset.mem_cons_self _ _)
    let i := pick W (jets p P (mate Q))
    have hv : van p Q u 1 := by
      intro k hk
      apply hu Q hQ
      rw [countCons,eps,ite_eq_left rfl]; omega
    obtain ⟨t,ht⟩ := divide hQ (van.mul' hQ hv (van0 p Q (line (mate Q) i)))
      (van.mul' (mate_on hQ) (van0 _ _ _) (lineVan _ _ _))
    have h := stepVan W hQ hu i ht
    have j := ih (fun R hr => ha R (Multiset.mem_cons_of_mem hr)) t h
    rw [volumeCons,pairingCons]
    exact combineBound W (mul_pos (Hpos W Q) (Hpos W P))
      (stepVal W hp hd hP hQ (hu P hP) (h P hP) ht) (stepScale W hd hQ P ht) j

def xs (A : Divisor) : L[X] := (A.map fun R => X - C R.1).prod

lemma xsMonic (A : Divisor) : (xs A).Monic :=
  monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma topVal (hd : p.natDegree = 11) (u : Bin) :
    W.val.valuation (normPoly p u).leadingCoeff = W.val.valuation (top u)^2 := by
  unfold top normPoly
  by_cases he : u.2 = 0
  · simp [he,leadingCoeff_pow]
  have hp : p ≠ 0 := fun e => by simp [e] at hd
  have hc : curve p ≠ 0 := by simpa [curve] using hp
  have h : (curve p * u.2^2).natDegree = 11 + 2 * u.2.natDegree := by
    rw [natDegree_mul hc (pow_ne_zero _ he),natDegree_pow,curve,natDegree_map,hd]
  have k := natDegree_pow u.1 2
  split
  · rename_i hb
    have hb' := hb.resolve_left he
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega)),leadingCoeff_pow,map_pow]
  rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by omega)),Valuation.map_neg,
    leadingCoeff_mul,map_mul,lcVal W hp,one_mul,leadingCoeff_pow,map_pow]

lemma xsVolume (A : Divisor) (P : Pt) :
    polySize W.val (xs A) * H W P ^ A.card = volume W A P := by
  induction A using Multiset.induction_on with
  | empty => simp [xs,volume,show polySize W.val 1 = 1 by simpa using sizeC W 1]
  | cons Q A ih =>
    rw [show xs (Q ::ₘ A) = (X-C Q.1) * xs A by simp [xs],
      polySize_mul,polySize_X_sub_C,volumeCons,← ih,Multiset.card_cons,pow_succ]
    unfold H
    ac_rfl

lemma normEq {A : Divisor} (z : Cut p A) :
    normPoly p z.u = C (normPoly p z.u).leadingCoeff * xs A := by
  obtain ⟨a,ha⟩ := (show Associated (normPoly p z.u) (xs A) from z.norm).symm
  rw [← ha,leadingCoeff_mul,(xsMonic A).leadingCoeff,one_mul,mul_comm]
  have e := natDegree_eq_zero_of_isUnit a.isUnit
  rw [leadingCoeff,e,← eq_C_of_natDegree_eq_zero e]

lemma cutScale {A : Divisor} (hd : p.natDegree = 11) (z : Cut p A) (P : Pt) :
    scale W p P z.u = W.val.valuation (top z.u)^2 * volume W A P := by
  unfold scale
  rw [norm_degree hd,z.deg,normEq z,polySize_mul,sizeC,topVal W hd,mul_assoc,xsVolume]

lemma cutBound {A : Divisor} (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (z : Cut p A) :
    W.val.valuation (test (curve p) z.u P (A.count P)) ≤ W.val.valuation (top z.u) * pairingVal W A P := by
  have h := bound W hp hd hP A z.valid z.u (fun R hr => (z.ord R hr).2)
  rw [cutScale W hd,mul_right_comm,← mul_pow] at h
  exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    ((mul_le_mul_iff_left₀ (volumePos W A P)).mp h)

lemma mateMate (R : Pt) : mate (mate R) = R := by simp [mate]

lemma mapCount (A : Divisor) (R : Pt) : (A.map mate).count R = A.count (mate R) := by
  have h := Multiset.count_map_eq_count' mate A
    (show Function.Involutive mate from mateMate).injective (mate R)
  rwa [mateMate] at h

lemma flipNorm (p : K[X]) (u : Bin) : normPoly p (flipBin u) = normPoly p u := by
  simp [normPoly,flipBin]

lemma flipBound {A : Divisor} (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (z : Cut p A) :
    W.val.valuation (test (curve p) (flipBin z.u) P ((A.map mate).count P)) ≤
      W.val.valuation (top z.u) * pairingVal W (A.map mate) P := by
  have ha : ∀ R ∈ A.map mate, onCurve p R := by
    intro R hr
    obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp hr
    exact mate_on (z.valid Q hQ)
  have hu : ∀ R, onCurve p R → van p R (flipBin z.u) ((A.map mate).count R) := by
    intro R hr
    rw [mapCount]
    exact (order_flip (z.ord _ (mate_on hr))).2
  have h := bound W hp hd hP _ ha _ hu
  have e : scale W p P (flipBin z.u) = scale W p P z.u := by rw [scale,flipNorm,scale]
  have v : volume W (A.map mate) P = volume W A P := by
    simp only [volume,Multiset.map_map,Function.comp_def,Hmate]
  rw [e,v,cutScale W hd,mul_right_comm,← mul_pow] at h
  exact (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    ((mul_le_mul_iff_left₀ (volumePos W A P)).mp h)

/-- Evaluate the leading jet of the factored norm. The count on each
sheet contributes separately even when several roots share an x-coordinate. -/
lemma normJets (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (A : Divisor) (ha : ∀ Q ∈ A, onCurve p Q) (c : L) :
    let v : Bin := (C c * xs A,0)
    let n := A.count P + (A.map mate).count P
    van p P v n ∧ W.val.valuation (test (curve p) v P n) =
      W.val.valuation c * (pairingVal W A P * pairingVal W (A.map mate) P) := by
  induction A using Multiset.induction_on with
  | empty =>
    constructor
    · simpa only [Multiset.map_zero,Multiset.count_zero,Nat.add_zero] using
        van0 p P (C c * xs 0,0)
    simp [test,iter,xs,pairingVal,atPoint]
  | cons Q A ih =>
    have hQ := ha Q (Multiset.mem_cons_self _ _)
    obtain ⟨hv,he⟩ := ih (fun R hr => ha R (Multiset.mem_cons_of_mem hr))
    have l : (C c * xs (Q ::ₘ A),0) = mul p (lin Q) (C c * xs A,0) := by
      simp [mul,lin,xs,mul_left_comm]
    dsimp only
    rw [l,Multiset.map_cons,countCons,countCons,add_add_add_comm,pairingCons,pairingCons]
    have hlin : van p P (lin Q) (eps P Q + eps P (mate Q)) := (linOrd W hP hQ).1.2
    refine ⟨van.mul' hP hlin hv,?_⟩
    rw [leadVal W hP hlin hv,(linOrd W hP hQ).2,he,← Beq W hp hd hP hQ]
    ac_rfl

lemma normProduct {A : Divisor} (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (z : Cut p A) :
    W.val.valuation (test (curve p) z.u P (A.count P)) *
      W.val.valuation (test (curve p) (flipBin z.u) P ((A.map mate).count P)) =
      (W.val.valuation (top z.u) * pairingVal W A P) * (W.val.valuation (top z.u) * pairingVal W (A.map mate) P) := by
  have a : van p P z.u (A.count P) := (z.ord P hP).2
  have b : van p P (flipBin z.u) ((A.map mate).count P) := by
    rw [mapCount]
    exact (order_flip (z.ord _ (mate_on hP))).2
  have e : mul p z.u (flipBin z.u) = (C (normPoly p z.u).leadingCoeff * xs A,0) := by
    rw [← normEq z]
    apply Prod.ext <;> simp only [mul,flipBin,normPoly] <;> ring
  rw [← leadVal W hP a b,e,(normJets W hp hd hP A z.valid _).2,topVal W hd,pow_two]
  ac_rfl

lemma exactValue {A : Divisor} (hp : Irreducible p) (hd : p.natDegree = 11)
    (hP : onCurve p P) (z : Cut p A) :
    pairingVal W A P = W.val.valuation (factor z P) := by
  have he := normProduct W hp hd hP z
  have h := cutBound W hp hd hP z
  have k := flipBound W hp hd hP z
  have hx := W.val.valuation.pos_iff.mpr (z.ord P hP).1
  have hy : 0 < W.val.valuation (test (curve p) (flipBin z.u) P ((A.map mate).count P)) := by
    rw [mapCount]
    exact W.val.valuation.pos_iff.mpr (order_flip (z.ord _ (mate_on hP))).1
  have ht : W.val.valuation (top z.u) ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    exact hx.not_ge h
  have heq := h.eq_of_not_lt fun h' =>
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h' k zero_le (hy.trans_le k)).ne he
  rw [factor,map_div₀,heq,mul_div_cancel_left₀ _ ht]

end Principal

/-- Local evaluation of the leading term of a section, including the
case where the evaluation point belongs to the zero divisor. -/
theorem principal_at (p : K[X]) (hp : Irreducible p) (hd : p.natDegree = 11)
    (A : Divisor) (z : Cut p A) (P : Pt) (hP : onCurve p P) (W : Place) :
    ((atPoint A P).toMul W).val = W.val.valuation (factor z P) := by
  exact Principal.exactValue W hp hd hP z

theorem principal_law (p : K[X]) (hp : Irreducible p) (hd : p.natDegree = 11) :
    LocalLaw p := by
  intro A z P hP
  apply Additive.toMul.injective
  funext W
  apply Units.ext
  have h := principal_at p hp hd A z P hP W
  have hn : factor z P ≠ 0 :=
    W.val.valuation.ne_zero_iff.mp (h ▸ ((atPoint A P).toMul W).ne_zero)
  exact h.trans (level_val W hn).symm

end F711.HeightData.Geo
end
