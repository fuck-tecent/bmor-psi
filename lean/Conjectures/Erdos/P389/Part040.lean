import Conjectures.Erdos.P389.Part039


                 
section
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MonomUnit (a b : Option I) : Matrix (Option I) (Option I) ℤ :=
  Matrix.of fun i j => if i = a then if j = b then 1 else 0 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomUnit_eval (a b : Option I) (z : I → ℚ) :
    e396LiftQuadratic (e396MonomUnit a b) z = e396LiftUnit z a * e396LiftUnit z b := by
  simp [e396LiftQuadratic,e396MonomUnit,ite_mul,apply_ite]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MonomRel (a b c : I) : Matrix (Option I) (Option I) ℤ :=
  e396MonomUnit (some a) none - e396MonomUnit (some b) (some c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomRel_eval (a b c : I) (z : I → ℚ) :
    e396LiftQuadratic (e396MonomRel a b c) z = 0 ↔ z a = z b * z c := by
  have he (A B : Matrix (Option I) (Option I) ℤ) :
      e396LiftQuadratic (A - B) z = e396LiftQuadratic A z - e396LiftQuadratic B z := by
    simp only [e396LiftQuadratic,Matrix.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
  rw [e396MonomRel,he,e396MonomUnit_eval,e396MonomUnit_eval]
  simp [e396LiftUnit,sub_eq_zero]

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomRel_bound (a b c : I) (i j : Option I) :
    |e396MonomRel a b c i j| ≤ 1 := by
  simp only [e396MonomRel,e396MonomUnit,Matrix.sub_apply,Matrix.of_apply]
  split_ifs <;> norm_num

                                                                            
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.checks {ι : Type} [Fintype ι] {w : ι → ℕ} {k : ℕ}
    (hw : ∀ i, 0 < w i) (hb : ∀ i, w i ≤ k) :
    ∃ (K : Type) (form : K → Matrix (Option (E396Monom w k)) (Option (E396Monom w k)) ℤ),
      (∀ a i j, |form a i j| ≤ 1) ∧
      ∀ z, (∀ a, e396LiftQuadratic (form a) z = 0) ↔ ∃ x, z = (fun m => m.valQ x) := by
  classical
  let K := {im : ι × E396Monom w k // w im.1 + im.2.wt ≤ k}
  let form (a : K) := e396MonomRel (E396Monom.cons hw a.1.1 a.1.2 a.2)
    (E396Monom.single hb a.1.1) a.1.2
  refine ⟨K,form,fun a i j => e396MonomRel_bound _ _ _ i j,?_⟩
  intro z
  constructor
  · intro hz
    refine ⟨fun i => z (E396Monom.single hb i),?_⟩
    funext m
    refine E396Monom.induction hw hb (P:=fun m =>
      z m = m.valQ (fun i => z (E396Monom.single hb i))) ?_ ?_ m
    · intro i
      rw [E396Monom.valQ_single]
    intro i n h ih
    have hh := (e396MonomRel_eval _ _ _ z).mp (hz ⟨(i,n),h⟩)
    rw [hh,E396Monom.valQ_cons,ih]
  rintro ⟨x,rfl⟩ a
  unfold form
  rw [e396MonomRel_eval]
  simp only [E396Monom.valQ_cons,E396Monom.valQ_single]
end

                  
section
open Finset Matrix
noncomputable section

variable {V A J κ N : Type} [Group N] {n k M D Hgt : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N) (h : B.Ready)
    (ht : (G.template k).threshold ≤ M)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.features (ht : (G.template k).threshold ≤ M) :
    (B.transport R h).Features (G.RJIndex k) where
  label := B.label
  hinj := B.hinj
  primes := B.primes
  val := R.val k
  sep := fun _ _ => R.val_sep B.hw
  base := fun x a _ => P.transport_base R (B.j x a) (B.ratio a)
  integral := fun p _ hu => R.val_integral B.hw (hp:=(h.good p).group) hu
  strong := fun p _ hu _ => R.val_strong B.hw (hp:=(h.good p).group) hu
  left := fun p _ hu hc => (G.template k).left R (ht.trans (B.lower p))
    (hp:=(h.good p).group) hu hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.checks :
    ∃ (K : Type) (C : (B.features R h ht).Checks K), ∀ a i j, |C.form a i j| ≤ 1 := by
  obtain ⟨K,L,hl,he⟩ := E396Monom.checks G.slotW_pos (G.slotW_le B.hw)
  have hz : ∀ u, (B.transport R h).clip u = 1 → ∀ a,
      e396LiftQuadratic (L a) ((B.features R h ht).val u) = 0 :=
    fun u _ => (he _).mpr ⟨R.top u,rfl⟩
  have hw : ∀ q, (∀ a, e396LiftQuadratic (L a) q = 0) →
      ∃ z, (B.transport R h).clip z = 1 ∧ (B.features R h ht).val z = q := by
    intro q hq
    obtain ⟨x,rfl⟩ := (he q).mp hq
    obtain ⟨z,hz,hx⟩ := R.top_full x
    refine ⟨z,hz,?_⟩
    funext m
    change m.valQ (R.top z) = _
    rw [hx]
  exact ⟨K,⟨L,hz,hw⟩,hl⟩
end
end

              
section
open Finset
noncomputable section

variable {ι κ N : Type} [Group N] {G : E396Nil ι} (P : G.RJAlphabet κ)
    (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.word (l : List κ) : MulAut N :=
  (l.map (P.aut R)).prod

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.word_nil : P.word R [] = 1 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.word_cons (i : κ) (l : List κ) :
    P.word R (i::l) = P.aut R i * P.word R l := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.word_join (l s : List κ) :
    P.word R (l++s) = P.word R l * P.word R s := by
  simp only [word,List.map_append,List.prod_append]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.word_back (l : List κ) :
    P.word R (l.reverse.map P.rev) = (P.word R l)⁻¹ := by
  induction l with
  | nil => simp only [List.reverse_nil,List.map_nil,P.word_nil,inv_one]
  | cons i l ih =>
    rw [List.reverse_cons,List.map_append,P.word_join,ih,P.word_cons,mul_inv_rev,P.aut_inv]
    simp only [List.map_cons,List.map_nil,P.word_cons,P.word_nil,mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.word_comm (l : List κ) (r : ℚˣ) :
    Commute (P.word R l) (R.dilation r) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons i l ih => exact (P.aut_comm R i r).mul_left ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.word_base (l : List κ) (z : N) :
    R.clip z = 1 ↔ R.clip (P.word R l z) = 1 := by
  induction l with
  | nil => exact Iff.rfl
  | cons i l ih => exact ih.trans (P.aut_base R i _)

variable {V A J : Type} {n k M D Hgt : ℕ} {G₁ : E396Nil (Fin n)}
    {P₁ : G₁.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P₁ W k M D Hgt) (S : G₁.RJets N) (h : B.Ready)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.path_act (x : V) (w : E396LiftList A J) :
    ∃ l : List κ, l.length = w.length ∧
      ((B.transport S h).path x w).act =
        (P₁.word S l * S.dilation (e396LiftScale B.unit w) : MulAut N) := by
  induction w generalizing x with
  | nil =>
    refine ⟨[],rfl,?_⟩
    rw [P₁.word_nil,e396LiftScale_nil,map_one,mul_one]
    rfl
  | cons a w ih =>
    obtain ⟨l,hl,he⟩ := ih (W.step x a)
    refine ⟨B.j x a::l,by simp [hl],?_⟩
    change (P₁.transport S (B.j x a) (B.ratio a) *
      (((B.transport S h).path (W.step x a) w).act : MulAut N) : MulAut N) = _
    rw [he,P₁.word_cons,e396LiftScale_cons,map_mul]
    change S.dilation (B.ratio a) * P₁.aut S (B.j x a) *
      (P₁.word S l * S.dilation (e396LiftScale B.unit w)) =
      P₁.aut S (B.j x a) * P₁.word S l *
        (S.dilation (B.ratio a) * S.dilation (e396LiftScale B.unit w))
    rw [← (P₁.aut_comm S _ _).eq, mul_assoc,← mul_assoc (S.dilation _),
      ← (P₁.word_comm S _ _).eq,mul_assoc,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.scale_coe (w : E396LiftList A J) :
    (↑(e396LiftScale B.unit w):ℚ) =
      (e396LiftPrimeProd B.label (w.map (fun a => a.2.1)):ℚ) /
        e396LiftPrimeProd B.label (w.map Prod.fst) := by
  induction w with
  | nil => simp [e396LiftScale_nil,e396LiftPrimeProd]
  | cons a w ih =>
    rw [e396LiftScale_cons,Units.val_mul,ih]
    simp only [e396LiftPrimeProd,List.map_cons,List.prod_cons,Nat.cast_mul,
      ← div_mul_div_comm,show (↑(B.unit a.2.1 / B.unit a.1):ℚ) = _ from B.ratio_coe a]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.cross_scale_coe (w v : E396LiftList A J) :
    (↑(e396LiftScale B.unit w * (e396LiftScale B.unit v)⁻¹):ℚ) =
      (e396LiftNumerator B.label w v:ℚ) / e396LiftNumerator B.label v w := by
  rw [Units.val_mul,Units.val_inv_eq_inv_val,B.scale_coe,B.scale_coe,inv_div,div_mul_div_comm]
  unfold e396LiftNumerator
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (e396LiftPrimeProd B.label (w.map Prod.fst):ℚ)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.loop_act (x : V) (w v : E396LiftList A J) :
    ∃ l : List κ, l.length = w.length + v.length ∧
      ((B.transport S h).Loop x w v).act =
        (P₁.word S l * S.dilation
          (e396LiftScale B.unit w * (e396LiftScale B.unit v)⁻¹) : MulAut N) := by
  obtain ⟨l,hl,he⟩ := B.path_act S h x w
  obtain ⟨m,hm,hf⟩ := B.path_act S h x v
  refine ⟨l++m.reverse.map P₁.rev,by simp [hl,hm],?_⟩
  change (((B.transport S h).path x w).act : MulAut N) *
    (((B.transport S h).path x v).act : MulAut N)⁻¹ = _
  rw [he,hf,P₁.word_join,P₁.word_back,map_mul,map_inv,mul_inv_rev]
  let r := e396LiftScale B.unit w
  let s := e396LiftScale B.unit v
  have hh : Commute (P₁.word S m)⁻¹ (S.dilation r * (S.dilation s)⁻¹) :=
    ((P₁.word_comm S m r).mul_right (P₁.word_comm S m s).inv_right).inv_left
  rw [mul_assoc,← mul_assoc (S.dilation _),← hh.eq,mul_assoc]
end
end

                
section
open Finset
open scoped Matrix
noncomputable section

variable {ι κ N I : Type} [Group N] [Fintype I] [Fintype ι] {G : E396Nil ι}
    (P : G.RJAlphabet κ) {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.aut_coeff (a : κ) (i : G.RJIndex k) :
    ∃ c : G.RJIndex k → ℚ, ∀ {N : Type} [Group N] (R : G.RJets N) (z : N),
      R.clip z = 1 → R.val k (P.aut R a z) i = ∑ j, c j * R.val k z j := by
  obtain ⟨C,hC,h0,he⟩ := P.rj_aut_poly a
  obtain ⟨c,_,hc⟩ := (i.poly.comp hC).monom G.slotW_pos i.le
  refine ⟨c,?_⟩
  intro N _ R z hz
  apply Rat.cast_injective (α:=ℝ)
  simp only [Rat.cast_sum,Rat.cast_mul,R.val_cast,← he R z hz]
  simpa only [h0,i.valR_zero,add_zero,zero_add] using hc (G.posRead (R.jet z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rj_clear_finite (c : I → ℚ) :
    ∃ (d b : ℕ) (u : I → ℤ), 0 < d ∧ (∀ i, (u i:ℚ) = d*c i) ∧ ∀ i, |u i| ≤ b := by
  let d := ∏ i, (c i).den
  have hd : 0 < d := prod_pos (fun i _ => (c i).den_pos)
  have he (i : I) : ∃ z : ℤ, (z:ℚ) = d*c i := by
    obtain ⟨z,hz⟩ := (e396_clear.rat (c i)).mono
      (show (c i).den ∣ d from dvd_prod_of_mem _ (mem_univ i))
    exact ⟨z,by exact_mod_cast hz⟩
  choose u hu using he
  refine ⟨d,univ.sup (fun i => (u i).natAbs),u,hd,hu,fun i => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast le_sup (f:=fun i => (u i).natAbs) (mem_univ i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJAlphabet.Matrices (k : ℕ) where
  den : ℕ
  bound : ℕ
  pos : 0 < den
  mtx : κ → Matrix (G.RJIndex k) (G.RJIndex k) ℤ
  size : ∀ a i j, |mtx a i j| ≤ bound
  formula : ∀ {N : Type} [Group N] (R : G.RJets N) (a : κ) (z : N), R.clip z = 1 →
    ∀ i, (den:ℚ) * R.val k (P.aut R a z) i = e396LiftDot (mtx a) i (R.val k z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.matrices_exists [Fintype κ] (k : ℕ) :
    Nonempty (P.Matrices k) := by
  choose c hc using fun a (i : G.RJIndex k) => P.aut_coeff a i
  obtain ⟨d,b,u,hd,hu,hb⟩ := e396_rj_clear_finite
    (fun x : κ × G.RJIndex k × G.RJIndex k => c x.1 x.2.1 x.2.2)
  refine ⟨d,b,hd,fun a => Matrix.of (fun i j => u (a,i,j)),fun a i j => hb _,?_⟩
  intro N _ R a z hz i
  rw [hc a i R z hz,mul_sum]
  exact sum_congr rfl fun j _ => by rw [Matrix.of_apply,hu,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.matrices [Fintype κ] (k : ℕ) : P.Matrices k :=
  Classical.choice (P.matrices_exists k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rj_dot_mul (M L : Matrix I I ℤ) (i : I) (q : I → ℚ) :
    e396LiftDot (M*L) i q = e396LiftDot M i (fun j => e396LiftDot L j q) := by
  simp only [e396LiftDot,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rj_dot_scale (M : Matrix I I ℤ) (i : I) (q : I → ℚ) (a : ℚ) :
    e396LiftDot M i (fun j => a*q j) = a * e396LiftDot M i q := by
  rw [e396LiftDot,e396LiftDot,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {P} (L : P.Matrices k) (R : G.RJets N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.Matrices.cost : ℕ :=
  Fintype.card (G.RJIndex k) * L.bound + L.den

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.Matrices.den_le : L.den ≤ L.cost :=
  Nat.le_add_left _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.Matrices.cost_pos : 0 < L.cost :=
  L.pos.trans_le L.den_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.Matrices.word (l : List κ) :
    ∃ U : Matrix (G.RJIndex k) (G.RJIndex k) ℤ,
      (∀ i j, |U i j| ≤ (L.cost:ℤ)^l.length) ∧
      ∀ z, R.clip z = 1 → ∀ i,
        (L.den:ℚ)^l.length * R.val k (P.word R l z) i = e396LiftDot U i (R.val k z) := by
  classical
  induction l with
  | nil =>
    refine ⟨1,fun i j => ?_,fun z _ i => ?_⟩
    · simp [Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [e396LiftDot,Matrix.one_apply,P.word_nil]
  | cons a l ih =>
    obtain ⟨U,hu,hq⟩ := ih
    refine ⟨L.mtx a * U,?_,?_⟩
    · have h₀ : (Fintype.card (G.RJIndex k):ℤ)*L.bound ≤ L.cost := by
        exact_mod_cast (show Fintype.card (G.RJIndex k) * L.bound ≤ L.cost from
          Nat.le_add_right _ _)
      exact e396MonomMul (by positivity) (by exact_mod_cast L.cost_pos) h₀ (L.size a) hu
    intro z hz i
    change (L.den:ℚ)^(l.length+1) * R.val k (P.aut R a (P.word R l z)) i = _
    rw [e396_rj_dot_mul]
    have he : (fun j => e396LiftDot U j (R.val k z)) =
        fun j => (L.den:ℚ)^l.length * R.val k (P.word R l z) j :=
      funext (fun j => (hq z hz j).symm)
    rw [he,e396_rj_dot_scale,pow_succ,mul_assoc,L.formula R a _ ((P.word_base R l z).mp hz)]
end
end

             
section
open Filter Finset Function

section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {V : Type} [NormedAddCommGroup V]

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.scaled_test {a : α → ℝ → ι → ℝ} (ha : G.Smooth U N a)
    (F : C(G.Space,V)) :
    ∃ f : ℝ → ι → ℝ, G.Seq f ∧ ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∀ᶠ X in (U : Filter α),
      ∀ n : ℝ, |n| ≤ R*N X → ∀ x : G.Space,
        ‖F (G.act (a X n) x) - F (G.act (f (n / N X)) x)‖ ≤ ε := by
  obtain ⟨f,hf,he⟩ := ha.limit_test F
  refine ⟨f,hf,?_⟩
  intro R ε hR hε
  filter_upwards [he R ε hε] with X he n hn x
  by_cases h : N X = 0
  · have hn' : n = 0 := by simpa [h] using hn
    simpa [hn',h] using he 0 (by simpa using hR) x
  have hp : (0:ℝ) < N X := by positivity
  have hb : |n / N X| ≤ R := by rw [abs_div,abs_of_pos hp]; exact (div_le_iff₀ hp).mpr hn
  simpa only [mul_div_cancel₀ _ hp.ne'] using he _ hb x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.strong_test [DecidableEq κ]
    (ha : G.Factor H U N g h) (hh : ∀ X, H.Seq (h X)) (hs : H.Strong U N h)
    (F : C(G.Space,V)) :
    ∃ (L : E396Nil κ) (v : α → ℝ → κ → ℝ) (M : ℕ) (ψ : ZMod M → C(ℝ × L.Space, V)),
      L.w = H.w ∧ (∀ X, L.Seq (v X)) ∧ L.Strong U N v ∧ 0 < M ∧
      (∀ b z, ∃ y, ψ b z = F y) ∧
      ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∀ᶠ X in (U : Filter α),
        ∀ n : ℤ, |(n:ℝ)| ≤ R*N X →
          ‖F (G.proj (g X n)) - ψ n ((n:ℝ) / N X, L.proj (v X n))‖ ≤ ε := by
  obtain ⟨L,v,l,M,π,hW,hv,hs',hl,hM,hπ,he⟩ := ha.strong_packet hh hs
  obtain ⟨f,hf,he'⟩ := hl.scaled_test F
  let ψ (b : ZMod M) : C(ℝ × L.Space,V) :=
    ⟨fun p => F (G.act (f p.1) (π b p.2)),
      F.continuous.comp (G.continuous_act.comp
        ((hf.continuous.comp continuous_fst).prodMk ((hπ b).comp continuous_snd)))⟩
  refine ⟨L,v,M,ψ,hW,hv,hs',hM,fun b z => ⟨G.act (f z.1) (π b z.2),rfl⟩,?_⟩
  intro R ε hR hε
  filter_upwards [he,he' R ε hR hε] with X he he' n hn
  rw [he n]
  exact he' _ hn _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.prepare_test [DecidableEq ι] {d : ℕ}
    (hw : ∀ i, G.w i ≤ d) (hg : ∀ X, G.Seq (g X)) (F : C(G.Space,V))
    (U : Ultrafilter α) (N : α → ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (L : E396Nil κ)
      (v : α → ℝ → κ → ℝ) (M : ℕ) (ψ : ZMod M → C(ℝ × L.Space,V)),
      (∀ i, L.w i ≤ d) ∧ (∀ X, L.Seq (v X)) ∧ L.Strong U N v ∧ 0 < M ∧
      (∀ b z, ∃ y, ψ b z = F y) ∧
      ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∀ᶠ X in (U : Filter α),
        ∀ n : ℤ, |(n:ℝ)| ≤ R*N X →
          ‖F (G.proj (g X n)) - ψ n ((n:ℝ) / N X, L.proj (v X n))‖ ≤ ε := by
  obtain ⟨κ,fi,de,H,h,hw',hs,hh,ha⟩ := E396Nil.prepare_strong (U:=U) (N:=N) hw hg
  obtain ⟨L,v,M,ψ,hW,hv,hs',hM,hψ,he⟩ := ha.factor.strong_test hh hs F
  exact ⟨κ,fi,de,L,v,M,ψ,hW.symm ▸ hw',hv,hs',hM,hψ,he⟩

end
end

               
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_T (k : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ range k, η^r * (n.choose r : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_Z (k : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range k, x^r / (r.factorial : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_eq (k : ℕ) (η : ℝ) (n : ℕ) :
    e396_T k η n = ∑ r ∈ range k, (η^r / (r.factorial : ℝ)) * (n.descFactorial r:ℝ) := by
  refine sum_congr rfl ?_
  intro r _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hr : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_succ (k : ℕ) (η : ℝ) (n : ℕ) :
    e396_T (k+1) η (n+1) = e396_T (k+1) η n + η * e396_T k η n := by
  unfold e396_T
  rw [sum_range_succ',sum_range_succ' (fun r => η^r * (n.choose r:ℝ))]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.choose_succ_succ,
    Nat.cast_add,pow_succ',mul_add,sum_add_distrib,mul_assoc,←mul_sum]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_err (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) :
    |θ^n - e396_T k (θ-1) n| ≤ (1-θ)^k * (n.choose k:ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [e396_T]
    | succ k =>
      have he : e396_T (k+1) (θ-1) 0 = 1 := by
        rw [e396_T,sum_range_succ']
        simp [Nat.choose_eq_zero_of_lt]
      simp [he]
  | succ n ih =>
    cases k with
    | zero =>
      simpa only [e396_T,range_zero,sum_empty,sub_zero,abs_of_nonneg (pow_nonneg h0 _),
        Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul] using (show θ^(n+1) ≤ 1 from pow_le_one₀ h0 h1)
    | succ k =>
      have he : θ^(n+1) - e396_T (k+1) (θ-1) (n+1) =
          (θ^n - e396_T (k+1) (θ-1) n) + (θ-1) * (θ^n - e396_T k (θ-1) n) := by
        rw [e396_T_succ,pow_succ]; ring
      rw [he,Nat.choose_succ_succ,Nat.cast_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr h1),neg_sub]
      refine (add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr h1))).trans ?_
      exact le_of_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_lower (k : ℕ) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    1 ≤ e396_T (k+1) η n := by
  have hh := single_le_sum (s:=range (k+1)) (f := fun r => η^r * (n.choose r : ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (Nat.zero_lt_succ k))
  simpa only [e396_T,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Z_lower (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ e396_Z (k+1) x := by
  have hh := single_le_sum (s:=range (k+1)) (f := fun r => x^r / (r.factorial : ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (Nat.zero_lt_succ k))
  simpa only [e396_Z,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Z_limit (x : ℝ) : Tendsto (fun k => e396_Z k x) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Z_tail (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - e396_Z k x ≤ Real.exp (2*x) / 2^k := by
  apply le_of_tendsto ((e396_Z_limit x).sub_const (e396_Z k x))
  filter_upwards [eventually_ge_atTop k] with m hm
  rw [e396_Z,e396_Z,← sum_Ico_eq_sub _ hm,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (b := ∑ r ∈ Ico k m, (2*x)^r / (r.factorial : ℝ)) ?_ ?_
  · refine sum_le_sum ?_
    intro r hr
    rw [mul_pow,mul_comm _ ((2:ℝ)^k),←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hr).1)
        (by positivity)) (by positivity)
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (Real.sum_le_exp_of_nonneg (by positivity) m)
    exact fun r hr => mem_range.mpr (mem_Ico.mp hr).2
end

               
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {ι : Type*}
    {P : ι → ℕ → Finset ℕ} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.trunc (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (η : ℝ) : w.A :=
  ∑ r ∈ range k, (η^r / (r.factorial : ℝ)) • hp.fall hw hB r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.trunc_val (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (η : ℝ) (X : ℕ) (n : ℤ) :
    (hp.trunc hw hB k η).val X n = e396_T k η (e396_pcount Q X n) := by
  rw [e396_T_eq]
  change w.ev X n (hp.trunc hw hB k η) = _
  rw [trunc,map_sum]
  exact sum_congr rfl fun r _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_trunc (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (η : ℝ) :
    w.E (hp.trunc hw hB k η) = e396_Z k (η * w.E (hp.array hw hB)) := by
  rw [trunc,map_sum,e396_Z]
  refine sum_congr rfl ?_
  intro r _
  rw [map_smul,smul_eq_mul,hp.E_fall,mul_pow]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.fall_mem (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i)) (i : ι) (k : ℕ) :
    (hP i).fall hw hB k ∈ hw.primePoly hB hP := by
  let R := hw.primePoly hB hP
  induction k with
  | zero => rw [PrimeBand.fall_zero]; exact R.one_mem
  | succ k ih =>
    have he := (hP i).fall_mul hw hB k
    rw [eq_sub_iff_add_eq.mpr he.symm]
    exact R.sub_mem (R.mul_mem (hw.primePoly_mem hB hP i) ih) (R.smul_mem ih _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.trunc_mem (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i)) (i : ι) (k : ℕ) (η : ℝ) :
    (hP i).trunc hw hB k η ∈ hw.primePoly hB hP :=
  (hw.primePoly hB hP).sum_mem fun _ _ =>
    (hw.primePoly hB hP).smul_mem (hw.fall_mem hB hP i _) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.mean_nonneg (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) : 0 ≤ w.E (hp.array hw hB) :=
  ge_of_tendsto (hp.mass_tendsto hw hB) (Eventually.of_forall fun _ =>
    sum_nonneg fun _ _ => by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.V (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (η : ℝ) : w.A :=
  (e396_Z (k+1) (η * w.E (hp.array hw hB)))⁻¹ • hp.trunc hw hB (k+1) η

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.V_val (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (η : ℝ) (X : ℕ) (n : ℤ) :
    (hp.V hw hB k η).val X n =
      (e396_Z (k+1) (η * w.E (hp.array hw hB)))⁻¹ * e396_T (k+1) η (e396_pcount Q X n) := by
  rw [← hp.trunc_val hw hB]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.V_nonneg (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ hp.V hw hB k η := by
  change (0 : ℕ → ℤ → ℝ) ≤ (hp.V hw hB k η).val
  intro X n
  rw [Pi.zero_apply, Pi.zero_apply,hp.V_val]
  exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (e396_Z_lower k
    (mul_nonneg hη (hp.mean_nonneg hw hB))))) (zero_le_one.trans (e396_T_lower k hη _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_V (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    w.E (hp.V hw hB k η) = 1 := by
  rw [V,map_smul,smul_eq_mul,hp.E_trunc]
  exact inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one
    (e396_Z_lower k (mul_nonneg hη (hp.mean_nonneg hw hB)))).ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.V_mem (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i)) (i : ι) (k : ℕ) (η : ℝ) :
    (hP i).V hw hB k η ∈ hw.primePoly hB hP :=
  (hw.primePoly hB hP).smul_mem (hw.trunc_mem hB hP i _ _) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_primePoly_prod [Fintype ι] (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (x : ι → w.A) (hx : ∀ i, x i ∈ hw.primePoly hB (Q := fun _ : Unit => P i) (fun _ => hP i)) :
    w.E (∏ i, x i) = ∏ i, w.E (x i) := by
  have he := hw.E_primePoly (κ := ι) (ι := fun _ => Unit) (Q := fun i _ => P i)
    hB (fun i _ => hP i) (fun _ => 0) (by
      rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ hne _
      exact hd i j (fun e => hne (by cases e; rfl))) x hx
  have hT : ∀ y : w.A, w.T 0 y = y := by
    intro y
    apply Subtype.ext
    funext X n
    simp only [w.T_apply,add_zero]
  simpa only [hT] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.V_prod [Fintype ι] (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (k : ι → ℕ) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    let ν := ∏ i, (hP i).V hw hB (k i) (η i)
    0 ≤ ν ∧ ν ∈ hw.primePoly hB hP ∧ w.E ν = 1 := by
  refine ⟨?_,(hw.primePoly hB hP).prod_mem (fun i _ => hw.V_mem hB hP i _ _),?_⟩
  · change (0 : ℕ → ℤ → ℝ) ≤ (∏ i, (hP i).V hw hB (k i) (η i)).val
    intro X n
    rw [Pi.zero_apply, Pi.zero_apply,w.eval_prod]
    exact prod_nonneg fun i _ => (show (0 : ℕ → ℤ → ℝ) ≤
      ((hP i).V hw hB (k i) (η i)).val from (hP i).V_nonneg hw hB _ (hη i)) X n
  · rw [hw.E_primePoly_prod hB hP hd _ (fun i =>
      hw.V_mem (P := fun _ : Unit => P i) hB (fun _ => hP i) () _ _)]
    exact prod_eq_one fun i _ => (hP i).E_V hw hB _ (hη i)
end

                
section
open Filter Topology Finset

variable {ι : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_abs_prod (s : Finset ι) (a b e : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (he : ∀ i, |a i - b i| ≤ e i) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (∏ i ∈ s, (1 + e i)) - 1 := by
  classical
  have he0 : ∀ i, 0 ≤ e i := fun i => (abs_nonneg _).trans (he i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    let D := ∏ j ∈ s, (1 + e j)
    have hB : |B| ≤ D := by
      rw [show B = ∏ j ∈ s, b j from rfl,Finset.abs_prod]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
      intro j _
      have h := abs_sub_le (b j) (a j) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at h
      rw [add_comm]
      exact h.trans (add_le_add (he _) (ha _))
    change |a i * A - b i * B| ≤ (1 + e i) * D - 1
    rw [show a i * A - b i * B = a i * (A-B) + (a i-b i)*B by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans ih)
      (mul_le_mul (he i) hB (abs_nonneg _) (he0 i))).trans ?_
    change D - 1 + e i * D ≤ (1+e i)*D-1
    exact le_of_eq (by ring)

variable {w : E396Window} {B : ℕ → ℕ} {P : ι → ℕ → Finset ℕ}
    {Q : ℕ → Finset ℕ} {θ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.label (_hp : w.PrimeBand Q)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : w.A :=
  ⟨fun X n => θ ^ e396_pcount Q X n, w.bdd (f := fun X n => θ ^ e396_pcount Q X n) 1 (fun _ _ => by
    rw [abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_one₀ h0 h1)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.remTerm (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (θ : ℝ) : w.A :=
  ((1-θ)^k / (k.factorial:ℝ)) • hp.fall hw hB k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.label_err (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (X : ℕ) (n : ℤ) :
    |(hp.label h0 h1).val X n - (hp.trunc hw hB k (θ-1)).val X n| ≤
      (hp.remTerm hw hB k θ).val X n := by
  rw [hp.trunc_val]
  let m := e396_pcount Q X n
  change |θ^m - e396_T k (θ-1) m| ≤ ((1-θ)^k / (k.factorial:ℝ)) * (m.descFactorial k:ℝ)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)]
  exact e396_T_err k h0 h1 m

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_remTerm (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (θ : ℝ) :
    w.E (hp.remTerm hw hB k θ) = ((1-θ) * w.E (hp.array hw hB)) ^ k / (k.factorial:ℝ) := by
  rw [remTerm,map_smul,smul_eq_mul,hp.E_fall,mul_pow]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_remTerm_limit (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (θ : ℝ) :
    Tendsto (fun k => w.E (hp.remTerm hw hB k θ)) atTop (𝓝 0) := by
  simp_rw [hp.E_remTerm]
  exact (Real.summable_pow_div_factorial _).tendsto_atTop_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_diff_le (w : E396Window) (a b e : w.A)
    (he : ∀ X n, |a.val X n - b.val X n| ≤ e.val X n) :
    |w.E a - w.E b| ≤ w.E e := by
  rw [← map_sub,abs_le]
  constructor
  · rw [← map_neg]
    exact w.E_mono (show (-e).val ≤ (a-b).val from fun X n => (abs_le.mp (he X n)).1)
  · exact w.E_mono (show (a-b).val ≤ e.val from fun X n => (abs_le.mp (he X n)).2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_label (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    w.E (hp.label h0 h1) = Real.exp ((θ-1)* w.E (hp.array hw hB)) := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (e396_Z_limit _)).abs) (hp.E_remTerm_limit hw hB θ) ?_
  filter_upwards with k
  rw [← hp.E_trunc]
  exact w.E_diff_le _ _ _ (hp.label_err hw hB k h0 h1)
end

               
section
open Filter Topology Finset

variable {ι : Type*} [Fintype ι] {w : E396Window} {B : ℕ → ℕ} {P : ι → ℕ → Finset ℕ}
    {θ : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.label_err_joint (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i)) (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1) (k : ℕ)
    (X : ℕ) (n : ℤ) :
    |(∏ i, (hP i).label (h0 i) (h1 i)).val X n -
      (∏ i, (hP i).trunc hw hB k (θ i-1)).val X n| ≤
      ((∏ i, (1+(hP i).remTerm hw hB k (θ i))) - 1).val X n := by
  rw [w.eval_prod,w.eval_prod]
  change _ ≤ (∏ i, (1+(hP i).remTerm hw hB k (θ i))).val X n - 1
  rw [w.eval_prod]
  refine e396_T_abs_prod _ _ _ (fun i => ((hP i).remTerm hw hB k (θ i)).val X n) ?_
    (fun i => (hP i).label_err hw hB _ (h0 i) (h1 i) X n)
  intro i
  change |θ i ^ e396_pcount (P i) X n| ≤ 1
  rw [abs_of_nonneg (pow_nonneg (h0 _) _)]
  exact pow_le_one₀ (h0 _) (h1 _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.rem_joint_limit (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X)) (θ : ι → ℝ) :
    Tendsto (fun k => w.E ((∏ i, (1+(hP i).remTerm hw hB k (θ i))) - 1)) atTop (𝓝 0) := by
  have hh : ∀ i, Tendsto (fun k => w.E (1 + (hP i).remTerm hw hB k (θ i))) atTop (𝓝 1) := by
    intro i
    simpa only [map_add,w.E_one,add_zero] using
      ((hP i).E_remTerm_limit hw hB (θ i)).const_add 1
  have ht := (tendsto_finsetProd univ (fun i _ => hh i)).sub_const 1
  simp only [prod_const_one,sub_self] at ht
  refine ht.congr (fun k => ?_)
  rw [map_sub,w.E_one]
  congr 1
  symm
  refine hw.E_primePoly_prod hB hP hd _ ?_
  intro i
  let R := hw.primePoly hB (Q := fun _ : Unit => P i) (fun _ => hP i)
  exact R.add_mem R.one_mem (R.smul_mem (hw.fall_mem hB
    (P := fun _ : Unit => P i) (fun _ => hP i) () _) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.label_approx (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1)
    (y : w.A) (hy : ∀ X n, |y.val X n| ≤ 1) :
    Tendsto (fun k => w.E (y * ∏ i, (hP i).trunc hw hB k (θ i-1))) atTop
      (𝓝 (w.E (y * ∏ i, (hP i).label (h0 i) (h1 i)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (hw.rem_joint_limit hB hP hd θ)
  intro k
  rw [Real.norm_eq_abs,abs_sub_comm]
  apply w.E_diff_le
  intro X n
  change |y.val X n * _ - y.val X n * _| ≤ _
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hy X n)).trans (hw.label_err_joint hB hP h0 h1 k X n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.E_label_joint (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1) :
    w.E (∏ i, (hP i).label (h0 i) (h1 i)) =
      ∏ i, Real.exp ((θ i-1)* w.E ((hP i).array hw hB)) := by
  have hh := hw.label_approx hB hP hd h0 h1 1 (by intro X n; simp)
  simp only [one_mul] at hh
  refine tendsto_nhds_unique hh ((tendsto_finsetProd univ
    (fun i _ => e396_Z_limit ((θ i-1)* w.E ((hP i).array hw hB)))).congr (fun k => ?_))
  rw [hw.E_primePoly_prod hB hP hd _ (fun i => hw.trunc_mem hB
    (P := fun _ : Unit => P i) (fun _ => hP i) () _ _)]
  simp_rw [PrimeBand.E_trunc]
end

                 
section
open Filter Topology Finset Function

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_divSum (Q : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ S ∈ Q.powersetCard r, ∏ p ∈ S, (p:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_divZ (Q : Finset ℕ) (k : ℕ) (η : ℝ) : ℝ :=
  ∑ r ∈ range (k+1), η^r * e396_divSum Q r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divZ_lower (Q : Finset ℕ) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    1 ≤ e396_divZ Q k η := by
  have he : e396_divSum Q 0 = 1 := by simp [e396_divSum]
  simpa only [e396_divZ,he,pow_zero,one_mul] using
    single_le_sum (s:=range (k+1)) (f := fun r => η^r * e396_divSum Q r)
      (fun r _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity))
      (mem_range.mpr (Nat.zero_lt_succ k))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_div_choose (P : ℕ → Finset ℕ) (X : ℕ) (n : ℤ) (r : ℕ) :
    ((e396_pcount P X n).choose r : ℝ) =
    ∑ S ∈ (P X).powersetCard r, e396_count_test (fun p : S => (p:ℕ)) (fun _ => 0) n := by
  classical
  let U := (P X).filter (fun p : ℕ => (p:ℤ) ∣ n)
  have he : ((P X).powersetCard r).filter (fun S : Finset ℕ =>
      ∀ p : S, ((p : ℕ) : ℤ) ∣ n) = U.powersetCard r := by
    ext S
    simp only [mem_filter,mem_powersetCard,Subtype.forall]
    constructor
    · rintro ⟨⟨hs,hc⟩,hd⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hs hp,hd p hp⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨hs.trans (filter_subset _ _),hc⟩,fun p hp => (mem_filter.mp (hs hp)).2⟩
  simp only [e396_count_test,add_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,
    card_powersetCard]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_divisors (P : ℕ → Finset ℕ) (X : ℕ) (n : ℤ) (k : ℕ) (η : ℝ)
    (hp : ∀ p ∈ P X, p.Prime) :
    e396_T k η (e396_pcount P X n) =
      ∑ r ∈ range k, ∑ S ∈ (P X).powersetCard r, if (∏ p ∈ S, (p:ℤ)) ∣ n then η^r else 0 := by
  classical
  refine sum_congr rfl ?_
  intro r _
  rw [e396_div_choose,mul_sum]
  refine sum_congr rfl ?_
  intro S hs
  have hs' := (mem_powersetCard.mp hs).1
  have he : (∀ p : S, ((p : ℕ) : ℤ) ∣ n) ↔ (∏ p ∈ S, (p:ℤ)) ∣ n := by
    constructor
    · intro hd
      refine prod_dvd_of_coprime ?_ (fun p hp => hd ⟨p,hp⟩)
      intro i hi j hj hij
      change IsCoprime (i : ℤ) (j : ℤ)
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.coprime_primes (hp _ (hs' hi)) (hp _ (hs' hj))).mpr hij
    · intro hd p
      exact dvd_trans (dvd_prod_of_mem _ p.property) hd
  simp only [e396_count_test,add_zero,he,mul_ite,mul_one,mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divSum_est {X B H : ℕ} (hX : 0 < X) (hXB : X ≤ B) (hB : 1 ≤ lowDigitHarm X B)
    (P : ℕ → Finset ℕ) (r : ℕ) (hp : ∀ p ∈ P X, p.Prime)
    (hH : 0 < H) (hHX : H^(2*r+1) ≤ X) (hs : ∀ p ∈ P X, p^(2*r+1) ≤ X) :
    |lowDigitRAvg X B (fun n => ((e396_pcount P X n).choose r:ℝ)) -
      e396_divSum (P X) r| ≤ 2/(H:ℝ) := by
  let U := insert H (P X)
  have hu : U.Nonempty := ⟨H, mem_insert_self _ _⟩
  let T := U.max' hu
  have ht : H ≤ T := le_max' _ _ (mem_insert_self _ _)
  have hpT : ∀ p ∈ P X, p ≤ T :=
    fun p h => le_max' _ _ (mem_insert_of_mem h)
  have hTX : T^(2*r+1) ≤ X := by
    rcases mem_insert.mp (show T ∈ U from max'_mem _ _) with he|he
    · rwa [he]
    exact hs T he
  have hcard : ((P X).powersetCard r).card ≤ T^r := by
    have hu : P X ⊆ Icc 1 T := fun p h => mem_Icc.mpr ⟨(hp p h).pos, hpT p h⟩
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by simpa using card_le_card hu) r)
  have hh : lowDigitRAvg X B (fun n => ((e396_pcount P X n).choose r:ℝ)) =
      ∑ S ∈ (P X).powersetCard r, lowDigitRAvg X B (fun n =>
        e396_count_test (fun p : S => (p:ℕ)) (fun _ => 0) n) := by
    simp only [lowDigitRAvg, e396_div_choose,mul_sum]
    rw [sum_comm]
  rw [hh,e396_divSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ (P X).powersetCard r, (T:ℝ)^r * (2/X) := by
      refine sum_le_sum ?_
      intro S hS
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
      have hh := e396_count_est hX hXB hB (fun p : S => (p:ℕ)) (fun _ => 0)
        (fun p => hp _ (hsub p.property)) Subtype.val_injective
      have hm : e396_count_mass (fun p : S => (p:ℕ)) = ∏ p ∈ S, (p:ℝ)⁻¹ :=
        prod_coe_sort S (fun p => (p:ℝ)⁻¹)
      rw [hm,prod_coe_sort S (fun p => p)] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have htq : (∏ p ∈ S, p) ≤ T^r := by
        rw [← hc, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p h => hpT _ (hsub h))
      exact_mod_cast htq
    _ ≤ (T:ℝ)^r * ((T:ℝ)^r * (2/X)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 2 / (H:ℝ) := by
      have hh : (T:ℝ)^r * T^r * H ≤ X := by
        rw [← pow_add, ← two_mul]
        exact_mod_cast (Nat.mul_le_mul_left _ ht).trans (by rw [←pow_succ]; exact hTX)
      field_simp
      linarith

variable {w : E396Window} {B : ℕ → ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divSum_limit (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (r : ℕ) :
    Tendsto (fun X => e396_divSum (P X) r) w.base
      (𝓝 (w.E (hp.array hw hB)^r / (r.factorial : ℝ))) := by
  let f := fun X => lowDigitRAvg X (B X) (fun n => ((e396_pcount P X n).choose r:ℝ))
  have hf : Tendsto f w.base (𝓝 (w.E (hp.array hw hB)^r / (r.factorial : ℝ))) := by
    rw [← hp.E_fall hw hB]
    refine ((hw.limit (hp.fall hw hB r)).div_const (r.factorial:ℝ)).congr (fun X => ?_)
    unfold f
    simp only [lowDigitRAvg, sum_div,PrimeBand.fall,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    refine sum_congr rfl ?_
    intro n _
    have hr : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    field_simp
  have he : Tendsto (fun X => f X - e396_divSum (P X) r) w.base (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨H,hH⟩ := exists_nat_gt (2 / ε)
    have hH0 : 0 < H := by exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ 2/ε) hH)
    have herr : 2 / (H:ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ hε).mp hH
    filter_upwards [w.cofinal hB.le,w.cofinal (eventually_gt_atTop 0),
      w.cofinal (hB.eventually (eventually_ge_atTop 1)),
      w.cofinal (eventually_ge_atTop (H^(2*r+1))),hp.small (2*r+1),hp.prime]
      with X hXB hX hBX hHX hs hpr
    rw [Real.dist_eq,sub_zero]
    exact (e396_divSum_est hX hXB hBX P r hpr hH0 hHX hs).trans_lt herr
  simpa only [sub_sub_cancel,sub_zero] using hf.sub he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divZ_limit (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (η : ℝ) :
    Tendsto (fun X => e396_divZ (P X) k η) w.base
      (𝓝 (e396_Z (k+1) (η * w.E (hp.array hw hB)))) := by
  simp only [e396_divZ,e396_Z,mul_pow,mul_div_assoc]
  exact tendsto_finsetSum _ fun r _ => (hp.divSum_limit hw hB r).const_mul _
end

               
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {ι : Type*}
    {P : ι → ℕ → Finset ℕ} {Q : ℕ → Finset ℕ} {η : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.divRecip (_hp : w.PrimeBand Q)
    (k : ℕ) (hη : 0 ≤ η) : w.A :=
  ⟨fun X _ => (e396_divZ (Q X) k η)⁻¹, w.bdd (f := fun X _ => (e396_divZ (Q X) k η)⁻¹)
    1 (fun X _ => by
      have h := e396_divZ_lower (Q X) k hη
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
      exact inv_le_one_of_one_le₀ h)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divRecip_scalar (hp : w.PrimeBand Q)
    (k : ℕ) (hη : 0 ≤ η) : w.Xscalar (hp.divRecip k hη) :=
  fun _ _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_divRecip (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) :
    w.E (hp.divRecip k hη) = (e396_Z (k+1) (η * w.E (hp.array hw hB)))⁻¹ := by
  have hpos := zero_lt_one.trans_le (e396_Z_lower k (mul_nonneg hη (hp.mean_nonneg hw hB)))
  refine tendsto_nhds_unique (w.limit _) (((hp.divZ_limit hw hB k η).inv₀ hpos.ne').congr
    fun X => (w.const_avg _ _).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.divV (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) : w.A :=
  hp.divRecip k hη * hp.trunc hw hB (k+1) η

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divV_val (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) (X : ℕ) (n : ℤ) :
    (hp.divV hw hB k hη).val X n =
      (e396_divZ (Q X) k η)⁻¹ * e396_T (k+1) η (e396_pcount Q X n) := by
  rw [← hp.trunc_val hw hB]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divV_divisors (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) :
    ∀ᶠ X in w.base, ∀ n : ℤ, (hp.divV hw hB k hη).val X n =
      (e396_divZ (Q X) k η)⁻¹ * ∑ r ∈ range (k+1),
        ∑ S ∈ (Q X).powersetCard r, if (∏ p ∈ S, (p:ℤ)) ∣ n then η^r else 0 := by
  filter_upwards [hp.prime] with X hX
  intro n
  rw [hp.divV_val,e396_T_divisors Q X n _ _ hX]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divV_nonneg (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) : 0 ≤ hp.divV hw hB k hη := by
  change (0 : ℕ → ℤ → ℝ) ≤ (hp.divV hw hB k hη).val
  intro X n
  rw [Pi.zero_apply, Pi.zero_apply,hp.divV_val]
  exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (e396_divZ_lower _ k hη)))
    (zero_le_one.trans (e396_T_lower k hη _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_divV_mul (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) (f : w.A) :
    w.E (hp.divV hw hB k hη * f) = w.E (hp.V hw hB k η * f) := by
  rw [divV,mul_assoc,(hp.divRecip_scalar k hη).E_mul,hp.E_divRecip hw hB,
    V,smul_mul_assoc,map_smul,smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_divV (hp : w.PrimeBand Q) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) (hη : 0 ≤ η) :
    w.E (hp.divV hw hB k hη) = 1 := by
  simpa only [mul_one,hp.E_V hw hB k hη] using hp.E_divV_mul hw hB k hη 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.divV_mem (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i)) (i : ι) (k : ℕ) (hη : 0 ≤ η) :
    (hP i).divV hw hB k hη ∈ hw.primePoly hB hP :=
  (hw.primePoly hB hP).mul_mem
    (hw.primePoly_scalar hB hP ((hP i).divRecip_scalar k hη)) (hw.trunc_mem hB hP i _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.divV_prod [Fintype ι] (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (k : ι → ℕ) {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) :
    let ν := ∏ i, (hP i).divV hw hB (k i) (hη i)
    0 ≤ ν ∧ ν ∈ hw.primePoly hB hP ∧ w.E ν = 1 := by
  refine ⟨?_,(hw.primePoly hB hP).prod_mem (fun i _ => hw.divV_mem hB hP i _ _),?_⟩
  · change (0 : ℕ → ℤ → ℝ) ≤ (∏ i, (hP i).divV hw hB (k i) (hη i)).val
    intro X n
    rw [Pi.zero_apply, Pi.zero_apply,w.eval_prod]
    exact prod_nonneg fun i _ => (show (0 : ℕ → ℤ → ℝ) ≤
      ((hP i).divV hw hB (k i) (hη i)).val from (hP i).divV_nonneg hw hB _ (hη i)) X n
  · rw [hw.E_primePoly_prod hB hP hd _ (fun i =>
      hw.divV_mem (P := fun _ : Unit => P i) hB (fun _ => hP i) () _ _)]
    exact prod_eq_one fun i _ => (hP i).E_divV hw hB _ (hη i)
end

              
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divZ_filter (Q : Finset ℕ) (k : ℕ) (η : ℝ) :
    e396_divZ Q k η =
      ∑ S ∈ Q.powerset, if S.card ≤ k then ∏ p ∈ S, η / (p:ℝ) else 0 := by
  simp only [e396_divZ,e396_divSum,powersetCard_eq_filter,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S _
  simp only [mul_ite,mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  simp only [div_eq_mul_inv,prod_mul_distrib,prod_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divZ_upper (Q : Finset ℕ) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    e396_divZ Q k η ≤ ∏ p ∈ Q, (1 + η / (p:ℝ)) := by
  rw [e396_divZ_filter,prod_one_add]
  refine sum_le_sum ?_
  intro S _
  split
  · exact le_rfl
  · exact prod_nonneg fun _ _ => by positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_euler_upper (Q : Finset ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∏ p ∈ Q, (1 + η / (p:ℝ))) ≤ Real.exp (η * ∑ p ∈ Q, (p:ℝ)⁻¹) := by
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro p _
  rw [div_eq_mul_inv,add_comm]
  exact Real.add_one_le_exp _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divZ_tail (Q : Finset ℕ) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (∏ p ∈ Q, (1 + η / (p:ℝ))) - e396_divZ Q k η ≤
      Real.exp (2*η * ∑ p ∈ Q, (p:ℝ)⁻¹) / 2^k := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (e396_euler_upper Q (mul_nonneg (by norm_num) hη))
  rw [e396_divZ_filter,prod_one_add,prod_one_add,←sum_sub_distrib,sum_mul]
  refine sum_le_sum ?_
  intro S _
  by_cases hk : S.card ≤ k
  · rw [ite_eq_left hk,sub_self,zero_mul]
    exact prod_nonneg fun _ _ => by positivity
  rw [ite_eq_right hk,sub_zero]
  have he : (∏ p ∈ S, 2 * η / (p:ℝ)) = 2^S.card * ∏ p ∈ S, η / (p:ℝ) := by
    simp only [mul_div_assoc,prod_mul_distrib,prod_const]
  rw [he,mul_comm _ ((2:ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hk))
    (prod_nonneg fun _ _ => by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tail_exp {x : ℝ} {k : ℕ} (hk : 8*x ≤ k) :
    Real.exp (2*x) / 2^k ≤ Real.exp (-(k:ℝ)/4) := by
  have he : (2:ℝ)^k = Real.exp ((k:ℝ) * Real.log 2) := by
    rw [← Real.log_pow,Real.exp_log (by positivity)]
  rw [he,← Real.exp_sub,Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_divZ_ratio (Q : Finset ℕ) (k : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hk : 8*(η * ∑ p ∈ Q, (p:ℝ)⁻¹) ≤ k) :
    1 - Real.exp (-(k:ℝ)/4) ≤ e396_divZ Q k η / (∏ p ∈ Q, (1 + η / (p:ℝ))) := by
  have hh := e396_divZ_tail Q k hη
  rw [mul_assoc] at hh
  have hu := hh.trans (e396_tail_exp hk)
  have he := (e396_divZ_lower Q k hη).trans (e396_divZ_upper Q k hη)
  rw [le_div_iff₀ (zero_lt_one.trans_le he),sub_mul,one_mul]
  linarith [le_mul_of_one_le_right (Real.exp_pos (-(k:ℝ)/4)).le he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Z_ratio (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hk : 8*x ≤ k) :
    1 - Real.exp (-(k:ℝ)/4) ≤ e396_Z k x / Real.exp x := by
  have hu := (e396_Z_tail k hx).trans (e396_tail_exp hk)
  have he := Real.one_le_exp hx
  rw [le_div_iff₀ (Real.exp_pos x),sub_mul,one_mul]
  linarith [le_mul_of_one_le_right (Real.exp_pos (-(k:ℝ)/4)).le he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divZ_ratio {w : E396Window} {Q : ℕ → Finset ℕ}
    (hp : w.PrimeBand Q) {B : ℕ → ℕ} (hw : w.harmonic B) (hB : lowDigitLong id B)
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η) (hk : 8*(η*w.E (hp.array hw hB)) < k) :
    ∀ᶠ X in w.base, 1 - Real.exp (-(k:ℝ)/4) ≤
      e396_divZ (Q X) k η / (∏ p ∈ Q X, (1 + η / (p:ℝ))) := by
  have ht := ((hp.mass_tendsto hw hB).const_mul η).const_mul 8
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with X hX
  exact e396_divZ_ratio (Q X) _ hη hX.le
end

               
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_labelSpan : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ {f | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ f = fun n => t^n}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_nn (k n : ℕ) : 0 ≤ e396_T k 1 n :=
  sum_nonneg fun _ _ => by positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_mono {k l : ℕ} (h : k ≤ l) (n : ℕ) :
    e396_T k 1 n ≤ e396_T l 1 n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_choose_le_T (k n : ℕ) : (n.choose k:ℝ) ≤ e396_T (k+1) 1 n := by
  simpa only [e396_T,one_pow,one_mul] using
    single_le_sum (s:=range (k+1)) (f := fun r => (n.choose r:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_tiltClose (k : ℕ) : Submodule ℝ (ℕ → ℝ) := {
  carrier := {g | ∀ ε : ℝ, 0 < ε → ∃ f ∈ e396_labelSpan, ∀ n : ℕ,
    |g n - f n| ≤ ε * e396_T k 1 n}
  zero_mem' := by
    intro ε hε
    refine ⟨0,e396_labelSpan.zero_mem,fun n => ?_⟩
    simpa using mul_nonneg hε.le (e396_T_nn k n)
  , add_mem' := by
    intro g h hg hh ε hε
    obtain ⟨a,ha,ha'⟩ := hg (ε/2) (by positivity)
    obtain ⟨b,hb,hb'⟩ := hh (ε/2) (by positivity)
    refine ⟨a+b,e396_labelSpan.add_mem ha hb,fun n => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ha' n) (hb' n)).trans_eq (by ring))
  smul_mem' := by
    intro c g hg ε hε
    have hc : 0 < |c|+1 := by positivity
    obtain ⟨a,ha,ha'⟩ := hg (ε/(|c|+1)) (by positivity)
    refine ⟨c • a,e396_labelSpan.smul_mem c ha,fun n => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sub,abs_mul]
    refine (mul_le_mul (show |c| ≤ |c| + 1 by linarith) (ha' n)
      (abs_nonneg _) hc.le).trans_eq ?_
    field_simp
}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tiltClose_mono {k l : ℕ} (h : k ≤ l) : e396_tiltClose k ≤ e396_tiltClose l := by
  intro g hg ε hε
  obtain ⟨f,hf,hf'⟩ := hg ε hε
  exact ⟨f,hf,fun n => (hf' n).trans (mul_le_mul_of_nonneg_left (e396_T_mono h n) hε.le)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_label_le_close (k : ℕ) : e396_labelSpan ≤ e396_tiltClose k := by
  intro g hg ε hε
  refine ⟨g,hg,fun n => ?_⟩
  simpa using mul_nonneg hε.le (e396_T_nn k n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_close_aux {k m : ℕ}
    (h : ∀ r < k, (fun n : ℕ => (n.choose r:ℝ)) ∈ e396_tiltClose m)
    (η : ℝ) : (fun n => e396_T k η n) ∈ e396_tiltClose m := by
  have he : (fun n => e396_T k η n) =
      ∑ r ∈ range k, (η^r) • (fun n : ℕ => (n.choose r:ℝ)) := by
    funext n
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact (e396_tiltClose m).sum_mem fun r hr => (e396_tiltClose m).smul_mem _ (h r (mem_range.mp hr))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_choose_close (k : ℕ) :
    (fun n : ℕ => (n.choose k:ℝ)) ∈ e396_tiltClose (k+2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ε hε
    let δ := min (ε/2) (1/2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδε : δ ≤ ε/2 := min_le_left _ _
    have hδ1 : δ ≤ 1/2 := min_le_right _ _
    let θ := 1-δ
    have hθ0 : 0 < θ := by unfold θ; linarith
    have hθ1 : θ ≤ 1 := by unfold θ; linarith
    let η := θ-1
    have hη : |η| = δ := by unfold η θ; rw [abs_of_nonpos (by linarith)]; ring
    have hη0 : η ≠ 0 := by intro e; rw [e,abs_zero] at hη; linarith
    let R := e396_tiltClose (k+2)
    have hf : (fun n : ℕ => θ^n) ∈ R :=
      e396_label_le_close _ (Submodule.subset_span
        (show ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (fun n : ℕ => θ^n) = fun n => t^n from
          ⟨θ,hθ0,hθ1,rfl⟩))
    have hg : (fun n => e396_T k η n) ∈ R :=
      e396_T_close_aux (fun r hr => e396_tiltClose_mono (by omega : r+2 ≤ k+2) (ih r hr)) η
    have hu := R.smul_mem (η^k)⁻¹ (R.sub_mem hf hg)
    obtain ⟨f,hf',he⟩ := hu (ε/2) (by positivity)
    refine ⟨f,hf',fun n => ?_⟩
    let b := (η^k)⁻¹ * (θ^n - e396_T k η n)
    have hb : |(n.choose k:ℝ) - b| ≤ ε/2 * e396_T (k+2) 1 n := by
      have ht : θ^n - e396_T (k+1) η n = η^k * (b - (n.choose k:ℝ)) := by
        unfold b
        rw [show e396_T (k+1) η n = e396_T k η n + η^k * (n.choose k:ℝ) from
          sum_range_succ _ _,mul_sub,mul_inv_cancel_left₀ (pow_ne_zero _ hη0)]
        ring
      have hu' := e396_T_err (k+1) hθ0.le hθ1 n
      change |θ^n - e396_T (k+1) η n| ≤ _ at hu'
      rw [ht,abs_mul,abs_pow,hη,show 1-θ=δ by unfold θ; ring,pow_succ,mul_assoc] at hu'
      rw [abs_sub_comm]
      exact ((mul_le_mul_iff_right₀ (pow_pos hδ k)).mp hu').trans
        (mul_le_mul hδε (e396_choose_le_T _ _) (by positivity) (by positivity))
    exact (abs_sub_le _ b _).trans ((add_le_add hb (he n)).trans_eq (by ring))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_close (k : ℕ) (η : ℝ) : (fun n => e396_T k η n) ∈ e396_tiltClose (k+1) :=
  e396_T_close_aux (fun r hr => e396_tiltClose_mono (by omega : r+2 ≤ k+1) (e396_choose_close r)) η
end

                
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_label_decomp {f : ℕ → ℝ} (hf : f ∈ e396_labelSpan) :
    ∃ (κ : Type) (_ : Fintype κ) (c t : κ → ℝ),
      (∀ j, 0 < t j ∧ t j ≤ 1) ∧ (∀ n, f n = ∑ j, c j * (t j)^n) := by
  unfold e396_labelSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t,ht,ht1,rfl⟩ := hf
    exact ⟨Unit,inferInstance,fun _ => 1,fun _ => t,fun _ => ⟨ht,ht1⟩,fun _ => by simp⟩
  | zero =>
    exact ⟨Empty,inferInstance,fun _ => 0,fun _ => 1,by simp,fun _ => by simp⟩
  | add _ _ _ _ hf hg =>
    obtain ⟨κ,_,c,t,ht,hf⟩ := hf
    obtain ⟨σ,_,d,u,hu,hg⟩ := hg
    refine ⟨κ ⊕ σ,inferInstance,Sum.elim c d,Sum.elim t u,?_,?_⟩
    · rintro (j|j)
      · exact ht j
      · exact hu j
    intro n
    simp [Fintype.sum_sum_type,hf,hg]
  | smul a _ _ hf =>
    obtain ⟨κ,_,c,t,ht,hf⟩ := hf
    refine ⟨κ,inferInstance,fun j => a*c j,t,ht,fun n => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,hf,mul_sum,mul_assoc]

variable {ι : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_positive_prod_bound (s : Finset ι) (a b e : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (he : ∀ i, |a i - b i| ≤ e i) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (∏ i ∈ s, (a i + e i)) - ∏ i ∈ s, a i := by
  classical
  have he0 : ∀ i, 0 ≤ e i := fun i => (abs_nonneg _).trans (he i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    let D := ∏ j ∈ s, (a j + e j)
    have hB : |B| ≤ D := by
      rw [show B = ∏ j ∈ s, b j from rfl,Finset.abs_prod]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
      intro j _
      have h := abs_sub_le (b j) (a j) 0
      rw [sub_zero,sub_zero,abs_sub_comm,abs_of_nonneg (ha j)] at h
      rw [add_comm]
      exact h.trans (add_le_add (he _) le_rfl)
    change |a i * A - b i * B| ≤ (a i + e i) * D - a i * A
    rw [show a i * A - b i * B = a i * (A-B) + (a i-b i)*B by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (ha i)]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (ha i))
      (mul_le_mul (he i) hB (abs_nonneg _) (he0 i))).trans ?_
    change a i * (D - A) + e i * D ≤ (a i+e i)*D-a i * A
    exact le_of_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_T_expansion [Fintype ι] (k : ι → ℕ) {η c : ι → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hc : ∀ i, 0 ≤ c i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ℝ) (t : κ → ι → ℝ),
      (∀ j i, 0 < t j i ∧ t j i ≤ 1) ∧ ∀ n : ι → ℕ,
      let V := fun i => c i * e396_T (k i+1) (η i) (n i)
      |(∏ i, V i) - (∑ j, a j * ∏ i, (t j i)^(n i))| ≤
        (∏ i, (V i + ε * e396_T (k i+2) 1 (n i))) - ∏ i, V i := by
  classical
  have hu : ∀ i, ∃ f ∈ e396_labelSpan, ∀ n : ℕ,
      |c i * e396_T (k i+1) (η i) n - f n| ≤ ε * e396_T (k i+2) 1 n := by
    intro i
    exact (e396_tiltClose (k i+2)).smul_mem (c i) (e396_T_close (k i+1) (η i)) ε hε
  choose f hf he using hu
  choose κ inst d t ht hd using fun i => e396_label_decomp (hf i)
  let _ : ∀ i, Fintype (κ i) := inst
  let e := (Fintype.equivFin (∀ i, κ i)).symm
  refine ⟨Fin (Fintype.card (∀ i, κ i)),inferInstance,fun j => ∏ i, d i (e j i),fun j i => t i (e j i),
    fun j i => ht i (e j i),?_⟩
  intro n
  let V := fun i => c i * e396_T (k i+1) (η i) (n i)
  have heq : ∏ i, f i (n i) =
      ∑ j : ∀ i, κ i, (∏ i, d i (j i)) * ∏ i, (t i (j i))^(n i) := by
    simp_rw [hd]
    rw [Fintype.prod_sum]
    simp_rw [prod_mul_distrib]
  have heq₂ := e.sum_comp (fun j => (∏ i, d i (j i)) * ∏ i, (t i (j i))^(n i))
  rw [heq₂,← heq]
  exact e396_positive_prod_bound univ V (fun i => f i (n i)) _
    (fun i => mul_nonneg (hc i) (zero_le_one.trans (e396_T_lower _ (hη i) _)))
      (fun i => he i (n i))
end

                  
section
open Filter Topology Finset

variable {ι : Type*} [Fintype ι] {w : E396Window} {B : ℕ → ℕ} {P : ι → ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.divV_prod_mul (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i)) (k : ι → ℕ) {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i)
    (y : w.A) : w.E ((∏ i, (hP i).divV hw hB (k i) (hη i)) * y) =
      w.E ((∏ i, (hP i).V hw hB (k i) (η i)) * y) := by
  classical
  suffices hh : ∀ s : Finset ι, ∀ z : w.A, w.E ((∏ i ∈ s, (hP i).divV hw hB (k i) (hη i)) * z) =
      w.E ((∏ i ∈ s, (hP i).V hw hB (k i) (η i)) * z) from hh univ y
  intro s
  induction s using Finset.induction_on with
  | empty => intro z; simp
  | @insert i s hi ih =>
    intro z
    rw [prod_insert hi,prod_insert hi,mul_assoc,PrimeBand.E_divV_mul,
      mul_comm ((hP i).V _ _ _ _),mul_assoc,ih]
    congr 1
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.V_label_expansion (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hP : ∀ i, w.PrimeBand (P i))
    (hd : ∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (P i X) (P j X))
    (k : ι → ℕ) {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ℝ) (t : κ → ι → ℝ) (e : w.A),
      (∀ j i, 0 < t j i ∧ t j i ≤ 1) ∧ e ∈ hw.primePoly hB hP ∧ 0 ≤ e ∧ w.E e ≤ ε ∧
      ∀ X n, |(∏ i, (hP i).V hw hB (k i) (η i)).val X n -
      (∑ j, a j * ∏ i, (t j i)^e396_pcount (P i) X n)| ≤ e.val X n := by
  let V := fun i => (hP i).V hw hB (k i) (η i)
  let T := fun i => (hP i).trunc hw hB (k i+2) 1
  let F := fun δ : ℝ => (∏ i, (1+δ*w.E (T i))) - 1
  have hc : ContinuousAt F 0 := by unfold F; fun_prop
  have hf : F 0 = 0 := by simp [F]
  obtain ⟨ρ,hρ,hh⟩ := Metric.continuousAt_iff.mp hc ε hε
  let δ := ρ/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : F δ ≤ ε := by
    have hu := hh (x:=δ) (by rw [Real.dist_eq,sub_zero,abs_of_pos hδ]; unfold δ; linarith)
    rw [hf,Real.dist_eq,sub_zero] at hu
    exact (le_abs_self _).trans hu.le
  let e := (∏ i, (V i + δ • T i)) - ∏ i, V i
  have hem : e ∈ hw.primePoly hB hP := by
    let R := hw.primePoly hB hP
    exact R.sub_mem (R.prod_mem (fun i _ => R.add_mem (hw.V_mem hB hP i _ _)
      (R.smul_mem (hw.trunc_mem hB hP i _ _) _))) (R.prod_mem (fun i _ => hw.V_mem hB hP i _ _))
  have he : w.E e = F δ := by
    rw [show e = (∏ i, (V i + δ • T i)) - ∏ i, V i from rfl,map_sub]
    rw [show w.E (∏ i, V i) = 1 from (hw.V_prod hB hP hd k η hη).2.2]
    rw [hw.E_primePoly_prod hB hP hd (fun i => V i + δ • T i) (by
      intro i
      let R := hw.primePoly hB (Q := fun _ : Unit => P i) (fun _ => hP i)
      exact R.add_mem (hw.V_mem hB (P := fun _ : Unit => P i) (fun _ => hP i) () _ _)
        (R.smul_mem (hw.trunc_mem hB (P := fun _ : Unit => P i) (fun _ => hP i) () _ _) _))]
    unfold F
    congr 1
    refine prod_congr rfl ?_
    intro i _
    rw [map_add,map_smul,smul_eq_mul,show w.E (V i) = 1 from (hP i).E_V hw hB _ (hη i)]
  let c := fun i => (e396_Z (k i+1) (η i * w.E ((hP i).array hw hB)))⁻¹
  have hc0 : ∀ i, 0 ≤ c i := fun i => inv_nonneg.mpr (zero_le_one.trans (e396_Z_lower _
    (mul_nonneg (hη i) ((hP i).mean_nonneg hw hB))))
  obtain ⟨κ,fκ,a,t,ht,hb⟩ := e396_T_expansion k hη hc0 hδ
  have hb' : ∀ X n, |(∏ i, V i).val X n -
      (∑ j, a j * ∏ i, (t j i)^e396_pcount (P i) X n)| ≤ e.val X n := by
    intro X n
    change |(∏ i, V i).val X n - _| ≤ (∏ i, (V i + δ • T i)).val X n - (∏ i, V i).val X n
    rw [w.eval_prod,w.eval_prod]
    have hu : ∀ i, (V i + δ • T i).val X n = (V i).val X n + δ * (T i).val X n := fun i => rfl
    simp_rw [hu,V,T,PrimeBand.V_val,PrimeBand.trunc_val]
    exact hb (fun i => e396_pcount (P i) X n)
  exact ⟨κ,fκ,a,t,e,ht,hem,
    show (0 : ℕ → ℤ → ℝ) ≤ e.val from fun X n => (abs_nonneg _).trans (hb' X n),
    he.trans_le hsmall,hb'⟩
end

                    
section
open Finset

variable {ι β : Type} {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.zero_value (hf : E396WPoly true w d f) :
    ∃ c : ℚ, (c:ℝ) = f 0 := by
  induction hf with
  | const _ ha => exact ha rfl
  | var i => exact ⟨0,Rat.cast_zero⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨c,hc⟩ := h₁
    obtain ⟨e,he⟩ := h₂
    exact ⟨c+e,by rw [Rat.cast_add,hc,he]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨c,hc⟩ := h₁
    obtain ⟨e,he⟩ := h₂
    exact ⟨c*e,by rw [Rat.cast_mul,hc,he]⟩
  | mono _ _ h => exact h

variable [Fintype β]

                                                                  
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.layer_linear (hf : E396WPoly true w d f) (hw : ∀ i, 0 < w i)
    (E : ι → β → ℚ) :
    ∃ b : β → ℚ, ∀ (x y : ι → ℝ) (z : β → ℝ),
      (∀ a, w a < d → x a = y a) →
      (∀ a, w a = d → x a = y a + ∑ l, (E a l:ℝ) * z l) →
      f x = f y + ∑ l, (b l:ℝ) * z l := by
  induction hf with
  | const a _ => exact ⟨fun _ => 0,fun _ _ _ _ _ => by simp⟩
  | var i => exact ⟨E i,fun _ _ _ _ h => h i rfl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨b,hb⟩ := h₁
    obtain ⟨c,hc⟩ := h₂
    refine ⟨fun i => b i + c i,?_⟩
    intro x y z hlt he
    simp only [Rat.cast_add,add_mul,sum_add_distrib,hb x y z hlt he,hc x y z hlt he]
    ring
  | @mul d e f g h₁ h₂ ih₁ ih₂ =>
    by_cases hd : d = 0
    · subst d
      obtain ⟨b,hb⟩ := ih₂
      obtain ⟨a,ha⟩ := h₁.zero_value
      have hh (x : ι → ℝ) : f x = (a:ℝ) :=
        (h₁.agree x 0 fun i hi => ((hw i).not_ge hi).elim).trans ha.symm
      refine ⟨fun l => a*b l,?_⟩
      intro x y z hlt he
      rw [zero_add] at hlt he
      simp only [Rat.cast_mul,mul_assoc,←mul_sum,hh,hb x y z hlt he,mul_add]
    by_cases he' : e = 0
    · subst e
      obtain ⟨b,hb⟩ := ih₁
      obtain ⟨a,ha⟩ := h₂.zero_value
      have hh (x : ι → ℝ) : g x = (a:ℝ) :=
        (h₂.agree x 0 fun i hi => ((hw i).not_ge hi).elim).trans ha.symm
      refine ⟨fun l => a*b l,?_⟩
      intro x y z hlt he
      simp only [Rat.cast_mul,mul_assoc,←mul_sum,hh,hb x y z hlt he]
      ring
    refine ⟨fun _ => 0,?_⟩
    intro x y z hlt he
    simp only [h₁.agree x y (fun i hi => hlt i (by omega)),
      h₂.agree x y (fun i hi => hlt i (by omega)),Rat.cast_zero,zero_mul,sum_const_zero,add_zero]
  | @mono d e f hf h ih =>
    rcases h.eq_or_lt with rfl|hl
    · exact ih
    refine ⟨fun _ => 0,?_⟩
    intro x y z hlt he
    simp only [hf.agree x y (fun i hi => hlt i (hi.trans_lt hl)),
      Rat.cast_zero,zero_mul,sum_const_zero,add_zero]


                      
end

               
section
open Finset

                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_grid_sum {R : ℕ} (hR : 0 < R) (n : ℕ) :
    (∑ r ∈ range R, (n+r)/R) = n := by
  induction n with
  | zero =>
    exact sum_eq_zero fun r hr => Nat.div_eq_of_lt (by simpa using mem_range.mp hr)
  | succ n ih =>
    have he := sum_range_succ' (fun r => (n+r)/R) R
    rw [sum_range_succ,ih,Nat.add_zero,Nat.add_div_right _ hR] at he
    have hh (r : ℕ) : (n+(r+1))/R = (n+1+r)/R := by rw [show n+(r+1) = n+1+r by omega]
    simp only [hh] at he
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_grid_count {R a b : ℕ} (hR : 0 < R) (h : a ≤ b) :
    ((range R).filter fun r => (a+r)/R ≠ (b+r)/R).card + a ≤ b := by
  have hh : (∑ r ∈ range R, ((if (a+r)/R ≠ (b+r)/R then 1 else 0) + (a+r)/R)) ≤
      ∑ r ∈ range R, (b+r)/R := by
    refine sum_le_sum fun r _ => ?_
    have hl : (a+r)/R ≤ (b+r)/R := Nat.div_le_div_right (by omega)
    split <;> omega
  rw [sum_add_distrib,e396_lift_grid_sum hR,e396_lift_grid_sum hR] at hh
  rwa [card_filter]

                                                                     
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_round (R r c n : ℕ) : ℕ :=
  if c = 0 then n else ((R * ((n/c+r)/R + 1) - r) * c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_round_bounds {R : ℕ} (hR : 0 < R) (r c n : ℕ) :
    n ≤ e396_lift_round R r c n ∧ e396_lift_round R r c n ≤ n + R*c := by
  by_cases hc : c = 0
  · simp [e396_lift_round,hc]
  rw [e396_lift_round,ite_eq_right hc]
  have h₁ := Nat.lt_mul_div_succ (n/c+r) hR
  have h₂ := Nat.mul_div_le (n/c+r) R
  rw [Nat.mul_add,Nat.mul_one] at h₁ ⊢
  constructor
  · have hl : n/c+1 ≤ R*((n/c+r)/R)+R-r := by omega
    exact (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hc)).le.trans
      ((Nat.mul_le_mul_left c hl).trans_eq (Nat.mul_comm _ _))
  · have hu : R*((n/c+r)/R)+R-r ≤ n/c+R := by
      rw [Nat.sub_le_iff_le_add,Nat.add_right_comm (n/c) R r]
      exact Nat.add_le_add_right h₂ _
    refine le_trans (Nat.mul_le_mul_right c hu) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self n c) _

                                                                      
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_round_count {R a b c : ℕ} (hR : 0 < R)
    (h₁ : a ≤ b+c) (h₂ : b ≤ a+c) :
    ((range R).filter fun r => e396_lift_round R r c a ≠ e396_lift_round R r c b).card ≤ 1 := by
  by_cases hc : c = 0
  · have : a = b := by omega
    simp [this]
  have hs : ((range R).filter fun r => e396_lift_round R r c a ≠ e396_lift_round R r c b) ⊆
      ((range R).filter fun r => (a/c+r)/R ≠ (b/c+r)/R) := by
    intro r hr
    obtain ⟨hr,hn⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hr,fun he => hn ?_⟩
    simp only [e396_lift_round,hc,ite_false,he]
  refine le_trans (card_le_card hs) ?_
  rcases Nat.le_total a b with hab|hba
  · have hd : b/c ≤ a/c+1 := by
      rw [← Nat.add_div_right _ (Nat.pos_of_ne_zero hc)]
      exact Nat.div_le_div_right h₂
    have h := e396_lift_grid_count hR (Nat.div_le_div_right (c := c) hab)
    omega
  · have hd : a/c ≤ b/c+1 := by
      rw [← Nat.add_div_right _ (Nat.pos_of_ne_zero hc)]
      exact Nat.div_le_div_right h₁
    have h := e396_lift_grid_count hR (Nat.div_le_div_right (c := c) hba)
    simp_rw [ne_comm (a := (b/c + _)/R)] at h
    omega

variable {V E I : Type} {R : ℕ}

                                                                     
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_round_labels (hR : 0 < R) (S : Finset I) (D : Finset E)
    (x y : E → V) (a : V → I → ℕ) (c : I → ℕ)
    (h : ∀ e ∈ D, ∀ i ∈ S, a (x e) i ≤ a (y e) i + c i ∧ a (y e) i ≤ a (x e) i + c i) :
    ∃ (b : V → I → ℕ) (F : Finset E), F ⊆ D ∧
      (∀ v i, a v i ≤ b v i ∧ b v i ≤ a v i + R*c i) ∧
      (∀ e ∈ F, ∀ i ∈ S, b (x e) i = b (y e) i) ∧
      R * (D.card - F.card) ≤ S.card * D.card := by
  classical
  let b (r : ℕ) (v : V) (i : I) := e396_lift_round R r (c i) (a v i)
  let B (r : ℕ) (i : I) := D.filter fun e => b r (x e) i ≠ b r (y e) i
  let K (r : ℕ) := S.biUnion (B r)
  have hc (i : I) (hi : i ∈ S) : (∑ r ∈ range R, (B r i).card) ≤ D.card := by
    simp only [B,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _e ∈ D, 1 := by
        refine sum_le_sum fun e he => ?_
        rw [← card_filter]
        exact e396_lift_round_count hR (h e he i hi).1 (h e he i hi).2
      _ = _ := by simp
  have ht : (∑ r ∈ range R, (K r).card) ≤ S.card * D.card := by
    calc
      _ ≤ ∑ r ∈ range R, ∑ i ∈ S, (B r i).card := sum_le_sum fun r _ => card_biUnion_le
      _ ≤ ∑ _i ∈ S, D.card := by rw [sum_comm]; exact sum_le_sum hc
      _ = _ := by simp
  obtain ⟨r,hr,hmin⟩ := exists_min_image (range R) (fun r => (K r).card)
    ⟨0,mem_range.mpr hR⟩
  have hs : K r ⊆ D := by
    intro e he
    obtain ⟨i,_,he⟩ := mem_biUnion.mp he
    exact (mem_filter.mp he).1
  refine ⟨b r,D \ K r,sdiff_subset,
    fun v i => e396_lift_round_bounds hR r (c i) (a v i),?_,?_⟩
  · intro e he i hi
    by_contra hn
    obtain ⟨hd,hk⟩ := mem_sdiff.mp he
    exact hk (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hd,hn⟩⟩)
  · have he : D.card - (D \ K r).card = (K r).card := by
      rw [card_sdiff_of_subset hs]
      have := card_le_card hs
      omega
    rw [he]
    simpa only [sum_const,card_range,smul_eq_mul] using (sum_le_sum hmin).trans ht

                                                                     
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_round_period (hR : 0 < R) (S : Finset I) (D : Finset E)
    (x y : E → V) (q : V → ℕ) (p : I → ℕ) (a : V → I → ℕ) (c : I → ℕ)
    (hq : ∀ e ∈ D, q (x e) = q (y e))
    (h : ∀ e ∈ D, ∀ i ∈ S, a (x e) i ≤ a (y e) i + c i ∧ a (y e) i ≤ a (x e) i + c i) :
    ∃ (d : V → ℕ) (F : Finset E), F ⊆ D ∧
      (∀ v, (q v * ∏ i ∈ S, p i ^ a v i) ∣ d v ∧
        d v ∣ (q v * ∏ i ∈ S, p i ^ a v i) * (∏ i ∈ S, p i ^ c i)^R) ∧
      (∀ e ∈ F, d (x e) = d (y e)) ∧ R * (D.card - F.card) ≤ S.card * D.card := by
  obtain ⟨b,F,hF,hb,he,hc⟩ := e396_lift_round_labels hR S D x y a c h
  refine ⟨fun v => q v * ∏ i ∈ S, p i ^ b v i,F,hF,?_,?_,hc⟩
  · intro v
    constructor
    · exact mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ fun i _ =>
        pow_dvd_pow _ (hb v i).1)
    rw [mul_assoc,← prod_pow,← prod_mul_distrib]
    apply mul_dvd_mul_left
    refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    rw [← pow_mul,← pow_add]
    exact pow_dvd_pow _ ((hb v i).2.trans_eq (by rw [Nat.mul_comm R]))
  · intro e he'
    dsimp only
    rw [hq e (hF he')]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [he e he' i hi])
end

                  
section
open Finset

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_strip (K n : ℕ) :=
  ∏ p ∈ n.primeFactors \ K.primeFactors, p ^ n.factorization p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_strip_mul (K : ℕ) {n : ℕ} (hn : 0 < n) :
    e396_lift_strip K n * (∏ p ∈ K.primeFactors, p ^ n.factorization p) = n := by
  let S := n.primeFactors ∪ K.primeFactors
  have hs : S \ K.primeFactors = n.primeFactors \ K.primeFactors := by
    ext p
    simp only [S,mem_sdiff,mem_union]
    tauto
  have ht : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ S, p ^ n.factorization p := by
    refine prod_subset subset_union_left fun p _ h => ?_
    have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    rw [he,pow_zero]
  unfold e396_lift_strip
  rw [← hs,prod_sdiff (show K.primeFactors ⊆ S from subset_union_right),← ht]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_factor_step {m n K : ℕ} (hm : 0 < m) (hn : 0 < n) (hK : 0 < K)
    (h : m ∣ n * K) (p : ℕ) :
    m.factorization p ≤ n.factorization p + K.factorization p := by
  have hh := (Nat.factorization_le_iff_dvd hm.ne' (Nat.mul_pos hn hK).ne').mpr h p
  rw [Nat.factorization_mul hn.ne' hK.ne',Finsupp.add_apply] at hh
  exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_strip_eq {m n K : ℕ} (hm : 0 < m) (hn : 0 < n) (hK : 0 < K)
    (h : m ∣ n * K) (h' : n ∣ m * K) :
    e396_lift_strip K m = e396_lift_strip K n := by
  have hs (p : ℕ) (hp : p ∉ K.primeFactors) : m.factorization p = n.factorization p := by
    have hz : K.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    have h₁ := e396_lift_factor_step hm hn hK h p
    have h₂ := e396_lift_factor_step hn hm hK h' p
    omega
  have he : m.primeFactors \ K.primeFactors = n.primeFactors \ K.primeFactors := by
    ext p
    simp only [mem_sdiff]
    by_cases hp : p ∈ K.primeFactors
    · simp [hp]
    · have hmem : p ∈ m.primeFactors ↔ p ∈ n.primeFactors := by
        rw [← Nat.support_factorization m,← Nat.support_factorization n,
          Finsupp.mem_support_iff,Finsupp.mem_support_iff,hs p hp]
      rw [hmem]
  exact prod_congr he fun p hp => by rw [hs p (mem_sdiff.mp hp).2]

                                                                    
                                                                  
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_round_dvd {V E : Type} {R K : ℕ} (hR : 0 < R) (hK : 0 < K)
    (D : Finset E) (x y : E → V) (q : V → ℕ)
    (h : ∀ e ∈ D, 0 < q (x e) ∧ 0 < q (y e) ∧
      q (x e) ∣ q (y e) * K ∧ q (y e) ∣ q (x e) * K) :
    ∃ (d : V → ℕ) (F : Finset E), F ⊆ D ∧
      (∀ v, 0 < q v → q v ∣ d v ∧ d v ∣ q v * K^R) ∧
      (∀ e ∈ F, d (x e) = d (y e)) ∧
      R * (D.card - F.card) ≤ K.primeFactors.card * D.card := by
  have hs (e) (he : e ∈ D) :
      e396_lift_strip K (q (x e)) = e396_lift_strip K (q (y e)) := by
    obtain ⟨hx,hy,h₁,h₂⟩ := h e he
    exact e396_lift_strip_eq hx hy hK h₁ h₂
  have hu (e) (he : e ∈ D) (p) (_ : p ∈ K.primeFactors) :
      (q (x e)).factorization p ≤ (q (y e)).factorization p + K.factorization p ∧
      (q (y e)).factorization p ≤ (q (x e)).factorization p + K.factorization p := by
    obtain ⟨hx,hy,h₁,h₂⟩ := h e he
    exact ⟨e396_lift_factor_step hx hy hK h₁ p,e396_lift_factor_step hy hx hK h₂ p⟩
  obtain ⟨d,F,hF,hd,he,hc⟩ := e396_lift_round_period hR K.primeFactors D x y
    (fun v => e396_lift_strip K (q v)) id (fun v p => (q v).factorization p)
    (fun p => K.factorization p) hs hu
  refine ⟨d,F,hF,?_,he,hc⟩
  intro v hv
  simpa only [id_eq,e396_lift_strip_mul K hv,← Nat.prod_primeFactors_pow_factorization hK.ne']
    using hd v
end

                  
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_round_loss {V L : Type} [Fintype V] [Fintype L]
    {E F : Finset (V × L)} {δ : ℝ} {M k : ℕ} (hM : 0 < M) (hF : F ⊆ E)
    (hl : M * (E.card - F.card) ≤ k * E.card)
    (he : (Fintype.card V:ℝ) * Fintype.card L - E.card ≤ δ * Fintype.card V * Fintype.card L) :
    (Fintype.card V:ℝ) * Fintype.card L - F.card ≤
      (δ + (k:ℝ)/M) * Fintype.card V * Fintype.card L := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    (hl.trans (Nat.mul_le_mul_left k (card_le_univ E)))
  rw [Nat.cast_mul,Nat.cast_sub (card_le_card hF),Nat.cast_mul,Fintype.card_prod,
    Nat.cast_mul] at hh
  have h : (E.card:ℝ) - F.card ≤ ((k:ℝ)/M) * (Fintype.card V * (Fintype.card L:ℝ)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hh
  linarith only [he,h]

variable {A J V C Y I : Type} [Fintype A] [Fintype J] [Fintype V]
  {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}
  {Z T D r M : ℕ} {H : R.Terminal Y D r} {σ η δ : ℝ}
  {U : Finset V} {d : V → Y} {π : A → ℕ} {q : V → ℕ}

                                                                     
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.round_periods (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hq : ∀ x ∈ U, 0 < q x ∧ (Nat.log 2 (q x):ℝ) ≤ η * Fintype.card A)
    (hM : 0 < M) (S : Finset I) (p : I → ℕ) (u : V → I → ℕ) (c : I → ℕ)
    (hp : ∀ i ∈ S, 0 < p i) (hs : ∀ a i, i ∈ S → Nat.Coprime (π a) (p i))
    (hstep : ∀ x a, (x,a) ∈ G.periodEdges (H.satisfies d) π q U →
      q x = q (G.step x a) ∧ ∀ i ∈ S,
        u x i ≤ u (G.step x a) i + c i ∧ u (G.step x a) i ≤ u x i + c i) :
    ∃ (B : V → ℕ) (F : Finset (V × E396LiftLabel A J)),
      F ⊆ G.periodEdges (H.satisfies d) π q U ∧
      (∀ x ∈ U, 0 < B x ∧ (q x * ∏ i ∈ S, p i ^ u x i) ∣ B x ∧
        B x ≤ (q x * ∏ i ∈ S, p i ^ u x i) * (∏ i ∈ S, p i ^ c i)^M) ∧
      (∀ x a, (x,a) ∈ F → B x = B (G.step x a) ∧
        Nat.Coprime (π a.1 * π a.2.1) (B x)) ∧
      (Fintype.card V:ℝ) * Fintype.card (E396LiftLabel A J) - F.card ≤
        (δ + (S.card:ℝ)/M) * Fintype.card V * Fintype.card (E396LiftLabel A J) := by
  let E := G.periodEdges (H.satisfies d) π q U
  obtain ⟨B,F,hF,hB,he,hl⟩ := e396_lift_round_period hM S E Prod.fst
    (fun z => G.step z.1 z.2) q p u c (fun e h => (hstep e.1 e.2 h).1)
      (fun e h => (hstep e.1 e.2 h).2)
  refine ⟨B,F,hF,?_,?_,e396_lift_round_loss hM hF hl (h.period_edges hr hπ hi hq)⟩
  · intro x hx
    have hu (f : I → ℕ) : 0 < ∏ i ∈ S, p i ^ f i :=
      prod_pos fun i hi' => pow_pos (hp i hi') _
    have ht := Nat.mul_pos (Nat.mul_pos (hq x hx).1 (hu (u x))) (pow_pos (hu c) M)
    have hpos : 0 < B x := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ht.ne' (hB x).2)
    exact ⟨hpos,(hB x).1,Nat.le_of_dvd ht (hB x).2⟩
  · intro x a ha
    obtain ⟨_,_,_,_,h₁,h₂⟩ := (G.mem_periodEdges _ _ _).mp (hF ha)
    rw [← (hstep x a (hF ha)).1] at h₂
    have hc (z : A) (hz : ¬π z ∣ q x) : Nat.Coprime (π z) (B x) := by
      have hh (f : I → ℕ) : Nat.Coprime (π z) (∏ i ∈ S, p i ^ f i) :=
        Nat.coprime_prod_right_iff.mpr fun i hi' => (hs z i hi').pow_right _
      exact Nat.Coprime.of_dvd_right (hB x).2
        ((((hπ z).coprime_iff_not_dvd.mpr hz).mul_right (hh (u x))).mul_right
          ((hh c).pow_right M))
    exact ⟨he _ ha,(hc a.1 h₁).mul_left (hc a.2.1 h₂)⟩
end

                        
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_remove_label {x y K p : ℕ} (hp : p.Prime) (hx : ¬p ∣ x)
    (h : ∃ n : ℕ, x ∣ y*K*p^n) : x ∣ y*K := by
  obtain ⟨n,hn⟩ := h
  exact ((hp.coprime_iff_not_dvd.mpr hx).symm.pow_right n).dvd_of_dvd_mul_right hn

variable {A J V C Y : Type} [Fintype A] [Fintype J] [Fintype V]
  {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}
  {Z T D r M K : ℕ} {H : R.Terminal Y D r} {σ η δ : ℝ}
  {U : Finset V} {d : V → Y} {π : A → ℕ} {q : V → ℕ}

                                                                   
                                                                 
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.period_transfer (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hq : ∀ x ∈ U, 0 < q x ∧ (Nat.log 2 (q x):ℝ) ≤ η * Fintype.card A)
    (hM : 0 < M) (hK : 0 < K) (hs : ∀ a, Nat.Coprime (π a) K)
    (hstep : ∀ x a, (x,a) ∈ G.periodEdges (H.satisfies d) π q U →
      q x ∣ q (G.step x a) * K ∧ q (G.step x a) ∣ q x * K) :
    ∃ (B : V → ℕ) (F : Finset (V × E396LiftLabel A J)),
      F ⊆ G.periodEdges (H.satisfies d) π q U ∧
      (∀ x ∈ U, 0 < B x ∧ q x ∣ B x ∧ B x ∣ q x * K^M ∧ B x ≤ q x * K^M) ∧
      (∀ x a, (x,a) ∈ F → B x = B (G.step x a) ∧
        Nat.Coprime (π a.1 * π a.2.1) (B x)) ∧
      (Fintype.card V:ℝ) * Fintype.card (E396LiftLabel A J) - F.card ≤
        (δ + (K.primeFactors.card:ℝ)/M) * Fintype.card V * Fintype.card (E396LiftLabel A J) := by
  let E := G.periodEdges (H.satisfies d) π q U
  have hedge (e : V × E396LiftLabel A J) (he : e ∈ E) :
      0 < q e.1 ∧ 0 < q (G.step e.1 e.2) ∧ q e.1 ∣ q (G.step e.1 e.2) * K ∧
        q (G.step e.1 e.2) ∣ q e.1 * K := by
    obtain ⟨hx,_,hy,_⟩ := (G.mem_periodEdges _ _ _).mp he
    exact ⟨(hq _ hx).1,(hq _ hy).1,hstep _ _ he⟩
  obtain ⟨B,F,hF,hB,he,hl⟩ := e396_lift_round_dvd hM hK E Prod.fst
    (fun z => G.step z.1 z.2) q hedge
  refine ⟨B,F,hF,?_,?_,e396_lift_round_loss hM hF hl (h.period_edges hr hπ hi hq)⟩
  · intro x hx
    have hu := Nat.mul_pos (hq x hx).1 (pow_pos hK M)
    obtain ⟨hd,hb⟩ := hB x (hq x hx).1
    exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hu.ne' hb),hd,hb,Nat.le_of_dvd hu hb⟩
  · intro x a ha
    obtain ⟨hx,_,hy,_,h₁,h₂⟩ := (G.mem_periodEdges _ _ _).mp (hF ha)
    have hc (z : A) (v : V) (hv : v ∈ U) (hz : ¬π z ∣ q v) : Nat.Coprime (π z) (B v) :=
      Nat.Coprime.of_dvd_right (hB v (hq v hv).1).2
        (((hπ z).coprime_iff_not_dvd.mpr hz).mul_right ((hs z).pow_right M))
    have he' : B x = B (G.step x a) := he _ ha
    refine ⟨he',(hc _ _ hx h₁).mul_left ?_⟩
    rw [he']
    exact hc _ _ hy h₂
end

                  
section
open Finset

variable {V A J : Type} (G : E396LiftGraph V (E396LiftLabel A J))

                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.twoWay (P : V → E396LiftLabel A J → Prop)
    (x : V) (a : E396LiftLabel A J) : Prop :=
  P x a ∨ P (G.step x a) (G.rev a)

                                                                      
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.transfers (U : Finset V) (P : V → E396LiftLabel A J → Prop)
    (π : A → ℕ) (q : V → ℕ) (K : ℕ) : Prop :=
  ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a → ¬π a.1 ∣ q x →
    q x ∣ q (G.step x a) * K

variable {G} {U : Finset V} {P : V → E396LiftLabel A J → Prop}
  {π : A → ℕ} {q w : V → ℕ} {K L : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.const (n K : ℕ) :
    G.transfers U P π (fun _ => n) K :=
  fun _ _ _ _ _ _ _ => dvd_mul_right n K

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.enlarge (h : G.transfers U P π q K) (hK : K ∣ L) :
    G.transfers U P π q L :=
  fun x hx a ha hy hp hc => (h x hx a ha hy hp hc).trans (mul_dvd_mul_left _ hK)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.mul (h : G.transfers U P π q K)
    (h' : G.transfers U P π w L) :
    G.transfers U P π (fun x => q x * w x) (K * L) := by
  intro x hx a ha hy hp hc
  have h₁ := h x hx a ha hy hp fun h => hc (dvd_mul_of_dvd_left h _)
  have h₂ := h' x hx a ha hy hp fun h => hc (dvd_mul_of_dvd_right h _)
  rw [mul_mul_mul_comm]
  exact mul_dvd_mul h₁ h₂

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.lcm (h : G.transfers U P π q K)
    (h' : G.transfers U P π w L) :
    G.transfers U P π (fun x => Nat.lcm (q x) (w x)) (Nat.lcm K L) := by
  intro x hx a ha hy hp hc
  have h₁ := h x hx a ha hy hp fun h => hc (h.trans (Nat.dvd_lcm_left _ _))
  have h₂ := h' x hx a ha hy hp fun h => hc (h.trans (Nat.dvd_lcm_right _ _))
  exact Nat.lcm_dvd
    (h₁.trans (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)))
    (h₂.trans (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.pow (h : G.transfers U P π q K) (j : ℕ) :
    G.transfers U P π (fun x => q x ^ j) (K ^ j) := by
  cases j with
  | zero => simp only [pow_zero]; exact E396LiftGraph.transfers.const 1 1
  | succ j =>
    intro x hx a ha hy hp hc
    have hh := h x hx a ha hy hp fun h => hc (h.trans (dvd_pow_self _ (Nat.succ_ne_zero j)))
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd hh _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.edge_pair [Fintype A] [Fintype J]
    (h : G.transfers U (G.twoWay P) π q K)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    {x : V} {a : E396LiftLabel A J} (he : (x,a) ∈ G.periodEdges P π q U) :
    q x ∣ q (G.step x a) * K ∧ q (G.step x a) ∣ q x * K := by
  obtain ⟨hx,hok,hy,hp,h₁,h₂⟩ := (G.mem_periodEdges _ _ _).mp he
  obtain ⟨hrev,hback⟩ := G.back x a hok
  have hh : G.twoWay P (G.step x a) (G.rev a) := Or.inr (by rw [hback,G.invol a]; exact hp)
  have h' := h _ hy _ hrev (by rw [hback]; exact hx) hh (by rw [hr]; exact h₂)
  rw [hback] at h'
  exact ⟨h _ hx _ hok hy (Or.inl hp) h₁,h'⟩
end

                       
section
open Finset Matrix

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_clear_of_den {M : ℕ} {u : ℚ} (h : u.den ∣ M) : e396Clear M u :=
  (show e396Clear u.den u from ⟨u.num,(Rat.den_mul_eq_num u).symm⟩).of_dvd h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_clear_den {M : ℕ} {u : ℚ} (h : e396Clear M u) : u.den ∣ M := by
  obtain ⟨z,hz⟩ := h
  have he : ((M:ℤ):ℚ) * u = z := by simpa only [Int.cast_natCast] using hz.symm
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (e396_lift_den_mul he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_cancel_source {M A j : ℕ} {u : ℚ}
    (hc : Nat.Coprime u.den A) (h : e396Clear M ((A:ℚ)^j * u)) : u.den ∣ M := by
  obtain ⟨z,hz⟩ := h
  have he : e396Clear (M*A^j) u :=
    ⟨z,by rw [hz,Nat.cast_mul,Nat.cast_pow,mul_assoc]⟩
  exact (hc.pow_right j).dvd_of_dvd_mul_right (e396_lift_clear_den he)

variable {ι : Type} [Fintype ι]

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftNext (j m : ℕ) (θ : ι → ℚ) : ℕ := Nat.lcm (m^j) (e396LiftDen θ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftNext_pos (j : ℕ) {m : ℕ} (hm : 0 < m) (θ : ι → ℚ) :
    0 < e396LiftNext j m θ :=
  Nat.lcm_pos (pow_pos hm _) (e396LiftDen_pos _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftNext_dvd {j : ℕ} (hj : 0 < j) (m : ℕ) (θ : ι → ℚ) :
    m ∣ e396LiftNext j m θ :=
  (dvd_pow_self _ hj.ne').trans (Nat.dvd_lcm_left _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftNext_den (j m : ℕ) (θ : ι → ℚ) :
    e396LiftDen θ ∣ e396LiftNext j m θ :=
  Nat.dvd_lcm_right _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftNext_power {j m k X : ℕ} {θ : ι → ℚ} (hm : 0 < m)
    (hu : m^(j*(k*2)) ≤ X) (hv : (e396LiftDen θ)^(k*2) ≤ X) :
    (e396LiftNext j m θ)^k ≤ X := by
  refine (Nat.pow_le_pow_left (Nat.lcm_le_mul (pow_pos hm j) (e396LiftDen_pos θ)) k).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_pow,← pow_mul,sq X]
  exact Nat.mul_le_mul hu hv

variable {V A J C : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {q : V → ℕ} {θ : V → ι → ℚ} {K L j : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Layer.clear_vec (B : G.Layer U P π θ C j L)
    (k : C) (y : V) (i : ι) :
    e396Clear (L * e396LiftDen (θ y)) ((B.mat k *ᵥ θ y) i) :=
  e396Clear.sum univ (fun l => B.mat k i l * θ y l)
    fun l _ => (B.clear k i l).mul (e396_lift_clear_of_den (e396LiftDen_dvd _ l))

                                                                     
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.transfers.layer (h : G.transfers U P π q K)
    (B : G.Layer U P π θ C j L) (hj : 0 < j) (hπ : ∀ a, (π a).Prime)
    (hv : ∀ x ∈ U, B.valid x (q x)) :
    G.transfers U P π (fun x => e396LiftNext j (q x) (θ x)) ((K*L)^j) := by
  intro x hx a ha hy hp hc
  let y := G.step x a
  let N := e396LiftNext j (q y) (θ y) * (K*L)^j
  have hq : q x ∣ q y * K :=
    h x hx a ha hy hp fun h => hc (h.trans (e396LiftNext_dvd hj _ _))
  have hd : (q x * L)^j ∣ N := by
    refine (pow_dvd_pow_of_dvd (mul_dvd_mul hq (dvd_refl L)) j).trans ?_
    rw [mul_assoc,mul_pow]
    exact mul_dvd_mul (Nat.dvd_lcm_left _ _) (dvd_refl _)
  have he : L * e396LiftDen (θ y) ∣ N := by
    rw [mul_comm]
    exact mul_dvd_mul (e396LiftNext_den _ _ _)
      ((dvd_mul_left _ _).trans (dvd_pow_self _ hj.ne'))
  refine Nat.lcm_dvd ((pow_dvd_pow_of_dvd (dvd_mul_right _ L) j).trans hd) ?_
  refine lcm_dvd fun i _ => ?_
  have hi : (θ x i).den ∣ e396LiftNext j (q x) (θ x) :=
    (e396LiftDen_dvd _ i).trans (e396LiftNext_den _ _ _)
  have hi' : Nat.Coprime (θ x i).den (π a.1) :=
    ((hπ _).coprime_iff_not_dvd.mpr fun h => hc (h.trans hi)).symm
  have h₁ := (B.diff x hx a ha hy hp _ (hv x hx) i).of_dvd hd
  have h₂ := ((B.clear_vec (B.tag x a) y i).of_dvd he).nat_mul (π a.2.1 ^ j)
  rw [Nat.cast_pow] at h₂
  have hh := h₁.add h₂
  rw [sub_add_cancel] at hh
  exact e396_lift_cancel_source hi' hh
end

                  
section
open Filter Finset Topology

variable {A J V C Y : Type} [Fintype A] [Fintype J] [Fintype V]
  {G : E396LiftGraph V (E396LiftLabel A J)} {R : E396LiftLaw G C}
  {Z T D r M K X k : ℕ} {H : R.Terminal Y D r} {σ η δ ε : ℝ}
  {U : Finset V} {d : V → Y} {π : A → ℕ} {q : V → ℕ}

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.periodic (G : E396LiftGraph V (E396LiftLabel A J)) (U : Finset V)
    (P : V → E396LiftLabel A J → Prop) (π : A → ℕ) (q : V → ℕ)
    (X k : ℕ) (δ : ℝ) : Prop :=
  ∃ (B : V → ℕ) (F : Finset (V × E396LiftLabel A J)),
    F ⊆ G.periodEdges P π q U ∧
    (∀ x ∈ U, 0 < B x ∧ q x ∣ B x ∧ (B x)^k ≤ X) ∧
    (∀ x a, (x,a) ∈ F → B x = B (G.step x a) ∧
      Nat.Coprime (π a.1 * π a.2.1) (B x)) ∧
    (Fintype.card V:ℝ) * Fintype.card (E396LiftLabel A J) - F.card ≤
      δ * Fintype.card V * Fintype.card (E396LiftLabel A J)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_period_power {a b : ℕ} (h : a ≤ b*K^M)
    (hb : b^(k*2) ≤ X) (hK : K^(M*(k*2)) ≤ X) : a^k ≤ X := by
  refine (Nat.pow_le_pow_left h k).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_pow,← pow_mul,sq X]
  exact Nat.mul_le_mul hb hK

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.periods (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hk : 0 < k) (hη : (Nat.log 2 X:ℝ) ≤ η * Fintype.card A)
    (hq : ∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X)
    (hM : 0 < M) (hK : 0 < K) (hs : ∀ a, Nat.Coprime (π a) K)
    (hm : K^(M*(k*2)) ≤ X) (hε : (K.primeFactors.card:ℝ) ≤ ε * M)
    (ht : G.transfers U (G.twoWay (H.satisfies d)) π q K) :
    G.periodic U (H.satisfies d) π q X k (δ+ε) := by
  have hh (x : V) (hx : x ∈ U) :
      0 < q x ∧ (Nat.log 2 (q x):ℝ) ≤ η * Fintype.card A := by
    obtain ⟨hp,hb⟩ := hq x hx
    have hu : q x ≤ X := (Nat.le_self_pow (by positivity : k*2 ≠ 0) _).trans hb
    exact ⟨hp,(Nat.cast_le.mpr (Nat.log_mono_right hu)).trans hη⟩
  obtain ⟨B,F,hF,hB,he,hl⟩ := h.period_transfer hr hπ hi hh hM hK hs
    (fun _ _ ha => ht.edge_pair hr ha)
  refine ⟨B,F,hF,?_,he,hl.trans ?_⟩
  · intro x hx
    obtain ⟨hp,hd,_,hu⟩ := hB x hx
    exact ⟨hp,hd,e396_lift_period_power hu (hq x hx).2 hm⟩
  · have hs' := (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr hε
    gcongr


variable {w : E396Window} {F : w.A} {L P : ℕ → ℕ} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_period_data (hQ : w.StableBand F L P Q)
    (K k : ℕ) (hK : 0 < K) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X in w.base, (∀ a : Q X, a.val.Prime) ∧ (∀ a : Q X, Nat.Coprime a.val K) ∧
      (Nat.log 2 X:ℝ) ≤ η * Fintype.card (Q X) ∧
      ∃ M : ℕ, 0 < M ∧ K^(M*(k*2)) ≤ X ∧ (K.primeFactors.card:ℝ) ≤ ε * M := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((K.primeFactors.card:ℝ) / ε)
  have hp : 0 < M := by
    exact_mod_cast (show (0:ℝ) < M from lt_of_le_of_lt (by positivity) hM)
  have hh : (K.primeFactors.card:ℝ) ≤ ε * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hM.le
  have ht : Tendsto (fun X => (Nat.log 2 X : ℝ)) w.base atTop :=
    (tendsto_natCast_atTop_atTop.comp e396_tendsto_log).mono_left w.cofinal
  filter_upwards [hQ.lift_growth 2,ht.eventually_ge_atTop (1/η),
    w.cofinal (e396_tendsto_log.eventually_gt_atTop K),
    w.cofinal (eventually_ge_atTop (K^(M*(k*2))))] with X hg hZ hX hM'
  obtain ⟨_,_,hP,hA,_,_,_,ha⟩ := hg
  have hηX : (Nat.log 2 X:ℝ) ≤ η * Fintype.card (Q X) := by
    have hu := (div_le_iff₀ hη).mp hZ
    rw [Fintype.card_coe]
    calc
      _ = 1 * (Nat.log 2 X:ℝ) := (one_mul _).symm
      _ ≤ ((Nat.log 2 X:ℝ)*η)*(Nat.log 2 X:ℝ) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = η * (((Nat.log 2 X)^2:ℕ):ℝ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hA) hη.le
  have hπ (a : Q X) : a.val.Prime := (ha a.val a.property).1
  have hs (a : Q X) : Nat.Coprime a.val K := by
    apply (hπ a).coprime_iff_not_dvd.mpr
    intro hd
    have hu : Nat.log 2 X ≤ a.val := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (hP.trans (ha _ a.property).2.1)
    exact hX.not_ge (hu.trans (Nat.le_of_dvd hK hd))
  exact ⟨hπ,hs,hηX,M,hp,hM',hh⟩

                                                                     
                                                                    
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_period (hQ : w.StableBand F L P Q)
    (K k : ℕ) (hK : 0 < K) (hk : 0 < k) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ (V J C Y : Type) [Fintype V] [Fintype J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (D r : ℕ) (H : R₀.Terminal Y D r)
      (Z T : ℕ) (σ δ : ℝ) (U : Finset V) (d : V → Y) (q : V → ℕ),
      H.Fit Z T σ η δ U d →
      (∀ a, (G.rev a).1 = a.2.1) →
      (∀ x ∈ U, 0 < q x ∧ (q x)^(k*2) ≤ X) →
      G.transfers U (G.twoWay (H.satisfies d)) Subtype.val q K →
      G.periodic U (H.satisfies d) Subtype.val q X k (δ+ε) := by
  filter_upwards [hQ.lift_period_data K k hK hη hε] with X h
  obtain ⟨hπ,hs,hηX,M,hp,hM',hh⟩ := h
  intro V J C Y _ _ G R₀ D r H Z T σ δ U d q hf hr hq htrans
  exact hf.periods hr hπ Subtype.val_injective hk hηX hq hp hK hs hM' hh htrans
end

                     
section
open Finset Filter Topology

variable {ν : Type} [Fintype ν] {n : ℕ} {μ ι τ K : Fin n → Type}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ι i)] [∀ i, Fintype (K i)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_prefix_exp (j : Fin n → ℕ) (s : ℕ) :=
  (1 + ∑ i, j i)^s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prefix_pos (j : Fin n → ℕ) (s : ℕ) :
    0 < e396_lift_prefix_exp j s := by unfold e396_lift_prefix_exp; positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prefix_next (j : Fin n → ℕ) {s : ℕ} (i : Fin n) :
    e396_lift_prefix_exp j s * j i ≤ e396_lift_prefix_exp j (s+1) := by
  rw [e396_lift_prefix_exp,e396_lift_prefix_exp,pow_succ]
  exact Nat.mul_le_mul_left _ ((single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (Nat.le_add_left _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prefix (j : Fin n → ℕ) (hj : ∀ i, 0 < j i)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (B : ∀ i, E396LiftOps (μ i) (ι i) (τ i) (K i) (j i))
    (s : ℕ) (hs : s ≤ n) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (V A J : Type) (G : E396LiftGraph V (E396LiftLabel A J))
      (U : Finset V) (P : V → E396LiftLabel A J → Prop) (π : A → ℕ)
      (θ : V → ν → ℚ), (∀ a, (π a).Prime) →
      (∀ i, Nonempty ((B i).Steps G U P π (fun x => θ x ∘ f i) (fun x => θ x ∘ e i))) →
      ∃ q : V → ℕ, G.transfers U P π q c ∧
        ∀ x, q x ∣ (e396LiftDen (θ x))^(e396_lift_prefix_exp j s) ∧
          ∀ i : Fin n, i.val < s → e396LiftDen (θ x ∘ f i) ∣ q x := by
  induction s with
  | zero =>
    exact ⟨1,by decide,fun V A J G U P π θ _ _ =>
      ⟨fun _ => 1,E396LiftGraph.transfers.const 1 1,fun x =>
        ⟨one_dvd _,fun i h => by omega⟩⟩⟩
  | succ s ih =>
    let i : Fin n := ⟨s,hs⟩
    obtain ⟨L,hL,hc⟩ := (B i).exists_clear
    obtain ⟨c,hc',h⟩ := ih (by omega)
    refine ⟨(c*L)^(j i),by positivity,?_⟩
    intro V A J G U P π θ hπ hb
    obtain ⟨q,hq,hq'⟩ := h V A J G U P π θ hπ hb
    obtain ⟨t⟩ := hb i
    refine ⟨fun x => e396LiftNext (j i) (q x) (θ x ∘ f i),?_,?_⟩
    · apply hq.layer (t.layer hc (hj i)) (hj i) hπ
      intro x _ a
      obtain ⟨l,hl,b,he⟩ := hlower i a
      have hd : (θ x (e i a)).den ∣ q x := by
        rw [he]
        exact (e396LiftDen_dvd (θ x ∘ f l) b).trans ((hq' x).2 l hl)
      exact e396_lift_clear_of_den (hd.trans (dvd_pow_self _ ((B i).positive a).ne'))
    intro x
    refine ⟨Nat.lcm_dvd ?_ ?_,?_⟩
    · refine (pow_dvd_pow_of_dvd (hq' x).1 (j i)).trans ?_
      rw [←pow_mul]
      exact pow_dvd_pow _ (e396_lift_prefix_next j i)
    · exact (e396LiftDen_project _ _).trans (dvd_pow_self _ (e396_lift_prefix_pos j _).ne')
    intro l hl
    by_cases h : l = i
    · subst l
      exact e396LiftNext_den _ _ _
    have hl' : l.val < s := by
      have hi : i.val = s := rfl
      omega
    exact ((hq' x).2 l hl').trans (e396LiftNext_dvd (hj i) _ _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_prefix_den (j : Fin n → ℕ) (hj : ∀ i, 0 < j i)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hcover : ∀ a, ∃ i, ∃ b, a = f i b)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (B : ∀ i, E396LiftOps (μ i) (ι i) (τ i) (K i) (j i)) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (V A J : Type) (G : E396LiftGraph V (E396LiftLabel A J))
      (U : Finset V) (P : V → E396LiftLabel A J → Prop) (π : A → ℕ)
      (θ : V → ν → ℚ), (∀ a, (π a).Prime) →
      (∀ i, Nonempty ((B i).Steps G U P π (fun x => θ x ∘ f i) (fun x => θ x ∘ e i))) →
      ∃ q : V → ℕ, G.transfers U P π q c ∧
        ∀ x, 0 < q x ∧ q x ≤ (e396LiftDen (θ x))^(e396_lift_prefix_exp j n) ∧
          e396LiftDen (θ x) ∣ q x := by
  obtain ⟨c,hc,h⟩ := e396_lift_prefix j hj f e hlower B n le_rfl
  refine ⟨c,hc,?_⟩
  intro V A J G U P π θ hπ hb
  obtain ⟨q,hq,hq'⟩ := h V A J G U P π θ hπ hb
  refine ⟨q,hq,?_⟩
  intro x
  have hp := pow_pos (e396LiftDen_pos (θ x)) (e396_lift_prefix_exp j n)
  refine ⟨Nat.pos_of_dvd_of_pos (hq' x).1 hp,Nat.le_of_dvd hp (hq' x).1,lcm_dvd ?_⟩
  intro a _
  obtain ⟨i,b,rfl⟩ := hcover a
  exact (e396LiftDen_dvd (θ x ∘ f i) b).trans ((hq' x).2 i i.isLt)


variable {V A J : Type} [Fintype A] [Fintype V] [Fintype J]
  {G : E396LiftGraph V (E396LiftLabel A J)} {P : V → E396LiftLabel A J → Prop}
  {U : Finset V} {π : A → ℕ} {q r : V → ℕ} {X k : ℕ} {δ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.periodic.of_dvd (h : G.periodic U P π q X k δ)
    (hd : ∀ x ∈ U, r x ∣ q x) : G.periodic U P π r X k δ := by
  obtain ⟨B,F,hF,hb,he,hl⟩ := h
  refine ⟨B,F,?_,?_,he,hl⟩
  · rintro ⟨x,a⟩ ha
    obtain ⟨hx,hok,hy,hp,h₁,h₂⟩ := (G.mem_periodEdges _ _ _).mp (hF ha)
    exact (G.mem_periodEdges _ _ _).mpr ⟨hx,hok,hy,hp,fun h => h₁ (h.trans (hd _ hx)),
      fun h => h₂ (h.trans (hd _ hy))⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hb x hx
  exact ⟨h₁,(hd x hx).trans h₂,h₃⟩


                      
end
