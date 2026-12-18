import Conjectures.Erdos.P389.Part022


                    
section
open Filter Finset E396Nil E396Rank Topology
open scoped BigOperators ComplexConjugate

section

variable {d : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)] {f : ∀ X, ZMod (P X) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Bad.ip_tendsto (h : Bad d P f) {v : Arr fun X => ZMod (P X)}
    (hv : Test d P v) :
    Tendsto (fun X => ip (fun x => (f X x : ℂ)) (v X)) atTop (𝓝 0) := by
  obtain ⟨ι,fi,G,hw,F,hF,hb,g,hg,he⟩ := hv
  let M : Model d := ⟨ι,G,hw,fun x => (F x).re,Complex.continuous_re.comp hF,
    fun x => (Complex.abs_re_le_norm _).trans (hb x)⟩
  let N : Model d := ⟨ι,G,hw,fun x => (F x).im,Complex.continuous_im.comp hF,
    fun x => (Complex.abs_im_le_norm _).trans (hb x)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.2.2.2 M _ (half_pos hε),h.2.2.2 N _ (half_pos hε)] with X hM hN
  rw [dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have hi := add_lt_add (hM ⟨g X,hg X⟩) (hN ⟨g X,hg X⟩)
  rw [add_halves] at hi
  have hzm (x : ℝ) : 0*x = 0 := by simp
  simpa only [ip, he, Fintype.expect_eq_sum_div_card,Complex.div_natCast_re,
    Complex.div_natCast_im,Complex.re_sum,Complex.im_sum,Complex.conj_ofReal,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    hzm,sub_zero,add_zero,M,N,Model.eval,Int.cast_natCast] using hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Bad.not_inverse (h : Bad d P f) (w : E396Window) :
    ¬ Inverse w d (Test d P) := by
  intro hi
  let z : Arr fun X => ZMod (P X) := fun X x => (f X x : ℂ)
  have hz : Bdd z := ⟨1,fun X x => by
    simpa only [z,Complex.norm_real,Real.norm_eq_abs] using h.2.1 X x⟩
  have hn : ¬Tendsto (fun X => gowers d (z X)) w.base (𝓝 0) := by
    obtain ⟨δ,hδ,hl⟩ := h.2.2.1
    intro ht
    obtain ⟨X,hX⟩ := (Metric.tendsto_nhds.mp ht δ hδ).exists
    rw [dist_zero_right] at hX
    exact hX.not_ge (hl X)
  obtain ⟨v,hv,hnv⟩ := hi z hz hn
  exact hnv ((h.ip_tendsto hv).mono_left w.cofinal)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.finiteInverse_of_inverse (w : E396Window)
    (hi : ∀ (P : ℕ → ℕ) [∀ X, NeZero (P X)],
      (∀ X, (P X).Prime) → Tendsto P w.base atTop → Inverse w d (Test d P)) :
    FiniteInverse d := by
  by_contra hb
  obtain ⟨P,hP,f,h⟩ := bad_of_not_finiteInverse hb
  refine h.not_inverse w (hi P (fun X => (h.1 X).2) ?_)
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [w.cofinal (eventually_ge_atTop m)] with X hm
  exact hm.trans (h.1 X).1

end
end

                   
section
open Filter Finset E396Nil E396Rank
open scoped BigOperators ComplexConjugate

section

                                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.CyclicTest (d : ℕ) (P : ℕ → ℕ) (v : Arr fun X => ZMod (P X)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : E396Nil ι), (∀ i, G.w i < d) ∧
    ∃ F : G.Space → ℂ, Continuous F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      ∃ g : ℕ → ℝ → ι → ℝ, (∀ X, G.Seq (g X)) ∧
        (∀ X (n : ℤ), G.proj (g X (n+P X:ℤ)) = G.proj (g X n)) ∧
        ∀ X x, v X x = F (G.proj (g X x.val))

variable {d : ℕ} {P : ℕ → ℕ} {v u : Arr fun X => ZMod (P X)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.unit (h : CyclicTest d P v) (X : ℕ) (x : ZMod (P X)) : ‖v X x‖ ≤ 1 := by
  obtain ⟨_,_,G,_,F,_,hF,g,_,_,he⟩ := h
  rw [he]
  exact hF _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.const (d : ℕ) (P : ℕ → ℕ) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    CyclicTest d P (fun _ _ => a) :=
  ⟨Empty,inferInstance,E396Nil.empty,fun i => i.elim,fun _ => a,continuous_const,
    fun _ => ha,fun _ _ => 0,fun _ => E396Nil.empty.seq_const 0,fun _ _ => rfl,fun _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.merge (hv : CyclicTest d P v) (hu : CyclicTest d P u)
    (φ : ℂ → ℂ → ℂ) (hc : Continuous fun z : ℂ × ℂ => φ z.1 z.2)
    (hb : ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖φ a b‖ ≤ 1) :
    CyclicTest d P (fun X x => φ (v X x) (u X x)) := by
  obtain ⟨ι,fi,G,hw,F,hF,hbF,g,hg,hp,he⟩ := hv
  obtain ⟨κ,fk,H,ht,L,hL,hbL,l,hl,hq,hr⟩ := hu
  let ψ := fun x => φ (F (G.prodFst H x)) (L (G.prodSnd H x))
  refine ⟨ι ⊕ κ,inferInstance,G.prod H,prod_weight hw ht,ψ,?_,?_,
    fun X t => Sum.elim (g X t) (l X t),fun X => (hg X).prod (hl X),?_,?_⟩
  · exact hc.comp ((hF.comp (G.continuous_prodFst H)).prodMk
      (hL.comp (G.continuous_prodSnd H)))
  · intro x
    exact hb _ _ (hbF _) (hbL _)
  · intro X n
    rw [(G.prod H).proj_eq]
    rintro (i|i)
    · exact (G.proj_eq _ _).mp (hp X n) i
    · exact (H.proj_eq _ _).mp (hq X n) i
  · intro X x
    dsimp only
    rw [he,hr]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.testClass (d : ℕ) (P : ℕ → ℕ) :
    TestClass (CyclicTest d P) where
  zero := CyclicTest.const d P 0 (by simp)
  bdd h := h.unit
  mid hv hu := hv.merge hu (fun a b => (a+b)/2) (by fun_prop) (by
    intro a b ha hb
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_one_of_le₀ ((norm_add_le a b).trans (by linarith)) (by norm_num))
  step hv hu a := hv.merge hu (fun x y => unitClip (x+a*y))
    (unitClip_cont.comp (continuous_fst.add (continuous_const.mul continuous_snd)))
    (fun _ _ _ _ => unitClip_bdd _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.test (h : CyclicTest d P v) : Test d P v := by
  obtain ⟨ι,fi,G,hw,F,hF,hb,g,hg,_,he⟩ := h
  exact ⟨ι,fi,G,hw,F,hF,hb,g,hg,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.finiteInverse_of_cyclic (w : E396Window)
    (hi : ∀ (P : ℕ → ℕ) [∀ X, NeZero (P X)],
      (∀ X, (P X).Prime) → Tendsto P w.base atTop → Inverse w d (CyclicTest d P)) :
    FiniteInverse d := by
  apply finiteInverse_of_inverse w
  intro P inst hp ht z hz hn
  obtain ⟨v,hv,h⟩ := hi P hp ht z hz hn
  exact ⟨v,hv.test,h⟩

end
end

                   
section
open Function Finset Topology E396Rank
open scoped BigOperators

section

variable {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ} {p : ℕ}
    (hp : ∀ n : ℤ, G.proj (g (n+p:ℤ)) = G.proj (g n))

include hp in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.periodic_proj_eq {a b : ℤ} (he : (a : ZMod p) = b) :
    G.proj (g a) = G.proj (g b) := by
  have hh : Periodic (fun n : ℤ => G.proj (g n)) (p:ℤ) := hp
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hs : b = a + l*(p:ℤ) := by rw [mul_comm l,← hl]; abel
  rw [hs]
  exact (hh.int_mul l a).symm

include hp in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.periodic_proj_val [NeZero p] {x : ZMod p} {a : ℤ} (he : x = a) :
    G.proj (g x.val) = G.proj (g a) := by
  have hc : ((x.val : ℤ) : ZMod p) = a := by rw [Int.cast_natCast,ZMod.natCast_zmod_val,he]
  simpa only [Int.cast_natCast] using E396Nil.periodic_proj_eq hp hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.cyclic_cube [NeZero p] (hg : G.Seq g)
    (hper : ∀ n : ℤ, G.proj (g (n+p:ℤ)) = G.proj (g n))
    {d : ℕ} (x : ZMod p) (h : Fin d → ZMod p) :
    (fun S : Finset (Fin d) => G.proj (g (E396Rank.corner x h S).val)) ∈ G.cubes d := by
  have he (S : Finset (Fin d)) :
      G.proj (g (E396Rank.corner x h S).val) =
        G.proj (g ((x.val : ℤ) + ∑ i ∈ S, ((h i).val:ℤ) : ℤ)) := by
    refine E396Nil.periodic_proj_val hper ?_
    simp only [E396Rank.corner, Int.cast_add, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [he]
  exact hg.int_cube x.val (fun i => (h i).val)

end
end

                     
section
open Function Finset Topology E396Rank E396Nil
open scoped BigOperators ComplexConjugate

section

variable {d : ℕ} {P : ℕ → ℕ} {v u : Arr fun X => ZMod (P X)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.affine [∀ X, NeZero (P X)] (hv : CyclicTest d P v)
    (a b : ∀ X, ZMod (P X)) :
    CyclicTest d P (fun X x => v X (a X*x+b X)) := by
  obtain ⟨ι,fi,G,hw,F,hF,hb,g,hg,hp,he⟩ := hv
  refine ⟨ι,fi,G,hw,F,hF,hb, fun X t => g X ((a X).val*t+(b X).val),
    fun X => (hg X).reparam _ _, ?_, ?_⟩
  · intro X n
    let A : ℤ := (a X).val
    let B : ℤ := (b X).val
    have hu : ((A*(n+P X)+B : ℤ) : ZMod (P X)) = ((A*n+B : ℤ) : ZMod (P X)) := by
      simp
    simpa only [A,B, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      E396Nil.periodic_proj_eq (hp X) hu
  · intro X x
    let t : ℤ := ((a X).val:ℤ)*x.val+(b X).val
    have ht : a X*x+b X = (t : ZMod (P X)) := by simp [t]
    dsimp only
    rw [he]
    simpa only [t,Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg F (E396Nil.periodic_proj_val (hp X) ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.shift [∀ X, NeZero (P X)] (hv : CyclicTest d P v)
    (a : ∀ X, ZMod (P X)) :
    CyclicTest d P (fun X x => v X (x+a X)) := by
  simpa only [one_mul] using hv.affine (fun _ => 1) a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.mul_conj (hv : CyclicTest d P v) (hu : CyclicTest d P u) :
    CyclicTest d P (fun X x => v X x * conj (u X x)) := by
  refine hv.merge hu (fun x y => x * conj y) (by fun_prop) ?_
  intro x y hx hy
  rw [norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.mono (hv : CyclicTest d P v) {e : ℕ} (h : d ≤ e) :
    CyclicTest e P v := by
  obtain ⟨ι,fi,G,hw,F,hF,hb,g,hg,hp,he⟩ := hv
  exact ⟨ι,fi,G,fun i => (hw i).trans_le h,F,hF,hb,g,hg,hp,he⟩

end
end

           
section
open Function Topology

section

variable {J : Type} {ι : J → Type} (G : ∀ j, E396Nil (ι j))

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pi : E396Nil (Σ j, ι j) where
  w a := (G a.1).w a.2
  pos a := (G a.1).pos a.2
  mul x y a := (G a.1).mul (fun i => x ⟨a.1,i⟩) (fun i => y ⟨a.1,i⟩) a.2
  inv x a := (G a.1).inv (fun i => x ⟨a.1,i⟩) a.2
  assoc x y z := by
    funext a
    exact congrFun ((G a.1).assoc (fun i => x ⟨a.1,i⟩)
      (fun i => y ⟨a.1,i⟩) (fun i => z ⟨a.1,i⟩)) a.2
  zero_mul x := funext fun a => congrFun ((G a.1).zero_mul (fun i => x ⟨a.1,i⟩)) a.2
  mul_zero x := funext fun a => congrFun ((G a.1).mul_zero (fun i => x ⟨a.1,i⟩)) a.2
  inv_mul x := funext fun a => congrFun ((G a.1).inv_mul (fun i => x ⟨a.1,i⟩)) a.2
  mul_inv x := funext fun a => congrFun ((G a.1).mul_inv (fun i => x ⟨a.1,i⟩)) a.2
  mul_poly := by
    rintro ⟨j,i⟩
    let w : (Σ j, ι j) → ℕ := fun a => (G a.1).w a.2
    have hm : E396WMap true (Sum.elim w w) (Sum.elim (G j).w (G j).w)
        (fun z => Sum.elim (fun i => z (.inl ⟨j,i⟩)) (fun i => z (.inr ⟨j,i⟩))) := by
      rintro (l|l)
      · exact E396WPoly.var (w := Sum.elim w w) (.inl ⟨j,l⟩)
      · exact E396WPoly.var (w := Sum.elim w w) (.inr ⟨j,l⟩)
    exact ((G j).mul_poly i).comp hm
  inv_poly := by
    rintro ⟨j,i⟩
    let w : (Σ j, ι j) → ℕ := fun a => (G a.1).w a.2
    have hm : E396WMap true w (G j).w (fun z i => z ⟨j,i⟩) :=
      fun l => E396WPoly.var (w := w) ⟨j,l⟩
    exact ((G j).inv_poly i).comp hm
  int_mul := by
    rintro x y hx hy ⟨j,i⟩
    exact (G j).int_mul (x := fun l => x ⟨j,l⟩) (y := fun l => y ⟨j,l⟩)
      (fun l => hx ⟨j,l⟩) (fun l => hy ⟨j,l⟩) i
  int_inv := by
    rintro x hx ⟨j,i⟩
    exact (G j).int_inv (x := fun l => x ⟨j,l⟩) (fun l => hx ⟨j,l⟩) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pi_w (j : J) (i : ι j) :
    (E396Nil.pi G).w ⟨j,i⟩ = (G j).w i := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pi_weight_lt {k : ℕ} (hw : ∀ j i, (G j).w i < k) (a : Σ j, ι j) :
    (E396Nil.pi G).w a < k := hw a.1 a.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pi_rel (x y : (Σ j, ι j) → ℝ) :
    (E396Nil.pi G).rel x y ↔
      ∀ j, (G j).rel (fun i => x ⟨j,i⟩) (fun i => y ⟨j,i⟩) :=
  ⟨fun h j i => h ⟨j,i⟩,fun h a => h a.1 a.2⟩

end
end

                
section
open Function Topology

section

variable {J : Type} {ι : J → Type} (G : ∀ j, E396Nil (ι j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.piProj : (E396Nil.pi G).Space → ∀ j, (G j).Space :=
  Quotient.lift (fun x j => (G j).proj (fun i => x ⟨j,i⟩))
    (fun x y h => funext fun j => ((G j).proj_eq _ _).mpr ((E396Nil.pi_rel G x y).mp h j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.piProj_proj (x : (Σ j, ι j) → ℝ) (j : J) :
    E396Nil.piProj G ((E396Nil.pi G).proj x) j = (G j).proj (fun i => x ⟨j,i⟩) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.piProj_continuous : Continuous (E396Nil.piProj G) := by
  apply (E396Nil.pi G).quotient_proj.continuous_iff.mpr
  apply continuous_pi
  intro j
  exact (G j).continuous_proj.comp (continuous_pi (fun i => continuous_apply (⟨j,i⟩ : Σ j, ι j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.piProj_bijective : Bijective (E396Nil.piProj G) := by
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := (E396Nil.pi G).proj_surjective x
    obtain ⟨b,rfl⟩ := (E396Nil.pi G).proj_surjective y
    rw [(E396Nil.pi G).proj_eq,E396Nil.pi_rel]
    exact fun j => ((G j).proj_eq _ _).mp (congrFun he j)
  · intro x
    choose y hy using fun j => (G j).proj_surjective (x j)
    exact ⟨(E396Nil.pi G).proj (fun a => y a.1 a.2), funext hy⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.piSpace [Finite J] [∀ j, Finite (ι j)] :
    (E396Nil.pi G).Space ≃ₜ ∀ j, (G j).Space :=
  have := (E396Nil.pi G).instCompact
  have _t2 (j : J) : T2Space (G j).Space := (G j).instT2
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (E396Nil.piProj_bijective G))
    (E396Nil.piProj_continuous G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.piSpace_proj [Finite J] [∀ j, Finite (ι j)] (x : (Σ j, ι j) → ℝ) (j : J) :
    E396Nil.piSpace G ((E396Nil.pi G).proj x) j = (G j).proj (fun i => x ⟨j,i⟩) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.piSeq {g : ∀ j, ℝ → ι j → ℝ} (hg : ∀ j, (G j).Seq (g j)) :
    (E396Nil.pi G).Seq (fun t a => g a.1 t a.2) := fun a => hg a.1 a.2

end
end

               
section
open Function Finset Filter Topology E396Rank E396Nil
open scoped BigOperators

section

variable {J : Type} {d : ℕ} {P : ℕ → ℕ} {v : J → Arr fun X => ZMod (P X)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicTest.family [Fintype J] (hv : ∀ j, CyclicTest d P (v j)) :
    ∃ (ι : Type) (_ : Fintype ι) (G : E396Nil ι), (∀ i, G.w i < d) ∧
      ∃ (g : ℕ → ℝ → ι → ℝ) (F : J → G.Space → ℂ),
        (∀ X, G.Seq (g X)) ∧ (∀ X, G.Period (g X) (P X)) ∧
        (∀ j, Continuous (F j)) ∧ (∀ j x, ‖F j x‖ ≤ 1) ∧
        ∀ j X x, v j X x = F j (G.proj (g X x.val)) := by
  classical
  unfold CyclicTest at hv
  choose ι fi G hw F hF hb g hg hp he using hv
  let H := E396Nil.pi G
  let h (X : ℕ) (t : ℝ) (a : Σ j, ι j) := g a.1 X t a.2
  let f (j : J) (x : H.Space) := F j (E396Nil.piProj G x j)
  refine ⟨Σ j, ι j, inferInstance, H, E396Nil.pi_weight_lt G hw,
    h, f, fun X => E396Nil.piSeq G (g := fun j => g j X) (fun j => hg j X),
    ?_, ?_, fun _ _ => hb _ _, ?_⟩
  · intro X n
    rw [H.proj_eq, E396Nil.pi_rel]
    exact fun j => ((G j).proj_eq _ _).mp (hp j X n)
  · intro j
    exact (hF j).comp ((continuous_apply j).comp (E396Nil.piProj_continuous G))
  · exact he

end
end

                
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {u v f : Arr G} {T : Arr G → Prop}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.norm_by_axes {z : ℂ} {a : ℝ} (ha : 0 < a)
    (h1 : ((a:ℂ)*z).re ≤ a^2) (h2 : ((-a:ℂ)*z).re ≤ a^2)
    (h3 : ((a:ℂ)*Complex.I*z).re ≤ a^2) (h4 : ((-a:ℂ)*Complex.I*z).re ≤ a^2) :
    ‖z‖ ≤ 2*a := by
  simp [mul_assoc,Complex.mul_re] at h1 h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h : |z.re| ≤ a := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have h' : |z.im| ≤ a := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.TestClass.step_bound (t : TestClass T) (hf : ∀ X x, ‖f X x‖ ≤ 1)
    {r : ℝ} (hlo : ∀ u, T u → ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, r-ε ≤ err (f X) (u X))
    (hu : T u) (hv : T v) {a : ℝ} (ha : 0 < a)
    (hn : ∀ᶠ X in w.base, err (f X) (u X) < r+a^2/8) :
    ∀ᶠ X in w.base, ‖ip (f X-u X) (v X)‖ ≤ 2*a := by
  have h (z : ℂ) (hz : ‖z‖=a) :
      ∀ᶠ X in w.base, (z * ip (f X-u X) (v X)).re ≤ a^2 := by
    filter_upwards [hn,hlo _ (t.step hu hv z) (a^2/8) (by positivity)] with X hX he
    have H := err_step (f X) (u X) (v X) z (hf X) (t.bdd hv X)
    rw [hz] at H
    linarith [sq_nonneg a]
  filter_upwards [h a (by simp [abs_of_pos ha]),h (-a) (by simp [abs_of_pos ha]),
    h (a * Complex.I) (by simp [abs_of_pos ha]),h (-a * Complex.I) (by simp [abs_of_pos ha])]
    with X h1 h2 h3 h4
  exact norm_by_axes ha h1 h2 h3 h4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.TestClass.project_orth (t : TestClass T) (w : E396Window)
    (hf : ∀ X x, ‖f X x‖ ≤ 1) :
    ∃ z : Arr G, (∀ X x, ‖z X x‖ ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ u, T u ∧ ∀ᶠ X in w.base, err (z X) (u X) ≤ ε) ∧
      ∀ v, T v → Tendsto (fun X => ip (f X-z X) (v X)) w.base (𝓝 0) := by
  obtain ⟨z,hz,r,hnear,hlo⟩ := t.project w hf
  refine ⟨z,hz,fun ε he => ?_,fun v hv => ?_⟩
  · obtain ⟨u,hu,hn⟩ := hnear (ε/8) (by positivity)
    exact ⟨u,hu,hn.mono fun _ h => h.2.trans (by linarith)⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  let a := ε/4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨u,hu,hn⟩ := hnear (a^2/8) (by positivity)
  have hc := t.step_bound hf hlo hu hv ha (hn.mono fun _ h => h.1)
  filter_upwards [hn,hc] with X hX he'
  rw [dist_zero_right]
  have hb : ‖ip (z X-u X) (v X)‖ ≤ a := by
    exact le_of_sq_le_sq ((err_ip (t.bdd hv X)).trans (hX.2.trans (by linarith))) ha.le
  rw [show f X-z X = (f X-u X)-(z X-u X) by abel,err_ip_sub]
  exact (norm_sub_le _ _).trans_lt ((add_le_add he' hb).trans_lt (by unfold a; linarith))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.TestClass.regular (t : TestClass T) (hi : Inverse w d T)
    (hf : ∀ X x, ‖f X x‖ ≤ 1) :
    ∃ z : Arr G, (∀ X x, ‖z X x‖ ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ u, T u ∧ ∀ᶠ X in w.base, err (z X) (u X) ≤ ε) ∧
      (∀ v, T v → Tendsto (fun X => ip (f X-z X) (v X)) w.base (𝓝 0)) ∧
      Tendsto (fun X => gowers d (f X-z X)) w.base (𝓝 0) := by
  obtain ⟨z,hz,hnear,horth⟩ := t.project_orth w hf
  refine ⟨z,hz,hnear,horth,?_⟩
  have hb : Bdd (G:=G) (fun X => f X-z X) :=
    ⟨1+1,fun X x => (norm_sub_le _ _).trans (add_le_add (hf X x) (hz X x))⟩
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := hi _ hb hn
  exact hv' (horth v hv)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.near_orth {z : Arr G} (hf : ∀ X x, ‖f X x‖ ≤ 1)
    (hz : ∀ X x, ‖z X x‖ ≤ 1)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ u, T u ∧ ∀ᶠ X in w.base, err (z X) (u X) ≤ ε)
    (horth : ∀ v, T v → Tendsto (fun X => ip (f X-z X) (v X)) w.base (𝓝 0)) :
    Tendsto (fun X => ip (f X-z X) (z X)) w.base (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨u,hu,hn⟩ := hnear ((ε/8)^2) (by positivity)
  have hc := (Metric.tendsto_nhds.mp (horth u hu)) _ (half_pos he)
  filter_upwards [hn,hc] with X hn' hX
  have ha (v : G X → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1) : ‖ip (z X-u X) v‖ ≤ ε/8 :=
    le_of_sq_le_sq ((err_ip hv).trans hn') (by positivity)
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add ?_ hX).trans_eq (add_halves ε))
  rw [dist_eq_norm,spectral_ip_symm (f X-z X) (z X),spectral_ip_symm (f X-z X) (u X),
    ← map_sub, Complex.norm_conj,← err_ip_sub]
  have h : ip (z X-u X) (f X-z X) = ip (z X-u X) (f X) - ip (z X-u X) (z X) := by
    simp only [ip,Pi.sub_apply,mul_sub,expect_sub_distrib]
  rw [h]
  exact (norm_sub_le _ _).trans_lt ((add_le_add (ha _ (hf X)) (ha _ (hz X))).trans_lt (by linarith))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.Lower.approx (hl : Lower w d f) (t : TestClass T) (hi : Inverse w d T)
    (hf : ∀ X x, ‖f X x‖ ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ u, T u ∧ ∀ᶠ X in w.base, err (f X) (u X) < ε := by
  obtain ⟨z,hz,hnear,horth,hg⟩ := t.regular hi hf
  have hb : Bdd (G:=G) (fun X => f X-z X) :=
    ⟨1+1,fun X x => (norm_sub_le _ _).trans (add_le_add (hf X x) (hz X x))⟩
  have ht := (hl.2 _ hb hg).sub (near_orth hf hz hnear horth)
  rw [sub_zero] at ht
  have he' : Tendsto (fun X => err (f X) (z X)) w.base (𝓝 0) := by
    have H := (Complex.continuous_re.tendsto _).comp ht
    refine H.congr' (Eventually.of_forall fun X => ?_)
    change (ip (f X-z X) (f X)-ip (f X-z X) (z X)).re = _
    rw [show ip (f X-z X) (f X)-ip (f X-z X) (z X) =
        ip (f X-z X) (f X-z X) by simp only [ip,Pi.sub_apply,mul_sub,expect_sub_distrib],
      spectral_ip_self,Complex.ofReal_re]
    rfl
  obtain ⟨u,hu,hn⟩ := hnear (ε/4) (by positivity)
  refine ⟨u,hu,?_⟩
  filter_upwards [hn,he'.eventually (gt_mem_nhds (by positivity : 0 < ε/4))] with X hX heX
  have hh : err (f X) (u X) ≤ 2*err (f X) (z X)+2*err (z X) (u X) := by
    simp only [err,mul_expect, ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    have H := norm_sub_le_norm_sub_add_norm_sub (f X x) (z X x) (u X x)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) H 2, sq_nonneg (‖f X x-z X x‖-‖z X x-u X x‖)]
  linarith
end
end

                
section
open Filter Finset Topology Function E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [AddCommGroup A] {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.mix (j : ℕ) (h g : Fin k → A) (a : Fin k) :=
  if a.val < j then h a else g a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.step (i : Fin k) (h g : Fin k → A) :=
  update (E396Anchor.mix i.val h g) i (h i - g i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.outer (D : A → (Fin k → A) → ℂ) (z : A) (h g : Fin k → A) :=
  ∏ i : Fin k, D (z+g i) (E396Anchor.step i h g)

open E396Anchor

omit [AddCommGroup A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.next (i : Fin k) (h g : Fin k → A) :
    mix (i.val+1) h g = update (mix i.val h g) i (h i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [mix]
  · have hj' : j.val ≠ i.val := mt Fin.ext hj
    rw [update_of_ne hj]
    unfold mix
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.partialSum {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h g : Fin k → A) {j : ℕ} (hj : j ≤ k) :
    cube k f z (mix j h g) = cube k f z g *
      ∏ i : Fin k with i.val < j, cube k f (z+g i) (step i h g) := by
  induction j with
  | zero =>
    simp [show mix 0 h g = g by funext i; simp [mix]]
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    have e : (univ.filter fun a : Fin k => a.val < j+1) =
        insert i (univ.filter fun a : Fin k => a.val < j) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      dsimp [i]
      omega
    have hi : i ∉ (univ.filter fun a : Fin k => a.val < j) := by simp [i]
    have hm : mix j h g i = g i := by simp [mix, i]
    rw [show mix (j+1) h g = _ from next i h g, glue hf, hm, ih (by omega), e,
      prod_insert hi]
    unfold step
    change _ = _ * (cube k f (z+g i) (update (mix j h g) i (h i - g i)) * _)
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.outerCube {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h g : Fin k → A) :
    outer (cube k f) z h g = cube k f z h * conj (cube k f z g) := by
  have hh := E396Anchor.partialSum hf z h g le_rfl
  have hm : mix k h g = h := by funext i; simp [mix]
  rw [hm, show (univ.filter fun a : Fin k => a.val < k) = univ by simp] at hh
  rw [hh, mul_comm _ (conj _), ← mul_assoc, unitCancel (absCube hf z g), one_mul]
  rfl


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.shuffle (i : Fin k) :
    Equiv.Perm ((Fin k → A) × (Fin k → A)) where
  toFun p := (step i p.1 p.2, mix (i.val+1) p.2 p.1)
  invFun p := (update (mix i.val p.1 p.2) i (p.1 i + p.2 i),
    update (mix i.val p.2 p.1) i (p.2 i))
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases hj : j = i
    · subst j; simp [step,mix]
    · have hji : j.val ≠ i.val := mt Fin.ext hj
      simp only [step,mix,update_of_ne hj,
        show j.val < i.val + 1 ↔ j.val < i.val by omega]
      split <;> rfl
    · subst j; simp [step,mix]
    · have hji : j.val ≠ i.val := mt Fin.ext hj
      simp only [step,mix,update_of_ne hj,
        show j.val < i.val + 1 ↔ j.val < i.val by omega]
      split <;> rfl
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases hj : j = i
    · subst j; simp [step]
    · have hji : j.val ≠ i.val := mt Fin.ext hj
      simp only [step,mix,update_of_ne hj]
      split <;> rfl
    · subst j; simp [mix]
    · have hji : j.val ≠ i.val := mt Fin.ext hj
      simp only [mix,update_of_ne hj,
        show j.val < i.val + 1 ↔ j.val < i.val by omega]
      split <;> rfl

variable [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.coordinate (f : A → ℝ) (z : A) (i : Fin k) :
    (𝔼 w : Fin k → A, f (z + w i)) = 𝔼 x, f x := by
  have he (x : A) : (𝔼 w : Fin k → A, f (z + w i)) =
      𝔼 w : Fin k → A, f (x + w i) := by
    refine Fintype.expect_equiv (Equiv.addLeft (fun _ : Fin k => z-x)) _ _ ?_
    intro w
    simp only [Equiv.coe_addLeft, Pi.add_apply]
    congr 1
    abel
  calc
    _ = 𝔼 x : A, 𝔼 w : Fin k → A, f (x+w i) := by
      simp only [← he, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      have h (w : Fin k → A) : (𝔼 x : A, f (x+w i)) = 𝔼 x, f x :=
        Fintype.expect_equiv (Equiv.addRight (w i)) _ _ (fun _ => rfl)
      simp only [h, Fintype.expect_const]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.stepLaw (f : A → (Fin k → A) → ℝ) (z : A) (i : Fin k) :
    (𝔼 h, 𝔼 g : Fin k → A, f (z + g i) (step i h g)) = 𝔼 x, 𝔼 t, f x t := by
  have he := Fintype.expect_equiv (shuffle (A:=A) i)
    (fun p => f (z + p.2 i) (step i p.1 p.2))
    (fun p => f (z + p.2 i) p.1)
    (fun p => by simp [shuffle, mix])
  rw [← univ_product_univ, expect_product, expect_product] at he
  rw [he, expect_comm (f:=fun x t => f x t)]
  exact expect_congr rfl fun t _ => coordinate (fun x => f x t) z i


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.prodErrorSq {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i - g i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (prodError s f g hf hg) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i - g i‖)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.outerError {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    {D : A → (Fin k → A) → ℂ} (hD : ∀ x t, ‖D x t‖ ≤ 1) (z : A) :
    (𝔼 h, 𝔼 g, ‖outer D z h g - cube k f z h * conj (cube k f z g)‖) ≤
      k * 𝔼 x, 𝔼 t, ‖D x t - cube k f x t‖ := by
  simp only [← outerCube hf, outer]
  refine (Finset.expect_le_expect fun h _ => Finset.expect_le_expect fun g _ =>
    prodError _ _ _ (fun i => hD _ _) (fun i => (absCube hf _ _).le)).trans ?_
  simp only [expect_sum_comm]
  have hs (i : Fin k) := stepLaw (fun x t => ‖D x t - cube k f x t‖) z i
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.outerErrorSq {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    {D : A → (Fin k → A) → ℂ} (hD : ∀ x t, ‖D x t‖ ≤ 1) (z : A) :
    (𝔼 h, 𝔼 g, ‖outer D z h g - cube k f z h * conj (cube k f z g)‖ ^ 2) ≤
      (k:ℝ)^2 * 𝔼 x, 𝔼 t, ‖D x t - cube k f x t‖ ^ 2 := by
  simp only [← outerCube hf, outer]
  refine (Finset.expect_le_expect fun h _ => Finset.expect_le_expect fun g _ =>
    prodErrorSq _ _ _ (fun i => hD _ _) (fun i => (absCube hf _ _).le)).trans ?_
  simp only [← mul_expect, expect_sum_comm]
  have hs (i : Fin k) := stepLaw (fun x t => ‖D x t - cube k f x t‖ ^ 2) z i
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sq, mul_assoc]
end
end

                 
section
open Filter Finset Topology E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.tensor {A : Type} [AddCommGroup A] {k m : ℕ}
    (v : Fin m → Finset (Fin k) → A → ℂ) (x : A) (t : Fin k → A) :=
  𝔼 i, ∏ S, v i S (corner x t S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.tensor_bdd {A : Type} [AddCommGroup A] {k m : ℕ} [NeZero m]
    (v : Fin m → Finset (Fin k) → A → ℂ)
    (hv : ∀ i S x, ‖v i S x‖ ≤ 1) (x : A) (t : Fin k → A) :
    ‖tensor v x t‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun i _ => ?_)
  exact E396Anchor.prodBound _ _ (fun S => hv i S _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.tensor_err {A : Type} [Fintype A] [AddCommGroup A] {k m : ℕ} [NeZero m]
    (u v : Fin m → Finset (Fin k) → A → ℂ)
    (hu : ∀ i S x, ‖u i S x‖ ≤ 1) (hv : ∀ i S x, ‖v i S x‖ ≤ 1)
    {δ : ℝ} (he : ∀ i S, err (u i S) (v i S) ≤ δ) :
    (𝔼 x, 𝔼 t, ‖tensor u x t-tensor v x t‖^2) ≤ ((2:ℝ)^k)^2*δ := by
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro t _
  have h (x : A) : ‖tensor u x t-tensor v x t‖^2 ≤
      𝔼 i, (‖(∏ S, u i S (corner x t S)) - ∏ S, v i S (corner x t S)‖^2) := by
    rw [tensor,tensor,← expect_sub_distrib]
    let z := (fun i => (∏ S, u i S (corner x t S)) - ∏ S, v i S (corner x t S))
    have H := cs_square z (fun _ => 1)
    simpa only [mul_one,← cs_norm_sq,norm_one,one_pow,Fintype.expect_const,z] using H
  refine (expect_le_expect fun x _ => h x).trans ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  refine (expect_le_expect fun x _ => E396Anchor.prodErrorSq _ _ _
    (fun S => hu i S _) (fun S => hv i S _)).trans ?_
  simp only [← mul_expect,expect_sum_comm]
  calc
    _ ≤ ((univ : Finset (Finset (Fin k))).card : ℝ) *
        ∑ _S : Finset (Fin k), δ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => ?_) (by positivity)
      refine le_trans (le_of_eq ?_) (he i S)
      exact Fintype.expect_equiv (Equiv.addRight (∑ j ∈ S, t j)) _ _ fun _ => rfl
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,
                 Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.three_cost (z u v a b : ℂ) (hu : ‖u‖ ≤ 1) :
    ‖z-b*v‖^2 ≤ 4*‖z-a*u‖^2 + 4*‖a-b‖^2 + 2*‖b‖^2 * ‖u-v‖^2 := by
  have H (s t r : ℂ) : ‖s-r‖^2 ≤ 2*‖s-t‖^2 + 2*‖t-r‖^2 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub s t r
    nlinarith [sq_nonneg (‖s-t‖-‖t-r‖),pow_le_pow_left₀ (norm_nonneg _) hh 2]
  have h1 := H z (a*u) (b*u)
  have h2 := H z (b*u) (b*v)
  rw [← sub_mul,norm_mul] at h1
  rw [← mul_sub,norm_mul,mul_pow] at h2
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ ‖a-b‖*‖u‖)
    (mul_le_of_le_one_right (norm_nonneg _) hu) 2]

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
  {w : E396Window} {d : ℕ} {φ f : Arr G} {T : Arr G → Prop}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Rank.CubeApprox (w : E396Window) (k : ℕ) (T : Arr G → Prop) (φ : Arr G) : Prop :=
  ∃ c : ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (u : Fin m → Finset (Fin k) → Arr G), 0 < m ∧ (∀ i S, T (u i S)) ∧
      ∀ᶠ X in w.base, (𝔼 x, 𝔼 t, ‖cube k (φ X) x t -
        unitClip (c*tensor (fun i S => u i S X) x t)‖^2) ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.cube_approx (hd : 1 ≤ d) (hp : Phase φ)
    (h : ∀ t : ∀ X, G X, Lower w d (fun X x => φ X x * conj (φ X (x+t X))))
    (tc : TestClass T) (hi : Inverse w d T) :
    CubeApprox w (d+1) T φ := by
  obtain ⟨C,hC,c,hc,hv⟩ := vertex_approx hd hp h
  have hh : ∀ᶠ X in w.base, c X ∈ Metric.closedBall 0 C := by
    exact Eventually.of_forall fun X => by simpa [Metric.mem_closedBall] using hc X
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds
    (w.u.map c) (le_principal_iff.mpr hh)
  have hc' : Tendsto c w.base (𝓝 a) := ha
  have hs := ((hc'.sub_const a).norm.pow 2)
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hs
  refine ⟨a,fun ε he => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (64*C^2/ε)
  have hmp : 0 < m := by exact_mod_cast (show (0:ℝ) < m from (by positivity : 0 < 64*C^2/ε).trans hm)
  let _ : NeZero m := ⟨hmp.ne'⟩
  let R := ((2:ℝ)^(d+1))^2
  have hr : 0 < R := by unfold R; positivity
  let δ := ε/(8*(1+‖a‖^2*R))
  have hd' : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨u,hu,hu'⟩ := hv m hmp
  choose v htv hv' using fun i S => (hu i S).2.approx tc hi (fun X x => (hu i S).1 X x |>.le) hd'
  refine ⟨m,v,hmp,htv,?_⟩
  have hve : ∀ᶠ X in w.base, ∀ i S, err (u i S X) (v i S X) < δ :=
    eventually_all.mpr fun i => eventually_all.mpr fun S => hv' i S
  filter_upwards [hve,hu',hs.eventually (gt_mem_nhds (by positivity : 0 < ε/16))] with X hX huX haX
  let U := fun i S => u i S X
  let V := fun i S => v i S X
  have hub : ∀ i S x, ‖U i S x‖ ≤ 1 := fun i S x => ((hu i S).1 X x).le
  have hb := tensor_err U V hub (fun i S x => tc.bdd (htv i S) _ _) (fun i S => (hX i S).le)
  refine (expect_le_expect fun x _ => expect_le_expect fun t _ =>
    (unitClip_bound _ _ (E396Anchor.absCube (hp X) x t).le).trans
      (three_cost _ (tensor U x t) (tensor V x t) (c X) a (tensor_bdd U hub x t))).trans ?_
  simp only [expect_add_distrib,← mul_expect,Fintype.expect_const]
  change (𝔼 x, 𝔼 t, ‖cube (d+1) (φ X) x t-c X*tensor U x t‖^2) ≤ _ at huX
  have hcM : C^2 * (4/(m:ℝ)) < ε/16 := by
    have H := (div_lt_iff₀ he).mp hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hmp
    rw [← mul_div_assoc,div_lt_div_iff₀ hm' (by norm_num)]
    linarith
  have hD : 2*‖a‖^2*(R*δ) ≤ ε/4 := by
    have : δ*(8*(1+‖a‖^2*R))=ε := div_mul_cancel₀ _ (by positivity)
    linarith
  change ‖c X-a‖^2 < ε/16 at haX
  have hB := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*‖a‖^2)).trans hD
  linarith [huX.trans hcM.le]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.descent (hd : 1 ≤ d) (hf : Bdd f)
    (hn : ¬Tendsto (fun X => gowers (d+1) (f X)) w.base (𝓝 0))
    (tc : TestClass T) (hi : Inverse w d T) :
    ∃ φ : Arr G, Phase φ ∧ (¬ Tendsto (fun X => ip (φ X) (f X)) w.base (𝓝 0)) ∧
      CubeApprox w (d+1) T φ := by
  obtain ⟨φ,hp,hip,h⟩ := E396Rank.extract hd hf hn
  exact ⟨φ,hp,hip,cube_approx hd hp h tc hi⟩
end
end

              
section
open Function Finset Filter Topology E396Rank E396Nil
open scoped BigOperators

section

variable {d k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {φ : Arr fun X => ZMod (P X)} {w : E396Window}

                                                                             
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.CubeApprox.nil_model
    (h : CubeApprox w k (CyclicTest d P) φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (G : E396Nil ι), (∀ i, G.w i < d) ∧
      ∃ (g : ℕ → ℝ → ι → ℝ) (F : (Finset (Fin k) → G.Space) → ℂ),
        (∀ X, G.Seq (g X)) ∧ (∀ X, G.Period (g X) (P X)) ∧
        Continuous F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
        ∀ᶠ X in w.base, (𝔼 x, 𝔼 t, ‖cube k (φ X) x t -
          F (fun S => G.proj (g X (E396Rank.corner x t S).val))‖^2) ≤ ε := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨m,u,hm,hu,he⟩ := hc ε hε
  let v : Fin m × Finset (Fin k) → Arr fun X => ZMod (P X) := fun j => u j.1 j.2
  obtain ⟨ι,fi,G,hw,g,F,hg,hp,hF,hb,hv⟩ :=
    E396Nil.CyclicTest.family (v := v) (fun j => hu j.1 j.2)
  let f (y : Finset (Fin k) → G.Space) := unitClip (c * 𝔼 i : Fin m, ∏ S, F (i,S) (y S))
  refine ⟨ι,fi,G,hw,g,f,hg,hp,?_,fun _ => unitClip_bdd _,?_⟩
  · have hl (i : Fin m) : Continuous fun y : Finset (Fin k) → G.Space =>
        ∏ S, F (i,S) (y S) :=
      continuous_finsetProd _ (fun S _ => (hF (i,S)).comp (continuous_apply S))
    unfold f
    simp only [Fintype.expect_eq_sum_div_card]
    exact unitClip_cont.comp (continuous_const.mul
      ((continuous_finsetSum _ (fun i _ => hl i)).div_const _))
  · have hs (i : Fin m) (S : Finset (Fin k)) (X) (x : ZMod (P X)) :
        u i S X x = F (i,S) (G.proj (g X x.val)) := hv (i,S) X x
    simpa only [tensor,hs,f] using he

end
end

                 
section
open Function Finset Filter Topology E396Rank E396Nil
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {k d : ℕ} (w : E396Window) {P : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.on_compact {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] {b : ℕ → A} {a : A} (h : Tendsto b w.base (𝓝 a))
    {F : A → B → ℂ} (hF : Continuous (uncurry F)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ x, ‖F (b X) x - F a x‖ < ε := by
  obtain ⟨U,V,hU,hV,hu,hv,he⟩ := generalized_tube_lemma (s:={a}) isCompact_singleton
    (isCompact_univ (X:=B))
    (n:={p : A × B | ‖F p.1 p.2 - F a p.2‖ < ε})
    (isOpen_lt ((hF.sub (hF.comp ((continuous_const (y:=a)).prodMk continuous_snd))).norm)
      continuous_const)
    (by rintro ⟨x,y⟩ ⟨hx,_⟩; simp only [Set.mem_singleton_iff] at hx; simp [hx,hε])
  filter_upwards [h.eventually (hU.mem_nhds (hu (Set.mem_singleton _)))] with X hX x
  exact he (show (b X,x) ∈ U ×ˢ V from ⟨hX,hv (Set.mem_univ _)⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.centered {g : ℝ → ι → ℝ} (hg : G.Seq g) {p : ℕ}
    (hper : G.Period g p) :
    ∃ (h : ℝ → ι → ℝ) (b : ι → ℝ), b ∈ Set.Icc (0:ι→ℝ) 1 ∧
      G.Seq h ∧ G.Period h p ∧ h 0 = 0 ∧ ∀ t, G.proj (g t) = G.act b (G.proj (h t)) := by
  obtain ⟨z,hz,hb⟩ := G.lattice_cover (g 0)
  let b := G.mul (g 0) z
  let h := fun t => G.mul (G.inv b) (G.mul (g t) z)
  have he (t) : G.proj (h t) = G.act (G.inv b) (G.proj (g t)) := by
    change G.act (G.inv b) (G.proj (G.mul (g t) z)) = _
    rw [G.proj_mul_int _ hz]
  refine ⟨h,b,⟨fun i => (hb i).1,fun i => (hb i).2.le⟩,?_,?_,G.inv_mul _,?_⟩
  · exact (hg.group_mul (G.seq_const z)).left_const _
  · intro n; rw [he,he,hper n]
  · intro t; rw [he,← G.act_mul,G.mul_inv,G.act_zero]



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.prepare (hp : ∀ X, (P X).Prime) (ht : Tendsto P w.base atTop)
    (hw : ∀ i, G.w i < d) {g : ℕ → ℝ → ι → ℝ} (hg : ∀ X, G.Seq (g X))
    (hper : ∀ X, G.Period (g X) (P X))
    {F : (Finset (Fin k) → G.Space) → ℂ} (hF : Continuous F) (hb : ∀ y, ‖F y‖ ≤ 1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (H : E396Nil κ), (∀ i, H.w i < d) ∧
      ∃ (h : ℕ → ℝ → κ → ℝ) (ψ : (Finset (Fin k) → H.Space) → ℂ),
        (∀ X, H.Seq (h X)) ∧ (∀ X, H.Period (h X) (P X)) ∧ H.Balanced w h ∧
        Continuous ψ ∧ (∀ y, ‖ψ y‖ ≤ 1) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, ∀ n : Finset (Fin k) → ℕ,
          ‖F (fun S => G.proj (g X (n S))) - ψ (fun S => H.proj (h X (n S)))‖ < ε := by
  classical
  choose v b hlim hv hvp hz he using fun X => (hg X).centered (hper X)
  obtain ⟨κ,hκ,hδ,H,π,h,hπ,hw',hbal,hh,hp',_,he'⟩ :=
    E396Nil.based_balanced w hp ht hw hv hvp hz
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b:=1)).ultrafilter_le_nhds (w.u.map b)
    (le_principal_iff.mpr (show ∀ᶠ X in w.base, b X ∈ Set.Icc (0:ι→ℝ) 1 from
      Eventually.of_forall hlim))
  let Φ (t : ι → ℝ) (y : Finset (Fin k) → H.Space) := F fun S => G.act t (π (y S))
  have hΦ : Continuous (uncurry Φ) :=
    hF.comp (continuous_pi fun S => G.continuous_act.comp
      (continuous_fst.prodMk (hπ.comp ((continuous_apply S).comp continuous_snd))))
  refine ⟨κ,hκ,hδ,H,hw',h,Φ a,hh,hp',hbal,hΦ.comp (continuous_const.prodMk continuous_id),
    fun _ => hb _,?_⟩
  intro ε hε
  have := H.instCompact
  filter_upwards [he',E396Window.on_compact w (show Tendsto b w.base (𝓝 a) from ha) hΦ ε hε] with X he' hh n
  have he'' (S) : π (H.proj (h X (n S))) = G.proj (v X (n S)) := by
    simpa only [Int.cast_natCast] using he' (n S)
  specialize hh (fun S => H.proj (h X (n S)))
  simp only [Φ,he''] at hh
  simpa only [he,Φ,he''] using hh


variable [∀ X, NeZero (P X)] {w : E396Window}
    {φ : Arr fun X => ZMod (P X)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.CubeApprox.balanced_model (hp : ∀ X, (P X).Prime) (ht : Tendsto P w.base atTop)
    (h : CubeApprox w k (CyclicTest d P) φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (G : E396Nil ι), (∀ i, G.w i < d) ∧
      ∃ (g : ℕ → ℝ → ι → ℝ) (F : (Finset (Fin k) → G.Space) → ℂ),
        (∀ X, G.Seq (g X)) ∧ (∀ X, G.Period (g X) (P X)) ∧ G.Balanced w g ∧
        Continuous F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
        ∀ᶠ X in w.base, (𝔼 x, 𝔼 t, ‖cube k (φ X) x t -
          F (fun S => G.proj (g X (E396Rank.corner x t S).val))‖^2) ≤ ε := by
  obtain ⟨ι,fi,G,hw,g,F,hg,hp',hF,hb,he⟩ := h.nil_model (show 0 < ε/4 by positivity)
  obtain ⟨κ,hκ,hδ,H,hW,v,ψ,hv,hv',hb',hψ,hψ',hc⟩ := E396Nil.prepare w hp ht hw hg hp' hF hb
  refine ⟨κ,hκ,hδ,H,hW,v,ψ,hv,hv',hb',hψ,hψ',?_⟩
  filter_upwards [he,hc (Real.sqrt (ε/4)) (by positivity)] with X he hc
  suffices hh : (𝔼 x, 𝔼 t, ‖cube k (φ X) x t -
          ψ (fun S => H.proj (v X (E396Rank.corner x t S).val))‖^2) ≤
          𝔼 x, 𝔼 t, (2 * ‖cube k (φ X) x t - F (fun S =>
            G.proj (g X (E396Rank.corner x t S).val))‖^2 + ε / 2) by
    simp only [expect_add_distrib,← mul_expect, Fintype.expect_const] at hh
    linarith
  apply expect_le_expect
  intro x _
  apply expect_le_expect
  intro t _
  let Y := cube k (φ X) x t
  let A := F (fun S => G.proj (g X (E396Rank.corner x t S).val))
  let B := ψ (fun S => H.proj (v X (E396Rank.corner x t S).val))
  have hd : ‖A - B‖ < Real.sqrt (ε/4) := hc _
  change ‖Y - B‖ ^ 2 ≤ 2 * ‖Y - A‖ ^ 2 + ε / 2
  have hh : ‖A - B‖ ^ 2 < ε/4 := (Real.lt_sqrt (norm_nonneg _)).mp hd
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub Y A B) 2
  nlinarith only [hh,h₁,sq_nonneg (‖Y-A‖ - ‖A-B‖)]
end
end

                    
section
open Function Finset Filter Topology E396Rank
open scoped BigOperators ComplexConjugate

section

variable {G : ℕ → Type} [∀ X, Fintype (G X)] [∀ X, AddCommGroup (G X)]
    {w : E396Window} {T : Arr G → Prop} {φ f : Arr G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.near_test_orth (hf : Bdd f)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ u, T u ∧ ∀ᶠ X in w.base, err (φ X) (u X) ≤ ε)
    (horth : ∀ u, T u → Tendsto (fun X => ip (f X) (u X)) w.base (𝓝 0)) :
    Tendsto (fun X => ip (φ X) (f X)) w.base (𝓝 0) := by
  obtain ⟨C,hC⟩ := hf
  have hc : 0 < C+1 := by linarith [norm_nonneg (f 0 0), hC 0 0]
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := (ε/2)^2 / (C+1)^2
  obtain ⟨u,hu,hn⟩ := hnear δ (by unfold δ; positivity)
  have ht := cs_conj_zero (horth u hu)
  filter_upwards [hn, Metric.tendsto_nhds.mp ht _ (half_pos he)] with X hnX htX
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ htX).trans_eq (add_halves ε))
  rw [dist_eq_norm, ← spectral_ip_symm, ← err_ip_sub]
  have H := cs_square (fun x => conj ((φ X-u X) x)) (f X)
  rw [← cs_norm_sq] at H
  simp only [Complex.norm_conj,Pi.sub_apply] at H
  apply le_of_sq_le_sq _ (half_pos he).le
  refine H.trans ((mul_le_mul hnX ?_ (expect_nonneg fun _ _ => sq_nonneg _)
    (by unfold δ; positivity)).trans_eq (div_mul_cancel₀ _ (sq_pos_of_pos hc).ne'))
  exact expect_le univ_nonempty fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((hC X x).trans (by linarith : C ≤ C+1)) 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Rank.inverse_one (w : E396Window) (hT : T (fun _ _ => 1)) :
    Inverse w 1 T := by
  intro f _ hn
  refine ⟨_,hT,fun h => hn ?_⟩
  have he : Tendsto (fun X => 𝔼 x, f X x) w.base (𝓝 0) := by
    refine (cs_conj_zero h).congr' (Eventually.of_forall fun X => ?_)
    rw [← spectral_ip_symm]
    simp [ip]
  have hl := ((Complex.continuous_ofReal.tendsto _).comp he.norm).pow 2
  simpa only [nz_gowers_one,Function.comp_apply,norm_zero,Complex.ofReal_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using hl

end
end

                     
section
open Function Finset Filter Topology E396Rank E396Nil
open scoped BigOperators ComplexConjugate

section

                                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.CyclicStep (w : E396Window) (d : ℕ) (P : ℕ → ℕ) [∀ X, NeZero (P X)] : Prop :=
  ∀ φ : Arr fun X => ZMod (P X), Phase φ → CubeApprox w (d+1) (CyclicTest d P) φ →
    ∀ ε : ℝ, 0 < ε → ∃ v, CyclicTest (d+1) P v ∧
      ∀ᶠ X in w.base, err (φ X) (v X) ≤ ε

variable {d : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)] {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CyclicStep.inverse (h : CyclicStep w d P) (hd : 1 ≤ d)
    (hi : Inverse w d (CyclicTest d P)) : Inverse w (d+1) (CyclicTest (d+1) P) := by
  intro f hf hn
  obtain ⟨φ,hφ,hc,ha⟩ := E396Rank.descent hd hf hn (CyclicTest.testClass d P) hi
  by_contra hb
  push Not at hb
  exact hc (near_test_orth hf (h φ hφ ha) hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inverse_of_steps (hd : 1 ≤ d)
    (h : ∀ i, 1 ≤ i → i < d → CyclicStep w i P) :
    Inverse w d (CyclicTest d P) := by
  induction d, hd using Nat.le_induction with
  | base => exact E396Rank.inverse_one w (CyclicTest.const 1 P 1 (by simp))
  | succ i hi ih =>
    exact (h i hi (by omega)).inverse hi (ih (fun j hj hj' => h j hj (by omega)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.finiteInverse_of_steps (w : E396Window) (hd : 1 ≤ d)
    (h : ∀ (P : ℕ → ℕ) [∀ X, NeZero (P X)],
      (∀ X, (P X).Prime) → Tendsto P w.base atTop →
      ∀ i, 1 ≤ i → i < d → CyclicStep w i P) :
    FiniteInverse d :=
  finiteInverse_of_cyclic w (fun P _ hp ht => inverse_of_steps hd (h P hp ht))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.finiteInverse_one (w : E396Window) : FiniteInverse 1 :=
  finiteInverse_of_steps w le_rfl (fun _ _ _ _ _ hi hi' => (hi.not_gt hi').elim)

end
end

                   
section
open Finset Topology Function

section

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (u : Finset ι) (z : X → ι → Y)

                                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_separated : Subalgebra ℝ C(X, ℝ) := {
  carrier := {f | ∃ (J : Type) (_ : Fintype J) (a : J → ℝ) (g : J → ι → C(Y, ℝ)),
    (∀ j i y, |g j i y| ≤ 1) ∧
    ∀ x, f x = ∑ j, a j * ∏ i ∈ u, g j i (z x i)}
  algebraMap_mem' := by
    intro a
    refine ⟨Unit, inferInstance, fun _ => a, fun _ _ => 1,
      fun _ _ _ => by simp, fun x => ?_⟩
    change a = _
    simp
  , add_mem' := by
    rintro f h ⟨J,instJ,a,g,hg,he⟩ ⟨K,instK,b,l,hl,hf⟩
    refine ⟨J ⊕ K, inferInstance, Sum.elim a b, Sum.elim g l, ?_, ?_⟩
    · rintro (j|k)
      · exact hg j
      · exact hl k
    · intro x
      rw [ContinuousMap.add_apply, he, hf, Fintype.sum_sum_type]
      rfl
  mul_mem' := by
    rintro f h ⟨J,instJ,a,g,hg,he⟩ ⟨K,instK,b,l,hl,hf⟩
    refine ⟨J × K, inferInstance, fun t => a t.1 * b t.2,
      fun t i => g t.1 i * l t.2 i, ?_, ?_⟩
    · intro t i y
      rw [ContinuousMap.mul_apply, abs_mul]
      simpa only [one_mul] using mul_le_mul (hg t.1 i y) (hl t.2 i y) (abs_nonneg _) zero_le_one
    · intro x
      rw [ContinuousMap.mul_apply, he, hf, Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [ContinuousMap.mul_apply, prod_mul_distrib]
      ring
}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_separated_eval (hz : ∀ i, Continuous fun x => z x i) {i : ι} (hi : i ∈ u)
    (g : C(Y, ℝ)) (hg : ∀ y, |g y| ≤ 1) :
    (⟨fun x => g (z x i), g.continuous.comp (hz i)⟩ : C(X, ℝ)) ∈ e396_separated u z := by
  classical
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ j => if j = i then g else 1, ?_, ?_⟩
  · intro j k y
    dsimp only
    split
    · exact hg _
    · simp
  · intro x
    simp only [Fintype.sum_unique, one_mul, ContinuousMap.coe_mk]
    rw [prod_eq_single_of_mem i hi (by intro j _ hj; simp [hj])]
    simp

end
end

                  
section
open Finset Topology Function

section

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space Y]
    (u : Finset ι) (z : X → ι → Y) (hz : ∀ i, Continuous fun x => z x i)
    (hinj : ∀ x x', (∀ i ∈ u, z x i = z x' i) → x = x')

omit [CompactSpace X] in
include hz hinj in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_separated_sep : (e396_separated u z).SeparatesPoints := by
  intro x x' hxx
  have hn := mt (hinj x x') hxx
  push Not at hn
  obtain ⟨i,hi,hne⟩ := hn
  obtain ⟨g,hl,hr,hg⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := Y) (x := z x i)) (isClosed_singleton (x := z x' i))
      (by simpa using hne)
  have hg' (y : Y) : |g y| ≤ 1 := by rw [abs_of_nonneg (hg y).1]; exact (hg y).2
  refine ⟨_, ⟨_, e396_separated_eval u z hz hi g hg', rfl⟩, ?_⟩
  have h₀ : g (z x i) = 0 := hl (Set.mem_singleton _)
  have h₁ : g (z x' i) = 1 := hr (Set.mem_singleton _)
  exact (h₀.trans_ne (zero_ne_one.trans_eq h₁.symm))

include hz hinj in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_separated_approx (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (g : Fin m → ι → C(Y, ℝ)),
      (∀ j i y, |g j i y| ≤ 1) ∧
        ∀ x, |f x - ∑ j, a j * ∏ i ∈ u, g j i (z x i)| < ε := by
  obtain ⟨⟨F,hF⟩,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (e396_separated u z) (e396_separated_sep u z hz hinj)
    f f.continuous ε hε
  obtain ⟨J,instJ,a,g,hg,he⟩ := hF
  let e := (Fintype.equivFin J).symm
  refine ⟨_, a ∘ e, g ∘ e, fun j => hg (e j), fun x => ?_⟩
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun j => a j * ∏ i ∈ u, g j i (z x i)), ← he, abs_sub_comm]
  exact (Real.norm_eq_abs _).symm.trans_lt (h x)

end

section

variable {ι : Type} [Finite ι] (G : E396Nil ι) {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cube_separated (hw : ∀ i, G.w i < k) (R : Finset (Fin k))
    (f : C(G.Space, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (g : Fin m → Finset (Fin k) → C(G.Space, ℝ)),
      (∀ j i x, |g j i x| ≤ 1) ∧ ∀ y ∈ G.cubes k,
      |f (y R) - ∑ j, a j * ∏ S ∈ (univ : Finset (Fin k)).powerset.erase R,
        g j S (y S)| < ε := by
  have := G.instT2
  have := G.instCompact
  have := G.cubes_compact k
  let z : G.cubes k → Finset (Fin k) → G.Space := Subtype.val
  let u := (univ : Finset (Fin k)).powerset.erase R
  have hz (S) : Continuous fun y => z y S :=
    (continuous_apply S).comp continuous_subtype_val
  have hinj (x y) (h : ∀ S ∈ u, z x S = z y S) : x = y := by
    refine Subtype.ext (G.cubes_unique hw x.property y.property R (fun S hs => h S ?_))
    exact mem_erase.mpr ⟨hs, mem_powerset.mpr (subset_univ _)⟩
  let F : C(G.cubes k, ℝ) := ⟨fun y => f (y.val R), f.continuous.comp (hz R)⟩
  obtain ⟨m,a,g,hg,h⟩ := e396_separated_approx u z hz hinj F hε
  exact ⟨m,a,g,hg, fun y hy => h ⟨y,hy⟩⟩

end
end

                      
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_blockIndex (H : ℕ) (z n : ℤ) := (n-z)/(H:ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_blockEdge (H L : ℕ) (z n : ℤ) : ℝ :=
  if e396_blockIndex H z n = e396_blockIndex H z (n+L) then 0 else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_blockFrac (H : ℕ) (z n : ℤ) : ℝ :=
  (((n-z) % H : ℤ):ℝ) / H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockIndex_mono {H : ℕ} (hH : 0 < H) (z : ℤ) : Monotone (e396_blockIndex H z) :=
  fun _ _ h => Int.ediv_le_ediv (by positivity) (sub_le_sub_right h _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockFrac_bound {H : ℕ} (hH : 0 < H) (z n : ℤ) :
    |e396_blockFrac H z n| ≤ 1 := by
  have hp : (0 : ℤ) < H := by exact_mod_cast hH
  have hh : (0 : ℝ) ≤ (((n-z) % H : ℤ):ℝ) := by
    exact_mod_cast Int.emod_nonneg (n-z) hp.ne'
  unfold e396_blockFrac
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Int.emod_lt_of_pos (n-z) hp).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockFrac_eq {H : ℕ} (hH : 0 < H) (z n : ℤ) :
    e396_blockFrac H z n + e396_blockIndex H z n = (n-z : ℝ) / (H : ℝ) := by
  have hm := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv (n-z) H)
  unfold e396_blockFrac e396_blockIndex
  rw [div_add' _ _ _ (by positivity),mul_comm]
  congr 1
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub] using hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockEdge_le {H : ℕ} (hH : 0 < H) (L : ℕ) (z n : ℤ) :
    e396_blockEdge H L z n ≤ (L:ℝ)/H + e396_blockFrac H z n - e396_blockFrac H z (n+L) := by
  have h : e396_blockEdge H L z n ≤
      (e396_blockIndex H z (n+L):ℝ) - (e396_blockIndex H z n:ℝ) := by
    have hu := e396_blockIndex_mono hH z (show n ≤ n+(L:ℤ) by omega)
    unfold e396_blockEdge
    split <;> exact_mod_cast (by omega)
  refine h.trans_eq ?_
  have h₀ := e396_blockFrac_eq hH z n
  have h₁ := e396_blockFrac_eq hH z (n+L)
  rw [Int.cast_add,Int.cast_natCast,add_sub_right_comm,add_div] at h₁
  linarith

variable {w : E396Window} {B H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sqrt (hH : w.superScale H) :
    w.superScale (fun X => Nat.sqrt (H X)) := by
  constructor
  · intro k
    filter_upwards [hH.1 (k*2)] with X hx
    rw [pow_mul,sq] at hx
    exact Nat.le_sqrt.mpr hx
  filter_upwards [hH.2] with X hx
  exact (Nat.pow_le_pow_left (Nat.sqrt_le_self _) _).trans hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.edge_zero (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (k : ℕ) (z : ℕ → ℤ) :
    Tendsto (fun X => w.avg X (e396_blockEdge (H X) (k * Nat.sqrt (H X)) (z X)))
      w.base (𝓝 0) := by
  have hT := hH.sqrt.tendsto
  have hle : ∀ᶠ X in w.base, H X ≤ X :=
    hH.2.mono fun _ hx => (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hx
  have ht := (tendsto_natCast_atTop_atTop.comp hT).const_div_atTop (k:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [hT.eventually (eventually_gt_atTop k), ht.eventually (gt_mem_nhds hp),
    hw.shortStable h H hle _ hp] with X hk he hs
  let L := k * Nat.sqrt (H X)
  let F := e396_blockFrac (H X) (z X)
  have hc : 0 < Nat.sqrt (H X) := (Nat.zero_le k).trans_lt hk
  have hL : L < H X := (Nat.mul_lt_mul_of_pos_right hk hc).trans_le (Nat.sqrt_le _)
  have hpX : 0 < H X := (Nat.zero_le _).trans_lt hL
  have hb := hs (L:ℤ) (mem_Ico.mpr ⟨by positivity,by exact_mod_cast hL⟩) F
    (e396_blockFrac_bound hpX _)
  have hu : (L:ℝ)/(H X) ≤ (k:ℝ)/(Nat.sqrt (H X)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show L * Nat.sqrt (H X) ≤ k * H X from by
      unfold L
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.sqrt_le _))
  have hl : 0 ≤ w.avg X (e396_blockEdge (H X) L (z X)) := by
    refine (map_zero (w.avg X)).symm.le.trans (w.mono X fun n => ?_)
    simp only [Pi.zero_apply,e396_blockEdge]
    split <;> norm_num
  have hu' : w.avg X (e396_blockEdge (H X) L (z X)) ≤
      w.avg X ((fun _ => (L:ℝ)/(H X)) + F - fun n => F (n+L)) :=
    w.mono X fun n => e396_blockEdge_le hpX L (z X) n
  rw [map_sub,map_add,w.const_avg] at hu'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hl]
  refine hu'.trans_lt ?_
  have hh := hu.trans_lt he
  linarith only [hh,(abs_le.mp hb).1]
end

                  
section
open scoped BigOperators
open Finset

variable {k L H m : ℕ} {n z : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockIndex_shift (hH : 0 < H)
    (hi : e396_blockIndex H z n = e396_blockIndex H z (n+↑(k*L)))
    (y : Fin k → Ico (0:ℤ) L) (T : Finset (Fin k)) :
    e396_blockIndex H z (n + ∑ i ∈ T, (y i).val) = e396_blockIndex H z n := by
  have hn : 0 ≤ ∑ i ∈ T, (y i).val :=
    sum_nonneg fun i _ => (mem_Ico.mp (y i).property).1
  have hu : (∑ i ∈ T, (y i).val) ≤ ∑ _ ∈ T, (L:ℤ) :=
    sum_le_sum fun i _ => (mem_Ico.mp (y i).property).2.le
  rw [sum_const,nsmul_eq_mul] at hu
  have hm : (T.card : ℤ) * L ≤ ↑(k*L) := by
    exact_mod_cast Nat.mul_le_mul_right L (show T.card ≤ k by simpa using T.card_le_univ)
  exact le_antisymm ((e396_blockIndex_mono hH z (add_le_add_right (hu.trans hm) n)).trans_eq hi.symm)
    (e396_blockIndex_mono hH z (le_add_of_nonneg_right hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_block_expect {Y : Type} [Fintype Y] [Nonempty Y] (a : Fin m → ℝ)
    (f : Fin m → Y → ℝ) (x δ : ℝ) (he : ∀ y, |x - ∑ j, a j * f j y| ≤ δ) :
    |x - ∑ j, a j * 𝔼 y, f j y| ≤ δ := by
  have h : |𝔼 y, (x - ∑ j, a j * f j y)| ≤ δ :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun y _ => he y)
  rw [expect_sub_distrib,expect_const univ_nonempty,expect_sum_comm] at h
  simp_rw [mul_expect]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_block_dual {x δ : ℝ} (hL : 0 < L)
    (a : Fin m → ℝ) (g : Fin m → Finset (Fin k) → ℤ → ℝ)
    (he : ∀ y : Fin k → Ico (0:ℤ) L,
      |x - ∑ j, a j * ∏ T ∈ (univ : Finset (Fin k)).powerset.erase ∅,
        g j T (n + ∑ i ∈ T, (y i).val)| ≤ δ) :
    |x - ∑ j, a j * e396_interval_dual univ L (g j) n| ≤ δ := by
  have : Nonempty (Ico (0:ℤ) L) := ⟨⟨0,mem_Ico.mpr ⟨le_rfl,by positivity⟩⟩⟩
  exact e396_block_expect a (fun j (y : Fin k → Ico (0:ℤ) L) =>
    ∏ T ∈ (univ : Finset (Fin k)).powerset.erase ∅,
      g j T (n + ∑ i ∈ T, (y i).val)) x δ he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_block_mul [NeZero k] {x δ r : ℝ} (hr : |r| ≤ 1)
    (a : Fin m → ℝ) (q : Fin m → Finset (Fin k) → ℝ)
    (he : |x - ∑ j, a j * ∏ T ∈ (univ : Finset (Fin k)).powerset.erase ∅, q j T| < δ) :
    |r*x - ∑ j, a j * ∏ T ∈ (univ : Finset (Fin k)).powerset.erase ∅,
      (if T = {0} then r else 1) * q j T| ≤ δ := by
  have hm : ({0} : Finset (Fin k)) ∈ (univ : Finset (Fin k)).powerset.erase ∅ := by simp
  have hu := mul_le_mul hr he.le (abs_nonneg _) zero_le_one
  rw [← abs_mul,mul_sub,mul_sum,one_mul] at hu
  simp_rw [prod_mul_distrib,prod_ite_eq_of_mem' _ _ (fun _ => r) hm,mul_left_comm _ r]
  exact hu
end

                    
section
open Filter Topology Finset

variable {w : E396Window} {B H : ℕ → ℕ} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.block_err (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (k : ℕ) (z : ℕ → ℤ)
    {x y : w.A} (hx : w.bounded x) (hy : w.bounded y) (δ : ℝ)
    (he : ∀ᶠ X in w.base, ∀ n : ℤ, e396_blockIndex (H X) (z X) n =
      e396_blockIndex (H X) (z X) (n+↑(k*Nat.sqrt (H X))) → |x.val X n-y.val X n| ≤ δ) :
    w.E ((x-y)^2) ≤ δ^2 := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  have hn := ((hw.edge_zero h hH k z).const_mul ((C+D)^2)).const_add (δ^2)
  rw [mul_zero,add_zero] at hn
  apply le_of_tendsto_of_tendsto (w.limit _) hn
  filter_upwards [he] with X heX
  let L := k * Nat.sqrt (H X)
  refine le_trans (w.mono X (b := (fun _ => δ^2) + (C+D)^2 • e396_blockEdge (H X) L (z X)) ?_) ?_
  · intro n
    change (x.val X n - y.val X n)^2 ≤ δ^2 + (C+D)^2 * e396_blockEdge (H X) L (z X) n
    rw [← sq_abs]
    unfold e396_blockEdge
    split
    · rw [mul_zero,add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) (heX n ‹_›) _
    · rw [mul_one]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hC X n) (hD X n))) _).trans
          (le_add_of_nonneg_left (Erdos389Aux.rootSqNonnegative _))
  rw [map_add,w.const_avg,map_smul,smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.block_to_tests (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) {x : w.A} (hx : w.bounded x)
    (he : ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (a : Fin m → ℝ)
      (g : Fin m → ℕ → Finset (Fin k) → ℤ → ℝ),
      (∀ j X T n, |g j X T n| ≤ 1) ∧ ∀ᶠ X in w.base, ∀ n : ℤ,
        e396_blockIndex (H X) (z X) n = e396_blockIndex (H X) (z X) (n+↑(k*Nat.sqrt (H X))) →
        |x.val X n - ∑ j, a j * e396_interval_dual univ (Nat.sqrt (H X)) (g j X) n| ≤ δ) :
    x ∈ w.tests k w.superScale := by
  refine ⟨hx,?_⟩
  intro ε hε
  obtain ⟨m,a,g,hg,he⟩ := he (Real.sqrt (ε/2)) (by positivity)
  let y (j : Fin m) : w.A :=
    ⟨fun X n => e396_interval_dual univ (Nat.sqrt (H X)) (g j X) n,
      w.bdd (f:=fun X => e396_interval_dual univ (Nat.sqrt (H X)) (g j X)) 1
        (fun X => e396_dual_le_one univ (Nat.sqrt (H X)) (g j X) (hg j X))⟩
  have hy : ∑ j, a j • y j ∈ w.duals k w.superScale := by
    have hm (j : Fin m) : w.Dual k w.superScale (y j) :=
      ⟨univ,fun X => Nat.sqrt (H X),g j,hH.sqrt,hg j,fun _ _ => rfl⟩
    exact (w.duals k w.superScale).sum_mem fun j _ =>
      (w.duals k w.superScale).smul_mem (Algebra.subset_adjoin (hm j)) (a j)
  refine ⟨_,hy,(hw.block_err h hH k z hx (w.duals_bdd _ _ _ hy)
    (Real.sqrt (ε/2)) ?_).trans_lt ?_⟩
  · filter_upwards [he] with X heX n hn
    change |x.val X n - w.ev X n (∑ j, a j • y j)| ≤ _
    rw [map_sum]
    simp_rw [map_smul,smul_eq_mul]
    exact heX n hn
  rw [Real.sq_sqrt (by positivity)]
  exact half_lt_self hε
end

              
section
open Filter Topology Finset

variable {ι : Type} [Finite ι] {G : E396Nil ι} {k : ℕ} [NeZero k]
    {w : E396Window} {B H : ℕ → ℕ} {x : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_piece_of_data (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) (hx : w.bounded x) (hG : ∀ i, G.w i < k)
    (f : C(G.Space, ℝ)) (r : ℕ → ℤ → ℝ) (g : ℕ → ℤ → ℝ → ι → ℝ)
    (hr : ∀ X b, |r X b| ≤ 1) (hg : ∀ X b, G.Seq (g X b))
    (he : ∀ᶠ X in w.base, ∀ b n : ℤ, e396_blockIndex (H X) (z X) n = b →
      x.val X n = r X b * f (G.proj (g X b n))) :
    x ∈ w.tests k w.superScale := by
  apply hw.block_to_tests h hH z hx
  intro δ hδ
  obtain ⟨m,a,q,hq,hsep⟩ := G.cube_separated hG ∅ f hδ
  let Q (j : Fin m) (X : ℕ) (T : Finset (Fin k)) (n : ℤ) : ℝ :=
    (if T = {0} then r X (e396_blockIndex (H X) (z X) n) else 1) *
      q j T (G.proj (g X (e396_blockIndex (H X) (z X) n) n))
  refine ⟨m,a,Q,?_,?_⟩
  · intro j X T n
    unfold Q
    rw [abs_mul]
    refine (mul_le_mul ?_ (hq _ _ _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    split
    · exact hr _ _
    simp
  filter_upwards [he,hH.tendsto.eventually (eventually_gt_atTop 0),
    hH.sqrt.tendsto.eventually (eventually_gt_atTop 0)] with X heX hp hL n hi
  refine e396_block_dual hL a (fun j => Q j X) ?_
  intro y
  let b := e396_blockIndex (H X) (z X) n
  let Y : Finset (Fin k) → G.Space :=
    fun T => G.proj (g X b ((n + ∑ i ∈ T, (y i).val : ℤ):ℝ))
  have hs := hsep Y ((hg X b).int_cube n (fun i => (y i).val))
  rw [show Y ∅ = G.proj (g X b n) by simp [Y]] at hs
  rw [heX b n rfl]
  unfold Q
  simp_rw [e396_blockIndex_shift hp hi y]
  exact e396_block_mul (hr X b) a (fun j T => q j T (Y T)) hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_piece (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) (hx : w.bounded x) (hG : ∀ i, G.w i < k)
    (f : C(G.Space, ℝ))
    (he : ∀ᶠ X in w.base, ∀ b : ℤ, ∃ (r : ℝ) (g : ℝ → ι → ℝ),
      |r| ≤ 1 ∧ G.Seq g ∧ ∀ n : ℤ, e396_blockIndex (H X) (z X) n = b →
        x.val X n = r * f (G.proj (g n))) :
    x ∈ w.tests k w.superScale := by
  classical
  let P (X : ℕ) := ∀ b : ℤ, ∃ (r : ℝ) (g : ℝ → ι → ℝ),
    |r| ≤ 1 ∧ G.Seq g ∧ ∀ n : ℤ, e396_blockIndex (H X) (z X) n = b →
      x.val X n = r * f (G.proj (g n))
  have hall (X : ℕ) (b : ℤ) : ∃ (r : ℝ) (g : ℝ → ι → ℝ),
      |r| ≤ 1 ∧ G.Seq g ∧ (P X → ∀ n : ℤ, e396_blockIndex (H X) (z X) n = b →
        x.val X n = r * f (G.proj (g n))) := by
    by_cases h : P X
    · obtain ⟨r,g,hr,hg,he⟩ := h b
      exact ⟨r,g,hr,hg,fun _ => he⟩
    exact ⟨0,fun _ => 0,by simp,G.seq_const 0,fun h' => (h h').elim⟩
  choose r g hr hg hp using hall
  exact hw.nil_piece_of_data h hH z hx hG f r g hr hg (he.mono fun X hX b => hp X b hX)
end

             
section
open Filter E396Nil

variable {k : ℕ} [NeZero k] {w : E396Window} {B H : ℕ → ℕ} {x : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_masked (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) (hx : w.bounded x) (L : List (Model k))
    (he : ∀ᶠ X in w.base, ∀ b : ℤ,
      (∀ n : ℤ, e396_blockIndex (H X) (z X) n = b → x.val X n = 0) ∨
      ∃ M ∈ L, ∃ (g : M.Path) (r : ℝ), |r| ≤ 1 ∧ ∀ n : ℤ,
        e396_blockIndex (H X) (z X) n = b → x.val X n = r * M.eval g n) :
    x ∈ w.tests k w.superScale := by
  classical
  induction L generalizing x with
  | nil =>
    let := (Model.zero k).finite
    apply hw.nil_piece h hH z hx (Model.zero k).weight 0
    filter_upwards [he] with X heX b
    have hh := heX b
    simp only [List.not_mem_nil,false_and,exists_false,or_false] at hh
    exact ⟨0,fun _ => 0,by simp,(Model.zero k).G.seq_const 0,
      fun n hn => (hh n hn).trans (MulZeroClass.zero_mul _).symm⟩
  | cons M L ih =>
    let P (X : ℕ) (b : ℤ) := ∃ (g : M.Path) (r : ℝ), |r| ≤ 1 ∧ ∀ n : ℤ,
      e396_blockIndex (H X) (z X) n = b → x.val X n = r * M.eval g n
    let y₀ (X : ℕ) (n : ℤ) :=
      if P X (e396_blockIndex (H X) (z X) n) then x.val X n else 0
    obtain ⟨C,hC⟩ := hx
    have hp := (abs_nonneg _).trans (hC 0 0)
    have hy₀ (X : ℕ) (n : ℤ) : |y₀ X n| ≤ C := by
      unfold y₀
      split
      · exact hC X n
      simpa using hp
    let y : w.A := ⟨y₀,w.bdd C hy₀⟩
    have hy : y ∈ w.tests k w.superScale := by
      let := M.finite
      apply hw.nil_piece h hH z ⟨C,hy₀⟩ M.weight ⟨M.F,M.cont⟩
      refine Eventually.of_forall fun X b => ?_
      by_cases h : P X b
      · obtain ⟨g,r,hr,he⟩ := h
        refine ⟨r,g.val,hr,g.property,fun n hn => ?_⟩
        have hP : P X b := ⟨g,r,hr,he⟩
        exact (ite_eq_left (hn.symm ▸ hP : P X (e396_blockIndex (H X) (z X) n))).trans (he n hn)
      refine ⟨0,fun _ => 0,by simp,M.G.seq_const 0,fun n hn => ?_⟩
      exact (ite_eq_right (hn.symm ▸ h : ¬ P X (e396_blockIndex (H X) (z X) n))).trans
        (MulZeroClass.zero_mul _).symm
    have hxy : w.bounded (x-y) :=
      ⟨C+C,fun X n => (abs_sub _ _).trans (add_le_add (hC X n) (hy₀ X n))⟩
    have hr : x-y ∈ w.tests k w.superScale := by
      apply ih hxy
      filter_upwards [he] with X heX b
      by_cases h : P X b
      · left
        intro n hn
        change x.val X n - y₀ X n = 0
        simp [y₀,hn,h]
      have hs (n : ℤ) (hn : e396_blockIndex (H X) (z X) n = b) :
          (x-y).val X n = x.val X n := by
        change x.val X n - y₀ X n = x.val X n
        simp [y₀,hn,h]
      rcases heX b with hzero | ⟨N,hN,g,r,hr,hpath⟩
      · exact Or.inl (fun n hn => (hs n hn).trans (hzero n hn))
      rcases List.mem_cons.mp hN with rfl | hN
      · exact (h ⟨g,r,hr,hpath⟩).elim
      exact Or.inr ⟨N,hN,g,r,hr,fun n hn => (hs n hn).trans (hpath n hn)⟩
    simpa only [sub_add_cancel] using (w.tests k w.superScale).add_mem hr hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_list (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) (hx : w.bounded x) (L : List (Model k))
    (he : ∀ᶠ X in w.base, ∀ b : ℤ, ∃ M ∈ L, ∃ g : M.Path, ∀ n : ℤ,
      e396_blockIndex (H X) (z X) n = b → x.val X n = M.eval g n) :
    x ∈ w.tests k w.superScale := by
  apply hw.nil_masked h hH z hx L
  filter_upwards [he] with X heX b
  obtain ⟨M,hM,g,hg⟩ := heX b
  exact Or.inr ⟨M,hM,g,1,by simp,fun n hn => (hg n hn).trans (one_mul _).symm⟩
end

                 
section
open Filter Finset E396Nil
open scoped BigOperators ComplexConjugate
noncomputable section

variable {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gowers_real {A : Type} [Fintype A] [AddCommGroup A]
    (d : ℕ) (f : A → ℝ) :
    E396Rank.gowers d (fun x => (f x : ℂ)) =
      ((𝔼 x, 𝔼 h : Fin d → A, ∏ T ∈ (univ : Finset (Fin d)).powerset,
        f (x + ∑ i ∈ T, h i) : ℝ) : ℂ) := by
  have he (m : ℕ) (r : ℝ) : E396Rank.sign m (r : ℂ) = r := by
    unfold E396Rank.sign
    split <;> simp
  simp only [E396Rank.gowers, E396Rank.cube, he, E396Rank.corner, powerset_univ,
    Complex.ofReal_expect, Complex.ofReal_prod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.shift_expect (u : ℤ) (h : ℕ) (f : ℤ → ℝ) :
    (𝔼 x ∈ Ico u (u+h), f x) = 𝔼 x ∈ Ico (0 : ℤ) h, f (u+x) := by
  refine expect_bij (fun x _ => x-u) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_Ico] at *
    omega
  · intro x _; simp
  · intro x _ y _ he
    omega
  · intro x hx
    simp only [mem_Ico] at hx
    exact ⟨u+x, by simp only [mem_Ico]; omega, by omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cyclic_gowers (d p h : ℕ) [NeZero p] (hh : 0 < h) (hm : 2*h ≤ p)
    (f : ℤ → ℝ) :
    ‖E396Rank.gowers d (fun x => (e396_cyclic_ext p (Ico (0 : ℤ) h) f x : ℂ))‖ =
      |((h : ℝ) / p)^(d+1) * e396_interval_cube (Fin d)
        (Ico (0 : ℤ) h) (fun _ => f)| := by
  rw [gowers_real, Complex.norm_real, Real.norm_eq_abs]
  have he := e396_cube_cyclic_interval (ι := Fin d) p h 0 hh hm (fun _ => f)
  rw [zero_add, Fintype.card_fin] at he
  rw [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cyclic_test (p h : ℕ) [NeZero p] (hh : 0 < h) (hm : 2*h ≤ p)
    (f : ℤ → ℝ) (M : Model d) (g : M.Path) :
    (𝔼 x, e396_cyclic_ext p (Ico (0 : ℤ) h) f x * M.eval g x.val) =
      (h : ℝ) / p * 𝔼 x ∈ Ico (0 : ℤ) h, f x * M.eval g x := by
  rw [e396_cyclic_test p _ ⟨0, by simp [hh]⟩ f (fun x => M.eval g x.val)]
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
  congr 1
  apply expect_congr rfl
  intro x hx
  simp only [mem_Ico] at hx
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hx.1 (by omega)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FiniteInverse.interval (hI : FiniteInverse d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : List (Model d), ∀ᶠ h : ℕ in atTop,
      ∀ (u : ℤ) (f : ℤ → ℝ), (∀ x, |f x| ≤ 1) →
        δ ≤ e396_interval_cube (Fin d) (Ico u (u+h)) (fun _ => f) →
        ∃ M ∈ L, ∃ g : M.Path, ρ ≤ 𝔼 x ∈ Ico u (u+h), f x * M.eval g x := by
  obtain ⟨ρ, hρ, L, hs⟩ := hI ((1/4)^(d+1) * δ) (by positivity)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hs
  refine ⟨ρ,hρ,L,?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with h hh hpos
  intro u f hf hcube
  obtain ⟨p,hp,hsmall,hlarge⟩ := Nat.exists_prime_lt_and_le_two_mul (2*h) (by positivity)
  let : NeZero p := ⟨hp.ne_zero⟩
  let F : ℤ → ℝ := fun x => f (u+x)
  let A := e396_cyclic_ext p (Ico (0 : ℤ) h) F
  have ha (x) : |A x| ≤ 1 := by
    have := e396_cyclic_ext_bound p h 0 hsmall.le F (fun _ => hf _) x
    simpa only [zero_add] using this
  have hpu : (1:ℝ) / 4 ≤ (h:ℝ) / p := by
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp.pos)]
    have he : (p:ℝ) ≤ 2*(2*h : ℝ) := by exact_mod_cast hlarge
    linarith
  have hpl : (h:ℝ) / p ≤ 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hp.pos), one_mul]
    exact_mod_cast (show h ≤ p by omega)
  rw [e396_interval_cube_transport (Equiv.refl _) u h f] at hcube
  have hc : (1/4)^(d+1) * δ ≤ ‖E396Rank.gowers d (fun x => (A x : ℂ))‖ := by
    rw [cyclic_gowers d p h hpos hsmall.le F]
    exact (mul_le_mul (pow_le_pow_left₀ (by norm_num) hpu (d+1)) hcube hδ.le
      (by positivity)).trans (le_abs_self _)
  obtain ⟨M, hM, g, hg⟩ := hm p (by omega) hp A ha hc
  rw [cyclic_test p h hpos hsmall.le F M g] at hg
  refine ⟨M,hM,M.shift g (-u),?_⟩
  rw [shift_expect u h]
  simp only [Model.eval_shift, add_right_comm u _ (-u), add_neg_cancel, zero_add]
  have he : 0 ≤ 𝔼 x ∈ Ico (0 : ℤ) h, F x * M.eval g x :=
    nonneg_of_mul_nonneg_right (hρ.le.trans hg) (by linarith)
  exact hg.trans (mul_le_of_le_one_left he hpl)
end
end

               
section
open Finset E396Nil
open scoped BigOperators
noncomputable section

variable {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.menu (L : List (Model d)) (ρ : ℝ) : ℕ → List (Model d)
  | 0 => [Model.zero d]
  | k+1 =>
    let B := menu L ρ k
    B ++ B.flatMap (fun M => (M.neg :: L).map (fun N => M.step N ρ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.menu_mono {L : List (Model d)} {ρ : ℝ} {M : Model d} {k : ℕ}
    (hm : M ∈ menu L ρ k) : M ∈ menu L ρ (k+1) := by
  rw [menu]
  exact List.mem_append_left _ hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.menu_step {L : List (Model d)} {ρ : ℝ} {M N : Model d} {k : ℕ}
    (hm : M ∈ menu L ρ k) (hn : N ∈ M.neg :: L) : M.step N ρ ∈ menu L ρ (k+1) := by
  rw [menu]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨M,hm,List.mem_map.mpr ⟨N,hn,rfl⟩⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.sqError (I : Finset ℤ) (D z : ℤ → ℝ) := 𝔼 x ∈ I, (D x - z x)^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.sqError_step {I : Finset ℤ} (hI : I.Nonempty)
    {D : ℤ → ℝ} (hD : ∀ x, |D x| ≤ 1) (M N : Model d) (g : M.Path) (h : N.Path)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hgain : ρ ≤ 𝔼 x ∈ I, ((D x - M.eval g x) / 2) * N.eval h x) :
    sqError I D ((M.step N ρ).eval (M.stepPath N ρ g h)) ≤ sqError I D (M.eval g) - ρ^2 := by
  have he (x : ℤ) :
      (D x - (M.step N ρ).eval (M.stepPath N ρ g h) x)^2 ≤
        (D x - M.eval g x)^2 - (4*ρ)*(((D x-M.eval g x)/2)*N.eval h x) + ρ^2 := by
    rw [Model.eval_step]
    apply (clip_sq (hD x) _).trans
    have hh : (N.eval h x)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (N.eval_bound h x) 2
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)]
  unfold sqError
  apply (expect_le_expect (s := I) (fun x _ => he x)).trans
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const hI]
  nlinarith only [mul_le_mul_of_nonneg_left hgain hρ.le, sq_nonneg ρ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.EnergyDetect (I : Finset ℤ) (D : ℤ → ℝ) (ε ρ : ℝ) (L : List (Model d)) :=
  ∀ f : ℤ → ℝ, (∀ x, |f x| ≤ 1) → ε / 4 ≤ 𝔼 x ∈ I, f x * D x →
    ∃ M ∈ L, ∃ g : M.Path, ρ ≤ 𝔼 x ∈ I, f x * M.eval g x

variable {I : Finset ℤ} {D : ℤ → ℝ} {ε ρ : ℝ} {L : List (Model d)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.EnergyDetect.gain (h : EnergyDetect I D ε ρ L) (hD : ∀ x, |D x| ≤ 1)
    (hρ : ρ ≤ ε / 4) (M : Model d) (g : M.Path) (herr : ε < sqError I D (M.eval g)) :
    ∃ N ∈ M.neg :: L, ∃ u : N.Path, ρ ≤ 𝔼 x ∈ I, ((D x - M.eval g x) / 2) * N.eval u x := by
  let f (x : ℤ) := (D x - M.eval g x)/2
  have hf (x : ℤ) : |f x| ≤ 1 := by
    rw [show f x = _ from rfl, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((abs_sub _ _).trans (by linarith [hD x, M.eval_bound g x]))
  by_cases ha : ε / 4 ≤ 𝔼 x ∈ I, f x * D x
  · obtain ⟨N,hN,u,hu⟩ := h f hf ha
    exact ⟨N,List.mem_cons_of_mem _ hN,u,hu⟩
  refine ⟨M.neg,List.mem_cons_self,g,?_⟩
  have he : sqError I D (M.eval g) =
      2 * ((𝔼 x ∈ I, f x * D x) + 𝔼 x ∈ I, f x * M.neg.eval g x) := by
    rw [sqError, ← expect_add_distrib, mul_expect]
    apply expect_congr rfl
    intro x _
    rw [Model.eval_neg]
    unfold f
    ring
  change ρ ≤ 𝔼 x ∈ I, f x * M.neg.eval g x
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.EnergyDetect.iterate (h : EnergyDetect I D ε ρ L) (hI : I.Nonempty)
    (hD : ∀ x, |D x| ≤ 1) (hr : 0 < ρ) (hr' : ρ ≤ ε / 4) (k : ℕ) :
    ∃ M ∈ menu L ρ k, ∃ g : M.Path,
      sqError I D (M.eval g) ≤ ε ∨ sqError I D (M.eval g) ≤ 1 - k * ρ^2 := by
  induction k with
  | zero =>
    refine ⟨Model.zero d,by simp [menu],Model.zeroPath d,Or.inr ?_⟩
    rw [Nat.cast_zero, show (0:ℝ) * ρ^2 = 0 by ring, sub_zero, sqError]
    apply expect_le hI
    intro x _
    rw [Model.eval_zero, sub_zero]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  | succ k ih =>
    obtain ⟨M,hm,g,hg⟩ := ih
    rcases le_or_gt (sqError I D (M.eval g)) ε with ha|ha
    · exact ⟨M,menu_mono hm,g,Or.inl ha⟩
    obtain ⟨N,hn,u,hu⟩ := h.gain hD hr' M g ha
    refine ⟨M.step N ρ, menu_step hm hn, M.stepPath N ρ g u, Or.inr ?_⟩
    apply (sqError_step hI hD M N g u hr hu).trans
    rw [Nat.cast_succ]
    linarith [hg.resolve_left (not_le_of_gt ha)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.EnergyDetect.approx (h : EnergyDetect I D ε ρ L) (hI : I.Nonempty)
    (hD : ∀ x, |D x| ≤ 1) (hr : 0 < ρ) (hr' : ρ ≤ ε / 4) {k : ℕ}
    (hk : 1 < (k : ℝ)*ρ^2) :
    ∃ M ∈ menu L ρ k, ∃ g : M.Path, (𝔼 x ∈ I, (D x - M.eval g x)^2) ≤ ε := by
  obtain ⟨M, hm, g, hg⟩ := h.iterate hI hD hr hr' k
  refine ⟨M, hm, g, ?_⟩
  change sqError I D (M.eval g) ≤ ε
  exact hg.elim id fun hu => hu.trans (by linarith)
end
end

               
section
open Filter Finset E396Nil
open scoped BigOperators
noncomputable section

variable {d : ℕ} {κ : Type*} [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.detectLevel (d m : ℕ) (ε : ℝ) :=
  let c := (2 * ((d : ℝ) + 1))⁻¹
  (c * ((c ^ d) ^ m * (ε/8))) ^ (2 ^ d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.detectLevel_pos (d m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < detectLevel d m ε := by
  unfold detectLevel
  dsimp only
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.word_level (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) {h : ℕ} (hh : 0 < h)
    (u : ℤ) (s : κ → Finset (Fin d)) (L : κ → ℕ) (hL : ∀ j, 0 < L j)
    (g : κ → Finset (Fin d) → ℤ → ℝ)
    (hg : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1)
    (hsmall : (∑ j, (d:ℝ) * (2 * h / L j)) ≤ ε / 8)
    (f : ℤ → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcorr : ε / 4 ≤ 𝔼 x ∈ Ico u (u+h),
      f x * ∏ j, e396_interval_dual (s j) (L j) (g j) x) :
    detectLevel d (Fintype.card κ) ε ≤
      e396_interval_cube (Fin d) (Ico u (u+h)) (fun _ => f) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let c := (2 * ((d : ℝ) + 1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := by
    unfold c
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  let D := fun x => ∏ j, e396_interval_dual (s j) (L j) (g j) x
  let δ := ∑ j, (d:ℝ) * (2 * h / L j)
  let I := Ico u (u+h)
  have he : ε/8 ≤ max 0 (|(𝔼 x ∈ I, f x * D x)| - δ * (𝔼 x ∈ I, |f x|)) := by
    apply le_max_of_le_right
    have hm : (𝔼 x ∈ I, |f x|) ≤ 1 := expect_le ⟨u,by simp [I,hh]⟩ (fun x _ => hf x)
    have hδ : 0 ≤ δ := by unfold δ; positivity
    have he := mul_le_of_le_one_right hδ hm
    have hco : ε/4 ≤ |(𝔼 x ∈ I, f x * D x)| := hcorr.trans (le_abs_self _)
    change δ ≤ ε/8 at hsmall
    linarith
  have hu := e396_interval_dual_product_arbitrary h u hh s L hL f g hg
  simp only [Fintype.card_fin] at hu
  have hm : detectLevel d (Fintype.card κ) ε ≤
      c^(d+1) * e396_interval_cube (Fin d) I (fun _ => f) :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (show 0 ≤ (c^d)^Fintype.card κ by positivity)) hc.le) _).trans hu
  have hn := nonneg_of_mul_nonneg_right ((detectLevel_pos _ _ hε).le.trans hm) (by positivity)
  exact hm.trans (mul_le_of_le_one_left hn (pow_le_one₀ hc.le hc'))

                                                                           
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FiniteInverse.approx (hI : FiniteInverse d) (hd : 2 ≤ d)
    (κ : Type*) [Fintype κ] (ε : ℝ) (hε : 0 < ε) :
    ∃ B : List (Model d), ∀ᶠ h : ℕ in atTop,
      ∀ (u : ℤ) (s : κ → Finset (Fin d)) (L : κ → ℕ),
      (∀ j, 0 < L j) → ∀ g : κ → Finset (Fin d) → ℤ → ℝ,
      (∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ z, |g j T z| ≤ 1) →
      (∑ j, (d:ℝ) * (2 * h / L j)) ≤ ε / 8 →
      ∃ M ∈ B, ∃ a : M.Path, (𝔼 x ∈ Ico u (u+h),
        ((∏ j, e396_interval_dual (s j) (L j) (g j) x) - M.eval a x)^2) ≤ ε := by
  obtain ⟨σ,hσ,A,ha⟩ := hI.interval _ (detectLevel_pos d (Fintype.card κ) hε)
  let ρ := min σ (ε/4)
  have hr : 0 < ρ := lt_min hσ (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ρ^2)
  have hk' : 1 < (k:ℝ)*ρ^2 := (div_lt_iff₀ (by positivity : 0 < ρ^2)).mp hk
  refine ⟨menu A ρ k,?_⟩
  filter_upwards [ha, eventually_gt_atTop 0] with h hh hpos
  intro u s L hL g hg hsmall
  let D := fun x => ∏ j, e396_interval_dual (s j) (L j) (g j) x
  have hD (x : ℤ) : |D x| ≤ 1 := by
    unfold D
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun j _ => e396_interval_dual_bound (s j) (L j) (hL j) (g j) (hg j) x)
  have he : EnergyDetect (Ico u (u+h)) D ε ρ A := by
    intro f hf hc
    obtain ⟨M,hm,a,hn⟩ := hh u f hf (word_level hd hε hpos u s L hL g hg hsmall f hf hc)
    exact ⟨M,hm,a,(min_le_left _ _).trans hn⟩
  exact he.approx ⟨u,by simp [hpos]⟩ hD hr (min_le_right _ _) hk'
end
end

               
section
open Filter Finset E396Nil
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.blockNil (w : E396Window) (d : ℕ) (H : ℕ → ℕ) (z : ℕ → ℤ)
    (x : w.A) : Prop :=
  ∃ L : List (Model d), ∀ᶠ X in w.base, ∀ b : ℤ, ∃ M ∈ L, ∃ g : M.Path, ∀ n : ℤ,
    e396_blockIndex (H X) (z X) n = b → x.val X n = M.eval g n

variable {w : E396Window} {d : ℕ} {B H : ℕ → ℕ} {z : ℕ → ℤ} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockNil.test [NeZero d] (hx : w.blockNil d H z x)
    (hw : w.harmonic B) (h : lowDigitLong id B) (hH : w.superScale H) (hb : w.bounded x) :
    x ∈ w.tests d w.superScale := by
  obtain ⟨L,hL⟩ := hx
  exact hw.nil_list h hH z hb L hL

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_blockIndex_eq_iff {h : ℕ} (hh : 0 < h) (z n b : ℤ) :
    e396_blockIndex h z n = b ↔ n ∈ Ico (z+b*(h:ℤ)) (z+b*(h:ℤ)+h) := by
  rw [e396_blockIndex, Int.ediv_eq_iff_of_pos (by positivity), mem_Ico]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_two_blocks {h : ℕ} (hh : 0 < h) (z : ℤ) (f : ℤ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (ε : ℝ)
    (he : ∀ b : ℤ, (𝔼 n ∈ Ico (z+b*(h:ℤ)) (z+b*(h:ℤ)+h), f n) ≤ ε) (n : ℤ) :
    (𝔼 t ∈ Ico (0:ℤ) h, f (n+t)) ≤ 2*ε := by
  let b := e396_blockIndex h z n
  let a := z + b*(h:ℤ)
  obtain ⟨hl,hu⟩ := mem_Ico.mp ((e396_blockIndex_eq_iff hh z n b).mp rfl)
  change a ≤ n at hl
  change n < a+h at hu
  have he₁ : (𝔼 n ∈ Ico a (a+h), f n) ≤ ε := he b
  have he₂ := he (b+1)
  rw [show z+(b+1)*(h:ℤ) = a+h by unfold a; ring] at he₂
  rw [← shift_expect n h f]
  simp only [expect_eq_sum_div_card, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    at he₁ he₂ ⊢
  have hs : ∑ i ∈ Ico n (n+h), f i ≤ ∑ i ∈ Ico a (a+h+h), f i := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
    intro i hi
    simp only [mem_Ico] at *
    omega
  rw [← Ico_union_Ico_eq_Ico (show a ≤ a+h by omega) (show a+h ≤ a+h+h by omega),
    sum_union (Ico_disjoint_Ico_consecutive _ _ _)] at hs
  exact (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (h:ℝ))).trans
    (by rw [add_div, two_mul]; exact add_le_add he₁ he₂)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_block_error (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) (x y : w.A) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ᶠ X in w.base, ∀ b : ℤ, let u := z X + b*(H X:ℤ)
      (𝔼 n ∈ Ico u (u+H X), (x.val X n - y.val X n)^2) ≤ ε) :
    w.E ((x-y)^2) ≤ 2*ε := by
  have hpos := hH.tendsto.eventually (eventually_gt_atTop 0)
  have hle : ∀ᶠ X in w.base, H X ≤ X :=
    hH.2.mono fun _ hx => (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hx
  apply le_of_tendsto (hw.slide_limit h hpos hle ((x-y)^2))
  filter_upwards [he,hpos] with X heX hp
  refine le_trans (w.mono X (b := fun _ => 2*ε) ?_) (w.const_avg X (2*ε)).le
  intro n
  by_cases hn : n + H X ≤ B X
  · simp only [ite_eq_left hn]
    exact e396_two_blocks hp (z X) (fun n => (x.val X n - y.val X n)^2)
      (fun _ => Erdos389Aux.rootSqNonnegative _) ε (heX) n
  · simp only [ite_eq_right hn,expect_const (show (Ico (0:ℤ) (H X)).Nonempty from ⟨0,by simp [hp]⟩)]
    positivity


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.block_select (hw : w.harmonic B) (h : lowDigitLong id B)
    (hH : w.superScale H) (z : ℕ → ℤ) (x : w.A) {ε : ℝ} (hε : 0 < ε)
    (L : List (Model d)) (he : ∀ᶠ X in w.base, ∀ u : ℤ, ∃ M ∈ L, ∃ g : M.Path,
      (𝔼 n ∈ Ico u (u+H X), (x.val X n - M.eval g n)^2) ≤ ε) :
    ∃ y : w.A, (∀ X n, |y.val X n| ≤ 1) ∧ w.blockNil d H z y ∧
      w.E ((x-y)^2) ≤ 2*ε := by
  classical
  let A (X : ℕ) (u : ℤ) (f : ℤ → ℝ) : Prop :=
    (∃ M ∈ L, ∃ g : M.Path, f = M.eval g) ∧
    (𝔼 n ∈ Ico u (u+H X), (x.val X n - f n)^2) ≤ ε
  have hh (X : ℕ) (u : ℤ) : ∃ f : ℤ → ℝ,
      (∀ n, |f n| ≤ 1) ∧ ((∃ a, A X u a) → A X u f) := by
    by_cases h : ∃ a, A X u a
    · obtain ⟨a,ha⟩ := h
      refine ⟨a,?_,fun _ => ha⟩
      obtain ⟨M,_,g,rfl⟩ := ha.1
      exact M.eval_bound g
    · exact ⟨0,fun _ => by simp, fun t => (h t).elim⟩
  choose f hf hA using hh
  let u := fun (X : ℕ) (b : ℤ) => z X + b*(H X:ℤ)
  let a := fun X n => f X (u X (e396_blockIndex (H X) (z X) n)) n
  have ha (X n) : |a X n| ≤ 1 := hf X _ _
  let y : w.A := ⟨a,w.bdd 1 ha⟩
  have hgood : ∀ᶠ X in w.base, ∀ b, A X (u X b) (f X (u X b)) := by
    filter_upwards [he] with X heX b
    apply hA
    obtain ⟨M,hM,g,hg⟩ := heX (u X b)
    exact ⟨M.eval g,⟨M,hM,g,rfl⟩,hg⟩
  have hy (X : ℕ) (b n : ℤ) (hn : e396_blockIndex (H X) (z X) n = b) :
      y.val X n = f X (u X b) n := by
    change a X n = _
    unfold a
    rw [hn]
  refine ⟨y,ha,⟨L,?_⟩,hw.nil_block_error h hH z x y hε ?_⟩
  · filter_upwards [hgood] with X hhX b
    obtain ⟨M,hM,g,hg⟩ := (hhX b).1
    exact ⟨M,hM,g,fun n hn => (hy X b n hn).trans (congrFun hg n)⟩
  · filter_upwards [hgood,hH.tendsto.eventually (eventually_gt_atTop 0)] with X hhX hp b
    refine le_trans (le_of_eq ?_) (hhX b).2
    apply expect_congr rfl
    intro n hn
    rw [hy X b n ((e396_blockIndex_eq_iff hp (z X) n b).mpr hn)]
end
end

               
section
open Filter Finset E396Nil
open scoped BigOperators
noncomputable section

variable {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.combine (M N : Model d) (F : ℝ × ℝ → ℝ)
    (hc : Continuous F) (hb : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |F (a,b)| ≤ 1) :
    Model d where
  ι := M.ι ⊕ N.ι
  finite := by letI := M.finite; letI := N.finite; infer_instance
  G := M.G.prod N.G
  weight := prod_weight M.weight N.weight
  F := fun q => F (M.F (M.G.prodFst N.G q), N.F (M.G.prodSnd N.G q))
  cont := hc.comp ((M.cont.comp (M.G.continuous_prodFst N.G)).prodMk
    (N.cont.comp (M.G.continuous_prodSnd N.G)))
  bound := fun _ => hb _ _ (M.bound _) (N.bound _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.eval_combine (M N : Model d) (F : ℝ × ℝ → ℝ)
    (hc : Continuous F) (hb : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |F (a,b)| ≤ 1)
    (g : M.Path) (h : N.Path) (x : ℤ) :
    (M.combine N F hc hb).eval (M.stepPath N 1 g h) x = F (M.eval g x,N.eval h x) := rfl

variable {w : E396Window} {H : ℕ → ℕ} {z : ℕ → ℤ} {x y t : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockNil.combine (hx : w.blockNil d H z x) (hy : w.blockNil d H z y)
    (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    (hb : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |F (a,b)| ≤ 1)
    (ht : ∀ X n, t.val X n = F (x.val X n, y.val X n)) :
    w.blockNil d H z t := by
  obtain ⟨L,hL⟩ := hx
  obtain ⟨K,hK⟩ := hy
  refine ⟨L.flatMap (fun M => K.map (fun N => M.combine N F hc hb)),?_⟩
  filter_upwards [hL,hK] with X hxX hyX b
  obtain ⟨M,hM,g,hg⟩ := hxX b
  obtain ⟨N,hN,h,hh⟩ := hyX b
  refine ⟨M.combine N F hc hb, List.mem_flatMap.mpr
    ⟨M,hM,List.mem_map.mpr ⟨N,hN,rfl⟩⟩, M.stepPath N 1 g h, ?_⟩
  intro n hn
  rw [ht, hg n hn, hh n hn, Model.eval_combine]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.nilApprox (w : E396Window) (d : ℕ) (H : ℕ → ℕ) (z : ℕ → ℤ)
    (x : w.A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℝ) (y : w.A), (∀ X n, |y.val X n| ≤ 1) ∧
    w.blockNil d H z y ∧ w.E ((x-a • y)^2) < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nilApprox.zero (w : E396Window) (d : ℕ) (H : ℕ → ℕ) (z : ℕ → ℤ) :
    w.nilApprox d H z 0 := by
  intro ε hε
  refine ⟨1,0,fun _ _ => by simp,⟨[Model.zero d],?_⟩,by simpa using hε⟩
  exact Eventually.of_forall fun _ _ =>
    ⟨Model.zero d,by simp,Model.zeroPath d,fun _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nilApprox.smul (hx : w.nilApprox d H z x) (c : ℝ) :
    w.nilApprox d H z (c • x) := by
  intro ε hε
  obtain ⟨a,u,hu,hn,he⟩ := hx (ε/(c^2+1)) (by positivity)
  refine ⟨c*a,u,hu,hn,?_⟩
  rw [← smul_smul, ← smul_sub, smul_pow, map_smul, smul_eq_mul]
  nlinarith only [(lt_div_iff₀ (by positivity : 0 < c^2+1)).mp he, w.E_sq (x-a • u)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nilApprox.add (hx : w.nilApprox d H z x) (hy : w.nilApprox d H z y) :
    w.nilApprox d H z (x+y) := by
  intro ε hε
  obtain ⟨a,u,hu,hn,he⟩ := hx (ε/4) (by positivity)
  obtain ⟨b,v,hv,hm,hf⟩ := hy (ε/4) (by positivity)
  let c := |a|+|b|+1
  have hc : 0 < c := by unfold c; positivity
  let F : ℝ × ℝ → ℝ := fun p => (a * p.1 + b * p.2) / c
  have hF (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |F (s,t)| ≤ 1 := by
    change |(a*s+b*t)/c| ≤ 1
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs)
      (mul_le_of_le_one_right (abs_nonneg _) ht)).trans (le_add_of_nonneg_right zero_le_one)
  let r : w.A := c⁻¹ • (a • u + b • v)
  have hr (X n) : r.val X n = F (u.val X n, v.val X n) := by
    change c⁻¹ * (a * u.val X n + b * v.val X n) =
      (a * u.val X n + b * v.val X n) / c
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨c,r,fun X n => (congrArg abs (hr X n)).le.trans (hF _ _ (hu X n) (hv X n)),
    hn.combine hm F (by unfold F; fun_prop) hF hr,?_⟩
  have hcr : c • r = a • u + b • v := by
    unfold r
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [hcr]
  refine (w.E_triangle _ (a • u+y) _).trans_lt ?_
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nilApprox.join
    (hx : ∀ ε : ℝ, 0 < ε → ∃ t, w.nilApprox d H z t ∧ w.E ((x-t)^2) < ε) :
    w.nilApprox d H z x := by
  intro ε hε
  obtain ⟨t,ht,he⟩ := hx (ε/4) (by positivity)
  obtain ⟨a,y,hy,hn,hf⟩ := ht (ε/4) (by positivity)
  exact ⟨a,y,hy,hn,(w.E_triangle x t _).trans_lt (by linarith)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nilApprox.clip (hx : w.nilApprox d H z x)
    (hb : ∀ X n, |x.val X n| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : w.A, (∀ X n, |y.val X n| ≤ 1) ∧ w.blockNil d H z y ∧
      w.E ((x-y)^2) < ε := by
  obtain ⟨a,u,_,hu,he⟩ := hx ε hε
  let f : ℕ → ℤ → ℝ := fun X n => E396Nil.clip (a * u.val X n)
  have hf (X n) : |f X n| ≤ 1 := clip_bound _
  let y : w.A := ⟨f,w.bdd 1 hf⟩
  have hn : w.blockNil d H z y :=
    hu.combine hu (fun p => E396Nil.clip (a * p.1))
      (by unfold E396Nil.clip; fun_prop) (fun _ _ _ _ => clip_bound _) (fun _ _ => rfl)
  refine ⟨y,hf,hn,(w.E_mono ?_).trans_lt he⟩
  change ((x-y)^2).val ≤ ((x-a • u)^2).val
  exact fun X n => clip_sq (hb X n) (a * u.val X n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nilApprox.unit (hx : w.nilApprox d H z x)
    (hb : 0 ≤ x ∧ x ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : w.A, (0 ≤ y ∧ y ≤ 1) ∧ w.blockNil d H z y ∧ w.E ((x-y)^2) < ε := by
  have h₀ (X n) : 0 ≤ x.val X n :=
    (show (0 : ℕ → ℤ → ℝ) ≤ x.val from hb.1) X n
  have h₁ (X n) : x.val X n ≤ 1 :=
    (show x.val ≤ (1 : ℕ → ℤ → ℝ) from hb.2) X n
  obtain ⟨u,hu,hn,he⟩ := hx.clip
    (fun X n => (abs_of_nonneg (h₀ X n)).le.trans (h₁ X n)) ε hε
  let F : ℝ × ℝ → ℝ := fun p => max 0 p.1
  have hF (a b : ℝ) (ha : |a| ≤ 1) (_ : |b| ≤ 1) : |F (a,b)| ≤ 1 := by
    change |max 0 a| ≤ 1
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one ((le_abs_self _).trans ha)
  let f : ℕ → ℤ → ℝ := fun X n => max 0 (u.val X n)
  have hf (X n) : |f X n| ≤ 1 := hF _ _ (hu X n) (hu X n)
  let y : w.A := ⟨f,w.bdd 1 hf⟩
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    change (0 : ℕ → ℤ → ℝ) ≤ f ∧ f ≤ 1
    exact ⟨fun _ _ => le_max_left _ _,fun X n => (le_abs_self _).trans (hf X n)⟩
  refine ⟨y,hy,hn.combine hn F (by unfold F; fun_prop) hF (fun _ _ => rfl),
    (w.E_mono ?_).trans_lt he⟩
  change ((x-y)^2).val ≤ ((x-u)^2).val
  intro X n
  change (x.val X n - max 0 (u.val X n))^2 ≤ (x.val X n - u.val X n)^2
  rcases le_total 0 (u.val X n) with hs|hs
  · rw [max_eq_right hs]
  rw [max_eq_left hs, sub_zero]
  exact pow_le_pow_left₀ (h₀ X n) (by linarith) _
end
end

               
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {w : E396Window} {d : ℕ} {B H : ℕ → ℕ} {R : (ℕ → ℕ) → Prop}
  {x : w.A}

                                                                        
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_word (hw : w.harmonic B) (h : lowDigitLong id B)
    (hi : E396Nil.FiniteInverse d) (hd : 2 ≤ d) (hH : w.superScale H)
    (hR : ∀ L, R L → Tendsto L w.base atTop ∧
      Tendsto (fun X => (H X : ℝ) / L X) w.base (𝓝 0)) (z : ℕ → ℤ)
    {κ : Type*} [Fintype κ] (a : κ → w.A) (ha : ∀ j, w.Dual d R (a j)) :
    w.nilApprox d H z (∏ j, a j) := by
  intro ε hε
  unfold Dual at ha
  choose s L g hL hg he using ha
  have hp : ∀ᶠ X in w.base, ∀ j, 0 < L j X :=
    Filter.eventually_all.mpr fun j => (hR _ (hL j)).1.eventually (eventually_gt_atTop 0)
  have ht (j : κ) : Tendsto (fun X => (d:ℝ) * (2 * H X / L j X)) w.base (𝓝 0) := by
    have hu := (((hR _ (hL j)).2.const_mul 2).const_mul (d:ℝ))
    simpa only [mul_zero,mul_div_assoc] using hu
  have hs : Tendsto (fun X => ∑ j, (d:ℝ) * (2 * H X / L j X)) w.base (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (a := fun _ => (0 : ℝ)) univ
      (fun j _ => ht j)
  obtain ⟨A,hA⟩ := hi.approx hd κ (ε/4) (by positivity)
  have hlist : ∀ᶠ X in w.base, ∀ u : ℤ, ∃ M ∈ A, ∃ b : M.Path,
      (𝔼 n ∈ Ico u (u+H X), ((∏ j, a j).val X n - M.eval b n)^2) ≤ ε/4 := by
    filter_upwards [hH.tendsto.eventually hA, hp,
      hs.eventually (gt_mem_nhds (by positivity : 0 < ε/4/8))] with X hc hpos hsmall
    intro u
    simp only [w.eval_prod, he]
    exact hc u s (fun j => L j X) hpos (fun j => g j X)
      (fun j T _ n => hg j X T n) hsmall.le
  obtain ⟨y,hy,hn,hb⟩ := hw.block_select h hH z _ (by positivity : 0 < ε/4) A hlist
  exact ⟨1,y,hy,hn,by rw [one_smul]; linarith⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_tests (hw : w.harmonic B) (h : lowDigitLong id B)
    (hi : E396Nil.FiniteInverse d) (hd : 2 ≤ d) (hH : w.superScale H)
    (hR : ∀ L, R L → Tendsto L w.base atTop ∧
      Tendsto (fun X => (H X : ℝ) / L X) w.base (𝓝 0)) (z : ℕ → ℤ)
    (hx : x ∈ w.tests d R) : w.nilApprox d H z x := by
  apply E396Window.nilApprox.join
  intro ε hε
  obtain ⟨a,ha,he⟩ := hx.2 ε hε
  refine ⟨a,?_,he⟩
  exact w.expand d R (w.nilApprox d H z)
    (fun _ _ b hb => hw.nil_word h hi hd hH hR z b hb) (nilApprox.zero w d H z)
    (fun _ _ hu hv => hu.add hv) (fun c _ hu => hu.smul c) a ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.nil_tests_sq (hw : w.harmonic B) (h : lowDigitLong id B)
    (hi : E396Nil.FiniteInverse d) (hd : 2 ≤ d) (hH : w.superScale H)
    (z : ℕ → ℤ) (hx : x ∈ w.tests d (fun L => L = (fun X => H X ^ 2))) :
    w.nilApprox d H z x := by
  refine hw.nil_tests h hi hd hH ?_ z hx
  rintro L rfl
  constructor
  · exact tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _) hH.tendsto
  have ht := (tendsto_natCast_atTop_atTop.comp hH.tendsto).const_div_atTop (1:ℝ)
  refine ht.congr' ?_
  filter_upwards [hH.tendsto.eventually (eventually_gt_atTop 0)] with X hp
  change 1 / (H X:ℝ) = (H X:ℝ) / ((H X ^ 2 : ℕ):ℝ)
  rw [Nat.cast_pow]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_approx {u : ℕ} (hf : w.SuperProjection d u H x)
    (hw : w.harmonic B) (h : lowDigitLong id B) (hi : E396Nil.FiniteInverse d)
    (hd : 2 ≤ d) (z : ℕ → ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : w.A, (0 ≤ y ∧ y ≤ 1) ∧ w.blockNil d H z y ∧ w.E ((x-y)^2) < ε :=
  (hw.nil_tests_sq h hi hd hf.scale z (hf.local_mem 2 (by decide))).unit hf.unit ε hε
end
end

                  
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396CircleBundle {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (π : X → B) (act : AddCircle (1:ℝ) → X → X) : Prop where
  cont : Continuous π
  surj : Function.Surjective π
  action : Continuous (Function.uncurry act)
  zero : ∀ x, act 0 x = x
  add : ∀ a b x, act (a+b) x = act a (act b x)
  free : ∀ x, Function.Injective (fun a => act a x)
  fibre : ∀ x y, π x = π y ↔ ∃ a, act a x = y
end

               
section
open Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_character (t : AddCircle (1:ℝ)) : ℂ :=
  (AddCircle.toCircle t : ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_cont : Continuous e396_character :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_ne (t : AddCircle (1:ℝ)) : e396_character t ≠ 0 :=
  Circle.coe_ne_zero _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_add (a b : AddCircle (1:ℝ)) :
    e396_character (a+b) = e396_character a * e396_character b := by
  simp [e396_character,AddCircle.toCircle_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_zero : e396_character 0 = 1 := by simp [e396_character]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_injective : Function.Injective e396_character :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_unitcomplex (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [h])⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitcomplex_coe {z : ℂ} (hz : z ≠ 0) :
    (e396_unitcomplex z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [e396_unitcomplex,hz]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_argument (z : ℂ) : AddCircle (1:ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (e396_unitcomplex z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_argument_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt e396_argument z := by
  have hc : ContinuousAt e396_unitcomplex z := by
    apply (IsInducing.continuousAt_iff (g := fun w : Circle => (w:ℂ)) ⟨rfl⟩).mpr
    have hg : ContinuousAt (fun w : ℂ => w / (‖w‖:ℂ)) z :=
      continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (by simp [hz])
    apply hg.congr
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (e396_unitcomplex_coe hw).symm
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.continuousAt.comp hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_argument {z : ℂ} (hz : z ≠ 0) :
    e396_character (e396_argument z) = z / (‖z‖:ℂ) := by
  unfold e396_character e396_argument
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero,Homeomorph.apply_symm_apply]
  exact e396_unitcomplex_coe hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_argument_character (a : AddCircle (1:ℝ)) :
    e396_argument (e396_character a) = a := by
  apply e396_character_injective
  rw [e396_character_argument (e396_character_ne _)]
  simp [e396_character]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_argument_mul (a : AddCircle (1:ℝ)) {z : ℂ} (hz : z ≠ 0) :
    e396_argument (e396_character a * z) = a + e396_argument z := by
  apply e396_character_injective
  rw [e396_character_argument (mul_ne_zero (e396_character_ne a) hz),e396_character_add,
    e396_character_argument hz,norm_mul,show ‖e396_character a‖ = 1 from Circle.norm_coe _,
    one_mul,mul_div_assoc]
end
