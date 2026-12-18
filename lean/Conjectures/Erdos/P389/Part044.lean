import Conjectures.Erdos.P389.Part043


                
section
open Finset Polynomial
noncomputable section

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396TowerCongr (q D : ℕ) (x y : ℝ) : Prop :=
  ∃ a b : ℤ, (q:ℝ)*x = a ∧ (q:ℝ)*y = b ∧ (D:ℤ) ∣ a-b

variable {q r D N : ℕ} {x y u v : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.refl (h : e396_clear q x) : e396TowerCongr q D x x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,a,ha.symm,ha.symm,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.add (h : e396TowerCongr q D x y) (h' : e396TowerCongr r D u v) :
    e396TowerCongr (q*r) D (x+u) (y+v) := by
  obtain ⟨a,b,ha,hb,hd⟩ := h
  obtain ⟨c,d,hc,he,hf⟩ := h'
  refine ⟨r*a+q*c,r*b+q*d,?_,?_,?_⟩
  · push_cast; rw [← ha,← hc]; ring
  · push_cast; rw [← hb,← he]; ring
  · rw [show (r:ℤ)*a+q*c-(r*b+q*d) = r*(a-b)+q*(c-d) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hf _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.mul (h : e396TowerCongr q D x y) (h' : e396TowerCongr r D u v) :
    e396TowerCongr (q*r) D (x*u) (y*v) := by
  obtain ⟨a,b,ha,hb,hd⟩ := h
  obtain ⟨c,d,hc,he,hf⟩ := h'
  refine ⟨a*c,b*d,?_,?_,?_⟩
  · push_cast; rw [← ha,← hc]; ring
  · push_cast; rw [← hb,← he]; ring
  · rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hf _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.mul_int (h : e396TowerCongr q D x y) (a b : ℤ)
    (hd : (D:ℤ) ∣ a-b) : e396TowerCongr q D (x*a) (y*b) := by
  have hh : e396TowerCongr 1 D (a:ℝ) b := ⟨a,b,by simp,by simp,hd⟩
  simpa only [mul_one] using h.mul hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.add_same (h : e396TowerCongr q D x y) (h' : e396TowerCongr q D u v) :
    e396TowerCongr q D (x+u) (y+v) := by
  obtain ⟨a,b,ha,hb,hd⟩ := h
  obtain ⟨c,d,hc,he,hf⟩ := h'
  refine ⟨a+c,b+d,by rw [mul_add,ha,hc,Int.cast_add],by rw [mul_add,hb,he,Int.cast_add],?_⟩
  rw [add_sub_add_comm]
  exact dvd_add hd hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.sum {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i, e396TowerCongr q D (f i) (g i)) :
    e396TowerCongr q D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .refl (.zero _)
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add_same ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.multiple (h : e396TowerCongr q D x 0) (hq : 0 < q)
    (hd : q*N ∣ D) : ∃ z : ℤ, x = N * (z:ℝ) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  have hb' : b = 0 := by simpa using hb.symm
  rw [hb',sub_zero] at hc
  obtain ⟨z,hz⟩ := (show (q:ℤ)*N ∣ D by exact_mod_cast hd).trans hc
  refine ⟨z,mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0) ?_⟩
  rw [ha,hz]; push_cast; ring

variable {ι : Type} {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.tower_congr (hf : E396WPoly true w d f) :
    ∃ K l : ℕ, 0 < K ∧ ∀ (q D : ℕ) (x y : ι → ℝ),
      (∀ i, e396TowerCongr q D (x i) (y i)) →
      e396TowerCongr (K*q^l) D (f x) (f y) := by
  induction hf with
  | const a ha =>
    obtain ⟨c,rfl⟩ := ha rfl
    refine ⟨c.den,0,c.den_pos,fun _ _ _ _ _ => ?_⟩
    rw [pow_zero,mul_one]
    exact .refl (.rat c)
  | var i =>
    refine ⟨1,1,by decide,fun _ _ _ _ h => ?_⟩
    rw [pow_one,one_mul]; exact h i
  | add _ _ h₁ h₂ =>
    obtain ⟨a,b,ha,hh⟩ := h₁
    obtain ⟨c,d,hc,he⟩ := h₂
    refine ⟨a*c,b+d,Nat.mul_pos ha hc,fun q D x y h => ?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact (hh q D x y h).add (he q D x y h)
  | mul _ _ h₁ h₂ =>
    obtain ⟨a,b,ha,hh⟩ := h₁
    obtain ⟨c,d,hc,he⟩ := h₂
    refine ⟨a*c,b+d,Nat.mul_pos ha hc,fun q D x y h => ?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact (hh q D x y h).mul (he q D x y h)
  | mono _ _ ih => exact ih
end
end

              
section
open Finset Filter
noncomputable section

variable {w : E396Window} {F : w.A} {H M : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {κ : Type} [Fintype κ] [Nonempty κ] {n k T : ℕ} {G : E396Nil (Fin n)}
    {δ η σ : ℝ}

                                                                        
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.Stage (P : G.RJAlphabet κ)
    (k X M H D b K c N p m : ℕ) (Q : Finset ℕ) (η δ : ℝ) : Prop :=
  ∀ j, j < Nat.sqrt (Nat.log 2 X) →
  ∀ (V J : Type) [Fintype V] [Fintype J] [Nonempty J]
    (W : E396LiftGraph V (E396LiftLabel Q J)) (B : E396Nil.RJGraph P W k M D (X^b))
    (L : W.Grid B.label c (X*2^j) H) (g : V → E396JetIdx G.w → ℝ),
    B.label = Subtype.val → (∀ a, (W.rev a).1 = a.2.1) →
    W.missing ≤ η * Fintype.card V → B.GridStep L g K → Nonempty (B.Correction X m N p δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.rj_stage (hQ : w.StableBand F H M Q)
    (hH : w.superScale H) (hslow : w.slowScale H) (hδ : 0 < δ)
    (hT : 0 < T) (hη : 0 < η)
    (hunif : ∀ᶠ X in w.base, e396_lift_uniform X (Nat.log 2 X) T
      (e396_lift_D T (M X) X) (Q X).card σ η (δ/3))
    (P : G.RJAlphabet κ) (hw : ∀ i, G.w i ≤ k)
    (D b K c N p m : ℕ) (hN : 0 < N) (hp : 0 < p)
    (hbudget : ∀ᶠ X in w.base, let Z := Nat.log 2 X
      let s := 2*e396_lift_D T (M X) X
      let size := e396JetBudget k (M X) D (X^b) (P.cost hw) s
      let cost := e396JetBudget k (M X) D (X^b) (P.cost hw) 1
      e396_jet_height (Fintype.card (G.RJIndex k)) size ≤ ((X^m:ℕ):ℤ) ∧
        e396_edge_height (Fintype.card (G.RJIndex k)) cost
          (e396_jet_height (Fintype.card (G.RJIndex k)) size) < (((M X)^(Z^2):ℕ):ℤ))
    {A l : ℕ} (hA : 0 < A) (hl : 0 < l)
    (hlat : ∀ (v : E396JetIdx G.w → ℝ) (q : ℕ), 0 < q → (∀ j, e396_clear q (v j)) →
      ∀ N D : ℕ, q^l*(A*N) ∣ D → ∀ r : ℤ, ∃ z, e396_intPoint z ∧
        G.mul (e396_jet_curve G.w v ((r:ℝ)+D)) (G.inv (e396_jet_curve G.w v r)) =
          fun i => (N:ℝ) * z i) :
    ∀ᶠ X in w.base, P.Stage k X (M X) (H X) D b K c N p m (Q X) η δ := by
  classical
  letI o : LinearOrder (G.RJIndex k) := E396Monom.order G.slotW k
  have ho : ∀ i j : G.RJIndex k, o.le i j → i.wt ≤ j.wt := fun _ _ h =>
    E396Monom.wt_mono G.slotW k h
  obtain ⟨U,inst,⟨R⟩⟩ := G.rjets
  let z := l*(p*2)
  have hz : 0 < z := by unfold z; positivity
  have hε : 0 < δ/3 := by positivity
  have hAN := Nat.mul_pos hA hN
  let C := (G.template k).threshold + P.cost hw + 1
  filter_upwards [hunif,hbudget,hQ.jet_sample P hw hT D (3*((k+1)*K)+16) c 1,
    hQ.jet_grid hslow k T (e396_lift_period_cost (e396_tower_time k) z) c,
    hQ.lift_rjet_period hH P hw D T hT σ hη hε z m hz,
    hQ.lift_growth T,hQ.lift_growth 1,hQ.lift_period_data (A*N) p hAN hη hε,
    w.cofinal (eventually_ge_atTop ((A*N)^(p*2))),w.cofinal (eventually_ge_atTop (N^p)),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop C)]
    with X hu hb hs hg hper hT' hg' hconst hx hN' hC
  intro j hj V J _ _ _ W B L g hlabel hrev hmiss hstep
  have hZ : T ≤ (Nat.log 2 X)^2 := hT'.1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hA' : 0 < (Q X).card := (pow_pos (hT.trans_le hT'.1) T).trans_le hT'.2.2.2.1
  let : Nonempty (Q X) := (card_pos.mp hA').to_subtype
  have hM : C ≤ M X := hC.trans (by simpa only [pow_one] using hg'.2.2.1)
  have ht : (G.template k).threshold ≤ M X := by unfold C at hM; omega
  have hPC : P.cost B.hw < M X := by
    change P.cost hw < M X
    unfold C at hM
    omega
  have hfit := hg.2 j hj L
  have obs := B.shiftedObservation L hg.1 g hstep
  obtain ⟨h,⟨S⟩⟩ := hs.2 B le_rfl R L.loc obs
  have hu' := hu
  rw [← Fintype.card_coe] at hu'
  obtain ⟨K',C',L',U',d,fit,hsize⟩ := B.get_fit R h ht ho hPC hu' hfit.dim hmiss
    (fun t _ _ => by rw [Fintype.card_coe]; exact hs.1 t) S hb.1 hb.2
  have hgeo := L.geometric B.primes B.upper B.lower U'
  have hgeo' : W.geometric U' Subtype.val L.center (16*H X) := by
    rw [← hlabel]
    exact hgeo
  have hperiod := hper V J U K' W (M X) (X^b) B R h ht C' _ L' U' d (δ/3) hlabel fit
    hsize hrev _ _ _ hgeo' (by positivity) hfit.bound hfit.pos (hfit.card _) hfit.small
    (fun x _ => hfit.low x)
  rw [← hlabel,show 2*(δ/3)+δ/3=δ by ring] at hperiod
  have hcop : ∀ a, Nat.Coprime (B.label a) (A*N) := by rw [hlabel]; exact hconst.2.1
  have hperiod' := B.cover_period hperiod hAN hcop hx
  exact B.extract R h ht L' fit hT hZ hsize (by linarith only [hδ]) hp hN hN' hl hlat hperiod'
end
end

                  
section
open Finset Polynomial
noncomputable section

variable {ι : Type} {w : ι → ℕ} {q D : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.right {x y : ℝ} (h : e396TowerCongr q D x y) :
    e396TowerCongr q D y y := by
  obtain ⟨_,b,_,hb,_⟩ := h
  exact .refl ⟨b,hb.symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396TowerCongr.curve (v : E396JetIdx w → ℝ) (hv : ∀ j, e396_clear q (v j))
    (D : ℕ) (r : ℤ) (i : ι) :
    e396TowerCongr q D (e396_jet_curve w v ((r:ℝ)+D) i) (e396_jet_curve w v r i) := by
  simp only [e396_jet_curve,e396_jet_expand,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply e396TowerCongr.sum
  intro j
  have hd : (D:ℤ) ∣ (r + D)^j.val - r^j.val := by
    simpa using sub_dvd_pow_sub_pow (r + (D:ℤ)) r j.val
  simpa only [Int.cast_pow,Int.cast_add,Int.cast_natCast] using
    (e396TowerCongr.refl (hv ⟨i,j⟩)).mul_int _ _ hd

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.tower_diff (i : ι) :
    E396WPoly true (Sum.elim G.w G.w) (G.w i)
      (fun z => G.mul (z ∘ Sum.inl) (G.inv (z ∘ Sum.inr)) i) := by
  let F : (ι ⊕ ι → ℝ) → ι ⊕ ι → ℝ :=
    fun z => Sum.elim (z ∘ Sum.inl) (G.inv (z ∘ Sum.inr))
  have hF : E396WMap true (Sum.elim G.w G.w) (Sum.elim G.w G.w) F := by
    rintro (j|j)
    · exact E396WPoly.var (w:=Sum.elim G.w G.w) (Sum.inl j)
    · exact (G.inv_poly j).comp (p:=fun z => z ∘ Sum.inr)
        (fun k => E396WPoly.var (w:=Sum.elim G.w G.w) (.inr k))
  exact (G.mul_poly i).comp hF

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.tower_diff_congr (i : ι) :
    ∃ K l : ℕ, 0 < K ∧ ∀ (q D : ℕ) (x y : ι → ℝ),
      (∀ j, e396TowerCongr q D (x j) (y j)) →
      e396TowerCongr (K*q^l) D (G.mul x (G.inv y) i) 0 := by
  obtain ⟨K,l,hK,h⟩ := (G.tower_diff i).tower_congr
  refine ⟨K,l,hK,fun q D x y he => ?_⟩
  have hh := h q D (Sum.elim x y) (Sum.elim y y) (by
    rintro (j|j); exact he j; exact (he j).right)
  change e396TowerCongr _ _ (G.mul x (G.inv y) i) (G.mul y (G.inv y) i) at hh
  rw [G.mul_inv] at hh
  exact hh

                                                                
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lattice_period [Fintype ι] :
    ∃ K l : ℕ, 0<K ∧ 0<l ∧ ∀ (v : E396JetIdx G.w → ℝ) (q : ℕ),
      0<q → (∀ j, e396_clear q (v j)) → ∀ N D : ℕ, q^l*(K*N) ∣ D →
      ∀ r : ℤ, ∃ z, e396_intPoint z ∧
        G.mul (e396_jet_curve G.w v ((r:ℝ)+D)) (G.inv (e396_jet_curve G.w v r)) =
          fun i => (N:ℝ) * z i := by
  classical
  choose K l hK he using G.tower_diff_congr
  refine ⟨∏ i, K i,(∑ i, l i)+1,prod_pos (fun i _ => hK i),Nat.succ_pos _,?_⟩
  intro v q hq hv N D hd r
  let x := e396_jet_curve G.w v ((r:ℝ)+D)
  let y := e396_jet_curve G.w v r
  have ht (i : ι) : K i*q^(l i)*N ∣ D := by
    apply dvd_trans _ hd
    rw [mul_comm (K i),mul_assoc]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ_of_le
      (single_le_sum (f:=l) (fun _ _ => Nat.zero_le _) (mem_univ i))))
      (mul_dvd_mul (dvd_prod_of_mem K (mem_univ i)) dvd_rfl)
  choose z hz using fun i => (he i q D x y (e396TowerCongr.curve v hv D r)).multiple
    (Nat.mul_pos (hK i) (pow_pos hq _)) (ht i)
  exact ⟨fun i => (z i : ℝ),fun i => ⟨z i,rfl⟩,funext hz⟩
end
end

                  
section
open Filter

                                                                       
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetExp (b k N : ℕ) : ℕ :=
  1 + (1 + (18 + (18*k + (1+b)*k)*k)*(k+2))*N

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetExp_pos (b k N : ℕ) : 0 < e396JetExp b k N := by
  unfold e396JetExp
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetBase_uniform {M D C b k X s : ℕ} (hX : 4 ≤ X) (hD : D ≤ X)
    (hC : C^2 ≤ X) (hu : (2*M)^s ≤ X^16) (hv : C^s ≤ X) :
    e396JetBase k M D (X^b) C s ≤ ((X^(18 + (18*k + (1+b)*k)*k):ℕ):ℤ) := by
  let e := (18*k + (1+b)*k)*k
  have hx : 0 < X := by omega
  have h₁ : (C^s*D)*(2*M)^s ≤ X^18 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hv hD) hu).trans_eq ?_
    ring
  have h₂ : C^s*X^b ≤ X^(1+b) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_right _ hv
  have h₃ : C^2 * ((((C^s*D)*(2*M)^s)^k) * (C^s*X^b)^k)^k ≤ X^(1+e) := by
    rw [pow_add,pow_one]
    refine Nat.mul_le_mul hC ?_
    unfold e
    rw [pow_mul X _ k,pow_add,pow_mul X 18,pow_mul X (1+b)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ k)
      (Nat.pow_le_pow_left h₂ k)) k
  let Y := X^(17+e)
  have hy : 1 ≤ Y := Nat.one_le_pow _ _ hx
  have hy' : (2*M)^s ≤ Y := hu.trans (Nat.pow_le_pow_right hx (by omega))
  have hy'' : C^s ≤ Y := hv.trans (Nat.le_self_pow (by omega) _)
  have hy''' := h₃.trans (show X^(1+e) ≤ Y from Nat.pow_le_pow_right hx (by omega))
  unfold e396JetBase
  apply Int.ofNat_le.mpr
  calc
    _ ≤ 4*Y := by omega
    _ ≤ X*Y := Nat.mul_le_mul_right _ hX
    _ = X^(18+e) := by rw [show 18+e = (17+e)+1 by omega,pow_succ']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetExp_bound {M D C b k N X s : ℕ} (hX : 4 ≤ X) (hD : D ≤ X)
    (hC : C^2 ≤ X) (hN : N.factorial ≤ X)
    (hu : (2*M)^s ≤ X^16) (hv : C^s ≤ X) :
    e396_jet_height N (e396JetBudget k M D (X^b) C s) ≤ ((X^e396JetExp b k N:ℕ):ℤ) := by
  have hB := e396JetBase_uniform (b:=b) (k:=k) hX hD hC hu hv
  let e := 18 + (18*k + (1+b)*k)*k
  have hpos := zero_le_one.trans (e396JetBase_ge k M D (X^b) C s).1
  have hS : e396JetBudget k M D (X^b) C s ≤ ((X^(1+e*(k+2)):ℕ):ℤ) := by
    rw [pow_add,pow_one,pow_mul,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul (by exact_mod_cast (show 3 ≤ X by omega))
      (pow_le_pow_left₀ hpos hB _) (pow_nonneg hpos _) (Int.natCast_nonneg X)
  unfold e396JetExp
  rw [pow_add,pow_one,pow_mul X _ N,Nat.cast_mul,Nat.cast_pow]
  have hpos' := zero_le_one.trans (e396JetBudget_ge k M D (X^b) C s)
  exact mul_le_mul (by exact_mod_cast hN) (pow_le_pow_left₀ hpos' hS _)
    (pow_nonneg hpos' _) (Int.natCast_nonneg X)

variable {w : E396Window} {F : w.A} {H P : ℕ → ℕ} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_budget_uniform (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (T : ℕ) (hT : 0 < T) (b k N D C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ X in w.base, let Z := Nat.log 2 X
      let s := 2*e396_lift_D T (P X) X
      let size := e396JetBudget k (P X) D (X^b) C s
      let cost := e396JetBudget k (P X) D (X^b) C 1
      e396_jet_height N size ≤ ((X^e396JetExp b k N:ℕ):ℤ) ∧
        e396_edge_height N cost (e396_jet_height N size) < (((P X)^(Z^2):ℕ):ℤ) := by
  obtain ⟨_,h⟩ := hQ.jet_budget hH T hT b k N D C hC
  filter_upwards [h,hQ.lift_height hH T hT C 2,
    w.cofinal (eventually_ge_atTop (4+D+C^2+N.factorial))] with X he hl hx
  refine ⟨e396JetExp_bound (by omega) (by omega) (by omega) (by omega) ?_ ?_,he.2⟩
  · rw [mul_comm 2 (e396_lift_D _ _ _),pow_mul,show 16 = 8*2 by decide,pow_mul X]
    exact Nat.pow_le_pow_left hl.1 2
  rw [mul_comm 2 (e396_lift_D _ _ _),pow_mul]
  exact hl.2
end

              
section
open Finset Filter
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rjExponent {ι : Type} [Fintype ι] (G : E396Nil ι) (b k : ℕ) :=
  e396JetExp b k (Fintype.card (G.RJIndex k))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjExponent_pos {ι : Type} [Fintype ι] (G : E396Nil ι) (b k : ℕ) :
    0 < G.rjExponent b k := e396JetExp_pos _ _ _

variable {w : E396Window} {F : w.A} {H M : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {δ : ℝ}

                                                                      
                                                                      
                                                                   
                                                                      
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.rjet (hQ : w.StableBand F H M Q)
    (hH : w.superScale H) (hslow : w.slowScale H) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] {n k : ℕ} {G : E396Nil (Fin n)}
      (P : G.RJAlphabet κ), (∀ i, G.w i ≤ k) → ∀ D b K c N p : ℕ, 0 < N → 0 < p →
      ∀ᶠ X in w.base, P.Stage k X (M X) (H X) D b K c N p
        (G.rjExponent b k) (Q X) η δ := by
  obtain ⟨σ,_,hσ⟩ := hQ.uniform_lift hH (show 0 < δ/3 by positivity)
  obtain ⟨T,⟨η,hη,hu⟩,hT⟩ := (hσ.and (eventually_gt_atTop 0)).exists
  refine ⟨η,hη,?_⟩
  intro κ _ _ n k G P hw D b K c N p hN hp
  obtain ⟨A,l,hA,hl,h⟩ := G.lattice_period
  exact hQ.rj_stage hH hslow hδ hT hη hu P hw D b K c N p _
    hN hp (hQ.jet_budget_uniform hH T hT b k _ D _ (P.cost_bounds hw).1) hA hl h
end
end

              
section
open Filter Finset MeasureTheory Topology
open scoped BigOperators

noncomputable section

variable {α ι : Type} {G : E396Nil ι} {N : α → ℕ} {g : α → ℝ → ι → ℝ}
    {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isClosed_strong [DecidableEq ι] (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) : IsClosed {U : Ultrafilter α | G.Strong U N g} := by
  simp only [Strong,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ultrafilter_isClosed_basic _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.continuous (N : α → ℕ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ X n, n < N X → |f X n| ≤ B) (hk : ∀ X n, n < N X → |k X n| ≤ C) :
    Continuous (fun U : Ultrafilter α => E396Inner U N f k) := by
  apply E396Law.continuous_limUnder _ (C:=B*C)
  intro X
  refine e396_plot_expect_bound (mul_nonneg hB hC) fun n hn => ?_
  rw [abs_mul]
  exact mul_le_mul (hf _ _ hn) (hk _ _ hn) (abs_nonneg _) hB

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UnitBound.continuous_inner (hf : E396UnitBound f) (N : α → ℕ)
    (hk : E396UnitBound k) : Continuous (fun U : Ultrafilter α => E396Inner U N f k) :=
  E396Inner.continuous N zero_le_one zero_le_one (fun X n _ => hf X n) (fun X n _ => hk X n)

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_plotInner (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) (n : ℕ) :
    Continuous (fun U : Ultrafilter α => E396Inner U N f (G.plotTest N g n)) := by
  obtain ⟨B,hB,h⟩ := ((G.rescale (n.unpair.1 + 1)).plotSeq n.unpair.2).eval_bounded
  exact E396Inner.continuous N zero_le_one hB (fun X n _ => hf X n) (fun X j _ => h _ _ j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isClosed_orth (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) :
    IsClosed {U : Ultrafilter α | ∀ k, G.Sees U N g k → E396Inner U N f k = 0} := by
  have he : {U : Ultrafilter α | ∀ k, G.Sees U N g k → E396Inner U N f k = 0} =
      {U : Ultrafilter α | ∀ n, E396Inner U N f (G.plotTest N g n) = 0} := by
    ext U
    exact G.orth_iff_tests g (hf.bound U N)
  rw [he,Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq (G.continuous_plotInner N g hf n) continuous_const

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isClosed_orth_images (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (u : ℕ) (hf : E396UnitBound f) :
    IsClosed {U : Ultrafilter α | ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (H : E396Nil κ)
      (h : α → ℝ → κ → ℝ), H.Image G U N h g → Fintype.card κ < u →
      ∀ p, H.Sees U N h p → E396Inner U N f p = 0} := by
  let S := {U : Ultrafilter α | ∀ c : G.FactorCode, c.dim < u → ∀ n : ℕ,
    E396Inner U N f (c.group.plotTest N (c.read g) n) = 0}
  suffices hh : IsClosed S by
    convert hh using 1
    ext U
    exact G.orth_images_iff g u (hf.bound U N)
  simp only [S,Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_eq (c.group.continuous_plotInner N (c.read g) hf n) continuous_const
end
end

                
section
open Filter MeasureTheory Topology

noncomputable section

variable {Ω : Type} (L : E396Law Ω)
variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.realize_countable {β : Ω → Type*} (base : ∀ i, β i)
    {J : Type*} [Countable J] (P : J → ∀ i, β i → Prop)
    (h : ∀ s : Finset J, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ,
      ∀ᶠ i in (V : Filter Ω), ∃ y, ∀ j ∈ s, P j i y) :
    ∃ f : ∀ i, β i, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ j, ∀ᶠ i in (V : Filter Ω), P j i (f i) := by
  classical
  let := Encodable.ofCountable J
  let e : J → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  let Q (n : ℕ) (i : Ω) (y : β i) := ∀ j, e j = n → P j i y
  have hQ (k : ℕ) : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ i in (V : Filter Ω), ∃ y, ∀ n ≤ k, Q n i y := by
    have hs : (e ⁻¹' Set.Iic k).Finite := (Set.finite_Iic k).preimage he.injOn
    filter_upwards [h hs.toFinset] with V hV
    filter_upwards [hV] with i hi
    obtain ⟨y,hy⟩ := hi
    exact ⟨y,fun n hn j hj => hy j (hs.mem_toFinset.mpr (show e j ≤ k from hj.trans_le hn))⟩
  obtain ⟨f,hf⟩ := L.realize base Q hQ
  refine ⟨f,?_⟩
  filter_upwards [hf] with V hV j
  exact (hV (e j)).mono fun i hi => hi j rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.internal_ae_countable {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : Ultrafilter Ω → β} (hf : AEMeasurable f L.μ) :
    ∃ h : Ω → β, ∀ᵐ V ∂L.μ, ∀ᶠ i in (V : Filter Ω), h i = f V := by
  obtain ⟨h,hh⟩ := L.internal_countable hf.measurable_mk
  refine ⟨h,?_⟩
  filter_upwards [hh,hf.ae_eq_mk] with V hv he
  rwa [he]
end
end

                   
section
open Finset Polynomial

variable {ι κ μ : Type} {rat : Bool} {w : ι → ℕ} {v : ℕ → κ → ℕ} {d : ℕ}
    {f : (ι → ℝ) → ℝ}

                                                                      
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.jet_rank (hf : E396WPoly rat w d f) (p : (κ → ℝ) → ι → ℝ[X])
    (hd : ∀ x i, (p x i).natDegree ≤ w i)
    (hp : ∀ m i j, E396WPoly rat (v m) (m*w i+j) (fun x => (p x i).coeff j)) :
    ∃ r : (κ → ℝ) → ℝ[X],
      (∀ x, (r x).natDegree ≤ d) ∧
      (∀ m j, E396WPoly rat (v m) (m*d+j) (fun x => (r x).coeff j)) ∧
      ∀ x t, (r x).eval t = f (fun i => (p x i).eval t) := by
  induction hf with
  | const a ha =>
    refine ⟨fun _ => C a,fun _ => by simp,fun m j => ?_,fun _ _ => by simp⟩
    cases j with
    | zero => simpa using E396WPoly.const (rat:=rat) (w:=v m) a ha
    | succ j => simp only [coeff_C,Nat.succ_ne_zero,↓reduceIte]; exact .zero
  | var i =>
    exact ⟨fun x => p x i,fun x => hd x i,fun m => hp m i,fun _ _ => rfl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    obtain ⟨s,hs,hb,ha⟩ := h₂
    exact ⟨fun x => r x + s x,fun x => (natDegree_add_le _ _).trans (max_le (hr x) (hs x)),
      fun m j => by simp only [coeff_add]; exact (hc m j).add (hb m j),
      fun x t => by simp only [eval_add,he,ha]⟩
  | @mul d e f g _ _ h₁ h₂ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    obtain ⟨s,hs,hb,ha⟩ := h₂
    refine ⟨fun x => r x * s x,fun x =>
      natDegree_mul_le.trans (Nat.add_le_add (hr x) (hs x)),fun m j => ?_,
      fun x t => by simp only [eval_mul,he,ha]⟩
    simp only [coeff_mul]
    refine E396WPoly.sum (antidiagonal j) (fun (i : ℕ × ℕ) x => (r x).coeff i.1 * (s x).coeff i.2) ?_
    intro i hi
    have hu := (hc m i.1).mul (hb m i.2)
    rw [add_add_add_comm,←Nat.mul_add,mem_antidiagonal.mp hi] at hu
    exact hu
  | mono _ h h₁ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    exact ⟨r,fun x => (hr x).trans h,
      fun m j => (hc m j).mono (Nat.add_le_add_right (Nat.mul_le_mul_left m h) _),he⟩

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftIdx (w : ι → ℕ) := Σ i : ι, Fin (w i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_rank (w : ι → ℕ) (m : ℕ) (a : E396LiftIdx w) := m*w a.1 + (a.2.val + 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_lift_expand (w : ι → ℕ) (x : E396LiftIdx w → ℝ) (i : ι) : ℝ[X] :=
  ∑ j : Fin (w i), C (x ⟨i,j⟩) * X^(j.val+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_expand_degree (w : ι → ℕ) (x : E396LiftIdx w → ℝ) (i : ι) :
    (e396_lift_expand w x i).natDegree ≤ w i := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact j.isLt)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_expand_coeff (w : ι → ℕ) (i : ι) (j : Fin (w i))
    (x : E396LiftIdx w → ℝ) :
    (e396_lift_expand w x i).coeff (j.val+1) = x ⟨i,j⟩ := by
  simp only [e396_lift_expand,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [Fin.val_inj]


variable {s : μ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftVars (w : ι → ℕ) (s : μ → ℕ) := E396LiftIdx w ⊕ E396JetIdx s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_weight (w : ι → ℕ) (s : μ → ℕ) (m : ℕ) : E396LiftVars w s → ℕ :=
  Sum.elim (e396_lift_rank w m) (fun a => m*s a.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_lift_input_poly (w : ι → ℕ) (s : μ → ℕ)
    (x : E396LiftVars w s → ℝ) : ι ⊕ μ → ℝ[X] :=
  Sum.elim (e396_lift_expand w (x ∘ Sum.inl)) (e396_jet_expand s (x ∘ Sum.inr))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_input_degree (w : ι → ℕ) (s : μ → ℕ) (x : E396LiftVars w s → ℝ) :
    ∀ a, (e396_lift_input_poly w s x a).natDegree ≤ Sum.elim w s a := by
  rintro (a|a)
  · exact e396_lift_expand_degree w _ _
  exact e396_jet_expand_degree s _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_input_weight (w : ι → ℕ) (s : μ → ℕ) (m : ℕ) :
    ∀ a j, E396WPoly rat (e396_lift_weight w s m) (m * Sum.elim w s a + j)
      (fun x => (e396_lift_input_poly w s x a).coeff j) := by
  rintro (a|a) j
  · simp only [e396_lift_input_poly,Sum.elim_inl,e396_lift_expand,finsetSum_coeff,coeff_C_mul_X_pow]
    refine E396WPoly.sum univ (fun (l : Fin (w a)) (x : E396LiftVars w s → ℝ) =>
      if j = l.val+1 then x (Sum.inl ⟨a,l⟩) else 0) ?_
    intro l _
    by_cases h : j = l.val+1
    · simp only [h,↓reduceIte]
      exact E396WPoly.var (w:=e396_lift_weight w s m) (Sum.inl ⟨a,l⟩)
    simp only [h,↓reduceIte]
    exact .zero
  simp only [e396_lift_input_poly,Sum.elim_inr,e396_jet_expand,finsetSum_coeff,coeff_C_mul_X_pow]
  refine E396WPoly.sum univ (fun (l : Fin (s a+1)) (x : E396LiftVars w s → ℝ) =>
    if j = l.val then x (Sum.inr ⟨a,l⟩) else 0) ?_
  intro l _
  by_cases h : j = l.val
  · simp only [h,↓reduceIte]
    exact (E396WPoly.var (w:=e396_lift_weight w s m) (Sum.inr ⟨a,l⟩)).mono (Nat.le_add_right _ _)
  simp only [h,↓reduceIte]
  exact .zero


                      
end

                 
section
open Finset
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} (P : G.RJAlphabet κ)
    {k X H D K p q M N : ℕ} {m o : ℤ} {C : ℝ} {x y e : E396JetIdx G.w → ℝ}
    {ε γ : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.jetCut (k K : ℕ) :=
  e396JetInterp k * (G.jetArchRate P.hΦ)^3 * e396JetWidth k K

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.jetCut_pos (k : ℕ) (hK : 0 < K) : 0 < P.jetCut k K :=
  Nat.mul_pos (Nat.mul_pos (e396JetInterp_pos _) (pow_pos (G.jetArchControl P.hΦ).pos _))
    (e396JetWidth_pos hK _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.rightJet (i : κ) (hw : ∀ i, G.w i ≤ k)
    (hK : 0 < K) (hX : P.jetCut k K ≤ X) (hH : 0 < H)
    (ho : |(o:ℝ)| ≤ 2*(X:ℝ)^2) (hp : p ≤ X^2) (hq : q ≤ X^2)
    (hx : ∀ j, |x j| ≤ K) (hy : ∀ j, |y j| ≤ K) (he : ∀ j, |e j| ≤ K)
    (hγ : G.Seq γ) (hD : 0 < D) (hz : ∀ n : ℕ, ∀ i, e396_clear D (γ n i))
    (ht : ∀ t : ℝ, e396_jet_curve G.w x (p*t) =
      G.mul (e396_jet_curve G.w e ((p*t-((o:ℝ)-(H:ℝ)^2))/(H:ℝ)^2))
        (G.mul (P.Φ i (e396_jet_curve G.w y (q*t))) (γ t))) :
    ∃ z, E396JetHeight G.w (e396JetIntDen D k) (X^3) z ∧
      ∀ t, e396_jet_curve G.w z t = γ t := by
  have hX' := (P.jetCut_pos k hK).trans_le hX
  have hL := G.jetArchControl P.hΦ
  have hY := hL.gamma i hw hK hX' hH ho hp hq hx hy he ht
  have hu := hL.pos
  have hv := e396JetWidth_pos hK k
  refine hγ.jet_weighted hw (by positivity) hY hD hz ?_
  have hh : (P.jetCut k K:ℝ) * (X:ℝ)^2 ≤ X^3 := by
    exact_mod_cast (Nat.mul_le_mul_right (X^2) hX).trans_eq (pow_succ' X 2).symm
  unfold jetCut at hh
  push_cast at hh ⊢
  simpa only [mul_assoc] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.pairJet (i : κ) (hw : ∀ i, G.w i ≤ k)
    (hX : P.jetCut k (e396JetLeftSize k C) ≤ X) (hH : 0 < H)
    (ho : |(o:ℝ)| ≤ 2*(X:ℝ)^2) (hp : p ≤ X^2) (hq : q ≤ X^2)
    (hp' : 0 < p) (hN : H^2 ≤ 3*N) (hl : N ≤ 2*(p*M))
    (hm : |(p:ℤ)*m - (o-N)| ≤ N)
    (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hε : G.Seq ε) (he : ∀ t : ℝ, |t| ≤ (6*(k:ℝ)+18)*M → ∀ i, |ε t i| ≤ C)
    (hγ : G.Seq γ) (hD : 0 < D) (hz : ∀ n : ℤ, ∀ i, e396_clear D (γ n i))
    (ht : ∀ t : ℝ, e396_jet_curve G.w x (p*(m+t)) = G.mul (ε t)
      (G.mul (P.Φ i (e396_jet_curve G.w y (q*(m+t)))) (γ t))) :
    ∃ e z, (∀ j, |e j| ≤ (e396JetLeftSize k C:ℝ)) ∧
      E396JetHeight G.w (e396JetIntDen D k) (X^3) z ∧
      (∀ t, e396_jet_curve G.w z t = γ (t-m)) ∧
      ∀ t : ℝ, e396_jet_curve G.w x (p*t) =
        G.mul (e396_jet_curve G.w e ((p*t-((o:ℝ)-(H:ℝ)^2))/(H:ℝ)^2))
          (G.mul (P.Φ i (e396_jet_curve G.w y (q*t))) (e396_jet_curve G.w z t)) := by
  obtain ⟨e,he',hh⟩ := hε.jet_left hw hp' hH hN hl hm he
  have hγ' : G.Seq (fun t => γ (t-m)) := by
    simpa only [one_mul,sub_eq_add_neg] using hγ.reparam 1 (-(m:ℝ))
  have hz' (n : ℕ) (j : ι) : e396_clear D (γ ((n:ℝ)-m) j) := by
    simpa only [Int.cast_sub,Int.cast_natCast] using hz ((n:ℤ)-m) j
  have h' (t : ℝ) : e396_jet_curve G.w x (p*t) =
      G.mul (e396_jet_curve G.w e ((p*t-((o:ℝ)-(H:ℝ)^2))/(H:ℝ)^2))
        (G.mul (P.Φ i (e396_jet_curve G.w y (q*t))) (γ (t-m))) := by
    rw [hh]
    simpa only [add_sub_cancel] using ht (t-m)
  have hk : (1:ℝ) ≤ e396JetLeftSize k C := by exact_mod_cast e396JetLeftSize_pos k C
  obtain ⟨z,hz'',hv⟩ := P.rightJet i hw (e396JetLeftSize_pos k C) hX hH ho hp hq
    (fun j => (hx j).trans hk) (fun j => (hy j).trans hk) he' hγ' hD hz' h'
  exact ⟨e,z,he',hz'',hv,fun t => by rw [hv]; exact h' t⟩
end
end

                   
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f : α → ℕ → ℝ} {v : β → α → ℕ → ℝ} {τ : ℝ} {u d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_representatives (P : β → Prop) (r : β → β → Prop)
    (hr : ∀ i, P i → r i i) (hs : ∀ i j, r i j → r j i) (hτ : 0 < τ)
    (hb : ∀ s : Finset β, (∀ i ∈ s, P i) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j) →
      (s.card:ℝ) * τ ≤ 1) :
    ∃ s : Finset β, (∀ i ∈ s, P i) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j) ∧
      (s.card:ℝ) * τ ≤ 1 ∧ ∀ i, P i → ∃ j ∈ s, r i j := by
  classical
  by_contra hn
  have large (n : ℕ) : ∃ s : Finset β, (∀ i ∈ s, P i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j) ∧ s.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨s,hp,he,hc⟩ := ih
      have ex : ∃ i, P i ∧ ∀ j ∈ s, ¬ r i j := by
        by_contra! h
        exact hn ⟨s,hp,he,hb _ hp he,h⟩
      obtain ⟨i,hi,hu⟩ := ex
      have hi' : i ∉ s := fun h => hu i h (hr i hi)
      refine ⟨insert i s,?_,?_,by rw [card_insert_of_notMem hi',hc]⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact hi
        exact hp j hj
      intro j hj k hk hjk
      rcases mem_insert.mp hj with hji|hj' <;> rcases mem_insert.mp hk with hki|hk'
      · exact (hjk (hji.trans hki.symm)).elim
      · rw [hji]
        exact hu _ hk'
      · rw [hki]
        exact fun h => hu _ hj' (hs _ _ h)
      exact he _ hj' _ hk' hjk
  obtain ⟨n,hn⟩ := exists_nat_gt (1/τ)
  obtain ⟨s,hp,he,hc⟩ := large n
  exact ((div_lt_iff₀ hτ).mp hn).not_ge (hc ▸ hb _ hp he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.bessel_cover (P : β → Prop) (r : β → β → Prop)
    (hr : ∀ i, P i → r i i) (hs : ∀ i j, r i j → r j i) (hτ : 0 < τ)
    (hf : E396UnitBound f) (hv : ∀ i, P i → E396Bound U N (v i))
    (he : ∀ i, P i → E396Inner U N f (v i) = E396Inner U N (v i) (v i))
    (hp : ∀ i, P i → ∀ j, P j → ¬ r i j → E396Inner U N (v i) (v j) = 0)
    (ht : ∀ i, P i → τ ≤ E396Inner U N (v i) (v i)) :
    ∃ s : Finset β, (∀ i ∈ s, P i) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j) ∧
      (s.card:ℝ) * τ ≤ 1 ∧ ∀ i, P i → ∃ j ∈ s, r i j := by
  apply e396_representatives P r hr hs hτ
  intro s hk hu
  exact bessel_count hf (fun i hi => hv i (hk i hi)) (fun i hi => he i (hk i hi))
    (fun i hi j hj hij => hp i (hk i hi) j (hk j hj) (hu i hi j hj hij))
    (fun i hi => ht i (hk i hi))

variable {ι : β → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {G : ∀ i, E396Nil (ι i)} {g : ∀ i, α → ℝ → ι i → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.bessel_cover (P : β → Prop) (hτ : 0 < τ)
    (hf : E396UnitBound f) (hmin : Minimal u d U N f)
    (hN : Tendsto N (U : Filter α) atTop)
    (hc : ∀ i, P i → Fintype.card (ι i) = u) (hw : ∀ i, P i → ∀ j, (G i).w j < d)
    (hg : ∀ i, P i → (G i).Strong U N (g i)) (hs : ∀ i, P i → ∀ X, (G i).Seq (g i X))
    (hp : ∀ i, P i → (G i).Project U N (g i) f (v i))
    (ht : ∀ i, P i → τ ≤ E396Inner U N (v i) (v i)) :
    ∃ s : Finset β, (∀ i ∈ s, P i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (G i).Match (G j) U N (g i) (g j)) ∧
      (s.card:ℝ) * τ ≤ 1 ∧ ∀ i, P i → ∃ j ∈ s, (G i).Match (G j) U N (g i) (g j) := by
  apply e396_representatives P (fun i j => (G i).Match (G j) U N (g i) (g j))
    (fun _ _ => Match.refl) (fun _ _ h => h.symm) hτ
  intro s hk hu
  exact bessel_count hf hmin hN (fun i hi => hc i (hk i hi)) (fun i hi => hw i (hk i hi))
    (fun i hi => hg i (hk i hi)) (fun i hi => hs i (hk i hi))
    (fun i hi => hp i (hk i hi)) hu (fun i hi => ht i (hk i hi))
end
end

                  
section
variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N : α → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.normalize_jet {g : ℝ → ι → ℝ} (hg : G.Seq g) :
    ∃ (x : E396JetIdx G.w → ℝ) (h : ℝ → ι → ℝ),
      G.Seq h ∧ (∀ n : ℤ, e396_intPoint (h n)) ∧ (∀ j, |x j| ≤ 1) ∧
        ∀ t, e396_jet_curve G.w x t = G.mul (g t) (h t) := by
  obtain ⟨h,hh,hi,hb⟩ := hg.normalize
  choose p hp he hs using hb
  refine ⟨fun j => (p j.1).coeff j.2.val,h,hh,hi,fun j => hs _ _,?_⟩
  intro t
  exact funext fun i => (e396_jet_expand_truncate G.w p hp i t).trans (he i t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.normalize_jet [DecidableEq ι] {g : α → ℝ → ι → ℝ}
    (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X)) :
    ∃ x : α → E396JetIdx G.w → ℝ, (∀ X j, |x X j| ≤ 1) ∧
      (∀ X, G.Seq (e396_jet_curve G.w (x X))) ∧
      G.Strong U N (fun X => e396_jet_curve G.w (x X)) ∧
      (∀ X, ∀ n : ℤ, G.proj (e396_jet_curve G.w (x X) n) = G.proj (g X n)) ∧
      ∃ h : α → ℝ → ι → ℝ, (∀ X, G.Seq (h X)) ∧ (∀ X, ∀ n : ℤ, e396_intPoint (h X n)) ∧
        ∀ X t, e396_jet_curve G.w (x X) t = G.mul (g X t) (h X t) := by
  choose x h ht hi hb he using fun X => (hs X).normalize_jet
  refine ⟨x,hb,?_,?_,?_,h,ht,hi,he⟩
  · intro X
    rw [funext (he X)]
    exact (hs X).group_mul (ht X)
  · rw [show (fun X => e396_jet_curve G.w (x X)) = (fun X t => G.mul (g X t) (h X t)) from
      funext fun X => funext (he X)]
    exact hg.int_translate hs ht hi
  intro X n
  rw [he,G.proj_mul_int _ (hi X n)]


                                                                    
                                                                
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.normalize_offset (G : E396Nil ι) (g : α → ℝ → ι → ℝ)
    (hg : ∀ X, G.Seq (g X)) (n : α → ℤ) :
    ∃ (x : α → E396JetIdx G.w → ℝ) (h : α → ℝ → ι → ℝ),
      (∀ X i, |x X i| ≤ 1) ∧ (∀ X, G.Seq (h X)) ∧
      (∀ X, ∀ m : ℤ, e396_intPoint (h X m)) ∧
      (∀ X t, e396_jet_curve G.w (x X) ((n X:ℝ)+t) = G.mul (g X t) (h X t)) ∧
      ∀ (U : Ultrafilter α) (N : α → ℕ),
        G.Match G U N g (fun X t => e396_jet_curve G.w (x X) ((n X:ℝ)+t)) := by
  choose x r hr hi hb he using fun X => ((hg X).reparam 1 (-(n X:ℝ))).normalize_jet
  let h (X : α) (t : ℝ) := r X ((n X:ℝ)+t)
  have hs (X : α) : G.Seq (h X) := by
    simpa only [one_mul,add_comm,h] using (hr X).reparam 1 (n X)
  have hz (X : α) (m : ℤ) : e396_intPoint (h X m) := by
    simpa only [h,Int.cast_add] using hi X (n X + m)
  have hu (X : α) (t : ℝ) : e396_jet_curve G.w (x X) ((n X:ℝ)+t) =
      G.mul (g X t) (h X t) := by
    rw [he]
    rw [one_mul,add_right_comm (n X:ℝ),add_neg_cancel,zero_add]
  refine ⟨x,h,hb,hs,hz,hu,?_⟩
  intro U N
  have hq : G.Rational U h :=
    ⟨hs,fun i => ⟨1,by decide,Filter.Eventually.of_forall fun X m => by
      simpa only [e396_clear,Nat.cast_one,one_mul] using hz X m i⟩⟩
  apply E396Nil.Match.symm
  refine ⟨Morphism.ident G,Morphism.Submersion.ident G,Function.injective_id,
    _,h,Smooth.zero,hq,Filter.Eventually.of_forall ?_⟩
  intro X t
  dsimp only
  rw [hu,G.zero_mul]
  rfl
end

               
section
open Filter Finset Topology
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {s : E396Sample U N V M} {d m : ℕ} {f k : α → ℕ → ℝ} {v b : β → ℕ → ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Detect (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ) (g : α → ℝ → ι → ℝ)
    (f : α → ℕ → ℝ) : Prop :=
  ∃ k, G.Sees U N g k ∧ E396Inner U N f k ≠ 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.detect {a : α → ℝ → κ → ℝ}
    (hm : G.Match H U N g a) : G.Detect U N g f ↔ H.Detect U N a f := by
  unfold Detect
  simp only [hm.sees_iff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.pos_iff (hp : G.Project U N g f k) (hf : E396Bound U N f) :
    0 < E396Inner U N k k ↔ G.Detect U N g f := by
  constructor
  · intro hn
    by_contra h
    apply hn.ne'
    rw [← hp.energy hf]
    exact hp.approx.orth hp.bound hf (fun p h' => by
      by_contra he
      exact h ⟨p,h',he⟩)
  rintro ⟨p,hp',he⟩
  have hc := E396Inner.cauchy hp.bound hp'.bound
  have h := hp.orth p hp'
  rw [E396Inner.sub_left hf hp.bound hp'.bound] at h
  have hi := (sq_pos_of_ne_zero (show E396Inner U N k p ≠ 0 from (sub_eq_zero.mp h) ▸ he)).trans_le hc
  exact pos_of_mul_pos_left hi (E396Inner.nonneg hp'.bound)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.detect (hs : s.Structured d f v) (bf : E396UnitBound f)
    (bv : E396UnitBound v) (hg : ∀ X, G.Seq (g X)) :
    G.Detect U N g f ↔ G.Detect V M (s.path g) v := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨s.read k,s.sees hk,fun he => h ((hs.inner_sees bf bv hg hk).trans he)⟩
  rintro ⟨l,hl,h⟩
  obtain ⟨k,hk,he⟩ := s.reflect hl
  refine ⟨k,hk,fun hz => h ?_⟩
  rw [E396Inner.congr_right (bv.bound V M) he (s.bound hk.bound),← hs.inner_sees bf bv hg hk,hz]

variable [DecidableEq ι] [DecidableEq κ]

                                                                              
                                                                               
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.source (hs : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v)
    (hmin : E396Nil.Minimal (Fintype.card κ) d V M v)
    (hw : ∀ i,H.w i < d) (hh : H.Strong V M h) (sh : ∀ Y,H.Seq (h Y)) (hn : H.Detect V M h v) :
    ∃ a : α → ℝ → κ → ℝ, (∀ X,H.Seq (a X)) ∧ H.Strong U N a ∧
      H.Detect U N a f ∧ H.Match H V M h (s.path a) := by
  obtain ⟨z,hz⟩ := H.project_exists s.sampled h bv
  have hp := (hz.pos_iff (bv.bound V M)).mpr hn
  by_contra no
  apply hp.ne'
  rw [← hz.energy (bv.bound V M)]
  apply E396Inner.zero_of_approx (bv.bound V M) hz.bound
  intro ε hε
  obtain ⟨μ,fi,de,A,y,l,_,hy,sy,hl,_,he⟩ := hs ε hε
  refine ⟨s.read l,s.bound hl.bound,?_,he⟩
  rw [E396Inner.comm]
  apply hz.orth_nonimage (bv.bound _ _) hmin hw hh (s.strong hy sy) sh (s.seq sy) s.sampled _ (s.sees hl)
  rintro ⟨T,hT,ht⟩
  let a := fun X t => T.F (y X t)
  have sa : ∀ X,H.Seq (a X) := fun X => (sy X).map hT.1.real
  have ha : H.Strong U N a :=
    (show H.Image A U N a y from
      ⟨T,hT,E396Nil.Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl)⟩).strong hy sy
  have hm : H.Match H V M h (s.path a) := by
    obtain ⟨L,R,hL,hR,he⟩ := ht
    exact ⟨_,E396Nil.Morphism.Submersion.ident H,Function.injective_id,L,R,hL,hR,he⟩
  exact no ⟨a,sa,ha,(hs.detect bf bv sa).mpr (hm.detect.mp hn),hm⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.minimal (hs : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v)
    (hmin : E396Nil.Minimal m d U N f) : E396Nil.Minimal m d V M v := by
  induction m with
  | zero => intro κ fi de H h hc; omega
  | succ m ih =>
    have hm : E396Nil.Minimal m d U N f := by
      intro κ fi de H h hc
      exact hmin H h (by omega)
    intro κ fi de H h hc hw hh sh p hp
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt|he
    · exact ih hm H h hlt hw hh sh p hp
    by_contra hne
    obtain ⟨a,sa,ha,⟨k,hk,h'⟩,_⟩ := hs.source bf bv (he.symm ▸ ih hm) hw hh sh ⟨p,hp,hne⟩
    exact h' (hmin H a hc hw ha sa k hk)
end
end

                    
section
open Filter Finset Function Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {s : E396Sample U N V M} {d : ℕ}
    {f k l : α → ℕ → ℝ} {v b : β → ℕ → ℝ}
    {ι : Type} [Fintype ι] {G : E396Nil ι} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.close_right (bf : E396Bound U N f) (h : E396Close U N k l)
    (bl : E396Bound U N l) : E396Distance U N f k = E396Distance U N f l := by
  rw [E396Distance.expand bf (h.bound bl),E396Distance.expand bf bl,
    E396Inner.congr_right bf h bl,E396Inner.congr h h bl bl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.reflect_approx (s : E396Sample U N V M)
    (bv : E396Bound V M v) (hv : G.Approx V M (s.path g) v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p, G.Sees U N g p ∧ E396Distance V M v (s.read p) < ε := by
  obtain ⟨q,hq,he⟩ := hv _ hε
  obtain ⟨p,hp,hc⟩ := s.reflect hq
  rw [E396Distance.close_right bv hc (s.bound hp.bound)] at he
  exact ⟨p,hp,he⟩

                                                                  
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.regular_of_inner (s : E396Sample U N V M)
    (hg : ∀ X, G.Seq (g X)) (bk : E396Bound U N k) (bb : E396Bound V M b)
    (hk : G.Approx U N g k) (hb : G.Approx V M (s.path g) b)
    (hi : ∀ p, G.Sees U N g p → E396Inner U N k p = E396Inner V M b (s.read p)) :
    s.Regular G g k b ∧ E396Inner U N k k = E396Inner V M b b := by
  have hd (p) (hp : G.Sees U N g p) :
      E396Distance U N k p - E396Distance V M b (s.read p) =
      E396Inner U N k k - E396Inner V M b b := by
    rw [E396Distance.expand bk hp.bound,E396Distance.expand bb (s.bound hp.bound),
      hi p hp,s.inner hg hg hp hp]
    ring
  have he : E396Inner U N k k = E396Inner V M b b := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨p,hp,he⟩ := hk _ (sub_pos.mpr h)
      linarith only [he,hd p hp,E396Distance.nonneg bb (s.bound hp.bound)]
    · by_contra! h
      obtain ⟨p,hp,he⟩ := s.reflect_approx bb hb _ (sub_pos.mpr h)
      linarith only [he,hd p hp,E396Distance.nonneg bk hp.bound]
  refine ⟨?_,he⟩
  intro ε hε
  obtain ⟨p,hp,hp'⟩ := hk _ hε
  exact ⟨p,hp,hp',by linarith only [hp',hd p hp,he]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.project_inner_bound (hf : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b)
    {p : α → ℕ → ℝ} (hp : G.Sees U N g p) :
    E396Inner U N k p = E396Inner V M b (s.read p) := by
  have ho := hk.orth p hp
  have ht := hb.orth _ (s.sees hp)
  rw [E396Inner.sub_left bf hk.bound hp.bound,sub_eq_zero] at ho
  rw [E396Inner.sub_left bv hb.bound (s.bound hp.bound),sub_eq_zero] at ht
  exact ho.symm.trans ((hf.inner_sees_bound bf bv hg hp).trans ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.projects_bound (hf : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b) :
    s.Regular G g k b ∧ E396Inner U N k k = E396Inner V M b b :=
  s.regular_of_inner hg hk.bound hb.bound hk.approx hb.approx
    (fun _ hp => hf.project_inner_bound bf bv hg hk hb hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.projects (hf : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b) :
    s.Regular G g k b ∧ E396Inner U N k k = E396Inner V M b b :=
  hf.projects_bound (bf.bound _ _) (bv.bound _ _) hg hk hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.project_distance_bound (hf : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b)
    {p : α → ℕ → ℝ} (hp : G.Sees U N g p) :
    E396Distance U N k p = E396Distance V M b (s.read p) := by
  rw [E396Distance.expand hk.bound hp.bound,E396Distance.expand hb.bound (s.bound hp.bound),
    (hf.projects_bound bf bv hg hk hb).2,hf.project_inner_bound bf bv hg hk hb hp,
    s.inner hg hg hp hp]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.project_distance (hf : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b)
    {p : α → ℕ → ℝ} (hp : G.Sees U N g p) :
    E396Distance U N k p = E396Distance V M b (s.read p) :=
  hf.project_distance_bound (bf.bound _ _) (bv.bound _ _) hg hk hb hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.approx_iff (hf : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v) (hg : ∀ X, G.Seq (g X)) :
    G.Approx U N g f ↔ G.Approx V M (s.path g) v := by
  constructor
  · intro ha ε hε
    obtain ⟨p,hp,he⟩ := ha _ hε
    exact ⟨_,s.sees hp,(hf.distance_sees bf bv hg hp).symm.trans_lt he⟩
  · intro ha ε hε
    obtain ⟨p,hp,he⟩ := s.reflect_approx (bv.bound V M) ha _ hε
    exact ⟨_,hp,(hf.distance_sees bf bv hg hp).trans_lt he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Regular.structured [DecidableEq ι] (hr : s.Regular G g k b)
    (hw : ∀ i, G.w i < d) (hs : G.Strong U N g) (hg : ∀ X, G.Seq (g X)) :
    s.Structured d k b := by
  intro ε hε
  obtain ⟨p,hp,he,he'⟩ := hr _ hε
  exact ⟨ι,inferInstance,inferInstance,G,g,p,hw,hs,hg,hp,he,he'⟩



                                                                     
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.project_sequence_bound (hf : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b) :
    ∃ p : ℕ → α → ℕ → ℝ, (∀ j, G.Sees U N g (p j)) ∧ (∀ j, E396UnitBound (p j)) ∧
      (∀ j, E396Distance U N k (p j) = E396Distance V M b (s.read (p j))) ∧
      Tendsto (fun j => E396Distance U N k (p j)) atTop (𝓝 0) ∧
      Tendsto (fun j => E396Distance V M b (s.read (p j))) atTop (𝓝 0) := by
  let e (j : ℕ) := (1:ℝ) / (j+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc (j : ℕ) : ∃ z, G.Sees U N g z ∧ E396UnitBound z ∧ E396Distance U N k z < e j := by
    obtain ⟨z,hz,hz'⟩ := hk.approx (e j) (by unfold e; positivity)
    exact ⟨_,hz.clip,fun _ _ => E396Nil.clip_bound _,(E396Distance.clip hk.unit hz.bound).trans_lt hz'⟩
  choose p hp hu hm using hc
  have hd (j) := hf.project_distance_bound bf bv hg hk hb (hp j)
  have ht : Tendsto (fun j => E396Distance U N k (p j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun j => E396Distance.nonneg hk.bound (hp j).bound) (fun j => (hm j).le)
  exact ⟨p,hp,hu,hd,ht,ht.congr' (Eventually.of_forall hd)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.project_sequence (hf : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v) (hg : ∀ X, G.Seq (g X))
    (hk : G.Project U N g f k) (hb : G.Project V M (s.path g) v b) :
    ∃ p : ℕ → α → ℕ → ℝ, (∀ j, G.Sees U N g (p j)) ∧ (∀ j, E396UnitBound (p j)) ∧
      (∀ j, E396Distance U N k (p j) = E396Distance V M b (s.read (p j))) ∧
      Tendsto (fun j => E396Distance U N k (p j)) atTop (𝓝 0) ∧
      Tendsto (fun j => E396Distance V M b (s.read (p j))) atTop (𝓝 0) :=
  hf.project_sequence_bound (bf.bound _ _) (bv.bound _ _) hg hk hb
end
end

                
section
open Filter Finset Topology
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {s : E396Sample U N V M} {d m : ℕ} {f k l : α → ℕ → ℝ} {v b : β → ℕ → ℝ}
    {ι κ J : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → κ → ℝ} {τ : ℝ} {A : Finset J}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Packets [DecidableEq ι] (G : E396Nil ι) (d : ℕ) (τ : ℝ)
    (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ)
    (A : Finset J) (a : J → α → ℝ → ι → ℝ) (z : J → α → ℕ → ℝ) : Prop where
  minimal : E396Nil.Minimal (Fintype.card ι) d U N f
  seq : ∀ i ∈ A, ∀ X, G.Seq (a i X)
  strong : ∀ i ∈ A, G.Strong U N (a i)
  project : ∀ i ∈ A, G.Project U N (a i) f (z i)
  large : ∀ i ∈ A, τ < E396Inner U N (z i) (z i)
  apart : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ G.Match G U N (a i) (a j)
  full : ∀ g k, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Project U N g f k →
    τ < E396Inner U N k k → ∃ i ∈ A, G.Match G U N g (a i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.congr (hp : G.Project U N g f k) (hf : E396Bound U N f)
    (hl : E396Bound U N l) (he : E396Distance U N f l = 0) : G.Project U N g l k := by
  refine ⟨hp.unit,hp.approx,fun p h => ?_⟩
  have hh := hp.orth p h
  rw [E396Inner.sub_left hf hp.bound h.bound,E396Inner.congr_distance hf hl h.bound he] at hh
  rwa [E396Inner.sub_left hl hp.bound h.bound]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Minimal.congr (hm : E396Nil.Minimal m d U N f)
    (hf : E396Bound U N f) (hl : E396Bound U N l) (he : E396Distance U N f l = 0) :
    E396Nil.Minimal m d U N l := by
  intro κ fi de H g hc hw hs hg p hp
  rw [← E396Inner.congr_distance hf hl hp.bound he]
  exact hm H g hc hw hs hg p hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.same (hp : G.Project U N g f k) (hf : E396Bound U N f)
    {a : α → ℝ → κ → ℝ} (hq : H.Project U N a f l)
    (hm : G.Match H U N g a) : E396Distance U N k l = 0 ∧
      E396Inner U N k k = E396Inner U N l l := by
  have he := (hm.project_iff.mp hp).unique hf hq
  refine ⟨he,?_⟩
  rw [E396Inner.congr_distance hp.bound hq.bound hp.bound he,E396Inner.comm _ _ l k,
    E396Inner.congr_distance hp.bound hq.bound hq.bound he]

omit [Fintype ι] [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.image {a : α → ℝ → κ → ℝ} (s : E396Sample U N V M)
    (hm : G.Image H U N g a) : G.Image H V M (s.path g) (s.path a) := by
  have h₁ : ∀ᶠ Y in (V : Filter β), |((s.p Y:ℤ):ℝ)| * M Y ≤ 1 * N (s.π Y) := by
    filter_upwards [s.inside] with Y he
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),one_mul]
    exact_mod_cast (Nat.le_add_left _ _).trans he
  have h₂ : ∀ᶠ Y in (V : Filter β), |((s.q Y:ℤ):ℝ)| ≤ 1 * N (s.π Y) := by
    filter_upwards [s.inside] with Y he
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),one_mul]
    exact_mod_cast (Nat.le_add_right _ _).trans he
  unfold path
  simpa only [Int.cast_natCast] using hm.affine s.base (by norm_num : (0:ℝ) ≤ 1) h₁ h₂

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.match_orbits {a : α → ℝ → κ → ℝ} (s : E396Sample U N V M)
    (hm : G.Match H U N g a) : G.Match H V M (s.path g) (s.path a) :=
  (s.image hm.image).match_of_mutual (s.image hm.symm.image)

variable [DecidableEq ι] {a : J → α → ℝ → ι → ℝ} {z : J → α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.congr (p : G.Packets d τ U N f A a z)
    (hf : E396Bound U N f) (hl : E396Bound U N l) (he : E396Distance U N f l = 0) :
    G.Packets d τ U N l A a z := by
  refine ⟨E396Nil.Minimal.congr p.minimal hf hl he,p.seq,p.strong,
    fun i hi => (p.project i hi).congr hf hl he,p.large,p.apart,?_⟩
  intro g k sg hg hp hk
  exact p.full g k sg hg (hp.congr hl hf (by rwa [E396Distance.comm])) hk

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.agree {B : Finset κ} {a' : κ → α → ℝ → ι → ℝ}
    {z' : κ → α → ℕ → ℝ} (p : G.Packets d τ U N f A a z) (q : G.Packets d τ U N f B a' z')
    (hf : E396Bound U N f) (i : J) (hi : i ∈ A) :
    ∃! j, j ∈ B ∧ G.Match G U N (a i) (a' j) ∧ E396Distance U N (z i) (z' j) = 0 := by
  obtain ⟨j,hj,h⟩ := q.full _ _ (p.seq i hi) (p.strong i hi) (p.project i hi) (p.large i hi)
  refine ⟨j,⟨hj,h,((p.project i hi).same hf (q.project j hj) h).1⟩,?_⟩
  rintro k ⟨hk,hk',_⟩
  by_contra hn
  exact q.apart k hk j hj hn (hk'.symm.trans h)
end
end

                
section
open Function Finset Filter
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.unindexMap (G : E396Nil ι) (e : ι ≃ κ) : (G.reindex e).Morphism G where
  F x := x ∘ e
  mul := by
    intro x y
    funext j
    simp [reindex,comp_def]
  poly := fun i => ⟨_,.var (e i)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.factor_reindex (G : E396Nil ι) (e : ι ≃ κ) :
    G.Factor (G.reindex e) U N g (fun X t => g X t ∘ e.symm) := by
  refine ⟨G.unindexMap e,_,_,?_,fun _ hx i => hx (e i),Smooth.zero,Rational.zero,?_⟩
  · intro j
    simpa only [reindex_w,Equiv.symm_apply_apply,comp_apply,unindexMap] using
      E396WPoly.var (rat:=true) (w:=(G.reindex e).w) (e j)
  · exact Eventually.of_forall fun X t => by
      simp only [G.zero_mul,G.mul_zero,unindexMap]
      funext i
      simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Candidate (α : Type*) (d : ℕ) where
  dim : ℕ
  group : E396Nil (Fin dim)
  path : α → ℝ → Fin dim → ℝ
  seq : ∀ X, group.Seq (path X)
  weight : ∀ i, group.w i < d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.OrbitCode (G : E396Nil ι) (d : ℕ) where
  dim : ℕ
  group : E396Nil (Fin dim)
  map : group.Morphism G
  bound : ι → ℕ
  den : ι → ℕ
  weight : ∀ i, group.w i < d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.OrbitCode.instCountable [Finite ι] : Countable (G.OrbitCode d) := by
  have _countGroups (n : ℕ) : Countable (E396Nil (Fin n)) := E396Nil.instCountable
  have _countMaps (n : ℕ) (H : E396Nil (Fin n)) : Countable (H.Morphism G) :=
    E396Nil.Morphism.instCountable
  let code := fun c : G.OrbitCode d =>
    (⟨c.dim,c.group,c.map,c.bound,c.den⟩ :
      Σ n, Σ K : E396Nil (Fin n), K.Morphism G × (ι → ℕ) × (ι → ℕ))
  have hc : Injective code := by
    rintro ⟨m,M,S,B,D,hS⟩ ⟨n,K,T,C,E,hT⟩ h
    change (⟨m,M,S,B,D⟩ :
      Σ n, Σ K : E396Nil (Fin n), K.Morphism G × (ι → ℕ) × (ι → ℕ)) = ⟨n,K,T,C,E⟩ at h
    cases h
    rfl
  exact hc.countable

variable (c : G.OrbitCode d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.OrbitCode.choose_path (m : ℕ) (x : ℝ → ι → ℝ) :
    ∃ y, c.group.Seq y ∧
      ((∃ z, c.group.Seq z ∧ c.map.LocalTrack c.bound c.den m x z) →
        c.map.LocalTrack c.bound c.den m x y) := by
  by_cases hx : ∃ z, c.group.Seq z ∧ c.map.LocalTrack c.bound c.den m x z
  · obtain ⟨z,hz,he⟩ := hx
    exact ⟨z,hz,fun _ => he⟩
  exact ⟨_,c.group.seq_const 0,fun h => (hx h).elim⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.OrbitCode.choose (N : α → ℕ) (g : α → ℝ → ι → ℝ) : E396Nil.Candidate α d where
  dim := c.dim
  group := c.group
  path X := (c.choose_path (N X) (g X)).choose
  seq X := (c.choose_path (N X) (g X)).choose_spec.1
  weight := c.weight

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.OrbitCode.chosen [Finite ι] (ht : c.map.Filtered) (hi : c.map.Integral)
    (hd : ∀ i, 0 < c.den i) (h : α → ℝ → Fin c.dim → ℝ) (hh : ∀ X, c.group.Seq (h X))
    (he : ∀ᶠ X in (U : Filter α), c.map.LocalTrack c.bound c.den (N X) (g X) (h X)) :
    G.Factor c.group U N g (c.choose N g).path := by
  have ha : c.map.Track U N g (c.choose N g).path := by
    refine c.map.track_iff_local.mpr ⟨c.bound,c.den,hd,?_⟩
    filter_upwards [he] with X hx
    exact (c.choose_path (N X) (g X)).choose_spec.2 ⟨h X,hh X,hx⟩
  obtain ⟨a,b,ha,hb,hv⟩ := ha
  exact ⟨_,a,b,ht,hi,ha,hb,hv⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.select_code [Finite ι] [Fintype κ] (hx : G.Factor H U N g h)
    (hw : ∀ i, H.w i < d) (hh : ∀ X, H.Seq (h X)) :
    ∃ c : G.OrbitCode d, (∑ i, c.group.w i) = (∑ i, H.w i) ∧
      G.Factor c.group U N g (c.choose N g).path := by
  let e := Fintype.equivFin κ
  let a := fun X t => h X t ∘ e.symm
  obtain ⟨T,l,r,ht,hi,hl,hr,he⟩ := hx.trans (H.factor_reindex e)
  have ht' : T.Track U N g a := ⟨l,r,hl,hr,he⟩
  obtain ⟨B,D,hd,hu⟩ := T.track_iff_local.mp ht'
  let c : G.OrbitCode d := ⟨_,_,T,B,D,fun i => hw (e.symm i)⟩
  exact ⟨c,Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
    c.chosen ht hi hd a (fun X => H.reindexSeq e (hh X)) hu⟩

end
end

                   
section
open Function Finset Filter
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.select_strong [Finite ι] [Fintype κ] (hx : G.Factor H U N g h)
    (hw : ∀ i, H.w i < d) (hh : ∀ X, H.Seq (h X)) :
    ∃ c : G.OrbitCode d, c.group.Strong U N (c.choose N g).path ∧
      G.Factor c.group U N g (c.choose N g).path := by
  classical
  generalize he : (∑ i, H.w i) = k
  induction k using Nat.strong_induction_on generalizing κ with
  | ind k ih =>
    obtain ⟨c,hc,hf⟩ := hx.select_code hw hh
    by_cases hs : c.group.Strong U N (c.choose N g).path
    · exact ⟨c,hs,hf⟩
    have hc' : ∀ i, c.group.w i ≤ d-1 := fun i => Nat.le_sub_one_of_lt (c.weight i)
    obtain ⟨μ,hμ,A,y,ha,hs',hy,hv⟩ := E396Nil.factor_smaller hc' (c.choose N g).seq hs
    have ha' (j) : A.w j < d := by
      have := A.pos j
      have := ha j
      omega
    exact ih _ (hs'.trans_eq (hc.trans he)) (hf.trans hv.factor) ha' hy rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.candidates [Fintype ι] (N : α → ℕ)
    (hw : ∀ i, G.w i < d) (hg : ∀ X, G.Seq (g X)) :
    ∃ c : ℕ → E396Nil.Candidate α d, ∀ U : Ultrafilter α, ∃ n,
      (c n).group.Strong U N (c n).path ∧ G.Factor (c n).group U N g (c n).path := by
  let e := Fintype.equivFin ι
  have : Nonempty (G.OrbitCode d) :=
    ⟨⟨_,_,G.unindexMap e,0,0,fun j => hw (e.symm j)⟩⟩
  have := E396Nil.OrbitCode.instCountable (G:=G) (d:=d)
  obtain ⟨p,hp⟩ := exists_surjective_nat (G.OrbitCode d)
  refine ⟨fun n => (p n).choose N g,?_⟩
  intro U
  obtain ⟨c,hs,hu⟩ := (E396Nil.Factor.refl (G:=G) (U:=U) (N:=N)).select_strong hw hg
  obtain ⟨n,rfl⟩ := hp c
  exact ⟨n,hs,hu⟩

end
end

               
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter Ω} {N : Ω → ℕ}
    {g : Ω → ℝ → ι → ℝ} {f k : Ω → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.trial (G : E396Nil ι) (N : Ω → ℕ) (g : Ω → ℝ → ι → ℝ) (j : ℕ) (X : Ω) (n : ℕ) : ℝ :=
  E396Nil.clip (G.plotTest N g j X n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trial_sees (G : E396Nil ι) (U : Ultrafilter Ω) (N : Ω → ℕ)
    (g : Ω → ℝ → ι → ℝ) (j : ℕ) : G.Sees U N g (G.trial N g j) :=
  (G.plotTest_sees U N g j).clip

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trial_unit (G : E396Nil ι) (N : Ω → ℕ)
    (g : Ω → ℝ → ι → ℝ) (j : ℕ) : E396UnitBound (G.trial N g j) := fun _ _ => clip_bound _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_plot_trial_diff {x a b : ℝ} (hx : |x| ≤ 1) :
    |(x-E396Nil.clip a)^2 - (x-E396Nil.clip b)^2| ≤ 4 * |a-b| := by
  let c := E396Nil.clip
  have he : |x-c a + (x-c b)| ≤ 4 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
    linarith [(show |c a| ≤ 1 from E396Nil.clip_bound _), (show |c b| ≤ 1 from E396Nil.clip_bound _)]
  rw [sq_sub_sq,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm]
  exact mul_le_mul he (E396Nil.clip_contract a b) (abs_nonneg _) (by norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.trial_le (hk : G.Sees U N g k) (hf : E396UnitBound f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, E396Distance U N f (G.trial N g j) ≤ E396Distance U N f k + δ := by
  obtain ⟨j,hj⟩ := hk.test_approx (δ/4) (by positivity)
  have he : |E396Distance U N f (G.trial N g j) -
      E396Distance U N f (fun X n => E396Nil.clip (k X n))| ≤ δ := by
    refine le_of_tendsto (((E396Distance.tendsto (hf.bound U N) (G.trial_sees U N g j).bound).sub
      (E396Distance.tendsto (hf.bound U N) hk.clip.bound)).abs) ?_
    filter_upwards [hj] with X hx
    rw [← expect_sub_distrib]
    refine e396_plot_expect_bound hδ.le fun n hn => ?_
    refine (e396_plot_trial_diff (a:=G.plotTest N g j X n) (b:=k X n) (hf X n)).trans ?_
    rw [abs_sub_comm]
    linarith [hx n hn]
  exact ⟨j,(sub_le_iff_le_add'.mp (abs_le.mp he).2).trans
    (add_le_add (E396Distance.clip hf hk.bound) le_rfl)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.continuous (N : Ω → ℕ) (hf : E396UnitBound f) (hk : E396UnitBound k) :
    Continuous (fun U : Ultrafilter Ω => E396Distance U N f k) := by
  refine E396Law.continuous_limUnder _ (C:=2*2) (fun X => ?_)
  refine e396_plot_expect_bound (by norm_num) (fun n _ => ?_)
  simp only [Pi.sub_apply,abs_mul]
  have h : |f X n - k X n| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hf X n,hk X n])
  exact mul_le_mul h h (abs_nonneg _) (by norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.trialInf (G : E396Nil ι) (N : Ω → ℕ) (g : Ω → ℝ → ι → ℝ)
    (f : Ω → ℕ → ℝ) (U : Ultrafilter Ω) :=
  ⨅ j, E396Distance U N f (G.trial N g j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trialInf_measurable [MeasurableSpace (Ultrafilter Ω)]
    [BorelSpace (Ultrafilter Ω)] (G : E396Nil ι) (N : Ω → ℕ) (g : Ω → ℝ → ι → ℝ)
    (hf : E396UnitBound f) : Measurable (G.trialInf N g f) :=
  Measurable.iInf (fun j => (E396Distance.continuous N hf (G.trial_unit N g j)).measurable)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trialInf_le (hf : E396UnitBound f) (k) (hk : G.Sees U N g k) :
    G.trialInf N g f U ≤ E396Distance U N f k := by
  refine le_of_forall_pos_le_add (fun δ hd => ?_)
  obtain ⟨j,hj⟩ := hk.trial_le hf hd
  refine (ciInf_le ?_ j).trans hj
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact E396Distance.nonneg (hf.bound U N) (G.trial_sees U N g i).bound
end
end

              
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter Ω} {N : Ω → ℕ}
    {g : Ω → ℝ → ι → ℝ} {f k : Ω → ℕ → ℝ}

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.choose_index (L : E396Law Ω) (P : Ultrafilter Ω → ℕ → Prop)
    (hp : ∀ U, ∃ n, P U n) (hm : ∀ n, MeasurableSet {U | P U n}) :
    ∃ r : Ω → ℕ, ∀ᵐ U ∂L.μ, ∃ n, P U n ∧ ∀ᶠ X in (U : Filter Ω), r X = n := by
  classical
  let c (U : Ultrafilter Ω) := Nat.find (hp U)
  have hc (n) : MeasurableSet {U | c U = n} := by
    have he : {U | c U = n} = {U | P U n} ∩ ⋂ j, ⋂ (_ : j < n), {U | P U j}ᶜ := by
      ext U
      simp only [c,Set.mem_ofPred,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Nat.find_eq_iff]
    rw [he]
    exact (hm n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  obtain ⟨r,hr⟩ := L.internal_fibers c hc
  exact ⟨r,hr.mono fun U h => ⟨c U, Nat.find_spec (hp U), h⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.pickTrial (L : E396Law Ω) (G : E396Nil ι) (N : Ω → ℕ)
    (g : Ω → ℝ → ι → ℝ) (hf : E396UnitBound f) {δ : ℝ} (hd : 0 < δ) :
    ∃ p, E396UnitBound p ∧ ∀ᵐ U ∂L.μ, G.Sees U N g p ∧
      E396Distance U N f p < G.trialInf N g f U + δ := by
  let P (U : Ultrafilter Ω) (n : ℕ) :=
    E396Distance U N f (G.trial N g n) < G.trialInf N g f U + δ
  have hp (U : Ultrafilter Ω) : ∃ n, P U n := by
    have hn : (Set.range (fun n => E396Distance U N f (G.trial N g n))).Nonempty :=
      Set.range_nonempty _
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt hn
      (lt_add_of_pos_right (G.trialInf N g f U) hd)
    exact ⟨j,hj⟩
  have hm (n) : MeasurableSet {U | P U n} :=
    measurableSet_lt (E396Distance.continuous N hf (G.trial_unit N g n)).measurable
      ((G.trialInf_measurable N g hf).add_const δ)
  obtain ⟨r,hr⟩ := L.choose_index P hp hm
  let p := fun X => G.trial N g (r X) X
  have hu : E396UnitBound p := fun X n => G.trial_unit N g (r X) X n
  refine ⟨p,hu,?_⟩
  filter_upwards [hr] with U hU
  obtain ⟨j,hj,he⟩ := hU
  have h : ∀ᶠ X in (U : Filter Ω), p X = G.trial N g j X := by
    filter_upwards [he] with X he
    simp only [p,he]
  refine ⟨?_,?_⟩
  · obtain ⟨d,hD,hv⟩ := G.trial_sees U N g j
    refine ⟨d,hD,hv.congr ?_⟩
    intro ε hε
    filter_upwards [h] with X hx n hn
    simp [hx,hε.le]
  · have hδ : E396Distance U N f p = E396Distance U N f (G.trial N g j) := by
      refine tendsto_nhds_unique (E396Distance.tendsto (hf.bound _ _) (hu.bound _ _))
        ((E396Distance.tendsto (hf.bound U N) (G.trial_unit N g j |>.bound U N)).congr' ?_)
      filter_upwards [h] with X hx
      simp only [hx]
    rw [hδ]
    exact hj
end
end

                 
section
open Filter Finset Function Topology
section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {s : E396Sample U N V M} {d e u : ℕ} {f : α → ℕ → ℝ} {v : β → ℕ → ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → κ → ℝ}

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.test_iff (hs : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hg : ∀ X, G.Seq (g X)) :
    (∀ n, E396Inner U N f (G.plotTest N g n) = 0) ↔
    (∀ n, E396Inner V M v (G.plotTest M (s.path g) n) = 0) := by
  rw [← G.orth_iff_tests g bf,← G.orth_iff_tests (s.path g) bv]
  constructor
  · intro h p hp
    obtain ⟨k,hk,hc⟩ := s.reflect hp
    rw [E396Inner.congr_right bv hc (s.bound hk.bound),← hs.inner_sees_bound bf bv hg hk]
    exact h _ hk
  intro h k hk
  rw [hs.inner_sees_bound bf bv hg hk]
  exact h _ (s.sees hk)

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.factor_tests (hs : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hg : ∀ X, G.Seq (g X))
    (hf : ∀ c : G.FactorCode, c.dim < u → ∀ n : ℕ,
      E396Inner U N f (c.group.plotTest N (c.read g) n) = 0) :
    ∀ c : G.FactorCode, c.dim < u → ∀ n : ℕ,
      E396Inner V M v (c.group.plotTest M (c.read (s.path g)) n) = 0 :=
  fun c hc => (hs.test_iff bf bv (c.seq hg)).mp (hf c hc)

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.minimal_of_tests (hs : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hgs : G.Strong U N g)
    (hg : ∀ X, G.Seq (g X)) (ha : G.Approx V M (s.path g) v)
    (hf : ∀ c : G.FactorCode, c.dim < Fintype.card ι → ∀ n : ℕ,
      E396Inner U N f (c.group.plotTest N (c.read g) n) = 0) (e : ℕ) :
    E396Nil.Minimal (Fintype.card ι) e V M v :=
  ha.minimal_of_tests bv (hs.factor_tests bf bv hg hf) (s.strong hgs hg)
    (s.seq hg) s.sampled e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.orth_nonimage (hs : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v) (hgs : G.Strong U N g)
    (hg : ∀ X, G.Seq (g X)) (ha : G.Approx V M (s.path g) v)
    (hf : ∀ c : G.FactorCode, c.dim < Fintype.card ι → ∀ n : ℕ,
      E396Inner U N f (c.group.plotTest N (c.read g) n) = 0)
    (hhs : H.Strong V M h) (hh : ∀ Y, H.Seq (h Y)) (hn : ¬ G.Image H V M (s.path g) h)
    {k : β → ℕ → ℝ} (hk : H.Sees V M h k) : E396Inner V M v k = 0 :=
  ha.orth_nonimage_tests bv (hs.factor_tests bf bv hg hf) (s.strong hgs hg) hhs
    (s.seq hg) hh s.sampled hn hk

end
end

                
section
open Filter Finset Topology
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {s : E396Sample U N V M} {d m : ℕ} {f k l : α → ℕ → ℝ} {v b : β → ℕ → ℝ}
    {ι κ J : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {τ : ℝ} {A : Finset J} {a : J → α → ℝ → ι → ℝ} {z : J → α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.sample (p : G.Packets d τ U N f A a z)
    (ht : 0 ≤ τ) (hw : ∀ i,G.w i < d)
    (hf : E396UnitBound f) (hv : E396UnitBound v) (hs : s.Structured d f v) :
    ∃ b : J → β → ℕ → ℝ, G.Packets d τ V M v A (fun i => s.path (a i)) b ∧
      ∀ i ∈ A, s.Regular G (a i) (z i) (b i) ∧
        ∀ k, G.Sees U N (a i) k → E396Distance U N (z i) k = E396Distance V M (b i) (s.read k) := by
  choose b hb using fun i => G.project_exists s.sampled (s.path (a i)) hv
  have he (i) (hi : i ∈ A) := hs.projects hf hv (p.seq i hi) (p.project i hi) (hb i)
  have hlo (i) (hi : i ∈ A) : τ < E396Inner V M (b i) (b i) := (p.large i hi).trans_eq (he i hi).2
  have hmin : E396Nil.Minimal (Fintype.card ι) d V M v := hs.minimal hf hv p.minimal
  refine ⟨b,⟨hmin,fun i hi => s.seq (p.seq i hi),fun i hi => s.strong (p.strong i hi) (p.seq i hi),
    fun i _ => hb i,hlo,?_,?_⟩,fun i hi => ⟨(he i hi).1,
      fun _ hk => hs.project_distance hf hv (p.seq i hi) (p.project i hi) (hb i) hk⟩⟩
  · intro i hi j hj hij hm
    have hz := (p.project i hi).orth_project_nonimage (hf.bound U N) p.minimal hw
      (p.strong i hi) (p.strong j hj) (p.seq i hi) (p.seq j hj) s.original
      (fun h => p.apart i hi j hj hij (h.match_of_card rfl)) (p.project j hj)
    have h₁ := (he i hi).1.structured hw (p.strong i hi) (p.seq i hi)
    have h₂ := (he j hj).1.structured hw (p.strong j hj) (p.seq j hj)
    rw [h₁.inner h₂ (p.project i hi).unit (hb i).unit (p.project j hj).unit (hb j).unit] at hz
    have h' := (hm.project_iff.mp (hb i)).inner (hv.bound V M) (hb j).bound (hb j).approx
    rw [hz,(hb j).energy (hv.bound V M)] at h'
    exact (ht.trans_lt (hlo j hj)).ne' h'
  intro g k sg hg hk hhi
  have hn := (hk.pos_iff (hv.bound V M)).mp (ht.trans_lt hhi)
  obtain ⟨y,sy,hy,_,hm⟩ := hs.source hf hv hmin hw hg sg hn
  obtain ⟨l,hl⟩ := G.project_exists s.original y hf
  have h' := hs.projects hf hv sy hl (hm.project_iff.mp hk)
  obtain ⟨i,hi,hi'⟩ := p.full _ _ sy hy hl (hhi.trans_eq h'.2.symm)
  exact ⟨i,hi,hm.trans (s.match_orbits hi')⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.change {a' : J → α → ℝ → ι → ℝ}
    (p : G.Packets d τ U N f A a z)
    (he : ∀ i ∈ A,G.Match G U N (a i) (a' i)) (sg : ∀ i ∈ A,∀ X,G.Seq (a' i X)) :
    G.Packets d τ U N f A a' z := by
  refine ⟨p.minimal,sg,fun i hi =>
    (he i hi).symm.image.strong (p.strong i hi) (p.seq i hi),
    fun i hi => (he i hi).project_iff.mp (p.project i hi),p.large,?_,?_⟩
  · intro i hi j hj hij h
    exact p.apart i hi j hj hij ((he i hi).trans (h.trans (he j hj).symm))
  intro g k hs hg hp hk
  obtain ⟨i,hi,h⟩ := p.full g k hs hg hp hk
  exact ⟨i,hi,h.trans (he i hi)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.reindex {A' : Finset κ} (p : G.Packets d τ U N f A a z)
    {r : κ → J} (hr : Set.BijOn r A' A) :
    G.Packets d τ U N f A' (a ∘ r) (z ∘ r) := by
  refine ⟨p.minimal,fun _ hi => p.seq _ (hr.mapsTo hi),fun _ hi => p.strong _ (hr.mapsTo hi),
    fun _ hi => p.project _ (hr.mapsTo hi),fun _ hi => p.large _ (hr.mapsTo hi),
    fun _ hi _ hj hij => p.apart _ (hr.mapsTo hi) _ (hr.mapsTo hj)
      (fun h => hij (hr.injOn hi hj h)),?_⟩
  intro g k hs hg hp hk
  obtain ⟨i,hi,h⟩ := p.full g k hs hg hp hk
  obtain ⟨j,hj,rfl⟩ := hr.surjOn hi
  exact ⟨j,hj,h⟩
end
end

             
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter Ω} {N : Ω → ℕ}
    {g : Ω → ℝ → ι → ℝ} {f k : Ω → ℕ → ℝ}

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.plot_limit (L : E396Law Ω) (p : ℕ → Ω → ℕ → ℝ)
    (hu : ∀ j, E396UnitBound (p j)) (e : ℕ → ℝ)
    (h : ∀ᵐ U ∂L.μ, ∀ i j, j ≤ i → E396Distance U N (p i) (p j) < e j) :
    ∃ k, E396UnitBound k ∧ ∀ᵐ U ∂L.μ, ∀ j, E396Distance U N k (p j) ≤ e j := by
  let Y := {y : ℕ → ℝ // ∀ n, |y n| ≤ 1}
  let P (j : ℕ) (X : Ω) (y : Y) := (𝔼 n ∈ range (N X), (y.val n - p j X n)^2) < e j
  have hp (i) : ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, ∀ᶠ X in (U : Filter Ω), ∃ y : Y, ∀ j ≤ i, P j X y := by
    filter_upwards [h] with U hU
    have hh : ∀ᶠ X in (U : Filter Ω), ∀ j ∈ range (i+1), P j X ⟨p i X, hu i X⟩ := by
      apply (eventually_all_finset _).mpr
      intro j hj
      exact (E396Distance.tendsto ((hu i).bound U N) ((hu j).bound U N)).eventually
        (gt_mem_nhds (hU i j (Nat.lt_succ_iff.mp (mem_range.mp hj))))
    filter_upwards [hh] with X hx
    exact ⟨_, fun j hj => hx j (mem_range.mpr (Nat.lt_succ_iff.mpr hj))⟩
  obtain ⟨v,hv⟩ := L.realize (β:=fun _ => Y) (fun X => ⟨p 0 X,hu 0 X⟩) P hp
  let k := fun X => (v X).val
  have hk : E396UnitBound k := fun X => (v X).property
  refine ⟨k,hk,?_⟩
  filter_upwards [hv] with U hU j
  exact le_of_tendsto (E396Distance.tendsto (hk.bound U N) ((hu j).bound U N))
    ((hU j).mono (fun X hx => hx.le))


                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.project_exists (L : E396Law Ω) (G : E396Nil ι) (N : Ω → ℕ)
    (g : Ω → ℝ → ι → ℝ) (hf : E396UnitBound f) :
    ∃ k, E396UnitBound k ∧ ∀ᵐ U ∂L.μ, G.Project U N g f k := by
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he (j) : 0 < e j := by unfold e; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone e := by
    intro i j hij
    unfold e
    gcongr
  choose p hu hp using fun j => L.pickTrial G N g hf (he j)
  have hp' := ae_all_iff.mpr hp
  have hpair : ∀ᵐ U ∂L.μ, ∀ i j, j ≤ i → E396Distance U N (p i) (p j) < 4 * e j := by
    filter_upwards [hp'] with U hU i j hj
    have hh := E396Distance.midpoint (hf.bound U N) (hU i).1.bound (hU j).1.bound
    have hmin := E396Nil.trialInf_le hf _ (((hU i).1.add (hU j).1).smul (1/2:ℝ))
    linarith [(hU i).2, (hU j).2,hanti hj]
  obtain ⟨k,hk,hk'⟩ := L.plot_limit p hu (fun j => 4 * e j) hpair
  refine ⟨k,hk,?_⟩
  filter_upwards [hp',hk'] with U hU hD
  refine ⟨hk,?_,?_⟩
  · intro ε hε
    obtain ⟨j,hj⟩ := (het.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))).exists
    exact ⟨p j,(hU j).1,(hD j).trans_lt (by linarith)⟩
  · intro z hz
    have hh := (het.const_mul 2).mul_const (6 * E396Inner U N z z + 2)
    rw [mul_zero,zero_mul] at hh
    have hx : (E396Inner U N (f-k) z)^2 ≤ 0 := by
      refine ge_of_tendsto hh (Eventually.of_forall fun j => ?_)
      exact (hU j).1.orth_bound (hf.bound _ _) (hk.bound _ _) (E396Nil.trialInf_le hf)
        (lt_of_lt_of_le (hU j).2 (by linarith [he j])) (by linarith [hD j]) hz
    exact sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
end
end

              
section
open Function Finset Filter
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.match_read {T : H.Morphism G} (ht : T.Track U N g h) :
    G.Match G U N g (fun X t => T.F (h X t)) := by
  obtain ⟨a,b,ha,hb,he⟩ := ht
  exact ⟨_,Morphism.Submersion.ident G,injective_id,a,b,ha,hb,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.candidate_list [Finite ι] (G : E396Nil ι) (N : α → ℕ)
    (c : ℕ → E396Nil.Candidate α d) :
    ∃ l : ℕ → α → ℝ → ι → ℝ, (∀ i X, G.Seq (l i X)) ∧
      ∀ (U : Ultrafilter α) g i, G.Image (c i).group U N g (c i).path →
        ∃ j, G.Match G U N g (l j) := by
  let I := Σ i : ℕ, {T : (c i).group.Morphism G // T.Submersion}
  let l : Option I → α → ℝ → ι → ℝ
    | none => fun _ _ => 0
    | some ⟨i,T,_⟩ => fun X t => T.F ((c i).path X t)
  have hl (a : Option I) (X : α) : G.Seq (l a X) := by
    rcases a with _|⟨i,T,ht⟩
    · exact G.seq_const 0
    exact ((c i).seq X).map (E396WMap.real ht.1)
  have _countMaps (i : ℕ) : Countable ((c i).group.Morphism G) :=
    E396Nil.Morphism.instCountable
  obtain ⟨p,hp⟩ := exists_surjective_nat (Option I)
  refine ⟨fun n => l (p n),fun i => hl (p i),?_⟩
  rintro U g i ⟨T,ht,he⟩
  obtain ⟨n,hn⟩ := hp (some ⟨i,T,ht⟩)
  refine ⟨n,?_⟩
  change G.Match G U N g (l (p n))
  rw [hn]
  exact he.match_read

end
end

                 
section
open Filter Function Finset Topology
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f : α → ℕ → ℝ} {τ : ℝ} {d K : ℕ} {ι J : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.packets_of_list (G : E396Nil ι) (a : J → α → ℝ → ι → ℝ)
    (z : J → α → ℕ → ℝ) (hτ : 0 < τ) (hK : 1 ≤ (K:ℝ) * τ) (hf : E396UnitBound f)
    (hmin : Minimal (Fintype.card ι) d U N f) (hN : Tendsto N (U : Filter α) atTop)
    (hw : ∀ j, G.w j < d)
    (hall : ∀ g, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Detect U N g f →
      ∃ i, (∀ X,G.Seq (a i X)) ∧ G.Project U N (a i) f (z i) ∧ G.Match G U N g (a i)) :
    ∃ A : Finset J, A.card ≤ K ∧ G.Packets d τ U N f A a z := by
  let P := fun i => (∀ X,G.Seq (a i X)) ∧ G.Strong U N (a i) ∧
    G.Project U N (a i) f (z i) ∧ τ < E396Inner U N (z i) (z i)
  obtain ⟨A,hP,ha,hc,he⟩ :=
    E396Nil.Project.bessel_cover (ι := fun _ => ι) (G := fun _ => G) (g := a) (v := z)
      P hτ hf hmin hN (fun _ _ => rfl) (fun _ _ => hw) (fun _ hi => hi.2.1)
      (fun _ hi => hi.1) (fun _ hi => hi.2.2.1) (fun _ hi => hi.2.2.2.le)
  have hc' : (A.card:ℝ) ≤ K := le_of_mul_le_mul_right (hc.trans hK) hτ
  refine ⟨A,by exact_mod_cast hc',hmin,fun i hi => (hP i hi).1,fun i hi => (hP i hi).2.1,
    fun i hi => (hP i hi).2.2.1,fun i hi => (hP i hi).2.2.2,ha,?_⟩
  intro g k sg hg hk h
  obtain ⟨i,si,pi,mi⟩ := hall g sg hg ((hk.pos_iff (hf.bound _ _)).mp (hτ.trans h))
  have hi : P i := ⟨si,mi.symm.image.strong hg sg,pi,h.trans_eq (hk.same (hf.bound _ _) pi mi).2⟩
  obtain ⟨j,hj,hm⟩ := he i hi
  exact ⟨j,hj,mi.trans hm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.packets_exist (G : E396Nil ι) (a : J → α → ℝ → ι → ℝ)
    (z : J → α → ℕ → ℝ) (hτ : 0 < τ) (hK : 1 ≤ (K:ℝ) * τ) (hf : E396UnitBound f)
    (hmin : Minimal (Fintype.card ι) d U N f) (hN : Tendsto N (U : Filter α) atTop)
    (hw : ∀ j, G.w j < d) (hs : ∀ i X,G.Seq (a i X))
    (hp : ∀ i,G.Strong U N (a i) → G.Project U N (a i) f (z i))
    (hall : ∀ g, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Detect U N g f →
      ∃ i, G.Strong U N (a i) ∧ G.Match G U N g (a i)) :
    ∃ A : Finset J, A.card ≤ K ∧ G.Packets d τ U N f A a z := by
  apply G.packets_of_list a z hτ hK hf hmin hN hw
  intro g sg hg h
  obtain ⟨i,hi,hm⟩ := hall g sg hg h
  exact ⟨i,hs i,hp i hi,hm⟩
end
end

               
section
open Finset
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjSeq {ι : Type} (G : E396Nil ι) (x : E396JetIdx G.w → ℝ) :
    G.Seq (e396_jet_curve G.w x) :=
  fun i => ⟨e396_jet_expand G.w x i,e396_jet_expand_degree G.w x i,fun _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rj_cancel {ι : Type} (G : E396Nil ι)
    (e a t r x y c : ι → ℝ) :
    G.mul (G.mul (G.mul e (G.mul a t)) x) (G.inv y) =
      G.mul e (G.mul (G.mul (G.mul a (G.mul (G.mul t x) (G.inv c)))
        (G.inv (G.mul (G.mul r y) (G.inv c)))) r) := by
  simp only [G.inv_prod,G.inv_inv,G.assoc,G.inv_mul,G.mul_zero,G.inv_mul_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.affine {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ} {D : ℕ}
    (h : G.Period g D) (a b : ℤ) : G.Period (fun t => g (a*t + b)) D := by
  intro n
  have he := h.periodic.zsmul a (a*n+b)
  change G.proj (g (a*n+b+a • (D:ℤ):ℤ)) = G.proj (g (a*n+b:ℤ)) at he
  rw [zsmul_eq_mul,Int.cast_id,show a*n+b+a*D = a*(n+D)+b by ring] at he
  simpa only [Int.cast_add,Int.cast_mul] using he

variable {V A J κ : Type} {n k M D Hgt X m N p : ℕ} {δ : ℝ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    {B : E396Nil.RJGraph P W k M D Hgt}
    [Fintype V] [Fintype A] [Fintype J] (C : B.Correction X m N p δ)
    (g : V → E396JetIdx G.w → ℝ)

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Correction.h (x : V) (z : ℝ) : Fin n → ℝ :=
  G.mul (e396_jet_curve G.w (g x) z) (e396_jet_curve G.w (C.d x) z)

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Correction.v (x : V) (r : ℝ) : Fin n → ℝ :=
  G.inv (e396_jet_curve G.w (C.d x) r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Correction.mixed (x : V) (z r : ℝ) : Fin n → ℝ :=
  G.mul (C.h g x z) (C.v x r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.h_seq (x : V) : G.Seq (C.h g x) :=
  (G.rjSeq _).group_mul (G.rjSeq _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_seq (x : V) : G.Seq (C.v x) := (G.rjSeq _).inv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.diagonal (x : V) (t : ℝ) :
    C.mixed g x t t = e396_jet_curve G.w (g x) t := by
  rw [mixed,h,v,G.mul_inv_right]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_period (x : V) : G.Period (C.v x) (C.period x) := by
  intro r
  obtain ⟨z,hz,he⟩ := C.lattice x r
  rw [G.proj_eq_iff,v,v,G.inv_inv,Int.cast_add,Int.cast_natCast,he]
  intro i
  obtain ⟨a,ha⟩ := hz i
  exact ⟨(N:ℤ)*a,by rw [Int.cast_mul,Int.cast_natCast,ha]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_rescale (x : V) (a : ℤ) :
    G.Seq (fun t => C.v x (a*t)) ∧ G.Period (fun t => C.v x (a*t)) (C.period x) :=
  ⟨by simpa only [add_zero] using (C.v_seq x).reparam a 0,(C.v_period x).mul a⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_affine (x : V) (a b : ℤ) :
    G.Seq (fun t => C.v x (a*t+b)) ∧
      G.Period (fun t => C.v x (a*t+b)) (C.period x) :=
  ⟨(C.v_seq x).reparam a b,(C.v_period x).affine a b⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.v_cover {H : E396Nil (Fin n)} (A : G.Cover H)
    {l : ℕ} (hl : l ∣ N) (ha : ∀ z, e396_intPoint z → e396_intPoint (A.F.symm ((l:ℝ) • z)))
    (x : V) : H.Period (fun t => A.F.symm (C.v x t)) (C.period x) := by
  intro r
  obtain ⟨z,hz,he⟩ := C.lattice x r
  have hinv (u) : A.F.symm (G.inv u) = H.inv (A.F.symm u) := by
    apply A.F.injective
    rw [A.inv,A.F.apply_symm_apply,A.F.apply_symm_apply]
  rw [H.proj_eq_iff,← hinv,← A.symm_mul,v,v,G.inv_inv,Int.cast_add,Int.cast_natCast,he]
  obtain ⟨b,hb⟩ := hl
  have he' : (fun i => (N:ℝ)*z i) = (l:ℝ) • ((b:ℝ) • z) := by
    funext i
    rw [hb,Nat.cast_mul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [he']
  apply ha
  intro i
  obtain ⟨a,ha⟩ := hz i
  exact ⟨(b:ℤ)*a,by rw [Int.cast_mul,Int.cast_natCast,ha,Pi.smul_apply,smul_eq_mul]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.mixed_step {x : V} {a : E396LiftLabel A J}
    (ha : (x,a) ∈ C.edges) (t r : ℝ) (e : Fin n → ℝ)
    (he : e396_jet_curve G.w (g x) (B.label a.1*t) =
      G.mul e (G.mul (P.Φ (B.j x a)
        (e396_jet_curve G.w (g (W.step x a)) (B.label a.2.1*t)))
        (e396_jet_curve G.w (B.γ x a) t))) :
    C.mixed g x (B.label a.1*t) (B.label a.1*r) =
      G.mul e (G.mul (P.Φ (B.j x a)
        (C.mixed g (W.step x a) (B.label a.2.1*t) (B.label a.2.1*r)))
        (e396_jet_curve G.w (B.γ x a) r)) := by
  unfold mixed h v
  rw [he]
  have hm := (P.m (B.j x a)).mul
  have hi := (P.m (B.j x a)).inv
  unfold RJAlphabet.Φ
  rw [hm,hm,hi]
  have ht := C.lift x a ha t
  have hr := C.lift x a ha r
  unfold RJAlphabet.Φ at ht hr
  rw [ht,hr]
  exact G.rj_cancel _ _ _ _ _ _ _


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.mixed_on_edge {c Y H K : ℕ}
    {L : W.Grid B.label c Y H} (step : B.GridStep L g K)
    {x : V} {a : E396LiftLabel A J} (ha : (x,a) ∈ C.edges) :
    ∃ e : E396JetIdx G.w → ℝ, (∀ j, |e j| ≤ K) ∧ ∀ t r : ℝ,
      C.mixed g x (B.label a.1*t) (B.label a.1*r) =
        G.mul (e396_jet_curve G.w e (L.unitCoord x (B.label a.1*t)))
          (G.mul (P.Φ (B.j x a)
            (C.mixed g (W.step x a) (B.label a.2.1*t) (B.label a.2.1*r)))
            (e396_jet_curve G.w (B.γ x a) r)) := by
  obtain ⟨e,he,h⟩ := step x a (C.ends x a ha).2.1
  exact ⟨e,he,fun t r => C.mixed_step g ha t r _ (h t)⟩
end
end

               
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B K : ℕ} {a δ ε η L : ℝ} {S : Finset ℤ}
    {U : Type} [Fintype U] {T : U → ℝ} {F G : U → AddCircle L → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_local_harm {A : ℕ} (hA : 0 < A) (hB : A < B) :
    0 < lowDigitHarm A B := by
  refine sum_pos (fun n hn => ?_) ⟨A,mem_Ico.mpr ⟨le_rfl,hB⟩⟩
  have hn' := hA.trans_le (mem_Ico.mp hn).1
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_local_restrict {A : ℕ} (hX : 0 < X) (hA : X ≤ A)
    {c : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (f : ℕ → ℝ)
    (h : lowDigitRAvg A B f ≤ (2*L/lowDigitHarm A B)*c) :
    lowDigitRAvg X B (fun n => if A ≤ n then f n else 0) ≤ (2*L/lowDigitHarm X B)*c := by
  have he : lowDigitRAvg X B (fun n => if A ≤ n then f n else 0) =
      ∑ n ∈ Ico A B, lowDigitWeightAB X B n * f n := by
    simp only [lowDigitRAvg,mul_ite,mul_zero,← sum_filter]
    rw [show {n ∈ Ico X B | A ≤ n} = Ico A B by ext n; simp; omega]
  rw [he]
  by_cases hb : A < B
  · have ha' := e396_local_harm (hX.trans_le hA) hb
    have hx' := e396_local_harm hX (hA.trans_lt hb)
    calc
      _ = (lowDigitHarm A B / lowDigitHarm X B) * lowDigitRAvg A B f := by
        rw [lowDigitRAvg,mul_sum]
        refine sum_congr rfl fun n _ => ?_
        unfold lowDigitWeightAB
        field_simp
      _ ≤ (lowDigitHarm A B / lowDigitHarm X B) * ((2*L/lowDigitHarm A B)*c) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  · rw [Ico_eq_empty_of_le (not_lt.mp hb),sum_empty]
    have := lowDigitHarm_nonneg X B
    positivity

                                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_local_profile (A : U → ℕ) (T : U → ℝ) (D : U → ℕ) (W : U → ℝ → ℕ → ℂ)
    (F : U → AddCircle L → ℂ) (n : ℕ) : ℂ :=
  ∑ i, if A i ≤ n then e396_mellin_mean (T i) (fun h => W i h (n % D i) *
    (conj (F i ((Real.log n + h : ℝ) : AddCircle L)) * F i ((Real.log n + h : ℝ) : AddCircle L)))
    else 0

variable [Fact (0 < L)] {A : U → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_local_profile_dist (hX : 0 < X)
    (hT : ∀ i, X ≤ A i ∧ A i ≤ B ∧ (A i:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1) (hl : 1 ≤ L)
    (hL : Real.log B + 1 ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hG : e396_mellin_L2 G)
    (D : U → ℕ) (hD : ∀ i, 0 < D i)
    (W : U → ℝ → ℕ → ℂ) (hW : ∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) (hη : 0 < η) :
    lowDigitRAvg X B (fun n => ‖e396_local_profile A T D W F n - e396_local_profile A T D W G n‖) ≤
      (2*L/lowDigitHarm X B) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - G)) := by
  let f (J : U → AddCircle L → ℂ) (i : U) (n : ℕ) :=
    e396_mellin_mean (T i) (fun h => W i h (n % D i) *
      (conj (J i ((Real.log n + h : ℝ) : AddCircle L)) * J i ((Real.log n + h : ℝ) : AddCircle L)))
  let R (i : U) (n : ℕ) := ‖f F i n - f G i n‖
  calc
    _ ≤ lowDigitRAvg X B (fun n => ∑ i, if A i ≤ n then R i n else 0) := by
      refine lowDigitRAvg_mono fun n _ => ?_
      rw [e396_local_profile,e396_local_profile,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases hi : A i ≤ n
      · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi]
      · simp [hi]
    _ = ∑ i, lowDigitRAvg X B (fun n => if A i ≤ n then R i n else 0) := by
      simp only [lowDigitRAvg,mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      rw [e396_mellin_energy,e396_mellin_energy,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i _ => ?_
      obtain ⟨ha,_,ht,hu⟩ := hT i
      refine e396_local_restrict hX ha ?_ (zero_le_one.trans hl) (R i) ?_
      · exact add_nonneg
          (mul_nonneg hη.le (integral_nonneg (fun _ => sq_nonneg _)))
          (mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _)))
      have hl' : Real.log X ≤ Real.log (A i) :=
        Real.log_le_log (by positivity) (by exact_mod_cast ha)
      have hh : Real.log B + T i ≤ Real.log (A i) + L := by linarith
      have hc := e396_mellin_profile_dist (hX.trans_le ha) ht (hu.trans hl) hh
        (F:=fun _ : Unit => F i) (G:=fun _ : Unit => G i)
        (fun _ => hF i) (fun _ => hG i) (fun _ => D i) (fun _ => hD i)
        (fun h _ => W i h) (fun h hh _ => hW i h hh) (fun _ => hm i) hη
      simpa only [e396_mellin_profile,e396_mellin_diagonal,Fintype.sum_unique,e396_mellin_energy,
        Pi.sub_apply] using hc
end
end

                 
section
open Filter Topology Finset

                                                                            
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_MellinCut (X : ℕ) (A δ : ℝ) (Z : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (D r L : ι → ℕ) (t : ι → ℝ) (c : ι → ℂ),
    (∀ i ∈ s, 0 < D i ∧ r i < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ ∧ |t i| ≤ (X:ℝ)^A ∧
      X ≤ L i ∧ L i ≤ e396_B X) ∧
    (∑ i ∈ s, ‖c i‖ * (D i:ℝ)⁻¹) ≤ (X:ℝ)^δ ∧
    ∀ n ∈ Ico X (e396_B X), Z n = ∑ i ∈ s, c i *
      (if L i ≤ n ∧ n ≡ r i [MOD D i] then lowDigitChar (t i * Real.log n) else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.mellinCut (w : E396Window) (F : w.A) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
    ∃ Z, e396_MellinCut X A δ Z ∧
      lowDigitRAvg X (e396_B X) (fun n => ‖(F.val X n:ℂ)-Z n‖) ≤ η

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_MellinCut.bound {X : ℕ} (hX : 1 ≤ X) {A ε : ℝ} (hε : 0 < ε)
    {Z : ℕ → ℂ} (hZ : e396_MellinCut X A (ε/2) Z) (W : ℕ → ℝ)
    (ht : ∀ t : ℝ, |t| ≤ (X:ℝ)^A → ∀ D r : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^ε →
        ∀ L : ℕ, X ≤ L → L ≤ e396_B X →
        ‖lowDigitAvg X (e396_B X) (fun n => if L ≤ n ∧ n ≡ r [MOD D] then
          (W n:ℂ) * lowDigitChar (t*Real.log n) else 0)‖ ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε)) :
    ‖lowDigitAvg X (e396_B X) (fun n => (W n:ℂ) * Z n)‖ ≤ (X:ℝ)^(-(ε/2)) := by
  obtain ⟨ι,s,D,r,L,t,c,h1,h2,h3⟩ := hZ
  let V (i : ι) (n : ℕ) : ℂ := if L i ≤ n ∧ n ≡ r i [MOD D i] then
      (W n:ℂ) * lowDigitChar (t i * Real.log n) else 0
  have he : lowDigitAvg X (e396_B X) (fun n => (W n:ℂ) * Z n) =
      ∑ i ∈ s, c i * lowDigitAvg X (e396_B X) (V i) := by
    rw [show (∑ i ∈ s, c i * lowDigitAvg X (e396_B X) (V i)) =
      lowDigitAvg X (e396_B X) (fun n => ∑ i ∈ s, c i * V i n) by
        rw [lowDigitAvg_sum X _ s (fun i n => c i * V i n)]
        exact sum_congr rfl fun i _ => (lowDigitAvg_mul _ _ _ _).symm]
    apply sum_congr rfl
    intro n hn
    dsimp only
    congr 1
    rw [h3 n hn,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold V
    rw [mul_left_comm]
    split <;> simp
  rw [he]
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (0:ℝ) < X := by linarith
  calc
    _ ≤ ∑ i ∈ s, ‖c i‖ * (D i:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨hd,hr,hD,ha,hL,hU⟩ := h1 i hi
      have hh := ht (t i) ha (D i) (r i) hd hr (hD.trans
        (Real.rpow_le_rpow_of_exponent_le hx (half_le_self hε.le))) (L i) hL hU
      rw [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ ≤ (X:ℝ)^(ε/2) * (X:ℝ)^(-ε) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← Real.rpow_add hx']; congr 1; ring


                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_cut_stationary_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
  ∀ (w : E396Window), w.harmonic e396_B → ∀ (T : ℕ → ℕ) (F : w.A),
    w.SuperProjection (2^d+2) u T F →
    ∀ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ), w.StableBand F T R Q →
    ∃ B ∈ w.tests (2^d+2) w.superScale, w.mellinCut B ∧
      w.E ((F - w.E (w.Y u) • (1:w.A))*B) ≠ 0
end

                 
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B K : ℕ} {a δ ε η L : ℝ} {S : Finset ℤ}
    {U : Type} [Fintype U] {T : U → ℝ} {F G : U → AddCircle L → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_MellinCut.periodic {ι : Type} (I : Finset ι) (D A : ι → ℕ)
    (t : ι → ℝ) (c : ι → ℕ → ℂ) (b : ι → ℝ)
    (hI : ∀ i ∈ I, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ ∧ |t i| ≤ (X:ℝ)^a ∧
      X ≤ A i ∧ A i ≤ e396_B X)
    (hc : ∀ i ∈ I, ∀ r < D i, ‖c i r‖ ≤ b i)
    (hb : ∑ i ∈ I, b i ≤ (X:ℝ)^δ) :
    e396_MellinCut X a δ (fun n =>
      ∑ i ∈ I, if A i ≤ n then c i (n % D i) * lowDigitChar (t i * Real.log n) else 0) := by
  refine ⟨Σ _ : ι, ℕ,I.sigma (fun i => range (D i)),
    (fun p => D p.1),(fun p => p.2),(fun p => A p.1),(fun p => t p.1),(fun p => c p.1 p.2),
    ?_,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hr⟩ := mem_sigma.mp hp
    exact ⟨(hI _ hi).1,mem_range.mp hr,(hI _ hi).2⟩
  · rw [sum_sigma]
    refine le_trans (sum_le_sum (fun i hi => ?_)) hb
    dsimp only
    trans ∑ r ∈ range (D i), b i * (D i:ℝ)⁻¹
    · exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
        (hc i hi r (mem_range.mp hr)) (by positivity)
    have hd : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hI i hi).1.ne'
    rw [sum_const,card_range,nsmul_eq_mul,mul_left_comm,mul_inv_cancel₀ hd,mul_one]
  intro n _
  rw [sum_sigma]
  apply sum_congr rfl
  intro i hi
  dsimp only
  have hn := Nat.mod_lt n (hI i hi).1
  rw [sum_eq_single (n % D i)]
  · have hh : n ≡ n % D i [MOD D i] := by rw [Nat.ModEq,Nat.mod_mod]
    by_cases ha : A i ≤ n <;> simp [ha,hh]
  · intro r hr hr'
    have hnr : ¬ n ≡ r [MOD D i] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr)]
      exact Ne.symm hr'
    simp [hnr]
  · exact fun h => (h (mem_range.mpr hn)).elim

variable [Fact (0 < L)] {A : U → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_local_small (hF : e396_mellin_L2 F) (hL : 1 ≤ L) (hT : ∀ i, 0 < T i)
    (hA : ∀ i, X ≤ A i ∧ A i ≤ e396_B X)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : U → ℝ → ℕ → ℂ) (hW : ∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) :
    e396_MellinCut X a δ (e396_local_profile A T D W (e396_mellin_truncate S F)) := by
  let I := (univ : Finset U) ×ˢ (S ×ˢ S)
  let d (v : U × ℤ × ℤ) := D v.1
  let t (v : U × ℤ × ℤ) := ((v.2.2:ℝ) - v.2.1) / L
  let c (v : U × ℤ × ℤ) (r : ℕ) (h : ℝ) :=
    W v.1 h r * conj (e396_mellin_coeff F v.2.1 v.1) * e396_mellin_coeff F v.2.2 v.1 *
      lowDigitChar (t v * h)
  let b (v : U × ℤ × ℤ) :=
    ‖e396_mellin_coeff F v.2.1 v.1‖ * ‖e396_mellin_coeff F v.2.2 v.1‖
  let C (v : U × ℤ × ℤ) (r : ℕ) := e396_mellin_mean (T v.1) (c v r)
  have he : e396_local_profile A T D W (e396_mellin_truncate S F) =
      fun n => ∑ v ∈ I, if A v.1 ≤ n then C v (n % d v) * lowDigitChar (t v * Real.log n) else 0 := by
    funext n
    unfold I
    rw [e396_local_profile,sum_product]
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : A i ≤ n
    case neg => simp [ha]
    simp only [ha,↓reduceIte]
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
  refine e396_MellinCut.periodic I d (fun v => A v.1) t C b ?_ ?_ ?_
  · intro v hv
    have hu := mem_product.mp (mem_product.mp hv).2
    exact ⟨(hD _).1,(hD _).2,e396_mellin_freq_bound hL hK hS hu.1 hu.2,hA _⟩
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

variable [Fact (0 < L)] {A : U → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_local_return_mean (hX : 0 < X) 
    (hT : ∀ i, X ≤ A i ∧ A i ≤ e396_B X ∧ (A i:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1)
    (hL : Real.log (e396_B X) + 1 ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hl : 1 ≤ L)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : U → ℝ → ℕ → ℂ) (hW : ∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (hη : 0 < η) (φ : ℕ → ℂ) (herr : lowDigitRAvg X (e396_B X)
      (fun n => ‖φ n - e396_local_profile A T D W F n‖) ≤ ε) :
    ∃ Z, e396_MellinCut X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤
      ε + (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - e396_mellin_truncate S F)) := by
  have hp (i : U) : 0 < T i := by
    have := hX.trans_le (hT i).1
    exact (by positivity : 0 < (A i:ℝ)⁻¹).trans_le (hT i).2.2.1
  have ha (i : U) : X ≤ A i ∧ A i ≤ e396_B X := ⟨(hT i).1,(hT i).2.1⟩
  refine ⟨_, e396_local_small hF hl hp ha hK hS hE D hD W hW hm,?_⟩
  exact (e396_mellin_l1_triangle φ _ _).trans (add_le_add herr
    (e396_local_profile_dist hX hT hl hL hF (e396_mellin_truncate_L2 S F)
      D (fun i => (hD i).1) W hW hm hη))
end
end
