import Conjectures.Erdos.P389.Part019


                 
section
open Finset Function

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_lift_exists (x : UnitAddCircle) :
    ∃ r : ℝ, (r:UnitAddCircle) = x ∧ |r| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    refine ⟨y - (round y : ℝ),?_,UnitAddCircle.norm_eq.symm⟩
    rw [AddCircle.coe_sub]
    have he : ((round y : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨round y,by simp [zsmul_eq_mul]⟩
    rw [he,sub_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_torus_lift (x : UnitAddCircle) := (e396_torus_lift_exists x).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_lift_coe (x : UnitAddCircle) : (e396_torus_lift x : UnitAddCircle) = x :=
  (e396_torus_lift_exists x).choose_spec.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_lift_abs (x : UnitAddCircle) : |e396_torus_lift x| = ‖x‖ :=
  (e396_torus_lift_exists x).choose_spec.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_lift_add {a b c : UnitAddCircle} {ε : ℝ} (hε : 3*ε < 1)
    (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) (hc : ‖c‖ ≤ ε) (he : a = b+c) :
    e396_torus_lift a = e396_torus_lift b + e396_torus_lift c := by
  let d := e396_torus_lift a - (e396_torus_lift b + e396_torus_lift c)
  have hz : (d : UnitAddCircle) = 0 := by
    simp only [d, AddCircle.coe_sub, AddCircle.coe_add, e396_torus_lift_coe, he, sub_self]
  have hl : |d| < 1 := by
    refine (abs_sub _ _).trans_lt ?_
    refine (add_le_add le_rfl (abs_add_le _ _)).trans_lt ?_
    rw [e396_torus_lift_abs,e396_torus_lift_abs,e396_torus_lift_abs]
    linarith
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  simp only [zsmul_eq_mul,mul_one] at hn
  rw [← hn] at hl
  have hn' : |n| < 1 := by exact_mod_cast hl
  have := abs_lt.mp hn'
  apply sub_eq_zero.mp
  exact hn.symm.trans (by simp [show n = 0 by omega])

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_periodic_sum_shift {q : ℕ} {F : ℤ → ℝ} (hF : Periodic F (q:ℤ)) (v : ℤ) :
    (∑ i ∈ range q, F (v+i)) = ∑ i ∈ range q, F i := by
  let g (x : ℤ) := ∑ i ∈ range q, F (x+i)
  have hh (x : ℤ) : g (x+1) = g x := by
    rw [← sub_eq_zero]
    unfold g
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range q, (F (x+((i+1:ℕ):ℤ)) - F (x+i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Int.natCast_add,Int.natCast_one,add_right_comm,add_assoc]
      _ = 0 := by
        rw [sum_range_sub (fun i : ℕ => F (x+i))]
        simpa using sub_eq_zero.mpr (hF x)
  simpa only [g,zero_add] using e396_integer_rigid hh v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_torus_small (k : ℕ) (f : ℤ → UnitAddCircle) (ε : ℝ) : Prop :=
  ∀ x : ℤ, ∀ h : Fin k → ℤ, ‖e396_cube_delta f x h‖ ≤ ε

                                                                       
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_torus_corr (q : ℕ) : ℕ → (ℤ → UnitAddCircle) → ℤ → ℝ
  | 0, f, x => e396_torus_lift (f x)
  | k+1, f, x => -(∑ i ∈ range q, e396_torus_corr q k (fwdDiff (i:ℤ) f) x)/(q:ℝ)

variable {k q : ℕ} {f : ℤ → UnitAddCircle} {ε : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_small.step (hd : e396_torus_small (k+1) f ε) (v : ℤ) :
    e396_torus_small k (fwdDiff v f) ε := by
  intro x h
  rw [← e396_cube_delta_cons]
  exact hd _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_corr_periodic (hf : Periodic f (q:ℤ)) (k : ℕ) :
    Periodic (e396_torus_corr q k f) (q:ℤ) := by
  induction k generalizing f with
  | zero => intro x; simp only [e396_torus_corr,hf x]
  | succ k ih =>
    intro x
    rw [e396_torus_corr,e396_torus_corr]
    exact congrArg (fun r : ℝ => -r/q) (sum_congr rfl fun i _ =>
      ih (e396_periodic_shift hf i) x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_corr_bound (hq : 0 < q) (hd : e396_torus_small k f ε) (x : ℤ) :
    |e396_torus_corr q k f x| ≤ ε := by
  induction k generalizing f with
  | zero =>
    rw [e396_torus_corr,e396_torus_lift_abs]
    simpa only [e396_cube_delta_zero] using hd x (fun _ => 0)
  | succ k ih =>
    rw [e396_torus_corr, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (q:ℝ)),
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s := range q) (fun i _ => ih (hd.step i))).trans_eq ?_
    simp [mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fwdDiff_comm {A : Type*} [AddCommGroup A] (g : ℤ → A) (v w : ℤ) :
    fwdDiff v (fwdDiff w g) = fwdDiff w (fwdDiff v g) := by
  funext x
  simp only [fwdDiff,add_right_comm x v w]
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_corr_glue (hε : 3*ε < 1) (hd : e396_torus_small (k+1) f ε)
    (q : ℕ) (x v w : ℤ) :
    e396_torus_corr q k (fwdDiff (v+w) f) x =
      e396_torus_corr q k (fwdDiff v f) x + e396_torus_corr q k (fwdDiff w f) (x+v) := by
  induction k generalizing f with
  | zero =>
    have hh (v x : ℤ) : ‖fwdDiff v f x‖ ≤ ε := by
      simpa only [e396_cube_delta_zero] using hd.step v x (fun _ => 0)
    simp only [e396_torus_corr]
    exact e396_torus_lift_add hε (hh _ _) (hh _ _) (hh _ _) (by
      simp only [fwdDiff,add_assoc]
      abel)
  | succ k ih =>
    rw [e396_torus_corr,e396_torus_corr,e396_torus_corr,← add_div,← neg_add,← sum_add_distrib]
    refine congrArg (fun r : ℝ => -r/q) (sum_congr rfl fun i _ => ?_)
    rw [e396_fwdDiff_comm f _ (v+w),e396_fwdDiff_comm f _ v,e396_fwdDiff_comm f _ w]
    exact ih (hd.step i)


                                                                    
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_corr_diff (hq : 0 < q) (hε : 3*ε < 1)
    (hf : Periodic f (q:ℤ)) (hd : e396_torus_small (k+1) f ε) (v : ℤ) :
    fwdDiff v (e396_torus_corr q (k+1) f) = e396_torus_corr q k (fwdDiff v f) := by
  funext x
  let F (i : ℤ) := e396_torus_corr q k (fwdDiff i f) x
  have hp : Periodic F (q:ℤ) := by
    intro i
    have hh : fwdDiff (i+q) f = fwdDiff i f := by
      funext y
      simp only [fwdDiff,← add_assoc,hf (y+i)]
    unfold F
    rw [hh]
  have hs := e396_periodic_sum_shift hp v
  unfold F at hs
  simp only [e396_torus_corr_glue hε hd, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at hs
  rw [fwdDiff,e396_torus_corr,e396_torus_corr]
  field_simp
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_corr_delta (hq : 0 < q) (hε : 3*ε < 1)
    (hf : Periodic f (q:ℤ)) (hd : e396_torus_small k f ε)
    (x : ℤ) (h : Fin k → ℤ) :
    e396_cube_delta (e396_torus_corr q k f) x h =
      e396_torus_lift (e396_cube_delta f x h) := by
  induction k generalizing f with
  | zero => rw [e396_cube_delta_zero,e396_cube_delta_zero,e396_torus_corr]
  | succ k ih =>
    rw [e396_cube_delta_succ,e396_cube_delta_succ,e396_torus_corr_diff hq hε hf hd]
    exact ih (e396_periodic_shift hf _) (hd.step _) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_mod_one (u : ℤ → ℝ) (x : ℤ) (h : Fin k → ℤ) :
    e396_cube_delta (fun i => (u i:UnitAddCircle)) x h =
      (↑(e396_cube_delta u x h) : UnitAddCircle) := by
  induction k generalizing u with
  | zero => rw [e396_cube_delta_zero,e396_cube_delta_zero]
  | succ k ih =>
    have hh : fwdDiff (h 0) (fun i => (u i:UnitAddCircle)) =
        fun i => (↑(fwdDiff (h 0) u i) : UnitAddCircle) := by
      funext i
      rw [fwdDiff,fwdDiff,AddCircle.coe_sub]
    rw [e396_cube_delta_succ,e396_cube_delta_succ,hh]
    exact ih _ _

                                                                      
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_correct (hq : 0 < q) (hε : 3*ε < 1)
    (hf : Periodic f (q:ℤ)) (hd : e396_torus_small k f ε) :
    ∃ u : ℤ → ℝ, Periodic u (q:ℤ) ∧ (∀ x, |u x| ≤ ε) ∧
      (∀ x, ∀ h : Fin k → ℤ, e396_cube_delta u x h = e396_torus_lift (e396_cube_delta f x h)) ∧
      ∀ x, ∀ h : Fin k → ℤ, e396_cube_delta (f - fun i => (u i:UnitAddCircle)) x h = 0 := by
  refine ⟨e396_torus_corr q k f,e396_torus_corr_periodic hf k,
    e396_torus_corr_bound hq hd,e396_torus_corr_delta hq hε hf hd,?_⟩
  intro x h
  rw [e396_cube_delta_sub,e396_cube_delta_mod_one,e396_torus_corr_delta hq hε hf hd,
    e396_torus_lift_coe,sub_self]
end

               
section
open Polynomial Finset Function

variable {k q : ℕ} {f : ℤ → UnitAddCircle} {ε : ℝ}

                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_periodic_approx (hk : 1 ≤ k) (hq : 0 < q) (hε : 3*ε < 1)
    (hf : Periodic f (q:ℤ)) (hd : e396_torus_small k f ε) :
    ∃ P : ℝ[X], P.natDegree ≤ k-1 ∧ Periodic (e396_torus_poly P) (q:ℤ) ∧
      ∃ u : ℤ → ℝ, Periodic u (q:ℤ) ∧ (∀ x, |u x| ≤ ε) ∧
        ∀ x, f x - e396_torus_poly P x = (u x:UnitAddCircle) := by
  obtain ⟨u,hu,hub,_,hd'⟩ := e396_torus_correct hq hε hf hd
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨P,hP,h⟩ := e396_torus_exact hd'
    refine ⟨P,hP,?_,u,hu,hub,?_⟩
    · rw [← h]
      intro x
      simp only [Pi.sub_apply,hf x,hu x]
    · intro x
      rw [← h,Pi.sub_apply,sub_sub_cancel]

                                                               
                                                                  
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_approx_strong (hk : 2 ≤ k) (hq : 0 < q) (hε : 3*ε < 1)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ k-2)
    (hf : ∀ n : ℤ, f (n+q) - f n = e396_torus_poly Q n)
    (hd : e396_torus_small k f ε) :
    ∃ P : ℝ[X], P.natDegree ≤ k-1 ∧
      (∀ n, e396_torus_poly P (n+q) - e396_torus_poly P n = e396_torus_poly Q n) ∧
      (∀ n, ‖f n - e396_torus_poly P n‖ ≤ ε) ∧
      ∃ u : ℤ → ℝ, Periodic u (q:ℤ) ∧ (∀ x, |u x| ≤ ε) ∧
        ∀ x, f x - e396_torus_poly P x = (u x:UnitAddCircle) := by
  obtain ⟨T,hT,ht⟩ := e396_poly_antidiff_int (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) Q
  have ht' (n : ℤ) :
      e396_torus_poly T (n+q) - e396_torus_poly T n = e396_torus_poly Q n := by
    simp only [e396_torus_poly,← AddCircle.coe_sub,ht]
  have hp : Periodic (f - e396_torus_poly T) (q:ℤ) := by
    intro n
    have hh := (hf n).trans (ht' n).symm
    rw [sub_eq_sub_iff_add_eq_add] at hh
    rw [Pi.sub_apply,Pi.sub_apply,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using hh
  have hdeg : T.natDegree ≤ k-1 := by omega
  have hs : e396_torus_small k (f - e396_torus_poly T) ε := by
    intro x h
    have hh : e396_cube_delta (e396_torus_poly T) x h = 0 := by
      cases k with
      | zero => omega
      | succ k => exact e396_torus_poly_vanish hdeg x h
    rw [e396_cube_delta_sub,hh,sub_zero]
    exact hd x h
  obtain ⟨R,hR,hr,u,hu,hub,h⟩ := e396_torus_periodic_approx (by omega) hq hε hp hs
  have he (n : ℤ) : e396_torus_poly (T+R) n = e396_torus_poly T n + e396_torus_poly R n := by
    simp [e396_torus_poly]
  have he' (n : ℤ) : f n - e396_torus_poly (T+R) n = (u n:UnitAddCircle) := by
    rw [he,← sub_sub]
    exact h n
  refine ⟨T+R, (natDegree_add_le _ _).trans (max_le hdeg hR), ?_,?_, u,hu,hub,he'⟩
  · intro n
    rw [he,he,hr n,add_sub_add_right_eq_sub,ht']
  · intro n
    rw [he', (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
      have := hub n
      rw [abs_one]
      linarith)]
    exact hub n

                                                                      
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_approx (hk : 2 ≤ k) (hq : 0 < q) (hε : 3*ε < 1)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ k-2)
    (hf : ∀ n : ℤ, f (n+q) - f n = (↑(Q.eval ↑n) : UnitAddCircle))
    (hd : ∀ x : ℤ, ∀ h : Fin k → ℤ,
      ‖∑ S : Finset (Fin k), (-1:ℤ)^(k - S.card) • f (x + ∑ j ∈ S, h j)‖ ≤ ε) :
    ∃ P : ℝ[X], P.natDegree ≤ k-1 ∧
      ∀ n : ℤ, dist (f n) (↑(P.eval ↑n) : UnitAddCircle) ≤ ε := by
  obtain ⟨P,hP,_,h,_⟩ := e396_torus_approx_strong hk hq hε hQ hf hd
  exact ⟨P,hP,fun n => by rw [dist_eq_norm]; exact h n⟩



                                                                     
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_approx_vec {ι : Type*} [Fintype ι] {g : ℤ → ι → UnitAddCircle}
    (hk : 2 ≤ k) (hq : 0 < q) (hε : 3*ε < 1)
    {Q : ι → ℝ[X]} (hQ : ∀ i, (Q i).natDegree ≤ k-2)
    (hf : ∀ n : ℤ, ∀ i, g (n+q) i - g n i = e396_torus_poly (Q i) n)
    (hd : ∀ x : ℤ, ∀ h : Fin k → ℤ, ‖e396_cube_delta g x h‖ ≤ ε) :
    ∃ (P : ι → ℝ[X]) (u : ℤ → ι → ℝ), (∀ i, (P i).natDegree ≤ k-1) ∧
      (∀ n i, e396_torus_poly (P i) (n+q) - e396_torus_poly (P i) n =
        e396_torus_poly (Q i) n) ∧
      Periodic u (q:ℤ) ∧ (∀ n, ‖u n‖ ≤ ε) ∧
      ∀ n i, g n i - e396_torus_poly (P i) n = (u n i : UnitAddCircle) := by
  have he : 0 ≤ ε := (norm_nonneg _).trans (hd 0 (fun _ => 0))
  have hs (i : ι) : e396_torus_small k (fun n => g n i) ε := by
    intro x h
    simpa only [e396_cube_delta,Finset.sum_apply,Pi.smul_apply] using
      (pi_norm_le_iff_of_nonneg he).mp (hd x h) i
  choose P hP hQ' _ hu using fun i => e396_torus_approx_strong hk hq hε
    (hQ i) (fun n => hf n i) (hs i)
  choose u hp hub hh using hu
  refine ⟨P,fun n i => u i n,hP,fun n i => hQ' i n,fun n => funext (fun i => hp i n),
    fun n => ?_,fun n i => hh i n⟩
  apply (pi_norm_le_iff_of_nonneg he).mpr
  exact fun i => by simpa using hub i n
end

             
section
open Finset Polynomial

variable {ι κ μ : Type} {rat : Bool} {w : ι → ℕ} {v : κ → ℕ} {u : μ → ℕ} {d : ℕ}
    {f : (ι → ℝ) → ℝ}

                                                                 
                                                                 
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.jet (hf : E396WPoly rat w d f) (p : (κ → ℝ) → ι → ℝ[X])
    (hd : ∀ x i, (p x i).natDegree ≤ w i)
    (hp : ∀ i j, E396WPoly rat v (w i) (fun x => (p x i).coeff j)) :
    ∃ r : (κ → ℝ) → ℝ[X],
      (∀ x, (r x).natDegree ≤ d) ∧
      (∀ j, E396WPoly rat v d (fun x => (r x).coeff j)) ∧
      ∀ x t, (r x).eval t = f (fun i => (p x i).eval t) := by
  induction hf with
  | const a ha =>
    refine ⟨fun _ => C a,fun _ => by simp,fun j => ?_,fun _ _ => by simp⟩
    cases j with
    | zero => simpa using E396WPoly.const (rat:=rat) (w:=v) a ha
    | succ j => simp only [coeff_C, Nat.succ_ne_zero, ↓reduceIte]; exact .zero
  | var i =>
    exact ⟨fun x => p x i,fun x => hd x i,hp i,fun _ _ => rfl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    obtain ⟨s,hs,hb,ha⟩ := h₂
    exact ⟨fun x => r x + s x,fun x => (natDegree_add_le _ _).trans (max_le (hr x) (hs x)),
      fun j => by simp only [coeff_add]; exact (hc j).add (hb j),
      fun x t => by simp only [eval_add,he,ha]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    obtain ⟨s,hs,hb,ha⟩ := h₂
    refine ⟨fun x => r x * s x,fun x =>
      natDegree_mul_le.trans (Nat.add_le_add (hr x) (hs x)),fun j => ?_,
      fun x t => by simp only [eval_mul,he,ha]⟩
    simp only [coeff_mul]
    exact E396WPoly.sum (antidiagonal j) (fun (i : ℕ × ℕ) x => (r x).coeff i.1 * (s x).coeff i.2)
      (fun i _ => (hc i.1).mul (hb i.2))
  | mono _ h h₁ =>
    obtain ⟨r,hr,hc,he⟩ := h₁
    exact ⟨r,fun x => (hr x).trans h,fun j => (hc j).mono h,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396JetIdx {ι : Type} (w : ι → ℕ) := Σ i : ι, Fin (w i + 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_jet_w (w : ι → ℕ) (j : E396JetIdx w) := w j.1

                                                                     
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_jet_expand (w : ι → ℕ) (x : E396JetIdx w → ℝ) (i : ι) : ℝ[X] :=
  ∑ j : Fin (w i+1), C (x ⟨i,j⟩) * X^j.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jet_expand_degree (w : ι → ℕ) (x : E396JetIdx w → ℝ) (i : ι) :
    (e396_jet_expand w x i).natDegree ≤ w i := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jet_expand_coeff (w : ι → ℕ) (i : ι) (m : ℕ) :
    E396WPoly rat (e396_jet_w w) (w i) (fun x => (e396_jet_expand w x i).coeff m) := by
  simp only [e396_jet_expand,finsetSum_coeff,coeff_C_mul_X_pow]
  refine E396WPoly.sum univ (fun (j : Fin (w i+1)) (x : E396JetIdx w → ℝ) =>
    if m = j.val then x ⟨i,j⟩ else 0) ?_
  intro j _
  by_cases he : m = j.val
  · simp only [he, ↓reduceIte]
    exact E396WPoly.var (w:=e396_jet_w w) ⟨i,j⟩
  · simp only [he, ↓reduceIte]
    exact E396WPoly.zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jet_expand_truncate (w : ι → ℕ) (p : ι → ℝ[X])
    (hd : ∀ i, (p i).natDegree ≤ w i) (i : ι) (t : ℝ) :
    (e396_jet_expand w (fun z => (p z.1).coeff z.2.val) i).eval t = (p i).eval t := by
  simp only [e396_jet_expand,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun j => (p i).coeff j * t^j)]
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le (hd i)) t).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.jet {F : (ι → ℝ) → κ → ℝ} (hF : E396WMap rat w v F) :
    ∃ J : (E396JetIdx w → ℝ) → E396JetIdx v → ℝ,
      E396WMap rat (e396_jet_w w) (e396_jet_w v) J ∧
      ∀ x t i, (e396_jet_expand v (J x) i).eval t =
        F (fun a => (e396_jet_expand w x a).eval t) i := by
  choose r hd hp he using fun i => (hF i).jet (e396_jet_expand w)
    (e396_jet_expand_degree w) (e396_jet_expand_coeff w)
  refine ⟨fun x z => (r z.1 x).coeff z.2.val,fun z => hp z.1 z.2.val,fun x t i => ?_⟩
  exact (e396_jet_expand_truncate v (fun j => r j x) (fun j => hd j x) i t).trans (he i x t)
end

                 
section
open Polynomial

variable {ι : Type} {G : E396Nil ι} {j : ℕ} {g : ℝ → ι → ℝ}

                                                                       
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.diag_polynomial {F : (ι → ℝ) → ℝ}
    (hF : E396APoly (fun _ => 1) j F) :
    ∃ Q : ℝ[X], Q.natDegree ≤ j ∧ ∀ t : ℝ, Q.eval t = F (fun _ => t) := by
  obtain ⟨r,hr,_,he⟩ := hF.jet (v:=fun _ : Unit => 1)
    (fun _ _ => X) (fun _ _ => by simp) (fun _ _ => .num _)
  exact ⟨r 0,hr 0,fun t => by simpa only [eval_X] using he 0 t⟩

                                                                  
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.increment_poly (hg : G.Seq g)
    {C : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hC : E396BiPoly false G.w j C) (h0 : ∀ x, C x 0 = 0) (P : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ j-1 ∧ ∀ t : ℝ,
      Q.eval t = C (g t) (G.mul (G.inv (g t)) (g (t+P))) := by
  let v : Bool → ℕ := fun _ => 1
  let w : Unit → ℕ := fun _ => 1
  have hx := hg.poly (v:=v) (E396WPoly.var (w:=v) false)
  have hy := hg.poly (v:=v) (E396WPoly.var (w:=v) true)
  have hF := hC.comp hx (G.mprod (G.minv hx) hy)
  let a := fun (x : Unit → ℝ) (i : Bool) => x () + (if i then P else 0)
  let b := fun (x : Unit → ℝ) (_ : Bool) => x ()
  have ha : E396WMap false w v a :=
    fun i => (E396WPoly.var (w:=w) ()).add (.num _)
  have hb : E396WMap false w v b := fun i => .var (w:=w) ()
  have hm (i) (_ : 1 ≤ v i) : E396APoly w (v i - 1) (fun x => a x i - b x i) := by
    simp only [a,b,add_sub_cancel_left]
    exact .num _
  have hdiff := hF.diff (t:=1) ha hb (by intro i hi; exact (lt_irrefl 1 hi).elim) hm
  obtain ⟨Q,hQ,h⟩ := hdiff.diag_polynomial
  refine ⟨Q,hQ,fun t => ?_⟩
  simpa only [a,b,Bool.false_eq_true,↓reduceIte,add_zero,G.inv_mul,h0,sub_zero] using h t

variable (U : G.Central j) (hj : 1 ≤ j) {P : ℕ} {f : ℤ → UnitAddCircle} {ε : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.increment_poly (hg : G.Seq g) (P : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ j-1 ∧ ∀ n : ℤ, Q.eval (n:ℝ) =
      U.C (g n) (G.mul (G.inv (g n)) (g (n+P:ℤ))) := by
  obtain ⟨Q,hQ,h⟩ := hg.increment_poly (C:=U.C) (E396WPoly.real U.poly) U.right P
  exact ⟨Q,hQ,fun n => by simpa only [Int.cast_add,Int.cast_natCast] using h n⟩

                                                                         
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.periodic_correction (hP : 0 < P) (hg : G.Seq g)
    (hper : ∀ n : ℤ, G.proj (g (n+P:ℤ)) = G.proj (g n))
    (hinc : ∀ n : ℤ, f (n+P) - f n =
      (U.C (g n) (G.mul (G.inv (g n)) (g (n+P:ℤ))) : UnitAddCircle))
    (hε : 3*ε < 1) (hd : e396_torus_small (j+1) f ε) :
    ∃ p : ℝ[X], p.natDegree ≤ j ∧
      (∀ n : ℤ, ‖f n - (↑(p.eval (n:ℝ)) : UnitAddCircle)‖ ≤ ε) ∧
      (U.extend hj).Seq (fun t => (Option.elim · (p.eval t) (g t))) ∧
      ∀ n : ℤ, (U.extend hj).proj
          (Option.elim · (p.eval ((n+P:ℤ):ℝ)) (g (n+P:ℤ))) =
        (U.extend hj).proj (Option.elim · (p.eval (n:ℝ)) (g n)) := by
  obtain ⟨Q,hQ,hval⟩ := U.increment_poly hg P
  have hf (n : ℤ) : f (n+P) - f n = e396_torus_poly Q n := by
    rw [e396_torus_poly,hval,hinc]
  obtain ⟨p,hp,hδ,he,_⟩ := e396_torus_approx_strong (k:=j+1) (by omega)
    hP hε (Q:=Q) (by omega) hf hd
  have hdeg : p.natDegree ≤ j := by omega
  refine ⟨p,hdeg,he,U.extend_seq hj hg p hdeg,fun n => ?_⟩
  symm
  rw [U.extend_proj_eq]
  refine ⟨_,(G.proj_eq_iff _ _).mp (hper n).symm,G.mul_inv_cancel _ _,?_⟩
  rw [AddCircle.coe_sub,AddCircle.coe_sub,sub_eq_zero,← hval]
  exact hδ n
end

                
section
open Filter Polynomial
noncomputable section

variable {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {χ : (ι → ℝ) → ℝ} {g : ℝ → ι → ℝ} {r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Period (G : E396Nil ι) (g : ℝ → ι → ℝ) (p : ℕ) :=
  ∀ n : ℤ, G.proj (g (n+p:ℤ)) = G.proj (g n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.WTest [DecidableEq ι] (G : E396Nil ι) (r : ℕ) (χ : (ι → ℝ) → ℝ) : Prop where
  poly : E396RPoly G.w r χ
  zero : χ 0 = 0
  slope : ∃ i : ι, G.w i = r ∧ ∃ c : ℚ, c ≠ 0 ∧
    ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t
  defect : E396BiPoly true G.w (r-1) (fun x y => χ (G.mul x y) - χ x - χ y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Balanced [DecidableEq ι] (G : E396Nil ι) (w : E396Window)
    (g : ℕ → ℝ → ι → ℝ) : Prop :=
  ∀ r χ, G.WTest r χ → ∀ m : ℕ, 0 < m → ∀ᶠ X in w.base, ∀ P : Polynomial ℝ,
    (∀ t : ℝ, P.eval t = χ (g X t)) → ∀ a : ℤ, (m:ℝ)*P.coeff r ≠ a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.apply_poly (hg : G.Seq g) (hχ : E396APoly G.w r χ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ r ∧ ∀ t : ℝ, Q.eval t = χ (g t) :=
  (hχ.comp (hg.poly (E396WPoly.var (w:=fun _ : Unit => 1) ()))).diag_polynomial


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.map {a : (ι → ℝ) → κ → ℝ} (hg : G.Seq g)
    (ha : E396WMap false G.w H.w a) : H.Seq (fun t => a (g t)) := by
  intro i
  obtain ⟨P,hP,hval⟩ := hg.apply_poly (ha i)
  exact ⟨P,hP,fun t => (hval t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.group_mul {h : ℝ → ι → ℝ} (hg : G.Seq g) (hh : G.Seq h) :
    G.Seq (fun t => G.mul (g t) (h t)) := by
  let f : (Unit → ℝ) → ℝ := fun z => z ()
  have hf : E396APoly (fun _ => 1) 1 f := .var (w:=fun _ : Unit => 1) ()
  intro i
  obtain ⟨Q,hQ,hq⟩ := (G.mprod (hg.poly hf) (hh.poly hf) i).diag_polynomial
  exact ⟨Q,hQ,fun t => (hq t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.periodic {p : ℕ} (h : G.Period g p) :
    Function.Periodic (fun n : ℤ => G.proj (g n)) (p:ℤ) := h
end
end

              
section
open Finset

                                                                  
                                                                       
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_int_square (K D : ℕ) (u v w z : ℝ) : Prop :=
  ∃ a b c e : ℤ,
    K*u = (a:ℝ) ∧ K*v = (a:ℝ)+D*b ∧ K*w = (a:ℝ)+D*c ∧
    K*z = (a:ℝ)+D*((b:ℝ)+c)+(D:ℝ)^2*e

variable {K L D : ℕ} {u v w z u' v' w' z' : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_int_square.add (h : e396_int_square K D u v w z)
    (h' : e396_int_square L D u' v' w' z') :
    e396_int_square (K*L) D (u+u') (v+v') (w+w') (z+z') := by
  obtain ⟨a,b,c,e,ha,hb,hc,he⟩ := h
  obtain ⟨a',b',c',e',ha',hb',hc',he'⟩ := h'
  have hh (r s : ℝ) : (↑(K*L:ℕ):ℝ)*(r+s) = L*(K*r)+K*(L*s) := by
    push_cast
    ring
  refine ⟨(L:ℤ)*a+K*a',(L:ℤ)*b+K*b',(L:ℤ)*c+K*c',(L:ℤ)*e+K*e',?_,?_,?_,?_⟩
  all_goals
    rw [hh]
    simp only [ha,hb,hc,he,ha',hb',hc',he']
    push_cast
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_int_square.mul (h : e396_int_square K D u v w z)
    (h' : e396_int_square L D u' v' w' z') :
    e396_int_square (K*L) D (u*u') (v*v') (w*w') (z*z') := by
  obtain ⟨a,b,c,e,ha,hb,hc,he⟩ := h
  obtain ⟨a',b',c',e',ha',hb',hc',he'⟩ := h'
  refine ⟨a*a',a*b'+b*a'+D*b*b',a*c'+c*a'+D*c*c',
    a*e'+e*a'+b*c'+c*b'+D*((b+c)*e'+e*(b'+c'))+(D:ℤ)^2*(e*e'),?_,?_,?_,?_⟩
  all_goals
    rw [Nat.cast_mul,mul_mul_mul_comm (K:ℝ) L]
    simp only [ha,hb,hc,he,ha',hb',hc',he']
    push_cast
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_int_square.first (h : e396_int_square K D u v w z) (hu : u = 0)
    (hK : 0 < K) {m : ℕ} (hD : K*m ∣ D) :
    ∃ b : ℤ, (b:ℝ) = (m:ℝ)⁻¹*v := by
  obtain ⟨a,b,c,e,ha,hb,_,_⟩ := h
  obtain ⟨j,rfl⟩ := hD
  rw [hu,mul_zero] at ha
  rw [← ha,zero_add] at hb
  by_cases hm : m = 0
  · exact ⟨0,by simp [hm]⟩
  refine ⟨(j:ℤ)*b,?_⟩
  apply mul_left_cancel₀ (by positivity : (K:ℝ) ≠ 0)
  rw [mul_left_comm (K:ℝ) _ v,hb]
  push_cast
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_int_square.second (h : e396_int_square K D u v w z) (hu : u = 0)
    (hK : 0 < K) (hD : 0 < D) (hKD : K ∣ D) :
    ∃ e : ℤ, (e:ℝ) = (D:ℝ)⁻¹ * (z-v-w) := by
  obtain ⟨a,b,c,e,ha,hb,hc,he⟩ := h
  have hh : K*(z-v-w) = (D:ℝ)^2*e := by
    rw [hu,mul_zero] at ha
    rw [mul_sub,mul_sub,he,hb,hc,← ha]
    ring
  obtain ⟨j,rfl⟩ := hKD
  have hj : 0 < j := Nat.pos_of_mul_pos_left hD
  refine ⟨(j:ℤ)*e,?_⟩
  apply mul_left_cancel₀ (by positivity : (K:ℝ) ≠ 0)
  rw [mul_left_comm (K:ℝ) _ (z-v-w),hh]
  push_cast
  field_simp

variable {ι κ : Type} {W : ι → ℕ} {V : κ → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.square_den (hf : E396RPoly W d f) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : ℕ) (x y : ι → ℝ), e396_intPoint x → e396_intPoint y →
      e396_int_square K D (f 0) (f ((D:ℝ) • x)) (f ((D:ℝ) • y))
        (f ((D:ℝ) • x + (D:ℝ) • y)) := by
  induction hf with
  | const a h =>
    obtain ⟨q,rfl⟩ := h rfl
    have hh : (q.den:ℝ) * (q:ℝ) = q.num := by
      have := q.den_pos
      rw [Rat.cast_def]
      field_simp
    exact ⟨q.den,q.den_pos,fun _ _ _ _ _ => ⟨q.num,0,0,0,by simp [hh]⟩⟩
  | var i =>
    refine ⟨1,by decide,fun D x y hx hy => ?_⟩
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨0,a,b,0,by simp [Pi.smul_apply,ha,hb,mul_add]⟩
  | add _ _ h h' =>
    obtain ⟨K,hK,ha⟩ := h
    obtain ⟨L,hL,hb⟩ := h'
    exact ⟨K*L,by positivity,fun D x y hx hy => (ha D x y hx hy).add (hb D x y hx hy)⟩
  | mul _ _ h h' =>
    obtain ⟨K,hK,ha⟩ := h
    obtain ⟨L,hL,hb⟩ := h'
    exact ⟨K*L,by positivity,fun D x y hx hy => (ha D x y hx hy).mul (hb D x y hx hy)⟩
  | mono _ _ h => exact h


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.scale_int [Fintype κ] {F : (ι → ℝ) → κ → ℝ} (hf : E396WMap true W V F)
    (hz : F 0 = 0) : ∃ K : ℕ, 0 < K ∧ ∀ (D m : ℕ), K*m ∣ D →
      ∀ x, e396_intPoint x → e396_intPoint ((m:ℝ)⁻¹ • F ((D:ℝ) • x)) := by
  choose L hL h using fun i => (hf i).square_den
  refine ⟨∏ i, L i,prod_pos (fun i _ => hL i),fun D m hd x hx i => ?_⟩
  exact (h i D x x hx hx).first (congrFun hz i) (hL i)
    ((mul_dvd_mul (dvd_prod_of_mem L (mem_univ i)) dvd_rfl).trans hd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scale_mul_int [Fintype ι] {M : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
    (hm : E396WMap true (Sum.elim W W) W (fun z => M (z ∘ Sum.inl) (z ∘ Sum.inr)))
    (hl : ∀ x, M 0 x = x) (hr : ∀ x, M x 0 = x) :
    ∃ K : ℕ, 0 < K ∧ ∀ D : ℕ, 0 < D → K ∣ D →
      ∀ x y, e396_intPoint x → e396_intPoint y →
        e396_intPoint ((D:ℝ)⁻¹ • M ((D:ℝ) • x) ((D:ℝ) • y)) := by
  choose L hL h using fun i => (hm i).square_den
  refine ⟨∏ i, L i,prod_pos (fun i _ => hL i),fun D hD hd x y hx hy i => ?_⟩
  let X := Sum.elim x (0 : ι → ℝ)
  let Y := Sum.elim (0 : ι → ℝ) y
  have hx' : e396_intPoint X := by rintro (j|j); exact hx j; exact e396_intPoint_zero j
  have hy' : e396_intPoint Y := by rintro (j|j); exact e396_intPoint_zero j; exact hy j
  have he := (h i D X Y hx' hy').second (congrFun (hl 0) i) (hL i) hD
    ((dvd_prod_of_mem L (mem_univ i)).trans hd)
  change ∃ e : ℤ, (e:ℝ) = (D:ℝ)⁻¹ *
    (M ((D:ℝ) • x + (D:ℝ) • 0) ((D:ℝ) • 0 + (D:ℝ) • y) i -
      M ((D:ℝ) • x) ((D:ℝ) • 0) i - M ((D:ℝ) • 0) ((D:ℝ) • y) i) at he
  simp only [smul_zero,add_zero,zero_add,hl,hr,Pi.smul_apply,smul_eq_mul] at he
  obtain ⟨e,he⟩ := he
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  refine ⟨e+a+b,?_⟩
  rw [Int.cast_add,Int.cast_add,he,ha,hb,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring


                                                                       
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scale_inverse_int {M : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
    (hm : E396WMap true (Sum.elim W W) W (fun z => M (z ∘ Sum.inl) (z ∘ Sum.inr)))
    (hw : ∀ i, 0 < W i) (hl : ∀ x, M 0 x = x)
    (hi : ∀ x y, e396_intPoint x → e396_intPoint y → e396_intPoint (M x y))
    {x y : ι → ℝ} (hx : e396_intPoint x) (hxy : M x y = 0) : e396_intPoint y := by
  suffices hh : ∀ d i, W i < d → ∃ n : ℤ, (n:ℝ) = y i from
    fun i => hh (W i+1) i (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro i h; omega
  | succ d ih =>
    intro i h
    let z := fun j => if W j < W i then y j else 0
    have hz : e396_intPoint z := by
      intro j
      by_cases hj : W j < W i
      · simpa only [z,ite_eq_left hj] using ih j (by omega)
      exact ⟨0,by simp [z,hj]⟩
    have he := (hm i).top_add (by rintro (j|j) <;> exact hw j)
      (Sum.elim x z) (Sum.elim (0 : ι → ℝ) (y-z)) (by
        rintro (j|j) hj
        · rfl
        change W j < W i at hj
        change y j - z j = 0
        simp [z,hj])
    change M (x+0) (z+(y-z)) i = M x z i + (M 0 (y-z) i - M 0 0 i) at he
    have hzi : z i = 0 := by simp [z]
    simp only [add_zero,add_sub_cancel,hxy,hl,Pi.zero_apply,Pi.sub_apply,hzi,sub_zero] at he
    obtain ⟨n,hn⟩ := hi _ _ hx hz i
    exact ⟨-n,by rw [Int.cast_neg,hn]; linarith⟩
end

              
section
open Finset

variable {ι κ : Type} {v w : ι → ℕ} {u : κ → ℕ} {rat : Bool}
    {d : ℕ} {f : (ι → ℝ) → ℝ}

                                                                    
                                                                    
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Cover (G H : E396Nil ι) where
  F : (ι → ℝ) ≃ (ι → ℝ)
  zero : F 0 = 0
  mul : ∀ x y, F (H.mul x y) = G.mul (F x) (F y)
  poly : E396WMap true H.w G.w F
  poly_old : E396WMap true G.w G.w F
  inv_poly : E396WMap true G.w G.w F.symm
  int : ∀ x, e396_intPoint x → e396_intPoint (F x)
  back : ∃ m : ℕ, 0 < m ∧ ∀ x, e396_intPoint x → e396_intPoint (F.symm ((m:ℝ) • x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.rscale {F : (ι → ℝ) → κ → ℝ} (hf : E396WMap rat w u F) (q : ℚ) :
    E396WMap rat w u (fun x => (q:ℝ) • F x) := by
  intro i
  simp only [Pi.smul_apply,smul_eq_mul]
  simpa only [zero_add] using (E396WPoly.ratCast (d:=0) q).mul (hf i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.scale_nat {F : (ι → ℝ) → κ → ℝ} (hf : E396WMap rat w u F) (D : ℕ) :
    E396WMap rat w u (fun x => (D:ℝ) • F x) := by simpa using hf.rscale D

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.scale_inv {F : (ι → ℝ) → κ → ℝ} (hf : E396WMap rat w u F) (D : ℕ) :
    E396WMap rat w u (fun x => (D:ℝ)⁻¹ • F x) := by simpa using hf.rscale (D:ℚ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.lower_inputs (hf : E396WPoly rat w d f) (h : ∀ i, v i ≤ w i) :
    E396WPoly rat v d f := hf.comp (p:=fun x => x) (fun i => (E396WPoly.var i).mono (h i))

variable {G H : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.symm_zero (C : G.Cover H) : C.F.symm 0 = 0 :=
  C.F.injective (by rw [C.F.apply_symm_apply,C.zero])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.symm_mul (C : G.Cover H) (x y : ι → ℝ) :
    C.F.symm (G.mul x y) = H.mul (C.F.symm x) (C.F.symm y) :=
  C.F.injective (by rw [C.F.apply_symm_apply,C.mul,C.F.apply_symm_apply,C.F.apply_symm_apply])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.inv (C : G.Cover H) (x : ι → ℝ) : C.F (H.inv x) = G.inv (C.F x) := by
  have hh := C.mul (H.inv x) x
  rw [H.inv_mul,C.zero] at hh
  rw [← G.mul_inv_right (C.F (H.inv x)) (C.F x),← hh,G.zero_mul]

                                                                  
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cover_make (G : E396Nil ι) (v : ι → ℕ) (hv : ∀ i, 0 < v i)
    (F : (ι → ℝ) ≃ (ι → ℝ)) (h0 : F 0 = 0)
    (hp : E396WMap true v G.w F) (ho : E396WMap true G.w G.w F)
    (hb : E396WMap true G.w G.w F.symm)
    (hm : E396WMap true (Sum.elim v v) v (fun z =>
      F.symm (G.mul (F (z ∘ Sum.inl)) (F (z ∘ Sum.inr)))))
    (hi : E396WMap true v v (fun x => F.symm (G.inv (F x))))
    (hint : ∀ x y, e396_intPoint x → e396_intPoint y →
      e396_intPoint (F.symm (G.mul (F x) (F y))))
    (hf : ∀ x, e396_intPoint x → e396_intPoint (F x))
    (hback : ∃ m : ℕ, 0 < m ∧ ∀ x, e396_intPoint x → e396_intPoint (F.symm ((m:ℝ) • x))) :
    ∃ (H : E396Nil ι) (C : G.Cover H), H.w = v ∧ C.F = F := by
  let M := fun x y => F.symm (G.mul (F x) (F y))
  let I := fun x => F.symm (G.inv (F x))
  have hz : F.symm 0 = 0 := F.injective (by rw [F.apply_symm_apply,h0])
  have hl (x) : M 0 x = x := by simp [M,h0,G.zero_mul]
  have hr (x) : M x 0 = x := by simp [M,h0,G.mul_zero]
  have hL (x) : M (I x) x = 0 := by simp [M,I,G.inv_mul,hz]
  have hR (x) : M x (I x) = 0 := by simp [M,I,G.mul_inv,hz]
  have ha (x y z) : M (M x y) z = M x (M y z) := by simp [M,G.assoc]
  let H : E396Nil ι := ⟨v,hv,M,I,ha,hl,hr,hL,hR,hm,hi,fun {x y} => hint x y,
    fun {x} hx => e396_scale_inverse_int (M:=M) hm hv hl hint hx (hR x)⟩
  let C : G.Cover H := ⟨F,h0,fun _ _ => F.apply_symm_apply _,hp,ho,hb,hf,hback⟩
  exact ⟨H,C,rfl,rfl⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_dilate_equiv (ι : Type) {D : ℕ} (hD : 0 < D) : (ι → ℝ) ≃ (ι → ℝ) where
  toFun x := (D:ℝ) • x
  invFun x := (D:ℝ)⁻¹ • x
  left_inv x := inv_smul_smul₀ (by positivity) x
  right_inv x := smul_inv_smul₀ (by positivity) x

                                                                      
                                                                     
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cover_exists [Fintype ι] (G : E396Nil ι) (v : ι → ℕ)
    (hv : ∀ i, 0 < v i) (F : (ι → ℝ) ≃ (ι → ℝ)) (h0 : F 0 = 0)
    (hp : E396WMap true v G.w F) (ho : E396WMap true G.w G.w F)
    (hb : E396WMap true G.w G.w F.symm)
    (hm : E396WMap true (Sum.elim v v) v (fun z =>
      F.symm (G.mul (F (z ∘ Sum.inl)) (F (z ∘ Sum.inr)))))
    (hi : E396WMap true v v (fun x => F.symm (G.inv (F x)))) :
    ∃ (H : E396Nil ι) (C : G.Cover H) (D : ℕ), 0 < D ∧ H.w = v ∧
      (∀ x, C.F x = F ((D:ℝ) • x)) ∧ ∀ x, C.F.symm x = (D:ℝ)⁻¹ • F.symm x := by
  let M := fun x y => F.symm (G.mul (F x) (F y))
  have hz : F.symm 0 = 0 := F.injective (by rw [F.apply_symm_apply,h0])
  have hl (x) : M 0 x = x := by simp [M,h0,G.zero_mul]
  have hr (x) : M x 0 = x := by simp [M,h0,G.mul_zero]
  obtain ⟨K,hK,h⟩ := e396_scale_mul_int (M:=M) hm hl hr
  obtain ⟨L,hL,h'⟩ := hp.scale_int h0
  obtain ⟨B,hB,h''⟩ := hb.scale_int hz
  let D := K*L
  have hD : 0 < D := Nat.mul_pos hK hL
  let T := (e396_dilate_equiv ι hD).trans F
  have ht : T 0 = 0 := by
    change F ((D:ℝ) • (0 : ι → ℝ)) = 0
    rw [smul_zero,h0]
  have hfd (x) (hx : e396_intPoint x) : e396_intPoint (T x) := by
    have hh := h' D 1 (by rw [mul_one]; exact dvd_mul_left _ _) x hx
    change e396_intPoint (F ((D:ℝ) • x))
    simpa only [Nat.cast_one,inv_one,one_smul] using hh
  have hscale : E396WMap true (Sum.elim v v) (Sum.elim v v)
      (fun z => Sum.elim ((D:ℝ) • (z ∘ Sum.inl)) ((D:ℝ) • (z ∘ Sum.inr))) :=
    (E396WMap.fst.scale_nat D).pair (E396WMap.snd.scale_nat D)
  obtain ⟨H,C,hw,hC⟩ := G.cover_make v hv T ht
    (hp.comp (E396WMap.id.scale_nat D)) (ho.comp (E396WMap.id.scale_nat D))
    (hb.scale_inv D) ((hm.comp hscale).scale_inv D)
    ((hi.comp (E396WMap.id.scale_nat D)).scale_inv D)
    (h D hD (dvd_mul_right _ _)) hfd
    ⟨B*D, Nat.mul_pos hB hD, h'' (B*D) D dvd_rfl⟩
  refine ⟨H,C,D,hD,hw,?_,?_⟩ <;> rw [hC] <;> exact fun _ => rfl
end

              
section
open Finset Function

variable {ι : Type} [DecidableEq ι] {i : ι} {χ : (ι → ℝ) → ℝ}
    {c : ℚ} {w : ι → ℕ} {ℓ : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_update_add_single (x : ι → ℝ) (i : ι) (t : ℝ) :
    update x i t = x + Pi.single i (t - x i) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  simp [hj]

                                                                     
                                                                  
                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_change (hp : E396RPoly w (w i) χ) (h0 : χ 0 = 0)
    (hc : c ≠ 0) (hs : ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t) :
    ∃ F : (ι → ℝ) ≃ (ι → ℝ), F 0 = 0 ∧ E396WMap true w w F ∧
      E396WMap true w w F.symm ∧ ∀ x, F.symm x = update x i (χ x) := by
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  let A (x : ι → ℝ) := x + Pi.single i ((x i - χ x) * (c:ℝ)⁻¹)
  let B (x : ι → ℝ) := update x i (χ x)
  have he (x : ι → ℝ) : χ (A x) = x i := by
    unfold A
    rw [hs,mul_comm (c:ℝ),mul_assoc,inv_mul_cancel₀ hc',mul_one]
    ring
  have hL : LeftInverse B A := by
    intro x
    unfold B
    rw [he]
    ext j
    by_cases hj : j = i
    · simp [hj]
    simp [A,hj]
  have hR : RightInverse B A := by
    intro x
    have hh : χ (B x) = χ x + (c:ℝ)*(χ x-x i) := by
      unfold B
      rw [e396_update_add_single,hs]
    unfold A
    rw [hh]
    ext j
    by_cases hj : j = i
    · subst j
      simp only [B,Pi.add_apply,update_self,Pi.single_eq_same]
      field_simp
      ring
    simp [B,hj]
  let F : (ι → ℝ) ≃ (ι → ℝ) := ⟨A,B,hL,hR⟩
  refine ⟨F,?_,?_,?_,fun _ => rfl⟩
  · change A 0 = 0
    simp [A,h0]
  · intro j
    change E396RPoly w (w j) (fun x => A x j)
    by_cases hj : j = i
    · subst j
      simp only [A,Pi.add_apply,Pi.single_eq_same]
      have h := ((E396WPoly.var i).sub hp).mul (E396WPoly.ratCast (d:=0) c⁻¹)
      rw [Rat.cast_inv] at h
      exact (E396WPoly.var i).add h
    · simp only [A,Pi.add_apply,Pi.single_eq_of_ne hj,add_zero]
      exact E396WPoly.var j
  · intro j
    change E396RPoly w (w j) (fun x => B x j)
    by_cases hj : j = i
    · subst j
      simpa only [B,update_self] using hp
    · simp only [B,update_of_ne hj]
      exact E396WPoly.var j


variable {κ : Type} {v : κ → ℕ} {a b : (κ → ℝ) → ι → ℝ} {G : E396Nil ι}

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lower_mul_poly
    (hd : E396BiPoly true G.w ℓ (fun x y => χ (G.mul x y) - χ x - χ y))
    (ha : E396WMap true v G.w a) (hb : E396WMap true v G.w b)
    (hχa : E396RPoly v ℓ (fun z => χ (a z))) (hχb : E396RPoly v ℓ (fun z => χ (b z))) :
    E396RPoly v ℓ (fun z => χ (G.mul (a z) (b z))) := by
  simpa only [sub_add_cancel] using ((hd.comp ha hb).add hχb).add hχa

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lower_inv_poly (h0 : χ 0 = 0)
    (hd : E396BiPoly true G.w ℓ (fun x y => χ (G.mul x y) - χ x - χ y))
    (ha : E396WMap true v G.w a) (hχa : E396RPoly v ℓ (fun z => χ (a z))) :
    E396RPoly v ℓ (fun z => χ (G.inv (a z))) := by
  have hh := hd.comp ha (G.minv ha)
  simpa only [G.mul_inv,h0,zero_sub,sub_sub_cancel] using hχa.neg.sub hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.lower_update (ha : E396WMap true v w a)
    (hχa : E396RPoly v ℓ (fun z => χ (a z))) :
    E396WMap true v (update w i ℓ) (fun z => update (a z) i (χ (a z))) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [update_self]
    exact hχa
  · simp only [update_of_ne hj]
    exact ha j

                                                                      
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lower [Fintype ι] (G : E396Nil ι)
    (hℓ : 0 < ℓ) (hi : ℓ < G.w i)
    (hp : E396RPoly G.w (G.w i) χ) (h0 : χ 0 = 0)
    (hc : c ≠ 0) (hs : ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t)
    (hd : E396BiPoly true G.w ℓ (fun x y => χ (G.mul x y) - χ x - χ y)) :
    ∃ (H : E396Nil ι) (C : G.Cover H) (D : ℕ), 0 < D ∧ H.w = update G.w i ℓ ∧
      ∀ x, C.F.symm x = (D:ℝ)⁻¹ • update x i (χ x) := by
  let V := update G.w i ℓ
  have hv : ∀ j, 0 < V j := by
    intro j
    by_cases hj : j = i
    · simpa [V,hj]
    simpa [V,hj] using G.pos j
  have hl : ∀ j, V j ≤ G.w j := by
    intro j
    by_cases hj : j = i
    · simpa [V,hj] using hi.le
    simp [V,hj]
  obtain ⟨F,hF,hA,hB,hb⟩ := e396_slot_change hp h0 hc hs
  have ha : E396WMap true V G.w F := fun j => (hA j).lower_inputs hl
  have hh (x : ι → ℝ) : χ (F x) = x i := by
    have := congrFun (hb (F x)) i
    simpa using this.symm
  have hu : E396RPoly V ℓ (fun x => χ (F x)) := by
    simp only [hh]
    simpa only [V,update_self] using E396WPoly.var (rat:=true) (w:=V) i
  have hm : E396WMap true (Sum.elim V V) V (fun z =>
      F.symm (G.mul (F (z ∘ Sum.inl)) (F (z ∘ Sum.inr)))) := by
    have ha₁ := ha.comp (E396WMap.fst (v:=V) (w:=V))
    have ha₂ := ha.comp (E396WMap.snd (v:=V) (w:=V))
    simp only [hb]
    exact (G.mprod ha₁ ha₂).lower_update (E396Nil.lower_mul_poly hd ha₁ ha₂
      (hu.comp E396WMap.fst) (hu.comp E396WMap.snd))
  have hinv : E396WMap true V V (fun x => F.symm (G.inv (F x))) := by
    simp only [hb]
    exact (G.minv ha).lower_update (E396Nil.lower_inv_poly h0 hd ha hu)
  obtain ⟨H,C,D,hD,hw,_,h⟩ := G.cover_exists V hv F hF ha hA hB hm hinv
  exact ⟨H,C,D,hD,hw,fun x => by rw [h,hb]⟩
end

              
section
section

variable {ι : Type} [DecidableEq ι] {i : ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_slot_put (i : ι) (x : {a : ι // a ≠ i} → ℝ) (a : ι) : ℝ :=
  if ha : a ≠ i then x ⟨a,ha⟩ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_slot_del (i : ι) (x : ι → ℝ) (a : {a : ι // a ≠ i}) : ℝ := x a.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_put_zero (i : ι) : e396_slot_put i 0 = 0 := by
  ext a
  simp [e396_slot_put]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_put_eq_zero (x : {a : ι // a ≠ i} → ℝ) : e396_slot_put i x i = 0 := by
  simp [e396_slot_put]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_del_put (x : {a : ι // a ≠ i} → ℝ) :
    e396_slot_del i (e396_slot_put i x) = x := by
  funext a
  exact dite_eq_left a.property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_put_del {x : ι → ℝ} (hx : x i = 0) : e396_slot_put i (e396_slot_del i x) = x := by
  funext a
  by_cases ha : a = i
  · rw [ha,e396_slot_put_eq_zero,hx]
  exact dite_eq_left ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_put_int {x : {a : ι // a ≠ i} → ℝ}
    (hx : e396_intPoint x) : e396_intPoint (e396_slot_put i x) := by
  intro a
  unfold e396_slot_put
  split
  · exact hx _
  · exact ⟨0,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slot_put_poly (i : ι) (w : ι → ℕ) :
    E396WMap true (fun a : {a : ι // a ≠ i} => w a.val) w (e396_slot_put i) := by
  intro a
  by_cases ha : a = i
  · subst a
    simp only [e396_slot_put_eq_zero]
    exact .zero
  · simp only [e396_slot_put,dite_eq_left ha]
    exact .var (w:=fun a : {a : ι // a ≠ i} => w a.val) ⟨a,ha⟩

variable (G : E396Nil ι) (i : ι) (ha : ∀ x y, G.mul x y i = x i + y i)
include ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slot_zero_mul (x y : {a : ι // a ≠ i} → ℝ) :
    G.mul (e396_slot_put i x) (e396_slot_put i y) i = 0 := by
  rw [ha,e396_slot_put_eq_zero,e396_slot_put_eq_zero,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slot_zero_inv (x : {a : ι // a ≠ i} → ℝ) : G.inv (e396_slot_put i x) i = 0 := by
  have hh := ha (G.inv (e396_slot_put i x)) (e396_slot_put i x)
  rw [G.inv_mul,e396_slot_put_eq_zero,add_zero] at hh
  exact hh.symm

                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.zeroSlot : E396Nil {a : ι // a ≠ i} where
  w j := G.w j.val
  pos j := G.pos _
  mul x y := e396_slot_del i (G.mul (e396_slot_put i x) (e396_slot_put i y))
  inv x := e396_slot_del i (G.inv (e396_slot_put i x))
  assoc x y z := by
    rw [e396_slot_put_del (G.slot_zero_mul i ha _ _),
      e396_slot_put_del (G.slot_zero_mul i ha _ _),G.assoc]
  zero_mul x := by rw [e396_slot_put_zero,G.zero_mul,e396_slot_del_put]
  mul_zero x := by rw [e396_slot_put_zero,G.mul_zero,e396_slot_del_put]
  inv_mul x := by rw [e396_slot_put_del (G.slot_zero_inv i ha _),G.inv_mul]; rfl
  mul_inv x := by rw [e396_slot_put_del (G.slot_zero_inv i ha _),G.mul_inv]; rfl
  mul_poly := by
    let w := fun a : {a : ι // a ≠ i} => G.w a.val
    have hh := e396_slot_put_poly i G.w
    exact fun j => G.mprod (hh.comp (E396WMap.fst (v:=w))) (hh.comp E396WMap.snd) j.val
  inv_poly := fun j => G.minv (e396_slot_put_poly i G.w) j.val
  int_mul {_ _} hx hy j := G.int_mul (e396_slot_put_int hx) (e396_slot_put_int hy) j.val
  int_inv {_} hx j := G.int_inv (e396_slot_put_int hx) j.val


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slot_zero_rel (x y : {a : ι // a ≠ i} → ℝ) :
    (G.zeroSlot i ha).rel x y ↔ G.rel (e396_slot_put i x) (e396_slot_put i y) := by
  let z := G.mul (G.inv (e396_slot_put i x)) (e396_slot_put i y)
  have hz : z i = 0 := by
    unfold z
    rw [ha,G.slot_zero_inv i ha,e396_slot_put_eq_zero,add_zero]
  change e396_intPoint (e396_slot_del i
    (G.mul (e396_slot_put i (e396_slot_del i (G.inv (e396_slot_put i x))))
      (e396_slot_put i y))) ↔ e396_intPoint z
  rw [e396_slot_put_del (G.slot_zero_inv i ha x)]
  constructor
  · intro h
    rw [← e396_slot_put_del hz]
    exact e396_slot_put_int h
  · exact fun h a => h a.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.slot_zero_map : (G.zeroSlot i ha).Space → G.Space :=
  Quotient.lift (fun x => G.proj (e396_slot_put i x)) fun x y h =>
    (G.proj_eq _ _).mpr ((G.slot_zero_rel i ha x y).mp h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slot_zero_map_continuous : Continuous (G.slot_zero_map i ha) := by
  apply (G.zeroSlot i ha).quotient_proj.continuous_iff.mpr
  exact G.continuous_proj.comp (continuous_pi fun j => (e396_slot_put_poly i G.w j).continuous)

                                                                        
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slot_zero_lift {g : ℝ → ι → ℝ} {p : ℕ}
    (hg : G.Seq g) (hp : G.Period g p) (h0 : ∀ t, g t i = 0) :
    ∃ h : ℝ → {a : ι // a ≠ i} → ℝ, (G.zeroSlot i ha).Seq h ∧
      (G.zeroSlot i ha).Period h p ∧ (g 0 = 0 → h 0 = 0) ∧ ∀ t : ℝ,
      G.slot_zero_map i ha ((G.zeroSlot i ha).proj (h t)) = G.proj (g t) := by
  refine ⟨fun t => e396_slot_del i (g t),fun a => hg a.val,?_,?_,?_⟩
  · intro n
    rw [(G.zeroSlot i ha).proj_eq,G.slot_zero_rel,
      e396_slot_put_del (h0 _),e396_slot_put_del (h0 _)]
    exact (G.proj_eq _ _).mp (hp n)
  · intro h0'; exact congrArg (e396_slot_del i) h0'
  · intro t
    exact congrArg G.proj (e396_slot_put_del (h0 t))

end
end

                 
section
open Polynomial Finset

section

                                                                            
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cover_poly (P : ℝ[X]) (M d : ℕ) (hd : P.natDegree ≤ d)
    (h0 : P.eval 0 = 0) (hint : ∀ n : ℕ, ∃ z : ℤ, (z:ℝ) = P.eval (n:ℝ)) :
    ∃ z : ℤ, P.eval ((M * d.factorial:ℕ):ℝ) = M * (z:ℝ) := by
  let D := M * d.factorial
  have ht (i : ℕ) : ∃ z : ℤ,
      D.choose i • (fwdDiff 1)^[i] P.eval 0 = M * (z:ℝ) := by
    by_cases h : i = 0
    · exact ⟨0,by simp [h,h0]⟩
    by_cases hi : P.natDegree < i
    · exact ⟨0,by simp [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hi]⟩
    have hdiv : M ∣ D.choose i := by
      obtain ⟨r,hr⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h) ((le_of_not_gt hi).trans hd)
      unfold D
      rw [hr,mul_comm i r,← mul_assoc,Nat.choose_mul_right h,mul_assoc]
      exact Nat.dvd_mul_right _ _
    obtain ⟨a,ha⟩ := hdiv
    choose u hu using hint
    refine ⟨(a:ℤ) * ∑ j ∈ range (i+1), (-1:ℤ)^(i-j) * i.choose j * u j,?_⟩
    rw [ha,fwdDiff_iter_eq_sum_shift]
    simp only [nsmul_eq_mul,mul_one,zero_add,zsmul_eq_mul,Int.cast_mul,Int.cast_sum,
      Int.cast_natCast,hu,Nat.cast_mul,mul_assoc]
  choose z hz using ht
  refine ⟨∑ i ∈ range (D+1), z i,?_⟩
  have he := shift_eq_sum_fwdDiff_iter (1:ℝ) P.eval D 0
  rw [nsmul_eq_mul,mul_one,zero_add] at he
  rw [he,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => hz i

variable {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.left_const (hg : G.Seq g) (x : ι → ℝ) :
    G.Seq (fun t => G.mul x (g t)) := by
  intro i
  have hm := G.mprod (.const x (by simp))
    (hg.poly (v:=fun _ : Unit => 1) (E396WPoly.var (w:=fun _ : Unit => 1) ()))
  obtain ⟨P,hP,he⟩ := (hm i).diag_polynomial
  exact ⟨P,hP,fun t => (he t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cover_period [Fintype ι] (G : E396Nil ι) (M : ℕ) (hM : 0 < M) :
    ∃ D : ℕ, 0 < D ∧ ∀ g : ℝ → ι → ℝ, G.Seq g → ∀ p : ℕ,
      (∀ n : ℤ, G.proj (g (n+p:ℤ)) = G.proj (g n)) →
      ∀ n : ℤ, ∃ z, e396_intPoint z ∧
        G.mul (G.inv (g n)) (g (n+(D:ℤ)*p:ℤ)) = (M:ℝ) • z := by
  let d := univ.sup G.w
  refine ⟨M * d.factorial,Nat.mul_pos hM (Nat.factorial_pos d),?_⟩
  intro g hg p hp n
  let f := fun u : ℝ => G.mul (G.inv (g n)) (g (p*u+n))
  have hf : G.Seq f := (hg.reparam p n).left_const _
  have h0 : f 0 = 0 := by simp [f,G.inv_mul]
  have hperiod (u : ℕ) : G.proj (g (n + (u:ℤ)*p : ℤ)) = G.proj (g n) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hp,ih]
  have hi (u : ℕ) : e396_intPoint (f u) := by
    have hh := (G.proj_eq_iff _ _).mp (hperiod u).symm
    simpa only [f,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      mul_comm (u:ℝ) (p:ℝ),add_comm (n:ℝ)] using hh
  have hm (i : ι) : ∃ z : ℤ, f (M * d.factorial:ℕ) i = M * (z:ℝ) := by
    obtain ⟨P,hdeg,he⟩ := hf i
    rw [he]
    refine e396_cover_poly P M d (hdeg.trans (le_sup (mem_univ i))) ?_ ?_
    · rw [← he,h0]; rfl
    · intro u; rw [← he]; exact hi u i
  choose z hz using hm
  refine ⟨fun i => (z i:ℝ),fun i => ⟨z i,rfl⟩,?_⟩
  funext i
  simpa only [f,Int.cast_add,Int.cast_mul,Int.cast_natCast,Pi.smul_apply,smul_eq_mul,
    mul_comm ((M * d.factorial:ℕ):ℝ) (p:ℝ),add_comm (n:ℝ)] using hz i

end
end

                 
section
open Filter Polynomial
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_test_coeff (P : Polynomial ℝ) (r : ℕ) (hP : P.natDegree ≤ r) (d : ℝ) (hd : d ≠ 0) :
    (P.comp (C d * X)).natDegree ≤ r ∧ (P.comp (C d * X)).coeff r = P.coeff r * d^r := by
  have he : (C d * X).natDegree = 1 := natDegree_C_mul_X _ hd
  have hdeg : (P.comp (C d * X)).natDegree = P.natDegree := by rw [natDegree_comp,he,mul_one]
  refine ⟨hdeg.le.trans hP,?_⟩
  rcases hP.eq_or_lt with h|h
  · have hl := leadingCoeff_comp (p:=P) (show (C d * X).natDegree ≠ 0 by omega)
    rw [leadingCoeff,leadingCoeff,leadingCoeff,hdeg,h,he,coeff_C_mul_X] at hl
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt h),coeff_eq_zero_of_natDegree_lt h,zero_mul]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_test_clear {r m : ℕ} (hr : 0 < r) (hm : 0 < m) {c : ℚ} (hc : c ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℝ, ∀ a : ℤ, (m:ℝ)*x = a →
      ∃ b : ℤ, x*d^r = (c:ℝ)*b := by
  let d := m * (c⁻¹).den
  have he : ((c⁻¹).den:ℝ) * (c:ℝ)⁻¹ = ((c⁻¹).num:ℝ) := by
    exact_mod_cast (Rat.den_mul_eq_num c⁻¹)
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  refine ⟨d,Nat.mul_pos hm (Rat.den_pos _),?_⟩
  intro x a ha
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  refine ⟨a * (c⁻¹).num * d^s,?_⟩
  push_cast
  rw [← ha,← he,pow_succ]
  unfold d
  push_cast
  field_simp


variable {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ} {χ : (ι → ℝ) → ℝ}
    {r p m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.mul (hg : G.Period g p) (a : ℤ) :
    G.Period (fun t => g (a*t)) p := by
  intro n
  have he := hg.periodic.zsmul a (a*n)
  change G.proj (g (a*n+a • (p:ℤ):ℤ)) = G.proj (g (a*n:ℤ)) at he
  simpa only [zsmul_eq_mul,Int.cast_id,← mul_add, Int.cast_mul] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.mod_mul (hg : G.Period g p) {a b : ℤ} (he : a + b*p = 1) (n : ℤ) :
    G.proj (g (a*n:ℤ)) = G.proj (g n) := by
  have h := hg.periodic.zsmul (b*n) (a*n)
  change G.proj (g (a*n+(b*n) • (p:ℤ):ℤ)) = G.proj (g (a*n:ℤ)) at h
  rw [zsmul_eq_mul,Int.cast_id,show a*n+b*n*p = n by linear_combination n*he] at h
  exact h.symm

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.pos (hχ : G.WTest r χ) : 0 < r := by
  obtain ⟨i,hi,_⟩ := hχ.slope
  exact hi ▸ G.pos i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.reduce (hχ : G.WTest r χ) (hm : 0 < m) :
    ∃ d : ℕ, 0 < d ∧ ∀ g : ℝ → ι → ℝ, G.Seq g → g 0 = 0 →
      ∀ p : ℕ, G.Period g p → ∀ P : Polynomial ℝ, (∀ t, P.eval t = χ (g t)) →
      ∀ a : ℤ, (m:ℝ)*P.coeff r = a →
      ∃ h : ℝ → ι → ℝ, G.Seq h ∧ h 0 = 0 ∧ G.Period h p ∧
        (∀ n : ℤ, G.proj (h n) = G.proj (g ((d:ℤ)*n:ℤ))) ∧
        ∃ Q : Polynomial ℝ, Q.natDegree ≤ r-1 ∧ ∀ t, Q.eval t = χ (h t) := by
  obtain ⟨i,hi,c,hc,hval⟩ := hχ.slope
  have hr := hχ.pos
  obtain ⟨d,hd,hclear⟩ := e396_test_clear hr hm hc
  refine ⟨d,hd,?_⟩
  intro g hg hg0 p hper P hP a ha
  have hdeg : P.natDegree ≤ r := by
    obtain ⟨Q,hQ,hq⟩ := hg.apply_poly hχ.poly.real
    have := Polynomial.funext (p:=P) (q:=Q) (fun t => (hP t).trans (hq t).symm)
    exact this.symm ▸ hQ
  obtain ⟨b,hb⟩ := hclear _ _ ha
  let z := fun t : ℝ => (Pi.single i (-(b:ℝ)*t^r) : ι → ℝ)
  let h := fun t : ℝ => G.mul (g (d*t)) (z t)

  have hz : G.Seq z := by
    intro l
    by_cases h : l=i
    · subst l
      exact ⟨C (-(b:ℝ)) * X ^ r,by
        rw [hi]
        exact natDegree_mul_le.trans (by simp),fun t => by simp [z]⟩
    exact ⟨0,by simp,fun _ => by simp [z,h]⟩
  have hdg : G.Seq (fun t => g (d*t)) := by simpa using hg.reparam d 0
  have hproj (n : ℤ) : G.proj (h n) = G.proj (g ((d:ℤ)*n:ℤ)) := by
    rw [Int.cast_mul,Int.cast_natCast]
    refine G.proj_mul_int _ ?_
    intro l
    by_cases he : l=i
    · subst l; exact ⟨-b*n^r,by simp [z]⟩
    exact ⟨0,by simp [z,he]⟩
  refine ⟨h,hdg.group_mul hz,?_,?_,hproj,?_⟩
  · simp [h,z,hg0,G.zero_mul,zero_pow hr.ne']
  · intro n
    rw [hproj,hproj]
    simpa only [Int.cast_mul] using hper.mul d n
  let v : Unit → ℕ := fun _ => 1
  have ht : E396APoly v 1 (fun t => t ()) := .var (w:=v) ()
  have hq := (E396WPoly.real hχ.defect).comp ((hdg.poly ht).pair (hz.poly ht))
  obtain ⟨R,hR,he⟩ := hq.diag_polynomial
  change ∀ t : ℝ, R.eval t = χ (h t) - χ (g (d*t)) - χ (z t) at he
  let Q := P.comp (C (d:ℝ) * X) - C ((c:ℝ)*b) * X^r
  obtain ⟨hd',he'⟩ := e396_test_coeff P r hdeg d (by positivity)
  have heQ : Q.natDegree ≤ r-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [Q,coeff_sub,coeff_C_mul_X_pow]
    by_cases h : n=r
    · rw [h,he',hb,ite_eq_left_iff.mpr (by simp),sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_lt (by omega)),ite_eq_right h,sub_zero]
  refine ⟨R+Q,(natDegree_add_le _ _).trans (max_le hR heQ),?_⟩
  intro t
  have hz' : χ (z t) = (c:ℝ) * (-(b:ℝ)*t^r) := by
    simpa only [zero_add,hχ.zero] using hval 0 (-(b:ℝ)*t^r)
  simp only [eval_add,he,hz',Q,eval_sub,eval_comp,eval_mul,eval_C,eval_X,hP,eval_pow]
  ring
end
end

                   
section
open Function Finset Polynomial
noncomputable section

variable {ι : Type} {G H : E396Nil ι} {g : ℝ → ι → ℝ} {χ : (ι → ℝ) → ℝ}
    {r p m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Cover.down (A : G.Cover H) : H.Space → G.Space :=
  Quotient.lift (fun x => G.proj (A.F x)) fun x y h => by
    refine (G.proj_eq_iff _ _).mpr ?_
    rw [← A.inv,← A.mul]
    exact A.int _ h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.down_proj (A : G.Cover H) (x : ι → ℝ) :
    A.down (H.proj x) = G.proj (A.F x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.down_cont (A : G.Cover H) : Continuous A.down :=
  H.quotient_proj.continuous_iff.mpr (G.continuous_proj.comp
    (continuous_pi fun i => (A.poly i).continuous))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.lift_period [Fintype ι] (A : G.Cover H) :
    ∃ D : ℕ, 0 < D ∧ ∀ g : ℝ → ι → ℝ, G.Seq g →
      ∀ p : ℕ, G.Period g p → H.Period (fun t => A.F.symm (g (D*t))) p := by
  obtain ⟨M,hM,hback⟩ := A.back
  obtain ⟨D,hD,h⟩ := G.cover_period M hM
  refine ⟨D,hD,?_⟩
  intro g hg p hp n
  obtain ⟨z,hz,he⟩ := h g hg p hp (D*n)
  have hh := hback z hz
  rw [← he,A.symm_mul] at hh
  have inv (x) : A.F.symm (G.inv x) = H.inv (A.F.symm x) := by
    apply A.F.injective
    simp [A.inv]
  rw [inv,← H.proj_eq_iff,← mul_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast] at hh
  exact hh.symm


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Factors (G : E396Nil ι) {κ : Type} (H : E396Nil κ) (π : H.Space → G.Space)
    (D : ℕ) (g : ℝ → ι → ℝ) (p : ℕ) :=
  ∃ h : ℝ → κ → ℝ, H.Seq h ∧ H.Period h p ∧ h 0 = 0 ∧
    ∀ n : ℤ, π (H.proj (h n)) = G.proj (g ((D:ℤ)*n:ℤ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factors.restore {κ : Type} {K : E396Nil κ} {π : K.Space → G.Space} {D : ℕ}
    (h : G.Factors K π D g p) (hper : G.Period g p) (hc : Nat.Coprime D p) :
    G.Factors K π 1 g p := by
  obtain ⟨a,b,he⟩ := hc.isCoprime
  obtain ⟨l,hl,hp,hz,hval⟩ := h
  refine ⟨fun t => l (a*t),?_,hp.mul a,?_,?_⟩
  · simpa using hl.reparam a 0
  · simpa using hz
  intro n
  dsimp only
  rw [← Int.cast_mul,hval,← mul_assoc,Nat.cast_one,one_mul]
  exact hper.mod_mul (b:=b) (by rwa [mul_comm (D:ℤ)]) n

variable [DecidableEq ι] [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.descend_pos {k : ℕ} (hw : ∀ i, G.w i < k)
    (hχ : G.WTest r χ) (hr : 1 < r) :
    ∃ (H : E396Nil ι) (π : H.Space → G.Space) (D : ℕ),
      Continuous π ∧ 0 < D ∧ (∀ i, H.w i < k) ∧ (∑ i, H.w i) < (∑ i, G.w i) ∧
      ∀ (g : ℝ → ι → ℝ) (p : ℕ), G.Seq g → G.Period g p → g 0 = 0 →
        ∀ Q : Polynomial ℝ, Q.natDegree ≤ r-1 → (∀ t, Q.eval t = χ (g t)) →
          G.Factors H π D g p := by
  obtain ⟨i,hi,c,hc,hs⟩ := hχ.slope
  subst r
  obtain ⟨H,A,E,_,hh,he⟩ :=
    G.lower (i:=i) (ℓ:=G.w i-1) (by omega) (by omega) hχ.poly hχ.zero hc hs hχ.defect
  obtain ⟨D,hD,hp⟩ := A.lift_period
  have hw' (l) : H.w l ≤ G.w l := by
    by_cases h : l=i
    · simp [hh,h]
    simp [hh,h]
  refine ⟨H,A.down,D,A.down_cont,hD,fun l => (hw' l).trans_lt (hw l),?_,?_⟩
  · exact sum_lt_sum (fun l _ => hw' l) ⟨i,mem_univ _,by rw [hh,update_self]; omega⟩

  intro g p hg hp' hz Q hQ hv
  have hhg : H.Seq (fun t => A.F.symm (g t)) := by
    intro l
    by_cases h : l=i
    · subst l
      refine ⟨C ((E:ℝ)⁻¹) * Q,?_,?_⟩
      · rw [hh,update_self]
        exact natDegree_mul_le.trans (by simpa using hQ)
      · intro t
        simp [he,hv]
    · rw [hh,update_of_ne h]
      obtain ⟨R,hR,hr⟩ := hg.apply_poly (A.inv_poly l).real
      exact ⟨R,hR,fun t => (hr t).symm⟩
  refine ⟨_,?_,hp g hg p hp',?_,?_⟩
  · simpa only [add_zero] using hhg.reparam D 0
  · simp [hz,A.symm_zero]
  · intro n
    rw [A.down_proj,Equiv.apply_symm_apply,Int.cast_mul,Int.cast_natCast]
end
end

                 
section
open Function

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : E396Nil ι)
    {χ : (ι → ℝ) → ℝ} {i : ι} {c : ℚ}

                                                                          
                                                                         
                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernel_slot (hp : E396RPoly G.w (G.w i) χ) (h0 : χ 0 = 0)
    (hc : c ≠ 0) (hs : ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t)
    (ha : ∀ x y, χ (G.mul x y) = χ x + χ y) :
    ∃ (K : E396Nil ι) (C : G.Cover K), K.w = G.w ∧
      (∀ x y, K.mul x y i = x i + y i) ∧ (∀ x, χ x = 0 → C.F.symm x i = 0) := by
  obtain ⟨F,hF,hA,hB,hb⟩ := e396_slot_change hp h0 hc hs
  obtain ⟨K,C,d,hd,hw,hf,hsymm⟩ := G.cover_exists G.w G.pos F hF hA hA hB
    (hB.comp (G.mprod (hA.comp .fst) (hA.comp .snd))) (hB.comp (G.minv hA))
  have hχ (x : ι → ℝ) : χ (C.F x) = (d:ℝ) * x i := by
    have hh := congrFun (hb (F ((d:ℝ) • x))) i
    rw [hf]
    simpa only [Equiv.symm_apply_apply,update_self,Pi.smul_apply,smul_eq_mul] using hh.symm
  refine ⟨K,C,hw,?_,?_⟩
  · intro x y
    apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
    rw [← hχ,C.mul,ha,hχ,hχ,mul_add]
  · intro x hx
    rw [hsymm,hb,Pi.smul_apply,update_self,hx,smul_zero]

                                                                          
                                                                            
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernel_cover_additive (hp : E396RPoly G.w (G.w i) χ) (h0 : χ 0 = 0)
    (hc : c ≠ 0) (hs : ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t)
    (ha : ∀ x y, χ (G.mul x y) = χ x + χ y) :
    ∃ (H : E396Nil {a : ι // a ≠ i}) (π : H.Space → G.Space) (D : ℕ),
      Continuous π ∧ 0 < D ∧ (∀ a, H.w a = G.w a.val) ∧
      ∀ (g : ℝ → ι → ℝ) (p : ℕ), G.Seq g → G.Period g p → (∀ t, χ (g t) = 0) →
      ∃ h : ℝ → {a : ι // a ≠ i} → ℝ, H.Seq h ∧ H.Period h p ∧ (g 0 = 0 → h 0 = 0) ∧
        ∀ n : ℤ, π (H.proj (h n)) = G.proj (g ((D:ℤ)*n:ℤ)) := by
  obtain ⟨K,C,hw,hadd,hker⟩ := G.kernel_slot hp h0 hc hs ha
  obtain ⟨D,hD,hl⟩ := C.lift_period
  refine ⟨K.zeroSlot i hadd,C.down ∘ K.slot_zero_map i hadd,D,
    C.down_cont.comp (K.slot_zero_map_continuous i hadd),hD,
    fun a => congrFun hw a.val,?_⟩
  intro g p hg hper hzero
  have hf : E396WMap false G.w K.w C.F.symm := by rw [hw]; exact C.inv_poly.real
  have ht : G.Seq (fun t => g (D*t)) := by simpa using hg.reparam D 0
  obtain ⟨h,hh,hhp,hh0,he⟩ := K.slot_zero_lift i hadd (ht.map hf) (hl g hg p hper)
    (fun t => hker _ (hzero _))
  refine ⟨h,hh,hhp,?_,?_⟩
  · intro hg0
    exact hh0 (by simp [hg0,C.symm_zero])
  · intro n
    rw [comp_apply,he,C.down_proj,C.F.apply_symm_apply,Int.cast_mul,Int.cast_natCast]

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.weight_one_additive (hp : E396RPoly G.w 1 χ) (h0 : χ 0 = 0)
    (x y : ι → ℝ) : χ (G.mul x y) = χ x + χ y := by
  have he : χ (G.mul x y) = χ (x+y) := by
    refine hp.agree _ _ fun j hj => G.triangular x y j (fun l hl => ?_)
    have := G.pos l
    omega
  rw [he,hp.top_add G.pos x y (fun l hl => by have := G.pos l; omega),h0,sub_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.kernel_cover (hi : G.w i = 1)
    (hp : E396RPoly G.w (G.w i) χ) (h0 : χ 0 = 0)
    (hc : c ≠ 0) (hs : ∀ x t, χ (x + Pi.single i t) = χ x + (c:ℝ)*t) :
    ∃ (H : E396Nil {a : ι // a ≠ i}) (π : H.Space → G.Space) (D : ℕ),
      Continuous π ∧ 0 < D ∧ (∀ a, H.w a = G.w a.val) ∧
      ∀ (g : ℝ → ι → ℝ) (p : ℕ), G.Seq g → G.Period g p → (∀ t, χ (g t) = 0) →
      ∃ h : ℝ → {a : ι // a ≠ i} → ℝ, H.Seq h ∧ H.Period h p ∧ (g 0 = 0 → h 0 = 0) ∧
        ∀ n : ℤ, π (H.proj (h n)) = G.proj (g ((D:ℤ)*n:ℤ)) :=
  G.kernel_cover_additive hp h0 hc hs (G.weight_one_additive (hi ▸ hp) h0)

end
end

                
section
open Finset Filter Polynomial
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : E396Nil ι}
    {χ : (ι → ℝ) → ℝ} {r p m k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.subset_weight_drop (G : E396Nil ι) (i : ι) :
    (∑ a : {j : ι // j ≠ i}, G.w a.val) < ∑ j, G.w j := by
  have he : ∑ a : {j : ι // j ≠ i}, G.w a.val = ∑ j ∈ univ.erase i, G.w j := by
    exact (sum_subtype (univ.erase i) (fun j => by simp) G.w).symm
  rw [he]
  have h := sum_erase_add _ G.w (mem_univ i)
  have := G.pos i
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.descend (hw : ∀ i, G.w i < k) (hχ : G.WTest r χ) :
    ∃ (κ : Type) (_ : Fintype κ) (H : E396Nil κ) (π : H.Space → G.Space) (D : ℕ),
      Continuous π ∧ 0 < D ∧ (∀ i, H.w i < k) ∧ (∑ i, H.w i) < (∑ i, G.w i) ∧
      ∀ (g : ℝ → ι → ℝ) (p : ℕ), G.Seq g → G.Period g p → g 0 = 0 →
        ∀ Q : Polynomial ℝ, Q.natDegree ≤ r-1 → (∀ t, Q.eval t = χ (g t)) →
          G.Factors H π D g p := by
  by_cases hr : 1 < r
  · exact ⟨ι,inferInstance,hχ.descend_pos hw hr⟩
  have hr' : r=1 := by have := hχ.pos; omega
  subst r
  obtain ⟨i,hi,c,hc,hs⟩ := hχ.slope
  obtain ⟨H,π,D,hπ,hD,hW,hg⟩ :=
    G.kernel_cover hi (by rw [hi]; exact hχ.poly) hχ.zero hc hs

  refine ⟨_,inferInstance,H,π,D,hπ,hD,fun i => (hW i).trans_lt (hw _),?_,?_⟩
  · simp only [hW]
    exact G.subset_weight_drop i
  intro g p h hp h₀ Q hQ he
  have hv (t) : χ (g t) = 0 := by
    rw [← he]
    have hc : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQ
    have hh := he 0
    rw [h₀,hχ.zero] at hh
    rw [hc,eval_C] at hh
    rwa [hc,eval_C]
  obtain ⟨u,hu,hu',hz,he'⟩ := hg g p h hp hv
  exact ⟨u,hu,hu',hz h₀,he'⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.factor (hw : ∀ i, G.w i < k) (hχ : G.WTest r χ) (hm : 0 < m) :
    ∃ (κ : Type) (_ : Fintype κ) (H : E396Nil κ) (π : H.Space → G.Space) (D : ℕ),
      Continuous π ∧ (∀ i, H.w i < k) ∧ (∑ i, H.w i) < (∑ i, G.w i) ∧
        ∀ (g : ℝ → ι → ℝ) (p : ℕ), Nat.Prime p → D < p → G.Seq g →
        G.Period g p → g 0 = 0 → ∀ P : Polynomial ℝ, (∀ t, P.eval t = χ (g t)) →
        ∀ a : ℤ, (m:ℝ)*P.coeff r = a → G.Factors H π 1 g p := by
  obtain ⟨κ,hκ,H,π,D,hπ,hD,hW,hS,hf⟩ := hχ.descend hw
  obtain ⟨d,hd,hred⟩ := hχ.reduce hm
  refine ⟨κ,hκ,H,π,d*D,hπ,hW,hS,?_⟩
  intro g p hp hlarge hg hper hg0 P hP a ha
  have hc : Nat.Coprime (d*D) p := by
    refine Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h => ?_)
    exact hlarge.not_ge (Nat.le_of_dvd (by positivity) h)
  obtain ⟨v,hv,hv0,hvper,he,Q,hQ,hq⟩ := hred g hg hg0 p hper P hP a ha
  obtain ⟨l,hl,hlp,hl0,hlv⟩ := hf v p hv hvper hv0 Q hQ hq
  apply E396Nil.Factors.restore _ hper hc
  refine ⟨l,hl,hlp,hl0,?_⟩
  intro n
  rw [hlv,he,Nat.cast_mul,mul_assoc]
end
end

            
section
open Function Topology

section

variable {ι : Type} (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rel_mul_left (x : ι → ℝ) {y z : ι → ℝ} (h : G.rel y z) :
    G.rel (G.mul x y) (G.mul x z) := by
  obtain ⟨a,ha,rfl⟩ := (G.rel_iff y z).mp h
  exact (G.rel_iff _ _).mpr ⟨a,ha,G.assoc _ _ _⟩

                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.act (x : ι → ℝ) : G.Space → G.Space :=
  Quotient.lift (fun y => G.proj (G.mul x y)) (fun _ _ h =>
    (G.proj_eq _ _).mpr (G.rel_mul_left x h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.act_proj (x y : ι → ℝ) : G.act x (G.proj y) = G.proj (G.mul x y) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.act_zero (q : G.Space) : G.act 0 q = q := by
  obtain ⟨x,rfl⟩ := G.proj_surjective q
  rw [G.act_proj,G.zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.act_mul (x y : ι → ℝ) (q : G.Space) :
    G.act (G.mul x y) q = G.act x (G.act y q) := by
  obtain ⟨z,rfl⟩ := G.proj_surjective q
  rw [G.act_proj,G.act_proj,G.act_proj,G.assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_act :
    Continuous (fun p : (ι → ℝ) × G.Space => G.act p.1 p.2) := by
  have he := (IsOpenQuotientMap.id (X := ι → ℝ)).prodMap G.openQuotient_proj
  exact he.continuous_comp_iff.mp (G.continuous_proj.comp G.continuous_mul)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_act_left (x : ι → ℝ) : Continuous (G.act x) :=
  G.continuous_act.comp (continuous_const.prodMk continuous_id)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_act_right (q : G.Space) :
    Continuous (fun x => G.act x q) :=
  G.continuous_act.comp (continuous_id.prodMk continuous_const)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.translate (x : ι → ℝ) : G.Space ≃ₜ G.Space where
  toFun := G.act x
  invFun := G.act (G.inv x)
  left_inv q := by rw [← G.act_mul,G.inv_mul,G.act_zero]
  right_inv q := by rw [← G.act_mul,G.mul_inv,G.act_zero]
  continuous_toFun := G.continuous_act_left _
  continuous_invFun := G.continuous_act_left _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.act_transitive (q q' : G.Space) : ∃ x, G.act x q = q' := by
  obtain ⟨x,rfl⟩ := G.proj_surjective q
  obtain ⟨y,rfl⟩ := G.proj_surjective q'
  exact ⟨G.mul y (G.inv x),by rw [G.act_proj,G.assoc,G.inv_mul,G.mul_zero]⟩

end
end

                
section
open Filter Finset Polynomial Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {k : ℕ} (w : E396Window) {P : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.smaller (hp : ∀ X, (P X).Prime) (ht : Tendsto P w.base atTop)
    (hw : ∀ i, G.w i < k) {g : ℕ → ℝ → ι → ℝ} (hg : ∀ X, G.Seq (g X))
    (hper : ∀ X, G.Period (g X) (P X)) (hz : ∀ X, g X 0 = 0)
    (hn : ¬ G.Balanced w g) :
    ∃ (κ : Type) (_ : Fintype κ) (H : E396Nil κ) (π : H.Space → G.Space)
      (h : ℕ → ℝ → κ → ℝ), Continuous π ∧ (∀ i, H.w i < k) ∧ (∑ i, H.w i) < (∑ i, G.w i) ∧
        (∀ X, H.Seq (h X)) ∧ (∀ X, H.Period (h X) (P X)) ∧ (∀ X, h X 0 = 0) ∧
        ∀ᶠ X in w.base, ∀ n : ℤ, π (H.proj (h X n)) = G.proj (g X n) := by
  classical
  unfold Balanced at hn
  simp only [not_forall] at hn
  obtain ⟨r,χ,h⟩ := hn
  obtain ⟨hχ,m,hm,hf⟩ := h
  obtain ⟨κ,hκ,H,π,D,hπ,hw',hs,hfactor⟩ := hχ.factor hw hm
  have he : ∀ᶠ X in w.base, G.Factors H π 1 (g X) (P X) := by
    filter_upwards [ht.eventually (eventually_gt_atTop D),Ultrafilter.eventually_not.mpr hf]
      with X hX he
    push Not at he
    obtain ⟨Q,hQ,a,ha⟩ := he
    exact hfactor _ _ (hp X) hX (hg X) (hper X) (hz X) Q hQ _ ha


  have he' (X) : ∃ h : ℝ → κ → ℝ, H.Seq h ∧ H.Period h (P X) ∧ h 0 = 0 ∧
      (G.Factors H π 1 (g X) (P X) → ∀ n : ℤ, π (H.proj (h n)) = G.proj (g X n)) := by
    by_cases h : G.Factors H π 1 (g X) (P X)
    · obtain ⟨h,hh,hhp,hz',he'⟩ := h
      exact ⟨h,hh,hhp,hz',fun _ n => by simpa using he' n⟩
    exact ⟨fun _ => 0,H.seq_const _,fun _ => rfl,rfl,fun hh => (h hh).elim⟩
  choose h h₁ h₂ h₃ h₄ using he'
  exact ⟨κ,hκ,H,π,h,hπ,hw',hs,h₁,h₂,h₃,he.mono h₄⟩


                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.based_balanced (hp : ∀ X, (P X).Prime) (ht : Tendsto P w.base atTop)
    (hw : ∀ i, G.w i < k) {g : ℕ → ℝ → ι → ℝ} (hg : ∀ X, G.Seq (g X))
    (hper : ∀ X, G.Period (g X) (P X)) (hz : ∀ X, g X 0 = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (H : E396Nil κ) (π : H.Space → G.Space)
      (h : ℕ → ℝ → κ → ℝ), Continuous π ∧ (∀ i, H.w i < k) ∧ H.Balanced w h ∧
        (∀ X, H.Seq (h X)) ∧ (∀ X, H.Period (h X) (P X)) ∧ (∀ X, h X 0 = 0) ∧
        ∀ᶠ X in w.base, ∀ n : ℤ, π (H.proj (h X n)) = G.proj (g X n) := by
  classical
  generalize he : (∑ i, G.w i) = d
  induction d using Nat.strong_induction_on generalizing ι with
  | ind d ih =>
    by_cases h : G.Balanced w g
    · exact ⟨ι,inferInstance,inferInstance,G,id,g,continuous_id,hw,h,hg,hper,hz,Eventually.of_forall fun _ _ => rfl⟩
    obtain ⟨κ,hκ,H,π,v,hπ,hW,hs,hv,hp',hz',he'⟩ := E396Nil.smaller w hp ht hw hg hper hz h
    obtain ⟨μ,hμ,hδ,U,ρ,y,hρ,hW',hb,hy,hy',hy0,hu⟩ :=
      ih (∑ i, H.w i) (hs.trans_eq he) hW hv hp' hz' rfl
    refine ⟨μ,hμ,hδ,U,π ∘ ρ,y,hπ.comp hρ,hW',hb,hy,hy',hy0,?_⟩
    filter_upwards [he',hu] with X he' hu n
    rw [Function.comp_apply,hu,he']
end
end

                  
section
open Finset

variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396WCube (w : ι → ℕ) (c : Finset (Fin k) → ι → ℝ) : Prop :=
  ∃ h : Finset (Fin k) → ι → ℝ, (∀ U i, w i < U.card → h U i = 0) ∧
    ∀ S, c S = ∑ U ∈ S.powerset, h U

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396WGlue (a : Fin k) (c d e : Finset (Fin k) → ι → ℝ) : Prop :=
  ∀ S : Finset (Fin k), a ∉ S →
    c S = e S ∧ c (insert a S) = d S ∧ d (insert a S) = e (insert a S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396WCocycle (w : ι → ℕ) (D : (Finset (Fin k) → ι → ℝ) → ℝ) : Prop where
  continuous : ContinuousOn D {c | E396WCube w c}
  symm : ∀ c, E396WCube w c → ∀ σ : Equiv.Perm (Fin k),
    D (fun S => c (S.map σ.toEmbedding)) = D c
  glue : ∀ a c d e, E396WCube w c → E396WCube w d → E396WCube w e →
    E396WGlue a c d e → D e = D c + D d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wdelta (φ : (ι → ℝ) → ℝ) (c : Finset (Fin k) → ι → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℝ)^(k - S.card) * φ (c S)

variable {w : ι → ℕ} {D E : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.sub (h : E396WCocycle w D) (h' : E396WCocycle w E) :
    E396WCocycle w (fun c => D c - E c) where
  continuous := h.continuous.sub h'.continuous
  symm := fun c hc σ => by rw [h.symm c hc σ,h'.symm c hc σ]
  glue := fun a c d e hc hd he hh => by
    rw [h.glue a c d e hc hd he hh,h'.glue a c d e hc hd he hh]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.missing (h : E396WCocycle w D) {c : Finset (Fin k) → ι → ℝ}
    (hc : E396WCube w c) (a : Fin k)
    (ha : ∀ S, a ∉ S → c (insert a S) = c S) : D c = 0 := by
  have he := h.glue a c c c hc hc hc (fun S hs => ⟨rfl,ha S hs,rfl⟩)
  linarith
end

                   
section
open Finset
variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_split (φ : (ι → ℝ) → ℝ) (c : Finset (Fin k) → ι → ℝ) (a : Fin k) :
    e396_wdelta φ c =
      ∑ S ∈ (univ.erase a).powerset, (-1:ℝ)^(k - (S.card+1)) *
        (φ (c (insert a S)) - φ (c S)) := by
  rw [e396_wdelta]
  conv_lhs => rw [←insert_erase (mem_univ a),sum_powerset_insert (notMem_erase a univ),
    ← sum_add_distrib]
  refine sum_congr rfl fun S hs => ?_
  have h : a ∉ S := fun ha => notMem_erase a univ ((mem_powerset.mp hs) ha)
  have hc : S.card + 1 ≤ k := by
    simpa only [card_insert_of_notMem h,card_univ,Fintype.card_fin] using
      card_le_card (subset_univ (insert a S))
  rw [card_insert_of_notMem h,show k-S.card = k-(S.card+1)+1 by omega,pow_succ]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_cocycle (w : ι → ℕ) {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) :
    E396WCocycle (k:=k) w (e396_wdelta φ) where
  continuous := by
    apply Continuous.continuousOn
    unfold e396_wdelta
    exact continuous_finsetSum _ (fun S _ => continuous_const.mul (hφ.comp (continuous_apply S)))
  symm := by
    intro c _ σ
    unfold e396_wdelta
    refine sum_bij (fun S _ => S.map σ.toEmbedding) (fun S _ => mem_powerset.mpr (subset_univ _))
      ?_ ?_ ?_
    · exact fun _ _ _ _ hh => map_injective _ hh
    · intro S _
      refine ⟨S.map σ.symm.toEmbedding, mem_powerset.mpr (subset_univ _),?_⟩
      ext i
      simp
    · intro S _
      rw [card_map]
  glue := by
    intro a c d e _ _ _ h
    rw [e396_wdelta_split φ e a,e396_wdelta_split φ c a,e396_wdelta_split φ d a,
      ←sum_add_distrib]
    refine sum_congr rfl fun S hs => ?_
    obtain ⟨h₁,h₂,h₃⟩ := h S (fun ha => notMem_erase _ _ (mem_powerset.mp hs ha))
    rw [h₁,h₂,h₃]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdelta_add (φ ψ : (ι → ℝ) → ℝ) (c : Finset (Fin k) → ι → ℝ) :
    e396_wdelta (fun x => φ x + ψ x) c = e396_wdelta φ c + e396_wdelta ψ c := by
  simp only [e396_wdelta,mul_add,sum_add_distrib]
end

                  
section
open Finset
variable {ι J : Type} {k : ℕ} {w : ι → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wterm (I : Finset (Fin k)) (h : ι → ℝ) (S : Finset (Fin k)) : ι → ℝ :=
  if I ⊆ S then h else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wdir (w : ι → ℕ) (I : Finset (Fin k)) (h : ι → ℝ) : Prop :=
  ∀ i, w i < I.card → h i = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.term {I : Finset (Fin k)} {h : ι → ℝ}
    (hh : e396_wdir w I h) : E396WCube w (e396_wterm I h) := by
  refine ⟨fun U => if I = U then h else 0,?_,?_⟩
  · intro U i hi
    dsimp only
    split
    · rename_i he; subst U
      exact hh i hi
    rfl
  intro S
  simp [e396_wterm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.const (x : ι → ℝ) : E396WCube (k:=k) w (fun _ => x) := by
  have he : e396_wterm (∅ : Finset (Fin k)) x = (fun _ => x) := by ext; simp [e396_wterm]
  rw [←he]
  exact E396WCube.term
    (w := w) (I := (∅ : Finset (Fin k))) (h := x) (by intro i hi; simp at hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.add {f g : Finset (Fin k) → ι → ℝ}
    (hf : E396WCube w f) (hg : E396WCube w g) :
    E396WCube w (fun S => f S + g S) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨fun I => u I + v I,fun I i hi => by simp [hu I i hi,hv I i hi],
    fun S => by simp only [hu',hv',sum_add_distrib]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.sum (T : Finset J) (f : J → Finset (Fin k) → ι → ℝ)
    (hf : ∀ j ∈ T, E396WCube w (f j)) :
    E396WCube w (fun S => ∑ j ∈ T, f j S) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using (E396WCube.const (w:=w) (k:=k) 0)
  | @insert j T hj ih =>
    simp_rw [sum_insert hj]
    exact (hf j (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wterm_empty (x : ι → ℝ) (S : Finset (Fin k)) :
    e396_wterm ∅ x S = x := ite_eq_left (empty_subset _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wterm_avoid (I : Finset (Fin k)) (x : ι → ℝ)
    {a : Fin k} (ha : a ∉ I) (S : Finset (Fin k)) :
    e396_wterm I x (insert a S) = e396_wterm I x S := by
  have he : I ⊆ insert a S ↔ I ⊆ S := by
    refine ⟨fun h i hi => ?_,fun h => h.trans (subset_insert _ _)⟩
    exact (mem_insert.mp (h hi)).resolve_left fun h => ha (h ▸ hi)
  simp only [e396_wterm,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wterm_zero {I : Finset (Fin k)} (x : ι → ℝ) {a : Fin k} (ha : a ∈ I)
    {S : Finset (Fin k)} (hs : a ∉ S) : e396_wterm I x S = 0 :=
  ite_eq_right (fun h => hs (h ha))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wterm_erase (I : Finset (Fin k)) (x : ι → ℝ)
    (a : Fin k) (S : Finset (Fin k)) :
    e396_wterm (I.erase a) x S = e396_wterm I x (insert a S) := by
  have he : I.erase a ⊆ S ↔ I ⊆ insert a S := by
    constructor
    · intro h i hi
      by_cases hei : i = a
      · exact mem_insert.mpr (.inl hei)
      exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨hei,hi⟩)))
    exact fun h i hi => (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  simp only [e396_wterm,he]
end

              
section
open Function Topology Finset

section

variable {ι : Type} (G : E396Nil ι)

                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.cubes (k : ℕ) : Set (Finset (Fin k) → G.Space) :=
  {y | ∃ c, E396WCube G.w c ∧ ∀ S, y S = G.proj (c S)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_const (k : ℕ) (x : G.Space) :
    (fun _ => x) ∈ G.cubes k := by
  obtain ⟨z,rfl⟩ := G.proj_surjective x
  exact ⟨_,E396WCube.const z,fun _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_nonempty (k : ℕ) : Nonempty (G.cubes k) :=
  ⟨⟨_,G.cubes_const k (G.proj 0)⟩⟩

variable {w : ι → ℕ} {k : ℕ} {c : Finset (Fin k) → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.delta_zero (hc : E396WCube w c) (i : ι) (hi : w i < k) :
    e396_wdelta (fun x => x i) c = 0 := by
  obtain ⟨h,hh,he⟩ := hc
  let T (U : Finset (Fin k)) := e396_wterm U (h U)
  have he' (S : Finset (Fin k)) : c S = ∑ U, T U S := by
    rw [he]
    have hu : S.powerset = univ.filter (fun U : Finset (Fin k) => U ⊆ S) := by
      ext U
      simp
    rw [hu,sum_filter]
    rfl
  have ht (U : Finset (Fin k)) : e396_wdelta (fun x => x i) (T U) = 0 := by
    by_cases hU : U = univ
    · have h₀ : h U i = 0 := hh U i (by simpa [hU] using hi)
      have hs (S : Finset (Fin k)) : T U S i = 0 := by
        unfold T e396_wterm
        split
        · exact h₀
        · rfl
      simp [e396_wdelta,hs]
    · have ha : ∃ a : Fin k, a ∉ U := by
        by_contra! h
        exact hU (eq_univ_of_forall h)
      obtain ⟨a,ha⟩ := ha
      rw [e396_wdelta_split _ _ a]
      simp only [T,e396_wterm_avoid _ _ ha, sub_self,mul_zero,sum_const_zero]
  have hs : e396_wdelta (fun x => x i) c =
      ∑ U, e396_wdelta (fun x => x i) (T U) := by
    unfold e396_wdelta
    simp only [he',Finset.sum_apply,mul_sum]
    exact sum_comm
  rw [hs]
  exact sum_eq_zero fun U _ => ht U

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.integral_missing (hc : E396WCube w c) (hw : ∀ i, w i < k)
    (R : Finset (Fin k)) (h : ∀ S, S ≠ R → e396_intPoint (c S)) :
    e396_intPoint (c R) := by
  intro i
  have he := hc.delta_zero i (hw i)
  let T := (univ : Finset (Fin k)).powerset
  have hr : R ∈ T := mem_powerset.mpr (subset_univ _)
  let a (S : Finset (Fin k)) := (-1:ℤ)^(k - S.card)
  have he' : (∑ S ∈ T, (a S:ℝ) * c S i) = 0 := by
    simpa [e396_wdelta,T,a] using he
  rw [← add_sum_erase T (fun S => (a S:ℝ) * c S i) hr] at he'
  choose! z hz using fun S (hs : S ∈ T.erase R) => h S (mem_erase.mp hs).1 i
  let b := ∑ S ∈ T.erase R, a S * z S
  have hb : (b:ℝ) = ∑ S ∈ T.erase R, (a S:ℝ) * c S i := by
    unfold b
    rw [Int.cast_sum]
    exact sum_congr rfl fun S hs => by rw [Int.cast_mul,hz S hs]
  have ha : (a R:ℝ)^2 = 1 := by
    simp only [a,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [←pow_mul, mul_comm (k - R.card) 2,pow_mul]
    norm_num
  refine ⟨-(a R * b),?_⟩
  rw [Int.cast_neg,Int.cast_mul,hb,show (∑ S ∈ T.erase R, (a S:ℝ) * c S i) =
    -((a R:ℝ) * c R i) by linarith only [he']]
  rw [mul_neg,neg_neg,← mul_assoc,← sq,ha,one_mul]

end
end

                   
section
open Function Topology Finset

section

variable {ι : Type} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_nil_series (h : Finset (Fin k) → ι → ℝ) (S : Finset (Fin k)) :=
  ∑ U ∈ S.powerset, h U

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_nil_series_apply (h : Finset (Fin k) → ι → ℝ) (S : Finset (Fin k)) (i : ι) :
    e396_nil_series h S i = ∑ U ∈ S.powerset, h U i := Finset.sum_apply _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_nil_series_int {h : Finset (Fin k) → ι → ℝ}
    (hh : ∀ U, e396_intPoint (h U)) (S : Finset (Fin k)) :
    e396_intPoint (e396_nil_series h S) := by
  intro i
  choose z hz using fun U => hh U i
  refine ⟨∑ U ∈ S.powerset, z U,?_⟩
  rw [Int.cast_sum,e396_nil_series_apply]
  exact sum_congr rfl fun U _ => hz U

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.cubeProduct (k : ℕ) : Prop :=
  ∀ c d : Finset (Fin k) → ι → ℝ, E396WCube G.w c → E396WCube G.w d →
    E396WCube G.w (fun S => G.mul (c S) (d S))

                                                                      
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reduce_cubes (hp : G.cubeProduct k)
    {v : Finset (Fin k) → G.Space} (hv : v ∈ G.cubes k) (t : ℕ) :
    ∃ h : Finset (Fin k) → ι → ℝ,
      (∀ U i, G.w i < U.card → h U i = 0) ∧
      (∀ S, G.proj (e396_nil_series h S) = v S) ∧
      (∀ U i, G.w i < t → 0 ≤ h U i ∧ h U i ≤ 1) := by
  induction t with
  | zero =>
    obtain ⟨c,⟨h,hh,he⟩,hc⟩ := hv
    exact ⟨h,hh,fun S => by rw [hc S,he S]; rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    obtain ⟨h,hh,he,hb⟩ := ih
    let r (U : Finset (Fin k)) (i : ι) := if G.w i = t then -((⌊h U i⌋:ℤ):ℝ) else 0
    have hr (U : Finset (Fin k)) : e396_intPoint (r U) := by
      intro i
      unfold r
      split
      · exact ⟨-⌊h U i⌋,by simp⟩
      · exact ⟨0,by simp⟩
    have h₀ (U : Finset (Fin k)) (i : ι) (hi : G.w i < U.card) : r U i = 0 := by
      simp [r,hh U i hi]
    have h₁ (S : Finset (Fin k)) (i : ι) (hi : G.w i < t) :
        e396_nil_series r S i = 0 := by
      simp [e396_nil_series_apply,r,hi.ne]
    obtain ⟨a,ha,ha'⟩ := hp (e396_nil_series h) (e396_nil_series r)
      ⟨h,hh,fun _ => rfl⟩ ⟨r,h₀,fun _ => rfl⟩
    let b (U : Finset (Fin k)) (i : ι) := if G.w i ≤ t then h U i + r U i else a U i
    refine ⟨b,?_,?_,?_⟩
    · intro U i hi
      simp only [b,hh U i hi,h₀ U i hi,ha U i hi,add_zero,ite_self]
    · intro S
      have hm : e396_nil_series b S = G.mul (e396_nil_series h S) (e396_nil_series r S) := by
        ext i
        by_cases hi : G.w i ≤ t
        · rw [G.triangular _ _ i (fun j hj => h₁ S j (hj.trans_le hi))]
          simp only [e396_nil_series_apply,b,ite_eq_left hi,sum_add_distrib]
        · dsimp only at ha'
          rw [ha' S]
          simp only [e396_nil_series_apply,b,ite_eq_right hi,Finset.sum_apply]
      rw [hm,G.proj_mul_int _ (e396_nil_series_int hr _),he S]
    · intro U i hi
      have hle := Nat.le_of_lt_succ hi
      simp only [b,ite_eq_left hle,r]
      rcases hle.eq_or_lt with he|hl
      · rw [ite_eq_left he]
        constructor <;> linarith [Int.floor_le (h U i),Int.lt_floor_add_one (h U i)]
      · rw [ite_eq_right hl.ne,add_zero]
        exact hb U i hl

end
end

                    
section
open Finset Function Topology

section

variable {ι : Type} {k : ℕ} (G : E396Nil ι)

                                                                       
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.cubeMap (k : ℕ) (h : Finset (Fin k) → ι → ℝ)
    (S : Finset (Fin k)) : G.Space :=
  G.proj (e396_nil_series (fun U i => if G.w i < U.card then 0 else h U i) S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubeMap_mem (h : Finset (Fin k) → ι → ℝ) :
    G.cubeMap k h ∈ G.cubes k :=
  ⟨_,⟨fun U i => if G.w i < U.card then 0 else h U i,
    fun _ _ h => ite_eq_left h,fun _ => rfl⟩,fun _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_cubeMap (k : ℕ) : Continuous (G.cubeMap k) := by
  apply continuous_pi
  intro S
  refine G.continuous_proj.comp ?_
  apply continuous_pi
  intro i
  simp only [e396_nil_series_apply]
  refine continuous_finsetSum _ (fun U _ => ?_)
  by_cases h : G.w i < U.card
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact (continuous_apply i).comp (continuous_apply U)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_eq_image_of_product [Finite ι] (hp : G.cubeProduct k) :
    G.cubes k = G.cubeMap k '' Set.Icc (0 : Finset (Fin k) → ι → ℝ) 1 := by
  let := Fintype.ofFinite ι
  ext v
  constructor
  · intro hv
    obtain ⟨h,hh,he,hb⟩ := G.reduce_cubes hp hv (univ.sup G.w + 1)
    have h₀ (U : Finset (Fin k)) (i : ι) := hb U i
      (Nat.lt_succ_of_le (le_sup (mem_univ i)))
    refine ⟨h,⟨fun U i => (h₀ U i).1,fun U i => (h₀ U i).2⟩,?_⟩
    have hu : (fun (U : Finset (Fin k)) i => if G.w i < U.card then 0 else h U i) = h := by
      ext U i
      split
      · exact (hh U i ‹_›).symm
      · rfl
    ext S
    unfold E396Nil.cubeMap
    rw [hu,he]
  · rintro ⟨h,_,rfl⟩
    exact G.cubeMap_mem _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.compact_cubes_of_product [Finite ι] (hp : G.cubeProduct k) :
    IsCompact (G.cubes k) := by
  rw [G.cubes_eq_image_of_product hp]
  exact isCompact_Icc.image (G.continuous_cubeMap _)

end
end

                    
section
open Function Topology Finset

section

variable {ι : Type} (G : E396Nil ι) {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_unique_of_product (hp : G.cubeProduct k)
    (hi : ∀ c : Finset (Fin k) → ι → ℝ, E396WCube G.w c →
      E396WCube G.w (fun S => G.inv (c S)))
    (hw : ∀ i, G.w i < k) {y z : Finset (Fin k) → G.Space}
    (hy : y ∈ G.cubes k) (hz : z ∈ G.cubes k) (R : Finset (Fin k))
    (h : ∀ S, S ≠ R → y S = z S) : y = z := by
  obtain ⟨c,hc,he⟩ := hy
  obtain ⟨d,hd,hf⟩ := hz
  have hh (S : Finset (Fin k)) : y S = z S ↔ e396_intPoint (G.mul (G.inv (c S)) (d S)) := by
    rw [he,hf,G.proj_eq_iff]
  have hg := hp _ _ (hi c hc) hd
  funext S
  by_cases hs : S = R
  · subst S
    exact (hh R).mpr (hg.integral_missing hw R (fun T ht => (hh T).mp (h T ht)))
  exact h S hs

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.corner (R : Finset (Fin k)) (y : G.cubes k) :
    {S : Finset (Fin k) // S ≠ R} → G.Space := fun S => y.val S.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_corner (R : Finset (Fin k)) : Continuous (G.corner R) :=
  continuous_pi fun S => (continuous_apply S.val).comp continuous_subtype_val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.corner_closed_of_unique [Finite ι] (hc : IsCompact (G.cubes k))
    (R : Finset (Fin k))
    (h : ∀ y z : G.cubes k, (∀ S, S ≠ R → y.val S = z.val S) → y = z) :
    IsClosedEmbedding (G.corner R) := by
  let : CompactSpace (G.cubes k) := isCompact_iff_compactSpace.mp hc
  have := G.instT2
  refine (G.continuous_corner R).isClosedEmbedding (fun y z he => h y z ?_)
  exact fun S hs => congrFun he ⟨S,hs⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.completeCorner (R : Finset (Fin k))
    (h : IsClosedEmbedding (G.corner R)) :
    C(Set.range (G.corner R), G.Space) :=
  ⟨fun x => (h.isEmbedding.toHomeomorph.symm x).val R,
    (continuous_apply R).comp (continuous_subtype_val.comp
      h.isEmbedding.toHomeomorph.symm.continuous)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.completeCorner_apply (R : Finset (Fin k))
    (h : IsClosedEmbedding (G.corner R)) (y : G.cubes k) :
    G.completeCorner R h ⟨G.corner R y, y, rfl⟩ = y.val R := by
  let e := h.isEmbedding.toHomeomorph
  change (e.symm (e y)).val R = y.val R
  rw [e.symm_apply_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.corner_extension_of_closed [Finite ι] (R : Finset (Fin k))
    (h : IsClosedEmbedding (G.corner R)) (f : C(G.Space, ℝ)) :
    ∃ g : C(({S : Finset (Fin k) // S ≠ R} → G.Space), ℝ),
      ∀ y ∈ G.cubes k, g (fun S => y S.val) = f (y R) := by
  let F : C(G.cubes k, ℝ) := ⟨fun y => f (y.val R),
    f.continuous.comp ((continuous_apply R).comp continuous_subtype_val)⟩
  have := G.instT2
  have := G.instCompact
  obtain ⟨g,hg⟩ := F.exists_extension' h
  exact ⟨g,fun y hy => congrFun hg ⟨y,hy⟩⟩

end
end

                 
section
open Finset

section

variable {ι κ : Type} {k : ℕ} {w v : ι → ℕ} {c d : Finset (Fin k) → ι → ℝ}

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_term_sum (h : Finset (Fin k) → ι → ℝ) (S : Finset (Fin k)) :
    (∑ U ∈ S.powerset, h U) = ∑ U, e396_wterm U (h U) S := by
  have he : S.powerset = univ.filter (fun U : Finset (Fin k) => U ⊆ S) := by ext; simp
  rw [he,sum_filter]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.mul_terms (hc : E396WCube w c) (hd : E396WCube v d) :
    E396WCube (fun i => w i + v i) (fun S => c S * d S) := by
  obtain ⟨h,hh,he⟩ := hc
  obtain ⟨g,hg,ge⟩ := hd
  have hterm (U V : Finset (Fin k)) :
      E396WCube (fun i => w i + v i)
        (fun S => e396_wterm U (h U) S * e396_wterm V (g V) S) := by
    have hu : e396_wdir (fun i => w i + v i) (U ∪ V) (h U * g V) := by
      intro i hi
      dsimp only at hi
      have hcard := card_union_le U V
      rw [Pi.mul_apply]
      by_cases hlt : w i < U.card
      · rw [hh U i hlt,zero_mul]
      · rw [hg V i (by omega),mul_zero]
    have hprod : (fun S => e396_wterm U (h U) S * e396_wterm V (g V) S) =
        e396_wterm (U ∪ V) (h U * g V) := by
      funext S
      simp only [e396_wterm,union_subset_iff]
      split_ifs <;> simp_all
    rw [hprod]
    exact .term hu
  simp only [he,ge,e396_cube_term_sum,sum_mul,mul_sum]
  exact E396WCube.sum _ _ (fun U _ => E396WCube.sum _ _ (fun V _ => hterm V U))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.single_coord (hc : E396WCube w c) (i : ι) :
    E396WCube (fun _ : Unit => w i) (fun S _ => c S i) := by
  obtain ⟨h,hh,he⟩ := hc
  refine ⟨fun U _ => h U i,fun U _ hl => hh U i hl,?_⟩
  intro S
  funext _
  simp only [he,Finset.sum_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.of_coord
    (hc : ∀ i, E396WCube (fun _ : Unit => w i) (fun S _ => c S i)) :
    E396WCube w c := by
  unfold E396WCube at hc
  choose h hh he using hc
  refine ⟨fun U i => h i U (),fun U i hl => hh i U () hl,?_⟩
  intro S
  funext i
  have hm := congrFun (he i S) ()
  simpa only [Finset.sum_apply] using hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.evalCube {rat : Bool} {D : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : E396WPoly rat w D f) (hc : E396WCube w c) :
    E396WCube (fun _ : Unit => D) (fun S _ => f (c S)) := by
  induction hf with
  | const a _ => exact .const (fun _ => a)
  | var i => exact hc.single_coord i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul_terms h₂
  | mono _ h h₁ =>
    obtain ⟨g,hg,he⟩ := h₁
    exact ⟨g,fun U i hi => hg U i (h.trans_lt hi),he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.weightedCube {rat : Bool} {v' : κ → ℕ} {f : (ι → ℝ) → κ → ℝ}
    (hf : E396WMap rat w v' f) (hc : E396WCube w c) :
    E396WCube v' (fun S => f (c S)) :=
  E396WCube.of_coord fun i => (hf i).evalCube hc

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubeProduct_of_poly (k : ℕ) : G.cubeProduct k := by
  intro a b ha hb
  have hsum : E396WCube (Sum.elim G.w G.w) (fun S => Sum.elim (a S) (b S)) := by
    apply E396WCube.of_coord
    rintro (i|i)
    · exact ha.single_coord i
    · exact hb.single_coord i
  exact G.mul_poly.weightedCube hsum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cube_inv (hc : E396WCube G.w c) :
    E396WCube G.w (fun S => G.inv (c S)) := G.inv_poly.weightedCube hc

end
end

               
section
open Finset Topology Function

section

variable {ι : Type} (G : E396Nil ι) {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_eq_image [Finite ι] (k : ℕ) :
    G.cubes k = G.cubeMap k '' Set.Icc (0 : Finset (Fin k) → ι → ℝ) 1 :=
  G.cubes_eq_image_of_product (G.cubeProduct_of_poly k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.compact_cubes [Finite ι] (k : ℕ) : IsCompact (G.cubes k) :=
  G.compact_cubes_of_product (G.cubeProduct_of_poly k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_compact [Finite ι] (k : ℕ) : CompactSpace (G.cubes k) :=
  isCompact_iff_compactSpace.mp (G.compact_cubes k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_closed [Finite ι] (k : ℕ) : IsClosed (G.cubes k) :=
  have := G.instT2
  (G.compact_cubes k).isClosed

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.cubes_unique (hw : ∀ i, G.w i < k) {y z : Finset (Fin k) → G.Space}
    (hy : y ∈ G.cubes k) (hz : z ∈ G.cubes k) (R : Finset (Fin k))
    (h : ∀ S, S ≠ R → y S = z S) : y = z :=
  G.cubes_unique_of_product (G.cubeProduct_of_poly k)
    (fun _ hc => G.cube_inv hc) hw hy hz R h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.corner_closed [Finite ι] (hw : ∀ i, G.w i < k) (R : Finset (Fin k)) :
    IsClosedEmbedding (G.corner R) :=
  G.corner_closed_of_unique (G.compact_cubes k) R
    (fun y z e => Subtype.ext (G.cubes_unique hw y.property z.property R e))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.corner_extension [Finite ι] (hw : ∀ i, G.w i < k) (R : Finset (Fin k))
    (f : C(G.Space, ℝ)) :
    ∃ g : C(({S : Finset (Fin k) // S ≠ R} → G.Space), ℝ),
      ∀ y ∈ G.cubes k, g (fun S => y S.val) = f (y R) :=
  G.corner_extension_of_closed R (G.corner_closed hw R) f

end
end

                   
section
open Finset
variable {ι J : Type} {k : ℕ} {w : ι → ℕ} {D : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wsum (T : Finset J) (I : J → Finset (Fin k)) (h : J → ι → ℝ)
    (S : Finset (Fin k)) : ι → ℝ :=
  ∑ j ∈ T, e396_wterm (I j) (h j) S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.wsum {T : Finset J} {I : J → Finset (Fin k)} {h : J → ι → ℝ}
    (hw : ∀ j ∈ T, e396_wdir w (I j) (h j)) : E396WCube w (e396_wsum T I h) :=
  E396WCube.sum _ _ (fun j hj => E396WCube.term (hw j hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdir.mono {U I : Finset (Fin k)} {x : ι → ℝ}
    (h : e396_wdir w I x) (hU : U ⊆ I) : e396_wdir w U x :=
  fun i hi => h i (hi.trans_le (card_le_card hU))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wcut [DecidableEq J] (I : J → Finset (Fin k)) (a : Fin k) (p : J) (j : J) :=
  if j = p then I j else (I j).erase a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcut_sub [DecidableEq J] (I : J → Finset (Fin k)) (a : Fin k) (p j : J) :
    e396_wcut I a p j ⊆ I j := by
  unfold e396_wcut
  split
  · exact Subset.rfl
  exact erase_subset _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.split [DecidableEq J] (hD : E396WCocycle w D)
    {T : Finset J} {I : J → Finset (Fin k)} {h : J → ι → ℝ}
    (hw : ∀ j ∈ T, e396_wdir w (I j) (h j)) {p : J} (hp : p ∈ T) {a : Fin k} (ha : a ∈ I p) :
    D (e396_wsum T I h) = D (e396_wsum (T.erase p) I h) +
      D (e396_wsum T (e396_wcut I a p) h) := by
  refine hD.glue a _ _ _ (E396WCube.wsum (fun j hj => hw j (mem_erase.mp hj).2))
    (E396WCube.wsum (fun j hj => (hw j hj).mono (e396_wcut_sub I a p j))) (E396WCube.wsum hw) ?_
  intro S hs
  unfold e396_wsum
  constructor
  · rw [←add_sum_erase T (fun j => e396_wterm (I j) (h j) S) hp,
      e396_wterm_zero _ ha hs,zero_add]
  constructor
  · rw [←add_sum_erase T (fun j => e396_wterm (e396_wcut I a p j) (h j) S) hp,
      show e396_wcut I a p p = I p by simp [e396_wcut],e396_wterm_zero _ ha hs,zero_add]
    refine sum_congr rfl fun j hj => ?_
    rw [e396_wcut,ite_eq_right (mem_erase.mp hj).1,e396_wterm_erase]
  refine sum_congr rfl fun j _ => ?_
  unfold e396_wcut
  split
  · rfl
  rw [e396_wterm_erase,insert_idem]
end

                    
section
open Finset
variable {ι J : Type} [DecidableEq ι] {k : ℕ} {w : ι → ℕ}
    {D : (Finset (Fin k) → ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wunit (p : J → ι) (h : J → ℝ) (j : J) : ι → ℝ := Pi.single (p j) (h j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdir_unit {I : Finset (Fin k)} {i : ι} (h : ℝ)
    (hi : I.card ≤ w i) : e396_wdir w I (Pi.single i h) := by
  intro j hj
  have he : j ≠ i := by rintro rfl; omega
  exact Pi.single_eq_of_ne he _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wpartition (T : Finset J) (I : J → Finset (Fin k)) : Prop :=
  ∀ a : Fin k, ∃! j, j ∈ T ∧ a ∈ I j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCocycle.reduce_atomic (hD : E396WCocycle w D)
    (p : J → ι) (h : J → ℝ)
    (hpure : ∀ T : Finset J, ∀ I : J → Finset (Fin k), e396_wpartition T I →
      (∀ j ∈ T, (I j).card ≤ w (p j)) → D (e396_wsum T I (e396_wunit p h)) = 0)
    (T : Finset J) (I : J → Finset (Fin k)) (hw : ∀ j ∈ T, (I j).card ≤ w (p j)) :
    D (e396_wsum T I (e396_wunit p h)) = 0 := by
  classical
  induction he : (∑ j ∈ T, (I j).card) using Nat.strong_induction_on generalizing T I with
  | ind n ih =>
    have hv : ∀ j ∈ T, e396_wdir w (I j) (e396_wunit p h j) :=
      fun j hj => e396_wdir_unit (h j) (hw j hj)
    by_cases hpart : e396_wpartition T I
    · exact hpure T I hpart hw
    unfold e396_wpartition at hpart
    obtain ⟨a,ha⟩ := not_forall.mp hpart
    by_cases hex : ∃ j ∈ T, a ∈ I j
    swap
    · refine hD.missing (E396WCube.wsum hv) a ?_
      intro S _
      exact sum_congr rfl fun j hj => e396_wterm_avoid _ _ (fun h => hex ⟨j,hj,h⟩) S
    obtain ⟨j,hj,haj⟩ := hex
    have hex' : ∃ l ∈ T, a ∈ I l ∧ l ≠ j := by
      by_contra! hne
      exact ha ⟨j,⟨hj,haj⟩,fun l hl => hne l hl.1 hl.2⟩
    obtain ⟨l,hl,hal,hne⟩ := hex'
    rw [hD.split hv hj haj]
    have hlt : (∑ i ∈ T.erase j, (I i).card) < n := by
      rw [←he,←add_sum_erase T (fun i => (I i).card) hj]
      exact Nat.lt_add_of_pos_left (card_pos.mpr ⟨a,haj⟩)
    have hlt' : (∑ i ∈ T, (e396_wcut I a j i).card) < n := by
      rw [←he]
      refine sum_lt_sum (fun i _ => card_le_card (e396_wcut_sub _ _ _ _)) ⟨l,hl,?_⟩
      rw [e396_wcut,ite_eq_right hne]
      exact card_erase_lt_of_mem hal
    rw [ih _ hlt _ _ (fun i hi => hw i (mem_erase.mp hi).2) rfl,
      ih _ hlt' _ _ (fun i hi => (card_le_card (e396_wcut_sub _ _ _ _)).trans (hw i hi)) rfl,
      zero_add]
end
