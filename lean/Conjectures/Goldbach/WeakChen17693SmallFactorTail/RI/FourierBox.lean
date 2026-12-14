import Mathlib

/-!
The finite Fourier interval expansion is adapted from the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc`. This version depends only on Mathlib.
-/

namespace Dyadic2k.RI

open Finset

private noncomputable def Ex (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  simp [Ex, Complex.norm_exp, Complex.mul_re]

private theorem stdAddChar_mul_eq_Ex (q : ℕ) [NeZero q] (j n : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q)) = Ex ((n : ℝ) * ((j : ℝ) / q)) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold Ex
  congr 1
  push_cast
  ring

private theorem chord_distance {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1-x) ≤ ‖Ex x - 1‖ := by
  unfold Ex
  rw [mul_comm (_:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*x/2 = Real.pi*x by ring,Real.norm_eq_abs]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx)
    (by nlinarith only [mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le])
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hsin)]
  have near (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/2) : 2*t ≤ Real.sin (Real.pi*t) := by
    have h₁ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht)
      (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le] : Real.pi*t ≤ Real.pi/2)
    convert h₁ using 1; field_simp
  by_cases h : x ≤ 1/2
  · rw [min_eq_left (by linarith)]; linarith [near x hx h]
  · have hn := near (1-x) (by linarith) (by linarith)
    rw [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.sin_pi_sub] at hn
    rw [min_eq_right (by linarith)]; linarith
private theorem residue_geometric {q b : ℕ} (hb : 0<b) (hbq : b<q) (T : ℕ) :
    ‖∑ m ∈ Finset.Ico 1 (1+T), Ex ((m:ℝ)*((b:ℝ)/q))‖ ≤
        (q:ℝ)*((b:ℝ)⁻¹+((q-b:ℕ):ℝ)⁻¹) := by
  let x := (b:ℝ)/q
  let z := Ex x
  let S := ∑ m ∈ Finset.Ico 1 (1+T), z^m
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hq : (0:ℝ) < q := by exact_mod_cast (by omega : 0<q)
  have hbq' : (b:ℝ)<q := by exact_mod_cast hbq
  have h1 : x ≤ 1 := (div_le_one hq).mpr hbq'.le
  have hx : 0 ≤ x := div_nonneg hp.le hq.le
  have hz : ‖z‖=1 := norm_Ex _
  have hpows (n : ℕ) : Ex ((n:ℝ)*x) = z^n := by
    induction n with
    | zero => simp [Ex]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,Ex_add,ih,pow_succ]
  have hsum : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [←norm_mul]; dsimp only [S]
    rw [geom_sum_Ico_mul z (by omega : 1≤1+T)]
    exact (norm_sub_le ..).trans (by norm_num [hz])
  have hd := chord_distance hx h1
  have hbound := (mul_le_mul_of_nonneg_left hd (norm_nonneg S)).trans hsum
  have hcast : ((q-b:ℕ):ℝ) = (q:ℝ)-b := Nat.cast_sub hbq.le
  change ‖∑ m ∈ Finset.Ico 1 (1+T), Ex ((m:ℝ)*x)‖ ≤ _
  simp only [hpows]; change ‖S‖ ≤ _
  rw [hcast,mul_add]
  by_cases h : x ≤ 1-x
  · rw [min_eq_left h] at hbound
    have hh : ‖S‖*4*(b:ℝ)/(q:ℝ) ≤ 2 := by convert hbound using 1; dsimp [x]; ring
    have hb' := (div_le_iff₀ hq).mp hh
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [←div_eq_mul_inv,le_div_iff₀ hp]
    nlinarith only [hb',mul_nonneg (norm_nonneg S) hp.le]
  · rw [min_eq_right (by linarith)] at hbound
    have hdpos : 0 < (q:ℝ)-b := by linarith
    have he : 1-x = ((q:ℝ)-b)/q := by dsimp [x]; field_simp
    rw [he] at hbound
    have hh : ‖S‖*4*((q:ℝ)-b)/(q:ℝ) ≤ 2 := by convert hbound using 1; ring
    have hh' := (div_le_iff₀ hq).mp hh
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [←div_eq_mul_inv,le_div_iff₀ hdpos]
    nlinarith only [hh',mul_nonneg (norm_nonneg S) hdpos.le]

private noncomputable def rowMode (q T : ℕ) [NeZero q] (j : ZMod q) : ℂ :=
  ∑ k ∈ Finset.Ico 1 (1+T), ZMod.stdAddChar ((k:ZMod q)*j)
private noncomputable def modeBound (q k : ℕ) : ℝ :=
  if k=0 then q else (q:ℝ)*((k:ℝ)⁻¹+((q-k:ℕ):ℝ)⁻¹)
private theorem row_mode_bound {q T : ℕ} [NeZero q] (hT : T<q) (j : ZMod q) :
    ‖rowMode q T j‖ ≤ modeBound q j.val := by
  by_cases h : j.val=0
  · have hz : j=0 := by rw [←ZMod.natCast_zmod_val j,h]; simp
    simp [rowMode,modeBound,hz]; exact_mod_cast hT.le
  · have he (k : ℕ) : ZMod.stdAddChar ((k:ZMod q)*j) =
        Ex ((k:ℝ)*(j.val/q)) := by
      simpa only [ZMod.natCast_zmod_val] using
        stdAddChar_mul_eq_Ex q j.val k
    unfold rowMode; simp_rw [he]
    simpa only [modeBound,ite_eq_right h] using residue_geometric (Nat.pos_of_ne_zero h) j.val_lt T
private theorem row_mode_inversion {q T n : ℕ} [NeZero q] (hT : T<q) (hn : 0<n) (hnq : n<q) :
    (∑ j : ZMod q, rowMode q T j * ZMod.stdAddChar (-((n:ZMod q)*j))) =
      if n≤T then (q:ℂ) else 0 := by
  classical
  unfold rowMode; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  have single {k : ℕ} (hk : k∈Finset.Ico 1 (1+T)) :
      (∑ j : ZMod q, ZMod.stdAddChar ((k:ZMod q)*j)*ZMod.stdAddChar (-((n:ZMod q)*j))) =
        if k=n then (q:ℂ) else 0 := by
    have hphase (j : ZMod q) : (k:ZMod q)*j + -(n*j) = j*((k:ZMod q)-n) := by ring
    simp_rw [←AddChar.map_add_eq_mul,hphase]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
    have hkq : k<q := by obtain ⟨_,hh⟩ := Finset.mem_Ico.mp hk; omega
    have he : ((k:ZMod q)-(n:ZMod q))=0 ↔ k=n := by
      rw [sub_eq_zero]
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt hkq,ZMod.val_natCast_of_lt hnq] using congrArg ZMod.val h
      · exact fun h => congrArg (fun i : ℕ => (i:ZMod q)) h
    simp only [he]; split <;> simp
  rw [Finset.sum_congr rfl (fun k hk => single hk)]
  by_cases hb : n≤T
  · simp [hb,Finset.mem_Ico,hn.ne',show n<1+T by omega]
  · simp [hb,Finset.mem_Ico,show ¬n<1+T by omega]
private theorem mode_total {q : ℕ} [NeZero q] :
    (∑ j : ZMod q, modeBound q j.val) ≤ (q:ℝ)*(3+2*Real.log q) := by
  classical
  have hq : 0<q := NeZero.pos _
  have hu : (∑ j : ZMod q, modeBound q j.val) = ∑ k ∈ Finset.range q, modeBound q k := by
    apply Finset.sum_bij' (s:=Finset.univ) (t:=Finset.range q)
      (fun (j : ZMod q) _ => j.val) (fun (k : ℕ) _ => (k:ZMod q))
    · exact fun j _ => Finset.mem_range.mpr j.val_lt
    · simp
    · exact fun j _ => ZMod.natCast_zmod_val j
    · exact fun k hk => ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · simp
  let I := Finset.Icc 1 (q-1)
  have hi : (Finset.range q).erase 0 = I := by ext k; simp only [Finset.mem_erase,Finset.mem_range,I,Finset.mem_Icc]; omega
  have href : (∑ k ∈ I, ((q-k:ℕ):ℝ)⁻¹) = ∑ k ∈ I, (k:ℝ)⁻¹ := by
    apply Finset.sum_bij' (fun k _ => q-k) (fun k _ => q-k)
    all_goals first | (intro k hk; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩) |
      (intro k hk; have := (Finset.mem_Icc.mp hk).2; omega) | (intro _ _; rfl)
  have hsum : (∑ k ∈ I, (k:ℝ)⁻¹) ≤ 1+Real.log q := by
    have hh := harmonic_le_one_add_log q
    rw [harmonic_eq_sum_Icc] at hh; push_cast at hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _))
      (fun k _ _ => by positivity)).trans hh
  have hs : (∑ k ∈ I, modeBound q k) = (q:ℝ)*((∑ k ∈ I,(k:ℝ)⁻¹)+(∑ k ∈ I,((q-k:ℕ):ℝ)⁻¹)) := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
  rw [hu,←Finset.sum_erase_add _ _ (Finset.mem_range.mpr hq),hi,hs,href]
  simp only [modeBound,ite_true]
  nlinarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) q)]

noncomputable def boxPhase {q : ℕ} [NeZero q] (j : ZMod q) (v : ℕ) : ℂ :=
  ZMod.stdAddChar (-((v:ZMod q)*j))
private theorem box_phase_add {q : ℕ} [NeZero q] (j : ZMod q) (u v : ℕ) :
    boxPhase j (u+v)=boxPhase j u*boxPhase j v := by
  unfold boxPhase; rw [Nat.cast_add,add_mul,neg_add,AddChar.map_add_eq_mul]
open Finset in
private theorem box_phase_sum {q : ℕ} [NeZero q] {ι : Type*} (S : Finset ι) (j : ZMod q) (v : ι → ℕ) :
    boxPhase j (∑ i∈S,v i)=∏ i∈S,boxPhase j (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [boxPhase]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,box_phase_add,ih]
open Finset in
theorem box_cut_fourier {q T : ℕ} [NeZero q] (hT : T+1<q) :
    ∃ w : ZMod q → ℂ,(∑ j,‖w j‖)≤3+2*Real.log q ∧
      ∀ n : ℕ,n+1<q → (if n≤T then (1:ℂ) else 0)=∑ j,w j*boxPhase j n := by
  classical
  let w := fun j : ZMod q => rowMode q (T+1) j*boxPhase j 1/(q:ℂ)
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  have hnorm (j : ZMod q) (n : ℕ) : ‖boxPhase j n‖=1 := by simp [boxPhase,ZMod.stdAddChar_apply]
  refine ⟨w,?_,?_⟩
  · have hh (j : ZMod q) : ‖w j‖ ≤ modeBound q j.val/q := by
      simp only [w,norm_div,norm_mul,hnorm,mul_one,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (row_mode_bound hT j) hq.le
    apply (sum_le_sum (fun j _ => hh j)).trans; rw [←sum_div]
    apply (div_le_iff₀ hq).mpr; simpa only [mul_comm (q:ℝ)] using mode_total (q:=q)
  · intro n hn
    have hh := row_mode_inversion (q:=q) (T:=T+1) (n:=n+1) hT (by omega) hn
    change (∑ j,rowMode q (T+1) j*boxPhase j (n+1))=_ at hh
    simp_rw [box_phase_add] at hh
    have he : (∑ j,w j*boxPhase j n)=((∑ j,rowMode q (T+1) j*(boxPhase j n*boxPhase j 1))/(q:ℂ)) := by
      rw [sum_div]; apply sum_congr rfl; intro j _; dsimp only [w]; ring
    rw [he,hh]; by_cases h : n≤T <;> simp [h,hc]
open Finset in
theorem multiple_box_cuts {q : ℕ} [NeZero q] {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (T : κ → ℕ) (hT : ∀ k,T k+1<q) :
    ∃ W : (κ → ZMod q) → ℂ,(∑ a,‖W a‖)≤(3+2*Real.log q)^Fintype.card κ ∧
    ∀ v : κ → ι → ℕ,(∀ k,(∑ i,v k i)+1<q) →
      (∏ k,if (∑ i,v k i)≤T k then (1:ℂ) else 0)=
        ∑ a,W a*(∏ i,∏ k,boxPhase (a k) (v k i)) := by
  classical
  choose w hw hrep using fun k => box_cut_fourier (hT k)
  let W := fun a : κ → ZMod q => ∏ k,w k (a k)
  have hq := Real.log_nonneg (by exact_mod_cast (NeZero.pos q) : (1:ℝ)≤q)
  refine ⟨W,?_,?_⟩
  · simp only [W,norm_prod]
    have hf := prod_univ_sum (fun _ : κ => (univ : Finset (ZMod q))) (fun k j => ‖w k j‖)
    rw [Fintype.piFinset_univ] at hf; rw [←hf]
    apply le_trans (prod_le_prod₀ (fun k _ => sum_nonneg (fun j _ => norm_nonneg _)) (fun k _ => hw k))
    simp
  · intro v hv
    have he (k : κ) := hrep k _ (hv k)
    simp_rw [he,box_phase_sum]
    rw [prod_univ_sum,Fintype.piFinset_univ]; apply sum_congr rfl; intro a _
    dsimp only [W]; rw [prod_mul_distrib]; congr 1; exact prod_comm

end Dyadic2k.RI
