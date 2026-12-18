import Conjectures.Erdos.P124.Part19
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFWords
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j u v n b M : ℕ} [NeZero M]

noncomputable def epfPoly (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (u v : ℕ) (x : ZMod M) : ℂ :=
  ∏ t ∈ epfPlaces B u v, ∑ k : Fin t.1, (p t.1 k : ℂ) * stdAddChar ((↑(k.val*t.1^t.2):ZMod M)*x)

noncomputable def epfCon (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (u v : ℕ) (F : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  ∑ w : epfWord (epfPlaces B u v), epfProb p w * F (x - ↑(epfValue w))

noncomputable def epfFT (F : ZMod M → ℝ) : ZMod M → ℂ :=
  epfHat fun x => F x

lemma epf_char_sum {α : Type*} (E : Finset α) (f : α → ZMod M) :
    stdAddChar (∑ x ∈ E, f x) = ∏ x ∈ E, stdAddChar (f x) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E h ih => rw [sum_insert h,prod_insert h,map_add_eq_mul,ih]

lemma epf_poly_sum (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (u v : ℕ) (x : ZMod M) :
    epfPoly B p u v x =
      ∑ w : epfWord (epfPlaces B u v), (epfProb p w : ℂ)*stdAddChar ((↑(epfValue w):ZMod M)*x) := by
  rw [epfPoly,← prod_attach,attach_eq_univ,Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  simp only [epfProb,epfValue,Complex.ofReal_prod, Nat.cast_sum,sum_mul,epf_char_sum,
    prod_mul_distrib]

lemma epf_poly_norm (hb : epfModel B p) (u v : ℕ) (x : ZMod M) :
    ‖epfPoly B p u v x‖ ≤ 1 := by
  rw [epf_poly_sum]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul,epf_char_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (epf_prob_nn hb _)] using (epf_prob_one hb u v).le

lemma epf_poly_split (hb : epfModel B p) (h : i ≤ j) (h' : j ≤ u) (x : ZMod M) :
    epfPoly B p i u x = epfPoly B p i j x * epfPoly B p j u x := by
  simp only [epfPoly,(epf_place_split hb h h').1,prod_union (epf_place_split hb h h').2]

lemma epf_con_nn (hb : epfModel B p) (u v : ℕ) {F : ZMod M → ℝ} (hf : ∀ s, 0 ≤ F s) :
    ∀ x, 0 ≤ epfCon B p u v F x :=
  fun _ => sum_nonneg fun w _ => mul_nonneg (epf_prob_nn hb w) (hf _)

lemma epf_con_le (hb : epfModel B p) (u v : ℕ) {F : ZMod M → ℝ} {C : ℝ} (hf : ∀ s, F s ≤ C) :
    ∀ x, epfCon B p u v F x ≤ C := by
  intro x
  refine le_trans (sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (hf _) (epf_prob_nn hb w)) ?_
  rw [← sum_mul,epf_prob_one hb,one_mul]

lemma epf_con_ft (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (u v : ℕ)
    (F : ZMod M → ℝ) (t : ZMod M) :
    epfFT (epfCon B p u v F) t = epfPoly B p u v t * epfFT F t := by
  simp only [epfFT,epfCon,epf_poly_sum,Complex.ofReal_sum,Complex.ofReal_mul,epfHat,
    sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← mul_sum,mul_comm (stdAddChar _)]
  exact congrArg (fun z => (epfProb p w:ℂ) * z)
    (epf_hat_shift (fun x => F x) (↑(epfValue w)) t)

lemma epf_ft_inj : Function.Injective (epfFT (M:=M)) := by
  intro F G h
  exact funext fun i => Complex.ofReal_injective
    (congrFun (epf_hat_injective (a₁:=fun i => (F i:ℂ)) (a₂:=fun i => (G i:ℂ)) h) i)

lemma epf_con_split (hb : epfModel B p) (h : i ≤ j) (h' : j ≤ u) (F : ZMod M → ℝ) :
    epfCon B p i u F = epfCon B p i j (epfCon B p j u F) := by
  apply epf_ft_inj
  funext t
  rw [epf_con_ft,epf_con_ft,epf_con_ft,epf_poly_split hb h h',mul_assoc]

lemma epf_con_empty (hb : epfModel B p) (h : v ≤ u) (F : ZMod M → ℝ) :
    epfCon B p u v F = F := by
  apply epf_ft_inj
  funext t
  rw [epf_con_ft,epfPoly,epf_place_empty B h,prod_empty,one_mul]

end EPFWords

section EFSmKernel
open Finset ZMod
open scoped Classical

variable {N h : ℕ} [NeZero N]
noncomputable def efUni (h : ℕ) (N : ℕ) [NeZero N] := epfGrid h (1:ZMod N)
noncomputable def efK (h : ℕ) (x : ZMod N) :=
  ((efUni h N).mix (efUni h N)).w (x-↑(2*h))

lemma ef_uni_mass (hh : 0 < h) (N : ℕ) [NeZero N] : (efUni h N).mass = 1 :=
  epfGrid_mass hh _

lemma ef_uni_bound (hh : h ≤ N) (x : ZMod N) : (efUni h N).w x ≤ 1/(h:ℝ) := by
  rw [efUni,epfGrid_unit hh]
  split <;> simp

lemma ef_ker_nn (h : ℕ) (x : ZMod N) : 0 ≤ efK h x :=
  ((efUni h N).mix (efUni h N)).nn _

lemma ef_ker_sum (hh : 0 < h) (N : ℕ) [NeZero N] : ∑ x : ZMod N, efK h x = 1 := by
  let p := efUni h N
  calc
    _ = ∑ x : ZMod N, (p.mix p).w x :=
      Fintype.sum_equiv (Equiv.subRight (↑(2*h):ZMod N)) _ _ fun _ => rfl
    _ = 1 := by change (p.mix p).mass = _; rw [epLaw.mix_mass,ef_uni_mass hh,one_mul]

lemma ef_ker_le (hh : 0 < h) (hN : h ≤ N) (x : ZMod N) : efK h x ≤ 1/(h:ℝ) := by
  let p := efUni h N
  change (∑ y, p.w y * p.w (x-↑(2*h)-y)) ≤ _
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ef_uni_bound hN _) (p.nn y))).trans ?_
  rw [← sum_mul]
  change p.mass * _ ≤ _
  rw [ef_uni_mass hh,one_mul]

lemma ef_ker_pos {x : ZMod N} (hx : 0 < efK h x) :
    ∃ i : ℕ, 2*h ≤ i ∧ i < 4*h ∧ (i:ZMod N) = x := by
  obtain ⟨a,b,ha,hb,he⟩ := (epLaw.mix_pos (efUni h N) (efUni h N) _).mp hx
  obtain ⟨i,hi,rfl⟩ := epfGrid_pos _ _ ha
  obtain ⟨j,hj,rfl⟩ := epfGrid_pos _ _ hb
  refine ⟨2*h+i+j,by omega,by omega,?_⟩
  simp only [nsmul_eq_mul,mul_one] at he
  rw [Nat.cast_add,Nat.cast_add,add_assoc,← he]
  abel

lemma ef_ker_ft (h : ℕ) (t : ZMod N) :
    epfFT (efK h) t = stdAddChar ((↑(2*h):ZMod N)*t) * (efUni h N).fourier t ^ 2 := by
  rw [sq,← epLaw.fourier_mix]
  rw [mul_comm]
  exact epf_hat_shift (fun x => ((efUni h N).mix (efUni h N)).w x) (↑(2*h)) t

lemma ef_ker_char (h : ℕ) (t : ZMod N) :
    ‖epfFT (efK h) t‖ = ‖(efUni h N).fourier t‖^2 := by
  rw [ef_ker_ft,norm_mul,epf_char_norm,one_mul,norm_pow]

lemma ef_ker_grid (h : ℕ) (x : ZMod N) :
    efK h x = (∑ i ∈ range h, (efUni h N).w (x-↑(2*h)-(i:ZMod N))) / h := by
  simpa only [nsmul_eq_mul,mul_one] using!
    epfGrid_E h (1:ZMod N) (fun y => (efUni h N).w (x-↑(2*h)-y))

end EFSmKernel

section EFSmLip
open Finset ZMod
open scoped Classical

variable {N h : ℕ} [NeZero N] {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j : ℕ}

lemma ef_ker_step (hN : h ≤ N) (x : ZMod N) :
    |efK h (x+1) - efK h x| ≤ 1/(h:ℝ)^2 := by
  let f (i : ℕ) := (efUni h N).w (x+1-↑(2*h)-(i:ZMod N))
  have he (i : ℕ) : (efUni h N).w (x-↑(2*h)-(i:ZMod N)) = f (i+1) := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    congr 1
    abel
  rw [ef_ker_grid,ef_ker_grid,← sub_div,← sum_sub_distrib]
  simp_rw [he]
  change |(∑ i ∈ range h, (f i - f (i+1))) / h| ≤ _
  rw [sum_range_sub',abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h),sq,← div_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he' (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1/(h:ℝ) :=
    ⟨(efUni h N).nn _,ef_uni_bound hN _⟩
  rw [abs_le]
  constructor <;> linarith only [he' 0,he' h]

lemma ef_con_step (hp : epfModel B p) (hN : h ≤ N) (x : ZMod N) :
    |epfCon B p i j (efK h) (x+1) - epfCon B p i j (efK h) x| ≤ 1/(h:ℝ)^2 := by
  rw [epfCon,epfCon,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ w : epfWord (epfPlaces B i j), epfProb p w * (1/(h:ℝ)^2))
  · apply sum_le_sum
    intro w _
    rw [← mul_sub,abs_mul,abs_of_nonneg (epf_prob_nn hp w),add_sub_right_comm]
    exact mul_le_mul_of_nonneg_left (ef_ker_step hN _) (epf_prob_nn hp w)
  rw [← sum_mul,epf_prob_one hp,one_mul]

lemma ef_con_shift (hp : epfModel B p) (hN : h ≤ N) (x : ZMod N) (m : ℕ) :
    |epfCon B p i j (efK h) (x+(m:ZMod N)) - epfCon B p i j (efK h) x| ≤ m*(1/(h:ℝ)^2) := by
  let f := epfCon B p i j (efK h) (M:=N)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le (f (x+(m:ZMod N)+1)) (f (x+(m:ZMod N))) (f x)).trans
      ((add_le_add (ef_con_step hp hN _) ih).trans_eq (add_comm _ _))

noncomputable def efLift (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (x : ℕ) :=
  if x < N then N * f x else 0

lemma ef_lift_bound {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (h₀ : f 0 = 0)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (x : ZMod N) (m : ℕ), |f (x+(m:ZMod N)) - f x| ≤ m*c) (x y : ℕ) :
    efLift N f x ≤ efLift N f y + N * (Nat.dist x y : ℝ) * c := by
  unfold efLift
  by_cases hx : x < N
  · rw [ite_eq_left hx]
    have he (a b : ℕ) (hab : a ≤ b) :
        |f (b:ZMod N) - f (a:ZMod N)| ≤ ((b-a:ℕ):ℝ)*c := by
      have hh := h a (b-a)
      rwa [← Nat.cast_add,Nat.add_sub_of_le hab] at hh
    by_cases hy : y < N
    · rw [ite_eq_left hy,mul_assoc,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rcases le_total x y with hxy|hyx
      · rw [Nat.dist_eq_sub_of_le hxy]
        linarith only [(abs_le.mp (he _ _ hxy)).1]
      · rw [Nat.dist_eq_sub_of_le_right hyx]
        linarith only [(abs_le.mp (he _ _ hyx)).2]
    · rw [ite_eq_right hy,zero_add,mul_assoc]
      have hh := he x N hx.le
      rw [ZMod.natCast_self,h₀,zero_sub,abs_neg,abs_of_nonneg (hf _)] at hh
      refine mul_le_mul_of_nonneg_left (hh.trans ?_) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold Nat.dist; omega)) hc
  rw [ite_eq_right hx]
  split <;> have := hf (y:ZMod N) <;> positivity

end EFSmLip

section EFSmGroup
open Finset ZMod
open scoped Classical

structure efWindow (B : Finset ℕ) (H u l : ℕ) : Prop where
  cost : 4*(∑ b ∈ B, b) ≤ 2^H
  gap : H ≤ l
  room : l+3 ≤ u

def efBallWidth (u l : ℕ) := 2^(u-l-3)
noncomputable def efOn (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (H u l : ℕ) : epfG u → ℝ :=
  epfCon B p (u-l) (u-H) (efK (efBallWidth u l))
noncomputable def efPhysical (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (H : ℕ) : ebLaw :=
  fun u l => efLift (2^u) (efOn B p H u l)

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {H u l N : ℕ}

lemma ef_width_pos (u l : ℕ) : 0 < efBallWidth u l := by unfold efBallWidth; positivity

lemma ef_width_le (u l : ℕ) : efBallWidth u l ≤ 2^u :=
  Nat.pow_le_pow_right (by decide) (by omega)

lemma ef_width_eq (h : l+3 ≤ u) : 8 * efBallWidth u l = 2^(u-l) := by
  unfold efBallWidth
  rw [show (8:ℕ) = 2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]

lemma ef_width_scaled (h : l+3 ≤ u) : (2:ℝ)^u = 8 * efBallWidth u l * 2^l := by
  have hh : (2:ℕ)^u = 8 * efBallWidth u l * 2^l := by
    rw [ef_width_eq h,← pow_add,Nat.sub_add_cancel (by omega)]
  exact_mod_cast hh

lemma efWindow.small (h : efWindow B H u l) {x : ℕ} (hx : x ≤ (∑ b ∈ B, b)*2^(u-H)) :
    4*x ≤ 2^u := by
  have h₁ := h.room
  have h₂ := h.gap
  have hh := Nat.mul_le_mul_right (2^(u-H)) h.cost
  rw [← pow_add,Nat.add_sub_of_le (by omega),mul_assoc] at hh
  exact (Nat.mul_le_mul_left 4 hx).trans hh

lemma efWindow.locate (h : efWindow B H u l)
    {x y : ℕ} (hx : x < 2^u) (hy : 4*y ≤ 2^u)
    (hp : 0 < efK (efBallWidth u l) ((x:epfG u)-(y:epfG u))) :
    y+2*efBallWidth u l ≤ x ∧ x < y+4*efBallWidth u l := by
  obtain ⟨i,hl,hr,he⟩ := ef_ker_pos hp
  have ht := (ef_width_eq h.room).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le u l))
  have hi : y+i < 2^u := by omega
  have ha : ((y+i:ℕ):epfG u) = (x:epfG u) := by rw [Nat.cast_add,he]; abel
  have hh := congrArg ZMod.val ha
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,ZMod.val_natCast,Nat.mod_eq_of_lt hx] at hh
  omega

lemma ef_on_nn (hp : epfModel B p) (H u l : ℕ) (x : epfG u) :
    0 ≤ efOn B p H u l x := epf_con_nn hp _ _ (ef_ker_nn _) x

lemma ef_on_zero (hp : epfModel B p) (h : efWindow B H u l) :
    efOn B p H u l 0 = 0 := by
  apply sum_eq_zero
  intro w _
  have he : efK (efBallWidth u l) ((0:epfG u)-(epfValue w:epfG u)) = 0 := by
    apply le_antisymm _ (ef_ker_nn _ _)
    by_contra! hh
    have := (h.locate (by positivity : 0 < 2^u) (h.small (epf_value_le hp w))
      (by simpa using hh)).1
    have := ef_width_pos u l
    omega
  rw [he,mul_zero]

lemma ef_on_sum (hp : epfModel B p) (H u l : ℕ) : ∑ x, efOn B p H u l x = 1 := by
  simp only [efOn,epfCon]
  rw [sum_comm]
  have he (y : epfG u) : ∑ x : epfG u, efK (efBallWidth u l) (x-y) = 1 :=
    (Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)).trans
      (ef_ker_sum (ef_width_pos u l) (2^u))
  simp only [← mul_sum,he,mul_one,epf_prob_one hp]

end EFSmGroup

section EFSmSurface
open Finset Filter ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {H u l N : ℕ} {A r : ℝ}

lemma ef_sum_zmod (N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    ∑ i ∈ range N, f i = ∑ x, f x := by
  apply sum_bij' (fun (i:ℕ) _ => (i:ZMod N)) (fun (x:ZMod N) _ => x.val)
  · exact fun _ _ => mem_univ _
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · exact fun i hi => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun _ _ => rfl

lemma ef_physical_mass (hp : epfModel B p) (H u l : ℕ) :
    ∑ x ∈ range (2^u), efPhysical B p H u l x = 2^u := by
  have he (x : ℕ) (hx : x ∈ range (2^u)) :
      efPhysical B p H u l x = (2:ℝ)^u * efOn B p H u l x := by
    simp [efPhysical,efLift,mem_range.mp hx]
  rw [sum_congr rfl he,← mul_sum,ef_sum_zmod,ef_on_sum hp,mul_one]

lemma ef_physical_pos (hp : epfModel B p) (H u l x : ℕ) :
    0 ≤ efPhysical B p H u l x := by
  unfold efPhysical efLift
  split
  · exact mul_nonneg (by positivity) (ef_on_nn hp _ _ _ _)
  · exact le_rfl

lemma ef_physical_stop (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (H u l x : ℕ) (hx : 2^u ≤ x) :
    efPhysical B p H u l x = 0 := by simp [efPhysical,efLift,hx.not_gt]

lemma ef_physical_zero (hp : epfModel B p) (h : efWindow B H u l) :
    efPhysical B p H u l 0 = 0 := by simp [efPhysical,efLift,ef_on_zero hp h]

lemma ef_physical_le (hp : epfModel B p) (h : efWindow B H u l) (x : ℕ) :
    efPhysical B p H u l x ≤ 8*2^l := by
  unfold efPhysical efLift
  split
  · have hh := ef_width_pos u l
    rw [Nat.cast_pow,Nat.cast_ofNat]
    have he : efOn B p H u l x ≤ 1/(efBallWidth u l:ℝ) :=
      epf_con_le hp _ _ (ef_ker_le hh (ef_width_le u l)) _
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^u)).trans_eq
    rw [ef_width_scaled h.room]
    field_simp
  positivity

lemma ef_physical_osc (hp : epfModel B p) (h : efWindow B H u l) (hu : 3*l ≤ u)
    (ha : 64 ≤ A) (hr : 1/2 ≤ r) :
    ebOsc (efPhysical B p H u l) (u-3*l) (A*r^l) := by
  intro x y he
  have hh := ef_width_pos u l
  have hk := ef_lift_bound (ef_on_nn hp H u l) (ef_on_zero hp h)
    (by positivity : 0 ≤ 1/(efBallWidth u l:ℝ)^2) (ef_con_shift hp (ef_width_le u l)) x y
  refine hk.trans (add_le_add le_rfl ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hv : (Nat.dist x y:ℝ) ≤ 2^(u-3*l) := by exact_mod_cast he
  have hs : (2:ℝ)^u * 2^(u-3*l) * (1/(efBallWidth u l:ℝ)^2) = 64*(1/2)^l := by
    have hc : (2:ℝ)^(u-3*l) * (2^l)^3 = 2^u := by
      rw [← pow_mul,mul_comm l,← pow_add,Nat.sub_add_cancel hu]
    rw [ef_width_scaled h.room] at hc ⊢
    rw [div_pow,one_pow]
    field_simp
    have hv := mul_right_cancel₀ (show (2:ℝ)^l ≠ 0 by positivity)
      (show (2:ℝ)^(u-3*l)*(2^l)^2*2^l = 8*efBallWidth u l*2^l by rw [← hc]; ring)
    linarith only [hv]
  refine le_trans (b:=(2:ℝ)^u * 2^(u-3*l) * (1/(efBallWidth u l:ℝ)^2)) ?_ ?_
  · gcongr
  rw [hs]
  exact mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hr _) (by positivity) (by linarith)

end EFSmSurface

section EFSmWord
open Finset Filter
open scoped Classical

variable {M : epqBase} {W : epqWeight M} {u l i v H G x : ℕ} {S : Finset epLabel}

lemma ef_weight_word (hm : M.valid) (hp : epfModel M.B W.p) (h : S ⊆ M.G v \ M.G i) :
    epWeight S ≤ (∑ b ∈ M.B, b)*2^v := by
  rw [M.group_gap] at h
  let E := epfPlaces M.B i v
  have he (k : epqKey) (hk : k ∈ E) : k.1 ∈ M.B := (M.places.mp hk).1
  rw [← M.total_pack h,← epqBase.record_value hm he (M.pack_mem E S)]
  exact epf_value_le hp _

lemma ef_window_hits (hm : M.valid) (hp : epfModel M.B W.p)
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹)
    (h : efWindow M.B H u l) (hH : M.width ≤ H) (hG : 3 ≤ G)
    (hx : x < 2^u) (hv : S ⊆ M.G (u-H) \ M.G (u-l))
    (hf : 0 < efK (efBallWidth u l) ((x:epfG u)-(epWeight S:epfG u))) :
    S ∈ epqHits M.D G (u-l) u (x:ℤ) := by
  have hu := h.room
  have hl := h.gap
  have he := h.locate hx (h.small (ef_weight_word hm hp hv)) hf
  have hk : epkTrim G (u-l) ≤ efBallWidth u l := by
    rw [epkTrim]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^G by positivity)
    apply (Nat.mul_div_le _ _).trans
    have hh := Nat.mul_le_mul_right (efBallWidth u l) (Nat.pow_le_pow_right (by decide : 0 < 2) hG)
    rw [← ef_width_eq h.room]
    exact hh
  have hh := epg_cut_low M.min hs (u-l)
  rw [← ef_width_eq h.room] at hh
  refine epj_hits.mpr ⟨hv.trans (sdiff_subset_sdiff
    ((M.above _).trans (epg_cut_mono M.D (by omega))) (M.sub_G _)),?_⟩
  unfold epkInterior epkCentral
  omega

lemma ef_window_bound (hm : M.valid) (hp : epfModel M.B W.p)
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹)
    (h : efWindow M.B H u l) (hH : M.width ≤ H) (hG : 3 ≤ G) (hx : x < 2^u) :
    W.vol (epfPlaces M.B (u-l) (u-H)) * efOn M.B W.p H u l x ≤
      (∑ S ∈ epqHits M.D G (u-l) u (x:ℤ), W.w S) * (1/(efBallWidth u l:ℝ)) := by
  let f (z : ℕ) := efK (efBallWidth u l) ((x:epfG u)-(z:epfG u))
  have he := W.sum_dyadic hm (u-l) (u-H) f
  change _ ≤ _
  rw [show W.vol (epfPlaces M.B (u-l) (u-H)) * efOn M.B W.p H u l x =
    ∑ S ∈ (M.G (u-H) \ M.G (u-l)).powerset, W.w S*f (epWeight S) from he.symm]
  let T := epqHits M.D G (u-l) u (x:ℤ)
  let V := (M.G (u-H) \ M.G (u-l)).powerset
  have ha (S : Finset epLabel) (hS : S ∈ V) (hn : S ∉ V ∩ T) :
      W.w S * f (epWeight S) = 0 := by
    have hh : ¬0 < f (epWeight S) := fun hf => hn (mem_inter.mpr ⟨hS,
      ef_window_hits hm hp hs h hH hG hx (mem_powerset.mp hS) hf⟩)
    rw [le_antisymm (le_of_not_gt hh) (ef_ker_nn _ _),mul_zero]
  rw [← sum_subset inter_subset_left ha,sum_mul]
  refine (sum_le_sum (g:=fun S => W.w S * (1/(efBallWidth u l:ℝ))) (fun S _ =>
    mul_le_mul_of_nonneg_left (ef_ker_le (ef_width_pos u l) (ef_width_le u l) _)
      (W.pos_w S).le)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun S _ _ => mul_nonneg (W.pos_w S).le (by positivity))

end EFSmWord

section EFSmCost
open Finset Filter
open scoped Classical

variable {M : epqBase} {W : epqWeight M} {u l i v H G x : ℕ} {C A : ℝ}

noncomputable def efFactor {M : epqBase} (W : epqWeight M) (H : ℕ) (C : ℝ) :=
  C*W.reserve*(2*W.rate)^H

lemma ef_factor_pos (hc : 1 ≤ C) (W : epqWeight M) (H : ℕ) : 0 < efFactor W H C := by
  have := W.reserve_pos
  have := W.rate_pos
  unfold efFactor
  positivity

lemma ef_volume (hc : epqGrowth M.D W.w W.rate C) (h : efWindow M.B H u l) :
    epqTotalMass M.D W.w (u-l) u ≤ efFactor W H C * W.vol (epfPlaces M.B (u-l) (u-H)) := by
  have hl := h.gap
  have hu := h.room
  have he := (hc.2 _ _ (Nat.sub_le u l)).2
  have hw := (W.vol_control (by omega : u-l ≤ u-H)).1
  have := W.rate_pos
  have := hc.1
  rw [show u-(u-l)=u-H-(u-l)+H by omega,pow_add] at he
  refine he.trans ?_
  unfold efFactor
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (by positivity :
    0 ≤ (2*W.rate)^H)) (by positivity : 0 ≤ C)).trans_eq (by ring)

lemma ef_paid (hm : M.valid) (hp : epfModel M.B W.p)
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹)
    (h : efWindow M.B H u l) (hH : M.width ≤ H) (hG : 3 ≤ G)
    (hc : epqGrowth M.D W.w W.rate C) (ha : 8*efFactor W H C ≤ A) (x : ℕ) :
    efPhysical M.B W.p H u l x ≤ A*2^l * epqSuccess M.D W.w G (u-l) u (x:ℤ) := by
  have hf := ef_factor_pos hc.1 W H
  have ha' : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hn := epj_success_nn W.regular (u-l) u G (x:ℤ)
  rcases lt_or_ge x (2^u) with hx|hx
  · have hh := ef_window_bound hm hp hs h hH hG hx
    let V := W.vol (epfPlaces M.B (u-l) (u-H))
    let P := epqSuccess M.D W.w G (u-l) u (x:ℤ)
    have hv : 0 < V := W.pos_vol _
    have ht := epq_mass_positive W.regular (u-l) u
    have hw := ef_width_pos u l
    have he : (∑ S ∈ epqHits M.D G (u-l) u (x:ℤ), W.w S) =
        epqTotalMass M.D W.w (u-l) u * P := by unfold P epqSuccess; field_simp
    rw [he] at hh
    simp only [efPhysical,efLift,ite_eq_left hx,Nat.cast_pow,Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ hv
    calc
      _ = (2:ℝ)^u*(V * efOn M.B W.p H u l x) := by ring
      _ ≤ (2:ℝ)^u*(efFactor W H C*V * P * (1/(efBallWidth u l:ℝ))) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ef_volume hc h) hn) (by positivity))) (by positivity)
      _ = V*(8*efFactor W H C * 2^l * P) := by
        rw [ef_width_scaled h.room]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hn) hv.le
  rw [ef_physical_stop _ _ _ _ _ x hx]
  exact mul_nonneg (by positivity) hn

end EFSmCost

section EFSmVar
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {H u l N : ℕ} {A r : ℝ}

noncomputable def efPower (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (H u l : ℕ) :=
  ∑ t : epfG u, ‖epfFT (efOn B p H u l) t - epfFT (efOn B p H u (l+1)) t‖^2

lemma ef_variation [NeZero N] (f g : ZMod N → ℝ) :
    (∑ x, |f x - g x|)^2 ≤ ∑ t, ‖epfFT f t - epfFT g t‖^2 := by
  have he := epf_parseval (fun x => (f x:ℂ) - (g x:ℂ))
  have hs : epfHat (fun x => (f x:ℂ) - (g x:ℂ)) = epfFT f - epfFT g :=
    epf_hat_sub _ _
  rw [hs] at he
  simp only [Pi.sub_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  rw [he]
  simpa only [card_univ,ZMod.card] using
    sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun x => |f x - g x|)

lemma ef_lift_delta (f g : epfG u → ℝ) :
    ∑ i ∈ range (2^u), |efLift (2^u) f i - efLift (2^u) g i| =
    (2:ℝ)^u * ∑ x, |f x - g x| := by
  have he (i : ℕ) (hi : i ∈ range (2^u)) :
      |efLift (2^u) f i - efLift (2^u) g i| = (2:ℝ)^u * |f i - g i| := by
    rw [efLift,efLift,ite_eq_left (mem_range.mp hi),ite_eq_left (mem_range.mp hi),← mul_sub,
      abs_mul,Nat.cast_pow,Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (2:ℝ)^u)]
  rw [sum_congr rfl he,← mul_sum,ef_sum_zmod _ (fun x => |f x-g x|)]

lemma ef_change (ha : 0 ≤ A) (hr : 0 ≤ r) (he : efPower B p H u l ≤ (A*r^l)^2) :
    ∑ x ∈ range (2^u), ebDelta (efPhysical B p H) u l x ≤ 2^u * (A*r^l) := by
  let f := efOn B p H u l
  let g := efOn B p H u (l+1)
  unfold ebDelta efPhysical
  rw [ef_lift_delta]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq ( (ef_variation f g).trans he)
    (by positivity)) (by positivity)

lemma ef_regular {M : epqBase} {W : epqWeight M} {C : ℝ} {G : ℕ}
    (hm : M.valid) (hp : epfModel M.B W.p) (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹)
    (h : efWindow M.B H u l) (hH : M.width ≤ H) (hG : 3 ≤ G)
    (hc : epqGrowth M.D W.w W.rate C) (ha : 8*efFactor W H C ≤ A)
    (hu : 3*l ≤ u) (ha' : 64 ≤ A) (hr : 1/2 ≤ r)
    (he : efPower M.B W.p H u l ≤ (A*r^l)^2) :
    ebRegular M.D W.w G (efPhysical M.B W.p H) A r l u where
  nn := ef_physical_pos hp _ _ _
  zero := ef_physical_zero hp h
  stop := ef_physical_stop _ _ _ _ _
  upper := fun x => (ef_physical_le hp h x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  mass := ef_physical_mass hp _ _ _
  success := ef_paid hm hp hs h hH hG hc ha
  osc := ef_physical_osc hp h hu ha' hr
  change := ef_change (by linarith) (by linarith) he

end EFSmVar

section EFSmClose
open Finset Filter
open scoped Classical Pointwise

def efDecay (B : Finset ℕ) (p : ℕ → ℕ → ℝ) :=
  ∀ H : ℕ, 4*(∑ b ∈ B, b) ≤ 2^H → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ᶠ l : ℕ in atTop, ebRare (fun u => 3*l+6 ≤ u ∧ r^l < efPower B p H u l) (r^l)

variable {M : epqBase} {W : epqWeight M}

theorem ef_smooth (hm : M.valid) (hp : epfModel M.B W.p)
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (he : efDecay M.B W.p) :
    ebSmooth M.D W.w := by
  intro G hG
  let H := M.width + 4*(∑ b ∈ M.B, b)
  have hH : M.width ≤ H := by unfold H; omega
  have hc : 4*(∑ b ∈ M.B, b) ≤ 2^H :=
    (Nat.le_add_left _ M.width).trans Nat.lt_two_pow_self.le
  obtain ⟨r,hr,hr',he'⟩ := he H hc
  obtain ⟨C,hC⟩ := W.growth
  let A := max 64 (8*efFactor W H C)
  let R := (1+r)/2
  have ha : 64 ≤ A := le_max_left _ _
  have hR : 1/2 ≤ R := by unfold R; linarith
  have hR' : R < 1 := by unfold R; linarith
  have hrr : r ≤ R^2 := by unfold R; nlinarith [sq_nonneg (1-r)]
  have hrR : r ≤ R := by unfold R; linarith
  refine ⟨efPhysical M.B W.p H,A,R,by linarith,by linarith,hR',?_⟩
  filter_upwards [he',eventually_ge_atTop H] with l hl hhl
  have hf : ebRare (fun u => u < 3*l+6) (r^l) :=
    ebRare.finite (by simpa using eventually_ge_atTop (3*l+6)) (by positivity)
  refine (hf.union hl).mono (fun u hu => ?_) ?_
  · rcases lt_or_ge u (3*l+6) with h|h
    · exact Or.inl h
    right
    refine ⟨h,lt_of_not_ge fun hn => hu (ef_regular hm hp hs ⟨hc,hhl,by omega⟩ hH hG
      hC (le_max_right _ _) (by omega) ha hR ?_)⟩
    rw [mul_pow,← pow_mul,mul_comm l,pow_mul]
    exact hn.trans ((pow_le_pow_left₀ hr.le hrr l).trans (le_mul_of_one_le_left
      (by positivity) (one_le_pow₀ (by linarith))))
  · rw [← two_mul]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hr.le hrR _) (by positivity) (by linarith)

theorem ep_suffices_variation (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1)
    (hm : M.valid) (hi : M.independent) (ha : epqStrong M.B W.p)
    (he : efDecay M.B W.p) (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k :=
  ep_suffices_smooth hs hg hm hi ha (ef_smooth hm (W.model hm hi hg) hs he) hp k

end EFSmClose

section EFCopyDigit
open Finset Filter Topology
open scoped Classical

noncomputable def efCopy (p : ℕ → ℕ → ℝ) (α : ℝ) (b y x : ℕ) :=
  (1-α) * p b x + if x = y then α else 0

noncomputable def efTables (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α : ℝ) (b : ↥B) :=
  Set.range (fun y : Fin b.val => fun x : Fin b.val => efCopy p α b.val y.val x.val)

noncomputable def efProb (p : ℕ → ℕ → ℝ) (α : ℝ) {E : Finset (ℕ × ℕ)} (y x : epfWord E) :=
  ∏ t : E, efCopy p α t.val.1 (y t).val (x t).val

structure efThin (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α : ℝ) : Prop where
  model : epfModel B p
  pos : 0 < α
  lt : α < 1
  scalar : ∃ ζ : ℕ → ℝ, 1 ≤ ∑ b ∈ B, ζ b ∧
    ∀ b ∈ B, ∀ y x : ℕ, x < b → efCopy p α b y x ≤ Real.exp (-ζ b * Real.log b)

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {α : ℝ} {b x y : ℕ}

lemma ef_thin (hp : epfModel B p) (h : epqStrong B p) : ∃ α : ℝ, efThin B p α := by
  obtain ⟨ζ,hζ,hζ'⟩ := h
  let δ := ((∑ b ∈ B, ζ b)-1)/(B.card+1:ℝ)
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  have he : ∀ᶠ α : ℝ in 𝓝 0, ∀ b ∈ B, Real.exp (-ζ b * Real.log b) + α <
      Real.exp (-(ζ b-δ)*Real.log b) := by
    rw [eventually_all_finset]
    intro b hb
    have hu := ep_log_pos (hp.radix b hb)
    have ht : -ζ b * Real.log b < -(ζ b-δ)*Real.log b := by nlinarith
    exact (show Continuous (fun x : ℝ => Real.exp (-ζ b * Real.log b)+x) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using Real.exp_lt_exp.mpr ht))
  have hh : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨α,hα,hα',hα''⟩ := (hh.and (((gt_mem_nhds (by norm_num : (0:ℝ) < 1) :
    ∀ᶠ z : ℝ in 𝓝 0, z < 1).and he).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨α,hp,hα,hα',fun b => ζ b-δ,?_,?_⟩
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hm : δ*(B.card+1:ℝ) = (∑ b ∈ B, ζ b)-1 := div_mul_cancel₀ _ (by positivity)
    linarith
  intro b hb y x hx
  have hh := hp.nonneg b hb x
  have h₁ := (hζ' b hb).2 x hx
  unfold efCopy
  apply le_trans _ (hα'' b hb).le
  split <;> nlinarith

lemma efThin.nn (h : efThin B p α) (hb : b ∈ B) (y x : ℕ) : 0 ≤ efCopy p α b y x := by
  unfold efCopy
  have h₁ := h.model.nonneg b hb x
  have h₂ := sub_pos.mpr h.lt
  have h₃ := h.pos
  split <;> positivity

lemma efThin.mass (h : efThin B p α) (hb : b ∈ B) (y : Fin b) :
    ∑ x : Fin b, efCopy p α b y x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun x => efCopy p α b y x)]
  simp only [efCopy,sum_add_distrib,← mul_sum,h.model.mass b hb,sum_ite_eq',
    mem_range,y.isLt,ite_true]
  ring

lemma efThin.table (h : efThin B p α) : epTableFamily (efTables B p α) := by
  refine ⟨fun _ => Set.finite_range _,fun b w hw x => ?_⟩
  obtain ⟨y,rfl⟩ := hw
  exact h.nn b.property _ _

lemma efThin.nonneg (h : efThin B p α) {i u : ℕ} (y x : epfWord (epfPlaces B i u)) :
    0 ≤ efProb p α y x :=
  prod_nonneg fun t _ => h.nn (epf_place_radix t.property) _ _

end EFCopyDigit

section EFCopyTube
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {α ε : ℝ} {b : ℕ}

lemma efThin.indep (h : efThin B p α) : epIndependentRadices (fun b : ↥B => b.val) :=
  ⟨fun b => h.model.radix _ b.property,fun b c hbc =>
    h.model.independent _ b.property _ c.property (fun e => hbc (Subtype.ext e))⟩

lemma efThin.tubes (h : efThin B p α) :
    epASTubes (fun b : ↥B => b.val) (epBDigit B) (efTables B p α) (-1) := by
  intro e he P hp
  rcases Nat.eq_zero_or_pos e with rfl|he'
  · refine ⟨fun _ => 0,?_,by simp⟩
    intro b
    apply epRayTube.total P (h.table.2 b)
    intro w hw
    obtain ⟨y,rfl⟩ := hw
    rw [zero_mul,Real.exp_zero]
    exact (h.mass b.property y).le
  obtain ⟨ζ,hζ,hmax⟩ := h.scalar
  refine ⟨fun b => -ζ b.val,?_,?_⟩
  · intro b
    apply epScalarTube.dir _ (ep_one_image hp he')
    apply epScalarDigit_tube (h.indep.1 b) (h.table.2 b)
    intro w hw x
    obtain ⟨y,rfl⟩ := hw
    exact hmax _ b.property _ _ x.isLt
  rw [sum_neg_distrib,Finset.univ_eq_attach,Finset.sum_attach B ζ,show e=1 by omega,Nat.cast_one]
  linarith only [hζ]

lemma efThin.bound (h : efThin B p α) :
    epASBound (fun b : ↥B => b.val) (epBDigit B) (efTables B p α) (-1) := by
  let _ : ∀ b : ↥B, Nonempty (Fin b.val) :=
    fun b => ⟨⟨0,Nat.zero_lt_of_lt (h.indep.1 b)⟩⟩
  exact epAS_bound h.indep h.table h.tubes

variable {M : epqBase} {i u : ℕ}

noncomputable def efWeights (M : epqBase) (p : ℕ → ℕ → ℝ) (α : ℝ)
    (y : epfWord (epfPlaces M.B i u)) (b : M.B) (j : Fin (M.len i u b)) (x : Fin b.val) :=
  efCopy p α b.val (M.read y b j) x.val

lemma ef_weights (M : epqBase) (p : ℕ → ℕ → ℝ) (α : ℝ)
    (y x : epfWord (epfPlaces M.B i u)) :
    epASWt (efWeights M p α y) (M.read x) = efProb p α y x := by
  unfold efProb
  rw [← (M.slotsEquiv i u).prod_comp,Fintype.prod_sigma]
  rfl

lemma ef_project (M : epqBase) (h : efThin M.B p α) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ i u : ℕ, i ≤ u →
      ∀ y : epfWord (epfPlaces M.B i u), ∀ S : Finset (epfWord (epfPlaces M.B i u)),
      (∀ x ∈ S, ∀ z ∈ S, epfValue x ≤ epfValue z + 2^i) →
      ∑ x ∈ S, efProb p α y x ≤ C * Real.exp ((ε-1)*((u:ℝ)-i)*Real.log 2) := by
  obtain ⟨K,hK,hB⟩ := ep_finite_bound (fun b : ↥M.B => (b.val:ℝ))
  obtain ⟨C,hC⟩ := h.bound ε K he hK
  refine ⟨Real.exp C,Real.exp_pos _,fun i u hi y S hS => ?_⟩
  let L := ((u:ℝ)-i)*Real.log 2
  have ht (b : ↥M.B) : |M.len i u b * Real.log b.val - L| ≤ K := by
    obtain ⟨h₁,h₂⟩ := M.len_bounds hi b
    have hu := (Real.log_le_self (Nat.cast_nonneg (α:=ℝ) b.val)).trans (hB b)
    unfold L
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hu]
  have hw (b : ↥M.B) (j : Fin (M.len i u b)) : efWeights M p α y b j ∈ efTables M.B p α b :=
    ⟨M.read y b j,rfl⟩
  have hL : 0 ≤ L :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) (Real.log_nonneg (by norm_num))
  let T := S.image M.read
  have hs (x : epBWord M.B (M.len i u)) (hx : x ∈ T)
      (z : epBWord M.B (M.len i u)) (hz : z ∈ T) :
      ‖epASVal (fun b : ↥M.B => b.val) (epBDigit M.B) (epBScale i (M.lo i)) x -
        epASVal (fun b : ↥M.B => b.val) (epBDigit M.B) (epBScale i (M.lo i)) z‖ ≤ K := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    refine le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) hK
    intro j
    rw [Pi.sub_apply,epB_eval,epB_eval,M.read_value,M.read_value,Real.norm_eq_abs,← sub_div,
      abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^i),div_le_one (by positivity),abs_le]
    have h1 : (epfValue x:ℝ) ≤ epfValue z+(2:ℝ)^i := by exact_mod_cast hS x hx' z hz'
    have h2 : (epfValue z:ℝ) ≤ epfValue x+(2:ℝ)^i := by exact_mod_cast hS z hz' x hx'
    constructor <;> linarith only [h1,h2]
  have hv := hC _ hL _ ht (epBScale i (M.lo i))
    (fun b => epBScale_bounds hK _ b (hB b) (M.lo_bound i b)) _ hw T hs
  unfold T at hv
  rw [sum_image (M.read_inj i u).injOn] at hv
  simp only [ef_weights] at hv
  rw [← Real.exp_add]
  exact hv.trans_eq (by unfold L; congr 1; ring)

end EFCopyTube

section EFCopyAtom
open Finset AddChar ZMod ComplexConjugate
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {α : ℝ} {b n i u N : ℕ} [NeZero N]

noncomputable def efAtom (p : ℕ → ℕ → ℝ) (b n : ℕ) (t : ZMod N) :=
  ∑ k : Fin b, (p b k:ℂ)*stdAddChar ((↑(k.val*b^n):ZMod N)*t)

noncomputable def efNoise (α : ℝ) (x : ℂ) : ℝ := (1-α)*‖x‖^2+α

noncomputable def efMajor (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α : ℝ) (i u : ℕ)
    (t : ZMod N) := ∏ k ∈ epfPlaces B i u, efNoise α (efAtom p k.1 k.2 t)

lemma ef_copy_sum (p : ℕ → ℕ → ℝ) (α : ℝ) (f : Fin b → ℂ) (y : Fin b) :
    ∑ x : Fin b, (efCopy p α b y x:ℂ)*f x =
      (1-(α:ℂ))*(∑ x : Fin b, (p b x:ℂ)*f x) + (α:ℂ)*f y := by
  simp only [efCopy,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    (add_mul),sum_add_distrib,mul_assoc,← mul_sum,Fin.val_inj,apply_ite Complex.ofReal,
    Complex.ofReal_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma ef_noise_sum (hp : epfModel B p) (hb : b ∈ B) (α : ℝ) (f : Fin b → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    (efNoise α (∑ x : Fin b, (p b x:ℂ)*f x) : ℂ) =
    ∑ y : Fin b, (p b y:ℂ)*∑ x : Fin b, (efCopy p α b y x:ℂ)*(f x*conj (f y)) := by
  let z := ∑ x : Fin b, (p b x:ℂ)*f x
  have he (y : Fin b) :
      ∑ x : Fin b, (efCopy p α b y x:ℂ)*(f x*conj (f y)) =
        (1-(α:ℂ))*z*conj (f y) + (α:ℂ) := by
    simp only [← mul_assoc,← sum_mul,ef_copy_sum]
    rw [add_mul,mul_assoc (α:ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,hf]
    simp [z]
  have hm : ∑ y : Fin b, (p b y:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,Fin.sum_univ_eq_sum_range (fun y => p b y),hp.mass b hb]
    norm_num
  have hz : conj z = ∑ y : Fin b, (p b y:ℂ)*conj (f y) := by
    simp [z]
  have h₁ : ∑ y : Fin b, (p b y:ℂ)*((1-(α:ℂ))*z*conj (f y)) =
      (1-(α:ℂ))*z*conj z := by
    simp_rw [mul_left_comm (↑(p b _):ℂ) ((1-(α:ℂ))*z)]
    rw [← mul_sum,← hz]
  simp only [he,mul_add,sum_add_distrib,h₁,← sum_mul,hm,one_mul]
  change (efNoise α z:ℂ) = _
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [efNoise]

lemma ef_noise_atom (hp : epfModel B p) (hb : b ∈ B) (n : ℕ) (α : ℝ) (t : ZMod N) :
    (efNoise α (efAtom p b n t):ℂ) =
      ∑ y : Fin b, (p b y:ℂ)*∑ x : Fin b, (efCopy p α b y x:ℂ)*
        stdAddChar (((↑(x.val*b^n):ZMod N)-(↑(y.val*b^n):ZMod N))*t) := by
  rw [efAtom,ef_noise_sum hp hb α _ (fun x => epf_char_norm _)]
  simp only [sub_eq_add_neg,add_mul,neg_mul,epf_char_conj,map_add_eq_mul]

end EFCopyAtom

section EFCopyProduct
open Finset AddChar ZMod ComplexConjugate
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {α : ℝ} {i u N : ℕ} [NeZero N]

lemma ef_major_expand (hp : epfModel B p) (α : ℝ) (i u : ℕ) (t : ZMod N) :
    (efMajor B p α i u t:ℂ) =
    ∑ y : epfWord (epfPlaces B i u), (epfProb p y:ℂ)*
      ∑ x : epfWord (epfPlaces B i u), (efProb p α y x:ℂ)*
        stdAddChar (((epfValue x:ZMod N)-(epfValue y:ZMod N))*t) := by
  let E := epfPlaces B i u
  rw [efMajor,Complex.ofReal_prod,← prod_attach,attach_eq_univ]
  have h₁ (k : E) := ef_noise_atom hp (epf_place_radix k.property) k.val.2 α t
  simp_rw [h₁]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib,epfProb,Complex.ofReal_prod,Fintype.prod_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,efProb,Complex.ofReal_prod]
  congr 1
  rw [epfValue,epfValue,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,sum_mul,epf_char_sum]

lemma ef_uni_square (h : ℕ) (t : ZMod N) :
    ((‖(efUni h N).fourier t‖^2:ℝ):ℂ) = (efUni h N).square.fourier t := by
  rw [epLaw.fourier_square,epLaw.fourier_neg,RCLike.norm_conj]

lemma ef_pair_sum (h : ℕ) (x y : ZMod N) :
    ∑ t, stdAddChar ((x-y)*t) * ((‖(efUni h N).fourier t‖^2:ℝ):ℂ) =
      (N:ℂ) * (efUni h N).square.w (y-x) := by
  let p := (efUni h N).square
  rw [← epf_hat_hat (fun z => p.w z) (y-x),neg_sub]
  change _ = ∑ t, p.fourier t * stdAddChar (t*(x-y))
  exact sum_congr rfl fun t _ => by rw [ef_uni_square,mul_comm (x-y),mul_comm]

noncomputable def efBallEnergy (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α : ℝ) (i u N h : ℕ)
    [NeZero N] := ∑ t : ZMod N, efMajor B p α i u t * ‖(efUni h N).fourier t‖^2

lemma ef_energy_eq (hp : epfModel B p) (α : ℝ) (i u N h : ℕ) [NeZero N] :
    efBallEnergy B p α i u N h =
      ∑ y : epfWord (epfPlaces B i u), epfProb p y *
        ∑ x : epfWord (epfPlaces B i u), efProb p α y x *
          (N * (efUni h N).square.w ((epfValue y:ZMod N)-(epfValue x:ZMod N))) := by
  apply Complex.ofReal_injective
  simp only [efBallEnergy,Complex.ofReal_sum,Complex.ofReal_mul,ef_major_expand hp,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,ef_pair_sum,Complex.ofReal_natCast]

end EFCopyProduct

section EFCopyBound
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {α c : ℝ} {i u l N h H : ℕ} [NeZero N]

lemma ef_uni_coincide (hN : 4*h ≤ N) {x y : ℕ} (hx : 4*x ≤ N) (hy : 4*y ≤ N)
    (hh : 0 < (efUni h N).square.w ((y:ZMod N)-(x:ZMod N))) :
    x < y+h ∧ y < x+h := by
  rw [epLaw.square,epLaw.mix_pos] at hh
  obtain ⟨a,b,ha,hb,he⟩ := hh
  obtain ⟨s,hs,hs'⟩ := epfGrid_pos _ _ ha
  obtain ⟨t,ht,ht'⟩ := epfGrid_pos _ _ (show 0 < (efUni h N).w (-b) from hb)
  rw [nsmul_eq_mul,mul_one] at hs' ht'
  have hu : ((y+t:ℕ):ZMod N) = ((x+s:ℕ):ZMod N) := by
    rw [Nat.cast_add,Nat.cast_add,ht',hs',sub_eq_iff_eq_add.mp he]
    abel
  have hc := congrArg ZMod.val hu
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : y+t < N),ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : x+s < N)] at hc
  omega

lemma ef_square_le (hh : 0 < h) (hN : h ≤ N) (t : ZMod N) :
    (efUni h N).square.w t ≤ 1/(h:ℝ) := by
  let q := efUni h N
  change (∑ x, q.w x * q.w (-(t-x))) ≤ _
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ef_uni_bound hN _) (q.nn x))).trans ?_
  rw [← sum_mul]
  change q.mass * _ ≤ _
  rw [ef_uni_mass hh,one_mul]

def efTube (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α : ℝ) (i u : ℕ) (c : ℝ) :=
  ∀ y : epfWord (epfPlaces B i u), ∀ S : Finset (epfWord (epfPlaces B i u)),
    (∀ x ∈ S, ∀ z ∈ S, epfValue x ≤ epfValue z + 2^i) →
    ∑ x ∈ S, efProb p α y x ≤ c

lemma ef_energy_bound (hp : efThin B p α) (hw : efWindow B H u l)
    (hc : efTube B p α (u-l) (u-H) c) :
    efBallEnergy B p α (u-l) (u-H) (2^u) (efBallWidth u l) ≤ c * (8*2^l) := by
  let E := epfPlaces B (u-l) (u-H)
  let h := efBallWidth u l
  let q := efUni h (2^u)
  have he (x : epfWord E) : 4*epfValue x ≤ 2^u := hw.small (epf_value_le hp.model x)
  have hh : 8*h = 2^(u-l) := ef_width_eq hw.room
  have hn := hh.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le u l))
  rw [ef_energy_eq hp.model]
  apply le_trans (b:=∑ y : epfWord E, epfProb p y*(c*(8*2^l)))
  · apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (epf_prob_nn hp.model y)
    let f (x : epfWord E) := q.square.w ((epfValue y:epfG u)-(epfValue x:epfG u))
    let S := univ.filter (fun x => 0 < f x)
    have hS (x : epfWord E) (hx : x ∈ S) : epfValue x < epfValue y+h ∧
        epfValue y < epfValue x+h := ef_uni_coincide (by omega : 4*h ≤ 2^u)
          (he x) (he y) (mem_filter.mp hx).2
    have hu := hc y S (fun x hx z hz => by have := hS x hx; have := hS z hz; omega)
    have ha (x : epfWord E) (_ : x ∈ univ) (hx : x ∉ S) :
        efProb p α y x * ((↑(2^u:ℕ):ℝ)*f x) = 0 := by
      have hh : ¬0 < f x := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [le_antisymm (le_of_not_gt hh) (q.square.nn _),mul_zero,mul_zero]
    rw [← sum_subset (subset_univ S) ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (8:ℝ)*2^l))
    rw [sum_mul]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg y x)
    have h₀ := ef_width_pos u l
    have hf : f x ≤ 1/(h:ℝ) := ef_square_le h₀ (ef_width_le u l) _
    refine (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans_eq ?_
    unfold h
    rw [Nat.cast_pow,Nat.cast_ofNat,ef_width_scaled hw.room]
    field_simp
  rw [← sum_mul,epf_prob_one hp.model,one_mul]

end EFCopyBound

section EFCopyRate
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {M : epqBase} {α q : ℝ} {H u l : ℕ}

noncomputable def efBudget (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (α : ℝ) (H u l : ℕ)
    (t : epfG u) :=
  efMajor B p α (u-l) (u-H) t * ‖(efUni (efBallWidth u l) (2^u)).fourier t‖^2

lemma ef_budget_nn (h : efThin B p α) (H u l : ℕ) (t : epfG u) :
    0 ≤ efBudget B p α H u l t := by
  have ha := h.pos
  have hh := sub_pos.mpr h.lt
  apply mul_nonneg _ (sq_nonneg _)
  exact prod_nonneg fun _ _ => add_nonneg (mul_nonneg hh.le (sq_nonneg _)) ha.le

lemma ef_rate_cost (hq : 1 < q) (hl : H ≤ l) (hu : l ≤ u) :
    Real.exp ((Real.log q / Real.log 2 - 1)*((↑(u-H):ℝ)-↑(u-l))*Real.log 2) * (2:ℝ)^l ≤
      2^H * q^l := by
  have hq' := zero_lt_one.trans hq
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^l),← Real.exp_add,
    ← Real.exp_log (by positivity : 0 < (2:ℝ)^H*q^l),Real.exp_le_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_sub (hl.trans hu),Nat.cast_sub hu]
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg (Real.log_pos hq).le (Nat.cast_nonneg H)) h₂.le,
    mul_nonneg (Real.log_pos hq).le (Nat.cast_nonneg H)]

lemma ef_rate (M : epqBase) (h : efThin M.B p α) (hq : 1 < q) (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u l : ℕ, efWindow M.B H u l →
      ∑ t, efBudget M.B p α H u l t ≤ C*q^l := by
  obtain ⟨C,hC,hC'⟩ := ef_project M h (div_pos (Real.log_pos hq) (Real.log_pos (by norm_num : (1:ℝ)<2)))
  refine ⟨C*8*2^H,by positivity,fun u l hw => ?_⟩
  have hh := hw.gap
  have hu := hw.room
  apply (ef_energy_bound h hw (hC' (u-l) (u-H) (by omega))).trans
  linarith only [mul_le_mul_of_nonneg_left
    (ef_rate_cost hq hh (by omega : l ≤ u)) (by positivity : 0 ≤ C*8)]

end EFCopyRate

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma epfRound_err (x : ℝ) : |x - epfRound x| ≤ 1/2 := by
  rw [epfRound,abs_le]
  exact ⟨by linarith only [Int.floor_le (x+1/2)],by linarith only [Int.lt_floor_add_one (x+1/2)]⟩

lemma epfRem_bound (b t : ℕ) (x : ℝ) : |epfRem b t x| ≤ 1/2 :=
  epfRound_err _

lemma epfDigit_bound (hb : 2 ≤ b) (n : ℕ) (x : ℝ) : |epfDigit b n x| ≤ b := by
  have hh : |(epfDigit b n x : ℝ)| ≤ (b:ℝ) := by
    have h1 := epfRound_err ((b:ℝ)^(n+1)*x)
    have h2 := epfRound_err ((b:ℝ)^n*x)
    have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) b)
    have he : (epfDigit b n x:ℝ) =
        b*((b:ℝ)^n*x-epfRound ((b:ℝ)^n*x)) -
          ((b:ℝ)^(n+1)*x-epfRound ((b:ℝ)^(n+1)*x)) := by
      rw [epfDigit]
      push_cast
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,Nat.abs_cast]
    linarith only [h1,h2',show (2:ℝ) ≤ b by exact_mod_cast hb]
  exact_mod_cast hh

lemma epfRem_sub (b t : ℕ) (x y : ℝ) :
    epfRem b t x - epfRem b t y =
      epfQ b t*(x-y) -
        ((epfRound (epfQ b t*x)-epfRound (epfQ b t*y):ℤ):ℝ) := by
  unfold epfRem
  push_cast
  ring

lemma epfDigit_transport (h : n ≤ m)
    (he : ∀ i, n ≤ i → i < m → epfDigit b i x = epfDigit b i y) :
    epfRound ((b:ℝ)^m*x) - epfRound ((b:ℝ)^m*y) =
      (b:ℤ)^(m-n)*(epfRound ((b:ℝ)^n*x)-epfRound ((b:ℝ)^n*y)) := by
  induction m,h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h0 := he m hm (Nat.lt_succ_self _)
    rw [epfDigit,epfDigit] at h0
    specialize ih (fun i hi hi' => he i hi (Nat.lt_succ_of_lt hi'))
    rw [Nat.succ_sub hm,pow_succ' (b:ℤ),mul_assoc (b:ℤ),← ih]
    linarith only [h0]

lemma epfRem_transport (hb : 2 ≤ b) (hu : u ≤ v)
    (he : ∀ i, u ≤ epfTime b i → epfTime b i < v → epfDigit b i x = epfDigit b i y) :
    (epfQ b v:ℝ)*(epfRem b u x-epfRem b u y) =
      (epfQ b u:ℝ)*(epfRem b v x-epfRem b v y) := by
  have ht := epfDigit_transport (epfQIdx_mono b hu)
    (fun i hi hi' => he i ((epfQIdx_le_time hb).mp hi) ((epfTime_lt_QIdx hb).mp hi'))
  have hq := epfQ_ratio_real b hu
  rw [epfRem_sub,epfRem_sub,epfQ_real b v,epfQ_real b u,ht]
  rw [epfQ_real b v,epfQ_real b u] at hq
  push_cast
  rw [hq]
  ring

lemma epfRem_close (hb : 2 ≤ b) (hu : u ≤ v)
    (he : ∀ i, u ≤ epfTime b i → epfTime b i < v → epfDigit b i x = epfDigit b i y) :
    (2:ℝ)^v*|epfRem b u x-epfRem b u y| ≤ epfQ b u := by
  apply (mul_le_mul_of_nonneg_right (epfQ_ge_real hb v) (abs_nonneg _)).trans
  rw [← Nat.abs_cast (R:=ℝ) (epfQ b v),← abs_mul,epfRem_transport hb hu he,
    abs_mul,Nat.abs_cast]
  have h1 : |epfRem b v x-epfRem b v y| ≤ 1 := by
    apply (abs_sub _ _).trans
    linarith only [epfRem_bound b v x,epfRem_bound b v y]
  exact mul_le_of_le_one_right (by positivity) h1

lemma epfDigit_approx (hb : 2 ≤ b) (hu : u ≤ v)
    (he : ∀ i, u ≤ epfTime b i → epfTime b i < v → epfDigit b i x = epfDigit b i y) :
    ∃ z : ℤ, (2:ℝ)^v * |epfQ b u * (x-y) - z| ≤ epfQ b u := by
  have hh := epfRem_close hb hu he
  rw [epfRem_sub] at hh
  exact ⟨_,hh⟩

lemma epfTrace_digit (hb : 2 ≤ b) (hB : b ∈ B)
    (h : epfTrace B u v x = epfTrace B u v y)
    (i : ℕ) (hi : u ≤ epfTime b i) (hi' : epfTime b i < v) :
    epfDigit b i x = epfDigit b i y := by
  have hp := (epfPlace_iff hb).mpr ⟨hB,hi,hi'⟩
  simpa only [epfTrace,hp,ite_true] using congrFun h (b,i)

lemma epfTrace_approx (hb : 2 ≤ b) (hB : b ∈ B) (hu : u ≤ v)
    (he : epfTrace B u v x = epfTrace B u v y) :
    ∃ z : ℤ, (2:ℝ)^v * |epfQ b u * (x-y) - z| ≤ epfQ b u :=
  epfDigit_approx hb hu (epfTrace_digit hb hB he)

end

section EFFlightWord
open Finset Filter
open scoped Classical

noncomputable def efStep (β : ℝ) (z : ℤ) := if z = 0 then 1 else β
noncomputable def efRun (β : ℝ) (b i u : ℕ) (x : ℝ) :=
  ∏ n ∈ Ico (epfQIdx b i) (epfQIdx b u), efStep β (epfDigit b n x)
noncomputable def efSymbols (b : ℕ) := Icc (-(b:ℤ)) (b:ℤ)
noncomputable def efCodes (b n : ℕ) := Fintype.piFinset (fun _ : Fin n => efSymbols b)
noncomputable def efCodeWt (β : ℝ) {n : ℕ} (f : Fin n → ℤ) := ∏ i, efStep β (f i)
noncomputable def efEncode (b a n : ℕ) (x : ℝ) (j : Fin n) := epfDigit b (a+j.val) x
noncomputable def efTransmit (b : ℕ) (z : ℤ) {n : ℕ} (f : Fin n → ℤ) :=
  (b:ℤ)^n*z + ∑ j : Fin n, (b:ℤ)^(n-(j.val+1))*f j

variable {b n i u l : ℕ} {β : ℝ}

lemma ef_step_nn (hb : 0 ≤ β) (z : ℤ) : 0 ≤ efStep β z := by
  unfold efStep
  split <;> positivity

lemma ef_step_le (hb : β ≤ 1) (z : ℤ) : efStep β z ≤ 1 := by
  unfold efStep
  split <;> simp [hb]

lemma ef_run_len (hb : 2 ≤ b) (hi : i ≤ u) : epfQIdx b u - epfQIdx b i ≤ u-i := by
  induction u,hi using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    rcases epfQIdx_succ hb u with h|h <;> omega

lemma ef_encoded (hb : 2 ≤ b) (a n : ℕ) (x : ℝ) : efEncode b a n x ∈ efCodes b n := by
  rw [efCodes,Fintype.mem_piFinset]
  exact fun j => mem_Icc.mpr (abs_le.mp (epfDigit_bound hb _ x))

lemma ef_code_wt (hi : i ≤ u) (b : ℕ) (x β : ℝ) :
    efCodeWt β (efEncode b (epfQIdx b i) (epfQIdx b u-epfQIdx b i) x) = efRun β b i u x := by
  let a := epfQIdx b i
  let n := epfQIdx b u - a
  let f (j : ℕ) := efStep β (epfDigit b (a+j) x)
  have he : a+n = epfQIdx b u := Nat.add_sub_of_le (epfQIdx_mono b hi)
  change ∏ j : Fin n, f j = ∏ j ∈ Ico a (epfQIdx b u), efStep β (epfDigit b j x)
  rw [Fin.prod_univ_eq_prod_range f,← he]
  exact prod_bij' (fun j _ => a+j) (fun j _ => j-a)
    (fun j hj => mem_Ico.mpr (by rw [mem_range] at hj; omega))
    (fun j hj => mem_range.mpr (by rw [mem_Ico] at hj; omega))
    (fun j _ => Nat.add_sub_cancel_left _ _)
    (fun j hj => Nat.add_sub_of_le (mem_Ico.mp hj).1)
    (fun _ _ => rfl)

lemma ef_transmit (b a n : ℕ) (x : ℝ) :
    efTransmit b (epfRound ((b:ℝ)^a*x)) (efEncode b a n x) = epfRound ((b:ℝ)^(a+n)*x) := by
  let f (j : ℕ) := (b:ℤ)^(n-j)*epfRound ((b:ℝ)^(a+j)*x)
  have he (j : Fin n) :
      (b:ℤ)^(n-(j.val+1))*efEncode b a n x j = f (j.val+1) - f j.val := by
    rw [efEncode,epfDigit,mul_sub]
    unfold f
    rw [← Nat.add_assoc a,← mul_assoc,← pow_succ,show n-(j.val+1)+1 = n-j.val by omega]
  rw [efTransmit]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j),sum_range_sub]
  simp [f]

lemma ef_code_end (hi : i ≤ u) (b : ℕ) (x : ℝ) :
    efTransmit b (epfRound ((epfQ b i:ℝ)*x))
      (efEncode b (epfQIdx b i) (epfQIdx b u-epfQIdx b i) x) =
        epfRound ((epfQ b u:ℝ)*x) := by
  rw [epfQ,epfQ,Nat.cast_pow,Nat.cast_pow,ef_transmit,
    Nat.add_sub_of_le (epfQIdx_mono b hi)]

end EFFlightWord

section EFFlightSum
open Finset Filter Topology
open scoped Classical

noncomputable def efFast : ℝ := 1001/1000
noncomputable def efList (b : ℕ) (β γ : ℝ) (l n : ℕ) :=
  (efCodes b n).filter (fun f => γ^l ≤ efCodeWt β f)

variable {b n i u l m : ℕ} {β γ : ℝ}

lemma ef_fast : 1 < efFast := by norm_num [efFast]
lemma ef_fast_pos : 0 < efFast := zero_lt_one.trans ef_fast

lemma ef_sym_size (b : ℕ) : (efSymbols b).card = 2*b+1 := by
  rw [efSymbols,Int.card_Icc]
  omega

lemma ef_sym_sum (b m : ℕ) (hb : 0 ≤ β) :
    ∑ i ∈ efSymbols b, (efStep β i)^m ≤ 1 + (2*b+1:ℝ)*β^m := by
  calc
    _ ≤ ∑ i ∈ efSymbols b, ((if i = 0 then (1:ℝ) else 0)+β^m) := by
      exact sum_le_sum fun i _ => by
        unfold efStep
        split <;> simp <;> positivity
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,ef_sym_size,sum_ite_eq']
      simp [efSymbols]

lemma ef_coding_sum (b n m : ℕ) (hb : 0 ≤ β) :
    ∑ f ∈ efCodes b n, (efCodeWt β f)^m ≤ (1+(2*b+1:ℝ)*β^m)^n := by
  have he := prod_univ_sum (fun _ : Fin n => efSymbols b)
    (fun (_ : Fin n) (i : ℤ) => (efStep β i)^m)
  simp only [prod_pow,prod_const,card_univ,Fintype.card_fin] at he
  rw [efCodes]
  unfold efCodeWt
  rw [← he]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg (ef_step_nn hb _) _)
    (ef_sym_sum b m hb) _

lemma ef_list_weight (hb : 0 < β) (hg : 0 < γ)
    (he : 1+(2*b+1:ℝ)*β^m ≤ efFast*γ^m) (hn : n ≤ l) :
    ((efList b β γ l n).card:ℝ) ≤ efFast^l := by
  let V := efList b β γ l n
  have h₁ : ∑ _ ∈ V, (γ^l)^m ≤ ∑ f ∈ efCodes b n, (efCodeWt β f)^m := by
    refine le_trans (b:=∑ f ∈ V, (efCodeWt β f)^m) (sum_le_sum
      (fun f hf => pow_le_pow_left₀ (by positivity) (mem_filter.mp hf).2 _)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => pow_nonneg (prod_nonneg fun _ _ => ef_step_nn hb.le _) _)
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : (1:ℝ) ≤ 1+(2*b+1:ℝ)*β^m := le_add_of_nonneg_right (by positivity)
  have hh := ((h₁.trans (ef_coding_sum b n m hb.le)).trans
    (pow_le_pow_right₀ h₂ hn)).trans (pow_le_pow_left₀ (by positivity) he l)
  rw [mul_pow,← pow_mul γ m l,mul_comm m l,pow_mul] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

lemma ef_choose_weight (b : ℕ) (hb : 0 < β) (hb' : β < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ n l : ℕ, n ≤ l →
      ((efList b β γ l n).card:ℝ) ≤ efFast^l := by
  have ht : Tendsto (fun m : ℕ => 1+(2*b+1:ℝ)*β^m) atTop (𝓝 1) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul
      (2*b+1:ℝ)).const_add 1)
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds ef_fast)).exists
  have hu : ∀ᶠ z : ℝ in 𝓝 1, 1+(2*b+1:ℝ)*β^m < efFast*z^m :=
    (show Continuous (fun z : ℝ => efFast*z^m) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hm))
  have hh : ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 := self_mem_nhdsWithin
  have he : ∀ᶠ z : ℝ in 𝓝 1, 0 < z := lt_mem_nhds zero_lt_one
  obtain ⟨γ,hγ,hg,hg'⟩ := (hh.and ((he.and hu).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨γ,hg,hγ,fun _ _ hl => ef_list_weight hb hg hg'.le hl⟩

end EFFlightSum

section EFFlightEnd
open Finset Filter
open scoped Classical

noncomputable def efIni (b l : ℕ) := ⌈(b:ℝ)*efFast^l+1⌉₊
noncomputable def efOut (b : ℕ) (β γ : ℝ) (l : ℕ) :=
  (range (l+1)).biUnion fun n =>
    (efSymbols (efIni b l) ×ˢ efList b β γ l n).image (fun z => efTransmit b z.1 z.2)

variable {b n i u l m : ℕ} {β γ x : ℝ}

lemma ef_start (hb : 2 ≤ b) (hx : |x| *2^i ≤ efFast^l) :
    epfRound ((epfQ b i:ℝ)*x) ∈ efSymbols (efIni b l) := by
  have he := (epfRound_err ((epfQ b i:ℝ)*x))
  have hh : |(epfQ b i:ℝ)*x| ≤ (b:ℝ)*efFast^l := by
    rw [abs_mul,Nat.abs_cast,mul_comm]
    exact (mul_le_mul_of_nonneg_left (epfQ_lt_real hb i).le (abs_nonneg x)).trans
      ((le_of_eq (mul_left_comm _ _ _)).trans (mul_le_mul_of_nonneg_left hx (by positivity)))
  have ht := Nat.le_ceil ((b:ℝ)*efFast^l+1)
  have hc : |(epfRound ((epfQ b i:ℝ)*x):ℝ)| ≤ efIni b l := by
    unfold efIni
    rw [abs_le] at he hh ⊢
    constructor <;> linarith
  apply mem_Icc.mpr
  rw [← abs_le]
  exact_mod_cast hc

lemma ef_out_mem (hb : 2 ≤ b) (hi : i ≤ u) (hl : u-i ≤ l) (hx : |x| *2^i ≤ efFast^l)
    (hg : γ^l ≤ efRun β b i u x) :
    epfRound ((epfQ b u:ℝ)*x) ∈ efOut b β γ l := by
  let n := epfQIdx b u - epfQIdx b i
  have hn := (ef_run_len hb hi).trans hl
  refine mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_iff.mpr hn),?_⟩
  let z := epfRound ((epfQ b i:ℝ)*x)
  let f := efEncode b (epfQIdx b i) n x
  have hh : f ∈ efList b β γ l n :=
    mem_filter.mpr ⟨ef_encoded hb _ _ _,by unfold f n; rwa [ef_code_wt hi]⟩
  exact mem_image.mpr ⟨(z,f),mem_product.mpr ⟨ef_start hb hx,hh⟩,ef_code_end hi _ _⟩

lemma ef_out_size (b : ℕ) (hb : 0 < β) (hb' : β < 1) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C ∧ ∀ l : ℕ,
      ((efOut b β γ l).card:ℝ) ≤ C*(efFast^3)^l := by
  obtain ⟨γ,hg,hg',hg''⟩ := ef_choose_weight b hb hb'
  refine ⟨γ,1000*(2*b+5),hg,hg',by positivity,fun l => ?_⟩
  have hu := ef_fast_pos
  have hh := one_le_pow₀ (n:=l) ef_fast.le
  have h₁ : ((efSymbols (efIni b l)).card:ℝ) ≤ (2*b+5:ℝ)*efFast^l := by
    rw [ef_sym_size]
    push_cast
    unfold efIni
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (b:ℝ)*efFast^l+1),hh]
  have h₂ : (l+1:ℝ) ≤ 1000*efFast^l := by
    have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) l
    rw [show (1:ℝ)+1/1000=efFast by norm_num [efFast]] at this
    linarith
  let V (n : ℕ) :=
    (efSymbols (efIni b l) ×ˢ efList b β γ l n).image (fun z => efTransmit b z.1 z.2)
  have he (n : ℕ) (hn : n ∈ range (l+1)) :
      ((V n).card:ℝ) ≤ (2*b+5:ℝ)*efFast^l * efFast^l := by
    have ha : (V n).card ≤ (efSymbols (efIni b l)).card * (efList b β γ l n).card :=
      card_image_le.trans_eq (card_product _ _)
    apply (Nat.cast_le.mpr ha).trans
    rw [Nat.cast_mul]
    exact mul_le_mul h₁ (hg'' n l (Nat.lt_succ_iff.mp (mem_range.mp hn)))
      (by positivity) (by positivity)
  have hs : ((efOut b β γ l).card:ℝ) ≤ ∑ n ∈ range (l+1), ((V n).card:ℝ) :=
    by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
  apply (hs.trans (sum_le_sum he)).trans
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  rw [← pow_mul,mul_comm 3 l,pow_mul]
  ring

end EFFlightEnd

section EFFlightPair
open Finset Filter
open scoped Classical

variable {a b s t L : ℕ}

def efRad (a b : ℕ) (i : Fin 2) := if i=0 then a else b

lemma ef_rad {B : Finset ℕ} {p : ℕ → ℕ → ℝ} (hp : epfModel B p)
    (ha : a ∈ B) (hb : b ∈ B) (he : a ≠ b) : epIndependentRadices (efRad a b) := by
  have hh (i : Fin 2) : efRad a b i ∈ B := by unfold efRad; split <;> assumption
  refine ⟨fun i => hp.radix _ (hh i),fun i j hij =>
    hp.independent _ (hh i) _ (hh j) ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [efRad,Ne.symm he]

lemma ef_quo_bound (ha : 2 ≤ a) (ht : t ≤ L) :
    etQuo L a t (epfQ a (L-t)) ≤ a^2 := by
  have hh := Nat.mul_le_mul_right a (et_index_pow ha t).1
  apply le_of_mul_le_mul_right _ (show 0 < epwPower a L from epfQ_pos ha L)
  rw [et_quo_eq (A:=epfQ a (L-t)) ha ht (dvd_refl _),pow_succ]
  refine (Nat.mul_le_mul (epfQ_lt ha _).le hh).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left _ (epw_power_lo ha L))
  rw [show (2:ℕ)^L = 2^(L-t)*2^t by rw [← pow_add,Nat.sub_add_cancel ht]]
  exact le_of_eq (by ring)

lemma ef_quo_nonzero (ha : 2 ≤ a) (ht : t ≤ L) :
    etQuo L a t (epfQ a (L-t)) ≠ 0 := by
  intro he
  have hh := et_quo_eq (A:=epfQ a (L-t)) ha ht (dvd_refl _)
  rw [he,zero_mul] at hh
  have := epfQ_pos ha (L-t)
  exact (by positivity : 0 < epfQ a (L-t)*a^(epIndex a t+1)).ne hh

lemma ef_node_low (ha : 2 ≤ a) (ht : t ≤ L) :
    1 ≤ (a:ℝ)*|etNode L a (etQuo L a t (epfQ a (L-t)))| := by
  have hh := et_node_lower ha L (ef_quo_nonzero ha ht)
  simpa only [show etNode L a 0 = 0 by simp [etNode],sub_zero] using hh

lemma ef_top_round (ha : 2 ≤ a) (s : ℕ) (x : ℝ) :
    (2:ℝ)^s * |x| ≤ |(epfRound (epfQ a s*x):ℝ)|+1/2 := by
  have h₁ := mul_le_mul_of_nonneg_right (epfQ_ge_real ha s) (abs_nonneg x)
  rw [← Nat.abs_cast (R:=ℝ) (epfQ a s),← abs_mul] at h₁
  have hh := abs_sub_le (epfQ a s*x) (epfRound (epfQ a s*x)) 0
  rw [sub_zero,sub_zero] at hh
  linarith only [h₁,hh,epfRound_err (epfQ a s*x)]

lemma ef_top_residual (ha : 2 ≤ a) (hb : 2 ≤ b) (s : ℕ) (x : ℝ) :
    |((epfQ a s:ℝ)/2^s)*(epfRound (epfQ b s*x):ℝ) -
      ((epfQ b s:ℝ)/2^s)*(epfRound (epfQ a s*x):ℝ)| ≤ (a:ℝ)+b := by
  let A := (epfQ a s:ℝ)
  let B := (epfQ b s:ℝ)
  have he := mul_le_mul_of_nonneg_left (epfRound_err (B*x)) (show 0 ≤ A by unfold A; positivity)
  have he' := mul_le_mul_of_nonneg_left (epfRound_err (A*x)) (show 0 ≤ B by unfold B; positivity)
  have ht := epfQ_lt_real ha s
  have ht' := epfQ_lt_real hb s
  unfold A B at *
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^s),div_le_iff₀ (by positivity),abs_le]
  rw [← Nat.abs_cast (R:=ℝ) (epfQ a s),← abs_mul,abs_le] at he
  rw [← Nat.abs_cast (R:=ℝ) (epfQ b s),← abs_mul,abs_le] at he'
  simp only [Nat.abs_cast] at he he'
  constructor <;> linarith

end EFFlightPair

section EFFlightCross
open Finset Filter
open scoped Classical

abbrev efEntry := (ℤ × ℤ) × ℕ × ℕ
noncomputable def efTest (a b L : ℕ) (z : efEntry) (i : Fin 2) (_ : Fin 1) :=
  if i=0 then (z.1.2:ℝ)*etNode L a z.2.1 else -(z.1.1:ℝ)*etNode L b z.2.2
noncomputable def efBank (a b L : ℕ) (U V : Finset ℤ) :=
  ((U ×ˢ V) ×ˢ (range (a^2+1) ×ˢ range (b^2+1))).image (efTest a b L)
noncomputable def efTop (a b L t : ℕ) (x : ℝ) : efEntry :=
  ((epfRound (epfQ a (L-t)*x),epfRound (epfQ b (L-t)*x)),
     etQuo L a t (epfQ a (L-t)),etQuo L b t (epfQ b (L-t)))

variable {a b s t L N : ℕ} {M x : ℝ} {U V : Finset ℤ}

lemma ef_bank_size (a b L : ℕ) (U V : Finset ℤ) :
    (efBank a b L U V).card ≤ (U.card*V.card)*((a^2+1)*(b^2+1)) :=
  card_image_le.trans_eq (by simp only [card_product,card_range])

lemma ef_top_mem (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : t ≤ L)
    (hu : epfRound (epfQ a (L-t)*x) ∈ U) (hv : epfRound (epfQ b (L-t)*x) ∈ V) :
    efTest a b L (efTop a b L t x) ∈ efBank a b L U V :=
  mem_image_of_mem _ (mem_product.mpr ⟨mem_product.mpr ⟨hu,hv⟩,
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (ef_quo_bound ha ht)),
      mem_range.mpr (Nat.lt_succ_iff.mpr (ef_quo_bound hb ht))⟩⟩)

lemma ef_top_small (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : t ≤ L) (x : ℝ) :
    ‖epMix (efRad a b) (efTest a b L (efTop a b L t x)) t‖ ≤ (a:ℝ)+b := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have h₁ := et_node_eval (A:=epfQ a (L-t)) ha ht (dvd_refl _)
  have h₂ := et_node_eval (A:=epfQ b (L-t)) hb ht (dvd_refl _)
  have he := ef_top_residual ha hb (L-t) x
  rw [← h₁,← h₂] at he
  simp only [epMix,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,efRad,
    efTest,efTop,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,Real.norm_eq_abs]
  exact (le_of_eq (congrArg (fun x : ℝ => |x|) (by ring))).trans he

lemma ef_top_apart (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : t ≤ L)
    (hu : epfRound (epfQ a (L-t)*x) ∈ U) (hv : epfRound (epfQ b (L-t)*x) ∈ V)
    (hp : epApart (efRad a b) (efBank a b L U V) ((a:ℝ)+b) M N t) :
    (2:ℝ)^(L-t) * |x| ≤ a^2*((a:ℝ)+b)*(epExCost M*N)^2+1/2 := by
  have hh := hp _ (ef_top_mem ha hb ht hu hv) (ef_top_small ha hb ht x) 0
  rw [Fintype.card_fin] at hh
  have hl := (norm_le_pi_norm _ 0).trans hh
  simp only [efTest,efTop,ite_true,efRad,Real.norm_eq_abs,abs_mul] at hl
  have hc := mul_le_mul_of_nonneg_left (ef_node_low ha ht)
    (abs_nonneg (epfRound (epfQ b (L-t)*x):ℝ))
  have hs := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) a)
  linarith only [ef_top_round hb (L-t) x,hc,hs]

end EFFlightCross

section EFFlightGrowth
open Finset Filter

noncomputable def efMid : ℝ := 3/2
noncomputable def efProg : ℝ := 11/10
noncomputable def efRareRate : ℝ := 99/100
noncomputable def efN (l : ℕ) := ⌈efProg^l⌉₊

lemma ef_mid : 1 < efMid := by norm_num [efMid]
lemma ef_prog : 1 < efProg := by norm_num [efProg]
lemma ef_rare : 0 < efRareRate ∧ efRareRate < 1 := by norm_num [efRareRate]

lemma ef_compare {a b : ℝ} (ha : 0 < a) (hb : a < b) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C*a^l < b^l := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C ((one_lt_div ha).mpr hb)
  filter_upwards [eventually_ge_atTop N] with l hl
  have he := hN.trans_le (pow_le_pow_right₀ ((one_lt_div ha).mpr hb).le hl)
  rwa [div_pow,lt_div_iff₀ (by positivity)] at he

lemma ef_N (l : ℕ) : 0 < efN l ∧ efProg^l ≤ (efN l:ℝ) ∧ (efN l:ℝ) ≤ 2*efProg^l := by
  have h := one_le_pow₀ (n:=l) ef_prog.le
  unfold efN
  exact ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le h),Nat.le_ceil _,
    by linarith only [h,Nat.ceil_lt_add_one (zero_le_one.trans h)]⟩

end EFFlightGrowth

section EFFlightScale
open Finset Filter

lemma ef_low_thresh (a b H : ℕ) (M : ℝ) :
    ∀ᶠ l : ℕ in atTop, ((a:ℝ)^2*(a+b)*(epExCost M*efN l)^2+1/2)*2^H < efMid^l := by
  let C := (a:ℝ)^2*(a+b)*(epExCost M)^2
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [ef_compare (by have := ef_prog; positivity : 0 < efProg^2)
    (by norm_num [efProg,efMid] : efProg^2 < efMid) ((4*C+1)*2^H)] with l hl
  have hh := ef_N l
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hh.2.2 2
  have hv := one_le_pow₀ (n:=l) ef_prog.le
  rw [← pow_mul,mul_comm 2 l,pow_mul] at hl
  rw [mul_pow,← mul_assoc]
  apply lt_of_le_of_lt _ hl
  rw [mul_right_comm _ ((2:ℝ)^H)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change C * _ + _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hu hc,one_le_pow₀ (n:=2) hv]

lemma ef_banks (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C * (efFast^3)^l * (efFast^3)^l ≤ efRareRate^l/2 * (efN l:ℝ) := by
  filter_upwards [ef_compare (by have := ef_fast_pos; positivity : 0 < efFast^3*efFast^3)
    (by norm_num [efFast,efRareRate,efProg] : efFast^3*efFast^3 < efRareRate*efProg)
    (2*C)] with l hl
  have := ef_rare.1
  rw [mul_pow,mul_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (ef_N l).2.1 (by positivity : 0 ≤ efRareRate^l)]

end EFFlightScale

section EFFlightRare
open Finset Filter
open scoped Classical

def efCollision (a b H l : ℕ) (U V : Finset ℤ) (u : ℕ) :=
  H ≤ u ∧ ∃ x : ℝ, efMid^l ≤ |x| * 2^u ∧
    epfRound ((epfQ a (u-H):ℝ)*x) ∈ U ∧ epfRound ((epfQ b (u-H):ℝ)*x) ∈ V

variable {a b H l : ℕ} {M : ℝ} {U V : Finset ℤ}

lemma ef_hit_rare (ha : 2 ≤ a) (hb : 2 ≤ b) (hM : 1 < M)
    (h : ℕ) (z : Fin 2 → ℤ) (hz : epSpread (efRad a b) (epWave (efRad a b) (efN l) h z) M)
    (hs : ((a:ℝ)^2*(a+b)*(epExCost M*efN l)^2+1/2)*2^H < efMid^l)
    (hc : (↑((U.card*V.card)*((a^2+1)*(b^2+1))*epWaveCost (Fin 2):ℕ):ℝ)
        ≤ efRareRate^l/2 * (efN l:ℝ)) :
    ebRare (efCollision a b H l U V) (efRareRate^l) := by
  have hn := (ef_N l).1
  have hi (i : Fin 2) : 1 < efRad a b i := by unfold efRad; split <;> omega
  filter_upwards [et_prog_most hn (pow_pos ef_rare.1 l) hc h 0] with X hX i
  let L := i+X-1-H
  let Z := efBank a b L U V
  obtain ⟨W,hw,hw'⟩ := hX (epApart (efRad a b) Z ((a:ℝ)+b) M (efN l)) (fun s =>
    (epApart_bad hi (zero_lt_one.trans hM) (by positivity) hn hz s Z).trans
      (Nat.mul_le_mul_right _ (ef_bank_size a b L U V)))
  refine le_trans (Nat.cast_le.mpr ?_) hw
  apply card_le_card_of_injOn (fun u => i+X-1-u)
  · intro u hu
    obtain ⟨hu,hh,x,hx,hx₁,hx₂⟩ := ea_mem.mp hu
    rw [mem_Ico] at hu
    let t := i+X-1-u
    have ht : t ≤ L := by unfold t L; omega
    by_contra ht'
    have h₁ := (hw' t (by unfold t; omega) ht').2
    rw [show u-H = L-t by unfold L t; omega] at hx₁ hx₂
    have h₂ := ef_top_apart ha hb ht hx₁ hx₂ h₁
    have h₃ := (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (2:ℝ)^H)).trans_lt hs
    rw [mul_right_comm,← pow_add,show L-t+H=u by unfold L t; omega,mul_comm (2^u:ℝ)] at h₃
    exact h₃.not_ge hx
  · intro u hu v hv he
    have := mem_Ico.mp (ea_mem.mp hu).1
    have := mem_Ico.mp (ea_mem.mp hv).1
    dsimp at he
    omega

lemma ef_collisions {B : Finset ℕ} {p : ℕ → ℕ → ℝ} (hp : epfModel B p)
    (ha : a ∈ B) (hb : b ∈ B) (he : a ≠ b) (H : ℕ)
    (U V : ℕ → Finset ℤ) {C D : ℝ} (hd : 0 < D)
    (hu : ∀ l : ℕ, ((U l).card:ℝ) ≤ C*(efFast^3)^l)
    (hv : ∀ l : ℕ, ((V l).card:ℝ) ≤ D*(efFast^3)^l) :
    ∀ᶠ l : ℕ in atTop, ebRare (efCollision a b H l (U l) (V l)) (efRareRate^l) := by
  obtain ⟨M,hM,hM'⟩ := epPhases_wave (ef_rad hp ha hb he)
  let A := (↑((a^2+1)*(b^2+1)*epWaveCost (Fin 2):ℕ):ℝ)
  filter_upwards [ef_low_thresh a b H M,ef_banks (C*D*A)] with l hl hl'
  obtain ⟨h,z,hz⟩ := hM' _ (ef_N l).1
  refine ef_hit_rare (hp.radix a ha) (hp.radix b hb) hM h z hz hl (le_trans ?_ hl')
  have := ef_fast_pos
  rw [Nat.mul_assoc ((U l).card*(V l).card),Nat.cast_mul,Nat.cast_mul]
  have hc : 0 ≤ C*(efFast^3)^l := (Nat.cast_nonneg _).trans (hu l)
  have hh := mul_le_mul (hu l) (hv l) (by positivity) hc
  change _ * A ≤ _
  exact (mul_le_mul_of_nonneg_right hh (by unfold A; positivity : 0 ≤ A)).trans_eq (by ring)

end EFFlightRare

section EFFlightActive
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {β : ℝ} {a b : ℕ}

def efFlying (a b H u l : ℕ) (β γ : ℝ) :=
  ∀ x : ℝ, efMid^l ≤ |x| * 2^u → |x| * 2^(u-l) ≤ efFast^l →
    efRun β a (u-l) (u-H) x ≤ γ^l ∨ efRun β b (u-l) (u-H) x ≤ γ^l

lemma ef_pair (hp : epfModel B p) : ∃ a ∈ B, ∃ b ∈ B, a ≠ b := by
  have hg := hp.gcd
  have hn : B.Nonempty := by
    by_contra! h
    simp [h] at hg
  obtain ⟨a,ha⟩ := hn
  have ha' := hp.radix _ ha
  refine ⟨a,ha,?_⟩
  by_contra! h
  have he : B = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun b hb => (h b hb).symm⟩
  simp [he] at hg
  omega

lemma ef_flying (hp : epfModel B p) (ha : a ∈ B) (hb : b ∈ B) (he : a ≠ b)
    (H : ℕ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ᶠ l : ℕ in atTop,
      ebRare (fun u => 3*l+6 ≤ u ∧ ¬efFlying a b H u l β γ) (efRareRate^l) := by
  obtain ⟨γ,C,hg,hg',_,hu⟩ := ef_out_size a hβ hβ'
  obtain ⟨η,D,hη,hη',hD,hv⟩ := ef_out_size b hβ hβ'
  let U := efOut a β γ
  let V := efOut b β η
  refine ⟨max γ η,lt_max_of_lt_left hg,max_lt hg' hη',?_⟩
  filter_upwards [eventually_ge_atTop H,ef_collisions hp ha hb he H U V hD hu hv] with l hl h'
  refine h'.mono (fun u h => ?_) le_rfl
  obtain ⟨hu,hf⟩ := h
  unfold efFlying at hf
  push Not at hf
  obtain ⟨x,hx,hx',h₁,h₂⟩ := hf
  refine ⟨by omega,x,hx,ef_out_mem (hp.radix a ha) (by omega) (by omega) hx' ?_,
    ef_out_mem (hp.radix b hb) (by omega) (by omega) hx' ?_⟩
  · exact (pow_le_pow_left₀ hg.le (le_max_left _ _) _).trans h₁.le
  · exact (pow_le_pow_left₀ hη.le (le_max_right _ _) _).trans h₂.le

end EFFlightActive

section EPFWrap
open Finset Filter Topology
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j m N : ℕ} {f g : ℤ → ℝ}

structure epfCyclic (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (i N m : ℕ) (G : ℕ → epfG m → ℝ) : Prop where
  nn : ∀ j, ∀ x, 0 ≤ G j x
  zero : G i 0 = 0
  con : ∀ j u, i ≤ j → j ≤ u → u ≤ N → G j = epfCon B p j u (G u)

def epfTrials (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (i : ℕ) (A : ℕ → ℝ) : Prop :=
  ∀ N ≥ i, ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ m ≥ L,
    ∃ G : ℕ → epfG m → ℝ, epfCyclic B p i N m G ∧
      ∀ j ≤ N, |epfMean j (G i) - A j| ≤ ε * A j

noncomputable def epfWrap (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (g : ℤ → ℝ) (N m j : ℕ) : epfG m → ℝ :=
  epfCon B p j N fun x => g x.valMinAbs

def epfConvRel (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (i N : ℕ) (f g : ℤ → ℝ) : Prop :=
  ∀ s, f s = ∑ w : epfWord (epfPlaces B i N), epfProb p w * g (s - epfValue w)

lemma epf_wrap_agree (hb : epfModel B p) (h : epfConvRel B p i N f g)
    (hm : 4*(∑ b ∈ B, b)*2^N < 2^m) {x : epfG m} (hx : 4*x.valMinAbs.natAbs ≤ 2^m) :
    epfWrap B p g N m i x = f x.valMinAbs := by
  rw [h]
  apply sum_congr rfl
  intro w _
  have hv := epf_value_le hb w
  have he : (x - ↑(epfValue w)).valMinAbs = x.valMinAbs - epfValue w := by
    have hh : 2 * (x.valMinAbs - (epfValue w:ℤ)).natAbs < 2^m := by
      rw [mul_assoc] at hm
      omega
    simpa only [Int.cast_sub,Int.cast_natCast,ZMod.coe_valMinAbs] using
      epf_lift_int (M:=2^m) _ hh
  simp only [he]

lemma epf_wrap_cyclic (hb : epfModel B p) (hz : f 0 = 0)
    (hg : ∀ s, 0 ≤ g s) (h : epfConvRel B p i N f g)
    (hm : 4*(∑ b ∈ B, b)*2^N < 2^m) : epfCyclic B p i N m (epfWrap B p g N m) := by
  refine ⟨fun j => epf_con_nn hb _ _ fun _ => hg _,?_,?_⟩
  · rw [epf_wrap_agree hb h hm (by simp),ZMod.valMinAbs_zero,hz]
  · exact fun j u _ hj hu => epf_con_split hb hj hu _

lemma epf_wrap_growth (hb : epfModel B p) (hf : epfProfile B p i f)
    (hg : ∀ s, 0 ≤ g s) (h : epfConvRel B p i N f g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (x : epfG m),
      |epfWrap B p g N m i x - f x.valMinAbs| ≤ C * 2^m := by
  obtain ⟨w,hw,hp⟩ := epf_prob_zero hb i N
  obtain ⟨D,hD⟩ := hf.2.2.2.1 2 one_lt_two
  refine ⟨max 1 (max D (D/epfProb p w)),le_max_left _ _,fun m x => ?_⟩
  have hm (x : epfG m) : x.valMinAbs.natAbs < 2^m := by
    have hh := ZMod.natAbs_valMinAbs_le x
    have hp : 0 < (2:ℕ)^m := by positivity
    omega
  have hh (s : ℤ) : epfProb p w * g s ≤ f s := by
    rw [h]
    have h' := single_le_sum (f:=fun y : epfWord (epfPlaces B i N) =>
      epfProb p y * g (s-epfValue y)) (fun y _ => mul_nonneg (epf_prob_nn hb y) (hg _))
      (mem_univ w)
    simpa only [hw,Nat.cast_zero,sub_zero] using h'
  have hg' (x : epfG m) : g x.valMinAbs ≤ D/epfProb p w * 2^m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact (hh _).trans (hD m _ (hm x))
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (hf.1 _)).trans ((epf_con_le hb i N hg' x).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)))
  · exact (sub_le_self _ (epf_con_nn hb i N (fun x : epfG m => hg x.valMinAbs) x)).trans
      ((hD m _ (hm x)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))

end EPFWrap

section EPFTrials
open Finset Filter Topology
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j m N : ℕ} {f g : ℤ → ℝ}

lemma epf_mean_tail (h : j+6 ≤ m) {F G : epfG m → ℝ} {C : ℝ} (hc : 1 ≤ C)
    (hfg : ∀ x, |F x - G x| ≤ C * 2^m)
    (he : ∀ x : epfG m, 4*x.valMinAbs.natAbs ≤ 2^m → F x = G x) :
    |epfMean j F - epfMean j G| ≤ 2^40 * C * ((2:ℝ)^(j+6))^3 / ((2:ℝ)^m)^2 := by
  let U := (2:ℝ)^(j+6)
  let V := (2:ℝ)^m
  have hp := zero_lt_one.trans_le hc
  have hu : 0 < U := by dsimp [U]; positivity
  have hv : 0 < V := by dsimp [V]; positivity
  simp only [epfMean,epLaw.E,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : epfG m,
    (2:ℝ)^40 * C * U^3 / V^3) ?_ ?_)
  · apply sum_le_sum
    intro x _
    by_cases hx : 4*x.valMinAbs.natAbs ≤ 2^m
    · rw [he x hx,sub_self,mul_zero,abs_zero]
      positivity
    have hh : V ≤ 4 * epfLen x := by
      unfold epfLen
      dsimp [V]
      exact_mod_cast (lt_of_not_ge hx).le
    have hh' : V/4 ≤ U + epfLen x := by linarith
    have hb : epfEnv U x ≤ U^3/(V/4)^4 := by
      rw [epf_env_eq hu]
      gcongr
    rw [abs_mul,abs_of_nonneg (epLaw.nn _ _)]
    refine (mul_le_mul ((epf_mean_bounds h x).2.trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (hfg x) (abs_nonneg _) (by positivity)).trans ?_
    change _ * (C * V) ≤ _
    exact le_of_eq (by field_simp; ring)
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    change V * _ ≤ _ * U^3 / V^2
    exact le_of_eq (by field_simp)

lemma epf_wrap_limit (hb : epfModel B p) (hf : epfProfile B p i f)
    (hg : ∀ s, 0 ≤ g s) (h : epfConvRel B p i N f g) (j : ℕ) :
    Tendsto (fun m => epfMean j (epfWrap B p g N m i) - epfSm f j m) atTop (𝓝 0) := by
  obtain ⟨C,hC,h'⟩ := epf_wrap_growth hb hf hg h
  have hh : Tendsto (fun m : ℕ => 2^40 * C * ((2:ℝ)^(j+6))^3 / ((2:ℝ)^m)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simp_rw [← pow_mul, mul_comm _ (2:ℕ),pow_mul]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [eventually_ge_atTop (j+6),eventually_ge_atTop (4*(∑ b ∈ B,b)*2^N)]
    with m hm he
  rw [epfSm,if_pos hm]
  exact epf_mean_tail hm hC (h' m)
    (fun x hx => epf_wrap_agree hb h (he.trans_lt Nat.lt_two_pow_self) hx)

lemma epf_trials_of_profile (hb : epfModel B p) (hf : epfProfile B p i f) :
    ∃ A, epfMeans A ∧ epfTrials B p i A := by
  obtain ⟨A,φ,ha,hφ,ht⟩ := epf_sm_compact hf
  refine ⟨A,ha,fun N hN ε hε L => ?_⟩
  obtain ⟨g,hg,h⟩ := hf.2.2.2.2 N hN
  have hh (j : ℕ) : Tendsto (fun n => epfMean j (epfWrap B p g N (φ n) i)) atTop (𝓝 (A j)) := by
    have h' := (epf_wrap_limit hb hf hg h j).comp hφ.tendsto_atTop
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using h'.add (ht j)
  have he : ∀ᶠ n in atTop, ∀ j ∈ range (N+1),
      |epfMean j (epfWrap B p g N (φ n) i) - A j| ≤ ε * A j := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [Metric.tendsto_nhds.mp (hh j) (ε * A j) (mul_pos hε (ha.pos j))]
      with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  obtain ⟨n,hl,hm,hn⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop L)).and
    ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (4*(∑ b ∈ B,b)*2^N))).and he)).exists
  exact ⟨φ n,hl,epfWrap B p g N (φ n),
    epf_wrap_cyclic hb hf.2.1 hg h (hm.trans_lt Nat.lt_two_pow_self),
    fun j hj => hn j (mem_range.mpr (by omega))⟩

end EPFTrials

section EPFBudget
open Finset Filter Topology
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j m N M : ℕ} [NeZero M] {G : ℕ → epfG m → ℝ}

noncomputable def epfBudget (U : ℝ) (F : ZMod M → ℝ) := ∑ x, epfEnv U x * F x

lemma epf_env_mono {U V : ℝ} (hu : 0 < U) (hv : U ≤ V) (x : ZMod M) :
    epfEnv U x ≤ (V/U) * epfEnv V x := by
  have hw := epf_wt_mono (one_div_le_one_div_of_le hu hv) x
  have hp := hu.trans_le hv
  have ht := epf_wt_pos (one_div_pos.mpr hp).le x
  have hs := ht.trans_le hw
  rw [epfEnv,epfEnv]
  field_simp
  gcongr

lemma epf_mean_budget (h : j+6 ≤ m) {F : epfG m → ℝ} (hf : ∀ s, 0 ≤ F s) :
    epfBudget (2^j) F ≤ 2^36 * epfMean j F := by
  simp only [epfBudget,epfMean,epLaw.E,mul_sum,← mul_assoc]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (hf x)
  have he := epf_env_mono (by positivity : 0 < (2:ℝ)^j)
    (pow_le_pow_right₀ one_le_two (Nat.le_add_right j 6)) x
  rw [show (2:ℝ)^(j+6)/2^j = 2^6 by rw [pow_add,mul_div_cancel_left₀ _ (by positivity)]] at he
  linarith [(epf_mean_bounds h x).1]

lemma epf_budget_shift {U C : ℝ} (hu : 0 < U) {F : ZMod M → ℝ} (hf : ∀ s, 0 ≤ F s)
    {z : ZMod M} (hz : epfLen z ≤ C * U) :
    epfBudget U F ≤ (1+C)^4 * epfBudget U (fun x => F (x-z)) := by
  simp only [epfBudget,mul_sum]
  have he := Fintype.sum_equiv (Equiv.addRight z)
    (fun x => (1+C)^4 * (epfEnv U (x+z) * F x))
    (fun x => (1+C)^4 * (epfEnv U x * F (x-z))) (by intro x; simp)
  rw [← he]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (epf_env_close hu (by simpa [epf_len_neg] using hz)) (hf _)

lemma epf_budget_con (hb : epfModel B p) {F : ZMod M → ℝ} (hf : ∀ s, 0 ≤ F s) (i j : ℕ) :
    epfBudget (2^j) F ≤ (1+∑ b ∈ B,(b:ℝ))^4 * epfBudget (2^j) (epfCon B p i j F) := by
  let C := ∑ b ∈ B,(b:ℝ)
  have hh (w : epfWord (epfPlaces B i j)) :
      epfBudget (2^j) F ≤ (1+C)^4 *
        epfBudget (2^j) (fun x : ZMod M => F (x-↑(epfValue w))) := by
    apply epf_budget_shift (by positivity) hf
    exact (epf_len_cast _).trans (by dsimp [C]; rw [← Nat.cast_sum]; exact_mod_cast epf_value_le hb w)
  have h := sum_le_sum (s:=univ) (fun w _ => mul_le_mul_of_nonneg_left (hh w)
    (epf_prob_nn hb w))
  rw [← sum_mul,epf_prob_one hb,one_mul] at h
  refine h.trans (le_of_eq ?_)
  simp only [epfBudget,epfCon,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => by dsimp [C]; ring

lemma epf_cyclic_budget (hb : epfModel B p) (hc : epfCyclic B p i N m G)
    (hj : i ≤ j) (hn : j ≤ N) (hm : j+6 ≤ m) :
    epfBudget (2^j) (G j) ≤ (1+∑ b ∈ B,(b:ℝ))^4 * (2^36 * epfMean j (G i)) := by
  have h := epf_budget_con hb (hc.nn j) i j
  rw [← hc.con i j le_rfl hj hn] at h
  exact h.trans (mul_le_mul_of_nonneg_left (epf_mean_budget hm (hc.nn i)) (by positivity))

end EPFBudget

section EPFPair
open Finset AddChar ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {j m s : ℕ}

noncomputable def epfPair (F : ZMod M → ℝ) (W : ZMod M → ℂ) : ℂ :=
  ∑ x, (F x:ℂ) * epfCoeff W x

lemma epf_pair_sum (F : ZMod M → ℝ) (W : ZMod M → ℂ) :
    ∑ t, epfFT F t * W (-t) = M * epfPair F W := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [epfPair,epfCoeff,epfFT,epfHat,sum_mul,mul_sum,← mul_div_assoc,
    mul_div_cancel₀ _ hm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Equiv.neg _)
  intro t
  simp [mul_comm,mul_left_comm,mul_assoc]

lemma epf_pair_sub (F : ZMod M → ℝ) (V W : ZMod M → ℂ) :
    epfPair F (fun t => V t - W t) = epfPair F V - epfPair F W := by
  simp only [epfPair,epfCoeff,epf_hat_sub,sub_div,mul_sub,sum_sub_distrib]

lemma epf_pair_mean (F : epfG m → ℝ) (j : ℕ) :
    epfPair F (epfRoot (2^(m-(j+6)))) = epfMean j F := by
  change epfPair F (epfHat (fun x => ((epfRootLaw (2^(m-(j+6))) (2^m)).w x:ℂ))) = _
  simp only [epfPair,epfRoot,epLaw.fourier,epf_coeff_hat,epfMean,epLaw.E,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]

lemma epf_coeff_one (x : ZMod M) :
    epfCoeff (fun _ => 1) x = if x=0 then (1:ℂ) else 0 := by
  have he : (fun _ : ZMod M => (1:ℂ)) =
      epfHat (fun y => if y=0 then (1:ℂ) else 0) := by
    funext y
    simp [epfHat]
  rw [he,epf_coeff_hat]

lemma epf_pair_one (F : ZMod M → ℝ) : epfPair F (fun _ => 1) = F 0 := by
  simp [epfPair,epf_coeff_one]

lemma epf_pair_norm {F : ZMod M → ℝ} (hf : ∀ s, 0 ≤ F s) {W : ZMod M → ℂ} {U C : ℝ}
    (h : ∀ x, ‖epfCoeff W x‖ ≤ C * epfEnv U x) :
    ‖epfPair F W‖ ≤ C * epfBudget U F := by
  refine (norm_sum_le _ _).trans ?_
  rw [epfBudget,mul_sum]
  apply sum_le_sum
  intro x _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hf _),mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (hf x)

end EPFPair

section EPFAnn
open Finset AddChar ZMod
open scoped Classical

variable {a j m s : ℕ} {full : Bool}

noncomputable def epfRef (full : Bool) (a : ℕ) (x : epfG m) : ℂ :=
  if full then 1 else epfRoot (2^(m-(a+6))) x

noncomputable def epfAnn (full : Bool) (a j s : ℕ) (x : epfG m) : ℂ :=
  (epfRoot (2^(m-(j+6))) x - epfRef full a x) * (1-epfClip (2^(m-s)) x)

noncomputable def epfAim (full : Bool) (a j : ℕ) (F : epfG m → ℝ) :=
  epfMean j F - if full then F 0 else epfMean a F

lemma epf_dyad_split (h : j ≤ m) : (2:ℕ)^j * 2^(m-j) = 2^m := by
  rw [← pow_add,Nat.add_sub_of_le h]

lemma epf_dyad_split_r (h : j ≤ m) : (2:ℝ)^j * 2^(m-j) = 2^m := by
  rw [← pow_add,Nat.add_sub_of_le h]

lemma epf_ref_small {x : epfG m} (h : j+6 ≤ m)
    (hx : epfRoot (2^(m-(j+6))) x ≠ 0) : epfLen x * 2^j ≤ 2^m := by
  have hh := epfRoot_support hx
  push_cast at hh
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^j)).trans ?_
  conv_rhs => rw [← epf_dyad_split_r h,pow_add]
  have hp := mul_pos (by positivity : (0:ℝ) < 2^j)
    (by positivity : (0:ℝ) < 2^(m-(j+6)))
  linarith

lemma epf_ann_support (h : a ≤ j) (h' : j+6 ≤ s) (hm : s ≤ m)
    (ha : full = true → a = 0) {x : epfG m} (hx : epfAnn full a j s x ≠ 0) :
    epfLen x * 2^a ≤ 2^m ∧ 2^m < epfLen x * 2^s := by
  obtain ⟨hl,hu⟩ := mul_ne_zero_iff.mp hx
  constructor
  · by_cases hh : epfRoot (2^(m-(j+6))) x = 0
    · by_cases hf : full = true
      · rw [ha hf,pow_zero,mul_one]
        have h₁ := epf_len_half x
        push_cast at h₁
        linarith [epf_len_nonneg x]
      · simp only [epfRef,if_neg hf,hh,zero_sub,neg_ne_zero] at hl
        exact epf_ref_small (by omega) hl
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h)
        (epf_len_nonneg x)) (epf_ref_small (by omega) hh)
  · have hs : (18:ℕ) ≤ 2^s := le_trans (by decide : 18 ≤ 2^6)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hc : epfClipLen (2^(m-s)) ≤ 2^m := by
      have hh := Nat.mul_le_mul_right (2^(m-s)) hs
      rw [epf_dyad_split hm] at hh
      have hp : (0:ℕ) < 2^(m-s) := by positivity
      unfold epfClipLen
      omega
    by_contra! hbad
    have hh : epfLen x ≤ ↑((2:ℕ)^(m-s)) := by
      push_cast
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^s)
      conv_rhs => rw [mul_comm,epf_dyad_split_r hm]
      exact hbad
    exact hu (sub_eq_zero.mpr (epf_clip_one (by positivity) hc hh).symm)

end EPFAnn

section EPFTest
open Finset AddChar ZMod
open scoped Classical

variable {a j m s : ℕ} {full : Bool}

lemma epf_ref_pair (F : epfG m → ℝ) (full : Bool) (a : ℕ) :
    epfPair F (epfRef full a) = ↑(if full then F 0 else epfMean a F) := by
  cases full
  · exact epf_pair_mean F _
  · exact epf_pair_one F

lemma epf_clip_pair (h : j+6 ≤ s) (hm : s+6 ≤ m)
    {F : epfG m → ℝ} (hf : ∀ x, 0 ≤ F x) :
    ‖epfPair F (fun t => (epfRoot (2^(m-(j+6))) t - 1)*epfClip (2^(m-s)) t)‖ ≤
      2^102 * ((2:ℝ)^j / 2^s) * epfMean s F := by
  have hc (x : epfG m) := epf_clip_root (by positivity)
    (epf_dyad_split (show s ≤ m by omega)) (by positivity)
    (epf_dyad_split (show j+6 ≤ m by omega))
    (Nat.pow_le_pow_right (by decide) h) x
  push_cast at hc
  refine (epf_pair_norm hf hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (epf_mean_budget hm hf) (by positivity :
    (0:ℝ) ≤ 2^60 * (2^(j+6)/(2:ℝ)^s))).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

lemma epf_mean_nn {F : epfG m → ℝ} (hf : ∀ x, 0 ≤ F x) (j : ℕ) :
    0 ≤ epfMean j F :=
  sum_nonneg fun x _ => mul_nonneg (epLaw.nn _ _) (hf _)

lemma epf_ann_error (h : a ≤ j) (h' : j+6 ≤ s) (hm : s+6 ≤ m)
    {F : epfG m → ℝ} (hf : ∀ x, 0 ≤ F x) (full : Bool) :
    ‖epfPair F (epfAnn full a j s) - epfAim full a j F‖ ≤
      2^103 * ((2:ℝ)^j / 2^s) * epfMean s F := by
  let L : epfG m → ℂ := epfRoot (2^(m-(j+6)))
  let R : epfG m → ℂ := epfRef full a
  let W : epfG m → ℂ := epfClip (2^(m-s))
  have hs := epf_mean_nn hf s
  have he : epfAnn full a j s = fun t =>
      (L t - R t) - ((L t - 1)*W t - (R t - 1)*W t) := by
    funext t
    change (L t - R t) * (1-W t) = _
    ring
  have ht : (epfAim full a j F : ℂ) = epfPair F L - epfPair F R := by
    rw [epfAim,Complex.ofReal_sub,epf_pair_mean,epf_ref_pair]
  have hr : ‖epfPair F (fun t => (R t - 1)*W t)‖ ≤
      2^102 * ((2:ℝ)^j/2^s) * epfMean s F := by
    by_cases hfull : full = true
    · simp [R,epfRef,hfull,epfPair,epfCoeff,epfHat]
      positivity
    · simp only [R,epfRef,if_neg hfull]
      refine (epf_clip_pair (show a+6 ≤ s by omega) hm hf).trans ?_
      gcongr; norm_num
  rw [he,ht,epf_pair_sub,epf_pair_sub,epf_pair_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
  refine (norm_sub_le _ _).trans ((add_le_add (epf_clip_pair h' hm hf) hr).trans ?_)
  exact le_of_eq (by ring)

lemma epf_ann_sum (h : a ≤ j) (h' : j+6 ≤ s) (hm : s+6 ≤ m)
    {F : epfG m → ℝ} (hf : ∀ x, 0 ≤ F x) (full : Bool) :
    (2:ℝ)^m * (epfAim full a j F - 2^103 * ((2:ℝ)^j / 2^s) * epfMean s F) ≤
      ‖∑ t, epfFT F t * epfAnn full a j s (-t)‖ := by
  rw [epf_pair_sum,norm_mul,Complex.norm_natCast,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := epf_ann_error h h' hm hf full
  have hh := norm_le_norm_sub_add (epfAim full a j F:ℂ) (epfPair F (epfAnn full a j s))
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs] at hh
  linarith [le_abs_self (epfAim full a j F)]

end EPFTest

section EPFStable
open Finset AddChar ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {U A C D : ℝ} {V W : ZMod M → ℂ}

structure epfStable (U : ℝ) (W : ZMod M → ℂ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  bound : ∀ x, ∑ y, ‖epfCoeff W y‖ * epfEnv U (x-y) ≤ C * epfEnv U x

lemma epfStable.mono (h : epfStable U W C) (hu : 0 < U) (hc : C ≤ D) :
    epfStable U W D :=
  ⟨h.nn.trans hc,fun x => (h.bound x).trans
    (mul_le_mul_of_nonneg_right hc (epf_env_pos hu x).le)⟩

lemma epfStable.one (U : ℝ) (M : ℕ) [NeZero M] :
    epfStable U (fun _ : ZMod M => (1:ℂ)) 1 := by
  refine ⟨zero_le_one,fun x => ?_⟩
  simp [epf_coeff_one,apply_ite (fun x : ℂ => ‖x‖)]

lemma epfStable.sub (h : epfStable U V C) (h' : epfStable U W D) (hu : 0 < U) :
    epfStable U (fun t => V t - W t) (C+D) := by
  refine ⟨add_nonneg h.nn h'.nn,fun x => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.bound x) (h'.bound x))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [← add_mul]
  simp only [epfCoeff,epf_hat_sub,sub_div]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (epf_env_pos hu _).le

lemma epfStable.mul (h : epfStable U V C) (h' : epfStable U W D) (hu : 0 < U) :
    epfStable U (fun t => V t * W t) (C*D) := by
  refine ⟨mul_nonneg h.nn h'.nn,fun x => ?_⟩
  simp only [epf_coeff_mul]
  refine le_trans (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
    (norm_sum_le _ _) (epf_env_pos hu (x-y)).le)) ?_
  simp only [norm_mul,sum_mul]
  rw [sum_comm,mul_comm C,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.bound x) h'.nn)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h'.bound (x-y))
    (norm_nonneg (epfCoeff V y)))
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro z
  simp [mul_assoc,sub_sub_sub_cancel_right]

lemma epf_coeff_neg (W : ZMod M → ℂ) (x : ZMod M) :
    epfCoeff (fun t => W (-t)) x = epfCoeff W (-x) := by
  rw [epfCoeff,epfCoeff,epfHat,epfHat]
  refine congrArg (fun z : ℂ => z / M) ?_
  apply Fintype.sum_equiv (Equiv.neg _)
  intro t
  simp

lemma epfStable.neg (h : epfStable U W C) : epfStable U (fun t => W (-t)) C := by
  refine ⟨h.nn,fun x => ?_⟩
  have he := h.bound (-x)
  rw [epf_env_neg] at he
  refine le_trans (le_of_eq ?_) he
  apply Fintype.sum_equiv (Equiv.neg _)
  intro y
  rw [epf_coeff_neg,Equiv.neg_apply,← neg_sub',epf_env_neg]

lemma epf_stable_env (hu : 1 ≤ A) (hv : A ≤ U) (hc : 0 ≤ C)
    (h : ∀ x, ‖epfCoeff W x‖ ≤ C * epfEnv A x) : epfStable U W (C * 2048) := by
  refine ⟨by positivity,fun x => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (epf_env_convolve hu hv x) hc)
  rw [mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h y) (epf_env_pos ((zero_lt_one.trans_le hu).trans_le hv) _).le

lemma epf_stable_weight (hu : 0 < U)
    (h : ∑ x, ‖epfCoeff W x‖ * epfWt (1/U) x ^ 4 ≤ C) :
    epfStable U W C := by
  refine ⟨le_trans (sum_nonneg fun x _ => by positivity) h,fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (epf_env_pos hu x).le)
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  rw [mul_assoc]
  have he := epf_env_shift hu (x-y) x
  rw [sub_right_comm,sub_self,zero_sub,epf_wt_neg] at he
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

lemma epf_stable_con (h : epfStable U W C) {F : ZMod M → ℝ} (hf : ∀ x, 0 ≤ F x) :
    epfBudget U (fun x => ∑ y, ‖epfCoeff W y‖ * F (x-y)) ≤ C * epfBudget U F := by
  simp only [epfBudget,mul_sum]
  conv_lhs => rw [sum_comm]
  have he (y) : ∑ x, epfEnv U x * (‖epfCoeff W y‖ * F (x-y)) =
      ∑ z, ‖epfCoeff W y‖ * epfEnv U (-z-y) * F z := by
    symm
    apply Fintype.sum_equiv (Equiv.addRight y)
    intro z
    rw [Equiv.coe_addRight,add_sub_cancel_right,show -z-y=-(z+y) by abel,epf_env_neg]
    ring
  simp only [he]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_mul,← mul_assoc]
  have he := h.bound (-x)
  rw [epf_env_neg] at he
  exact mul_le_mul_of_nonneg_right he (hf x)

end EPFStable
