import Conjectures.Erdos.P187.Digit

section
namespace MultiScale187.Forms
universe u
variable {X : Type u} {K : ℕ}

noncomputable def masked (S : ℕ) (E a d v w : ℝ) (j : Fin K) :=
  (S:ℝ)*(Int.fract a + j.val*Int.fract d) - E*Int.fract (v+j.val*w)

theorem masked_bounds {S : ℕ} {E : ℝ} (hs : 0 < S) (he : 0 ≤ E ∧ E ≤ 1)
    (a d v w : ℝ) (j : Fin K) :
    -1 ≤ masked S E a d v w j ∧ masked S E a d v w j < (S:ℝ)*K := by
  have h1 : Int.fract a + j.val*Int.fract d < K := by
    have hh : (j.val:ℝ)+1 ≤ K := by exact_mod_cast j.isLt
    linarith only [hh,Int.fract_lt_one a,
      mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) j.val) (Int.fract_lt_one d).le]
  have h2 : 0 ≤ Int.fract a + j.val*Int.fract d :=
    by exact add_nonneg (Int.fract_nonneg a) (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  have h3 : E*Int.fract (v+j.val*w) ≤ 1 :=
    (mul_le_of_le_one_right he.1 (Int.fract_lt_one _).le).trans he.2
  unfold masked
  exact ⟨by linarith only [h3,mul_nonneg (Nat.cast_nonneg (α:=ℝ) S) h2],
    (sub_le_self _ (mul_nonneg he.1 (Int.fract_nonneg _))).trans_lt
        (mul_lt_mul_of_pos_left h1 (by positivity : (0:ℝ)<S))⟩

theorem masked_aff (S : ℕ) (E : ℝ) (a d v w : X → ℝ) (m : Fin K → ℤ)
    (hm : ∀ x j, ⌊Int.fract (v x) + (j.val:ℝ)*Int.fract (w x)⌋ = m j) :
    ∃ G : List (X → ℝ), G.length = 2 ∧
      ∀ j : Fin K, Aff G (fun x => masked S E (a x) (d x) (v x) (w x) j) := by
  let A (x : X) := (S:ℝ)*Int.fract (a x) - E*Int.fract (v x)
  let B (x : X) := (S:ℝ)*Int.fract (d x) - E*Int.fract (w x)
  let G := [A,B]
  refine ⟨G,rfl,?_⟩
  intro j
  have hA : Aff G A := Aff.of_mem (by simp [G])
  have hB : Aff G B := Aff.of_mem (by simp [G])
  convert (hA.add (hB.mul j.val)).add (Aff.const G (E*m j)) using 1
  funext x
  unfold masked A B
  rw [frac_ap,hm x j]
  ring

theorem masked_simple (S K : ℕ) (E : ℝ) (a d v w : X → ℝ)
    {Y : Type*} (out : X → Y) (B : ℕ)
    (h : ∀ (Z : Type u) (f : Z → X) (G : List (Z → ℝ)), G.length = 2 →
        (∀ j : Fin K, Aff G (fun z => masked S E (a (f z)) (d (f z)) (v (f z)) (w (f z)) j)) →
        Covered (fun z => out (f z)) B) :
    Covered out (((4*(K*K)+1)^2)*B) := by
  apply (mask_cover K v w).split
  intro m
  let Z := {x : X // (fun j : Fin K => ⌊Int.fract (v x) + j.val*Int.fract (w x)⌋) = m}
  let f : Z → X := Subtype.val
  obtain ⟨G,hg,ha⟩ := masked_aff S E (a ∘ f) (d ∘ f) (v ∘ f) (w ∘ f) m
    (fun z j => congrFun z.property j)
  exact h Z f G hg ha

theorem full_x_cover {S : ℕ} (hs : 0 < S) (K : ℕ) {E : ℝ} (he : 0 ≤ E ∧ E ≤ 1)
    (a d v w : X → ℝ) :
    Covered (fun x (j : Fin K) => mesh S (masked S E (a x) (d x) (v x) (w x) j))
      (((4*(K*K)+1)^2)*((4*(K*(S*K+1))+1)^2)) := by
  apply masked_simple S K E a d v w
  intro Z f G hg ha
  let F (j : Fin K) (z : Z) := masked S E (a (f z)) (d (f z)) (v (f z)) (w (f z)) j
  have hl (j z) : ((-1:ℤ):ℝ) ≤ F j z := by
    simpa [F] using (masked_bounds hs he (a (f z)) (d (f z)) (v (f z)) (w (f z)) j).1
  have hu (j z) : F j z < ((-1:ℤ):ℝ)+((S*K+1:ℕ):ℝ) := by
    have h1 : F j z < (S:ℝ)*K := (masked_bounds hs he _ _ _ _ _).2
    push_cast
    linarith only [h1]
  have hd := floor_cover F ha hl hu
  rw [hg,Fintype.card_fin] at hd
  apply hd.refine
  intro x y hxy
  funext j
  exact congrArg (fun n : ℤ => n % S) (congrFun hxy j)
end MultiScale187.Forms
end

section
namespace MultiScale187.Forms

abbrev Walls (N C : ℕ) := Option (Bool × Fin (N+1) × Fin (2*C+1))

noncomputable def wall {N C : ℕ} (eps x : ℝ) : Walls N C → ℝ
  | none => x
  | some (b,k,l) => (1/2 + (if b then x else -x)) -
      (l.val:ℝ) * ((2:ℝ)^k.val*eps/(2*C))

theorem wall_label {N C : ℕ} {eps x y : ℝ}
    (heq : ∀ w : Walls N C, sign (wall eps x w) = sign (wall eps y w)) :
    ycell N C eps x = ycell N C eps y := by
  have hs : decide (x < 0) = decide (y < 0) := congrArg Prod.fst (heq none)
  apply Prod.ext hs
  change radial N C eps (rho x) = radial N C eps (rho y)
  funext k l
  have hh := decide_eq_decide.mp hs
  by_cases hx : x < 0
  · have hw := congrArg Prod.fst (heq (some (true,k,l)))
    simp only [sign,wall,ite_true,sub_neg] at hw
    simpa only [radial,rho,abs_of_neg hx,abs_of_neg (hh.mp hx),sub_neg_eq_add] using hw
  · have hw := congrArg Prod.fst (heq (some (false,k,l)))
    simp only [sign,wall,Bool.false_eq_true,ite_false,sub_neg,← sub_eq_add_neg] at hw
    simpa only [radial,rho,abs_of_nonneg (le_of_not_gt hx),
      abs_of_nonneg (le_of_not_gt (mt hh.mpr hx))] using hw

variable {X : Type*} {K N C : ℕ}
def wallBudget (K N C : ℕ) := (4*(K*Fintype.card (Walls N C))+1)^2

theorem wall_cover {G : List (X → ℝ)} (hg : G.length = 2)
    (f : Fin K → X → ℝ) (ha : ∀ j, Aff G (f j)) (eps : ℝ) :
    Covered (fun x j => ycell N C eps (f j x)) (wallBudget K N C) := by
  let F (p : Fin K × Walls N C) (x : X) := wall eps (f p.1 x) p.2
  have hF (p) : Aff G (F p) := by
    rcases p with ⟨j,_|⟨b,k,l⟩⟩
    · exact ha j
    · have h0 : Aff G (fun x => if b then f j x else -f j x) := by
        cases b
        · simpa using (ha j).mul (-1)
        · simpa using ha j
      exact ((Aff.const G (1/2)).add h0).sub_const _
  have hc : Covered (fun x p => sign (F p x)) (wallBudget K N C) := by
    simpa only [Covered,wallBudget,Fintype.card_prod,Fintype.card_fin,hg] using sign_cover G F hF
  apply hc.refine
  intro x y he
  funext j
  exact wall_label (fun w => congrFun he (j,w))

def yBudget (K N C : ℕ) :=
  ((4*(K*K)+1)^2)*(((4*(K*(K+2))+1)^2)*wallBudget K N C)

theorem full_y_cover (K N C : ℕ) {eps : ℝ} (he : 0 ≤ eps ∧ eps ≤ 1)
    (a d v w : X → ℝ) :
    Covered (fun x (j : Fin K) => ycell N C eps (center (masked 1 eps (a x) (d x) (v x) (w x) j)))
      (yBudget K N C) := by
  unfold yBudget
  apply masked_simple 1 K eps a d v w
  intro Z f G hg ha
  let Q (j : Fin K) (z : Z) := masked 1 eps (a (f z)) (d (f z)) (v (f z)) (w (f z)) j
  let F (j : Fin K) (z : Z) := Q j z+1/2
  have hf (j : Fin K) : Aff G (F j) := (ha j).add (Aff.const G (1/2))
  have hl (j z) : ((-1:ℤ):ℝ) ≤ F j z := by
    have hh : -1 ≤ Q j z := (masked_bounds (by decide : 0<1) he _ _ _ _ _).1
    unfold F
    push_cast
    linarith only [hh]
  have hu (j z) : F j z < ((-1:ℤ):ℝ)+((K+2:ℕ):ℝ) := by
    have hh : Q j z < ((1:ℕ):ℝ)*K := (masked_bounds (by decide : 0<1) he _ _ _ _ _).2
    unfold F
    push_cast at hh ⊢
    linarith only [hh]
  have hc := floor_cover F hf hl hu
  rw [hg,Fintype.card_fin] at hc
  apply hc.split
  intro m
  have h' (j : Fin K) : Aff G (fun x => Q j x - m j) := (ha j).sub_const _
  obtain ⟨S,hcard,hm⟩ := wall_cover (N:=N) (C:=C) hg _ h' eps
  refine ⟨S,hcard,?_⟩
  intro z
  have hmask (j) : ⌊Q j z.val + 1/2⌋ = m j := congrFun z.property j
  change (fun j => ycell N C eps (center (Q j z.val))) ∈ S
  simp only [center,hmask]
  exact hm _
end MultiScale187.Forms
end

section
namespace MultiScale187.Forms

def anchorBudget (K : ℕ) := (4*(K*K)+1)^2 * (K * (4*(K*8)+1)^2)

noncomputable def position (x d E v w : ℝ) (j : ℕ) :=
  x + j*d - E*Int.fract (v+j*w)

theorem anchor_words {X : Type*} {K : ℕ} {S : ℤ} (j0 : Fin K) (x d v w : X → ℝ)
    {E : ℝ} (he : 0 ≤ E ∧ E ≤ 1)
    (hret : ∀ t, ∃ k : ℤ, |(K:ℝ)*d t - (k:ℝ)*S| ≤ 2)
    (anchor : ℤ)
    (hfix : ∀ t, mesh S (position (x t) (d t) E (v t) (w t) j0.val) = anchor) :
    Covered (fun t (j : Fin K) => mesh S (position (x t) (d t) E (v t) (w t) j.val))
      (anchorBudget K) := by
  classical
  have hk : 0 < (K:ℤ) := by have h := j0.isLt; omega
  choose k hu using hret
  let u (t) := (K:ℝ)*d t - (k t:ℝ)*S
  let x0 (t) := position (x t) (d t) E (v t) (w t) j0.val
  let off (j : Fin K) : ℤ := j.val - (j0.val:ℤ)
  let e (t : X) (j : Fin K) :=
    E*Int.fract (v t+j0.val*w t) - E*Int.fract (v t+j.val*w t)
  have hoff (j) : |off j| ≤ (K:ℤ) := by unfold off; rw [abs_le]; omega
  have hE (t j) : |e t j| ≤ 1 := by
    have h1 (p : ℝ) : 0 ≤ E*Int.fract p ∧ E*Int.fract p ≤ 1 :=
      ⟨mul_nonneg he.1 (Int.fract_nonneg _),
        (mul_le_of_le_one_right he.1 (Int.fract_lt_one _).le).trans he.2⟩
    unfold e
    rw [abs_sub_le_iff]
    obtain ⟨a,b⟩ := h1 (v t+j0.val*w t)
    obtain ⟨c,g⟩ := h1 (v t+j.val*w t)
    constructor <;> linarith only [a,b,c,g]
  let loc (t) (j) := anchorLocal S K (k t % K) (off j) (x0 t) (u t) (e t j)
  have hval (t : X) (j : Fin K) :
      mesh S (position (x t) (d t) E (v t) (w t) j.val) =
        (anchor + (⌊anchorBase S K (k t % K) (off j)⌋ + ⌊loc t j⌋)) % S := by
    have hd : ((K:ℤ):ℝ)*d t = (k t:ℝ)*S + u t := by unfold u; push_cast; ring
    have hpos : position (x t) (d t) E (v t) (w t) j.val =
        x0 t + ((off j):ℝ)*d t + e t j := by
      unfold x0 position off e
      push_cast
      ring
    rw [hpos,anchor_decompose S K (k t) (off j) (x0 t) (d t) (u t) (e t j) hk hd]
    have h0 : mesh S (x0 t) = anchor := hfix t
    rw [h0]
  let code (t : X) := ((k t % K),fun j => ⌊loc t j⌋)
  have hcode : Covered code (anchorBudget K) := by
    unfold anchorBudget
    apply (mask_cover K v w).split
    intro m
    let Y := {t : X // (fun j : Fin K => ⌊Int.fract (v t)+j.val*Int.fract (w t)⌋) = m}
    have hres : Covered (fun y : Y => k y.val % K) K := by
      refine ⟨(Finset.range K).image (fun i : ℕ => (i:ℤ)),
        Finset.card_image_le.trans (Finset.card_range K).le,?_⟩
      intro y
      have h1 := Int.emod_nonneg (k y.val) (ne_of_gt hk)
      have h2 := Int.emod_lt_of_pos (k y.val) hk
      refine Finset.mem_image.mpr ⟨(k y.val % K).toNat, Finset.mem_range.mpr (by omega),?_⟩
      exact Int.toNat_of_nonneg h1
    apply hres.split
    intro r
    let Z := {y : Y // k y.val % K = r}
    let val (z : Z) := z.val.val
    let A (z : Z) := Int.fract (x0 (val z))
    let B (z : Z) := (u (val z))/(K:ℝ) - E*Int.fract (w (val z))
    let G := [A,B]
    let f (j : Fin K) (z : Z) := loc (val z) j
    have ha (j : Fin K) : Aff G (f j) := by
      have hA : Aff G A := Aff.of_mem (by simp [G])
      have hB : Aff G B := Aff.of_mem (by simp [G])
      let C := Int.fract (anchorBase S K r (off j)) + E*((m j:ℝ)-m j0)
      convert (hA.add (hB.mul (off j))).add (Aff.const G C) using 1
      funext z
      have hm (i : Fin K) : Int.fract (v (val z) + i.val*w (val z)) =
          Int.fract (v (val z)) + i.val*Int.fract (w (val z)) - (m i:ℝ) := by
        rw [frac_ap]
        have heq : ⌊Int.fract (v (val z))+i.val*Int.fract (w (val z))⌋ = m i :=
          congrFun z.val.property i
        rw [heq]
      have hz : k (val z) % K = r := z.property
      unfold f loc anchorLocal e A B C
      rw [hm j0,hm j,hz]
      unfold off
      push_cast
      ring
    have hh (j z) : -3 ≤ f j z ∧ f j z < 5 :=
      anchor_local_bounds _ _ _ _ _ hk (hoff j) (hu _) (hE _ _)
    have hl (j z) : ((-3:ℤ):ℝ) ≤ f j z := by simpa using (hh j z).1
    have hu' (j z) : f j z < ((-3:ℤ):ℝ)+((8:ℕ):ℝ) := by norm_num; exact (hh j z).2
    have hf := floor_cover f ha hl hu'
    simp only [G,List.length_cons,List.length_nil,Fintype.card_fin] at hf
    change Covered (fun z : Z => code (val z)) _
    apply hf.refine
    intro z z' hzz
    exact Prod.ext (z.property.trans z'.property.symm) hzz
  apply hcode.refine
  intro t t' ht
  funext j
  have h0 : k t % K = k t' % K := congrArg Prod.fst ht
  have h1 : ⌊loc t j⌋ = ⌊loc t' j⌋ := congrFun (congrArg Prod.snd ht) j
  rw [hval,hval,h0,h1]

end MultiScale187.Forms
end

section
namespace MultiScale187
open Forms

theorem masked_exact {K : ℕ} (S : ℕ) (E a d v w : ℝ) (j : Fin K) :
    (S:ℝ)*(a+j.val*d)-E*Int.fract (v+j.val*w) =
      masked S E a d v w j + (((⌊a⌋+(j.val:ℤ)*⌊d⌋)*(S:ℤ):ℤ):ℝ) := by
  unfold masked Int.fract
  push_cast
  ring

theorem masked_mesh {K : ℕ} {S : ℕ} (hs : 0 < S) (x d E v w : ℝ) (j : Fin K) :
    mesh S (position x d E v w j.val) =
      mesh S (masked S E (x/S) (d/S) v w j) := by
  have h1 := masked_exact S E (x/S) (d/S) v w j
  have h2 : (S:ℝ)*(x/S+j.val*(d/S)) = x+j.val*d := by
    have hh : (0:ℝ) < S := by exact_mod_cast hs
    field_simp
  rw [h2] at h1
  unfold position mesh
  rw [h1,Int.floor_add_intCast,Int.add_mul_emod_self_right]

namespace Layer
variable (L : Layer)

theorem observed_exact {K : ℕ} (a d : ℝ) (i : Fin L.D) (j : Fin K) :
    L.rounded (a+j.val*d) i =
      center (masked 1 (L.eps i) (a/L.period i) (d/L.period i) (a/L.B) (d/L.B) j) := by
  have h1 := masked_exact 1 (L.eps i) (a/L.period i) (d/L.period i) (a/L.B) (d/L.B) j
  have h2 : (a+j.val*d)/L.period i - L.eps i*Int.fract ((a+j.val*d)/L.B) =
      masked 1 (L.eps i) (a/L.period i) (d/L.period i) (a/L.B) (d/L.B) j +
      (((⌊a/L.period i⌋+(j.val:ℤ)*⌊d/L.period i⌋)*(1:ℤ):ℤ):ℝ) := by
    simp only [Nat.cast_one,one_mul] at h1
    rw [add_div,mul_div_assoc,add_div,mul_div_assoc]
    exact h1
  have h3 : L.rounded (a+j.val*d) i =
      center ((a+j.val*d)/L.period i - L.eps i*Int.fract ((a+j.val*d)/L.B)) := by
    unfold rounded period eps
    rw [L.align,mul_comm (2*(L.m i:ℝ)) L.B,←div_div (a+j.val*d) L.B,
      mul_comm (1/(2*(L.m i:ℝ))),mul_one_div,←sub_div]
    unfold Int.fract
    rw [sub_sub_cancel]
  rw [h3,h2]
  unfold center
  rw [add_right_comm _ (((⌊a/L.period i⌋+(j.val:ℤ)*⌊d/L.period i⌋)*(1:ℤ):ℤ):ℝ),
    Int.floor_add_intCast,Int.cast_add]
  ring

theorem observed_cover {X : Type*} (K : ℕ) (i : Fin L.D) (a d : X → ℝ) :
    Covered (fun x (j : Fin K) => L.observed (a x) (d x) i j)
      (yBudget K (L.N i) L.C) := by
  have h1 : L.eps i ≤ 1 := by
    have hm : 1 ≤ (L.m i:ℝ) := by exact_mod_cast L.posm i
    unfold eps
    exact div_le_one_of_le₀ (by linarith only [hm]) (by positivity)
  have hh := full_y_cover K (L.N i) L.C ⟨(L.eps_pos i).le,h1⟩ (fun t => a t / L.period i)
    (fun t => d t / L.period i) (fun t => a t / L.B) (fun t => d t / L.B)
  apply hh.refine
  intro x y he
  funext j
  unfold observed
  rw [L.observed_exact,L.observed_exact]
  exact congrFun he j

theorem xposition (S : ℤ) (a d : ℝ) (n : ℕ) (i : Fin L.D) :
    L.xcell S (a+n*d) i =
      mesh S (position (L.slope i a) (L.slope i d) ((L.C:ℝ)*L.eps i) (a/L.B) (d/L.B) n) := by
  rw [L.ap_xcell]
  unfold xerr position
  rw [add_div,mul_div_assoc,mul_assoc,mul_comm (L.eps i)]

theorem xglobal {X : Type*} (K : ℕ) (i : Fin L.D) (a d : X → ℝ)
    {S : ℕ} (hs : 0 < S) (he : (L.C:ℝ)*L.eps i ≤ 1) :
    Covered (fun x (j : Fin K) => L.xcell S (a x+j.val*d x) i)
      (((4*(K*K)+1)^2)*((4*(K*(S*K+1))+1)^2)) := by
  have hh := full_x_cover hs K ⟨mul_nonneg (Nat.cast_nonneg _) (L.eps_pos i).le, he⟩
    (fun t => L.slope i (a t)/S) (fun t => L.slope i (d t)/S)
    (fun t => a t/L.B) (fun t => d t/L.B)
  apply hh.refine
  intro x y hxy
  funext j
  rw [L.xposition,L.xposition,masked_mesh hs _ _ _ _ _ j,masked_mesh hs _ _ _ _ _ j]
  exact congrFun hxy j

theorem xlocal {X : Type*} {K : ℕ} (i : Fin L.D) (a d : X → ℝ)
    {S : ℤ} (he : (L.C:ℝ)*L.eps i ≤ 1)
    (j0 : Fin K) (anchor : ℤ)
    (hret : ∀ x, ∃ k : ℤ, |(K:ℝ)*L.slope i (d x) - (k:ℝ)*S| ≤ 2)
    (hfix : ∀ x, L.xcell S (a x+j0.val*d x) i = anchor) :
    Covered (fun x (j : Fin K) => L.xcell S (a x+j.val*d x) i) (anchorBudget K) := by
  have hh := anchor_words j0 (fun t => L.slope i (a t)) (fun t => L.slope i (d t))
    (fun t => a t/L.B) (fun t => d t/L.B)
    ⟨mul_nonneg (Nat.cast_nonneg _) (L.eps_pos i).le, he⟩ hret anchor
    (fun t => by rw [← L.xposition]; exact hfix t)
  apply hh.refine
  intro x y hxy
  funext j
  rw [L.xposition,L.xposition]
  exact congrFun hxy j

end Layer
end MultiScale187
end

section
namespace MultiScale187.Layer
variable (L : Layer)
noncomputable def label (S : ℤ) (a : ℝ) := (L.xcell S a,L.cells a)
noncomputable def full (S : ℤ) (a : ℝ) := (L.label S a,L.bands a)

theorem refines_key {S : ℤ} {a b : ℝ} (h : L.full S a = L.full S b) :
    L.key a = L.key b := by
  have h1 := congrArg Prod.snd (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 h2

theorem full_of_args {S : ℤ} {a b : ℝ}
    (hx : ∀ i, L.xcell S a i = L.xcell S b i)
    (hy : ∀ i, L.rounded a i = L.rounded b i) :
    L.full S a = L.full S b := by
  have hh : L.rounded a = L.rounded b := funext hy
  unfold full label cells bands
  rw [hh,funext hx]

theorem full_of_block {S : ℤ} {a b : ℝ} (h : ⌊a/L.B⌋ = ⌊b/L.B⌋) :
    L.full S a = L.full S b := by
  apply L.full_of_args
  · intro i
    unfold xcell
    rw [h]
  · intro i
    unfold rounded
    rw [h]

theorem full_period {lam : ℤ} {delta : ℝ} (a : ℝ)
    (h : ∀ i, ∃ k : ℤ, delta = (k:ℝ)*lam*L.period i) :
    L.full (lam*L.C) (a+delta) = L.full (lam*L.C) a := by
  have hinc (i : Fin L.D) : ∃ k : ℤ,
      (⌊(a+delta)/L.B⌋:ℝ)/(2*L.m i) =
      (⌊a/L.B⌋:ℝ)/(2*L.m i)+((k*lam:ℤ):ℝ) := by
    obtain ⟨k,hk⟩ := h i
    have hd : delta/L.B = ((k*lam*(2*L.m i):ℤ):ℝ) := by
      rw [div_eq_iff L.posB.ne',hk]
      unfold period
      rw [L.align]
      push_cast
      ring
    refine ⟨k,?_⟩
    rw [add_div a delta,hd,Int.floor_add_intCast,Int.cast_add,add_div]
    congr 1
    rw [div_eq_iff (by have h0 := L.posm i; positivity : (2:ℝ)*(L.m i) ≠ 0)]
    push_cast
    ring
  apply L.full_of_args
  · intro i
    obtain ⟨k,hk⟩ := hinc i
    unfold xcell mesh
    have he : (L.C:ℝ)*((k*lam:ℤ):ℝ) = ((k*(lam*L.C):ℤ):ℝ) := by push_cast; ring
    rw [hk,mul_add,he,Int.floor_add_intCast,Int.add_mul_emod_self_right]
  · intro i
    obtain ⟨k,hk⟩ := hinc i
    unfold rounded center
    rw [hk,add_right_comm _ ((k*lam:ℤ):ℝ),Int.floor_add_intCast,Int.cast_add]
    ring
end MultiScale187.Layer

namespace MultiScale187.Scale
def whole (j : ℕ) := dilation j * 2^(1048578*len j)
theorem whole_pos (j : ℕ) : 0 < whole j :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.two_pow_pos _)

theorem whole_compat {j s : ℕ} (hs : 21 ≤ s) (hj : s ≤ j) (i : Fin (active s hs).D) :
    ∃ k : ℕ, (whole j:ℝ) = (k:ℝ)*dilation s*(active s hs).period i := by
  have h1 : dilation s ∣ dilation j := Nat.factorial_dvd_factorial
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2*len s+powQ s*(i.val+1) ≤ 1048578*len j := by
    have hle : i.val+1 ≤ dim s := i.isLt
    have h3 := Nat.mul_le_mul_left (powQ s) hle
    rw [digits] at h3
    have h4 := len_strict.monotone hj
    omega
  obtain ⟨k,hk⟩ := Nat.mul_dvd_mul h1 (Nat.pow_dvd_pow 2 h2)
  refine ⟨k,?_⟩
  change (whole j:ℝ) = (k:ℝ)*dilation s*(2^(2*len s)*(2^powQ s)^(i.val+1))
  rw [←pow_mul,←pow_add]
  unfold whole
  rw [hk]
  push_cast
  ring

theorem whole_mod {j s : ℕ} (hs : 21 ≤ s) (hj : s ≤ j) (n : ℕ) :
    (active s hs).full (grids s) n =
      (active s hs).full (grids s) ((n % whole j : ℕ):ℝ) := by
  have he : (n:ℝ) = ((HMod.hMod n (whole j):ℕ):ℝ)+(whole j:ℝ)*((n/whole j:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div n (whole j)).symm
  rw [he]
  apply (active s hs).full_period (lam:=(dilation s:ℤ))
  intro i
  obtain ⟨k,hk⟩ := whole_compat hs hj i
  refine ⟨((n/whole j:ℕ):ℤ)*k,?_⟩
  rw [hk]
  push_cast
  try rw [←Int.natCast_ediv,Int.cast_natCast]
  ring

theorem whole_frozen {s : ℕ} (hs : 21 ≤ s) {a b : ℕ} (h : a/block s = b/block s) :
    (active s hs).full (grids s) a = (active s hs).full (grids s) b := by
  apply Layer.full_of_block
  have he : (active s hs).B = (block s:ℝ) := by
    change (2:ℝ)^len s = ((2^len s:ℕ):ℝ)
    push_cast
    rfl
  rw [he,Int.floor_div_natCast,Int.floor_div_natCast,Int.floor_natCast,Int.floor_natCast,
    ←Int.natCast_ediv,←Int.natCast_ediv,h]
end MultiScale187.Scale
end

section
namespace MultiScale187
open Finset

theorem Covered.pair {X Y Z : Type*} {f : X → Y} {g : X → Z} {A B : ℕ}
    (hf : Covered f A) (hg : Covered g B) : Covered (fun x => (f x,g x)) (A*B) := by
  obtain ⟨S,hS,hs⟩ := hf
  obtain ⟨T,hT,ht⟩ := hg
  refine ⟨S ×ˢ T,?_,fun x => mem_product.mpr ⟨hs x,ht x⟩⟩
  rw [card_product]
  exact Nat.mul_le_mul hS hT

theorem Covered.all {X ι : Type*} [Fintype ι] {Y : ι → Type*} {B : ι → ℕ}
    (f : (i : ι) → X → Y i) (h : ∀ i, Covered (f i) (B i)) :
    Covered (fun x i => f i x) (∏ i, B i) := by
  classical
  unfold Covered at h
  choose S hs hm using h
  refine ⟨Fintype.piFinset S,?_,fun x => Fintype.mem_piFinset.mpr (fun i => hm i x)⟩
  rw [Fintype.card_piFinset]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hs i)

namespace Scale

noncomputable def joint (n m : ℕ) := fun i : Fin (n+3) =>
  (active (i.val+21) (by omega)).full (grids (i.val+21)) m

noncomputable def tag (n m : ℕ) := fun i : Fin (n+3) =>
  (active (i.val+21) (by omega)).label (grids (i.val+21)) m

theorem joint_tag {n u v : ℕ} (h : joint n u = joint n v) :
    tag n u = tag n v := by
  funext i
  exact congrArg Prod.fst (congrFun h i)

theorem joint_refines {n u v j : ℕ} (hj : 21 ≤ j) (hn : j ≤ n) (h : joint n u = joint n v) :
    (active j hj).key u = (active j hj).key v := by
  obtain ⟨i,hi⟩ : ∃ i : Fin (n+3), j=i.val+21 :=
    ⟨⟨j-21,by omega⟩,by simp only; omega⟩
  subst j
  exact Layer.refines_key (active (i.val+21) hj) (S:=grids (i.val+21)) (a:=u) (b:=v) (congrFun h i)

theorem joint_period (n m : ℕ) :
    joint n m = joint n (HMod.hMod m (whole (n+23))) := by
  funext i
  exact whole_mod (s:=i.val+21) (by omega) (by omega) _

open scoped Classical in
theorem joint_fiber {j a d n : ℕ} (hj : 21 ≤ j) (hn : j ≤ n)
    (h : Core j a d) (z : _) :
    ((range (len j)).filter (fun i => joint n (a+i*d) = z)).card ≤ 2 := by
  classical
  exact active_fiber (a:=a) hj h.1 h.2.1 (joint n) (fun _ _ he => joint_refines hj hn he) z

theorem residue_cover {X : Type*} (a : X → ℕ) (p : ℕ) (hp : 0 < p) :
    Covered (fun x => a x % p) p :=
  ⟨range p,(card_range _).le,fun x => mem_range.mpr (Nat.mod_lt _ hp)⟩

theorem frozen_at {a d j s : ℕ} (hc : Core j a d) (hs : 21 ≤ s)
    (hfuture : j+2 ≤ s) (i r : Fin (len j)) :
    (active s hs).full (grids s) (a+i.val*d:ℕ) =
      (active s hs).full (grids s) (a+r.val*d:ℕ) := by
  exact whole_frozen hs (freeze hfuture ((hc.2.2 _ i.isLt).trans (hc.2.2 _ r.isLt).symm))

theorem joint_count {X : Type*} (j n : ℕ) (a d : X → ℕ)
    (hc : ∀ x, Core j (a x) (d x))
    (ha : ∀ x y, ∃ r t : Fin (len j),
      joint n (a x+r.val*d x) = joint n (a y+t.val*d y)) :
    Covered (fun x (i : Fin (len j)) => joint n (a x+i.val*d x)) (whole (j+1)^2) := by
  rw [pow_two]
  apply ((residue_cover a _ (whole_pos _)).pair (residue_cover d _ (whole_pos _))).refine
  intro x y he
  obtain ⟨hu,hv⟩ := Prod.mk.inj he
  funext i l
  let s := l.val+21
  have hs : 21 ≤ s := by unfold s; omega
  change (active s hs).full (grids s) (a x+i.val*d x:ℕ) =
    (active s hs).full (grids s) (a y+i.val*d y:ℕ)
  by_cases h : s ≤ j+1
  · have hmod : (a x+i.val*d x) % whole (j+1) = (a y+i.val*d y) % whole (j+1) := by
      rw [Nat.add_mod,Nat.add_mod (a y),Nat.mul_mod,Nat.mul_mod i.val (d y),hu,hv]
    rw [whole_mod hs h,whole_mod hs h (a y+i.val*d y),hmod]
  · obtain ⟨r,t,hxy⟩ := ha x y
    have hl : j+2 ≤ s := by omega
    rw [frozen_at (hc x) hs hl i r, frozen_at (hc y) hs hl i t]
    exact congrFun hxy l

end Scale
end MultiScale187
end

section
namespace MultiScale187.Scale
open Forms

def gridSize (s : ℕ) := dilation s * cellsN s
theorem grid_pos (s : ℕ) : 0 < gridSize s := Nat.mul_pos (Nat.factorial_pos _) (Nat.two_pow_pos _)
theorem grid_int (s : ℕ) : ((gridSize s):ℤ) = grids s := by
  unfold gridSize grids
  push_cast
  rfl

theorem active_error {s : ℕ} (hs : 21 ≤ s) (i : Fin (active s hs).D) :
    ((active s hs).C:ℝ)*(active s hs).eps i ≤ 1 := by
  change ((2^(1600*s):ℕ):ℝ)*(1/(2*((2^(place s i.val-1):ℕ):ℝ))) ≤ 1
  rw [twice_half_real,mul_one_div,div_le_iff₀ (by positivity),one_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) ((mesh_room hs).trans (Nat.le_add_right _ _))

def globalBudget (K s : ℕ) :=
  (4*(K*K)+1)^2 * (4*(K*(gridSize s*K+1))+1)^2

def labelBudget (K s : ℕ) (xs : ℕ) :=
  ∏ i : Fin (dim s), xs * yBudget K (place s i.val) (cellsN s)

variable {X : Type*}

theorem combine_labels {s : ℕ} (hs : 21 ≤ s) (K : ℕ) (a d : X → ℝ) (xs : ℕ)
    (hx : ∀ i, Covered (fun x (j : Fin K) => (active s hs).xcell (grids s) (a x+j.val*d x) i) xs) :
    Covered (fun x (j : Fin K) => (active s hs).label (grids s) (a x+j.val*d x))
      (labelBudget K s xs) := by
  let L := active s hs
  let f (i : Fin (dim s)) (x : X) := ((fun j : Fin K => L.xcell (grids s) (a x+j.val*d x) i),
      (fun j : Fin K => L.observed (a x) (d x) i j))
  have hc (i : Fin (dim s)) : Covered (f i) (xs*yBudget K (place s i.val) (cellsN s)) :=
    (hx i).pair (L.observed_cover K i a d)
  apply (Covered.all f hc).refine
  intro x y he
  funext j
  apply Prod.ext
  · funext i
    exact congrFun (congrArg Prod.fst (congrFun he i)) j
  · funext i
    exact congrFun (congrArg Prod.snd (congrFun he i)) j

theorem global_labels {s : ℕ} (hs : 21 ≤ s) (K : ℕ) (a d : X → ℝ) :
    Covered (fun x (j : Fin K) => (active s hs).label (grids s) (a x+j.val*d x))
      (labelBudget K s (globalBudget K s)) := by
  apply combine_labels
  intro i
  rw [← grid_int]
  exact (active s hs).xglobal K i a d (grid_pos s) (active_error hs i)

theorem anchor_labels {s : ℕ} (hs : 21 ≤ s) {K : ℕ} (a d : X → ℝ) (j0 : Fin K)
    (hr : ∀ x i, ∃ k : ℤ, |(K:ℝ)*(active s hs).slope i (d x) - (k:ℝ)*grids s| ≤ 2)
    (hfix : ∀ x y, (active s hs).label (grids s) (a x+j0.val*d x) =
      (active s hs).label (grids s) (a y+j0.val*d y)) :
    Covered (fun x (j : Fin K) => (active s hs).label (grids s) (a x+j.val*d x))
      (labelBudget K s (anchorBudget K)) := by
  by_cases hn : Nonempty X
  · obtain ⟨x0⟩ := hn
    apply combine_labels
    intro i
    exact (active s hs).xlocal i a d (active_error hs i) j0
      ((active s hs).xcell (grids s) (a x0+j0.val*d x0) i)
      (fun x => hr x i) (fun x => congrFun (congrArg Prod.fst (hfix x x0)) i)
  · exact ⟨∅,by simp,fun x => (hn ⟨x⟩).elim⟩

theorem global_label_nat {s : ℕ} (hs : 21 ≤ s) (K : ℕ) (a d : X → ℕ) :
    Covered (fun x (j : Fin K) => (active s hs).label (grids s) (a x+j.val*d x:ℕ))
      (labelBudget K s (globalBudget K s)) := by
  simpa only [Nat.cast_add,Nat.cast_mul] using
    global_labels hs K (fun x => (a x:ℝ)) (fun x => (d x:ℝ))

theorem anchor_label_nat {s : ℕ} (hs : 21 ≤ s) {K : ℕ} (a d : X → ℕ) (j0 : Fin K)
    (hr : ∀ x i, ∃ k : ℤ, |(K:ℝ)*(active s hs).slope i (d x) - (k:ℝ)*grids s| ≤ 2)
    (hfix : ∀ x y, (active s hs).label (grids s) (a x+j0.val*d x:ℕ) =
      (active s hs).label (grids s) (a y+j0.val*d y:ℕ)) :
    Covered (fun x (j : Fin K) => (active s hs).label (grids s) (a x+j.val*d x:ℕ))
      (labelBudget K s (anchorBudget K)) := by
  have h : ∀ x y, (active s hs).label (grids s) ((a x:ℝ)+j0.val*d x) =
      (active s hs).label (grids s) ((a y:ℝ)+j0.val*d y) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using hfix
  simpa only [Nat.cast_add,Nat.cast_mul] using
    anchor_labels hs (fun x => (a x:ℝ)) (fun x => (d x:ℝ)) j0 hr h

end MultiScale187.Scale
end

section
namespace MultiScale187.Scale
open Forms Finset

abbrev Live (j : ℕ) := ↥(Icc 21 (j+1))

theorem live_lo {j : ℕ} (s : Live j) : 21 ≤ s.val := (mem_Icc.mp s.property).1
theorem live_hi {j : ℕ} (s : Live j) : s.val ≤ j+1 := (mem_Icc.mp s.property).2

def perLabel (j K : ℕ) (B : ℕ → ℕ) := ∏ s : Live j, labelBudget K s.val (B s.val)
def ordinaryCount (j K : ℕ) := perLabel j K (globalBudget K)
def anchorCount (j K : ℕ) := perLabel j K (fun _ => anchorBudget K)

def ret (j K d : ℕ) : Prop :=
  ∀ s : Live j, ∀ i, ∃ k : ℤ,
    |(K:ℝ)*(active s.val (live_lo s)).slope i d - (k:ℝ)*grids s.val| ≤ 2

def frozen (j K a d : ℕ) : Prop :=
  ∀ i < K, (a+i*d)/block (j+2) = a/block (j+2)

variable {X : Type*} {j n K : ℕ} {a d : X → ℕ}

theorem joint_layer {s : ℕ} (hs : 21 ≤ s) (hn : s ≤ n+1)
    {u v : ℕ} (h : tag n u = tag n v) :
    (active s hs).label (grids s) u = (active s hs).label (grids s) v := by
  obtain ⟨i,hi⟩ : ∃ i : Fin (n+3), s=i.val+21 := ⟨⟨s-21,by omega⟩,by simp only; omega⟩
  subst s
  exact congrFun h i

theorem all_active_labels (B : ℕ → ℕ)
    (hl : ∀ s : Live j, Covered
      (fun x (i : Fin K) => (active s.val (live_lo s)).label (grids s.val) (a x+i.val*d x:ℕ))
      (labelBudget K s.val (B s.val)))
    (hf : ∀ x, frozen j K (a x) (d x))
    (ha : ∀ x y, ∃ r t : Fin K, tag n (a x+r.val*d x) = tag n (a y+t.val*d y)) :
    Covered (fun x (i : Fin K) => tag n (a x+i.val*d x)) (perLabel j K B) := by
  apply (Covered.all _ hl).refine
  intro x y he
  funext i l
  let s := l.val+21
  have hs : 21 ≤ s := by unfold s; omega
  by_cases h : s ≤ j+1
  · exact congrFun (congrFun he (⟨s,mem_Icc.mpr ⟨hs,h⟩⟩ : Live j)) i
  · have h' : j+2 ≤ s := by omega
    have eq (z : X) (u v : Fin K) :
        (active s hs).label (grids s) (a z+u.val*d z:ℕ) =
        (active s hs).label (grids s) (a z+v.val*d z:ℕ) := by
      have hh := freeze h' (((hf z) _ u.isLt).trans ((hf z) _ v.isLt).symm)
      exact congrArg Prod.fst (whole_frozen hs hh)
    obtain ⟨u,v,hxy⟩ := ha x y
    exact (eq x i u).trans ((congrFun hxy l).trans (eq y v i))

theorem ordinary_words (hf : ∀ x, frozen j K (a x) (d x))
    (ha : ∀ x y, ∃ r t : Fin K, tag n (a x+r.val*d x) = tag n (a y+t.val*d y)) :
    Covered (fun x (i : Fin K) => tag n (a x+i.val*d x)) (ordinaryCount j K) :=
  all_active_labels (globalBudget K) (fun s => global_label_nat (live_lo s) K a d) hf ha

theorem anchored_words (hn : j ≤ n) (hf : ∀ x, frozen j K (a x) (d x))
    (hr : ∀ x, ret j K (d x)) (t : Fin K)
    (ha : ∀ x y, tag n (a x+t.val*d x) = tag n (a y+t.val*d y)) :
    Covered (fun x (i : Fin K) => tag n (a x+i.val*d x)) (anchorCount j K) := by
  apply all_active_labels (fun _ => anchorBudget K) _ hf (fun x y => ⟨t,t,ha x y⟩)
  intro s
  exact anchor_label_nat (live_lo s) a d t (fun x => hr x s)
    (fun x y => joint_layer (live_lo s) ((live_hi s).trans (by omega)) (ha x y))

def perBand (j s : ℕ) := if 12*j ≤ 16*s then bandBudget j s else whole s ^ 2
def rareCount (j : ℕ) := ordinaryCount j (len j) * ∏ s : Live j, perBand j s.val

theorem all_bands
    (hh : ∀ x, ∀ s : Live j, 12*j ≤ 16*s.val →
      ShortAt j s.val (live_lo s) (a x) (d x)) :
    Covered (fun x (s : Live j) (i : Fin (len j)) =>
      (active s.val (live_lo s)).bands (a x+i.val*d x:ℕ))
      (∏ s : Live j, perBand j s.val) := by
  apply Covered.all
  intro s
  unfold perBand
  split
  · rename_i hl
    simpa only [Nat.cast_add,Nat.cast_mul] using short_band_words (live_lo s) hl
      (fun x => (a x:ℝ)) (fun x => (d x:ℝ)) (fun x => hh x s hl)
  · rw [pow_two]
    apply ((residue_cover a _ (whole_pos _)).pair (residue_cover d _ (whole_pos _))).refine
    intro x y he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    funext i
    have hmod : (a x+i.val*d x) % whole s.val = (a y+i.val*d y) % whole s.val := by
      rw [Nat.add_mod,Nat.add_mod (a y),Nat.mul_mod,Nat.mul_mod i.val (d y),hu,hv]
    have h1 := whole_mod (live_lo s) le_rfl (a x+i.val*d x)
    have h2 := whole_mod (live_lo s) le_rfl (a y+i.val*d y)
    rw [hmod] at h1
    exact congrArg Prod.snd (h1.trans h2.symm)

theorem rare_words (hc : ∀ x, Core j (a x) (d x))
    (ha : ∀ x y, ∃ r t : Fin (len j), joint n (a x+r.val*d x) = joint n (a y+t.val*d y))
    (hh : ∀ x, ∀ s : Live j, 12*j ≤ 16*s.val →
      ShortAt j s.val (live_lo s) (a x) (d x)) :
    Covered (fun x (i : Fin (len j)) => joint n (a x+i.val*d x)) (rareCount j) := by
  have ht : ∀ x y, ∃ r t : Fin (len j), tag n (a x+r.val*d x) = tag n (a y+t.val*d y) := by
    intro x y
    obtain ⟨r,t,h⟩ := ha x y
    exact ⟨r,t,joint_tag h⟩
  have h1 := ordinary_words (j:=j) (fun x => (hc x).2.2) ht
  apply (h1.pair (all_bands hh)).refine
  intro x y he
  obtain ⟨hu,hv⟩ := Prod.mk.inj he
  funext i l
  have hs : 21 ≤ l.val+21 := by omega
  by_cases h : l.val+21 ≤ j+1
  · exact Prod.ext (congrFun (congrFun hu i) l)
      (congrFun (congrFun hv (⟨_,mem_Icc.mpr ⟨hs,h⟩⟩ : Live j)) i)
  · obtain ⟨r,t,hxy⟩ := ha x y
    have hl : j+2 ≤ l.val+21 := by omega
    exact (frozen_at (hc x) hs hl i r).trans
      ((congrFun hxy l).trans (frozen_at (hc y) hs hl i t).symm)
end MultiScale187.Scale
end

section
namespace MultiScale187.Scale
open Finset

def long (j : ℕ) := 2^(8*j)
def short (j : ℕ) := 2^(3*j)

theorem long_half {j : ℕ} (hj : 21 ≤ j) : 2*long j ≤ len j := by
  unfold long len
  rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def regular (j r n a d : ℕ) : Prop :=
  ∀ t, t+r ≤ len j → Set.InjOn (fun i => tag n (a+i*d)) (Ico t (t+r))

def exceptional (j a d : ℕ) : Prop :=
  ∀ s : Live j, 12*j ≤ 16*s.val → ShortAt j s.val (live_lo s) a d

abbrev Coord (j : ℕ) := Σ s : Live j, Fin (active s.val (live_lo s)).D

theorem before_return {j r n : ℕ} (hn : j ≤ n) (a d : ℕ)
    (hmin : ∀ h, 0 < h → h < r → ¬ ret j h d) :
    regular j r n a d := by
  let S (i : Coord j) := grids i.1.val
  let L (s : Live j) := active s.val (live_lo s)
  let slope (i : Coord j) := (L i.1).slope i.2 (d:ℝ)
  let x (i : Coord j) := (L i.1).slope i.2 (a:ℝ)
  let e (i : Coord j) (p : ℕ) := (L i.1).xerr i.2 ((a:ℝ)+p*d)
  have he (i : Coord j) (p : ℕ) (_ : p < len j) : 0 ≤ e i p ∧ e i p ≤ 1 :=
    error_small (live_lo i.1) i.2 _
  have hm (u v : ℕ) (_hu : u < len j) (_hv : v < len j)
      (h : tag n (a+u*d) = tag n (a+v*d)) (i : Coord j) :
      mesh (S i) (x i+u*slope i-e i u) = mesh (S i) (x i+v*slope i-e i v) := by
    have hh := joint_layer (live_lo i.1) ((live_hi i.1).trans (by omega)) h
    have hX := congrFun (congrArg Prod.fst hh) i.2
    simp only [Nat.cast_add,Nat.cast_mul,Layer.label,Layer.ap_xcell] at hX
    exact hX
  have hnr (h : ℕ) (h0 : 0 < h) (hr : h < r) : ¬ Returns S slope h := by
    intro hret
    exact hmin h h0 hr (fun s i => hret ⟨s,i⟩)
  exact no_return_inj (S:=S) (d:=slope) (fun i => tag n (a+i*d)) x e he hm hnr

theorem all_separate {j n a d : ℕ}
    (h : Function.Injective (fun i : Fin (len j) => tag n (a+i.val*d))) :
    regular j (long j) n a d := by
  intro t ht u hu v hv he
  have hu' := (mem_Ico.mp hu).2.trans_le ht
  have hv' := (mem_Ico.mp hv).2.trans_le ht
  exact congrArg Fin.val (h (a₁:=⟨u,hu'⟩) (a₂:=⟨v,hv'⟩) he)

theorem small_exceptional {j h n a d : ℕ} (hn : j ≤ n)
    (hh : 0 < h) (hs : h ≤ short j) (hr : ret j h d)
    (hbad : ¬ regular j (long j) n a d) : exceptional j a d := by
  intro s _
  refine ⟨⟨h,hh,hs,hr s⟩,?_⟩
  intro i hin
  apply hbad
  apply all_separate
  intro u v he
  apply hin
  have h1 := joint_layer (live_lo s) ((live_hi s).trans (by omega)) he
  have h2 := congrFun (congrArg Prod.snd h1) i
  simp only [Nat.cast_add,Nat.cast_mul] at h2
  exact h2

theorem classify {j n : ℕ} (hn : j ≤ n) (a d : ℕ) :
    regular j (long j) n a d ∨
    (∃ r, short j < r ∧ r ≤ long j ∧ ret j r d ∧ regular j r n a d) ∨
    exceptional j a d := by
  classical
  by_cases h0 : regular j (long j) n a d
  · exact Or.inl h0
  right
  have hex : ∃ r, 0 < r ∧ r < long j ∧ ret j r d := by
    by_contra h
    exact h0 (before_return hn a d (fun r hr hh hret => h ⟨r,hr,hh,hret⟩))
  let r := Nat.find hex
  obtain ⟨hr,hh,hret⟩ : 0 < r ∧ r < long j ∧ ret j r d := Nat.find_spec hex
  rcases le_or_gt r (short j) with hs | hs
  · exact Or.inr (small_exceptional hn hr hs hret h0)
  · refine Or.inl ⟨r,hs,hh.le,hret,before_return hn a d ?_⟩
    intro k hk hlt hkr
    exact Nat.find_min hex hlt ⟨hk,hlt.trans hh,hkr⟩
end MultiScale187.Scale
end
