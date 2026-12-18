import Conjectures.Cuts.Refute70885568e017a18fede9321f.Geometry

-- An array of affine copies with two simultaneous families of incidences.

noncomputable section
namespace Kup
open Finset
open scoped Classical

abbrev Cell (q : ℕ) := Fin q × Fin q

structure ArrayGood (q : ℕ) (L ω δ : ℝ) (W G : Finset Wire) (V : Finset Pt)
    (P : Cell q → Pt → Pt) (f : Cell q → Wire → Wire) (A B : Finset Pt) : Prop where
  near : ∀ i v, v ∈ V → |(P i v).1| < δ ∧ |(P i v).2| < δ
  fixed : ∀ i v, v ∈ V → v.2 = v.1 → (P i v).2 = (P i v).1
  below : ∀ i v, v ∈ V → v.2 < v.1 → (P i v).2 < (P i v).1
  signs : ∀ i l, l ∈ W ∪ G → ∀ v ∈ V,
    (0 < gap (f i l) (P i v) ↔ 0 < gap l v) ∧
    (gap (f i l) (P i v) < 0 ↔ gap l v < 0)
  within : ∀ i v, v ∈ V → ∀ w ∈ V, v.1 < w.1 →
    (P i v).1 < (P i w).1 ∧ -δ < sec (P i v) (P i w)
  apart : ∀ i j, i ≠ j →
    (∀ v ∈ V, ∀ w ∈ V, (P i v).1 < (P j w).1) ∨
    (∀ v ∈ V, ∀ w ∈ V, (P j w).1 < (P i v).1)
  across : ∀ i j, i ≠ j → ∀ v ∈ V, ∀ w ∈ V, |sec (P i v) (P j w) - 1| < δ
  low : ∀ i l, l ∈ W → |(f i l).1| < δ
  high : ∀ i l, l ∈ G → L < (f i l).1
  inject : Set.InjOn (fun t : Cell q × Wire => (f t.1 t.2).1)
    (↑((univ : Finset (Cell q)) ×ˢ W) : Set (Cell q × Wire))
  bendA : Bend A (-ω-δ) (-ω+δ)
  bendB : Bend B (3-δ) (3+δ)
  nearA : ∀ p ∈ A, |p.1-1| < δ ∧ |p.2| < δ
  nearB : ∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ
  cardA : A.card ≤ q*W.card
  cardB : B.card ≤ q*W.card
  hitA : ∀ i l, l ∈ W → ∃ p ∈ A, gap (f i l) p = 0
  hitB : ∀ i l, l ∈ W → ∃ p ∈ B, gap (f i l) p = 0

def ArraySpec (q : ℕ) (L L' ω δ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
    ∀ (W G : Finset Wire) (V : Finset Pt),
      (∀ l ∈ W, |l.1| < η) →
      Set.InjOn Prod.fst (↑W : Set Wire) →
      (∀ l ∈ G, L' < l.1) →
      Chain V →
      (∀ v ∈ V, v.2 ≤ v.1) →
      (∀ v ∈ V, ∀ w ∈ V, v.1 < w.1 → -η < sec v w) →
      (∀ v ∈ V, v.2 = v.1 → ∀ l ∈ W ∪ G, ∀ k ∈ W ∪ G,
        gap l v = 0 → gap k v = 0 → l = k) →
      ∃ (P : Cell q → Pt → Pt) (f : Cell q → Wire → Wire) (A B : Finset Pt),
        ArrayGood q L ω δ W G V P f A B

end Kup
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

-- Transverse coordinates in the two limiting families.
def den (β γ d a t : ℝ) := 1 - γ*d*a + β*d*t
def jac (h β γ d a : ℝ) := h*(1 - γ*d*a) - β*d*a
def zed (h β γ d a t : ℝ) := (h*t+a)/den β γ d a t
def ordY (h _β γ d a t z : ℝ) := a^2/2*(1+γ*d*z)+h*t*z
def base (h β γ d a t : ℝ) : Pt :=
  let z := zed h β γ d a t
  (z, ordY h β γ d a t z)

def chord (h β γ d a b t u : ℝ) : ℝ :=
  if a = b then
    a^2/2*γ*d + h*(t + (h*u+a)*den β γ d a t / jac h β γ d a)
  else sec (base h β γ d a t) (base h β γ d b u)

variable {h β γ d a b c t u v : ℝ}

theorem zed_diff (ht : 0 < den β γ d a t) (hu : 0 < den β γ d a u) :
    zed h β γ d a u - zed h β γ d a t =
      (u-t) * jac h β γ d a / (den β γ d a t * den β γ d a u) := by
  unfold zed
  field_simp
  unfold den jac
  ring

theorem zed_lt (ht : 0 < den β γ d a t) (hu : 0 < den β γ d a u)
    (hj : 0 < jac h β γ d a) :
    zed h β γ d a t < zed h β γ d a u ↔ t < u := by
  rw [← sub_pos, zed_diff ht hu, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_right hj, sub_pos]

theorem chord_eq (ht : 0 < den β γ d a t) (hu : 0 < den β γ d b u)
    (hj : 0 < jac h β γ d a)
    (hh : zed h β γ d a t < zed h β γ d b u) :
    sec (base h β γ d a t) (base h β γ d b u) = chord h β γ d a b t u := by
  unfold chord
  split
  · subst b
    let x := zed h β γ d a t
    let y := zed h β γ d a u
    have he : (h*u+a)*den β γ d a t / jac h β γ d a * (y-x) = (u-t)*y := by
      unfold x y
      rw [zed_diff ht hu]
      unfold zed
      field_simp
    change (ordY h β γ d a u y - ordY h β γ d a t x) / (y-x) = _
    rw [div_eq_iff (sub_ne_zero.mpr (ne_of_gt hh))]
    unfold ordY
    linear_combination -h*he
  · rfl

theorem chord_lt (hh : 0 < h) (hu : 0 < den β γ d a u)
    (hj : 0 < jac h β γ d a) (hv : t < v) :
    chord h β γ d a a t u < chord h β γ d a a u v := by
  apply sub_pos.mp
  have he : chord h β γ d a a u v - chord h β γ d a a t u =
      h^2*(v-t)*den β γ d a u / jac h β γ d a := by
    simp only [chord, ↓reduceIte]
    field_simp
    unfold den jac
    ring
  rw [he]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hh) (sub_pos.mpr hv)) hu) hj


variable {ι : Type} {l : Filter ι} {D T U : ι → ℝ}

theorem lim_zed (h β γ a : ℝ) (hd : Tendsto D l (𝓝 0)) (ht : Tendsto T l (𝓝 0)) :
    Tendsto (fun i => zed h β γ (D i) a (T i)) l (𝓝 a) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => zed h β γ p.1 a p.2) (0,0) := by
    unfold zed den
    fun_prop (disch := norm_num)
  simpa [Function.comp_def, zed, den] using hc.tendsto.comp (hd.prodMk_nhds ht)

theorem lim_y (h β γ a : ℝ) (hd : Tendsto D l (𝓝 0)) (ht : Tendsto T l (𝓝 0)) :
    Tendsto (fun i => (base h β γ (D i) a (T i)).2) l (𝓝 (a^2/2)) := by
  have he := (tendsto_const_nhds (x := a^2/2)).mul
    ((tendsto_const_nhds (x := 1)).add
      (((tendsto_const_nhds (x := γ)).mul hd).mul (lim_zed h β γ a hd ht)))
  have hf := he.add (((tendsto_const_nhds (x := h)).mul ht).mul (lim_zed h β γ a hd ht))
  simpa [base,ordY] using hf

theorem lim_chord (β γ a b : ℝ) (hh : 0 < h)
    (hd : Tendsto D l (𝓝 0)) (ht : Tendsto T l (𝓝 0)) (hu : Tendsto U l (𝓝 0)) :
    Tendsto (fun i => chord h β γ (D i) a b (T i) (U i)) l (𝓝 ((a+b)/2)) := by
  by_cases hab : a = b
  · subst b
    let C := fun p : ℝ × ℝ × ℝ => chord h β γ p.1 a a p.2.1 p.2.2
    have hc : ContinuousAt C (0,0,0) := by
      simp only [C,chord,↓reduceIte,den,jac]
      fun_prop (disch := simp [hh.ne'])
    have he : C (0,0,0) = (a+a)/2 := by
      simp [C,chord,den,jac]
      field_simp
    rw [← he]
    have hx := hc.tendsto.comp (hd.prodMk_nhds (ht.prodMk_nhds hu))
    simpa only [C,Function.comp_def] using hx
  · have h₁ := (lim_y h β γ b hd hu).sub (lim_y h β γ a hd ht)
    have h₂ := (lim_zed h β γ b hd hu).sub (lim_zed h β γ a hd ht)
    have h₃ := h₁.div h₂ (sub_ne_zero.mpr (Ne.symm hab))
    rw [show (a+b)/2 = (b^2/2-a^2/2)/(b-a) by
      rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hab))]; ring]
    simp only [chord,hab,↓reduceIte]
    exact h₃

-- The four independent small parameters allow all slope gaps inside a group.
structure Box (h β γ : ℝ) (Λ : Finset ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  den_pos : ∀ d t, |d| < r → |t| < r → ∀ a ∈ Λ, 0 < den β γ d a t
  jac_pos : ∀ d, |d| < r → ∀ a ∈ Λ, 0 < jac h β γ d a
  zlt : ∀ d t u, |d| < r → |t| < r → |u| < r →
    ∀ a ∈ Λ, ∀ b ∈ Λ, a < b → zed h β γ d a t < zed h β γ d b u
  clt : ∀ d t u v, |d| < r → |t| < r → |u| < r → |v| < r →
    ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ c ∈ Λ, a < c →
    chord h β γ d a b t u < chord h β γ d b c u v

theorem box_exists (h β γ : ℝ) (Λ : Finset ℝ) (hh : 0 < h) :
    ∃ r, Box h β γ Λ r := by
  let O : ℝ × ℝ × ℝ × ℝ := (0,0,0,0)
  have hd : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => x.1) (𝓝 O) (𝓝 0) :=
    continuousAt_fst
  have ht : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) (𝓝 O) (𝓝 0) := by
    change ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) O
    fun_prop
  have hu : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1) (𝓝 O) (𝓝 0) := by
    change ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1) O
    fun_prop
  have hv : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) (𝓝 O) (𝓝 0) := by
    change ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) O
    fun_prop
  have hall : ∀ᶠ x in 𝓝 O, ∀ a ∈ Λ,
      (0 < den β γ x.1 a x.2.1 ∧ 0 < jac h β γ x.1 a) ∧
      ∀ b ∈ Λ,
      (a < b → zed h β γ x.1 a x.2.1 < zed h β γ x.1 b x.2.2.1) ∧
      ∀ c ∈ Λ, a < c →
        chord h β γ x.1 a b x.2.1 x.2.2.1 < chord h β γ x.1 b c x.2.2.1 x.2.2.2 := by
    refine (eventually_all_finset Λ).2 fun a _ => Eventually.and (Eventually.and ?_ ?_) ?_
    · have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => den β γ x.1 a x.2.1) O := by
        unfold den
        fun_prop
      exact continuousAt_const.eventually_lt hc (by simp [O,den])
    · have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => jac h β γ x.1 a) O := by
        unfold jac
        fun_prop
      exact continuousAt_const.eventually_lt hc (by simp [O,jac,hh])
    refine (eventually_all_finset Λ).2 fun b _ => Eventually.and ?_ ?_
    · by_cases hab : a < b
      · exact ((lim_zed h β γ a hd ht).eventually_lt
          (lim_zed h β γ b hd hu) hab).mono fun _ he _ => he
      · exact Eventually.of_forall fun _ h' => (hab h').elim
    refine (eventually_all_finset Λ).2 fun c _ => ?_
    by_cases hac : a < c
    · exact ((lim_chord β γ a b hh hd ht hu).eventually_lt
        (lim_chord β γ b c hh hd hu hv) (by linarith)).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ h' => (hac h').elim
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp hall
  have h0 : |(0:ℝ)| < r := by simpa using hr
  have K (d t u v : ℝ) (hd' : |d| < r) (ht' : |t| < r) (hu' : |u| < r) (hv' : |v| < r) :
      dist (d,t,u,v) O < r := by simp [Prod.dist_eq, O, hd',ht',hu',hv']
  exact ⟨r,hr,
    fun d t h₁ h₂ a ha => (H (K d t 0 0 h₁ h₂ h0 h0) a ha).1.1,
    fun d h₁ a ha => (H (K d 0 0 0 h₁ h0 h0 h0) a ha).1.2,
    fun d t u h₁ h₂ h₃ a ha b hb => ((H (K d t u 0 h₁ h₂ h₃ h0) a ha).2 b hb).1,
    fun d t u v h₁ h₂ h₃ h₄ a ha b hb c hc =>
      ((H (K d t u v h₁ h₂ h₃ h₄) a ha).2 b hb).2 c hc⟩

def Up (S : Finset ι) (v : ι → Pt) : Prop :=
  Set.InjOn (fun i => (v i).1) (↑S : Set ι) ∧
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (v i).1 < (v j).1 → (v j).1 < (v k).1 →
    sec (v i) (v j) < sec (v j) (v k)

theorem Box.up {S : Finset ι} {Λ : Finset ℝ} {r : ℝ}
    (Q : Box h β γ Λ r) (hh : 0 < h) (hd : |d| < r)
    {A T : ι → ℝ} (ha : ∀ i ∈ S, A i ∈ Λ)
    (ht : ∀ i ∈ S, |T i| < r)
    (hin : ∀ i ∈ S, ∀ j ∈ S, A i = A j → T i = T j → i = j) :
    Up S (fun i => base h β γ d (A i) (T i)) := by
  let z := fun i => zed h β γ d (A i) (T i)
  have hp (i) (hi : i ∈ S) := Q.den_pos d _ hd (ht i hi) _ (ha i hi)
  have hjc (i) (hi : i ∈ S) := Q.jac_pos d hd _ (ha i hi)
  have hle (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hz : z i ≤ z j) : A i ≤ A j := by
    exact le_of_not_gt fun h' => hz.not_gt
      (Q.zlt d _ _ hd (ht j hj) (ht i hi) _ (ha j hj) _ (ha i hi) h')
  constructor
  · intro i hi j hj he
    change z i = z j at he
    have e := le_antisymm (hle i hi j hj he.le) (hle j hj i hi he.ge)
    apply hin i hi j hj e
    have h₁ := hp j hj
    unfold z at he
    rw [← e] at h₁ he
    apply sub_eq_zero.mp
    rw [← sub_eq_zero, zed_diff h₁ (hp i hi), div_eq_zero_iff] at he
    rcases he with h'|h'
    · exact (mul_eq_zero.mp h').resolve_right (hjc i hi).ne'
    · exact False.elim ((mul_pos h₁ (hp i hi)).ne' h')
  intro i hi j hj k hk hij hjk
  change z i < z j at hij
  change z j < z k at hjk
  rw [chord_eq (hp i hi) (hp j hj) (hjc i hi) hij,
    chord_eq (hp j hj) (hp k hk) (hjc j hj) hjk]
  have h₁ := hle i hi j hj hij.le
  have h₂ := hle j hj k hk hjk.le
  rcases (h₁.trans h₂).lt_or_eq with e | e
  · exact Q.clt _ _ _ _ hd (ht i hi) (ht j hj) (ht k hk)
      _ (ha i hi) _ (ha j hj) _ (ha k hk) e
  have e' := le_antisymm h₁ (h₂.trans e.ge)
  have h₃ := hp k hk
  have h₄ := hij.trans hjk
  unfold z at h₄
  rw [← e] at h₃ h₄
  rw [← e, ← e']
  have h₅ := hp j hj
  rw [← e'] at h₅
  exact chord_lt hh h₅ (hjc i hi)
    ((zed_lt (hp i hi) h₃ (hjc i hi)).mp h₄)

theorem Up.scale {S : Finset ι} {V : ι → Pt} (hv : Up S V) (hd : 0 < d) :
    Up S (fun i => (d*(V i).1,d^2*(V i).2)) := by
  constructor
  · intro i hi j hj he
    exact hv.1 hi hj (mul_left_cancel₀ hd.ne' he)
  intro i hi j hj k hk hij hjk
  have he (a b : Pt) :
      sec (d*a.1,d^2*a.2) (d*b.1,d^2*b.2) = d*sec a b := by
    simp only [sec, ← mul_sub]
    rw [pow_two,mul_assoc,mul_div_mul_left _ _ hd.ne',mul_div_assoc]
  rw [he, he]
  exact (mul_lt_mul_of_pos_left (hv.2 i hi j hj k hk
    ((mul_lt_mul_iff_right₀ hd).mp hij) ((mul_lt_mul_iff_right₀ hd).mp hjk)) hd)

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {ι κ : Type} {S : Finset ι} {V : ι → Pt} {l : Filter κ}

theorem limSec {f g : κ → Pt} {p q : Pt}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 q)) (h : p.1 ≠ q.1) :
    Tendsto (fun e => sec (f e) (g e)) l (𝓝 (sec p q)) :=
  (hg.snd_nhds.sub hf.snd_nhds).div (hg.fst_nhds.sub hf.fst_nhds) (sub_ne_zero.mpr h.symm)

theorem stableNe {a b : ℝ} {f g : κ → ℝ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) (hne : a ≠ b) : ∀ᶠ e in l, f e ≠ g e := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf.eventually_lt hg h).mono fun _ hh => hh.ne
  · exact (hg.eventually_lt hf h).mono fun _ hh => hh.ne'

theorem stableInj {v : ι → ℝ} {f : κ → ι → ℝ} (h : Set.InjOn v (↑S : Set ι))
    (hf : ∀ i ∈ S, Tendsto (fun e => f e i) l (𝓝 (v i))) :
    ∀ᶠ e in l, Set.InjOn (f e) (↑S : Set ι) := by
  suffices hh : ∀ᶠ e in l, ∀ i ∈ S, ∀ j ∈ S, f e i = f e j → i = j from
    hh.mono fun _ he _ hi _ hj => he _ hi _ hj
  refine (eventually_all_finset S).2 fun i hi =>
    (eventually_all_finset S).2 fun j hj => ?_
  by_cases h' : i = j
  · exact Eventually.of_forall fun _ _ => h'
  exact (stableNe (hf i hi) (hf j hj) (fun e => h' (h hi hj e))).mono
    fun _ hn he => (hn he).elim

theorem Up.stable {f : κ → ι → Pt} (h : Up S V)
    (hf : ∀ i ∈ S, Tendsto (fun e => f e i) l (𝓝 (V i))) :
    ∀ᶠ e in l, Up S (f e) := by
  refine Eventually.and (stableInj h.1 (fun i hi => (hf i hi).fst_nhds)) ?_
  have he : ∀ᶠ e in l, ∀ i ∈ S, ∀ j ∈ S, (f e i).1 < (f e j).1 → (V i).1 < (V j).1 := by
    refine (eventually_all_finset S).2 fun i hi =>
      (eventually_all_finset S).2 fun j hj => ?_
    rcases lt_trichotomy (V i).1 (V j).1 with hk|hk|hk
    · exact Eventually.of_forall fun _ _ => hk
    · have hij := h.1 hi hj hk
      subst j
      exact Eventually.of_forall fun _ hlt => (lt_irrefl _ hlt).elim
    exact ((hf j hj).fst_nhds.eventually_lt (hf i hi).fst_nhds hk).mono
      fun _ h₁ h₂ => (h₁.not_gt h₂).elim
  refine (eventually_all_finset S).2 fun i hi =>
    (eventually_all_finset S).2 fun j hj =>
    (eventually_all_finset S).2 fun k hk => ?_
  by_cases hij : (V i).1 < (V j).1
  · by_cases hjk : (V j).1 < (V k).1
    · exact ((limSec (hf i hi) (hf j hj) hij.ne).eventually_lt
        (limSec (hf j hj) (hf k hk) hjk.ne) (h.2 i hi j hj k hk hij hjk)).mono
        fun _ hs _ _ => hs
    exact he.mono fun _ hs _ h' => (hjk (hs j hj k hk h')).elim
  exact he.mono fun _ hs h' _ => (hij (hs i hi j hj h')).elim

def phys (h α s e : ℝ) (v : Pt) : Pt :=
  (h + α*v.1 + s*e*v.2, v.1)

variable {h α s e δ : ℝ}

theorem secback (p q : Pt) (hne : p.1 ≠ q.1) :
    1 / sec (phys h α s e p) (phys h α s e q) = α + s*e*sec p q := by
  simp only [sec,phys,one_div,inv_div]
  have hn := sub_ne_zero.mpr hne.symm
  field_simp
  ring

theorem revertSec (p q : Pt) : sec p q = sec q p := by
  unfold sec
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

theorem Up.physical (hv : Up S V) (he : 0 < e)
    (hx : Set.InjOn (fun i => (phys h α s e (V i)).1) (↑S : Set ι))
    (hy : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      let m := sec (phys h α s e (V i)) (phys h α s e (V j))
      1/α-δ < m ∧ m < 1/α+δ ∧ 0 < s*m) :
    Bend (S.image fun i => phys h α s e (V i)) (1/α-δ) (1/α+δ) := by
  let u := fun i => phys h α s e (V i)
  have hn (i j) (hij : (u i).1 < (u j).1) : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hij
  constructor
  · intro p hp q hq heq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    rw [hx hi hj heq]
  constructor
  · intro p hp q hq hij
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact ⟨(hy i hi j hj (hn i j hij)).1,(hy i hi j hj (hn i j hij)).2.1⟩
  intro p hp q hq r hr hij hjk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  have h₁ := (hy i hi j hj (hn i j hij)).2.2
  have h₂ := (hy j hj k hk (hn j k hjk)).2.2
  have nz₁ : (V i).1 ≠ (V j).1 := fun hh => hn i j hij (hv.1 hi hj hh)
  have nz₂ : (V j).1 ≠ (V k).1 := fun hh => hn j k hjk (hv.1 hj hk hh)
  rcases lt_trichotomy 0 s with hs|hs|hs
  · have h₃ := (mul_pos_iff_of_pos_left hs).mp h₁
    have h₄ := (mul_pos_iff_of_pos_left hs).mp h₂
    have a : (V i).1 < (V j).1 :=
      sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hij)).mp h₃)
    have b : (V j).1 < (V k).1 :=
      sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hjk)).mp h₄)
    rw [← one_div_lt_one_div h₃ h₄,secback _ _ nz₁,secback _ _ nz₂]
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (hv.2 i hi j hj k hk a b) (mul_pos hs he)) _
  · rw [← hs,zero_mul] at h₁
    exact (lt_irrefl _ h₁).elim
  have h₃ := ((mul_pos_iff.mp h₁).resolve_left (fun t => hs.not_gt t.1)).2
  have h₄ := ((mul_pos_iff.mp h₂).resolve_left (fun t => hs.not_gt t.1)).2
  have a : (V j).1 < (V i).1 :=
    sub_neg.mp (by simpa only [zero_mul,phys] using (div_lt_iff₀ (sub_pos.mpr hij)).mp h₃)
  have b : (V k).1 < (V j).1 :=
    sub_neg.mp (by simpa only [zero_mul,phys] using (div_lt_iff₀ (sub_pos.mpr hjk)).mp h₄)
  rw [← one_div_lt_one_div_of_neg h₃ h₄,secback _ _ nz₁,secback _ _ nz₂,
    revertSec (V i) (V j),revertSec (V j) (V k)]
  exact add_lt_add_right (mul_lt_mul_of_neg_left
    (hv.2 k hk j hj i hi b a) (mul_neg_of_neg_of_pos hs he)) _

def Nearby (h α s e δ : ℝ) (v : Pt) : Prop :=
  |(phys h α s e v).1-h| < δ ∧ |(phys h α s e v).2| < δ

theorem nearLim {E : κ → ℝ} {f : κ → Pt} {a : ℝ} {p : Pt}
    (he : Tendsto E l (𝓝 a)) (hf : Tendsto f l (𝓝 p)) :
    Tendsto (fun t => phys h α s (E t) (f t)) l (𝓝 (phys h α s a p)) := by
  unfold phys
  exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hf.fst_nhds)).add
    ((tendsto_const_nhds.mul he).mul hf.snd_nhds)).prodMk_nhds hf.fst_nhds

theorem nearEvt {E : κ → ℝ} {f : κ → Pt} {a : ℝ} {p : Pt}
    (he : Tendsto E l (𝓝 a)) (hf : Tendsto f l (𝓝 p))
    (hn : Nearby h α s a δ p) :
    ∀ᶠ t in l, Nearby h α s (E t) δ (f t) := by
  have h₁ := nearLim (h := h) (α := α) (s := s) he hf
  exact Eventually.and
    ((h₁.fst_nhds.sub tendsto_const_nhds).abs.eventually_lt tendsto_const_nhds hn.1)
    (h₁.snd_nhds.abs.eventually_lt tendsto_const_nhds hn.2)

theorem Up.warp {f : ℝ → ι → Pt} (h : ℝ) (hv : Up S V)
    (ha : α ≠ 0) (hs : 0 < s*(1/α)) (hδ : 0 < δ)
    (hf : ∀ i ∈ S, Tendsto (fun e => f e i) (𝓝 0) (𝓝 (V i))) :
    ∀ᶠ e in 𝓝 0, 0 < e →
    Bend (S.image fun i => phys h α s e (f e i)) (1/α-δ) (1/α+δ) := by
  let g := fun e i => phys h α s e (f e i)
  let u := fun i => phys h α s 0 (V i)
  have hg (i) (hi : i ∈ S) : Tendsto (fun e => g e i) (𝓝 0) (𝓝 (u i)) :=
    nearLim tendsto_id (hf i hi)
  have hx : Set.InjOn (fun i => (u i).1) (↑S : Set ι) := by
    intro i hi j hj heq
    simp only [u,phys,mul_zero,zero_mul,add_zero,add_right_inj] at heq
    exact hv.1 hi hj (mul_left_cancel₀ ha heq)
  have hi' : ∀ᶠ e in 𝓝 0, Set.InjOn (fun i => (g e i).1) (↑S : Set ι) :=
    stableInj hx fun i hi => (hg i hi).fst_nhds
  have hh : ∀ᶠ e in 𝓝 0, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      let m := sec (g e i) (g e j)
      1/α-δ < m ∧ m < 1/α+δ ∧ 0 < s*m := by
    refine (eventually_all_finset S).2 fun i hi =>
      (eventually_all_finset S).2 fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have ht := limSec (hg i hi) (hg j hj) (fun eq => hij (hx hi hj eq))
    have heq : sec (u i) (u j) = 1/α := by
      have ne : (V i).1 ≠ (V j).1 := fun eq => hij (hv.1 hi hj eq)
      have hp := secback (h := h) (α := α) (s := s) (e := 0) (V i) (V j) ne
      simp only [mul_zero,zero_mul,add_zero,one_div] at hp
      rw [one_div]
      exact inv_eq_iff_eq_inv.mp hp
    rw [heq] at ht
    have h₁ := (tendsto_const_nhds (x := 1/α-δ)).eventually_lt ht (by linarith)
    have h₂ := ht.eventually_lt (tendsto_const_nhds (x := 1/α+δ)) (by linarith)
    have h₃ := tendsto_const_nhds.eventually_lt (tendsto_const_nhds.mul ht) hs
    exact (h₁.and (h₂.and h₃)).mono fun _ h₄ _ => h₄
  filter_upwards [hv.stable hf, hi', hh] with e h₁ h₂ h₃ he
  exact h₁.physical he h₂ h₃

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

-- Two linear equations in the height and transverse deviation.
structure System2 where
  J : ℝ
  K : ℝ
  D : ℝ
  T : ℝ
  R : ℝ
  A : ℝ

def det2 (b : System2) := b.J*b.D - b.T*b.K

def solve2 (b : System2) : Pt :=
  let z := (b.R*b.D + b.T*b.A) / det2 b
  (z, (b.A + b.K*z)/b.D)

def Good2 (b : System2) : Prop := b.D ≠ 0 ∧ det2 b ≠ 0

def Eq2 (b : System2) (v : Pt) : Prop :=
  b.J*v.1 - b.T*v.2 = b.R ∧ b.D*v.2 = b.A + b.K*v.1

theorem solve2_spec (b : System2) (hb : Good2 b) : Eq2 b (solve2 b) := by
  have hy : b.D*(solve2 b).2 = b.A + b.K*(solve2 b).1 :=
    mul_div_cancel₀ _ hb.1
  have hz : (solve2 b).1 * det2 b = b.R*b.D + b.T*b.A :=
    div_mul_cancel₀ _ hb.2
  refine ⟨mul_left_cancel₀ hb.1 ?_,hy⟩
  unfold det2 at hz
  linear_combination hz - b.T*hy

def coeff (h α s γ e r t c : ℝ) : System2 where
  J := 1+(1-α)*t-γ*r-(2/h)*e*r*t
  K := γ*(r^2/2)+h*t+(e*r^2/h)*t
  D := 1-e*r^2/2
  T := e*(s*t+r)
  R := h*t+r+c
  A := r^2/2

def point (h α s γ e r t c : ℝ) := solve2 (coeff h α s γ e r t c)

variable {h α s γ e r t c d a u : ℝ}

theorem good_zero (hd : 0 < den (1-α) γ d a u) :
    Good2 (coeff h α s γ 0 (d*a) (d*u) c) := by
  simp only [Good2,coeff,det2]
  constructor
  · norm_num
  convert hd.ne' using 1
  unfold den
  ring

theorem point_zero (h α s γ d a u : ℝ) :
    point h α s γ 0 (d*a) (d*u) 0 =
      let p := base h (1-α) γ d a u
      (d*p.1,d^2*p.2) := by
  simp only [point,base,ordY,solve2,coeff,det2,zed,den,zero_mul,mul_zero,
    zero_div,add_zero,sub_zero,div_one,mul_one]
  ext <;> ring

theorem point_cont (hb : Good2 (coeff h α s γ e r t c)) :
    ContinuousAt (fun x : ℝ × ℝ => point h α s γ x.1 r t x.2) (e,c) := by
  have h₁ := hb.1
  have h₂ := hb.2
  simp only [point,solve2,det2,coeff]
  fun_prop (disch := first | exact h₁ | exact h₂)

theorem good_evt (hb : Good2 (coeff h α s γ 0 r t c)) :
    ∀ᶠ e in 𝓝 0, Good2 (coeff h α s γ e r t c) := by
  have h₁ : ContinuousAt (fun e => (coeff h α s γ e r t c).D) 0 := by
    simp only [coeff]
    fun_prop
  have h₂ : ContinuousAt (fun e => det2 (coeff h α s γ e r t c)) 0 := by
    simp only [det2,coeff]
    fun_prop
  exact Eventually.and (stableNe h₁ tendsto_const_nhds hb.1)
    (stableNe h₂ tendsto_const_nhds hb.2)

def U (w : ℝ) (p : Pt) := p.1 - 1 + w*p.2
def V (p : Pt) := p.1/2 - 1 - p.2/6
def Et (t c : ℝ) (p : Pt) := p.2 - t*(p.1-p.2) - c
def Ft (w t e : ℝ) (p : Pt) := U w p + e*t*p.2
def Gt (t e : ℝ) (p : Pt) := V p - e*t*p.2

theorem column_eq (w : ℝ) {v : Pt}
    (hv : Eq2 (coeff 1 (-w) (-1) (w+1/3) e r t c) v) :
    let p := phys 1 (-w) (-1) e v
    Et t c p + 2*r*Gt t e p = 0 ∧ Ft w t e p - e*r^2*Gt t e p = 0 := by
  rcases hv with ⟨h₁,h₂⟩
  simp only [coeff] at h₁ h₂
  simp only [Et,Ft,Gt,U,V,phys]
  constructor
  · linear_combination h₁
  · linear_combination -e*h₂

theorem row_eq (w : ℝ) {v : Pt}
    (hv : Eq2 (coeff 2 (1/3) 1 (w+1/3) e r t c) v) :
    let p := phys 2 (1/3) 1 e v
    Et t c p - r*Ft w t e p = 0 ∧ Gt t e p - e*r^2/4*Ft w t e p = 0 := by
  rcases hv with ⟨h₁,h₂⟩
  simp only [coeff] at h₁ h₂
  simp only [Et,Ft,Gt,U,V,phys]
  constructor
  · linear_combination h₁
  · linear_combination e/2*h₂

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

structure Frame where
  w : ℝ
  e : ℝ
  x : ℝ
  y : ℝ

namespace Frame

variable (u : Frame)

def P := u.x + u.y/2
def R := u.x*u.w - u.y/6
def S := u.x + u.y
def A := u.e*(u.x-u.y)
def det := 1+u.P+u.R+u.P*u.A
def B (m : ℝ) := 1+(1-m)*u.R+m*u.A
def N (m : ℝ) := m-(1-m)*u.P
def C (m c : ℝ) := c+(1-m)*u.S
def slope (m : ℝ) := u.N m/u.B m
def move (σ : ℝ) (l : Wire) : Wire :=
  (u.slope l.1,u.C l.1 (σ*l.2)/u.B l.1)

def forward (σ : ℝ) (p : Pt) : Pt :=
  let b := σ*(p.1-p.2)
  let z := (σ*p.2+u.S-u.P*b)/u.det
  (b+(1+u.A)*z,z)

theorem gap_mul (σ : ℝ) (l : Wire) (v : Pt) (hb : 0 < u.B l.1) :
    u.B l.1 * gap (u.move σ l) v =
      u.N l.1*v.1 + u.C l.1 (σ*l.2) - u.B l.1*v.2 := by
  simp only [gap,atX,move,slope]
  field_simp

theorem gap_fwd (σ : ℝ) (l : Wire) (p : Pt) (hd : 0 < u.det) (hb : 0 < u.B l.1) :
    u.B l.1 * gap (u.move σ l) (u.forward σ p) = σ*gap l p := by
  rw [gap_mul u σ l _ hb]
  have he : (u.forward σ p).2*u.det = σ*p.2+u.S-u.P*(σ*(p.1-p.2)) :=
    div_mul_cancel₀ _ hd.ne'
  have h₁ : (u.forward σ p).1 = σ*(p.1-p.2)+(1+u.A)*(u.forward σ p).2 := rfl
  rw [h₁]
  unfold det at he
  unfold N B C gap atX
  linear_combination (l.1-1)*he

theorem gap_zero (σ : ℝ) (l : Wire) (v : Pt) (hb : 0 < u.B l.1) (hm : l.1 < 1)
    (he : Et (l.1/(1-l.1)) (σ*l.2/(1-l.1)) v +
      u.x * Ft u.w (l.1/(1-l.1)) u.e v +
      u.y * Gt (l.1/(1-l.1)) u.e v = 0) :
    gap (u.move σ l) v = 0 := by
  apply (mul_eq_zero.mp (show u.B l.1 * gap (u.move σ l) v = 0 from ?_)).resolve_left hb.ne'
  rw [gap_mul u σ l v hb]
  have hd := sub_pos.mpr hm
  unfold Et Ft Gt U V at he
  unfold B N C P R S A
  linear_combination (norm := (field_simp;ring)) -(1-l.1)*he

theorem slope_mono {m n : ℝ} (hd : 0 < u.det) (hm : 0 < u.B m)
    (hn : 0 < u.B n) (hlt : m < n) : u.slope m < u.slope n := by
  rw [slope,slope,div_lt_div_iff₀ hm hn,← sub_pos]
  convert mul_pos (sub_pos.mpr hlt) hd using 1
  unfold N B det
  ring

theorem time_sec {p q : Pt} {σ : ℝ} (hs : 0 < σ) (hd : 0 < u.det)
    (hp : p.1 < q.1) (hb : 0 < u.B (sec p q)) :
    (u.forward σ p).1 < (u.forward σ q).1 ∧
    sec (u.forward σ p) (u.forward σ q) = u.slope (sec p q) := by
  have hz (v : Pt) : (u.forward σ v).2*u.det = σ*v.2+u.S-u.P*(σ*(v.1-v.2)) :=
    div_mul_cancel₀ _ hd.ne'
  have hx (v : Pt) : (u.forward σ v).1 = σ*(v.1-v.2)+(1+u.A)*(u.forward σ v).2 := rfl
  have h₀ : sec p q*(q.1-p.1) = q.2-p.2 := div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
  have h₁ : ((u.forward σ q).2-(u.forward σ p).2)*u.det =
      σ*(q.1-p.1)*u.N (sec p q) := by
    unfold N
    linear_combination hz q - hz p - σ*(1+u.P)*h₀
  have h₂ : ((u.forward σ q).1-(u.forward σ p).1)*u.det =
      σ*(q.1-p.1)*u.B (sec p q) := by
    rw [hx, hx]
    unfold N det at h₁
    unfold B det
    linear_combination (1+u.A)*h₁ + σ*(1+u.P+u.R+u.P*u.A)*h₀
  have hu := sub_pos.mp ((mul_pos_iff_of_pos_right hd).mp
    (h₂.symm ▸ mul_pos (mul_pos hs (sub_pos.mpr hp)) hb :
      0 < ((u.forward σ q).1-(u.forward σ p).1)*u.det))
  refine ⟨hu,?_⟩
  change ((u.forward σ q).2-(u.forward σ p).2) / _ = _ / _
  rw [div_eq_div_iff (sub_pos.mpr hu).ne' hb.ne']
  apply mul_right_cancel₀ hd.ne'
  linear_combination u.B (sec p q)*h₁ - u.N (sec p q)*h₂

end Frame

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {q : ℕ} {h α s γ d η δ ε : ℝ} {A : Fin q → ℝ} {W : Finset Wire}

def scaled (d m : ℝ) := m/(1-m)/d
def bar (l : Wire) (σ : ℝ) := σ*l.2/(1-l.1)

def sample (A : Fin q → ℝ) (h α s γ d σ e : ℝ) (i : Fin q × Wire) : Pt :=
  point h α s γ e (d*A i.1) (i.2.1/(1-i.2.1)) (bar i.2 σ)

def marker (A : Fin q → ℝ) (h α s γ d σ e : ℝ) (i : Fin q × Wire) : Pt :=
  phys h α s e (sample A h α s γ d σ e i)

def labels (q : ℕ) (W : Finset Wire) := (univ : Finset (Fin q)) ×ˢ W

def side (W : Finset Wire) (A : Fin q → ℝ) (h α s γ d σ e : ℝ) : Finset Pt :=
  (labels q W).image (marker A h α s γ d σ e)

theorem side_card (W : Finset Wire) (A : Fin q → ℝ) (h α s γ d σ e : ℝ) :
    (side W A h α s γ d σ e).card ≤ q*W.card := by
  refine card_image_le.trans ?_
  simp [labels]

theorem marker_mem (A : Fin q → ℝ) (h α s γ d σ e : ℝ) (i : Fin q)
    {l : Wire} (hl : l ∈ W) :
    marker A h α s γ d σ e (i,l) ∈ side W A h α s γ d σ e :=
  mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,hl⟩)

def normPt (h α γ d a u : ℝ) : Pt :=
  let p := base h (1-α) γ d a u
  (d*p.1,d^2*p.2)

theorem sample_zero (A : Fin q → ℝ) (h α s γ : ℝ) (hd : 0 < d) (i : Fin q × Wire) :
    sample A h α s γ d 0 0 i = normPt h α γ d (A i.1) (scaled d i.2.1) := by
  unfold sample normPt
  rw [← point_zero h α s γ d,scaled,mul_div_cancel₀ _ hd.ne']
  simp [bar]

theorem scaled_inj (hd : 0 < d) {m n : ℝ} (hm : m < 1) (hn : n < 1)
    (h' : scaled d m = scaled d n) : m = n := by
  have eq := (div_left_inj₀ hd.ne').mp h'
  have h₁ := (div_eq_div_iff (sub_pos.mpr hm).ne' (sub_pos.mpr hn).ne').mp eq
  linear_combination h₁

theorem limNorm (h α γ a : ℝ) :
    Tendsto (fun t : ℝ × ℝ => normPt h α γ t.1 a t.2) (𝓝 (0,0)) (𝓝 (0,0)) := by
  have h₁ : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
  have h₂ : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 (0,0)) (𝓝 0) := continuousAt_snd
  have ht := (h₁.mul (lim_zed h (1-α) γ a h₁ h₂)).prodMk_nhds
    ((h₁.pow 2).mul (lim_y h (1-α) γ a h₁ h₂))
  simpa [normPt,base] using ht

structure Size (A : Fin q → ℝ) (h α s γ δ ε : ℝ) : Prop where
  box : Box h (1-α) γ (univ.image A) ε
  near : ∀ d u, |d| < ε → |u| < ε → ∀ i, Nearby h α s 0 δ (normPt h α γ d (A i) u)

set_option maxHeartbeats 800000 in
theorem size_exists (A : Fin q → ℝ) (α s γ : ℝ) (hh : 0 < h) (hδ : 0 < δ) :
    ∃ ε, Size A h α s γ δ ε := by
  obtain ⟨r,Q⟩ := box_exists h (1-α) γ (univ.image A) hh
  have ht : ∀ᶠ t : ℝ × ℝ in 𝓝 (0,0), ∀ i, Nearby h α s 0 δ (normPt h α γ t.1 (A i) t.2) := by
    refine eventually_all.mpr fun i => nearEvt tendsto_const_nhds (limNorm h α γ (A i)) ?_
    simp [Nearby,phys,hδ]
  obtain ⟨u,hu,H⟩ := Metric.eventually_nhds_iff.mp ht
  have hr {x : ℝ} (hx : |x| < min r u) := (lt_min_iff.mp hx).1
  refine ⟨min r u,⟨⟨lt_min Q.pos hu,?_,?_,?_,?_⟩,?_⟩⟩
  · exact fun _ _ hd ht => Q.den_pos _ _ (hr hd) (hr ht)
  · exact fun _ hd => Q.jac_pos _ (hr hd)
  · exact fun _ _ _ hd ht hu' => Q.zlt _ _ _ (hr hd) (hr ht) (hr hu')
  · exact fun _ _ _ _ hd ht hu' hv => Q.clt _ _ _ _ (hr hd) (hr ht) (hr hu') (hr hv)
  · intro d v hd hv
    exact @H (d,v) (show dist (d,v) (0,0) < u by
      simp [Prod.dist_eq, (lt_min_iff.mp hd).2,(lt_min_iff.mp hv).2])

structure Small (A : Fin q → ℝ) (h α s γ δ d η : ℝ) : Prop where
  witness : ∃ ε, Size A h α s γ δ ε ∧ |d| < ε ∧ ∀ m, |m| < η → |scaled d m| < ε

theorem Size.small (Q : Size A h α s γ δ ε) (_hd : 0 < d) (hd' : |d| < ε) :
    ∀ᶠ η in 𝓝 0, Small A h α s γ δ d η := by
  have hc : ContinuousAt (scaled d) 0 := by
    unfold scaled
    fun_prop (disch := norm_num)
  have ht : ∀ᶠ m in 𝓝 0, |scaled d m| < ε :=
    hc.abs.eventually_lt continuousAt_const (by simpa [scaled] using Q.box.pos)
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp ht
  filter_upwards [gt_mem_nhds hr] with η hη
  exact ⟨ε,Q,hd',fun m hm => H (by simpa using hm.trans hη)⟩

structure Ready (W : Finset Wire) (A : Fin q → ℝ) (h α s γ δ d σ e : ℝ) : Prop where
  bend : Bend (side W A h α s γ d σ e) (1/α-δ) (1/α+δ)
  near : ∀ p ∈ side W A h α s γ d σ e, |p.1-h| < δ ∧ |p.2| < δ
  eqn : ∀ i, ∀ l ∈ W,
    Eq2 (coeff h α s γ e (d*A i) (l.1/(1-l.1)) (bar l σ)) (sample A h α s γ d σ e (i,l))

set_option maxHeartbeats 1200000 in
theorem Small.ready (Q : Small A h α s γ δ d η) (hd : 0 < d)
    (hh : 0 < h) (ha : α ≠ 0) (hs : 0 < s*(1/α)) (hδ : 0 < δ) (hη : η < 1/2)
    (hA : Function.Injective A) (hw : ∀ l ∈ W, |l.1| < η)
    (hj : Set.InjOn Prod.fst (↑W : Set Wire)) :
    ∀ᶠ σ in 𝓝 0, ∀ᶠ e in 𝓝 0, 0 < e → Ready W A h α s γ δ d σ e := by
  obtain ⟨ε,R,hd',hm⟩ := Q.witness
  let S := labels q W
  let v := sample A h α s γ d
  have h₁ (i) (hi : i ∈ S) := (mem_product.mp hi).2
  have h₂ (i) (hi : i ∈ S) := hm _ (hw _ (h₁ i hi))
  have h₃ (i) (hi : i ∈ S) : i.2.1 < 1 := by
    have ht := (abs_lt.mp (hw _ (h₁ i hi))).2
    linarith
  have h₄ (i) (_ : i ∈ S) : A i.1 ∈ univ.image A :=
    mem_image_of_mem _ (mem_univ _)
  have gb (i) (hi : i ∈ S) (σ : ℝ) :
      Good2 (coeff h α s γ 0 (d*A i.1) (i.2.1/(1-i.2.1)) (bar i.2 σ)) := by
    have he := R.box.den_pos d _ hd' (h₂ i hi) _ (h₄ i hi)
    have hk := good_zero (h := h) (s := s) (c := bar i.2 σ) he
    rw [scaled,mul_div_cancel₀ _ hd.ne'] at hk
    exact hk
  have lim₁ (i) (hi : i ∈ S) :
      Tendsto (fun σ => v σ 0 i) (𝓝 0) (𝓝 (v 0 0 i)) := by
    have hb : ContinuousAt (bar i.2) 0 := by unfold bar; fun_prop
    have hx := (point_cont (gb i hi 0)).tendsto.comp
      ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds hb.tendsto)
    exact hx
  have lim₂ (σ : ℝ) (i) (hi : i ∈ S) :
      Tendsto (fun e => v σ e i) (𝓝 0) (𝓝 (v σ 0 i)) := by
    have hx := (point_cont (gb i hi σ)).tendsto.comp
      ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).prodMk_nhds (tendsto_const_nhds (x := bar i.2 σ)))
    exact hx
  have hu : Up S (v 0 0) := by
    have he : v 0 0 = fun i => normPt h α γ d (A i.1) (scaled d i.2.1) :=
      funext (sample_zero A h α s γ hd)
    rw [he]
    have ht := R.box.up hh hd' h₄ h₂ (fun i hi j hj' ha' ht =>
      Prod.ext (hA ha') (hj (h₁ i hi) (h₁ j hj') (scaled_inj hd (h₃ i hi) (h₃ j hj') ht)))
    exact ht.scale hd
  have hn : ∀ᶠ σ in 𝓝 0, ∀ i ∈ S, Nearby h α s 0 δ (v σ 0 i) := by
    refine (eventually_all_finset S).2 fun i hi => nearEvt tendsto_const_nhds (lim₁ i hi) ?_
    unfold v
    rw [sample_zero A h α s γ hd]
    exact R.near _ _ hd' (h₂ i hi) _
  filter_upwards [hu.stable lim₁,hn] with σ hup hnear
  have hs₁ : ∀ᶠ e in 𝓝 0, ∀ i ∈ S, Nearby h α s e δ (v σ e i) := by
    exact (eventually_all_finset S).2 fun i hi => nearEvt tendsto_id (lim₂ σ i hi) (hnear i hi)
  have hs₂ : ∀ᶠ e in 𝓝 0, ∀ i ∈ S,
      Good2 (coeff h α s γ e (d*A i.1) (i.2.1/(1-i.2.1)) (bar i.2 σ)) := by
    exact (eventually_all_finset S).2 fun i hi => good_evt (gb i hi σ)
  filter_upwards [hup.warp h ha hs hδ (lim₂ σ),hs₁,hs₂] with e he₁ he₂ he₃ he
  refine ⟨he₁ he,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact he₂ i hi
  · intro i l hl
    exact solve2_spec _ (he₃ (i,l) (mem_product.mpr ⟨mem_univ _,hl⟩))

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {q : ℕ}

def row (i : Fin q) : ℝ := ↑(3*q*(i.val+1))
def col (j : Fin q) : ℝ := ↑(j.val+1)

theorem row_pos (i : Fin q) : 0 < row i := by
  have hp : 0 < q := Nat.zero_lt_of_lt i.isLt
  unfold row
  positivity

theorem col_pos (j : Fin q) : 0 < col j := by
  unfold col
  positivity

theorem row_step {i j : Fin q} (h : i < j) : row i + 3*(q:ℝ) ≤ row j := by
  unfold row
  have h' : i.val+1+1 ≤ j.val+1 := by omega
  have he := Nat.mul_le_mul_left (3*q) h'
  rw [Nat.mul_succ] at he
  exact_mod_cast he

theorem row_inj : Function.Injective (@row q) := by
  apply StrictMono.injective
  intro i j h
  have hp : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hp' : 0 < (q:ℝ) := by positivity
  linarith [row_step h]

theorem col_inj : Function.Injective (@col q) := by
  intro i j h
  unfold col at h
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℝ) h))

theorem tag_inj {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2) :
    Function.Injective (fun i : Cell q => a*col i.2 - row i.1) := by
  have hs (i j : Cell q) (h : i.1 < j.1) : a*col j.2 - row j.1 < a*col i.2 - row i.1 := by
    have he : col j.2 ≤ (q:ℝ) := by
      unfold col
      exact_mod_cast j.2.isLt
    have hp := col_pos j.2
    linarith [row_step h, mul_pos ha (col_pos i.2), mul_le_mul_of_nonneg_right ha' hp.le]
  intro i j h
  change a*col i.2 - row i.1 = a*col j.2 - row j.1 at h
  have he := le_antisymm (le_of_not_gt fun ht => (hs j i ht).ne h)
    (le_of_not_gt fun ht => (hs i j ht).ne' h)
  rw [he] at h
  exact Prod.ext he (col_inj (mul_left_cancel₀ ha.ne' (sub_left_inj.mp h)))

def sTag (i : Cell q) := 2*col i.2 - row i.1
def pTag (i : Cell q) := col i.2 - row i.1

theorem sTag_inj : Function.Injective (@sTag q) := tag_inj (by norm_num) le_rfl
theorem pTag_inj : Function.Injective (@pTag q) := by
  unfold pTag
  simpa using tag_inj (q := q) (a := 1) (by norm_num) (by norm_num)

def denom (a b e : ℝ) := 1-e*b^2*(e*a^2/4)
def yg (a b e : ℝ) := (2*b + e*b^2*a)/denom a b e
def xg (a b e : ℝ) := -a - e*a^2/4*yg a b e

def grid (w d e : ℝ) (i : Cell q) : Frame :=
  let a := d*row i.1
  let b := d*col i.2
  ⟨w,e,xg a b e,yg a b e⟩

theorem grid_zero (w d : ℝ) (i : Cell q) :
    grid w d 0 i = ⟨w,0,-(d*row i.1),2*(d*col i.2)⟩ := by
  simp [grid,xg,yg,denom]

theorem grid_small (a b : ℝ) : ∀ᶠ e in 𝓝 0, denom a b e ≠ 0 := by
  have hc : ContinuousAt (denom a b) 0 := by
    unfold denom
    fun_prop
  exact stableNe hc tendsto_const_nhds (by simp [denom])

theorem yg_eq {a b e : ℝ} (he : denom a b e ≠ 0) :
    yg a b e = 2*b-e*b^2*xg a b e := by
  have hx : yg a b e*denom a b e = 2*b+e*b^2*a := div_mul_cancel₀ _ he
  unfold denom at hx
  unfold xg
  linear_combination hx

variable {w d σ e δ : ℝ}

theorem grid_r_neg (i : Cell q) (hw : 0 < w) (hd : 0 < d) :
    (grid w d 0 i).R < 0 := by
  rw [grid_zero]
  simp only [Frame.R]
  exact sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos hd (row_pos _))) hw) (by have := col_pos i.2; positivity))

theorem grid_s (w d : ℝ) (i : Cell q) : (grid w d 0 i).S = d*sTag i := by
  rw [grid_zero]
  simp only [Frame.S,sTag]
  ring

theorem grid_p (w d : ℝ) (i : Cell q) : (grid w d 0 i).P = d*pTag i := by
  rw [grid_zero]
  simp only [Frame.P,pTag]
  ring

theorem grid_a (w d : ℝ) (i : Cell q) : (grid w d 0 i).A = 0 := by
  simp [Frame.A,grid]

theorem grid_hit_a {W : Finset Wire} {l : Wire} (hl : l ∈ W) (hm : l.1 < 1)
    (i : Cell q) (hb : 0 < (grid w d e i).B l.1)
    (he : denom (d*row i.1) (d*col i.2) e ≠ 0)
    (h : Ready W (@col q) 1 (-w) (-1) (w+1/3) δ d σ e) :
    ∃ p ∈ side W (@col q) 1 (-w) (-1) (w+1/3) d σ e,
      gap ((grid w d e i).move σ l) p = 0 := by
  refine ⟨_,marker_mem col _ _ _ _ _ _ _ i.2 hl,?_⟩
  apply Frame.gap_zero _ σ l _ hb hm
  let p := marker col 1 (-w) (-1) (w+1/3) d σ e (i.2,l)
  obtain ⟨h₁,h₂⟩ := column_eq w (h.eqn i.2 l hl)
  change Et _ _ p + (grid w d e i).x * Ft w _ e p +
    (grid w d e i).y * Gt _ e p = 0
  have hy : (grid w d e i).y = 2*(d*col i.2)-e*(d*col i.2)^2*(grid w d e i).x :=
    yg_eq he
  rw [hy]
  unfold p marker
  unfold bar at h₁
  linear_combination h₁ + (grid w d e i).x*h₂

theorem grid_hit_b {W : Finset Wire} {l : Wire} (hl : l ∈ W) (hm : l.1 < 1)
    (i : Cell q) (hb : 0 < (grid w d e i).B l.1)
    (h : Ready W (@row q) 2 (1/3) 1 (w+1/3) δ d σ e) :
    ∃ p ∈ side W (@row q) 2 (1/3) 1 (w+1/3) d σ e,
      gap ((grid w d e i).move σ l) p = 0 := by
  refine ⟨_,marker_mem row _ _ _ _ _ _ _ i.1 hl,?_⟩
  apply Frame.gap_zero _ σ l _ hb hm
  let p := marker row 2 (1/3) 1 (w+1/3) d σ e (i.1,l)
  obtain ⟨h₁,h₂⟩ := row_eq w (h.eqn i.1 l hl)
  change Et _ _ p + (grid w d e i).x * Ft w _ e p +
    (grid w d e i).y * Gt _ e p = 0
  have hx : (grid w d e i).x =
      -(d*row i.1)-e*(d*row i.1)^2/4*(grid w d e i).y := rfl
  rw [hx]
  unfold p marker
  unfold bar at h₁
  linear_combination h₁ + (grid w d e i).y*h₂

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {q : ℕ} {w d δ L K η : ℝ}

def ctr (w d : ℝ) (i : Cell q) : ℝ := (grid w d 0 i).S/(grid w d 0 i).det

structure Init (q : ℕ) (w d δ L K : ℝ) : Prop where
  det : ∀ i : Cell q, 0 < (grid w d 0 i).det
  bot : ∀ i : Cell q, ∀ m, -1 ≤ m → 0 < (grid w d 0 i).B m
  high : ∀ i : Cell q, L < (grid w d 0 i).slope K
  small : ∀ i : Cell q, |(grid w d 0 i).slope 0| < δ
  near : ∀ i : Cell q, |ctr w d i| < δ
  cinj : Function.Injective (ctr w d (q := q))
  minj : Function.Injective (fun i : Cell q => (grid w d 0 i).slope 0)

theorem smallDet (w : ℝ) (i : Cell q) :
    Tendsto (fun d => (grid w d 0 i).det) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun d => (grid w d 0 i).det) 0 := by
    simp only [grid_zero,Frame.det,Frame.P,Frame.R,Frame.A]
    fun_prop
  simpa [grid_zero,Frame.det,Frame.P,Frame.R,Frame.A] using! h.tendsto

theorem smallB (w m : ℝ) (i : Cell q) :
    Tendsto (fun d => (grid w d 0 i).B m) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun d => (grid w d 0 i).B m) 0 := by
    simp only [grid_zero,Frame.B,Frame.R,Frame.A]
    fun_prop
  simpa [grid_zero,Frame.B,Frame.R,Frame.A] using! h.tendsto

theorem smallSlope (w m : ℝ) (i : Cell q) :
    Tendsto (fun d => (grid w d 0 i).slope m) (𝓝 0) (𝓝 m) := by
  have hn : Tendsto (fun d => (grid w d 0 i).N m) (𝓝 0) (𝓝 m) := by
    simp only [Frame.N,grid_p]
    have ht := (tendsto_const_nhds (x := m)).sub ((tendsto_const_nhds (x := 1-m)).mul
      ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul (tendsto_const_nhds (x := pTag i))))
    simpa using ht
  simpa [Frame.slope] using! hn.div (smallB w m i) one_ne_zero

theorem smallCtr (w : ℝ) (i : Cell q) :
    Tendsto (fun d => ctr w d i) (𝓝 0) (𝓝 0) := by
  have ht := (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul
    (tendsto_const_nhds (x := sTag i))
  simpa [ctr,grid_s] using! ht.div (smallDet w i) one_ne_zero

theorem ctr_inj_evt (w : ℝ) (q : ℕ) :
    ∀ᶠ d in 𝓝 0, 0 < d → Function.Injective (ctr w d (q := q)) := by
  let u := fun d (i : Cell q) => sTag i / (grid w d 0 i).det
  have h : ∀ᶠ d in 𝓝 0, Set.InjOn (u d) (↑(univ : Finset (Cell q)) : Set (Cell q)) := by
    refine stableInj sTag_inj.injOn fun i hi => ?_
    simpa [u] using! (tendsto_const_nhds (x := sTag i)).div (smallDet w i) one_ne_zero
  filter_upwards [h] with d hd hp i j hij
  simp only [ctr,grid_s,mul_div_assoc] at hij
  exact hd (mem_univ i) (mem_univ j) (mul_left_cancel₀ hp.ne' hij)

theorem zero_inj_evt (w : ℝ) (q : ℕ) :
    ∀ᶠ d in 𝓝 0, 0 < d → Function.Injective
      (fun i : Cell q => (grid w d 0 i).slope 0) := by
  let u := fun d (i : Cell q) => pTag i / (grid w d 0 i).B 0
  have h : ∀ᶠ d in 𝓝 0, Set.InjOn (u d) (↑(univ : Finset (Cell q)) : Set (Cell q)) := by
    refine stableInj pTag_inj.injOn fun i hi => ?_
    simpa [u] using! (tendsto_const_nhds (x := pTag i)).div (smallB w 0 i) one_ne_zero
  filter_upwards [h] with d hd hp i j hij
  simp only [Frame.slope,Frame.N,grid_p,sub_zero,one_mul,zero_sub,neg_div,
    neg_inj,mul_div_assoc] at hij
  exact hd (mem_univ i) (mem_univ j) (mul_left_cancel₀ hp.ne' hij)

theorem init_evt (q : ℕ) (hw : 0 < w) (hδ : 0 < δ) (hL : L < K) :
    ∀ᶠ d in 𝓝 0, 0 < d → Init q w d δ L K := by
  have h : ∀ᶠ d in 𝓝 0, ∀ i : Cell q,
      0 < (grid w d 0 i).det ∧ 0 < (grid w d 0 i).B (-1) ∧
      L < (grid w d 0 i).slope K ∧ |(grid w d 0 i).slope 0| < δ ∧ |ctr w d i| < δ := by
    refine eventually_all.mpr fun i => ?_
    have he : |(0:ℝ)| < δ := by simpa
    exact (tendsto_const_nhds.eventually_lt (smallDet w i) zero_lt_one).and
      ((tendsto_const_nhds.eventually_lt (smallB w (-1) i) zero_lt_one).and
      ((tendsto_const_nhds.eventually_lt (smallSlope w K i) hL).and
      (((smallSlope w 0 i).abs.eventually_lt tendsto_const_nhds he).and
      ((smallCtr w i).abs.eventually_lt tendsto_const_nhds he))))
  filter_upwards [h,ctr_inj_evt w q,zero_inj_evt w q] with d H h₁ h₂ hd
  refine ⟨fun i => (H i).1,?_,fun i => (H i).2.2.1,fun i => (H i).2.2.2.1,
    fun i => (H i).2.2.2.2,h₁ hd,h₂ hd⟩
  intro i m hm
  have he := (H i).2.1
  simp only [Frame.B,grid_a,mul_zero,add_zero] at he ⊢
  exact he.trans_le (add_le_add_right (mul_le_mul_of_nonpos_right (by linarith)
    (grid_r_neg i hw hd).le) _)

structure Selection (q : ℕ) (w d δ L K η : ℝ)  : Prop extends Init q w d δ L K where
  pos : 0 < η
  bound : η < 1/2
  low : ∀ i : Cell q, ∀ m, |m| ≤ η → |(grid w d 0 i).slope m| < δ
  sep : ∀ i j : Cell q, i ≠ j → ∀ m n, |m| ≤ η → |n| ≤ η →
    (grid w d 0 i).slope m ≠ (grid w d 0 j).slope n
  landA : Small (@col q) 1 (-w) (-1) (w+1/3) δ d η
  landB : Small (@row q) 2 (1/3) 1 (w+1/3) δ d η

theorem Init.uni (h : Init q w d δ L K) :
    ∃ r : ℝ, 0 < r ∧ ∀ m n, |m| < r → |n| < r → ∀ i : Cell q,
      |(grid w d 0 i).slope m| < δ ∧
      ∀ j : Cell q, i ≠ j → (grid w d 0 i).slope m ≠ (grid w d 0 j).slope n := by
  have hc (i : Cell q) : ContinuousAt (grid w d 0 i).slope 0 := by
    unfold Frame.slope Frame.N Frame.B
    fun_prop (disch := exact (h.bot i 0 (by norm_num)).ne')
  have hh : ∀ᶠ t : ℝ × ℝ in 𝓝 (0,0), ∀ i : Cell q,
      |(grid w d 0 i).slope t.1| < δ ∧
      ∀ j : Cell q, i ≠ j → (grid w d 0 i).slope t.1 ≠ (grid w d 0 j).slope t.2 := by
    refine eventually_all.mpr fun i => ?_
    have hx : Tendsto (fun t : ℝ × ℝ => (grid w d 0 i).slope t.1) (𝓝 (0,0))
        (𝓝 ((grid w d 0 i).slope 0)) := (hc i).tendsto.comp continuousAt_fst
    refine (hx.abs.eventually_lt tendsto_const_nhds (h.small i)).and
      (eventually_all.mpr fun j => ?_)
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h' => (h' he).elim
    have hy : Tendsto (fun t : ℝ × ℝ => (grid w d 0 j).slope t.2) (𝓝 (0,0))
        (𝓝 ((grid w d 0 j).slope 0)) := (hc j).tendsto.comp continuousAt_snd
    exact (stableNe hx hy (fun e => he (h.minj e))).mono fun _ hm _ => hm
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp hh
  exact ⟨r,hr,fun m n hm hn => @hv (m,n) (by simp [Prod.dist_eq,hm,hn])⟩

theorem tinyExists {H : ℝ → Prop} (h : ∀ᶠ e in 𝓝 0, H e) : ∃ e, 0 < e ∧ H e := by
  have h' : ∀ᶠ e in 𝓝[>] (0:ℝ), H e := h.filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and h').exists

theorem select (q : ℕ) (hw : 0 < w) (hδ : 0 < δ) (hL : L < K) :
    ∃ d η, 0 < d ∧ Selection q w d δ L K η := by
  obtain ⟨a,ha⟩ := size_exists (@col q) (-w) (-1) (w+1/3) (show (0:ℝ) < 1 by norm_num) hδ
  obtain ⟨b,hb⟩ := size_exists (@row q) (1/3) 1 (w+1/3) (show (0:ℝ) < 2 by norm_num) hδ
  have hh : ∀ᶠ d in 𝓝 (0:ℝ), |d| < a ∧ |d| < b := by
    exact (continuousAt_id.abs.eventually_lt continuousAt_const (by simpa using ha.box.pos)).and
      (continuousAt_id.abs.eventually_lt continuousAt_const (by simpa using hb.box.pos))
  obtain ⟨d,hd',hd,h⟩ := tinyExists ((init_evt q hw hδ hL).and hh)
  specialize hd hd'
  obtain ⟨r,hr,H⟩ := hd.uni
  have ht : ∀ᶠ η in 𝓝 (0:ℝ), η < r ∧ η < 1/2 :=
    Eventually.and (gt_mem_nhds hr) (gt_mem_nhds (by norm_num))
  have he := ht.and ((ha.small hd' h.1).and (hb.small hd' h.2))
  obtain ⟨η,hp,⟨hη,hη'⟩,h₁,h₂⟩ := tinyExists he
  exact ⟨d,η,hd',hd,hp,hη',fun i m hm => (H m m (hm.trans_lt hη) (hm.trans_lt hη) i).1,
    fun i j hij m n hm hn => (H m n (hm.trans_lt hη) (hn.trans_lt hη) i).2 j hij,h₁,h₂⟩

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {q : ℕ} {w d σ : ℝ} {i : Cell q}

theorem fwd_ctr (w d : ℝ) (i : Cell q) (v : Pt) :
    (grid w d 0 i).forward 0 v = H (ctr w d i) := by
  simp [H,ctr,Frame.forward,grid_a]

theorem fwd_lim (w d : ℝ) (i : Cell q) (v : Pt) :
    Tendsto (fun σ => (grid w d 0 i).forward σ v) (𝓝 0) (𝓝 (H (ctr w d i))) := by
  rw [← fwd_ctr w d i v]
  apply ContinuousAt.tendsto
  unfold Frame.forward
  fun_prop

theorem frame_axis (w d σ : ℝ) (i : Cell q) (v : Pt) (hv : v.2 = v.1) :
    ((grid w d 0 i).forward σ v).2 = ((grid w d 0 i).forward σ v).1 := by
  simp [Frame.forward,grid_a,hv]

theorem frame_below (w d : ℝ) (i : Cell q) (v : Pt) (hv : v.2 < v.1) (hσ : 0 < σ) :
    ((grid w d 0 i).forward σ v).2 < ((grid w d 0 i).forward σ v).1 := by
  simp only [Frame.forward,grid_a,add_zero,one_mul]
  exact lt_add_of_pos_left _ (mul_pos hσ (sub_pos.mpr hv))

theorem frame_slope_ne {m : ℝ} (hm : (grid w d 0 i).B m ≠ 0) (hd : (grid w d 0 i).det ≠ 0)
    (h : m ≠ 1) : (grid w d 0 i).slope m ≠ 1 := by
  rw [Frame.slope,ne_eq,div_eq_iff hm,one_mul,← sub_eq_zero]
  have he : (grid w d 0 i).N m - (grid w d 0 i).B m = (m-1)*(grid w d 0 i).det := by
    rw [Frame.N,Frame.B,Frame.det,grid_a]
    ring
  rw [he]
  exact mul_ne_zero (sub_ne_zero.mpr h) hd

theorem limB (w d : ℝ) (i : Cell q) (m : ℝ) :
    Tendsto (fun e => (grid w d e i).B m) (𝓝 0) (𝓝 ((grid w d 0 i).B m)) := by
  apply ContinuousAt.tendsto
  simp only [Frame.B,Frame.A,Frame.R,grid,xg,yg,denom]
  fun_prop (disch := simp)

theorem limDet (w d : ℝ) (i : Cell q) :
    Tendsto (fun e => (grid w d e i).det) (𝓝 0) (𝓝 ((grid w d 0 i).det)) := by
  apply ContinuousAt.tendsto
  simp only [Frame.det,Frame.A,Frame.P,Frame.R,grid,xg,yg,denom]
  fun_prop (disch := simp)

theorem limMove (σ : ℝ) (l : Wire) (h : 0 < (grid w d 0 i).B l.1) :
    Tendsto (fun e => (grid w d e i).move σ l) (𝓝 0)
      (𝓝 ((grid w d 0 i).move σ l)) := by
  have hn : ContinuousAt (fun e => (grid w d e i).N l.1) 0 := by
    simp only [Frame.N,Frame.P,grid,xg,yg,denom]
    fun_prop (disch := simp)
  have hc : ContinuousAt (fun e => (grid w d e i).C l.1 (σ*l.2)) 0 := by
    simp only [Frame.C,Frame.S,grid,xg,yg,denom]
    fun_prop (disch := simp)
  have hb := limB w d i l.1
  exact (hn.tendsto.div hb h.ne').prodMk_nhds (hc.tendsto.div hb h.ne')

theorem limFwd (σ : ℝ) (v : Pt) (hd : 0 < (grid w d 0 i).det) :
    Tendsto (fun e => (grid w d e i).forward σ v) (𝓝 0)
      (𝓝 ((grid w d 0 i).forward σ v)) := by
  have hn : ContinuousAt (fun e => σ*v.2+(grid w d e i).S-
      (grid w d e i).P*(σ*(v.1-v.2))) 0 := by
    simp only [Frame.P,Frame.S,grid,xg,yg,denom]
    fun_prop (disch := simp)
  have ha : ContinuousAt (fun e => 1+(grid w d e i).A) 0 := by
    simp only [Frame.A,grid,xg,yg,denom]
    fun_prop (disch := simp)
  have hz := hn.tendsto.div (limDet w d i) hd.ne'
  exact (tendsto_const_nhds.add (ha.tendsto.mul hz)).prodMk_nhds hz

def axisPt (l : Wire) : Pt := H (l.2/(1-l.1))

theorem axisPt_eq (l : Wire) (v : Pt) (hl : l.1 ≠ 1) (hv : v.2 = v.1)
    (hg : gap l v = 0) : axisPt l = v := by
  have he : l.2/(1-l.1) = v.1 := by
    rw [div_eq_iff (sub_ne_zero.mpr hl.symm)]
    unfold gap atX at hg
    rw [hv] at hg
    linear_combination hg
  exact Prod.ext he (he.trans hv.symm)

theorem axisPt_gap (l : Wire) (hl : l.1 ≠ 1) : gap l (axisPt l) = 0 := by
  have he := sub_ne_zero.mpr hl.symm
  simp only [gap,axisPt,H,atX]
  field_simp
  ring

def hook (D : Finset Wire) (M : Wire → Wire) (T : Pt → Pt) (v : Pt) : Pt :=
  if v.2 = v.1 then
    if h : ∃ l ∈ D, gap l v = 0 then axisPt (M h.choose)
    else H (T v).1
  else T v

theorem hook_fixed (D : Finset Wire) (M : Wire → Wire) (T : Pt → Pt) (v : Pt)
    (hv : v.2 = v.1) : (hook D M T v).2 = (hook D M T v).1 := by
  unfold hook
  rw [ite_eq_left hv]
  split <;> rfl

def mapped (D : Finset Wire) (w d σ e : ℝ) (i : Cell q) :=
  hook D (grid w d e i |>.move σ) (grid w d e i |>.forward σ)

variable {D : Finset Wire}

theorem limMapped (D : Finset Wire) (σ : ℝ) (v : Pt) (hd : 0 < (grid w d 0 i).det)
    (hb : ∀ l ∈ D, 0 < (grid w d 0 i).B l.1) (hs : ∀ l ∈ D, l.1 ≠ 1) :
    Tendsto (fun e => mapped D w d σ e i v) (𝓝 0) (𝓝 ((grid w d 0 i).forward σ v)) := by
  by_cases hv : v.2 = v.1
  · have ha := frame_axis w d σ i v hv
    simp only [mapped,hook,ite_eq_left hv]
    by_cases hc : ∃ l ∈ D, gap l v = 0
    · simp only [dite_eq_left hc]
      let l := hc.choose
      have hl : l ∈ D := hc.choose_spec.1
      have he : gap l v = 0 := hc.choose_spec.2
      have hn : ((grid w d 0 i).move σ l).1 ≠ 1 :=
        frame_slope_ne (hb l hl).ne' hd.ne' (hs l hl)
      have hg : gap ((grid w d 0 i).move σ l) ((grid w d 0 i).forward σ v) = 0 := by
        have hx := (grid w d 0 i).gap_fwd σ l v hd (hb l hl)
        rw [he,mul_zero] at hx
        exact (mul_eq_zero.mp hx).resolve_left (hb l hl).ne'
      rw [← axisPt_eq _ _ hn ha hg]
      have ht := limMove σ l (hb l hl)
      have hx := ht.snd_nhds.div (tendsto_const_nhds.sub ht.fst_nhds) (sub_ne_zero.mpr hn.symm)
      exact hx.prodMk_nhds hx
    simp only [dite_eq_right hc]
    have hx := (limFwd σ v hd).fst_nhds
    have he : H ((grid w d 0 i).forward σ v).1 = (grid w d 0 i).forward σ v :=
      Prod.ext rfl ha.symm
    rw [← he]
    exact hx.prodMk_nhds hx
  simp only [mapped,hook,ite_eq_right hv]
  exact limFwd σ v hd

theorem mapped_zero (σ : ℝ) (v : Pt) (hd : 0 < (grid w d 0 i).det)
    (hs : ∀ l ∈ D, l.1 ≠ 1)
    (hu : v.2 = v.1 → ∀ l ∈ D, ∀ k ∈ D, gap l v = 0 → gap k v = 0 → l = k)
    {l : Wire} (hl : l ∈ D) (hb : 0 < (grid w d 0 i).B l.1) (hg : gap l v = 0) :
    ∀ᶠ e in 𝓝 0, gap ((grid w d e i).move σ l) (mapped D w d σ e i v) = 0 := by
  by_cases hv : v.2 = v.1
  · have hc : ∃ l ∈ D, gap l v = 0 := ⟨l,hl,hg⟩
    have he := hu hv hc.choose hc.choose_spec.1 l hl hc.choose_spec.2 hg
    have hn : ((grid w d 0 i).move σ l).1 ≠ 1 :=
      frame_slope_ne hb.ne' hd.ne' (hs l hl)
    have ht := stableNe (limMove σ l hb).fst_nhds tendsto_const_nhds hn
    filter_upwards [ht] with e h
    simp only [mapped,hook,ite_eq_left hv,dite_eq_left hc,he]
    exact axisPt_gap _ h
  filter_upwards [tendsto_const_nhds.eventually_lt (limDet w d i) hd,
    tendsto_const_nhds.eventually_lt (limB w d i l.1) hb] with e hd' hb'
  simp only [mapped,hook,ite_eq_right hv]
  have hx := (grid w d e i).gap_fwd σ l v hd' hb'
  rw [hg,mul_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left hb'.ne'

theorem mapped_sign (σ : ℝ) (v : Pt) (hσ : 0 < σ) (hd : 0 < (grid w d 0 i).det)
    (hb : ∀ l ∈ D, 0 < (grid w d 0 i).B l.1) (hs : ∀ l ∈ D, l.1 ≠ 1)
    (hu : v.2 = v.1 → ∀ l ∈ D, ∀ k ∈ D, gap l v = 0 → gap k v = 0 → l = k)
    {l : Wire} (hl : l ∈ D) :
    ∀ᶠ e in 𝓝 0,
      (0 < gap ((grid w d e i).move σ l) (mapped D w d σ e i v) ↔ 0 < gap l v) ∧
      (gap ((grid w d e i).move σ l) (mapped D w d σ e i v) < 0 ↔ gap l v < 0) := by
  have hx := limMapped D σ v hd hb hs
  have hy := limMove σ l (hb l hl)
  have ht := ((hy.fst_nhds.mul hx.fst_nhds).add hy.snd_nhds).sub hx.snd_nhds
  have he := (grid w d 0 i).gap_fwd σ l v hd (hb l hl)
  rcases lt_trichotomy 0 (gap l v) with h|h|h
  · have hp : 0 < gap ((grid w d 0 i).move σ l) ((grid w d 0 i).forward σ v) := by
      exact (mul_pos_iff_of_pos_left (hb l hl)).mp (he.symm ▸ mul_pos hσ h)
    filter_upwards [tendsto_const_nhds.eventually_lt ht hp] with e h'
    exact ⟨iff_of_true h' h,iff_of_false h'.not_gt h.not_gt⟩
  · filter_upwards [mapped_zero σ v hd hs hu hl (hb l hl) h.symm] with e he'
    simp [he',← h]
  have hp : gap ((grid w d 0 i).move σ l) ((grid w d 0 i).forward σ v) < 0 := by
    apply lt_of_mul_lt_mul_left _ (hb l hl).le
    rw [he,mul_zero]
    exact mul_neg_of_pos_of_neg hσ h
  filter_upwards [ht.eventually_lt tendsto_const_nhds hp] with e h'
  exact ⟨iff_of_false h'.not_gt h.not_gt,iff_of_true h' h⟩

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {q : ℕ} {w d δ L K η σ : ℝ}

structure Spread (V : Finset Pt) (w d δ : ℝ) (P : Cell q → Pt → Pt) : Prop where
  near : ∀ i v, v ∈ V → |(P i v).1| < δ ∧ |(P i v).2| < δ
  row : ∀ i j, i ≠ j → ∀ v ∈ V, ∀ t ∈ V,
    (ctr w d i < ctr w d j → (P i v).1 < (P j t).1) ∧
    |sec (P i v) (P j t) - 1| < δ

variable {V : Finset Pt} {P : Cell q → Pt → Pt}

theorem Spread.apart (hs : Spread V w d δ P) (hin : Function.Injective (ctr w d (q := q)))
    (i j : Cell q) (h : i ≠ j) :
    (∀ v ∈ V, ∀ t ∈ V, (P i v).1 < (P j t).1) ∨
    (∀ v ∈ V, ∀ t ∈ V, (P j v).1 < (P i t).1) := by
  rcases lt_or_gt_of_ne (hin.ne h) with h'|h'
  · exact Or.inl fun v hv t ht => (hs.row i j h v hv t ht).1 h'
  · exact Or.inr fun v hv t ht => (hs.row j i h.symm v hv t ht).1 h'

theorem Spread.stable {f : ℝ → Cell q → Pt → Pt} (hs : Spread V w d δ P)
    (hin : Function.Injective (ctr w d (q := q)))
    (hf : ∀ i v, Tendsto (fun e => f e i v) (𝓝 0) (𝓝 (P i v))) :
    ∀ᶠ e in 𝓝 0, Spread V w d δ (f e) := by
  have hn : ∀ᶠ e in 𝓝 0, ∀ i v, v ∈ V → |(f e i v).1| < δ ∧ |(f e i v).2| < δ := by
    refine eventually_all.mpr fun i => (eventually_all_finset V).2 fun v hv => ?_
    exact ((hf i v).fst_nhds.abs.eventually_lt tendsto_const_nhds (hs.near i v hv).1).and
      ((hf i v).snd_nhds.abs.eventually_lt tendsto_const_nhds (hs.near i v hv).2)
  have hr : ∀ᶠ e in 𝓝 0, ∀ i j, i ≠ j → ∀ v ∈ V, ∀ t ∈ V,
      (ctr w d i < ctr w d j → (f e i v).1 < (f e j t).1) ∧
      |sec (f e i v) (f e j t) - 1| < δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    suffices hh : ∀ᶠ e in 𝓝 0, ∀ v ∈ V, ∀ t ∈ V,
        (ctr w d i < ctr w d j → (f e i v).1 < (f e j t).1) ∧
        |sec (f e i v) (f e j t) - 1| < δ from hh.mono fun _ he _ => he
    refine (eventually_all_finset V).2 fun v hv => (eventually_all_finset V).2 fun t ht => ?_
    have hx := hs.row i j h v hv t ht
    have hne : (P i v).1 ≠ (P j t).1 := by
      rcases hs.apart hin i j h with a|a
      · exact (a v hv t ht).ne
      · exact (a t ht v hv).ne'
    refine Eventually.and ?_ (((limSec (hf i v) (hf j t) hne).sub
      tendsto_const_nhds).abs.eventually_lt tendsto_const_nhds hx.2)
    by_cases ho : ctr w d i < ctr w d j
    · exact ((hf i v).fst_nhds.eventually_lt (hf j t).fst_nhds (hx.1 ho)).mono
        fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (ho h').elim
  exact (hn.and hr).mono fun _ h => ⟨h.1,h.2⟩

theorem Init.spread (h : Init q w d δ L K) (V : Finset Pt) (hδ : 0 < δ) :
    ∀ᶠ σ in 𝓝 0, Spread V w d δ (fun i : Cell q => (grid w d 0 i).forward σ) := by
  have hh : Spread V w d δ (fun (i : Cell q) _ => H (ctr w d i)) := by
    refine ⟨fun i _ _ => ⟨h.near i,h.near i⟩,?_⟩
    intro i j hne v hv t ht
    refine ⟨fun ht => ht,?_⟩
    simp only [H,sec,div_self (sub_ne_zero.mpr (h.cinj.ne hne.symm)),sub_self,abs_zero,hδ]
  exact hh.stable h.cinj (fwd_lim w d)

structure Data (W G : Finset Wire) (V : Finset Pt) (η K : ℝ) : Prop where
  bound : η < 1/2
  high : 2 < K
  hw : ∀ l ∈ W, |l.1| < η
  hj : Set.InjOn Prod.fst (↑W : Set Wire)
  hg : ∀ l ∈ G, K < l.1
  time : ∀ v ∈ V, ∀ t ∈ V, v.1 < t.1 → -η < sec v t
  uniq : ∀ v ∈ V, v.2 = v.1 → ∀ l ∈ W ∪ G, ∀ k ∈ W ∪ G,
    gap l v = 0 → gap k v = 0 → l = k

variable {W G : Finset Wire}

theorem Data.msmall (H : Data W G V η K) {l : Wire} (hl : l ∈ W) : l.1 < 1 := by
  linarith [(abs_lt.mp (H.hw _ hl)).2,H.bound]

theorem Data.bot (H : Data W G V η K) (h : Init q w d δ L K)
    (i : Cell q) (l : Wire) (hl : l ∈ W ∪ G) : 0 < (grid w d 0 i).B l.1 := by
  apply h.bot
  rcases mem_union.mp hl with hl|hl
  · linarith [(abs_lt.mp (H.hw l hl)).1,H.bound]
  · linarith [H.hg l hl,H.high]

theorem Data.off (H : Data W G V η K) (l : Wire) (hl : l ∈ W ∪ G) : l.1 ≠ 1 := by
  rcases mem_union.mp hl with hl|hl
  · exact (H.msmall hl).ne
  · linarith [H.hg l hl,H.high]

theorem Selection.tiny (h : Selection q w d δ L K η) (i : Cell q) :
    -δ < (grid w d 0 i).slope (-η) := by
  exact (abs_lt.mp (h.low i _ (by rw [abs_neg,abs_of_pos h.pos]))).1

theorem Selection.within (h : Selection q w d δ L K η) (hσ : 0 < σ)
    (i : Cell q) {v t : Pt} (hv : v.1 < t.1) (ht : -η < sec v t) :
    ((grid w d 0 i).forward σ v).1 < ((grid w d 0 i).forward σ t).1 ∧
    -δ < sec ((grid w d 0 i).forward σ v) ((grid w d 0 i).forward σ t) := by
  have hb := h.bot i (sec v t) (by linarith [h.bound])
  obtain ⟨hl,he⟩ := (grid w d 0 i).time_sec hσ (h.det i) hv hb
  rw [he]
  exact ⟨hl,(h.tiny i).trans ((grid w d 0 i).slope_mono
    (h.det i) (h.bot i (-η) (by linarith [h.bound])) hb ht)⟩

theorem Selection.inj (h : Selection q w d δ L K η) (H : Data W G V η K) :
    Set.InjOn (fun t : Cell q × Wire => (grid w d 0 t.1).slope t.2.1)
      (↑((univ : Finset (Cell q)) ×ˢ W) : Set (Cell q × Wire)) := by
  rintro ⟨i,l⟩ hi ⟨j,k⟩ hj e
  change (grid w d 0 i).slope l.1 = (grid w d 0 j).slope k.1 at e
  have hl : l ∈ W := (mem_product.mp hi).2
  have hk : k ∈ W := (mem_product.mp hj).2
  have hij : i = j := by
    exact Classical.byContradiction fun hn => h.sep i j hn _ _ (H.hw l hl).le (H.hw k hk).le e
  subst j
  have h₁ := H.bot h.toInit i l (mem_union_left G hl)
  have h₂ := H.bot h.toInit i k (mem_union_left G hk)
  refine Prod.ext rfl (H.hj hl hk ?_)
  rcases lt_trichotomy l.1 k.1 with he|he|he
  · exact ((Frame.slope_mono _ (h.det i) h₁ h₂ he).ne e).elim
  · exact he
  exact ((Frame.slope_mono _ (h.det i) h₂ h₁ he).ne' e).elim

end Kup.UA
end

noncomputable section
namespace Kup.UA
open Finset Filter Topology
open scoped Classical

variable {q : ℕ} {w d δ L K η σ : ℝ} {W G : Finset Wire} {V : Finset Pt}

set_option maxHeartbeats 1800000 in
theorem make (h : Selection q w d δ L K η) (hw : 0 < w) (hδ : 0 < δ)
    (H' : Data W G V η K) (hd : 0 < d) :
    ∃ (P : Cell q → Pt → Pt) (f : Cell q → Wire → Wire) (A B : Finset Pt),
      ArrayGood q L (1/w) δ W G V P f A B := by
  have ha := h.landA.ready hd (by norm_num) (neg_ne_zero.mpr hw.ne')
    (by rw [div_neg,neg_mul_neg,one_mul];positivity) hδ h.bound col_inj H'.hw H'.hj
  have hb := h.landB.ready hd (by norm_num) (by norm_num) (by norm_num)
    hδ h.bound row_inj H'.hw H'.hj
  obtain ⟨σ,hσ,hsp,hA,hB⟩ := tinyExists ((h.toInit.spread V hδ).and (ha.and hb))
  let P := fun e => mapped (W ∪ G) w d σ e (q := q)
  let f := fun e (i : Cell q) => (grid w d e i).move σ
  let T := fun i : Cell q => (grid w d 0 i).forward σ
  have bpos := H'.bot h.toInit
  have hp (i : Cell q) (v : Pt) : Tendsto (fun e => P e i v) (𝓝 0) (𝓝 (T i v)) :=
    limMapped _ σ v (h.det i) (bpos i) H'.off
  have hm (i : Cell q) (l : Wire) (hl : l ∈ W ∪ G) :
      Tendsto (fun e => f e i l) (𝓝 0) (𝓝 (f 0 i l)) := limMove σ l (bpos i l hl)
  have hs₁ : ∀ᶠ e in 𝓝 0, ∀ i v, v ∈ V → v.2 < v.1 → (P e i v).2 < (P e i v).1 := by
    refine eventually_all.mpr fun i => (eventually_all_finset V).2 fun v _ => ?_
    by_cases hv : v.2 < v.1
    · exact ((hp i v).snd_nhds.eventually_lt (hp i v).fst_nhds
        (frame_below w d i v hv hσ)).mono fun _ hm _ => hm
    exact Eventually.of_forall fun _ h' => (hv h').elim
  have hs₂ : ∀ᶠ e in 𝓝 0, ∀ i l, l ∈ W ∪ G → ∀ v ∈ V,
      (0 < gap (f e i l) (P e i v) ↔ 0 < gap l v) ∧
      (gap (f e i l) (P e i v) < 0 ↔ gap l v < 0) := by
    exact eventually_all.mpr fun i => (eventually_all_finset (W ∪ G)).2 fun _ hl =>
      (eventually_all_finset V).2 fun v hv =>
        mapped_sign σ v hσ (h.det i) (bpos i) H'.off (H'.uniq v hv) hl
  have hs₃ : ∀ᶠ e in 𝓝 0, ∀ i v, v ∈ V → ∀ t ∈ V, v.1 < t.1 →
      (P e i v).1 < (P e i t).1 ∧ -δ < sec (P e i v) (P e i t) := by
    refine eventually_all.mpr fun i => (eventually_all_finset V).2 fun v hv =>
      (eventually_all_finset V).2 fun t ht => ?_
    by_cases ho : v.1 < t.1
    · have hi := h.within hσ i ho (H'.time v hv t ht ho)
      exact (((hp i v).fst_nhds.eventually_lt (hp i t).fst_nhds hi.1).and
        (tendsto_const_nhds.eventually_lt (limSec (hp i v) (hp i t) hi.1.ne) hi.2)).mono
        fun _ he _ => he
    exact Eventually.of_forall fun _ h' => (ho h').elim
  have hs₄ : ∀ᶠ e in 𝓝 0, ∀ i l, l ∈ W →
      |(f e i l).1| < δ ∧ 0 < (grid w d e i).B l.1 := by
    refine eventually_all.mpr fun i => (eventually_all_finset W).2 fun l hl => ?_
    have hu := mem_union_left G hl
    exact ((hm i l hu).fst_nhds.abs.eventually_lt tendsto_const_nhds
      (h.low i _ (H'.hw _ hl).le)).and
      (tendsto_const_nhds.eventually_lt (limB w d i l.1) (bpos i l hu))
  have hs₅ : ∀ᶠ e in 𝓝 0, ∀ i l, l ∈ G → L < (f e i l).1 := by
    refine eventually_all.mpr fun i => (eventually_all_finset G).2 fun l hl => ?_
    have hu := mem_union_right W hl
    exact tendsto_const_nhds.eventually_lt (hm i l hu).fst_nhds
      ((h.toInit.high i).trans ((grid w d 0 i).slope_mono (h.det i)
        (h.bot i K (by linarith [H'.high])) (bpos i l hu) (H'.hg _ hl)))
  have hs₆ : ∀ᶠ e in 𝓝 0, Set.InjOn (fun t : Cell q × Wire => (f e t.1 t.2).1)
      (↑((univ : Finset (Cell q)) ×ˢ W) : Set (Cell q × Wire)) :=
    stableInj (h.inj H') fun i hi => (hm _ _ (mem_union_left G (mem_product.mp hi).2)).fst_nhds
  have hs₇ : ∀ᶠ e in 𝓝 0, ∀ i : Cell q, denom (d*row i.1) (d*col i.2) e ≠ 0 :=
    eventually_all.mpr fun _ => grid_small _ _
  obtain ⟨e,he,hmv,ra,rb,r₁,r₂,r₃,r₄,r₅,r₆,r₇⟩ :=
    tinyExists ((hsp.stable h.cinj hp).and (hA.and (hB.and (hs₁.and (hs₂.and
      (hs₃.and (hs₄.and (hs₅.and (hs₆.and hs₇)))))))))
  specialize ra he
  specialize rb he
  refine ⟨P e,f e,side W (@col q) 1 (-w) (-1) (w+1/3) d σ e,
    side W (@row q) 2 (1/3) 1 (w+1/3) d σ e,hmv.near,?_,r₁,r₂,r₃,
    fun i j hij => (hmv.apart h.cinj i j hij).imp_right (fun hl v hv t ht => hl t ht v hv),
    fun i j hij v hv t ht => (hmv.row i j hij v hv t ht).2,
    fun i l hl => (r₄ i l hl).1,r₅,r₆,?_,?_,ra.near,rb.near,
    side_card _ _ _ _ _ _ _ _ _,side_card _ _ _ _ _ _ _ _ _,?_,?_⟩
  · exact fun i v _ hv => hook_fixed _ _ _ v hv
  · simpa only [div_neg] using ra.bend
  · simpa only [one_div,inv_inv] using rb.bend
  · exact fun i l hl => grid_hit_a hl (H'.msmall hl) i (r₄ i l hl).2 (r₇ i) ra
  · exact fun i l hl => grid_hit_b hl (H'.msmall hl) i (r₄ i l hl).2 rb

end Kup.UA
end

namespace Kup

theorem array {q : ℕ} {L L' ω δ : ℝ} (_hq : 2 ≤ q) (hL : 2 < L) (hLL : L < L')
    (_hL' : L' < 3) (hw : 0 < ω) (_hw' : ω ≤ 1) (hδ : 0 < δ) :
    ArraySpec q L L' ω δ := by
  obtain ⟨d,η,hd,h⟩ := UA.select q (one_div_pos.mpr hw) hδ hLL
  refine ⟨η,h.pos,h.bound,?_⟩
  intro W G V hW hj hG _ _ ht hu
  have H : UA.Data W G V η L' := ⟨h.bound,hL.trans hLL,hW,hj,hG,ht,hu⟩
  simpa only [one_div,inv_inv] using UA.make h (one_div_pos.mpr hw) hδ H hd

end Kup
