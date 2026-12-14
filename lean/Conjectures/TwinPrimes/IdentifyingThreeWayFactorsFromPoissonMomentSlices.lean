import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- From the Poisson moment slices task brief.
A divided-difference argument works on the disjoint union of subset
indices, without a distinct-node assumption. The lowest zero of a
largest factor meets the same partner on two slices by pigeonholing.
No ordering of the zeros across different slices is required.
For the final examples take a = 1/(1+u+v), b = u*a. The lists of affine
values u + v/2^l agree up to permutation on the prescribed slices. -/
open Finset
noncomputable section
namespace PM

structure Atom where
  h : ℝ
  a : ℝ
  b : ℝ

def Ok (d : Atom) := 1 < d.h ∧ 0 < d.a ∧ 0 < d.b ∧ d.a + d.b < 1
def step (x : ℝ) (l : ℕ) (d : Atom) := d.a * d.h^l * x + (d.b*d.h^l + (1-d.a-d.b))
def odds (l : ℕ) (d : Atom) := (d.b*d.h^l + (1-d.a-d.b)) / (d.a*d.h^l)
def cm (f : ℝ → ℂ) (l : ℕ) (d : Atom) : ℂ :=
  ((d.a*d.h^l : ℝ) : ℂ) * f d.h + ((d.b*d.h^l + (1-d.a-d.b) : ℝ) : ℂ)

variable {ι : Type}
def moment (s : Finset ι) (d : ι → Atom) (A B : ℝ) (k l : ℕ) :=
  A^k * B^l * ∏ i ∈ s, step ((d i).h^k) l (d i)
def transform (s : Finset ι) (d : ι → Atom) (A B : ℝ) (l : ℕ) (f : ℝ → ℂ) :=
  f A * ((B^l : ℝ) : ℂ) * ∏ i ∈ s, cm f l (d i)
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

/-- Interpolation by one divided difference at a time, allowing repeated nodes. -/
theorem interp (s : Finset ι) (x : ι → ℝ) (w : ι → ℂ)
    (h : ∀ k < s.card, ∑ i ∈ s, w i * (x i : ℂ)^k = 0) (f : ℝ → ℂ) :
    ∑ i ∈ s, w i * f (x i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing w f with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : ∑ i ∈ insert a s, w i = 0 := by
      simpa using h 0 (by simp [ha])
    let v i := w i * ((x i : ℂ) - x a)
    let g (t : ℝ) := (f t - f (x a)) / ((t : ℂ) - x a)
    have h1 : ∀ k < s.card, ∑ i ∈ s, v i * (x i : ℂ)^k = 0 := by
      intro k hk
      have h2 := h (k+1) (by rw [card_insert_of_notMem ha]; omega)
      have h3 := h k (by rw [card_insert_of_notMem ha]; omega)
      have hh : ∑ i ∈ insert a s, v i * (x i : ℂ)^k = 0 := by
        calc
          _ = (∑ i ∈ insert a s, w i * (x i : ℂ)^(k+1)) -
              (∑ i ∈ insert a s, w i * (x i : ℂ)^k) * x a := by
            rw [sum_mul, ← sum_sub_distrib]
            exact sum_congr rfl fun i _ => by dsimp [v]; ring
          _ = 0 := by rw [h2, h3]; ring
      rw [sum_insert ha] at hh
      simpa [v] using hh
    have h4 : ∑ i ∈ insert a s, v i * g (x i) = 0 := by
      rw [sum_insert ha, ih v h1 g]
      simp [v]
    calc
      _ = (∑ i ∈ insert a s, v i * g (x i)) + (∑ i ∈ insert a s, w i) * f (x a) := by
        rw [sum_mul, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hx : x i = x a
        · simp [g, v, hx]
        have hn : (x i : ℂ) - x a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx)
        dsimp [v,g]
        field_simp
        ring
      _ = 0 := by rw [h4, h0]; ring

end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

def chi (H y x : ℝ) := Complex.exp (((Real.log y : ℂ) + Real.pi * Complex.I) *
  ((Real.log x / Real.log H : ℝ) : ℂ))

theorem chi_mul (H y x z : ℝ) (hx : 0 < x) (hz : 0 < z) :
    chi H y (x*z) = chi H y x * chi H y z := by
  simp only [chi, Real.log_mul hx.ne' hz.ne', add_div, Complex.ofReal_add, mul_add,
    Complex.exp_add]

theorem chi_self {H y : ℝ} (h : 1 < H) (u : 0 < y) :
    chi H y H = -(y : ℂ) := by
  unfold chi
  rw [div_self (Real.log_pos h).ne', Complex.ofReal_one, mul_one, Complex.exp_add,
    Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log u, mul_neg_one]

theorem chi_im {H x : ℝ} (y : ℝ) (hx : 1 < x) (hh : x < H) :
    0 < (chi H y x).im := by
  rw [chi, Complex.exp_im]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · have hx' := Real.log_pos hx
    have hH := Real.log_pos (hx.trans hh)
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
      Complex.I_re, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
    exact mul_pos Real.pi_pos (div_pos hx' hH)
  · simp only [Complex.mul_im, Complex.ofReal_im, Complex.add_im, Complex.I_im,
      Complex.I_re, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (Real.log_pos (hx.trans hh))).2
      (Real.log_lt_log (by linarith) hh))

variable {d : Atom}
lemma dh (hd : Ok d) : 0 < d.h := lt_trans zero_lt_one hd.1
lemma ypos (l : ℕ) (hd : Ok d) : 0 < odds l d := by
  have h := dh hd
  have a := hd.2.1
  have b := hd.2.2.1
  have c : 0 < 1-d.a-d.b := by linarith [hd.2.2.2]
  unfold odds
  positivity

lemma cm_zero (f : ℝ → ℂ) (l : ℕ) (hd : Ok d) :
    cm f l d = 0 ↔ f d.h = -(odds l d : ℂ) := by
  have u : (d.a*d.h^l : ℝ) ≠ 0 := (mul_pos hd.2.1 (pow_pos (dh hd) _)).ne'
  have h : ((d.a*d.h^l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast u
  rw [cm, odds, Complex.ofReal_div, ← neg_div, eq_div_iff h, mul_comm (f d.h), add_eq_zero_iff_eq_neg]

lemma match_zero {H y : ℝ} (l : ℕ) (hh : 1 < H) (hy : 0 < y)
    (hd : Ok d) (hle : d.h ≤ H) (hz : cm (chi H y) l d = 0) :
    d.h = H ∧ odds l d = y := by
  rw [cm_zero _ _ hd] at hz
  have he : d.h = H := by
    by_contra hen
    have hi := chi_im y hd.1 (lt_of_le_of_ne hle hen)
    rw [hz, Complex.neg_im, Complex.ofReal_im] at hi
    linarith
  rw [he, chi_self hh hy] at hz
  exact ⟨he, Complex.ofReal_injective (neg_injective hz.symm)⟩
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

def node (d : ι → Atom) (A : ℝ) (u : Finset ι) := A * ∏ i ∈ u, (d i).h
def wt [DecidableEq ι] (s : Finset ι) (d : ι → Atom) (B : ℝ) (l : ℕ) (u : Finset ι) : ℂ :=
  ((B ^ l : ℝ) : ℂ) * (∏ i ∈ u, (((d i).a * (d i).h^l : ℝ) : ℂ)) *
  ∏ i ∈ s \ u, (((d i).b*(d i).h^l + (1-(d i).a-(d i).b) : ℝ) : ℂ)

def CharOk (f : ℝ → ℂ) :=
  f 1 = 1 ∧ ∀ x y, 0 < x → 0 < y → f (x*y) = f x * f y

lemma char_prod {f : ℝ → ℂ} (hf : CharOk f) (s : Finset ι) (x : ι → ℝ)
    (h : ∀ i ∈ s, 0 < x i) : f (∏ i ∈ s, x i) = ∏ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.1
  | @insert a s ha ih =>
    have hs := fun i (hi : i ∈ s) => h i (mem_insert_of_mem hi)
    rw [prod_insert ha, prod_insert ha, hf.2 _ _ (h a (mem_insert_self a s)) (prod_pos hs), ih hs]

lemma expand [DecidableEq ι] {f : ℝ → ℂ} (hf : CharOk f) (s : Finset ι)
    (d : ι → Atom) (A B : ℝ) (l : ℕ) (ha : 0 < A) (hd : ∀ i ∈ s, Ok (d i)) :
    (∑ u ∈ s.powerset, wt s d B l u * f (node d A u)) = transform s d A B l f := by
  unfold transform cm
  rw [prod_add, mul_sum]
  apply sum_congr rfl
  intro u hu
  have hx : ∀ i ∈ u, 0 < (d i).h :=
    fun i hi => dh (hd i ((mem_powerset.mp hu) hi))
  rw [node, hf.2 _ _ ha (prod_pos hx), char_prod hf _ _ hx, prod_mul_distrib]
  unfold wt
  ring

lemma expand_pow [DecidableEq ι] (s : Finset ι) (d : ι → Atom)
    (A B : ℝ) (k l : ℕ) (ha : 0 < A) (hd : ∀ i ∈ s, Ok (d i)) :
    (∑ u ∈ s.powerset, wt s d B l u * (node d A u : ℂ)^k) = (moment s d A B k l : ℂ) := by
  have h : CharOk (fun x : ℝ => (x : ℂ)^k) := by
    constructor
    · simp
    · intros; simp [mul_pow]
  rw [expand h _ _ _ _ _ ha hd]
  simp [transform, moment, cm, step]
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

variable {s : Finset ι} {t : Finset κ} {d : ι → Atom} {e : κ → Atom}
  {A B C D : ℝ} {l n m : ℕ}

theorem recover (hs : s.card ≤ n) (ht : t.card ≤ n)
    (hd : ∀ i ∈ s, Ok (d i)) (he : ∀ j ∈ t, Ok (e j))
    (ha : 0 < A) (hc : 0 < C)
    (heq : ∀ k < 2^(n+1), moment s d A B k l = moment t e C D k l)
    {f : ℝ → ℂ} (hf : CharOk f) :
    transform s d A B l f = transform t e C D l f := by
  classical
  let I := s.powerset.disjSum t.powerset
  let x := Sum.elim (node d A) (node e C)
  let w := Sum.elim (wt s d B l) (fun u => -wt t e D l u)
  have hI : I.card ≤ 2^(n+1) := by
    simp only [I, card_disjSum, card_powerset, pow_succ, mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) hs)
      (Nat.pow_le_pow_right (by decide) ht)
  have split (g : ℝ → ℂ) :
      ∑ i ∈ I, w i * g (x i) = (∑ u ∈ s.powerset, wt s d B l u * g (node d A u)) -
      ∑ u ∈ t.powerset, wt t e D l u * g (node e C u) := by
    simp only [I, x, w, sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
      sum_neg_distrib, sub_eq_add_neg]
  have hm : ∀ k < I.card, ∑ i ∈ I, w i * (x i : ℂ)^k = 0 := by
    intro k hk
    rw [split (fun y => (y : ℂ)^k), expand_pow _ _ _ _ _ _ ha hd,
      expand_pow _ _ _ _ _ _ hc he, heq _ (hk.trans_le hI), sub_self]
  have z := interp I x w hm f
  rw [split, expand hf _ _ _ _ _ ha hd, expand hf _ _ _ _ _ hc he] at z
  exact sub_eq_zero.mp z

lemma hit {i : ι} (hi : i ∈ s)
    (hd : Ok (d i)) (he : ∀ j ∈ t, Ok (e j)) (hD : 0 < D)
    (hle : ∀ j ∈ t, (e j).h ≤ (d i).h)
    (heq : ∀ f, CharOk f → transform s d A B l f = transform t e C D l f) :
    ∃ j ∈ t, (e j).h = (d i).h ∧ odds l (e j) = odds l (d i) := by
  let f := chi (d i).h (odds l (d i))
  have hf : CharOk f := ⟨by simp [f,chi], chi_mul _ _⟩
  have yi := ypos l hd
  have hz : cm f l (d i) = 0 := (cm_zero _ _ hd).mpr (chi_self hd.1 yi)
  have hz' : transform t e C D l f = 0 := by
    rw [← heq f hf, transform, prod_eq_zero hi hz, mul_zero]
  have h1 : f C ≠ 0 := Complex.exp_ne_zero _
  have h2 : ((D^l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero l hD.ne')
  have hh := (mul_eq_zero.mp hz').resolve_left (mul_ne_zero h1 h2)
  obtain ⟨j, hj, hjz⟩ := prod_eq_zero_iff.mp hh
  exact ⟨j,hj,match_zero l hd.1 yi (he j hj) (hle j hj) hjz⟩
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

lemma odds_line {d e : Atom} (hd : Ok d) (he : Ok e)
    (hh : d.h = e.h) {l : ℕ} (hz : odds l d = odds l e) :
    (d.b*e.a - e.b*d.a) * (e.h^l-1) + (e.a-d.a) = 0 := by
  unfold odds at hz
  rw [hh, div_eq_div_iff (mul_pos hd.2.1 (pow_pos (dh he) l)).ne'
    (mul_pos he.2.1 (pow_pos (dh he) l)).ne'] at hz
  apply mul_right_cancel₀ (pow_ne_zero l (dh he).ne')
  rw [zero_mul]
  convert sub_eq_zero.mpr hz using 1
  ring

lemma odds_eq {d e : Atom} (hd : Ok d) (he : Ok e) (hh : d.h = e.h)
    {l r : ℕ} (hne : l ≠ r) (hl : odds l d = odds l e) (hr : odds r d = odds r e) :
    d = e := by
  have h1 := odds_line hd he hh hl
  have h2 := odds_line hd he hh hr
  have hp := (pow_right_strictMono₀ he.1).injective.ne hne
  have ha : d.b*e.a - e.b*d.a = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hp)
    linarith
  rw [ha, zero_mul, zero_add] at h1
  have h3 := sub_eq_zero.mp h1
  rw [h3] at ha
  have h4 := mul_right_cancel₀ hd.2.1.ne' (sub_eq_zero.mp ha)
  cases d; cases e; congr; exact h3.symm

lemma match_slices {t : Finset κ} {d : Atom} {e : κ → Atom} {m : ℕ}
    (hd : Ok d) (he : ∀ j ∈ t, Ok (e j))
    (hc : (t.filter (fun j => (e j).h = d.h)).card ≤ m)
    (h : ∀ l ≤ m, ∃ j ∈ t, (e j).h = d.h ∧ odds l (e j) = odds l d) :
    ∃ j ∈ t, e j = d := by
  classical
  have step : ∀ l : Fin (m+1), ∃ j ∈ t, (e j).h = d.h ∧ odds l.val (e j) = odds l.val d :=
    fun l => h _ (Nat.le_of_lt_succ l.isLt)
  choose q hq using step
  obtain ⟨i, _, j, _, hn, hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (univ : Finset (Fin (m+1)))) (t := t.filter (fun j => (e j).h = d.h))
    (f := q) (by simpa using Nat.lt_succ_of_le hc)
    (fun i _ => mem_filter.mpr ⟨(hq i).1,(hq i).2.1⟩)
  refine ⟨q i, (hq i).1, odds_eq (he _ (hq i).1) hd (hq i).2.1
    (show i.val ≠ j.val from fun heq => hn (Fin.ext heq)) (hq i).2.2 ?_⟩
  rw [hij]
  exact (hq j).2.2
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

variable {s : Finset ι} {t : Finset κ} {d : ι → Atom} {e : κ → Atom}
         {m n : ℕ} {A B C D : ℝ}

def Good (m n : ℕ) (s : Finset ι) (d : ι → Atom) :=
  s.card ≤ n ∧ (∀ i ∈ s, Ok (d i)) ∧ ∀ x, (s.filter fun i => (d i).h=x).card ≤ m

def Agree (m n : ℕ) (s : Finset ι) (t : Finset κ) (d : ι → Atom) (e : κ → Atom)
    (A B C D : ℝ) :=
  ∀ k < 2^(n+1), ∀ l ≤ m, moment s d A B k l = moment t e C D k l

lemma pair_from {i : ι} (gs : Good m n s d) (gt : Good m n t e)
    (ha : 0 < A) (hc : 0 < C) (hd : 0 < D) (h : Agree m n s t d e A B C D) (hi : i ∈ s)
    (hle : ∀ j ∈ t, (e j).h ≤ (d i).h) :
    ∃ j ∈ t, e j = d i := by
  apply match_slices (gs.2.1 i hi) gt.2.1 (gt.2.2 _)
  intro l hl
  apply hit hi (gs.2.1 _ hi) gt.2.1 (C := C) (B := B) (A := A) hd hle
  exact fun _ hf => recover gs.1 gt.1 gs.2.1 gt.2.1 ha hc (fun k hk => h k hk l hl) hf

lemma pair_exists (gs : Good m n s d) (gt : Good m n t e)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (h : Agree m n s t d e A B C D) (hne : s.Nonempty ∨ t.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ t, e j = d i := by
  classical
  let I := s.image (fun i => (d i).h) ∪ t.image (fun j => (e j).h)
  have hI : I.Nonempty := by
    rcases hne with ⟨i,hi⟩|⟨j,hj⟩
    · exact ⟨_, mem_union_left _ (mem_image_of_mem (fun i => (d i).h) hi)⟩
    · exact ⟨_, mem_union_right _ (mem_image_of_mem (fun j => (e j).h) hj)⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image I id hI
  rcases mem_union.mp hM with hl|hr
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact ⟨i,hi,pair_from gs gt ha hc hd h hi (fun j hj =>
      hmax _ (mem_union_right _ (mem_image_of_mem (fun j => (e j).h) hj)))⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    have hh : Agree m n t s e d C D A B := fun k hk l hl => (h k hk l hl).symm
    obtain ⟨i,hi,hij⟩ := pair_from gt gs hc ha hb hh hj (fun i hi =>
      hmax _ (mem_union_left _ (mem_image_of_mem (fun i => (d i).h) hi)))
    exact ⟨i,hi,j,hj,hij.symm⟩

lemma good_sub {v : Finset ι} (gs : Good m n s d) (hv : v ⊆ s) :
    Good m n v d :=
  ⟨(card_le_card hv).trans gs.1, fun i hi => gs.2.1 i (hv hi),
    fun x => (card_le_card (filter_subset_filter _ hv)).trans (gs.2.2 x)⟩

lemma rm [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ}
    (gs : Good m n s d) (h : Agree m n s t d e A B C D)
    (hi : i ∈ s) (hj : j ∈ t) (hij : e j = d i) :
    Agree m n (s.erase i) (t.erase j) d e A B C D := by
  intro k hk l hl
  have v := gs.2.1 i hi
  have u : 0 < 1-(d i).a-(d i).b := by linarith [v.2.2.2]
  have x := dh v
  have a := v.2.1
  have b := v.2.2.1
  have p : 0 < step ((d i).h^k) l (d i) := by unfold step; positivity
  apply mul_right_cancel₀ p.ne'
  calc
    _ = moment s d A B k l := by rw [moment, moment, mul_assoc, prod_erase_mul _ _ hi]
    _ = moment t e C D k l := h k hk l hl
    _ = _ := by symm; rw [moment, moment, mul_assoc, ← hij, prod_erase_mul _ _ hj]
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

variable {s : Finset ι} {t : Finset κ} {d : ι → Atom} {e : κ → Atom}
         {m n : ℕ} {A B C D : ℝ}

lemma reconstruct (hm : 1 ≤ m)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (gs : Good m n s d) (gt : Good m n t e) (h : Agree m n s t d e A B C D) :
    A = C ∧ B = D ∧ ∀ f : Atom → ℕ, ∑ i ∈ s, f (d i) = ∑ j ∈ t, f (e j) := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s.Nonempty ∨ t.Nonempty
    · obtain ⟨i,hi,j,hj,hij⟩ := pair_exists gs gt ha hb hc hd h hn
      obtain ⟨h1,h2,h3⟩ := ih _ (erase_ssubset hi) (good_sub gs (erase_subset _ _))
        (good_sub gt (erase_subset _ _)) (rm gs h hi hj hij)
      refine ⟨h1,h2,fun f => ?_⟩
      rw [← sum_erase_add _ _ hi, ← sum_erase_add t _ hj, h3 f, hij]
    · rw [not_or] at hn
      have h1 := not_nonempty_iff_eq_empty.mp hn.1
      have h2 := not_nonempty_iff_eq_empty.mp hn.2
      subst s t
      have p : 1 < 2^(n+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
      refine ⟨?_,?_,by simp⟩
      · simpa [moment] using h 1 p 0 (Nat.zero_le _)
      · simpa [moment] using h 0 (Nat.zero_lt_of_lt p) 1 hm

lemma equiv_iff_counts [Fintype ι] [Fintype κ] (d : ι → Atom) (e : κ → Atom)
    (h : ∀ f : Atom → ℕ, ∑ i, f (d i) = ∑ j, f (e j)) :
    ∃ v : ι ≃ κ, ∀ i, d i = e (v i) := by
  classical
  have hh (x : Atom) : Fintype.card {i // d i = x} = Fintype.card {j // e j = x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter, card_filter]
    exact h (fun y => if y=x then 1 else 0)
  let u := fun x => Fintype.equivOfCardEq (hh x)
  let v := (Equiv.sigmaFiberEquiv d).symm.trans ((Equiv.sigmaCongrRight u).trans
    (Equiv.sigmaFiberEquiv e))
  exact ⟨v, fun i => ((u (d i) ⟨i,rfl⟩).property).symm⟩
end PM
end

noncomputable section
namespace PM
variable {ι κ : Type}

lemma poisson (x : ℝ) (k : ℕ) :
    HasSum (fun t : ℕ => Real.exp (-x)*x^t/t.factorial*t.descFactorial k) (x^k) := by
  apply (hasSum_nat_add_iff' k).mp
  rw [sum_eq_zero (fun i hi => by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi)]
    simp), sub_zero]
  have E : HasSum (fun i : ℕ => x^i / i.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have he := E.mul_left (Real.exp (-x)*x^k)
  rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at he
  refine he.congr_fun fun i => ?_
  have f : (i.factorial : ℝ) * (i+k).descFactorial k = (i+k).factorial := by
    exact_mod_cast (show i.factorial * (i+k).descFactorial k = (i+k).factorial from
      by simpa using (Nat.factorial_mul_descFactorial (show k ≤ i+k by omega)))
  have q : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero i)
  have p : ((i+k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  rw [pow_add]
  field_simp
  rw [← f]
  ring
end PM
end

open Finset

theorem Conjectures.TwinPrimes.IdentifyingThreeWayFactorsFromPoissonMomentSlices :
    (by
  classical
  exact
    ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    let ok := fun {r : ℕ} (h a b : Fin r → ℝ) => r ≤ n ∧
     (∀ i, 1 < h i ∧ 0 < a i ∧ 0 < b i ∧ a i+b i < 1) ∧
     ∀ x, (Finset.univ.filter fun i => h i=x).card ≤ m
    let same := fun {r s : ℕ} (h a b : Fin r → ℝ) (g c d : Fin s → ℝ) =>
     ∃ e : Fin r ≃ Fin s, ∀ i, h i=g (e i) ∧ a i=c (e i) ∧ b i=d (e i)
    let M := fun {r : ℕ} (A B : ℝ) (h a b : Fin r → ℝ) (k l : ℕ) =>
     A^k*B^l*∏ i, (a i*h i^(k+l)+b i*h i^l+(1-a i-b i))
    (∀ x : ℝ, 0 < x → ∀ k : ℕ, HasSum (fun t : ℕ => Real.exp (-x)*x^t/t.factorial*t.descFactorial k) (x^k)) ∧
    (∀ (r s : ℕ) (h a b : Fin r → ℝ) (g c d : Fin s → ℝ) (A B C D : ℝ),
     ok h a b → ok g c d → 0 < A → 0 < B → 0 < C → 0 < D →
     (∀ k < 2^(n+1), ∀ l ≤ m, M A B h a b k l=M C D g c d k l) →
     A=C ∧ B=D ∧ same h a b g c d) ∧
    (m ≤ 3 → ∃ (r s : ℕ) (h a b : Fin r → ℝ) (g c d : Fin s → ℝ),
     ok h a b ∧ ok g c d ∧ ¬same h a b g c d ∧ ∀ k, ∀ l < m, M 1 1 h a b k l=M 1 1 g c d k l)) := by
  classical
  intro m n hm hmn
  dsimp only
  refine ⟨fun x _ k => PM.poisson x k,?_,?_⟩
  · intro r s h a b g c d A B C D ho hp ha hb hc hd hM
    let u : Fin r → PM.Atom := fun i => ⟨h i,a i,b i⟩
    let v : Fin s → PM.Atom := fun i => ⟨g i,c i,d i⟩
    have hu : PM.Good m n univ u :=
      ⟨by simpa using ho.1,fun i _ => ho.2.1 i,ho.2.2⟩
    have hv : PM.Good m n univ v :=
      ⟨by simpa using hp.1,fun i _ => hp.2.1 i,hp.2.2⟩
    have hAgree : PM.Agree m n univ univ u v A B C D := by
      intro k hk l hl
      have H := hM k hk l hl
      simpa only [PM.moment,PM.step,u,v,pow_add,mul_assoc,mul_left_comm,mul_comm,add_assoc]
        using H
    obtain ⟨h₁,h₂,h₃⟩ := PM.reconstruct hm ha hb hc hd hu hv hAgree
    obtain ⟨p,hp'⟩ := PM.equiv_iff_counts u v h₃
    exact ⟨h₁,h₂,p,fun i => ⟨congrArg PM.Atom.h (hp' i),congrArg PM.Atom.a (hp' i),
      congrArg PM.Atom.b (hp' i)⟩⟩
  · intro h3
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl|rfl|rfl
    · refine ⟨1,1,fun _ => 2,![1/4],![1/4],
        fun _ => 2,![1/4],![2/4],?_,?_,?_,?_⟩
      · refine ⟨hmn,?_,?_⟩
        · intro i; fin_cases i; norm_num
        · intro x; exact le_trans (Finset.card_filter_le _ _) (by simp)
      · refine ⟨hmn,?_,?_⟩
        · intro i; fin_cases i; norm_num
        · intro x; exact le_trans (Finset.card_filter_le _ _) (by simp)
      · rintro ⟨p,hp⟩
        have hz := hp 0
        generalize p 0 = j at hz
        fin_cases j; norm_num at hz
      · intro k l hl
        have hc : l = 0 := by omega
        rcases hc with rfl
        norm_num [Fin.prod_univ_succ,pow_add]
        ring
    · refine ⟨2,2,fun _ => 2,![1/11,1/12],![4/11,5/12],
        fun _ => 2,![1/11,1/12],![6/11,3/12],?_,?_,?_,?_⟩
      · refine ⟨hmn,?_,?_⟩
        · intro i; fin_cases i <;> norm_num
        · intro x; exact le_trans (Finset.card_filter_le _ _) (by simp)
      · refine ⟨hmn,?_,?_⟩
        · intro i; fin_cases i <;> norm_num
        · intro x; exact le_trans (Finset.card_filter_le _ _) (by simp)
      · rintro ⟨p,hp⟩
        have hz := hp 0
        generalize p 0 = j at hz
        fin_cases j <;> norm_num at hz
      · intro k l hl
        have hc : l = 0 ∨ l = 1 := by omega
        rcases hc with rfl|rfl
        all_goals norm_num [Fin.prod_univ_succ,pow_add]
        ring
    · refine ⟨3,3,fun _ => 2,![1/13,1/19,1/16],![8/13,4/19,9/16],
        fun _ => 2,![1/13,1/19,1/16],![10/13,6/19,5/16],?_,?_,?_,?_⟩
      · refine ⟨hmn,?_,?_⟩
        · intro i; fin_cases i <;> norm_num
        · intro x; exact le_trans (Finset.card_filter_le _ _) (by simp)
      · refine ⟨hmn,?_,?_⟩
        · intro i; fin_cases i <;> norm_num
        · intro x; exact le_trans (Finset.card_filter_le _ _) (by simp)
      · rintro ⟨p,hp⟩
        have hz := hp 0
        generalize p 0 = j at hz
        fin_cases j <;> norm_num at hz
      · intro k l hl
        have hc : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        rcases hc with rfl|rfl|rfl
        all_goals norm_num [Fin.prod_univ_succ,pow_add]
        all_goals ring
