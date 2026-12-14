import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.AuditA

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Erdos773/IndependentPowerAudit.lean (second part). Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/

open Filter Finset
noncomputable section
namespace IndependentPowerAudit

open scoped RealInnerProductSpace

variable {N : ℕ}

open scoped ComplexConjugate

theorem sample_permute (n : ℕ) (f : Label → ℝ) (e : Label → Label)
    (hee : Function.Involutive e) (he : ∀ p ∈ sample n, e p ∈ sample n) :
    average (sample n) f = average (sample n) (fun p => f (e p)) := by
  unfold average
  rw [sum_permute _ f e he hee.injective.injOn]

theorem flip_pairs (a b c d : Vec N) :
    four (sample N) a b c d = four (sample N) c d a b := by
  unfold four
  rw [sample_permute N _ flipSlope (by intro p; simp [flipSlope]) (fun _ => sample_flipSlope)]
  apply congrArg (average (sample N))
  funext p
  simp only [Label.x,Label.y,Label.u,Label.v,flipSlope,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem flip_all (a b c d : Vec N) :
    four (sample N) a b c d = four (sample N) d c b a := by
  unfold four
  rw [sample_permute N _ flipLift (fun _ => rfl) (fun _ => sample_flipLift)]
  apply congrArg (average (sample N))
  funext p
  simp only [Label.x,Label.y,Label.u,Label.v,flipLift]
  ring

def XInverseGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ h a f g : Vec n, Small h → Bounded a 1 → Bounded f 1 → Bounded g 1 →
    (n:ℝ)^(-b) ≤ |four (sample n) h f a g| →
    ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-(10^48*b)) ≤ ⟪h, wave n p q r⟫

theorem inverse_by_symmetry (H : XInverseGoal) : InverseGoal := by
  intro b hb hb'
  filter_upwards [H b hb hb'] with n hn
  intro i h a f g hh ha hf hg he
  cases i <;> simp only [ordered] at he
  · exact hn h a f g hh ha hf hg he
  · rw [flip_pairs] at he
    exact hn h a g f hh ha hg hf he
  · rw [flip_pairs,flip_all] at he
    exact hn h a f g hh ha hf hg he
  · rw [flip_all] at he
    exact hn h a g f hh ha hg hf he


/- Two elementary gap lemmas for many small linear phases. -/
theorem near_pair {T D : ℕ} (hd : 0 < D) (ht : 16*D^2 ≤ T)
    {s : Finset ℕ} (hs : s ⊆ range T) (hdens : T ≤ D*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, j < i ∧ i-j ≤ 2*D := by
  have hle : 2*D < T := by nlinarith
  have hh : (range (T+2*D)).card < (s ×ˢ range (2*D)).card := by
    rw [card_product,card_range,card_range]
    nlinarith
  have hmap : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2)
      ↑(s ×ˢ range (2*D)) ↑(range (T+2*D)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (hs hi)) (mem_range.mp hj))
  obtain ⟨⟨i,a⟩,hia,⟨j,b⟩,hjb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh hmap
  obtain ⟨hi,ha⟩ := mem_product.mp hia
  obtain ⟨hj,hb⟩ := mem_product.mp hjb
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  simp only [ne_eq,Prod.mk.injEq] at hne
  change i+a = j+b at he
  change a < _ at ha'
  change b < _ at hb'
  by_cases hij : j < i
  · exact ⟨i,hi,j,hj,hij,by omega⟩
  · exact ⟨j,hj,i,hi,by omega,by omega⟩

theorem far_pair {T D : ℕ} (hd : 0 < D) (ht : 16*D^2 ≤ T)
    {s : Finset ℕ} (hdens : T ≤ D*s.card)
    (tagOf : ℕ → ℤ) (h : ∀ i ∈ s, tagOf i ∈ side (3*D)) :
    ∃ i ∈ s, ∃ j ∈ s, j < i ∧ tagOf i = tagOf j ∧ T ≤ 16*D^2*(i-j) := by
  let r := T/(8*D^2)
  have hl : 8*D^2*r ≤ T := Nat.mul_div_le _ _
  have hp : 0 < 8*D^2 := by positivity
  have hm := Nat.mod_lt T hp
  have hmod := Nat.mod_add_div T (8*D^2)
  have hr : T ≤ 16*D^2*r := by unfold r; nlinarith
  have hrp : 0 < r := by
    unfold r
    exact Nat.div_pos (by omega) hp
  have hh : (side (3*D) ×ˢ range r).card < s.card := by
    rw [card_product,side_card,card_range]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
    have h1 : 2*(3*D)+1 < 8*D := by omega
    calc
      _ < D * (8*D*r) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h1 hrp) hd
      _ = 8*D^2*r := by ring
      _ ≤ _ := hl.trans hdens
  let f := fun i : ℕ => (tagOf i,i % r)
  have hmap : Set.MapsTo f ↑s ↑(side (3*D) ×ˢ range r) :=
    fun i hi => mem_product.mpr ⟨h i hi,mem_range.mpr (Nat.mod_lt i hrp)⟩
  have aux (i j : ℕ) (hij : j < i) (he : f i = f j) :
      j < i ∧ tagOf i = tagOf j ∧ T ≤ 16*D^2*(i-j) := by
    have he' : j ≡ i [MOD r] := (congrArg Prod.snd he).symm
    have hdiv := (Nat.modEq_iff_dvd' hij.le).mp he'
    exact ⟨hij,congrArg Prod.fst he,hr.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdiv))⟩
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh hmap
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact ⟨j,hj,i,hi,aux _ _ hij he.symm⟩
  · exact ⟨i,hi,j,hj,aux _ _ hij he⟩

theorem diff_approx {s : Finset ℕ} {α E : ℝ} {b : ℕ → ℤ}
    (h : ∀ i ∈ s, |(i:ℝ)*α - b i| ≤ E) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (hij : j < i) : |((i-j:ℕ):ℝ)*α - ((b i-b j:ℤ):ℝ)| ≤ 2*E := by
  rw [Nat.cast_sub hij.le,Int.cast_sub,show ((i:ℝ)-j)*α-((b i:ℝ)-b j)
    = ((i:ℝ)*α-b i)-((j:ℝ)*α-b j) by ring]
  exact (abs_sub _ _).trans ((add_le_add (h i hi) (h j hj)).trans_eq (two_mul _).symm)


/-- A clustered set of large linear correlations forces a precise small denominator. -/
theorem many_linear {T D : ℕ} (hd : 0 < D) (ht : 16*D^2 ≤ T)
    {s : Finset ℕ} (hs : s ⊆ range T) (hdens : T ≤ D*s.card) {α : ℝ}
    {b : ℕ → ℤ} (h : ∀ i ∈ s, |(i:ℝ)*α - b i| ≤ (D:ℝ)/T) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*D ∧ ∃ a : ℤ, |(q:ℝ)*α-a| * (T:ℝ)^2 ≤ 64*(D:ℝ)^4 := by
  have ht0 : 0 < T := by nlinarith
  have ht' : 0 < (T:ℝ) := by positivity
  obtain ⟨u,hu,v,hv,hvu,hq⟩ := near_pair hd ht hs hdens
  let q := u-v
  let a := b u-b v
  let E := (q:ℝ)*α-a
  have hq' : (q:ℝ) ≤ 2*D := by exact_mod_cast hq
  have hqt : (q:ℝ) ≤ T := by exact_mod_cast (show q ≤ T by unfold q; nlinarith)
  have he : |E| ≤ 2*((D:ℝ)/T) := diff_approx h hu hv hvu
  let t (i : ℕ) := (q:ℤ)*b i - (i:ℤ)*a
  have htMem (i : ℕ) (hi : i ∈ s) : t i ∈ side (3*D) := by
    have hi' : (i:ℝ) ≤ T := by exact_mod_cast (mem_range.mp (hs hi)).le
    have hh : (t i:ℝ) = (i:ℝ)*E-(q:ℝ)*((i:ℝ)*α-b i) := by
      unfold t E
      push_cast
      ring
    have hle : |(t i:ℝ)| ≤ 3*D := by
      rw [hh]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul, Nat.abs_cast, Nat.abs_cast]
      calc
        _ ≤ T*(2*((D:ℝ)/T)) + T*((D:ℝ)/T) := add_le_add (mul_le_mul hi' he (abs_nonneg _) (by positivity))
            (mul_le_mul hqt (h i hi) (abs_nonneg _) (by positivity))
        _ = _ := by field_simp; ring
    have hle' : |t i| ≤ ((3*D:ℕ):ℤ) := by exact_mod_cast hle
    exact mem_Icc.mpr (abs_le.mp hle')
  obtain ⟨i,hi,j,hj,hij,htag,hgap⟩ := far_pair hd ht hdens t htMem
  have htag' : ((i-j:ℕ):ℝ)*a = (q:ℝ)*((b i-b j:ℤ):ℝ) := by
    have hx := congrArg (fun x : ℤ => (x:ℝ)) htag
    unfold t at hx
    rw [Nat.cast_sub hij.le,Int.cast_sub (b i) (b j)]
    push_cast at hx
    linarith
  have hprod : ((i-j:ℕ):ℝ)*E = (q:ℝ)*(((i-j:ℕ):ℝ)*α - ((b i-b j:ℤ):ℝ)) := by
    unfold E
    rw [mul_sub,mul_sub,htag']
    ring
  have hest : ((i-j:ℕ):ℝ)*|E| * T ≤ 4*(D:ℝ)^2 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (i-j) : (0:ℝ) ≤ (i-j:ℕ)),← abs_mul,hprod,abs_mul,
      Nat.abs_cast]
    calc
      _ ≤ (2*D)*(2*((D:ℝ)/T))*T := mul_le_mul_of_nonneg_right
        (mul_le_mul hq' (diff_approx h hi hj hij) (abs_nonneg _) (by positivity)) ht'.le
      _ = _ := by field_simp; ring
  refine ⟨q,Nat.sub_pos_of_lt hvu,hq,a,?_⟩
  have hgap' : (T:ℝ) ≤ 16*(D:ℝ)^2*((i-j:ℕ):ℝ) := by exact_mod_cast hgap
  calc
    _ = (T:ℝ)*(|E| * T) := by unfold E; ring
    _ ≤ 16*(D:ℝ)^2*((i-j:ℕ):ℝ)*(|E| * T) :=
      mul_le_mul_of_nonneg_right hgap' (by positivity)
    _ = 16*(D:ℝ)^2*(((i-j:ℕ):ℝ)*|E| * T) := by ring
    _ ≤ 16*(D:ℝ)^2*(4*(D:ℝ)^2) := mul_le_mul_of_nonneg_left hest (by positivity)
    _ = _ := by ring


def phase (x : ℝ) := Complex.exp ((x:ℂ)*(2*Real.pi*Complex.I))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  apply mul_left_cancel₀ (a := phase x) (norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num))
  rw [← phase_add,add_neg_cancel,Complex.mul_conj, Complex.normSq_eq_norm_sq,phase_norm]
  simp [phase]

theorem phase_chord (x : ℝ) : 4*|x - round x| ≤ ‖phase x - 1‖ := by
  let y := x - (round x:ℝ)
  have hp : phase x = Complex.exp (Complex.I*((2*Real.pi*y:ℝ):ℂ)) := by
    calc
      _ = phase (y + round x) := by rw [show y + (round x:ℝ) = x by unfold y; ring]
      _ = phase y := by
        rw [phase_add,show phase (round x:ℝ) = 1 by
          unfold phase
          rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I],mul_one]
      _ = _ := by unfold phase; push_cast; congr 1; ring
  have hr : |Real.pi*y| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le).trans_eq (by ring)
  have hs := Real.mul_abs_le_abs_sin hr
  rw [abs_mul,abs_of_pos Real.pi_pos,show 2/Real.pi * (Real.pi * |y|) = 2*|y| by
    field_simp] at hs
  rw [hp, Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*y/2 = Real.pi*y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|y| ≤ _
  linarith

theorem linear_cancel (x : ℝ) (L : ℕ) :
    ‖∑ i ∈ range L, phase x ^ i‖ * (4*|x-round x|) ≤ 2 := by
  apply (mul_le_mul_of_nonneg_left (phase_chord x) (norm_nonneg _)).trans
  rw [← norm_mul,geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,phase_norm,one_pow,norm_one]
  norm_num


/-- Positive-lag autocorrelation, including the full overlap at lag zero. -/
def corr (f : ℕ → ℂ) (L h : ℕ) :=
  ∑ i ∈ range (L-h), f (i+h) * conj (f i)

theorem triangle_step (f : ℕ → ℂ) (L : ℕ) :
    (∑ h ∈ range (L+1), corr f (L+1) h) =
    (∑ h ∈ range L, corr f L h) + f L * conj (∑ j ∈ range (L+1), f j) := by
  have aux (h : ℕ) (hh : h ∈ range (L+1)) : corr f (L+1) h =
      corr f L h + f L * conj (f (L+1-1-h)) := by
    have hl := mem_range.mp hh
    unfold corr
    rw [show L+1-h = L-h+1 by omega,sum_range_succ,show L-h+h = L by omega,
      Nat.add_sub_cancel]
  rw [sum_congr rfl aux,sum_add_distrib, ← mul_sum,
    sum_range_reflect (fun j => conj (f j)) (L+1),map_sum,sum_range_succ (fun h => corr f L h)]
  simp [corr]

theorem triangle_id {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ = 1) (L : ℕ) :
    (∑ i ∈ range L, f i) * conj (∑ i ∈ range L, f i) + (L:ℂ) =
    (∑ h ∈ range L, corr f L h) + conj (∑ h ∈ range L, corr f L h) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hu : f L * conj (f L) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hf]
      simp
    rw [triangle_step,sum_range_succ]
    simp only [map_add,map_mul,starRingEnd_self_apply,Nat.cast_succ]
    linear_combination ih - hu

theorem triangle_bound {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ = 1) (L : ℕ) :
    ‖∑ i ∈ range L, f i‖^2 ≤ 2 * ∑ h ∈ range L, ‖corr f L h‖ := by
  have hh := triangle_id hf L
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at hh
  have hre := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re,Complex.conj_re] at hre
  linarith only [hre, (Complex.re_le_norm _).trans (norm_sum_le (range L) (corr f L)),
    Nat.cast_nonneg L (α:=ℝ)]

def quad (x y c : ℝ) (i : ℕ) := phase (x*i^2+y*i+c)

theorem quad_corr (x y c : ℝ) (L h : ℕ) :
    corr (quad x y c) L h = phase (x*h^2+y*h) *
      ∑ i ∈ range (L-h), (phase ((h:ℝ)*(2*x)))^i := by
  rw [corr,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hpow (t : ℝ) : phase t ^ i = phase (i*t) := by
    unfold phase
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [quad,quad,← phase_neg,← phase_add,hpow,← phase_add]
  push_cast
  congr 1
  ring

theorem quad_corr_small (x y c : ℝ) (L h : ℕ) :
    ‖corr (quad x y c) L h‖ * (4*|(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))|) ≤ 2 := by
  rw [quad_corr,norm_mul,phase_norm,one_mul]
  exact linear_cancel _ _

theorem corr_bound {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) (L h : ℕ) :
    ‖corr f L h‖ ≤ (L:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [hf]


def goodShifts (x : ℝ) (L T D : ℕ) :=
  (range L).filter fun h : ℕ => |(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))| ≤ (D:ℝ)/T

theorem quadratic_mass {T D L : ℕ} (hT : 0 < T) (hD : 0 < D) (hL : L ≤ T)
    (x y c : ℝ) :
    ‖∑ i ∈ range L, quad x y c i‖^2 ≤
      2*((T:ℝ)*((T:ℝ)/D)+((goodShifts x L T D).card:ℝ)*T) := by
  have ht : 0 < (T:ℝ) := by positivity
  have hd : 0 < (D:ℝ) := by positivity
  have hl : (L:ℝ) ≤ (T:ℝ) := by exact_mod_cast hL
  have hu (i : ℕ) : ‖quad x y c i‖ = 1 := phase_norm _
  apply (triangle_bound hu L).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  let P := fun h : ℕ => |(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))| ≤ (D:ℝ)/T
  have aux (h : ℕ) (_ : h ∈ range L) :
      ‖corr (quad x y c) L h‖ ≤ (T:ℝ)/D + if P h then (T:ℝ) else 0 := by
    split
    · exact (corr_bound hu L h).trans (hl.trans (le_add_of_nonneg_left (by positivity)))
    · rename_i hn
      have hne : (D:ℝ)/T < |(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))| := lt_of_not_ge hn
      have he := mul_le_mul_of_nonneg_left hne.le (norm_nonneg (corr (quad x y c) L h))
      have hh : ‖corr (quad x y c) L h‖ * ((D:ℝ)/T) ≤ 1 := by
        linarith only [quad_corr_small x y c L h,he]
      rw [add_zero,le_div_iff₀ hd]
      rwa [← mul_div_assoc,div_le_iff₀ ht, one_mul] at hh
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hl (by positivity)) le_rfl

theorem quadratic_inverse_nat {T D L : ℕ} (hD : 0 < D) (ht : 16*D^2 ≤ T) (hL : L ≤ T)
    {x y c : ℝ} (hl : 4*(T:ℝ)^2 ≤ (D:ℝ)*‖∑ i ∈ range L, quad x y c i‖^2) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 4*D ∧ ∃ a : ℤ, |(q:ℝ)*x-a| * (T:ℝ)^2 ≤ 64*(D:ℝ)^4 := by
  let s := goodShifts x L T D
  have hT : 0 < T := by nlinarith
  have hTr : 0 < (T:ℝ) := by positivity
  have hd : 0 < (D:ℝ) := by positivity
  have hs : s ⊆ range T := (filter_subset _ _).trans (range_mono hL)
  have hsum := hl.trans (mul_le_mul_of_nonneg_left (quadratic_mass hT hD hL x y c) hd.le)
  have hden : T ≤ D*s.card := by
    have he : 4*(T:ℝ)^2 ≤ 2*(T:ℝ)^2 + 2*(D:ℝ)*s.card*T := by
      refine hsum.trans (le_of_eq ?_)
      unfold s
      field_simp
    have hle : (T:ℝ) ≤ (D:ℝ)*s.card := by
      apply le_of_mul_le_mul_right _ hTr
      linarith
    exact_mod_cast hle
  obtain ⟨r,hr,hb,a,ha⟩ := many_linear hD ht hs hden (α:=2*x)
    (b := fun i => round ((i:ℝ)*(2*x))) (fun i hi => (mem_filter.mp hi).2)
  refine ⟨2*r,by omega,by omega,a,?_⟩
  rw [show ((2*r:ℕ):ℝ)*x = (r:ℝ)*(2*x) by push_cast; ring]
  exact ha

theorem quadratic_inverse {T L : ℕ} {V : ℝ} (hv : 1 ≤ V) (ht : 400*V^4 ≤ (T:ℝ)) (hL : L ≤ T)
    {x y c : ℝ} (hl : (T:ℝ)/V ≤ ‖∑ i ∈ range L, quad x y c i‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 20*V^2 ∧
      ∃ a : ℤ, |(q:ℝ)*x-a| * (T:ℝ)^2 ≤ 40000*V^8 := by
  let D := ⌈4*V^2⌉₊
  have hp : 0 < V := by linarith
  have hd : 4*V^2 ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : (D:ℝ) ≤ 5*V^2 := by
    unfold D
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 4*V^2 by positivity)]
  have hd0 : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hsize : 16*D^2 ≤ T := by
    have h : 16*(D:ℝ)^2 ≤ (T:ℝ) := by
      nlinarith only [pow_le_pow_left₀ (by positivity) hd' 2,ht]
    exact_mod_cast h
  have hsum : 4*(T:ℝ)^2 ≤ (D:ℝ)*‖∑ i ∈ range L, quad x y c i‖^2 := by
    refine le_trans ?_ (mul_le_mul hd (pow_le_pow_left₀ (by positivity) hl 2)
      (by positivity) (by positivity))
    exact le_of_eq (by field_simp)
  obtain ⟨q,hq,hb,a,ha⟩ := quadratic_inverse_nat hd0 hsize hL hsum
  refine ⟨q,hq,?_,a,ha.trans ?_⟩
  · have h : (q:ℝ) ≤ 4*D := by exact_mod_cast hb
    linarith
  · nlinarith only [pow_le_pow_left₀ (by positivity) hd' 4]


/-- A version for arbitrary translated intervals and real ambient length. -/
theorem quadratic_interval {T V : ℝ} {L : ℕ} (hv : 1 ≤ V) (ht : 800*V^4 ≤ T) (hL : (L:ℝ) ≤ T)
    {x y c A : ℝ}
    (hl : T/V ≤ ‖∑ i ∈ range L, phase (x*(A+i)^2+y*(A+i)+c)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 20*V^2 ∧
      ∃ a : ℤ, |(q:ℝ)*x-a| * T^2 ≤ 160000*V^8 := by
  have hp : 0 < V := by linarith
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hhalf : T ≤ 2*(⌊T⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one T,one_le_pow₀ hv (n:=4)]
  have ht' : 400*V^4 ≤ (⌊T⌋₊:ℝ) := by linarith
  have hq (i : ℕ) : phase (x*(A+i)^2+y*(A+i)+c) =
      quad x (2*x*A+y) (x*A^2+y*A+c) i := by
    unfold quad
    congr 1
    ring
  simp_rw [hq] at hl
  have hh := (div_le_div_of_nonneg_right (Nat.floor_le ht0.le) hp.le).trans hl
  obtain ⟨q,hq,hb,a,ha⟩ := quadratic_inverse hv ht' (Nat.le_floor hL) hh
  refine ⟨q,hq,hb,a,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hhalf 2) (abs_nonneg _)).trans
  linarith only [ha]


theorem reduce_approx {q : ℕ} (hq : 0 < q) (a : ℤ) (x : ℝ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ q ∧ ∃ b : ℤ, IsCoprime (m:ℤ) b ∧
      |(m:ℝ)*x-b| ≤ |(q:ℝ)*x-a| := by
  have hg : 0 < Int.gcd q a :=
    Nat.pos_of_dvd_of_pos (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..)) hq
  obtain ⟨d,m,b,hd,hcop,hme,hbe⟩ := Int.exists_gcd_one' hg
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hmp : 0 < m := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hd'.le
    omega
  have hm : (m.toNat:ℤ) = m := Int.toNat_of_nonneg hmp.le
  refine ⟨m.toNat,by omega,?_,b,by rw [hm]; exact Int.isCoprime_iff_gcd_eq_one.mpr hcop,?_⟩
  · have hx : m ≤ m*(d:ℤ) := le_mul_of_one_le_right hmp.le (by omega)
    omega
  · have hq' : (q:ℝ) = (m.toNat:ℝ)*d := by
      exact_mod_cast (show (q:ℤ) = (m.toNat:ℤ)*(d:ℤ) by rw [hm,hme])
    have ha : (a:ℝ) = (b:ℝ)*d := by exact_mod_cast hbe
    rw [hq',ha,show (m.toNat:ℝ)*d*x-b*d = ((m.toNat:ℝ)*x-b)*d by ring,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hd)

theorem harmonic_grid (L : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ h ∈ range L, if 0 < h ∧ q ∣ 2*h then ((((2*h)/q:ℕ):ℝ))⁻¹ else 0) ≤
    1 + Real.log ((2*L:ℕ):ℝ) := by
  let s := (range L).filter (fun h : ℕ => 0 < h ∧ q ∣ 2*h)
  let r := fun h : ℕ => 2*h/q
  have he (h : ℕ) (hh : h ∈ s) : r h * q = 2*h :=
    Nat.div_mul_cancel (mem_filter.mp hh).2.2
  have hi : Set.InjOn r ↑s := by
    intro i h1 j h2 hij
    have h := he i h1
    rw [hij,he j h2] at h
    omega
  have hm : s.image r ⊆ Icc 1 (2*L) := by
    intro m hm
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hp,hd⟩ := mem_filter.mp hh
    have hl' := mem_range.mp hl
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq,
      (Nat.div_le_self _ _).trans (by omega)⟩
  rw [← sum_filter,← sum_image hi (f:=fun j : ℕ => (j:ℝ)⁻¹)]
  have h := harmonic_le_one_add_log (2*L)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans h

theorem refine_lag {q h : ℕ} (hq : 0 < q) (hh : 0 < h) {a b : ℤ}
    (hcop : IsCoprime (q:ℤ) a) {x C : ℝ} (hc : 0 ≤ C)
    (he : (2*h:ℝ)*|(q:ℝ)*x-a| ≤ 1/2)
    (hl : C*(4*|(h:ℝ)*(2*x)-b|) ≤ 2) :
    C*|(q:ℝ)*x-a| ≤ (q:ℝ)*|(q:ℝ)*x-a| +
      if 0 < h ∧ q ∣ 2*h then (((2*h/q:ℕ):ℝ))⁻¹ else 0 := by
  let E := (q:ℝ)*x-a
  let F := (h:ℝ)*(2*x)-b
  let d := (2:ℤ)*h*a-q*b
  have hid : (q:ℝ)*F-2*h*E = (d:ℝ) := by
    unfold F E d
    push_cast
    ring
  change C*(4*|F|) ≤ 2 at hl
  change 2*(h:ℝ)*|E| ≤ 1/2 at he
  change C*|E| ≤ (q:ℝ)*|E| + _
  by_cases hd : d = 0
  · have hmul : ((2*h:ℕ):ℤ)*a = (q:ℤ)*b := by
      push_cast
      exact sub_eq_zero.mp hd
    have hdv : q ∣ 2*h := Int.natCast_dvd_natCast.mp
      (hcop.dvd_of_dvd_mul_right ⟨b,hmul⟩)
    let r := 2*h/q
    have hpp : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hq
    have hr : (q:ℝ)*r = 2*h := by exact_mod_cast Nat.mul_div_cancel' hdv
    have hf : F = r*E := by
      apply mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0)
      rw [← mul_assoc,hr]
      rw [hd,Int.cast_zero] at hid
      exact sub_eq_zero.mp hid
    rw [ite_eq_left (And.intro hh hdv)]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [hf,abs_mul,Nat.abs_cast] at hl
    change C * |E| ≤ (r:ℝ)⁻¹
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [hl]
  · have hdpos : 0 < |d| := abs_pos.mpr hd
    have h1 : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast (show 1 ≤ |d| by omega)
    rw [← hid] at h1
    have h2 := h1.trans (abs_sub _ _)
    rw [abs_mul,abs_mul, Nat.abs_cast,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*h)] at h2
    have h3 : (1:ℝ)/2 ≤ (q:ℝ)*|F| := by linarith
    have h4 : C ≤ q := by nlinarith only [hl,mul_le_mul_of_nonneg_left h3 hc]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
    split <;> positivity

theorem refined_lag_sum {q L : ℕ} (hq : 0 < q) {a : ℤ}
    (hcop : IsCoprime (q:ℤ) a) {x : ℝ} (he : 2*(L:ℝ)*|(q:ℝ)*x-a| ≤ 1/2)
    (y c : ℝ) :
    ‖∑ i ∈ range L, quad x y c i‖^2 * |(q:ℝ)*x-a| ≤
      2*((L:ℝ)*((q:ℝ)+1)*|(q:ℝ)*x-a| + (1 + Real.log ((2*L:ℕ):ℝ))) := by
  let E := |(q:ℝ)*x-a|
  let C := fun h => ‖corr (quad x y c) L h‖
  have hE : 0 ≤ E := by unfold E; positivity
  have hu (i : ℕ) : ‖quad x y c i‖ = 1 := phase_norm _
  have hlag (h : ℕ) (hh : h ∈ range L) :
      C h*E ≤ ((q:ℝ)*E + (if h = 0 then (L:ℝ)*E else 0)) +
        if 0 < h ∧ q ∣ 2*h then (((2*h/q:ℕ):ℝ))⁻¹ else 0 := by
    by_cases hp : h = 0
    · subst h
      simp only [ite_true,lt_self_iff_false,false_and,ite_false,add_zero]
      exact (mul_le_mul_of_nonneg_right (corr_bound hu L 0) hE).trans
        (le_add_of_nonneg_left (by positivity))
    · have hh' : (h:ℝ) ≤ L := by exact_mod_cast (mem_range.mp hh).le
      have he' : (2*h:ℝ)*E ≤ 1/2 :=
        (mul_le_mul_of_nonneg_right (by linarith : 2*(h:ℝ) ≤ 2*L) hE).trans he
      rw [ite_eq_right hp,add_zero]
      exact refine_lag hq (Nat.pos_of_ne_zero hp) hcop (norm_nonneg _)
        he' (quad_corr_small x y c L h)
  have h0 : (∑ h ∈ range L, if h = 0 then (L:ℝ)*E else 0) ≤ (L:ℝ)*E := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  have hh := sum_le_sum hlag
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at hh
  apply (mul_le_mul_of_nonneg_right (triangle_bound hu L) hE).trans
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine hh.trans (add_le_add ?_ (harmonic_grid L hq))
  change (L:ℝ)*((q:ℝ)*E) + _ ≤ (L:ℝ)*((q:ℝ)+1)*E
  linarith


theorem refine_arith {T V S E L m A : ℝ}
    (hv : 1 ≤ V) (ht : 800*V^4 ≤ T) (hs : T/V ≤ S)
    (hl : 0 ≤ L) (hlt : L ≤ T) (hm : m ≤ 20*V^2) (he : 0 ≤ E) (ha : A ≤ V)
    (h : S^2*E ≤ 2*(L*(m+1)*E + A)) : E*T^2 ≤ 4*V^3 := by
  have hv0 : 0 < V := by linarith
  have ht0 : 0 ≤ T := by linarith [pow_nonneg hv0.le 4]
  have hh : 4*V^2*(m+1) ≤ T := by
    have h1 : m+1 ≤ 21*V^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg V)
    nlinarith only [h2,ht,pow_nonneg hv0.le 4]
  have hx : 4*V^2*(m+1)*L ≤ T^2 := by
    rw [sq T]
    exact mul_le_mul hh hlt hl ht0
  have hs' := (div_le_iff₀ hv0).mp hs
  have hs2 := pow_le_pow_left₀ ht0 hs' 2
  linarith only [mul_le_mul_of_nonneg_right hs2 he,
    mul_le_mul_of_nonneg_right h (sq_nonneg V),
    mul_le_mul_of_nonneg_right hx he,mul_le_mul_of_nonneg_left ha (sq_nonneg V)]

/-- The one-variable inverse estimate in B5, with an explicit absolute constant.
The two size conditions on V hold eventually at each of the manuscript's uses. -/
theorem B5 {T V : ℝ} {L : ℕ} (hv : 1000 ≤ V) (ht : V^10 ≤ T)
    (hlog : 1 + Real.log (2*T) ≤ V) (hL : (L:ℝ) ≤ T) {x y c A : ℝ}
    (hl : T/V ≤ ‖∑ i ∈ range L, phase (x*(A+i)^2+y*(A+i)+c)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2*V^3 ∧ |(q:ℝ)*x-round ((q:ℝ)*x)| ≤ 4*V^3/T^2 := by
  have hv1 : 1 ≤ V := by linarith
  have hv0 : 0 < V := by linarith
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hL0 : 0 < L := by
    by_contra! hn
    have he : L = 0 := by omega
    rw [he] at hl
    simp only [range_zero, sum_empty,norm_zero] at hl
    exact (div_pos ht0 hv0).not_ge hl
  have hsize : 640000*V^8 ≤ T := by
    calc
      _ ≤ V^2*V^8 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = V^10 := by ring
      _ ≤ _ := ht
  have ht' : 800*V^4 ≤ T := by
    linarith [pow_le_pow_right₀ hv1 (show 4 ≤ (8:ℕ) by decide), pow_nonneg hv0.le 4]
  obtain ⟨q,hq,hb,a,ha⟩ := quadratic_interval hv1 ht' hL hl
  obtain ⟨m,hm,hmq,b,hcop,hb'⟩ := reduce_approx hq a x
  have hm' : (m:ℝ) ≤ 20*V^2 := (Nat.cast_le.mpr hmq).trans hb
  have he : 2*(L:ℝ)*|(m:ℝ)*x-b| ≤ 1/2 := by
    have h1 := (mul_le_mul_of_nonneg_right hb' (sq_nonneg T)).trans ha
    have h2 : 2*T*|(m:ℝ)*x-b| ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ ht0
      linarith only [h1,hsize]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*(L:ℝ) ≤ 2*T) (abs_nonneg _)).trans h2
  have hq' (i : ℕ) : phase (x*(A+i)^2+y*(A+i)+c) =
      quad x (2*x*A+y) (x*A^2+y*A+c) i := by
    unfold quad
    congr 1
    ring
  simp_rw [hq'] at hl
  have htlog : 1 + Real.log ((2*L:ℕ):ℝ) ≤ V := by
    have hlin : ((2*L:ℕ):ℝ) ≤ 2*T := by push_cast; linarith
    linarith [Real.log_le_log (by positivity) hlin]
  refine ⟨m,hm,hm'.trans ?_, (round_le _ b).trans ((le_div_iff₀ (by positivity)).mpr ?_)⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg V), sq_nonneg V]
  · exact refine_arith hv1 ht' hl (by positivity) hL hm' (abs_nonneg _) htlog
      (refined_lag_sum hm hcop he _ _)


theorem B5_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, ((n:ℝ)^ε)^10 ≤ T → T ≤ 10*n →
    ∀ L : ℕ, (L:ℝ) ≤ T → ∀ x y c A : ℝ,
      T/((n:ℝ)^ε) ≤ ‖∑ i ∈ range L, phase (x*(A+i)^2+y*(A+i)+c)‖ →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2*((n:ℝ)^ε)^3 ∧
        |(q:ℝ)*x-round ((q:ℝ)*x)| ≤ 4*((n:ℝ)^ε)^3/T^2 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop 1000),eventually_ge_atTop 1,
    absorb (1 + (20:ℝ)^(ε/2)/(ε/2)) (show ε/2 < ε by linarith)] with n hv hn h
  intro T hT hT' L hL x y c A hl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine B5 hv hT ?_ hL hl
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  calc
    _ ≤ (n:ℝ)^(ε/2) + Real.log (20*n) := add_le_add (Real.one_le_rpow hn' hhalf.le) (Real.log_le_log (by positivity) (by linarith))
    _ ≤ (n:ℝ)^(ε/2) + (20*(n:ℝ))^(ε/2)/(ε/2) := add_le_add le_rfl (Real.log_le_rpow_div (by positivity) hhalf)
    _ = (1 + (20:ℝ)^(ε/2)/(ε/2)) * (n:ℝ)^(ε/2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := h


/- Interpolation from a close triple and a widely separated triple. -/
theorem sorted_three {s : Finset ℤ} (h : 2 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k := by
  have hs : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' hs
  let k := s.max' hs
  have hsub : ¬ s ⊆ {i,k} := fun h' => h.not_ge ((card_le_card h').trans card_le_two)
  obtain ⟨j,hj,hjk⟩ := not_subset.mp hsub
  simp only [mem_insert,mem_singleton,not_or] at hjk
  exact ⟨i,min'_mem _ _,j,hj,k,max'_mem _ _,
    lt_of_le_of_ne (min'_le _ _ hj) (Ne.symm hjk.1),lt_of_le_of_ne (le_max' _ _ hj) hjk.2⟩

theorem mem_side_floor {x : ℤ} {B : ℝ} (hx : |(x:ℝ)| ≤ B) : x ∈ side ⌊B⌋₊ := by
  have h : (x.natAbs:ℝ) ≤ B := by simpa using hx
  have hh := Nat.le_floor h
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem near_three {K U : ℝ} (hu : 1 ≤ U) (hk : 1000*U ≤ K)
    {s : Finset ℤ} (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 2*K) (hn : K ≤ 10*U*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k ∧ (k:ℝ)-i ≤ 200*U := by
  let w := ⌊200*U⌋₊
  let a := s ×ˢ range w
  let t := side ⌊3*K⌋₊
  let f := fun z : ℤ × ℕ => z.1+(z.2:ℤ)
  have hw : (w:ℝ) ≤ 200*U := Nat.floor_le (by linarith)
  have hm (z : ℤ × ℕ) (hz : z ∈ a) : f z ∈ t := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    apply mem_side_floor
    have hy' : (z.2:ℝ) ≤ w := by exact_mod_cast (mem_range.mp hy).le
    unfold f
    push_cast
    apply (abs_add_le _ _).trans
    rw [Nat.abs_cast]
    linarith [hs _ hx]
  have hc : t.card * 2 < a.card := by
    have ht : (t.card:ℝ) ≤ 6*K+1 := by
      rw [show t = side ⌊3*K⌋₊ from rfl,side_card]
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ 3*K)]
    have hw' : 190*U ≤ (w:ℝ) := by unfold w; linarith [Nat.lt_floor_add_one (200*U)]
    have he : (t.card:ℝ)*2 < (s.card:ℝ)*w := by
      linarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)]
    rw [show a = s ×ˢ range w from rfl,card_product,card_range]
    exact_mod_cast he
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hc
  let u := a.filter fun z => f z = b
  have aux (z : ℤ × ℕ) (hz : z ∈ u) :
      z.1 ∈ s ∧ b-(w:ℤ) ≤ z.1 ∧ z.1 ≤ b := by
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp ha
    have hy' := mem_range.mp hy
    unfold f at he
    exact ⟨hx,by omega,by omega⟩
  have hi : Set.InjOn (Prod.fst : ℤ × ℕ → ℤ) (u : Set (ℤ × ℕ)) := by
    intro a ha c hc he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hc).2
    unfold f at h1 h2
    exact Prod.ext he (by omega)
  have hh : 2 < (u.image Prod.fst).card := by rw [card_image_iff.mpr hi]; exact hb
  obtain ⟨i,hi,j,hj,k,hk',hij,hjk⟩ := sorted_three hh
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hk'
  refine ⟨_,(aux p hp).1,_,(aux q hq).1,_,(aux r hr).1,hij,hjk,?_⟩
  have hl := (aux p hp).2.1
  have ht := (aux r hr).2.2
  exact le_trans (by exact_mod_cast (show r.1-p.1 ≤ (w:ℤ) by omega) :
    (r.1:ℝ)-p.1 ≤ w) hw

theorem far_three {K U : ℝ} (hu : 1 ≤ U) (hk : 1000*U ≤ K)
    {s : Finset ℤ} (hn : K ≤ 10*U*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k ∧
      K ≤ 50*U*((j:ℝ)-i) ∧ K ≤ 50*U*((k:ℝ)-j) := by
  let w := ⌊K/(40*U)⌋₊
  have hu0 : 0 < U := by linarith
  have hK : 0 < K := by linarith
  have hw : 40*U*w ≤ K := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hw' : K ≤ 50*U*w := by
    have h := (div_lt_iff₀ (by positivity : 0 < 40*U)).mp (Nat.lt_floor_add_one (K/(40*U)))
    unfold w
    linarith
  have hp : 0 < (w:ℤ) := by
    have h : 0 < (w:ℝ) := pos_of_mul_pos_right (hK.trans_le hw') (by positivity)
    exact_mod_cast h
  let t := Ico (0:ℤ) (w:ℤ)
  have hm (i : ℤ) (_ : i ∈ s) : i % (w:ℤ) ∈ t :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have hc : t.card*2 < s.card := by
    have h : (w:ℝ)*2 < (s.card:ℝ) := by
      apply lt_of_mul_lt_mul_left _ hu0.le
      linarith
    simp only [t,Int.card_Ico,sub_zero,Int.toNat_natCast]
    exact_mod_cast h
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hc
  obtain ⟨i,hi,j,hj,k,hk',hij,hjk⟩ := sorted_three hb
  have aux (x y : ℤ) (hxy : x < y) (hx : x % (w:ℤ) = b) (hy : y % (w:ℤ) = b) :
      K ≤ 50*U*((y:ℝ)-x) := by
    have hd : (w:ℤ) ∣ y-x := Int.modEq_iff_dvd.mp (hx.trans hy.symm)
    have hl : (w:ℤ) ≤ y-x := Int.le_of_dvd (by omega) hd
    exact hw'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity))
  exact ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,k,(mem_filter.mp hk').1,hij,hjk,
    aux i j hij (mem_filter.mp hi).2 (mem_filter.mp hj).2,
    aux j k hjk (mem_filter.mp hj).2 (mem_filter.mp hk').2⟩


def NearZ (x e : ℝ) := ∃ a : ℤ, |x-a| ≤ e

def Accurate (x M E : ℝ) := ∃ d : ℤ, 0 < d ∧ (d:ℝ) ≤ M ∧ NearZ (d*x) E

theorem approx_triple {x y c η : ℝ} (hη : 0 ≤ η) {s : Finset ℤ}
    (h : ∀ t ∈ s, NearZ (x*t^2+y*t+c) η) {i j k : ℤ}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hij : i < j) (hjk : j < k) :
    ∃ d : ℤ, 0 < d ∧ (d:ℝ) = ((j:ℝ)-i)*(k-j:ℝ)*(k-i:ℝ) ∧
      NearZ (d*x) (3*((k:ℝ)-i)*η) := by
  obtain ⟨a,ha⟩ := h i hi
  obtain ⟨b,hb⟩ := h j hj
  obtain ⟨e,he⟩ := h k hk
  have hab : (0:ℝ) < (j:ℝ)-i := by exact_mod_cast sub_pos.mpr hij
  have hbe : (0:ℝ) < (k:ℝ)-j := by exact_mod_cast sub_pos.mpr hjk
  have hae : (0:ℝ) < (k:ℝ)-i := by linarith
  let d := (j-i)*(k-j)*(k-i)
  have hd : (d:ℝ) = ((j:ℝ)-i)*(k-j:ℝ)*(k-i:ℝ) := by unfold d; push_cast; rfl
  have hd' : 0 < (d:ℝ) := by rw [hd]; positivity
  refine ⟨d,by exact_mod_cast hd',hd,(k-j)*a-(k-i)*b+(j-i)*e,?_⟩
  rw [hd]
  push_cast
  trans |((k:ℝ)-j)*(x*i^2+y*i+c-a) - ((k:ℝ)-i)*(x*j^2+y*j+c-b)
      + ((j:ℝ)-i)*(x*k^2+y*k+c-e)|
  · exact le_of_eq (by congr 1; ring)
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hab,abs_of_pos hbe,abs_of_pos hae]
  have h1 := mul_le_mul_of_nonneg_left ha hbe.le
  have h2 := mul_le_mul_of_nonneg_left hb hae.le
  have h3 := mul_le_mul_of_nonneg_left he hab.le
  linarith only [h1,h2,h3,mul_nonneg hae.le hη]

theorem rational_agreement {d e : ℤ} {x u v : ℝ} (hd : 0 < (d:ℝ)) (he : 0 < (e:ℝ))
    (h : NearZ (d*x) u) (g : NearZ (e*x) v)
    (hsmall : (e:ℝ)*u + d*v < 1) :
    ∃ a : ℤ, (e:ℝ)*|d*x-a| ≤ (d:ℝ)*v := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have h1 : |((d*b-e*a:ℤ):ℝ)| < 1 := by
    rw [show ((d*b-e*a:ℤ):ℝ) = (e:ℝ)*(d*x-a) - (d:ℝ)*(e*x-b) by push_cast; ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos hd]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ha he.le)
      (mul_le_mul_of_nonneg_left hb hd.le)) hsmall
  have h2 : |d*b-e*a| < (1:ℤ) := by exact_mod_cast h1
  have hh := abs_lt.mp h2
  have h3 : (d:ℝ)*b = (e:ℝ)*a := by exact_mod_cast (show d*b = e*a by omega)
  refine ⟨a,?_⟩
  calc
    _ = |(e:ℝ)*(d*x-a)| := by rw [abs_mul,abs_of_pos he]
    _ = |(d:ℝ)*(e*x-b)| := by rw [mul_sub,mul_sub,← h3,mul_left_comm (e:ℝ)]
    _ ≤ _ := by rw [abs_mul,abs_of_pos hd]; exact mul_le_mul_of_nonneg_left hb hd.le


theorem triple_upper {d A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : d = A*B*(A+B)) : d ≤ (A+B)^3 := by
  rw [he, pow_succ (A+B) 2]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A-B)]) (by positivity)

theorem interpolation_arith {K U η d e u v : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^8*η ≤ 1)
    (hd : d ≤ U^4) (he : e ≤ (4*K)^3)
    (hlo : K^3 ≤ (50*U)^3*e) (hu' : 0 ≤ u) (hu'' : u ≤ 12*K*η)
    (hv : 0 ≤ v) (hv' : v ≤ 12*K*η) :
    e*u + d*v < 1 ∧ (∀ W : ℝ, 0 ≤ W → e*W ≤ d*v → W ≤ U^8*η/K^2) := by
  have hu0 : 0 < U := by linarith
  have hK : 1 < K := by linarith
  have hk0 : 0 < K := by linarith
  have hd' : d ≤ K^4 := hd.trans (pow_le_pow_left₀ hu0.le (by linarith) 4)
  constructor
  · have h1 := mul_le_mul he hu'' hu' (by positivity)
    have h2 := mul_le_mul hd' hv' hv (by positivity)
    have h3 : 1000*K^5 ≤ K^8 := by
      rw [show (8:ℕ) = 3+5 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by
        linarith [pow_le_pow_right₀ hK.le (show 1 ≤ (3:ℕ) by decide)]) (by positivity)
    have h4 := pow_le_pow_right₀ hK.le (show 4 ≤ (5:ℕ) by decide)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 hη,mul_le_mul_of_nonneg_right h4 hη,hη']
  · intro W hw hh
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hk0
    have h1 := mul_le_mul_of_nonneg_right hlo hw
    have h2 := mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul hd hv' hv (by positivity))) (show 0 ≤ (50*U)^3 by positivity)
    have h3 := mul_le_mul_of_nonneg_right (by linarith : (1500000:ℝ) ≤ U)
      (by positivity : 0 ≤ U^7*η*K)
    linarith only [h1,h2,h3]

set_option maxHeartbeats 800000 in
theorem interpolate {K U η x y c : ℝ} (hu : 100000000 ≤ U) (hk : 1000*U ≤ K)
    (hη : 0 ≤ η) (hη' : K^8*η ≤ 1)
    {s : Finset ℤ} (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 2*K) (hn : K ≤ 10*U*s.card)
    (h : ∀ t ∈ s, NearZ (x*t^2+y*t+c) η) : Accurate x (U^4) (U^8*η/K^2) := by
  have hu1 : 1 ≤ U := by linarith
  have hu0 : 0 < U := by linarith
  have hK : 0 < K := by linarith
  obtain ⟨i,hi,j,hj,k,hk',hij,hjk,hsmall⟩ := near_three hu1 hk hs hn
  obtain ⟨a,ha,b,hb,r,hr,hab,hbr,h1,h2⟩ := far_three hu1 hk hn
  obtain ⟨d,hd,hde,hdv⟩ := approx_triple hη h hi hj hk' hij hjk
  obtain ⟨e,he,hee,hev⟩ := approx_triple hη h ha hb hr hab hbr
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  have hjk' : (j:ℝ) < k := by exact_mod_cast hjk
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hbr' : (b:ℝ) < r := by exact_mod_cast hbr
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hdu : (d:ℝ) ≤ U^4 := by
    calc
      _ ≤ ((j:ℝ)-i+(k-j:ℝ))^3 := triple_upper (by linarith) (by linarith)
          (by rw [hde]; ring)
      _ ≤ (200*U)^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by
        have aux : (8000000:ℝ) ≤ U := by linarith
        linarith only [mul_le_mul_of_nonneg_right aux (by positivity : 0 ≤ U^3)]
  have hspan : (r:ℝ)-a ≤ 4*K := by
    linarith [(abs_le.mp (hs _ hr)).2,(abs_le.mp (hs _ ha)).1]
  have heu : (e:ℝ) ≤ (4*K)^3 := by
    calc
      _ ≤ ((b:ℝ)-a+(r-b:ℝ))^3 := triple_upper (by linarith) (by linarith)
          (by rw [hee]; ring)
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hel : K^3 ≤ (50*U)^3*(e:ℝ) := by
    have h3 : K ≤ 50*U*((r:ℝ)-a) := by nlinarith
    have hm := mul_le_mul (mul_le_mul h1 h2 hK.le (hK.le.trans h1)) h3 hK.le
      (mul_nonneg (hK.le.trans h1) (hK.le.trans h2))
    rw [hee]
    linarith only [hm]
  have hu' : 0 ≤ 3*((k:ℝ)-i)*η := mul_nonneg (by linarith) hη
  have hv' : 0 ≤ 3*((r:ℝ)-a)*η := mul_nonneg (by linarith) hη
  obtain ⟨hg,hw⟩ := interpolation_arith hu hk hη hη' hdu heu hel hu'
    (mul_le_mul_of_nonneg_right (by linarith) hη) hv' (mul_le_mul_of_nonneg_right
      (by linarith) hη)
  obtain ⟨m,hm⟩ := rational_agreement hd' he' hdv hev hg
  exact ⟨d,hd,hdu,m,hw _ (abs_nonneg _) hm⟩


def DenseBox (s : Finset Pair) (K U : ℝ) : Prop :=
  K^2 ≤ U*s.card ∧ ∀ z ∈ s, |(z.1:ℝ)| ≤ 2*K ∧ |(z.2:ℝ)| ≤ 2*K

theorem dense_line {s : Finset Pair} {K U : ℝ}
    (hu : 1 ≤ U) (hk : 1000*U ≤ K) (hs : DenseBox s K U)
    (t l : Pair → ℤ) (ht : ∀ z ∈ s, |(t z:ℝ)| ≤ 2*K) (hl : ∀ z ∈ s, |(l z:ℝ)| ≤ 4*K)
    (hinj : ∀ a b : Pair, t a = t b → l a = l b → a = b) :
    ∃ b : ℤ, ∃ r : Finset ℤ, (∀ i ∈ r, |(i:ℝ)| ≤ 2*K) ∧ K ≤ 10*U*r.card ∧
      ∀ i ∈ r, ∃ z ∈ s, t z = i ∧ l z = b := by
  let w := side ⌊4*K⌋₊
  have hK : 1 ≤ K := by linarith
  have hmap : Set.MapsTo l ↑s ↑w := fun z hz => mem_side_floor (hl z hz)
  have hc : (w.card:ℝ) ≤ 9*K := by
    unfold w
    rw [side_card]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 4*K)]
  let v := fun b : ℤ => s.filter (fun z => l z = b)
  have hex : ∃ b ∈ w, K ≤ 10*U*(v b).card := by
    by_contra! h
    have hh := sum_le_sum (s:=w) (fun b hb => (h b hb).le)
    unfold v at hh
    rw [← mul_sum,← Nat.cast_sum,← card_eq_sum_card_fiberwise hmap,sum_const,nsmul_eq_mul] at hh
    have hp : 0 < K := by linarith
    linarith only [hs.1,hh,mul_le_mul_of_nonneg_right hc hp.le,sq_pos_of_pos hp]
  obtain ⟨b,_,hb⟩ := hex
  have hin : Set.InjOn t ↑(v b) := by
    intro z hz y hy he
    exact hinj z y he ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)
  refine ⟨b,(v b).image t,?_,by rw [card_image_iff.mpr hin]; exact hb,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ht z (mem_filter.mp hz).1
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ⟨z,(mem_filter.mp hz).1,rfl,(mem_filter.mp hz).2⟩

theorem Accurate.mono {x M E M' E' : ℝ} (h : Accurate x M E)
    (hm : M ≤ M') (he : E ≤ E') : Accurate x M' E' := by
  obtain ⟨d,hd,hb,a,ha⟩ := h
  exact ⟨d,hd,hb.trans hm,a,ha.trans he⟩

theorem Accurate.sub {x y M N E F : ℝ} (hx : Accurate x M E) (hy : Accurate y N F) :
    Accurate (x-y) (M*N) (N*E+M*F) := by
  obtain ⟨d,hd,hb,a,ha⟩ := hx
  obtain ⟨e,he,hc,b,hg⟩ := hy
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  refine ⟨d*e,mul_pos hd he,?_,e*a-d*b,?_⟩
  · rw [Int.cast_mul]
    exact mul_le_mul hb hc he'.le (hd'.le.trans hb)
  · rw [show ((d*e:ℤ):ℝ)*(x-y)-((e*a-d*b:ℤ):ℝ) =
        (e:ℝ)*(d*x-a)-(d:ℝ)*(e*y-b) by push_cast; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos he',abs_of_pos hd']
    exact add_le_add (mul_le_mul hc ha (abs_nonneg _) (he'.le.trans hc))
      (mul_le_mul hb hg (abs_nonneg _) (hd'.le.trans hb))

theorem three_directions {s : Finset Pair} {K U η a b c : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^8*η ≤ 1)
    (hs : DenseBox s K U)
    (h : ∀ z ∈ s, NearZ (a*z.1^2+b*z.1*z.2+c*z.2^2) η) :
    Accurate a (U^4) (U^8*η/K^2) ∧ Accurate c (U^4) (U^8*η/K^2) ∧
    Accurate (a+b+c) (U^4) (U^8*η/K^2) := by
  have hu' : 1 ≤ U := by linarith
  have hx (z : Pair) (hz : z ∈ s) := (hs.2 z hz).1
  have hy (z : Pair) (hz : z ∈ s) := (hs.2 z hz).2
  constructor
  · obtain ⟨d,r,hr,hc,he⟩ := dense_line hu' hk hs Prod.fst Prod.snd hx
      (fun z hz => by linarith [hy z hz]) (fun _ _ => Prod.ext)
    apply interpolate hu hk hη hη' hr hc (y := b*d) (c := c*d^2)
    intro t ht
    obtain ⟨z,hz,ht',hd'⟩ := he t ht
    rw [← ht',← hd']
    convert h z hz using 1
    ring
  constructor
  · obtain ⟨d,r,hr,hc,he⟩ := dense_line hu' hk hs Prod.snd Prod.fst hy
      (fun z hz => by linarith [hx z hz]) (fun _ _ h1 h2 => Prod.ext h2 h1)
    apply interpolate hu hk hη hη' hr hc (y := b*d) (c := a*d^2)
    intro t ht
    obtain ⟨z,hz,ht',hd'⟩ := he t ht
    rw [← ht',← hd']
    convert h z hz using 1
    ring
  · have hline (z : Pair) (hz : z ∈ s) : |((z.2-z.1:ℤ):ℝ)| ≤ 4*K := by
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [hx z hz,hy z hz])
    obtain ⟨d,r,hr,hc,he⟩ := dense_line hu' hk hs Prod.fst (fun z => z.2-z.1) hx
      hline (fun _ _ h1 h2 => Prod.ext h1 (by omega))
    apply interpolate hu hk hη hη' hr hc (y := (b+2*c)*d) (c := c*d^2)
    intro t ht
    obtain ⟨z,hz,ht',hd'⟩ := he t ht
    rw [← ht',← hd',Int.cast_sub]
    convert h z hz using 1
    ring

theorem B6_quadratic {s : Finset Pair} {K U η a b c : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^10*η ≤ 1)
    (hs : DenseBox s K U)
    (h : ∀ z ∈ s, NearZ (a*z.1^2+b*z.1*z.2+c*z.2^2) η) :
    Accurate a (U^40) (U^40*η/K^2) ∧ Accurate b (U^40) (U^40*η/K^2) ∧
    Accurate c (U^40) (U^40*η/K^2) := by
  have h1 : 1 ≤ K := by linarith
  have h2 : 1 ≤ U := by linarith
  have hη8 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (by decide : 8 ≤ (10:ℕ))) hη).trans hη'
  obtain ⟨ha,hc,hd⟩ := three_directions hu hk hη hη8 hs h
  have hb := (hd.sub ha).sub hc
  rw [show a+b+c-a-c = b by ring] at hb
  have hm := pow_le_pow_right₀ h2 (by decide : 4 ≤ (40:ℕ))
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h2 (by decide : 8 ≤ (40:ℕ))) hη) (sq_nonneg K)
  refine ⟨ha.mono hm he,hb.mono ?_ ?_,hc.mono hm he⟩
  · rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ h2 (by decide)
  · have hpow : 3*U^16 ≤ U^40 := by
      have hU : 0 < U := by linarith
      calc
        _ ≤ U*U^16 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = U^17 := by ring
        _ ≤ _ := pow_le_pow_right₀ h2 (by decide)
    calc
      _ = 3*U^16*η/K^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hη) (sq_nonneg K)


theorem B6_linear {s : Finset Pair} {K U η a b : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^10*η ≤ 1)
    (hs : DenseBox s K U) (h : ∀ z ∈ s, NearZ (a*z.1+b*z.2) η) :
    Accurate a (U^40) (U^40*η/K) ∧ Accurate b (U^40) (U^40*η/K) := by
  have h1 : 2 ≤ K := by linarith
  have h2 : 1 ≤ U := by linarith
  have hk0 : 0 < K := by linarith
  have hu0 : 0 < U := by linarith
  have he : K^8*(2*K*η) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K^9*η)
    linarith only [hm,hη']
  have aux (z : Pair) (hz : z ∈ s) (t : ℤ) (ht : |(t:ℝ)| ≤ 2*K) :
      NearZ ((t:ℝ)*(a*z.1+b*z.2)) (2*K*η) := by
    obtain ⟨j,hj⟩ := h _ hz
    refine ⟨t*j,?_⟩
    rw [Int.cast_mul,← mul_sub,abs_mul]
    exact mul_le_mul ht hj (abs_nonneg _) (by positivity)
  have hx (z : Pair) (hz : z ∈ s) :
      NearZ (a*z.1^2+b*z.1*z.2+(0:ℝ)*z.2^2) (2*K*η) := by
    convert aux z hz z.1 (hs.2 z hz).1 using 1
    ring
  have hy (z : Pair) (hz : z ∈ s) :
      NearZ ((0:ℝ)*z.1^2+a*z.1*z.2+b*z.2^2) (2*K*η) := by
    convert aux z hz z.2 (hs.2 z hz).2 using 1
    ring
  have hx' := (three_directions hu hk (by positivity) he hs hx).1
  have hy' := (three_directions hu hk (by positivity) he hs hy).2.1
  have hm := pow_le_pow_right₀ h2 (by decide : 4 ≤ (40:ℕ))
  have hE : U^8*(2*K*η)/K^2 ≤ U^40*η/K := by
    have hp : 2*U^8 ≤ U^40 := by
      calc
        _ ≤ U*U^8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = U^9 := by ring
        _ ≤ _ := pow_le_pow_right₀ h2 (by decide)
    rw [show U^8*(2*K*η)/K^2 = 2*U^8*η/K by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hη) hk0.le
  exact ⟨hx'.mono hm hE,hy'.mono hm hE⟩


/- The linear terms on a line can be detected by shifting by the full common denominator. -/
theorem phase_lift {x : ℝ} {E : ℝ} (h : NearZ x E) : ‖phase x - 1‖ ≤ 8*E := by
  obtain ⟨a,ha⟩ := h
  have hp : phase x = Complex.exp (Complex.I*((2*Real.pi*(x-a):ℝ):ℂ)) := by
    calc
      _ = phase ((x-a)+a) := by rw [sub_add_cancel]
      _ = phase (x-a) := by
        rw [phase_add,show phase (a:ℝ) = 1 by
          unfold phase
          rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I],mul_one]
      _ = _ := by unfold phase; push_cast; congr 1; ring
  rw [hp]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact mul_le_mul (by linarith [Real.pi_le_four]) ha (abs_nonneg _) (by norm_num)

theorem phase_diff {x y E : ℝ} (he : NearZ (x-y) E) :
    ‖phase x-phase y‖ ≤ 8*E := by
  have hh : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,← phase_add,sub_add_cancel,one_mul]
  rw [hh,norm_mul,phase_norm,mul_one]
  exact phase_lift he

theorem shift_loss {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) (L q : ℕ) :
    ‖(∑ i ∈ range L, f (q+i)) - ∑ i ∈ range L, f i‖ ≤ 2*(q:ℝ) := by
  have he : (∑ i ∈ range L, f (q+i)) - ∑ i ∈ range L, f i =
      (∑ i ∈ range q, f (L+i)) - ∑ i ∈ range q, f i := by
    have hh : (∑ i ∈ range (q+L), f i) = ∑ i ∈ range (L+q), f i := by rw [add_comm q]
    rw [sum_range_add,sum_range_add] at hh
    linear_combination hh
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  simp [hf,two_mul]

theorem phase_shift (F : ℕ → ℝ) {L q : ℕ} {y E : ℝ}
    (h : ∀ i ∈ range L, NearZ (F (q+i) - (y+F i)) E) :
    ‖∑ i ∈ range L, phase (F i)‖ * (4*|y-round y|) ≤ 2*(q:ℝ)+L*(8*E) := by
  let f (i : ℕ) := phase (F i)
  let A := ∑ i ∈ range L, f i
  let B := ∑ i ∈ range L, f (q+i)
  have hh : ‖B-phase y*A‖ ≤ (L:ℝ)*(8*E) := by
    unfold B A
    rw [mul_sum,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ (8*E) ?_).trans (by rw [card_range,nsmul_eq_mul])
    intro i hi
    unfold f
    rw [← phase_add]
    exact phase_diff (h i hi)
  have ha : ‖B-A‖ ≤ 2*(q:ℝ) := shift_loss (f:=f) (fun _ => phase_norm _) L q
  apply (mul_le_mul_of_nonneg_left (phase_chord y) (norm_nonneg A)).trans
  rw [mul_comm,← norm_mul,sub_mul,one_mul]
  have he : phase y*A-A = (B-A)-(B-phase y*A) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add ha hh)


def linePhase (A : ℤ) (x y c : ℝ) (i : ℕ) := x*((A:ℝ)+i)^2+y*((A:ℝ)+i)+c

def LargeLine (H R x y : ℝ) : Prop :=
  ∃ (A : ℤ) (L : ℕ) (c : ℝ), (L:ℝ) ≤ 4*H ∧
    (∀ i ∈ range L, |(A:ℝ)+i| ≤ H) ∧
    4*H/(R^3) ≤ ‖∑ i ∈ range L, phase (linePhase A x y c i)‖

theorem line_shift_error {H x y z c E : ℝ} {A m : ℤ} {i q : ℕ}
    (hi : |(A:ℝ)+i| ≤ H) (hm : |(m:ℝ)| ≤ H) (hq : (q:ℝ) ≤ H)
    (hx : NearZ ((q:ℝ)*x) E) (hz : NearZ ((q:ℝ)*z) E) :
    NearZ (linePhase A x (y+m*z) c (q+i) - ((q:ℝ)*y + linePhase A x (y+m*z) c i))
      (4*H*E) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  let r : ℤ := 2*(A+i)+q
  have hr : |(r:ℝ)| ≤ 3*H := by
    unfold r
    push_cast
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Nat.abs_cast]
    linarith
  refine ⟨r*a+m*b,?_⟩
  trans |(r:ℝ)*((q:ℝ)*x-a) + (m:ℝ)*((q:ℝ)*z-b)|
  · exact le_of_eq (by unfold linePhase r; push_cast; congr 1; ring)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 3*H*E+H*E := add_le_add (mul_le_mul hr ha (abs_nonneg _) ((abs_nonneg _).trans hr))
      (mul_le_mul hm hb (abs_nonneg _) ((abs_nonneg _).trans hm))
    _ = _ := by ring

theorem line_linear {H R x y z : ℝ} {m : ℤ} {q : ℕ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hm : |(m:ℝ)| ≤ H) (hq : (q:ℝ) ≤ R^30)
    (hx : NearZ ((q:ℝ)*x) (R^32/H^2)) (hz : NearZ ((q:ℝ)*z) (R^32/H^2))
    (hl : LargeLine H R x (y+m*z)) : NearZ ((q:ℝ)*y) (R^70/H) := by
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  obtain ⟨A,L,c,hL,hs,hg⟩ := hl
  have he := phase_shift (linePhase A x (y+m*z) c) (L:=L) (q:=q) (y:=(q:ℝ)*y)
    (fun i hi => line_shift_error (hs i hi) hm (hq.trans hh) hx hz)
  refine ⟨round ((q:ℝ)*y),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*H/R^3*4 by positivity)
  rw [mul_assoc (4*H/R^3)]
  apply (mul_le_mul_of_nonneg_right hg (by positivity)).trans
  apply he.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hq zero_le_two)
    (mul_le_mul_of_nonneg_right hL (by positivity))).trans
  have h30 := pow_le_pow_right₀ hr1 (by decide : 30 ≤ (32:ℕ))
  have h67 : 10*R^32 ≤ R^67 := by
    calc
      _ ≤ R*R^32 := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = R^33 := by ring
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  rw [show 4*H*(8*(4*H*(R^32/H^2))) = 128*R^32 by field_simp; ring,
    show 4*H/R^3*4*(R^70/H) = 16*R^67 by field_simp; ring]
  linarith only [h30,h67,pow_nonneg hr0.le 32]


theorem NearZ.mono {x E E' : ℝ} (h : NearZ x E) (hle : E ≤ E') : NearZ x E' := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.trans hle⟩

theorem NearZ.scale {x E B : ℝ} (h : NearZ x E) {m : ℕ} (hm : (m:ℝ) ≤ B) :
    NearZ ((m:ℝ)*x) (B*E) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨m*a,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul hm ha (abs_nonneg _) ((Nat.cast_nonneg _).trans hm)

theorem NearZ.sub {x y E F : ℝ} (hx : NearZ x E) (hy : NearZ y F) :
    NearZ (x-y) (E+F) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,show x-y-((a:ℝ)-b) = (x-a)-(y-b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem line_quadratic {H R x y : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) (hl : LargeLine H R x y) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2*R^9 ∧ NearZ ((q:ℝ)*x) (R^9/H^2) := by
  obtain ⟨A,L,c,hL,_,hg⟩ := hl
  have hr0 : 0 < R := by linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hv : 1000 ≤ R^3 := by
    exact le_trans (by norm_num : (1000:ℝ) ≤ 10^3) (pow_le_pow_left₀ (by positivity) hr 3)
  have ht : (R^3)^10 ≤ 4*H := by rw [← pow_mul,show (3:ℕ)*10 = 30 by decide]; linarith
  rw [show 8*H = 2*(4*H) by ring] at hlog
  unfold linePhase at hg
  obtain ⟨q,hq,hb,he⟩ := B5 hv ht hlog hL hg
  rw [← pow_mul,show (3:ℕ)*3 = 9 by decide] at hb he
  refine ⟨q,hq,hb,_,he.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 ≤ R^9*H^2 by positivity]

def ThreeLines (H R a b c x y : ℝ) : Prop :=
  (∃ m : ℤ, |(m:ℝ)| ≤ H ∧ LargeLine H R a (x+m*b)) ∧
  (∃ m : ℤ, |(m:ℝ)| ≤ H ∧ LargeLine H R c (y+m*b)) ∧
  ∃ t : ℝ, LargeLine H R (a+b+c) t

def JointApprox (H R a b c x y : ℝ) (q : ℕ) : Prop :=
  NearZ ((q:ℝ)*a) (R^70/H^2) ∧ NearZ ((q:ℝ)*b) (R^70/H^2) ∧
  NearZ ((q:ℝ)*c) (R^70/H^2) ∧ NearZ ((q:ℝ)*x) (R^70/H) ∧ NearZ ((q:ℝ)*y) (R^70/H)

theorem joint_quadratic {H R a b c : ℝ} {p q r : ℕ} (hr : 10 ≤ R)
    (hp : (p:ℝ) ≤ 2*R^9) (hq : (q:ℝ) ≤ 2*R^9) (hw : (r:ℝ) ≤ 2*R^9)
    (ha : NearZ ((p:ℝ)*a) (R^9/H^2)) (hc : NearZ ((q:ℝ)*c) (R^9/H^2))
    (hb : NearZ ((r:ℝ)*(a+b+c)) (R^9/H^2)) :
    ((p*q*r:ℕ):ℝ) ≤ R^30 ∧ NearZ (((p*q*r:ℕ):ℝ)*a) (R^32/H^2) ∧
    NearZ (((p*q*r:ℕ):ℝ)*b) (R^32/H^2) ∧ NearZ (((p*q*r:ℕ):ℝ)*c) (R^32/H^2) := by
  have hr0 : 0 < R := by linarith
  have h3 : 1000 ≤ R^3 := le_trans (by norm_num : (1000:ℝ) ≤ 10^3)
    (pow_le_pow_left₀ (by positivity) hr 3)
  have hh {i j : ℕ} (hi : (i:ℝ) ≤ 2*R^9) (hj : (j:ℝ) ≤ 2*R^9) :
      ((i*j:ℕ):ℝ) ≤ (2*R^9)*(2*R^9) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  constructor
  · rw [Nat.cast_mul]
    apply (mul_le_mul (hh hp hq) hw (by positivity) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0.le 27),pow_nonneg hr0.le 27]
  let E := 2*R^9*(2*R^9)*(R^9/H^2)
  have h1 : NearZ (((p*q*r:ℕ):ℝ)*a) E := by
    convert ha.scale (hh hq hw) using 1
    push_cast
    ring
  have h2 : NearZ (((p*q*r:ℕ):ℝ)*c) E := by
    convert hc.scale (hh hp hw) using 1
    push_cast
    ring
  have h4 : NearZ (((p*q*r:ℕ):ℝ)*b) (E+E+E) := by
    convert ((hb.scale (hh hp hq)).sub h1).sub h2 using 1
    push_cast
    ring
  have hE : E+E+E ≤ R^32/H^2 := by
    have h5 : 12 ≤ R^5 := le_trans (by norm_num : (12:ℝ) ≤ 10^5)
      (pow_le_pow_left₀ (by positivity) hr 5)
    unfold E
    calc
      _ = 12*R^27/H^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right h5 (pow_nonneg hr0.le 27)]) (sq_nonneg _)
  have h0 : 0 ≤ E := by unfold E; positivity
  exact ⟨h1.mono (by linarith),h4.mono hE,h2.mono (by linarith)⟩

theorem joint_approx {H R a b c x y : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) (hl : ThreeLines H R a b c x y) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^30 ∧ JointApprox H R a b c x y q := by
  obtain ⟨⟨m,hm,hx⟩,⟨n,hn,hy⟩,t,ht⟩ := hl
  obtain ⟨p,hp,hp',ha⟩ := line_quadratic hr hh hlog hx
  obtain ⟨q,hq,hq',hc⟩ := line_quadratic hr hh hlog hy
  obtain ⟨r,hw,hw',hb⟩ := line_quadratic hr hh hlog ht
  obtain ⟨hu,h1,h2,h3⟩ := joint_quadratic hr hp' hq' hw' ha hc hb
  have he := div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 32 ≤ (70:ℕ))) (sq_nonneg H)
  exact ⟨p*q*r,by positivity,hu,h1.mono he,h2.mono he,h3.mono he,
    line_linear hr hh hm hu h1 h2 hx, line_linear hr hh hn hu h3 h2 hy⟩


structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  l : ℝ
  m : ℝ

def Coeff.eval (p : Coeff) (x y : ℝ) :=
  p.a*x^2 + p.b*y^2 + p.c*x*y + p.l*x + p.m*y

def differ (p r : Coeff) (z : Pair) : Coeff :=
  let k := (z.1:ℝ)
  let j := (z.2:ℝ)
  ⟨(p.a-r.a)*k^2+(p.b-r.b)*j^2-(p.c+r.c)*k*j,
   (p.b-r.b)*k^2+(p.a-r.a)*j^2+(p.c+r.c)*k*j,
   (p.c-r.c)*(k^2-j^2)+2*(p.a+r.a-p.b-r.b)*k*j,
   (p.l-r.l)*k-(p.m+r.m)*j,
   (p.m-r.m)*k+(p.l+r.l)*j⟩

theorem differ_eval (p r : Coeff) (z w : Pair) :
    (differ p r z).eval w.1 w.2 =
    p.eval (label z w).x (label z w).y - r.eval (label z w).u (label z w).v := by
  simp only [differ,Coeff.eval,label,Label.x,Label.y,Label.u,Label.v]
  push_cast
  ring

def LineData (H R : ℝ) (p : Coeff) := ThreeLines H R p.a p.c p.b p.l p.m
def CoeffData (H R : ℝ) (q : ℕ) (p : Coeff) := JointApprox H R p.a p.c p.b p.l p.m q


theorem common_denominator {H R K : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) {s : Finset Pair} (hs : DenseBox s K (R^5))
    (p : Pair → Coeff) (h : ∀ z ∈ s, LineData H R (p z)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^30 ∧ ∃ t ⊆ s, DenseBox t K (R^40) ∧
      ∀ z ∈ t, CoeffData H R q (p z) := by
  have hp : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  let f (z : Pair) : ℕ := if hz : z ∈ s then (joint_approx hr hh hlog (h z hz)).choose else 1
  have hf (z : Pair) (hz : z ∈ s) :
      0 < f z ∧ (f z:ℝ) ≤ R^30 ∧ CoeffData H R (f z) (p z) := by
    unfold f
    rw [dite_eq_left hz]
    exact (joint_approx hr hh hlog (h z hz)).choose_spec
  let u := Icc 1 ⌊R^30⌋₊
  have hmap : Set.MapsTo f ↑s ↑u :=
    fun z hz => mem_Icc.mpr ⟨(hf z hz).1,Nat.le_floor (hf z hz).2.1⟩
  have hne : u.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor
    (by rw [Nat.cast_one];exact one_le_pow₀ hr1)⟩⟩
  let v (q : ℕ) := s.filter (fun z => f z = q)
  obtain ⟨q,hq,hmax⟩ := exists_max_image u (fun q => (v q).card) hne
  have hq' := mem_Icc.mp hq
  refine ⟨q,hq'.1,(Nat.le_floor_iff (by positivity)).mp hq'.2,v q,filter_subset _ _,?_,?_⟩
  · refine ⟨hs.1.trans ?_,fun z hz => hs.2 z (mem_filter.mp hz).1⟩
    have hc : s.card ≤ u.card*(v q).card := by
      rw [card_eq_sum_card_fiberwise hmap]
      apply (sum_le_card_nsmul u _ (v q).card hmax).trans
      rw [smul_eq_mul]
    have hu : (u.card:ℝ) ≤ R^30 := by simpa [u,Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ R^30)
    calc
      _ ≤ R^5*((u.card:ℝ)*(v q).card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ ≤ R^5*(R^30*(v q).card) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
      _ = R^35*(v q).card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 (by decide)) (by positivity)
  · intro z hz
    obtain ⟨hs',he⟩ := mem_filter.mp hz
    rw [← he]
    exact (hf z hs').2.2

theorem Accurate.unscale {q : ℕ} {x M E : ℝ} (hq : 0 < q)
    (h : Accurate ((q:ℝ)*x) M E) : Accurate x (M*q) E := by
  obtain ⟨d,hd,hd',hh⟩ := h
  refine ⟨d*(q:ℤ),mul_pos hd (by positivity),?_,?_⟩
  · rw [Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_right hd' (by positivity)
  · rwa [Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem Accurate.neg {x M E : ℝ} (h : Accurate x M E) : Accurate (-x) M E := by
  obtain ⟨d,hd,hb,a,ha⟩ := h
  refine ⟨d,hd,hb,-a,?_⟩
  rw [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact ha

theorem Accurate.add {x y M N E F : ℝ} (hx : Accurate x M E) (hy : Accurate y N F) :
    Accurate (x+y) (M*N) (N*E+M*F) := by simpa only [sub_neg_eq_add] using hx.sub hy.neg

theorem Accurate.half {x M E : ℝ} (h : Accurate x M E) : Accurate (x/2) (2*M) E := by
  obtain ⟨d,hd,hb,a,ha⟩ := h
  refine ⟨2*d,by omega,?_,a,?_⟩
  · push_cast; linarith
  · rw [show ((2*d:ℤ):ℝ)*(x/2) = (d:ℝ)*x by push_cast; ring]
    exact ha


theorem pair_recover {x y M E : ℝ} (hM : 5 ≤ M) (hE : 0 ≤ E)
    (ha : Accurate (x+y) M E) (hb : Accurate (x-y) M E) :
    Accurate x (M^4) (M^3*E) ∧ Accurate y (M^4) (M^3*E) := by
  have hm : 2*(M*M) ≤ M^4 := by nlinarith [sq_nonneg (M^2-2)]
  have he : M*E+M*E ≤ M^3*E := by
    rw [← add_mul]
    have h1 := mul_nonneg (by linarith : 0 ≤ M) (by nlinarith : 0 ≤ M^2-2)
    exact mul_le_mul_of_nonneg_right (by linarith) hE
  have hx := (ha.add hb).half.mono hm he
  have hy := (ha.sub hb).half.mono hm he
  rw [show (x+y+(x-y))/2 = x by ring] at hx
  rw [show (x+y-(x-y))/2 = y by ring] at hy
  exact ⟨hx,hy⟩

theorem triple_recover {x y a b M E : ℝ} (hM : 5 ≤ M) (hE : 0 ≤ E)
    (ha : Accurate (x-a) M E) (hb : Accurate (y-b) M E)
    (hc : Accurate (2*(x+a-y-b)) M E) :
    Accurate (x-y) (M^4) (M^3*E) ∧ Accurate (a-b) (M^4) (M^3*E) := by
  have hp : 0 < M := by linarith
  have hm : 2*(2*M*(M*M)) ≤ M^4 := by
    linarith only [mul_le_mul_of_nonneg_right hM (pow_nonneg hp.le 3),pow_nonneg hp.le 3]
  have he : M*M*E+2*M*(M*E+M*E) ≤ M^3*E := by
    linarith only [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M^2*E)]
  have hx := (hc.half.add (ha.sub hb)).half.mono hm he
  have hy := (hc.half.sub (ha.sub hb)).half.mono hm he
  rw [show (2*(x+a-y-b)/2+(x-a-(y-b)))/2 = x-y by ring] at hx
  rw [show (2*(x+a-y-b)/2-(x-a-(y-b)))/2 = a-b by ring] at hy
  exact ⟨hx,hy⟩

def BasicTests (p r : Coeff) (M E F : ℝ) : Prop :=
  Accurate (p.a-r.a) M E ∧ Accurate (p.b-r.b) M E ∧
  Accurate (p.c+r.c) M E ∧ Accurate (p.c-r.c) M E ∧
  Accurate (2*(p.a+r.a-p.b-r.b)) M E ∧
  Accurate (p.l+r.l) M F ∧ Accurate (p.l-r.l) M F ∧
  Accurate (p.m+r.m) M F ∧ Accurate (p.m-r.m) M F

def InternalTests (p : Coeff) (M E F : ℝ) : Prop :=
  Accurate (p.a-p.b) M E ∧ Accurate p.c M E ∧ Accurate p.l M F ∧ Accurate p.m M F

theorem raw_tests {p r : Coeff} {s : Finset Pair} {q : ℕ} {H K U T : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hH : 1 ≤ H) (hT : 0 ≤ T)
    (ht : K^10*(T/H) ≤ 1) (hq : 0 < q)
    (hs : DenseBox s K U) (h : ∀ z ∈ s,
      let w := differ p r z
      NearZ ((q:ℝ)*w.a) (T/H^2) ∧ NearZ ((q:ℝ)*w.c) (T/H^2) ∧
      NearZ ((q:ℝ)*w.l) (T/H) ∧ NearZ ((q:ℝ)*w.m) (T/H)) :
    BasicTests p r (U^40*q) (U^40*(T/H^2)/K^2) (U^40*(T/H)/K) := by
  have hp : 0 < H := by linarith
  have ht2 : K^10*(T/H^2) ≤ 1 := by
    apply le_trans _ ht
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hT hp (by nlinarith))
      (by positivity)
  have h1 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.a-r.a))*z.1^2+((q:ℝ)*(-(p.c+r.c)))*z.1*z.2+
        ((q:ℝ)*(p.b-r.b))*z.2^2) (T/H^2) := by
    convert (h z hz).1 using 1
    simp only [differ]
    ring
  have h2 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.c-r.c))*z.1^2+((q:ℝ)*(2*(p.a+r.a-p.b-r.b)))*z.1*z.2+
        ((q:ℝ)*(-(p.c-r.c)))*z.2^2) (T/H^2) := by
    convert (h z hz).2.1 using 1
    simp only [differ]
    ring
  have h3 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.l-r.l))*z.1+((q:ℝ)*(-(p.m+r.m)))*z.2) (T/H) := by
    convert (h z hz).2.2.1 using 1
    simp only [differ]
    ring
  have h4 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.m-r.m))*z.1+((q:ℝ)*(p.l+r.l))*z.2) (T/H) := by
    convert (h z hz).2.2.2 using 1
    simp only [differ]
    ring
  obtain ⟨ha,hc,hb⟩ := B6_quadratic hu hk (by positivity) ht2 hs h1
  obtain ⟨hd,he,_⟩ := B6_quadratic hu hk (by positivity) ht2 hs h2
  obtain ⟨hf,hg⟩ := B6_linear hu hk (by positivity) ht hs h3
  obtain ⟨hh,hi⟩ := B6_linear hu hk (by positivity) ht hs h4
  have hc' := (hc.unscale hq).neg
  have hg' := (hg.unscale hq).neg
  rw [neg_neg] at hc' hg'
  exact ⟨ha.unscale hq,hb.unscale hq,hc',hd.unscale hq,he.unscale hq,
    hi.unscale hq,hf.unscale hq,hg',hh.unscale hq⟩

theorem recover_tests {M E F : ℝ} (hM : 5 ≤ M) (hE : 0 ≤ E) (hF : 0 ≤ F) {p r : Coeff}
    (h : BasicTests p r M E F) :
    InternalTests p (M^4) (M^3*E) (M^3*F) ∧ InternalTests r (M^4) (M^3*E) (M^3*F) ∧
    Accurate (p.a-r.a) M E := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := h
  obtain ⟨h₁,h₂⟩ := triple_recover hM hE ha hb he
  obtain ⟨h₃,h₄⟩ := pair_recover hM hE hc hd
  obtain ⟨h₅,h₆⟩ := pair_recover hM hF hf hg
  obtain ⟨h₇,h₈⟩ := pair_recover hM hF hh hi
  exact ⟨⟨h₁,h₃,h₅,h₇⟩,⟨h₂,h₄,h₆,h₈⟩,ha⟩


theorem BasicTests.mono {M E F M' E' F' : ℝ} {p r : Coeff}
    (h : BasicTests p r M E F) (hm : M ≤ M') (he : E ≤ E') (hf : F ≤ F') :
    BasicTests p r M' E' F' := by
  obtain ⟨a,b,c,d,e,f,g,j,k⟩ := h
  exact ⟨a.mono hm he,b.mono hm he,c.mono hm he,d.mono hm he,e.mono hm he,
    f.mono hm hf,g.mono hm hf,j.mono hm hf,k.mono hm hf⟩

theorem InternalTests.mono {M E F M' E' F' : ℝ} {p : Coeff}
    (h : InternalTests p M E F) (hm : M ≤ M') (he : E ≤ E') (hf : F ≤ F') :
    InternalTests p M' E' F' :=
  ⟨h.1.mono hm he,h.2.1.mono hm he,h.2.2.1.mono hm hf,h.2.2.2.mono hm hf⟩

theorem convert_error {H K R N : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (hkn : N ≤ K*H)
    (s : ℕ) : (R^40)^40*(R^70/H^s)/K^s ≤ R^1800/N^s := by
  rw [← mul_div_assoc, div_div, mul_comm (H^s), ← mul_pow,
    ← pow_mul,← pow_add]
  have hpow : R^(40*40+70:ℕ) ≤ R^1800 := pow_le_pow_right₀ hr (by decide)
  exact div_le_div₀ (by positivity) hpow (by positivity)
    (pow_le_pow_left₀ hn.le hkn _)

theorem rescale_error {R : ℝ} (hr : 1 ≤ R) (D : ℝ) (hd : 0 ≤ D) :
    (R^1800)^3 * (R^1800/D) ≤ R^10000/D := by
  rw [← mul_div_assoc,← pow_mul,← pow_add]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) hd

set_option maxRecDepth 4096 in
theorem B4_from_lines {K H R N : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) (hk : 1000*R^40 ≤ K)
    (ht : K^10*(R^70/H) ≤ 1) (hn : 0 < N) (hkn : N ≤ K*H)
    {p r : Coeff} {s : Finset Pair} (hs : DenseBox s K (R^5))
    (hl : ∀ z ∈ s, LineData H R (differ p r z)) :
    InternalTests p (R^10000) (R^10000/N^2) (R^10000/N) ∧
    InternalTests r (R^10000) (R^10000/N^2) (R^10000/N) ∧
    Accurate (p.a-r.a) (R^10000) (R^10000/N^2) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hu : 100000000 ≤ R^40 := by
    calc
      _ = (10:ℝ)^8 := by norm_num
      _ ≤ R^8 := pow_le_pow_left₀ (by positivity) hr 8
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  obtain ⟨q,hq,hq',t,_,hst,hg⟩ := common_denominator hr hh hlog hs (differ p r) hl
  have hH : 1 ≤ H := (one_le_pow₀ hr1).trans hh
  have hraw := raw_tests (p:=p) (r:=r) hu hk hH (by positivity) ht hq hst
    (fun z hz => ⟨(hg z hz).1,(hg z hz).2.1,(hg z hz).2.2.2⟩)
  have hden : (R^40)^40 * (q:ℝ) ≤ R^1800 := by
    apply (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (R^40)^40)).trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  have he1 := convert_error hr1 hn hkn 1
  simp only [pow_one] at he1
  have hscale := hraw.mono hden (convert_error hr1 hn hkn 2) he1
  have hM : 5 ≤ R^1800 :=
    le_trans (by linarith : 5 ≤ R) (le_self_pow₀ hr1 (by decide))
  obtain ⟨h1,h2,h3⟩ := recover_tests hM (by positivity) (by positivity) hscale
  have hmax : (R^1800)^4 ≤ R^10000 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr1 (by decide)
  have hE := rescale_error hr1 (N^2) (by positivity)
  have hF := rescale_error hr1 N hn.le
  have hbound : R^1800 ≤ R^10000 := pow_le_pow_right₀ hr1 (by decide)
  exact ⟨h1.mono hmax hE hF,h2.mono hmax hE hF,
    h3.mono hbound (div_le_div_of_nonneg_right hbound (sq_nonneg N))⟩


inductive Axis | hor | ver | diag

def coord : Axis → Pair → ℤ
  | .hor => Prod.fst
  | .ver => Prod.snd
  | .diag => Prod.fst

def base : Axis → Pair → ℤ
  | .hor => Prod.snd
  | .ver => Prod.fst
  | .diag => fun w => w.2-w.1

def onSlice : Axis → ℤ → ℤ → Pair
  | .hor => fun m t => (t,m)
  | .ver => fun m t => (m,t)
  | .diag => fun m t => (t,t+m)

theorem slice_coord (d : Axis) (m t : ℤ) : coord d (onSlice d m t) = t := by
  cases d <;> rfl

theorem slice_base (d : Axis) (m t : ℤ) : base d (onSlice d m t) = m := by
  cases d <;> simp [base,onSlice]

theorem slice_inverse (d : Axis) (w : Pair) : onSlice d (base d w) (coord d w) = w := by
  cases d <;> simp [base,coord,onSlice]

def Slices (s : Finset Pair) : Prop :=
  ∀ d m, ∃ (A : ℤ) (L : ℕ), ∀ i : ℤ, onSlice d m i ∈ s ↔ A ≤ i ∧ i < A+L

def InSquare (H : ℝ) (s : Finset Pair) : Prop :=
  ∀ w ∈ s, |(w.1:ℝ)| ≤ H ∧ |(w.2:ℝ)| ≤ H

def planeSum (p : Coeff) (s : Finset Pair) : ℂ :=
  ∑ w ∈ s, phase (p.eval w.1 w.2)

theorem square_bounds {s : Finset Pair} {H : ℝ} (hs : InSquare H s) {w : Pair}
    (hw : w ∈ s) (d : Axis) : |(coord d w:ℝ)| ≤ H ∧ |(base d w:ℝ)| ≤ 2*H := by
  obtain ⟨h1,h2⟩ := hs w hw
  have hp := (abs_nonneg _).trans h1
  cases d
  · exact ⟨h1,by simp only [base]; linarith⟩
  · exact ⟨h2,by simp only [base]; linarith⟩
  · refine ⟨h1,?_⟩
    rw [base,Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith)

theorem tall_slice {s : Finset Pair} {H R : ℝ}
    (hH : 1 ≤ H) (hr : 100 ≤ R) (hs : InSquare H s)
    {p : Coeff} (hp : H^2 ≤ 8*R*‖planeSum p s‖) (d : Axis) :
    ∃ m : ℤ, 4*H/R^3 ≤ ‖planeSum p (s.filter fun w => base d w = m)‖ := by
  let t := side ⌊2*H⌋₊
  let f (m : ℤ) := ‖planeSum p (s.filter fun w => base d w = m)‖
  have ht : t.Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hm (w : Pair) (hw : w ∈ s) : base d w ∈ t := mem_side_floor (square_bounds hs hw d).2
  obtain ⟨m,_,hmax⟩ := exists_max_image t f ht
  have hcard : (t.card:ℝ) ≤ 5*H := by
    unfold t
    rw [side_card]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*H)]
  have hsum : ‖planeSum p s‖ ≤ 5*H*f m := by
    unfold planeSum
    rw [← sum_fiberwise_of_maps_to hm]
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul t f (f m) hmax).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  have hr0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hh := hp.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  refine ⟨m,?_⟩
  change 4*H/R^3 ≤ f m
  rw [div_le_iff₀ (by positivity)]
  have h1 : 4*H ≤ f m * (160*R) := by
    apply le_of_mul_le_mul_left _ hH0
    linarith only [hh]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg hr0.le (by nlinarith : 0 ≤ R^2-160)])
    (show 0 ≤ f m from norm_nonneg _))

def lineCoeffs (p : Coeff) (d : Axis) (m : ℤ) : ℝ × ℝ × ℝ :=
  match d with
  | .hor => (p.a,p.l+m*p.c,p.b*m^2+p.m*m)
  | .ver => (p.b,p.m+m*p.c,p.a*m^2+p.l*m)
  | .diag => (p.a+p.c+p.b,p.l+p.m+(2*p.b+p.c)*m,p.b*m^2+p.m*m)

theorem slice_poly (p : Coeff) (d : Axis) (m A : ℤ) (i : ℕ) :
    let w := onSlice d m (A+i)
    let g := lineCoeffs p d m
    p.eval w.1 w.2 = linePhase A g.1 g.2.1 g.2.2 i := by
  cases d <;> simp only [onSlice,lineCoeffs,Coeff.eval,linePhase] <;> push_cast <;> ring

theorem large_slice {s : Finset Pair} {H R : ℝ}
    (hH : 1 ≤ H) (hr : 100 ≤ R) (hs : InSquare H s) (hsec : Slices s)
    {p : Coeff} (hp : H^2 ≤ 8*R*‖planeSum p s‖) (d : Axis) :
    ∃ m : ℤ, (∃ w ∈ s, base d w = m) ∧
      LargeLine H R (lineCoeffs p d m).1 (lineCoeffs p d m).2.1 := by
  obtain ⟨m,hm⟩ := tall_slice hH hr hs hp d
  obtain ⟨A,L,hL⟩ := hsec d m
  let u (i : ℕ) := onSlice d m (A+i)
  have hmem (i : ℕ) (hi : i ∈ range L) : u i ∈ s := by
    have hi' := mem_range.mp hi
    exact (hL _).mpr ⟨by omega,by omega⟩
  have he : (∑ i ∈ range L, phase (linePhase A (lineCoeffs p d m).1
        (lineCoeffs p d m).2.1 (lineCoeffs p d m).2.2 i)) =
        planeSum p (s.filter fun w => base d w = m) := by
    refine sum_bij (fun i _ => u i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨hmem i hi,slice_base _ _ _⟩
    · intro i _ j _ hij
      have hx := congrArg (coord d) hij
      simp only [u,slice_coord] at hx
      omega
    · intro w hw
      obtain ⟨hw,hb⟩ := mem_filter.mp hw
      have ht : onSlice d m (coord d w) = w := by rw [← hb,slice_inverse]
      have hx := (hL _).mp (by rw [ht]; exact hw : onSlice d m (coord d w) ∈ s)
      let i := (coord d w - A).toNat
      have hi : i < L := by unfold i; omega
      refine ⟨i,mem_range.mpr hi,?_⟩
      unfold u
      rw [show A + (i:ℤ) = coord d w by unfold i; omega]
      exact ht
    · exact fun i _ => congrArg phase (slice_poly p d m A i).symm
  have hp0 : 0 < H := by linarith
  have hr0 : 0 < R := by linarith
  rw [← he] at hm
  have hpos : 0 < L := by
    by_contra! hn
    rw [show L = 0 by omega] at hm
    simp only [range_zero,sum_empty,norm_zero] at hm
    exact (by positivity : 0 < 4*H/R^3).not_ge hm
  have hlo (i : ℕ) (hi : i ∈ range L) : |(A:ℝ)+i| ≤ H := by
    have h := (square_bounds hs (hmem i hi) d).1
    simpa only [u,slice_coord,Int.cast_add,Int.cast_natCast] using h
  have hz := mem_range.mpr hpos
  refine ⟨m,⟨u 0,hmem 0 hz,slice_base _ _ _⟩,A,L,(lineCoeffs p d m).2.2,?_,hlo,hm⟩
  have h1 := (abs_le.mp (hlo 0 hz)).1
  have h2 := (abs_le.mp (hlo (L-1) (mem_range.mpr (by omega)))).2
  rw [Nat.cast_sub hpos,Nat.cast_one] at h2
  rw [Nat.cast_zero] at h1
  linarith

theorem lines_from_sum {s : Finset Pair} {H R : ℝ}
    (hH : 1 ≤ H) (hr : 100 ≤ R) (hs : InSquare H s) (hsec : Slices s)
    {p : Coeff} (hp : H^2 ≤ 8*R*‖planeSum p s‖) : LineData H R p := by
  obtain ⟨m,⟨w,hw,rfl⟩,h1⟩ := large_slice hH hr hs hsec hp .hor
  obtain ⟨n,⟨v,hv,rfl⟩,h2⟩ := large_slice hH hr hs hsec hp .ver
  obtain ⟨j,_,h3⟩ := large_slice hH hr hs hsec hp .diag
  exact ⟨⟨w.2,(hs w hw).2,h1⟩,⟨v.1,(hs v hv).1,h2⟩,⟨(lineCoeffs p .diag j).2.1,h3⟩⟩


theorem dense_large_rows {s : Finset Pair} {H R M : ℝ} (hp : 0 < M)
    (hr : 0 < R) (hH : H^2 ≤ 4*M)
    (f : Pair → ℂ) (hf : ∀ z ∈ s, ‖f z‖ ≤ M)
    (hs : (s.card:ℝ)*M ≤ R*(∑ z ∈ s, ‖f z‖)) :
    (s.card:ℝ) ≤ 2*R*((s.filter (fun z => H^2 ≤ 8*R*‖f z‖)).card:ℝ) := by
  have h1 (z : Pair) (hz : z ∈ s) :
      2*R*‖f z‖ ≤ M + if H^2 ≤ 8*R*‖f z‖ then 2*R*M else 0 := by
    split
    · exact le_add_of_nonneg_of_le hp.le (mul_le_mul_of_nonneg_left (hf z hz) (by positivity))
    · linarith
  have h2 := sum_le_sum h1
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h2
  apply le_of_mul_le_mul_right _ hp
  linarith only [h2,hs]

theorem sublift_square {s : Finset Pair} (hs : s ⊆ lifts N) :
    InSquare (2*radius N) s := by
  intro w hw
  have hp : 0 ≤ 2*radius N := by unfold radius; positivity
  have he := (mem_filter.mp (hs hw)).2
  constructor
  · apply le_of_sq_le_sq _ hp
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
  · apply le_of_sq_le_sq _ hp
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

theorem plane_sum_bound (p : Coeff) {s : Finset Pair} (hs : s ⊆ lifts N) :
    ‖planeSum p s‖ ≤ ((lifts N).card:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp only [phase_norm,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card hs

def crossSum (n : ℕ) (p r : Coeff) (T : Pair → Finset Pair) :=
  ∑ z ∈ slopes n, ∑ w ∈ T z, phase (p.eval (label z w).x (label z w).y -
    r.eval (label z w).u (label z w).v)

def absCrossSum (n : ℕ) (p r : Coeff) (T : Pair → Finset Pair) :=
  ∑ z ∈ slopes n, ‖∑ w ∈ T z, phase (p.eval (label z w).x (label z w).y -
    r.eval (label z w).u (label z w).v)‖

theorem detect_lines {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {R : ℝ}
    (hr : 100 ≤ R) (hc : Cap n R) (p r : Coeff) (T : Pair → Finset Pair)
    (hT : ∀ z ∈ slopes n, T z ⊆ lifts n ∧ Slices (T z))
    (hlarge : ((sample n).card:ℝ) ≤ R*absCrossSum n p r T) :
    ∃ s : Finset Pair, DenseBox s (K n) (R^5) ∧
      ∀ z ∈ s, LineData (2*radius n) R (differ p r z) := by
  let f (z : Pair) := planeSum (differ p r z) (T z)
  have hsum : absCrossSum n p r T = ∑ z ∈ slopes n, ‖f z‖ := by
    simp only [f,planeSum,absCrossSum,differ_eval]
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ radius n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n),show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  have h0 : (2*radius n)^2 ≤ 4*((lifts n).card:ℝ) := by
    nlinarith [many_lifts n]
  have hpos : 0 < ((lifts n).card:ℝ) := by nlinarith
  rw [hsum,sample,card_map,card_product,Nat.cast_mul] at hlarge
  let s := (slopes n).filter (fun z => (2*radius n)^2 ≤ 8*R*‖f z‖)
  have hcount : ((slopes n).card:ℝ) ≤ 2*R*(s.card:ℝ) :=
    dense_large_rows hpos hr0 h0 f (fun z hz => plane_sum_bound _ (hT z hz).1) hlarge
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · apply (slopes_lower n hn hk hr0.le hc).trans
    apply (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 4*R)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h3 : 8 ≤ R^3 := le_trans (by norm_num : (8:ℝ) ≤ 100^3)
      (pow_le_pow_left₀ (by positivity) hr 3)
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg R)]
  · intro z hz
    have h := (slope_bounds (mem_filter.mp hz).1).2.2
    rw [modulus_real,lengthSq] at h
    constructor
    · apply le_of_sq_le_sq _ (by linarith : 0 ≤ 2*K n)
      rw [sq_abs]
      nlinarith [sq_nonneg (z.2:ℝ)]
    · apply le_of_sq_le_sq _ (by linarith : 0 ≤ 2*K n)
      rw [sq_abs]
      nlinarith [sq_nonneg (z.1:ℝ)]
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact lines_from_sum (by linarith) hr (sublift_square (hT z hz).1) (hT z hz).2 he


def Rscale (n : ℕ) := (n:ℝ)^(1/10^12:ℝ)

set_option maxRecDepth 4096 in
theorem detection_scales :
    ∀ᶠ n : ℕ in atTop, 100 ≤ Rscale n ∧ 8 ≤ K n ∧ Cap n (Rscale n) ∧
      Rscale n^30 ≤ 2*radius n ∧ 1+Real.log (8*(2*radius n)) ≤ Rscale n^3 ∧
      1000*Rscale n^40 ≤ K n ∧ K n^10*(Rscale n^70/(2*radius n)) ≤ 1 := by
  let e : ℝ := 1/10^12
  let a : ℝ := 1/1000
  let b : ℝ := 999/1000
  have he : 0 < e := by norm_num [e]
  have he1 : e < e*(3:ℕ) := by push_cast; linarith
  have h1 : e*(30:ℕ) < b := by norm_num [e,b]
  have h2 : e*(40:ℕ) < a := by norm_num [e,a]
  have h3 : a*(10:ℕ)+e*(70:ℕ) < b := by norm_num [a,b,e]
  have ht : Tendsto Rscale atTop atTop := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show 0 < a by norm_num [a])).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 100),
    ht'.eventually (eventually_ge_atTop 8),cap_eventually he,
    absorb 1 h1,absorb 1000 h2,absorb 1 h3,
    absorb (16+1/e) he1,eventually_ge_atTop 1]
    with n hr hk hc hs hu hm hl hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hH : 0 < radius n := by unfold radius; positivity
  rw [one_mul,Real.rpow_mul_natCast hp.le] at hs
  rw [Real.rpow_mul_natCast hp.le] at hu hl
  rw [one_mul,Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_mul_natCast hp.le] at hm
  change Rscale n^30 ≤ radius n at hs
  change K n^10*Rscale n^70 ≤ radius n at hm
  refine ⟨hr,hk,hc,by linarith only [hs,hH],?_,hu,?_⟩
  · have hle : radius n ≤ (n:ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn' (show b ≤ 1 by norm_num [b])
      rwa [Real.rpow_one] at h
    have h16 : Real.log 16 ≤ 15 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
    have hu1 := Real.one_le_rpow hn' he.le
    calc
      _ ≤ 1 + Real.log (16*n) := add_le_add le_rfl
        (Real.log_le_log (by positivity) (by linarith only [hle]))
      _ ≤ 16*(n:ℝ)^e + (n:ℝ)^e/e := by
        rw [Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hp.ne']
        rw [← add_assoc]
        exact add_le_add (by linarith only [h16,hu1]) (Real.log_le_rpow_div hp.le he)
      _ = (16+1/e)*(n:ℝ)^e := by ring
      _ ≤ _ := hl
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hm,hH]

def Detected (n : ℕ) (p r : Coeff) :=
  InternalTests p (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2) (Rscale n^10000/n) ∧
  InternalTests r (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2) (Rscale n^10000/n) ∧
  Accurate (p.a-r.a) (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2)

set_option maxRecDepth 4096 in
theorem B4_slices :
    ∀ᶠ n : ℕ in atTop, ∀ (p r : Coeff) (T : Pair → Finset Pair),
    (∀ z ∈ slopes n, T z ⊆ lifts n ∧ Slices (T z)) →
    ((sample n).card:ℝ) ≤ Rscale n*absCrossSum n p r T → Detected n p r := by
  filter_upwards [detection_scales,eventually_ge_atTop 1] with n hs hn
  obtain ⟨hr,hk,hc,hh,hlog,hu,ht⟩ := hs
  intro p r T hT hlarge
  obtain ⟨s,hbox,hline⟩ := detect_lines hn hk hr hc p r T hT hlarge
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkn : (n:ℝ) ≤ K n * (2*radius n) := by linarith only [scale_product n hn,hn']
  exact B4_from_lines (by linarith only [hr]) hh hlog hu ht hn' hkn hbox hline


def Along (s : Finset Pair) : Prop :=
  ∀ (d : Axis) (m i j k : ℤ), onSlice d m i ∈ s → onSlice d m k ∈ s →
    i ≤ j → j ≤ k → onSlice d m j ∈ s

theorem slices_of_along {s : Finset Pair} (h : Along s) : Slices s := by
  intro d m
  let r := (s.filter fun w => base d w = m).image (coord d)
  have he (t : ℤ) : onSlice d m t ∈ s ↔ t ∈ r := by
    constructor
    · intro ht
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ht,slice_base d m t⟩,slice_coord d m t⟩
    · intro ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      obtain ⟨hw,hb⟩ := mem_filter.mp hw
      rwa [← hb,slice_inverse]
  by_cases hne : r.Nonempty
  · let i := r.min' hne
    let k := r.max' hne
    have hi : i ∈ r := min'_mem _ _
    have hk : k ∈ r := max'_mem _ _
    have hik : i ≤ k := min'_le _ _ hk
    refine ⟨i,(k-i+1).toNat,?_⟩
    intro j
    constructor
    · intro hj
      have h1 : i ≤ j := min'_le _ _ ((he j).mp hj)
      have h2 : j ≤ k := le_max' _ _ ((he j).mp hj)
      omega
    · rintro ⟨h1,h2⟩
      exact h d m i j k ((he i).mpr hi) ((he k).mpr hk) h1 (by omega)
  · refine ⟨0,0,fun j => ?_⟩
    rw [he,not_nonempty_iff_eq_empty.mp hne]
    simp only [notMem_empty,false_iff]
    omega

abbrev RealPair := ℝ × ℝ

def embed (w : Pair) : RealPair := (w.1,w.2)

theorem slice_combo (d : Axis) (m i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧
      a • embed (onSlice d m i) + b • embed (onSlice d m k) = embed (onSlice d m j) := by
  by_cases he : i = k
  · have hj : j = i := by omega
    exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp [hj]⟩
  have hd : 0 < (k:ℝ)-i := by exact_mod_cast (show (0:ℤ)<k-i by omega)
  let a := ((k:ℝ)-j)/(k-i:ℝ)
  let b := ((j:ℝ)-i)/(k-i:ℝ)
  have ha : 0 ≤ a := div_nonneg (by exact_mod_cast sub_nonneg.mpr hjk) hd.le
  have hb : 0 ≤ b := div_nonneg (by exact_mod_cast sub_nonneg.mpr hij) hd.le
  have hsum : a+b = 1 := by unfold a b; field_simp; ring
  have ht : a*i + b*k = (j:ℝ) := by unfold a b; field_simp; ring
  have hm : a*m+b*m = (m:ℝ) := by rw [← add_mul,hsum,one_mul]
  refine ⟨a,b,ha,hb,hsum,?_⟩
  cases d <;> apply Prod.ext <;> simp [embed,onSlice] <;> linarith only [ht,hm]

theorem square_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have he : (a*x+b*y)^2 + a*b*(x-y)^2 = a*x^2+b*y^2 := by
    rw [show b = 1-a by linarith]
    ring
  exact le_of_sub_nonneg (by linarith only [he,show 0 ≤ a*b*(x-y)^2 by positivity])

theorem lift_combo {u v w : Pair} (hu : u ∈ lifts N) (hv : v ∈ lifts N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (he : a • embed u + b • embed v = embed w) : w ∈ lifts N := by
  have h1 : a*u.1+b*v.1 = (w.1:ℝ) := congrArg Prod.fst he
  have h2 : a*u.2+b*v.2 = (w.2:ℝ) := congrArg Prod.snd he
  have hs : lengthSq w ≤ (2*radius N)^2 := by
    have hB := add_le_add (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2 ha)
      (mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 hb)
    rw [← add_mul,h,one_mul] at hB
    unfold lengthSq at hB ⊢
    rw [← h1,← h2]
    linarith only [hB,square_combo ha hb h u.1 v.1,square_combo ha hb h u.2 v.2]
  have hr : 0 ≤ radius N := by unfold radius; positivity
  refine mem_filter.mpr ⟨mem_product.mpr ⟨side_mem ?_ hr,side_mem ?_ hr⟩,hs⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs

def imageZ (z : Pair) : RealPair →ₗ[ℝ] RealPair :=
  { toFun := fun w => (z.1*w.1+z.2*w.2,z.1*w.2-z.2*w.1)
    map_add' := by intro u v; apply Prod.ext <;> simp <;> ring
    map_smul' := by intro t u; apply Prod.ext <;> simp <;> ring }

def imageW (z : Pair) : RealPair →ₗ[ℝ] RealPair := imageZ (z.1,-z.2)

theorem imageZ_label (z w : Pair) :
    imageZ z (embed w) = (((label z w).x:ℝ),((label z w).y:ℝ)) := by
  simp [imageZ,embed,label,Label.x,Label.y]

theorem imageW_label (z w : Pair) :
    imageW z (embed w) = (((label z w).u:ℝ),((label z w).v:ℝ)) := by
  simp [imageW,imageZ,embed,label,Label.u,Label.v,sub_eq_add_neg]

open Classical in
def clip (n : ℕ) (C D : Set RealPair) (z : Pair) : Finset Pair :=
  (lifts n).filter fun w => imageZ z (embed w) ∈ C ∧ imageW z (embed w) ∈ D

theorem clip_slices {C D : Set RealPair} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (n : ℕ) (z : Pair) : clip n C D z ⊆ lifts n ∧ Slices (clip n C D z) := by
  classical
  refine ⟨filter_subset _ _,slices_of_along ?_⟩
  intro d m i j k hi hk hij hjk
  obtain ⟨a,b,ha,hb,he,hw⟩ := slice_combo d m i j k hij hjk
  obtain ⟨hu,hcu,hdu⟩ := mem_filter.mp hi
  obtain ⟨hv,hcv,hdv⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨lift_combo hu hv ha hb he hw,?_,?_⟩
  · rw [← hw,map_add,map_smul,map_smul]
    exact hC hcu hcv ha hb he
  · rw [← hw,map_add,map_smul,map_smul]
    exact hD hdu hdv ha hb he


def clippedSum (n : ℕ) (p r : Coeff) (C D : Set RealPair) :=
  crossSum n p r (clip n C D) / ((sample n).card:ℂ)

def clippedAbs (n : ℕ) (p r : Coeff) (C D : Set RealPair) :=
  absCrossSum n p r (clip n C D) / ((sample n).card:ℝ)

set_option maxRecDepth 4096 in
theorem B4_abs :
    ∀ᶠ n : ℕ in atTop, ∀ (p r : Coeff) (C D : Set RealPair),
    Convex ℝ C → Convex ℝ D →
    (Rscale n)⁻¹ < clippedAbs n p r C D → Detected n p r := by
  filter_upwards [B4_slices,detection_scales,eventually_ge_atTop 1] with n h hs hn
  obtain ⟨hr,hk,hc,_⟩ := hs
  have hr0 : 0 < Rscale n := by linarith
  have hp := sample_positive hn hk hr0.le hc
  intro p r C D hC hD hlarge
  apply h p r (clip n C D) (fun z _ => clip_slices hC hD _ _)
  rw [clippedAbs,lt_div_iff₀ hp,← div_eq_inv_mul,
    div_lt_iff₀ hr0,mul_comm _ (Rscale n)] at hlarge
  exact hlarge.le


set_option maxRecDepth 4096 in
theorem B4 :
    ∀ᶠ n : ℕ in atTop, ∀ (p r : Coeff) (C D : Set RealPair),
    Convex ℝ C → Convex ℝ D →
    (Rscale n)⁻¹ < ‖clippedSum n p r C D‖ → Detected n p r := by
  filter_upwards [B4_abs] with n h
  intro p r C D hC hD hlarge
  apply h p r C D hC hD
  refine lt_of_lt_of_le hlarge ?_
  rw [clippedSum,clippedAbs,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)


/- Signed completion for the first slot of Q1.  No periodic identifications
   are made at this stage.  The sum includes every integral fourth value. -/
def mixedTest (a b c : Vec N) (w : ℤ → ℝ) :=
  average (sample N) fun p => value a p.x * value b p.y * value c p.u * w p.v

def completion (a b c : Vec N) (r : ℤ) : ℝ :=
  (N:ℝ) * average (sample N) fun p =>
    if p.v = r then value a p.x * value b p.y * value c p.u else 0

theorem support_or_zero (a : Vec N) (x : ℤ) :
    value a x = 0 ∨ (0 < x ∧ x ≤ (N:ℤ)) := by
  unfold value
  split <;> tauto

theorem fourth_support (a b : Vec N) (p : Label) :
    value a p.x = 0 ∨ value b p.y = 0 ∨ p.v ∈ side (2*N) := by
  rcases support_or_zero a p.x with h|⟨hx,hx'⟩
  · exact .inl h
  rcases support_or_zero b p.y with h|⟨hy,hy'⟩
  · exact .inr (.inl h)
  right; right
  have hr : p.x^2 + p.y^2 = p.u^2 + p.v^2 := rotation _ _ _ _
  have hx2 := pow_le_pow_left₀ hx.le hx' 2
  have hy2 := pow_le_pow_left₀ hy.le hy' 2
  have hv : |p.v| ≤ 2*(N:ℤ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [hr,hx2,hy2,sq_nonneg p.u,sq_nonneg (N:ℤ)]
  apply mem_Icc.mpr
  push_cast
  exact abs_le.mp hv

theorem completion_support (a b c : Vec N) {r : ℤ} (hr : r ∉ side (2*N)) :
    completion a b c r = 0 := by
  unfold completion average
  rw [sum_eq_zero,zero_div,mul_zero]
  intro p _
  split
  · rename_i he
    rcases fourth_support a b p with h|h|h
    · rw [h,zero_mul,zero_mul]
    · rw [h,mul_zero,zero_mul]
    · exact (hr (he ▸ h)).elim
  · rfl

theorem completion_identity (a b c : Vec N) (w : ℤ → ℝ) :
    (N:ℝ) * mixedTest a b c w =
      ∑ r ∈ side (2*N), completion a b c r * w r := by
  unfold mixedTest completion average
  simp_rw [mul_assoc (N:ℝ),div_mul_eq_mul_div,sum_mul]
  rw [← mul_sum,← sum_div,sum_comm (s := side (2*N))]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  by_cases hv : p.v ∈ side (2*N)
  · simp [ite_mul,hv]
  · rcases fourth_support a b p with h|h|h
    · simp [h]
    · simp [h]
    · exact (hv h).elim

def diagonalCount (n : ℕ) (x r : ℤ) : ℝ :=
  ((sample n).filter fun p => p.x = x ∧ p.v = r).card

theorem signed_inj {p q : Label} (hp : p ∈ sample N) (hx : p.x = q.x)
    (hv : p.v = q.v) (hk : p.k = q.k) (hj : p.j = q.j) : p = q := by
  classical
  have hreg : regular (p.k,p.j) := (mem_filter.mp ((sample_iff _).mp hp).1).2.1
  have h1 : p.k + p.j ≠ 0 := by
    intro he
    apply hreg.2.2
    change p.k = -p.j
    linarith
  have h2 : p.k - p.j ≠ 0 := sub_ne_zero.mpr hreg.2.1
  simp only [Label.x,Label.v,← hk,← hj] at hx hv
  have ha : p.h + p.b = q.h + q.b := by
    apply mul_left_cancel₀ h1
    linarith
  have hb : p.h - p.b = q.h - q.b := by
    apply mul_left_cancel₀ h2
    linarith
  have hh : p.h = q.h := by omega
  have ht : p.b = q.b := by omega
  cases p; cases q
  simp only [Label.mk.injEq]
  exact ⟨hk,hj,hh,ht⟩

theorem diagonal_generic {n : ℕ} {U : ℝ} (hc : Cap (2*n) U) (i : Fin n) {r : ℤ}
    (hr : r ∈ side (2*n)) (hd : root i ≠ r) (hs : root i ≠ -r) :
    diagonalCount n (root i) r ≤ 4*U^2 := by
  let A := (sample n).filter fun p => p.x = root i ∧ p.v = r
  let B := (signedFactors (root i + r)) ×ˢ (signedFactors (root i - r))
  let g (p : Label) := (p.k+p.j,p.k-p.j)
  have ha : root i + r ≠ 0 := by omega
  have hb : root i - r ≠ 0 := by omega
  have hmap : Set.MapsTo g A B := by
    intro p hp
    obtain ⟨_,hx,hv⟩ := mem_filter.mp hp
    refine mem_product.mpr ⟨mem_signed ?_ ha,mem_signed ?_ hb⟩
    · exact ⟨p.h+p.b,by rw [← hx,← hv]; simp only [Label.x,Label.v,g]; ring⟩
    · exact ⟨p.h-p.b,by rw [← hx,← hv]; simp only [Label.x,Label.v,g]; ring⟩
  have hi : Set.InjOn g A := by
    intro p hp q hq h
    obtain ⟨hp,hx,hv⟩ := mem_filter.mp hp
    obtain ⟨_,hx',hv'⟩ := mem_filter.mp hq
    simp only [g,Prod.mk.injEq] at h
    exact signed_inj hp (hx.trans hx'.symm) (hv.trans hv'.symm) (by omega) (by omega)
  have h := card_le_card_of_injOn _ hmap hi
  unfold B at h
  rw [card_product] at h
  have h' : diagonalCount n (root i) r ≤
      ((signedFactors (root i+r)).card:ℝ)*(signedFactors (root i-r)).card := by
    unfold diagonalCount
    exact_mod_cast h
  have hri := mem_Icc.mp hr
  have hix : 0 < root i ∧ root i ≤ (n:ℤ) := by unfold root; omega
  have h1 := signed_bound hc ha (by omega)
  have h2 := signed_bound hc hb (by omega)
  refine h'.trans ?_
  rw [show 4*U^2 = 2*U*(2*U) by ring]
  exact mul_le_mul h1 h2 (by positivity) ((Nat.cast_nonneg _).trans h1)

theorem diagonal_exception {n : ℕ} (hk : 8 ≤ K n) (x r : ℤ) :
    diagonalCount n x r ≤ (9*K n)^2 := by
  classical
  let A := (sample n).filter fun p => p.x = x ∧ p.v = r
  let g (p : Label) := (p.k,p.j)
  have hmap : Set.MapsTo g A (slopes n) := by
    intro p hp
    exact ((sample_iff _).mp (mem_filter.mp hp).1).1
  have hi : Set.InjOn g A := by
    intro p hp q hq h
    obtain ⟨hp,hx,hv⟩ := mem_filter.mp hp
    obtain ⟨_,hx',hv'⟩ := mem_filter.mp hq
    simp only [g,Prod.mk.injEq] at h
    exact signed_inj hp (hx.trans hx'.symm) (hv.trans hv'.symm) h.1 h.2
  have h : diagonalCount n x r ≤ ((slopes n).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card_of_injOn _ hmap hi)
  exact h.trans ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (box_upper (by linarith : 1 ≤ K n)))


theorem abs_point_sq {n : ℕ} (hn : 0 < n) {h : Vec n} (hs : Small h) (i : Fin n) :
    K n ^ 2 * |h i| ≤ (n:ℝ) := by
  have hk : K n^4 ≤ (n:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (show (1/1000:ℝ)*(4:ℕ) ≤ 1 by norm_num)
    rw [Real.rpow_mul_natCast (by positivity),Real.rpow_one] at hh
    exact hh
  unfold Small at hs
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs] at hs
  have hh : |h i|^2 ≤ (n:ℝ) := le_trans
    (single_le_sum (f:=fun i => |h i|^2) (fun _ _ => sq_nonneg _) (mem_univ i)) hs
  nlinarith [sq_nonneg (K n^2 - |h i|)]

theorem root_card (n : ℕ) (r : ℤ) :
    ((univ.filter fun i : Fin n => root i = r).card:ℝ) ≤ 1 := by
  have h : (univ.filter fun i : Fin n => root i = r).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    unfold root at he
    apply Fin.ext
    omega
  exact_mod_cast h

theorem signed_fiber {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap (2*n) U) {a : Vec n} (ha : Small a)
    {r : ℤ} (hr : r ∈ side (2*n)) :
    (∑ i, diagonalCount n (root i) r * |a i|) ≤ 166*U^2*n := by
  have hb (i : Fin n) : diagonalCount n (root i) r * |a i| ≤
      4*U^2*|a i| + (if root i = r then 81*(n:ℝ) else 0) +
      (if root i = -r then 81*(n:ℝ) else 0) := by
    have h := mul_le_mul_of_nonneg_right (diagonal_exception hk (root i) r) (abs_nonneg (a i))
    have h' : diagonalCount n (root i) r * |a i| ≤ 81*(n:ℝ) := by
      nlinarith only [h,abs_point_sq hn ha i]
    have hp : 0 ≤ 4*U^2*|a i| := by positivity
    split_ifs with he he' he''
    · linarith
    · linarith
    · linarith
    · simpa only [add_zero] using mul_le_mul_of_nonneg_right
        (diagonal_generic hc i hr he he'') (abs_nonneg (a i))
  have hh := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_right (root_card n r) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₂ := mul_le_mul_of_nonneg_right (root_card n (-r)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₃ := mul_le_mul_of_nonneg_left (absSum_le ha) (sq_nonneg U)
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ U^2 by nlinarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold absSum at h₃
  linarith only [hh,h₁,h₂,h₃,h₄]

theorem completion_domination (a b c : Vec N) (hb : Bounded b 1) (hc : Bounded c 1) (r : ℤ) :
    |completion a b c r| ≤ N * ((∑ i, diagonalCount N (root i) r * |a i|) /
      ((sample N).card:ℝ)) := by
  have hsum :
      (∑ p ∈ sample N, if p.v = r then |value a p.x| else 0) =
      ∑ i, diagonalCount N (root i) r * |a i| := by
    have he (p : Label) : (if p.v = r then |value a p.x| else 0) =
        ∑ i, if p.x = root i ∧ p.v = r then |a i| else 0 := by
      rw [value_sum]
      by_cases hv : p.v = r <;> simp [hv]
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [completion,average,abs_mul,abs_of_nonneg (Nat.cast_nonneg N),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (sample N).card : (0:ℝ) ≤ (sample N).card),← hsum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  split
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (value_le hc _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (value_le hb _))
  · exact (abs_zero).le

theorem completion_bound {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap (2*n) U) {a b c : Vec n}
    (ha : Small a) (hb : Bounded b 1) (hc' : Bounded c 1) (r : ℤ) :
    |completion a b c r| ≤ 664*U^3 := by
  have hp : 0 ≤ U := by linarith
  by_cases hr : r ∈ side (2*n)
  · have hc0 : Cap n U := fun m hm h => hc m hm (by omega)
    have ht := sample_positive hn hk hp hc0
    refine (completion_domination a b c hb hc' r).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ ht]
    refine (mul_le_mul_of_nonneg_left (signed_fiber hn hk hu hc ha hr) (Nat.cast_nonneg n)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (sample_lower n hn hk hp hc0) (sq_nonneg U)]
  · rw [completion_support a b c hr,abs_zero]
    positivity


theorem value_square_sum (a : Vec N) (ha : Bounded a 1) (s : Finset ℤ) :
    (∑ r ∈ s, (value a r)^2) ≤ (N:ℝ) := by
  have hb (r : ℤ) : (value a r)^2 ≤ if r ∈ Icc (1:ℤ) N then (1:ℝ) else 0 := by
    split
    · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (value_le ha r) 2
    · rename_i h
      rcases support_or_zero a r with hz|hr
      · simp [hz]
      · exact (h (mem_Icc.mpr (by omega))).elim
  refine (sum_le_sum (s := s) (fun r _ => hb r)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (Icc (1:ℤ) N).card = N := by rw [Int.card_Icc]; omega
  have hsub : (s.filter fun r => r ∈ Icc (1:ℤ) N) ⊆ Icc (1:ℤ) N :=
    fun _ h => (mem_filter.mp h).2
  exact Nat.cast_le.mpr ((card_le_card hsub).trans_eq he)

theorem completion_energy (hn : 0 < N) (a b c d : Vec N) (hd : Bounded d 1) :
    |four (sample N) a b c d|^2 ≤ mixedTest a b c (completion a b c) := by
  have hs := sum_mul_sq_le_sq_mul_sq (side (2*N)) (completion a b c) (value d)
  have ht := hs.trans (mul_le_mul_of_nonneg_left (value_square_sum d hd _) (by positivity))
  have he := completion_identity a b c (completion a b c)
  simp only [← sq] at he
  rw [← completion_identity,← he] at ht
  rw [sq_abs]
  change (mixedTest a b c (value d))^2 ≤ _
  rw [mul_pow] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2)
  linarith only [ht]

theorem bounded_small {a : Vec N} (ha : Bounded a 1) : Small a := by
  unfold Small
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin N, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
    _ = _ := by simp

theorem mixed_tail {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap n U) {b c : Vec n} (hb : Bounded b 1)
    (hc' : Bounded c 1) (a : Vec n) {w : ℤ → ℝ} {D : ℝ} (hd : 0 < D)
    (hw : ∀ r, |w r| ≤ D) :
    |mixedTest a b c w| ≤ D*(56*U^3)*(absSum a / n) := by
  have hu0 : 0 ≤ U := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have hs := sample_lower n hn hk hu0 hc
  have hp := sample_positive hn hk hu0 hc
  rw [mixedTest,average,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hprod (p : Label) :
      |value a p.x * value b p.y * value c p.u * w p.v| ≤
        D * (|value c (coords .u p).1| * |value a (coords .u p).2|) := by
    simp only [abs_mul,coords]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (value_le hb _)) (abs_nonneg _))
      (hw _) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ => hprod p)).trans ?_)
  rw [← mul_sum,grouped]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right
    (one_fiber n hn hk hu hc .u c (bounded_small hc') l) (abs_nonneg (a l)))) hd.le).trans ?_
  rw [← mul_sum]
  change D * (14 * U^2 * n * absSum a) ≤ _
  have ha : 0 ≤ absSum a := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = D*14*U^2*(absSum a/(n:ℝ))*(n:ℝ)^2 := by field_simp
    _ ≤ D*14*U^2*(absSum a/(n:ℝ))*(4*U*((sample n).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring


def boundedFirst (a : Vec N) (D : ℝ) : Vec N := (D^6)⁻¹ • cut (D^6) a

def boundedFourth (a b c : Vec N) (D : ℝ) (r : ℤ) : ℝ :=
  D⁻¹ * completion a b c r

theorem mixed_scale (a b c : Vec N) (D : ℝ) :
    mixedTest (boundedFirst a D) b c (boundedFourth a b c D) =
      (D^7)⁻¹ * mixedTest (cut (D^6) a) b c (completion a b c) := by
  unfold mixedTest average boundedFirst boundedFourth
  rw [← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [value_smul,← inv_pow]
  ring

theorem mixed_sub (a a' b c : Vec N) (w : ℤ → ℝ) :
    mixedTest (a-a') b c w = mixedTest a b c w - mixedTest a' b c w := by
  simp only [mixedTest,average,value_sub,sub_mul,sum_sub_distrib,sub_div]

theorem truncated_test {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U D : ℝ}
    (hu : 1 ≤ U) (hc : Cap n U) (hd : 2 ≤ D) (hd' : 56*U^3 ≤ D) {a b c d : Vec n}
    (ha : Small a) (hb : Bounded b 1) (hc' : Bounded c 1) (hd0 : Bounded d 1)
    (hw : ∀ r, |completion a b c r| ≤ D)
    (ht : D⁻¹ ≤ |four (sample n) a b c d|) :
    (D^10)⁻¹ ≤ mixedTest (boundedFirst a D) b c (boundedFourth a b c D) := by
  have hp : 0 < D := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have he := (pow_le_pow_left₀ (inv_pos.mpr hp).le ht 2).trans (completion_energy hn a b c d hd0)
  have ht' : absSum (a - cut (D^6) a) / n ≤ (D^6)⁻¹ := by
    rw [div_le_iff₀ hn0,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact cut_tail _ ha
  have hl := mixed_tail hn hk hu hc hb hc' (a - cut (D^6) a) hp hw
  rw [mixed_sub] at hl
  have hU : 0 ≤ U := by linarith
  have hl' : mixedTest a b c (completion a b c) -
      mixedTest (cut (D^6) a) b c (completion a b c) ≤ (D^4)⁻¹ := by
    refine (le_abs_self _).trans (hl.trans ?_)
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ D*(56*U^3))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hp.le)
      (by positivity : 0 ≤ (D^6)⁻¹)).trans ?_
    exact le_of_eq (by field_simp)
  have hd2 : (D^3)⁻¹ + (D^4)⁻¹ ≤ (D⁻¹)^2 := by
    field_simp
    nlinarith
  rw [mixed_scale,le_inv_mul_iff₀ (by positivity)]
  rw [show D^7*(D^10)⁻¹ = (D^3)⁻¹ by field_simp]
  linarith only [he,hl',hd2]

theorem cap_twice {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Cap (2*n) ((n:ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := divisor_growth (show 0 < ε/2 by positivity)
  filter_upwards [absorb (C*(4:ℝ)^(ε/2)) (show ε/2 < ε by linarith)] with n hh
  intro m hm hmn
  refine (h m hm).trans ?_
  have hl : (m:ℝ) ≤ 4*n := by exact_mod_cast (show m ≤ 4*n by omega)
  calc
    _ ≤ C*((4*(n:ℝ))^(ε/2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by positivity))
        (by linarith)
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]; exact hh

theorem signed_reduction {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ a f c g : Vec n,
    Small a → Bounded f 1 → Bounded c 1 → Bounded g 1 →
    (n:ℝ)^(-b) ≤ |four (sample n) a f c g| →
    let D := (n:ℝ)^b
    let w := boundedFourth a f c D
    (∀ r, |completion a f c r| ≤ D) ∧ Bounded (boundedFirst a D) 1 ∧
      (∀ r, |w r| ≤ 1) ∧ (∀ r ∉ side (2*n), w r = 0) ∧
      (D^10)⁻¹ ≤ mixedTest (boundedFirst a D) f c w := by
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have he : b/4 * (3:ℕ) < b := by push_cast; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 8),hd.eventually (eventually_ge_atTop 2),
    cap_twice (show 0 < b/4 by positivity),absorb 664 he,eventually_ge_atTop 1]
    with n hk hD hc h hn
  intro a f c g ha hf hc' hg he'
  let D := (n:ℝ)^b
  let U := (n:ℝ)^(b/4)
  have hp : 0 < D := by unfold D; positivity
  have hu : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  rw [Real.rpow_mul_natCast (by positivity)] at h
  have hw (r : ℤ) : |completion a f c r| ≤ D :=
    (completion_bound hn hk hu hc ha hf hc' r).trans h
  refine ⟨hw,normalize (by positivity : 0 < D^6) (cut_bounded (by positivity) a),?_,?_,?_⟩
  · intro r
    change |D⁻¹ * completion a f c r| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hw r
  · intro r hr
    simp only [boundedFourth,completion_support a f c hr,mul_zero]
  · rw [Real.rpow_neg (by positivity)] at he'
    have hu' : 56*U^3 ≤ D := le_trans
      (mul_le_mul_of_nonneg_right (by norm_num : (56:ℝ) ≤ 664) (by unfold U; positivity)) h
    exact truncated_test hn hk hu (fun m hm hm' => hc m hm (by omega)) hD hu' ha hf hc' hg hw he'


/- A normalized cyclic transform on the support window. The powers of z
   enumerate both possible sign conventions as z runs through the grid. -/
def cyclicRep (n : ℕ) (x : ℤ) := (x + 50*(n:ℤ)) % (100*(n:ℤ)) - 50*(n:ℤ)

def derivative (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (x : ℤ) : ℝ :=
  w x * w (cyclicRep n (x+s))

def shortFT (n : ℕ) (w : ℤ → ℝ) (z : ℂ) :=
  (∑ r ∈ side (2*n), (w r:ℂ)*z^r) / ((100*n:ℕ):ℂ)

def coeff (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (z : ℂ) := shortFT n (derivative n w s) z

def cubeEnergy (n : ℕ) (w : ℤ → ℝ) :=
  (∑ s ∈ range (100*n), ∑ z ∈ grid (100*n), ‖coeff n w s z‖^4) / ((100*n:ℕ):ℝ)

theorem signed_orthog {n : ℕ} (hn : 0 < n) {r t : ℤ}
    (hr : r ∈ side (2*n)) (ht : t ∈ side (2*n)) :
    ∑ z ∈ grid (100*n), z^r*conj (z^t) =
      if r=t then ((100*n:ℕ):ℂ) else 0 := by
  have hp : 0 < 100*n := by omega
  have he : ((100*n:ℕ):ℤ) ∣ r-t ↔ r=t := by
    constructor
    · intro h
      have h1 := mem_Icc.mp hr
      have h2 := mem_Icc.mp ht
      by_contra hne
      have h3 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr h)
      have h4 : |r-t| < ((100*n:ℕ):ℤ) := abs_lt.mpr (by omega)
      exact h4.not_ge h3
    · rintro rfl
      simp
  have ho := grid_ortho hp (r-t)
  simp only [he] at ho
  rw [← ho]
  refine sum_congr rfl fun z hz => ?_
  have h : z^t*conj (z^t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,grid_unit hp hz]
    simp
  calc
    _ = z^(r-t)*(z^t*conj (z^t)) := by
      rw [← mul_assoc,← zpow_add₀ (grid_ne hp hz),sub_add_cancel]
    _ = _ := by rw [h,mul_one]

theorem parseval_window {n : ℕ} (hn : 0 < n) (w : ℤ → ℝ) :
    (∑ z ∈ grid (100*n), ‖∑ r ∈ side (2*n), (w r:ℂ)*z^r‖^2) =
      ((100*n:ℕ):ℝ) * ∑ r ∈ side (2*n), (w r)^2 := by
  let m := 100*n
  let A := side (2*n)
  let S (z : ℂ) := ∑ r ∈ A, (w r:ℂ)*z^r
  have he (z : ℂ) : ((‖S z‖^2:ℝ):ℂ) =
      ∑ r ∈ A, ∑ t ∈ A, (w r:ℂ)*w t*(z^r*conj (z^t)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold S
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul,Complex.conj_ofReal]
    ring
  change (∑ z ∈ grid m, ‖S z‖^2) = (m:ℝ) * ∑ r ∈ A, (w r)^2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem r hr]
  · rw [signed_orthog hn hr hr,ite_eq_left rfl]
    push_cast
    unfold m
    push_cast
    ring
  · intro t ht hne
    rw [signed_orthog hn hr ht,ite_eq_right hne.symm,mul_zero]

theorem coeff_budget {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1) (s : ℕ) :
    (∑ z ∈ grid (100*n), ‖coeff n w s z‖^2) ≤ 1 := by
  have hp : 0 < ((100*n:ℕ):ℝ) := by positivity
  have hb (r : ℤ) : (derivative n w s r)^2 ≤ 1 := by
    have h : |derivative n w s r| ≤ 1 := by
      rw [derivative,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (hw _)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hl := sum_le_sum (s := side (2*n)) (fun r _ => hb r)
  rw [sum_const,nsmul_eq_mul,mul_one,side_card] at hl
  have ht : (∑ r ∈ side (2*n), (derivative n w s r)^2) ≤ ((100*n:ℕ):ℝ) :=
    hl.trans (Nat.cast_le.mpr (by omega))
  simp only [coeff,shortFT,norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div,parseval_window hn,div_le_iff₀ (by positivity),one_mul,sq]
  exact mul_le_mul_of_nonneg_left ht hp.le


/- Retain the Fourier coefficients at or above threshold t. -/
open Classical in
def peaks (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (t : ℝ) : Finset ℂ :=
  (grid (100*n)).filter (fun z => t ≤ ‖coeff n w s z‖)

def portion (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (t : ℝ) :=
  ∑ z ∈ peaks n w s t, ‖coeff n w s z‖^4

theorem peaks_budget {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) (t : ℝ) :
    (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^2) ≤ 1 := by
  classical
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans (coeff_budget hn hw s)

theorem peak_count {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) {t : ℝ} (ht : 0 < t) :
    ((peaks n w s t).card:ℝ) ≤ (t^2)⁻¹ := by
  classical
  rw [← one_div,le_div_iff₀ (by positivity)]
  have hh : ∑ _z ∈ peaks n w s t, t^2 ≤ ∑ z ∈ peaks n w s t, ‖coeff n w s z‖^2 :=
    sum_le_sum fun _ hz => pow_le_pow_left₀ ht.le (mem_filter.mp hz).2 2
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (peaks_budget hn hw s t)

theorem peak_cubes {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) (t : ℝ) :
    (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^3) ≤ 1 := by
  have h := peaks_budget hn hw s t
  refine le_trans (sum_le_sum ?_) h
  intro z hz
  have h₁ := (single_le_sum (f := fun z => ‖coeff n w s z‖^2)
    (fun _ _ => sq_nonneg _) hz).trans h
  have h₂ : ‖coeff n w s z‖ ≤ 1 := by nlinarith
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) h₂

theorem cutoff_loss {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) (t : ℝ) :
    (∑ z ∈ grid (100*n), ‖coeff n w s z‖^4) ≤ portion n w s t + t^2 := by
  classical
  have h (z : ℂ) : ‖coeff n w s z‖^4 ≤
      (if t ≤ ‖coeff n w s z‖ then ‖coeff n w s z‖^4 else 0) +
        t^2*‖coeff n w s z‖^2 := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i he
      rw [zero_add,show (4:ℕ) = 2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge he) 2) (sq_nonneg _)
  have hsum := sum_le_sum (s := grid (100*n)) (fun z _ => h z)
  rw [sum_add_distrib,← sum_filter,← mul_sum] at hsum
  exact hsum.trans (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (coeff_budget hn hw s)))

def retained (n : ℕ) (w : ℤ → ℝ) (t : ℝ) :=
  (∑ s ∈ range (100*n), portion n w s t) / ((100*n:ℕ):ℝ)

theorem cube_loss {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (t : ℝ) : cubeEnergy n w ≤ retained n w t + t^2 := by
  have h := sum_le_sum (s := range (100*n)) (fun s _ => cutoff_loss hn hw s t)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at h
  unfold cubeEnergy retained
  have hp : 0 < ((100*n:ℕ):ℝ) := by positivity
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ hp.ne']


def dualTerm (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (z : ℂ) (r : ℤ) :=
  w (cyclicRep n (r+s)) * (z^r*conj (coeff n w s z)).re * ‖coeff n w s z‖^2

def dual (n : ℕ) (w : ℤ → ℝ) (t : ℝ) (r : ℤ) :=
  (∑ s ∈ range (100*n), ∑ z ∈ peaks n w s t, dualTerm n w s z r) / ((100*n:ℕ):ℝ)

theorem dual_term_sum {n : ℕ} (hn : 0 < n) (w : ℤ → ℝ) (s : ℕ) (z : ℂ) :
    ∑ r ∈ side (2*n), w r * dualTerm n w s z r =
      ((100*n:ℕ):ℝ)*‖coeff n w s z‖^4 := by
  let m := 100*n
  let c := coeff n w s z
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by unfold m; omega)
  have h : (∑ r ∈ side (2*n), (derivative n w s r:ℂ)*z^r) = (m:ℂ)*c := by
    unfold c coeff shortFT
    change _ = (m:ℂ)*(_ / (m:ℂ))
    rw [mul_div_cancel₀ _ hp]
  have he : (∑ r ∈ side (2*n), derivative n w s r * (z^r * conj c).re) =
      (m:ℝ)*‖c‖^2 := by
    have h' := congrArg (fun a : ℂ => (a*conj c).re) h
    change ((∑ r ∈ side (2*n), (derivative n w s r:ℂ)*z^r)*conj c).re =
      ((m:ℂ)*c*conj c).re at h'
    rw [sum_mul,Complex.re_sum,mul_assoc (m:ℂ),Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at h'
    simp only [mul_assoc] at h'
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero] using h'
  calc
    _ = (∑ r ∈ side (2*n), derivative n w s r * (z^r * conj c).re) * ‖c‖^2 := by
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      unfold dualTerm derivative c
      ring
    _ = _ := by rw [he]; unfold m c; ring

theorem dual_sum {n : ℕ} (hn : 0 < n) (w : ℤ → ℝ) (t : ℝ) :
    ∑ r ∈ side (2*n), w r * dual n w t r =
      ((100*n:ℕ):ℝ)*retained n w t := by
  simp only [dual,retained,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm,portion,mul_sum]
  exact sum_congr rfl fun z _ => dual_term_sum hn w s z

theorem dual_test {n : ℕ} (hn : 0 < n) (a b c : Vec n) {D : ℝ}
    (hd : 0 < D) (t : ℝ) :
    mixedTest a b c (dual n (boundedFourth a b c D) t) =
      100*D*retained n (boundedFourth a b c D) t := by
  let w := boundedFourth a b c D
  have he (r : ℤ) : completion a b c r = D*w r := by
    unfold w boundedFourth
    rw [mul_inv_cancel_left₀ hd.ne']
  apply mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0)
  rw [completion_identity]
  simp_rw [he,mul_assoc D,← mul_sum]
  rw [dual_sum hn]
  push_cast
  unfold w
  ring


/- Two *unproved propositions*. The first specializes Q3. The second starts
   at the translated dual test of Q4 and runs through Q8. -/
def CubeGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ (a f c : Vec n) (w : ℤ → ℝ),
      Bounded a 1 → Bounded f 1 → Bounded c 1 →
      (∀ r, |w r| ≤ 1) → (∀ r ∉ side (2*n), w r = 0) →
      (((n:ℝ)^b)^10)⁻¹ ≤ |mixedTest a f c w| →
      (n:ℝ)^(-(8*10^9*b)) ≤ cubeEnergy n w

def RecoveryGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ a f c : Vec n, Small a → Bounded f 1 → Bounded c 1 →
      let D := (n:ℝ)^b
      let w := boundedFourth a f c D
      let t := (n:ℝ)^(-(10^11*b))
      (∀ r, |completion a f c r| ≤ D) →
      (∀ r, |w r| ≤ 1) → (∀ r ∉ side (2*n), w r = 0) →
      (∀ s, ((peaks n w s t).card:ℝ) ≤ (t^2)⁻¹) →
      (∀ s, (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^3) ≤ 1) →
      (n:ℝ)^(-(10^10*b)) ≤ mixedTest a f c (dual n w t) →
      ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-(10^48*b)) ≤ ⟪a, wave n p q r⟫

theorem retained_lower {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    {t J : ℝ} (ht : 2*t^2 ≤ J) (hJ : J ≤ cubeEnergy n w) :
    J ≤ 2 * retained n w t := by
  linarith only [ht,hJ,cube_loss hn hw t]

theorem inverse_from_cube (Q : CubeGoal) (R : RecoveryGoal) : InverseGoal := by
  apply inverse_by_symmetry
  intro b hb hb'
  have h₁ : (-(10^11*b))*(2:ℕ) < -(10^10*b) := by push_cast; linarith
  have h₂ : -(10^10*b) ≤ -(8*10^9*b) := by linarith
  filter_upwards [Q b hb hb',R b hb hb',signed_reduction hb,absorb 2 h₁,
    eventually_ge_atTop 1] with n hQ hR hs ht hn
  intro a c f g ha hc hf hg hl
  let D := (n:ℝ)^b
  let w := boundedFourth a f c D
  let t := (n:ℝ)^(-(10^11*b))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 1 ≤ D := Real.one_le_rpow hn' hb.le
  have hp : 0 < t := by unfold t; positivity
  obtain ⟨hw₀,ha',hw,hw',hh⟩ := hs a f c g ha hf hc hg hl
  have hcube := hQ _ _ _ _ ha' hf hc hw hw' (hh.trans (le_abs_self _))
  refine hR a f c ha hf hc hw₀ hw hw' (fun s => peak_count hn hw s hp)
    (fun s => peak_cubes hn hw s t) ?_
  rw [Real.rpow_mul_natCast (by positivity)] at ht
  have hJ := (Real.rpow_le_rpow_of_exponent_le hn' h₂).trans hcube
  have hL : (n:ℝ)^(-(10^10*b)) ≤ 2*retained n w t :=
    retained_lower hn hw ht hJ
  have hr : 0 ≤ retained n w t := by
    have h0 : (0:ℝ) ≤ (n:ℝ)^(-(10^10*b)) := by positivity
    linarith only [h0,hL]
  rw [dual_test hn _ _ _ (show 0 < D by linarith)]
  exact hL.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hr)

theorem power_from_cube (Q : CubeGoal) (R : RecoveryGoal) (B : ModelGoal) : Target :=
  power_bound (inverse_from_cube Q R) B


end IndependentPowerAudit
