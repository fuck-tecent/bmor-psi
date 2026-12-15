import Conjectures.Goldbach.PcDigitDiffProjection.Instance

namespace DigitCover.Rim
noncomputable section
open Finset
variable {l : ℕ} {C : ℝ} {D : ℕ → ℝ} {M N V R : Kernel}

theorem Safe.up (h : Safe l C D M N) {x : ℕ → ℝ}
    (hx : ∀ i ∈ range l, C*x i ≤ ∑ j ∈ range l, N i j * x j) :
    ∀ i ∈ range l, x i ≤ 0 := by
  intro u hu
  by_contra! hf
  obtain ⟨i,hi,hm⟩ := exists_max_image (range l) x ⟨u,hu⟩
  have he := (hx i hi).trans (sum_le_sum (s:=range l)
    (fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (h.nn i j)))
  rw [← sum_mul,h.degree i hi,sub_mul] at he
  linarith only [he, mul_pos (h.dp i hi) (hf.trans_le (hm u hu))]

theorem Safe.resolve (h : Safe l C D M N) (z : ℕ → ℝ) :
    ∃ x : ℕ → ℝ, ∀ i ∈ range l, C*x i - ∑ j ∈ range l, M i j*x j = z i := by
  let L : (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ) :=
    { toFun := fun x i => C*x i - ∑ j : Fin l, M i j*x j
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply,mul_add,sum_add_distrib]
        ring
      map_smul' := by
        intro a x
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_sum]
        simp_rw [mul_left_comm a]
        }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    let x (i : ℕ) : ℝ := if h : i<l then y ⟨i,h⟩ else 0
    have hm : ∀ i ∈ range l, C*|x i| ≤ ∑ j ∈ range l, N i j * |x j| := by
      intro i hi
      rw [mem_range] at hi
      have ha := congrFun hy ⟨i,hi⟩
      change C*y ⟨i,hi⟩ - ∑ j : Fin l, M i j*y j = 0 at ha
      rw [← Fin.sum_univ_eq_sum_range,← abs_of_pos h.pos,← abs_mul]
      simp only [x,dif_pos hi,dif_pos (Fin.isLt _),sub_eq_zero.mp ha]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h.bound _ _) (abs_nonneg _))
    funext i
    have hs := h.up (x:=fun j => |x j|) hm i (mem_range.mpr i.isLt)
    simpa [x,i.isLt] using hs
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective hi (fun i => z i)
  refine ⟨fun i => if h : i < l then f ⟨i,h⟩ else 0,fun i hi => ?_⟩
  rw [mem_range] at hi
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dif_pos hi,dif_pos (Fin.isLt _)]
  exact congrFun hf ⟨i,hi⟩

def Exact (l : ℕ) (C : ℝ) (M V : Kernel) :=
  ∀ i ∈ range l, ∀ j ∈ range l, C*V i j - ∑ k ∈ range l, M i k*V k j = chk (i=j)

theorem Safe.invert (h : Safe l C D M N) : ∃ V, sym V ∧ Exact l C M V := by
  choose X hx using fun j : ℕ => h.resolve (fun i => chk (i=j))
  have ht (i : ℕ) (hi : i ∈ range l) (j : ℕ) :
      (∑ u ∈ range l, (C*X i u - ∑ k ∈ range l, M u k * X i k) * X j u) = X j i := by
    rw [sum_congr rfl (fun u hu => congrArg (· * X j u) (hx i u hu))]
    simp [chk,ite_mul,hi]
  have hs (i : ℕ) (hi : i ∈ range l) (j : ℕ) (hj : j ∈ range l) : X i j = X j i := by
    rw [← ht i hi j,← ht j hj i]
    simp only [sub_mul,sum_sub_distrib,sum_mul]
    congr 1
    · exact sum_congr rfl fun u _ => by ring
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun k _ => by rw [h.sm u k]; ring
  refine ⟨fun i j => if i ∈ range l ∧ j ∈ range l then X j i else 0,?_,?_⟩
  · intro i j
    dsimp only
    split_ifs with a b b
    · exact hs j a.2 i a.1
    · exact False.elim (b ⟨a.2,a.1⟩)
    · exact False.elim (a ⟨b.2,b.1⟩)
    rfl
  intro i hi j hj
  simp only [if_pos (And.intro hi hj)]
  rw [← hx j i hi]
  congr 1
  exact sum_congr rfl fun k hk => by rw [if_pos (And.intro hk hj)]

def Over (l : ℕ) (C : ℝ) (N R : Kernel) :=
  ∀ i ∈ range l, ∀ j ∈ range l, chk (i=j) ≤ C*R i j - ∑ k ∈ range l, N i k*R k j

theorem Safe.compare (h : Safe l C D M N) (he : Exact l C M V) (ho : Over l C N R)
    (i : ℕ) (hi : i ∈ range l) (j : ℕ) (hj : j ∈ range l) : |V i j| ≤ R i j := by
  apply sub_nonpos.mp
  refine h.up (x:=fun k => |V k j|-R k j) (fun k hk => ?_) i hi
  have ha := sub_eq_iff_eq_add.mp (he k hk j hj)
  have hb : |∑ t ∈ range l, M k t*V t j| ≤ ∑ t ∈ range l, N k t * |V t j| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h.bound _ _) (abs_nonneg _))
  have hc := abs_add_le (chk (k=j)) (∑ t ∈ range l, M k t*V t j)
  rw [← ha,abs_mul,abs_of_pos h.pos,abs_of_nonneg (chk_nn _)] at hc
  simp only [mul_sub,sum_sub_distrib]
  linarith only [ho k hk j hj,hb,hc]

theorem Exact.act_eq (he : Exact l C M V) (f : ℕ → ℂ) (i : ℕ) (hi : i ∈ range l) :
    delta C (act l V f) (act l M (act l V f)) i = f i := by
  simp only [delta,act,mul_sum]
  rw [sum_comm (s:=range l) (t:=range l) (f:=fun j k => (M i j:ℂ)*((V j k:ℂ)*f k)),
    ← sum_sub_distrib]
  simp only [← mul_assoc,← sum_mul,← sub_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,← Complex.ofReal_sub]
  rw [sum_congr rfl (fun j hj => congrArg (fun a : ℝ => (a:ℂ)*f j) (he i hi j hj))]
  simp [chk,apply_ite Complex.ofReal,ite_mul,hi]

theorem Exact.dot_eq (he : Exact l C M V) (f q : ℕ → ℂ) :
    C*dot l (act l V f) q - dot l (act l M (act l V f)) q = dot l f q := by
  rw [← dot_delta]
  exact sum_congr rfl fun i hi => by rw [he.act_eq f i hi]

theorem Safe.lower (h : Safe l C D M N) (he : Exact l C M V) (q f : ℕ → ℂ) :
    2*dot l f q - (C*dot l q q - form l M q) ≤ form l V f := by
  let u := act l V f
  have ha : 0 ≤ ∑ i ∈ range l, D i * ‖delta 1 q u i‖^2 :=
    sum_nonneg fun i hi => mul_nonneg (h.dp i hi).le (sq_nonneg _)
  have hh := (le_abs_self _).trans (h.adj_bound (delta 1 q u))
  rw [delta_eq,delta_form h.sm] at hh
  have hq := he.dot_eq f q
  have hu := he.dot_eq f u
  rw [dot_comm l f u] at hu
  change _ ≤ dot l u f
  change C*dot l u q - dot l (act l M u) q = _ at hq
  change C*dot l u u - dot l (act l M u) u = _ at hu
  unfold form at *
  linarith only [ha,hh,hq,hu]

theorem Safe.zero (h : Safe l C D M N) (he : Exact l C M V) (f : ℕ → ℂ) :
    0 ≤ form l V f := by
  simpa [dot,form_eq,br] using h.lower he (fun _ => 0) f

theorem Safe.full (h : Safe l C D M N) (he : Exact l C M V) (f : ℕ → ℂ) (hv : form l V f = 0)
    (i : ℕ) (hi : i ∈ range l) : f i = 0 := by
  let u := act l V f
  have hn := (le_abs_self _).trans (h.adj_bound u)
  have hu := he.dot_eq f u
  rw [dot_comm l f u] at hu
  change dot l u f = 0 at hv
  change C*dot l u u - form l M u = _ at hu
  have hh : ∑ j ∈ range l, D j * ‖u j‖^2 = 0 := by
    apply le_antisymm (by linarith only [hn,hu,hv])
    exact sum_nonneg fun j hj => mul_nonneg (h.dp j hj).le (sq_nonneg _)
  have hz (j : ℕ) (hj : j ∈ range l) : u j = 0 := by
    have heq := (sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (h.dp k hk).le (sq_nonneg ‖u k‖))).mp hh j hj
    simpa [(h.dp j hj).ne'] using heq
  rw [← he.act_eq f i hi]
  change C*u i - act l M u i = 0
  rw [hz i hi,mul_zero,act,sum_eq_zero (fun j hj => by rw [hz j hj,mul_zero]),sub_zero]

end
end DigitCover.Rim

namespace DigitCover.Rim.Guide
open Finset Abacus
structure Card where
  s : Spec
  l : ℕ
  raw : ℕ
  pad : ℕ
def scale := 2^27
def slot (l w x i j : ℕ) := (x >>> (w*(l*i+j))) % 2^w
def view (a : Card) (i j : ℕ) := slot a.l 32 a.raw (min i j) (max i j)
def fee (a : Card) (i j : ℕ) := slot a.l 16 a.pad i j
def side (l i k : ℕ) (f : ℕ → ℕ) :=
  (if i+k < l then f (i+k) else 0)+(if k ≤ i then f (i-k) else 0)
def edge (l i k g : ℕ) (f : ℕ → ℕ) :=
  side l i k f + side l i (l+g-k) f +
  2*((if i < k then 1 else 0)+(if l-1-i < k then 1 else 0))*f i
def link (a : Card) (i : ℕ) (f : ℕ → ℕ) :=
  codeSum (fun k => a.s.u k * edge a.l i (k+1) a.s.gap f) a.s.n
def row (a : Card) (i T : ℕ) := codeSum (fun j => view a i j*T^j) a.l
def memo (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | n+1 => fun i => if i=n then f n else memo f n i

theorem memo_eq (f : ℕ → ℕ) (n : ℕ) : memo f n = f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [memo,ih]
    dsimp only
    split <;> simp_all

def bill (a : Card) (i T : ℕ) := 1000*scale*T^i + codeSum (fun j => fee a i j*T^j) a.l +
  link a i (memo (fun k => row a k T) a.l)
def radix := 2^64
def ok (a : Card) (i : ℕ) :=
  decide (a.s.base * row a i 1 < radix-1) &&
  decide (bill a i 1 < radix-1) &&
  decide (a.s.base * row a i radix = bill a i radix) &&
  decide (row a i 1 ≤ 2*view a i i)
def all (a : Card) : ℕ → Bool
  | 0 => true
  | n+1 => ok a n && all a n
def passes (a : Card) := decide (codeSum a.s.u a.s.n ≤ 249) &&
  decide (2*a.s.n ≤ a.l) && all a a.l

noncomputable section
variable {l i j n : ℕ} {a : Card}
theorem side_eq (hi : i ∈ range l) (k : ℕ) (f : ℕ → ℕ) :
    (side l i k f:ℝ) = ∑ j ∈ range l, hop k i j * f j := by
  rw [mem_range] at hi
  simp only [hop,chk,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,
    mem_range,side,Nat.cast_add,Nat.cast_ite,Nat.cast_zero]
  by_cases hk : k ≤ i
  · simp only [show ∀ j : ℕ, j+k=i ↔ j=i-k by intro; omega,sum_ite_eq',mem_range,
      if_pos (by omega : i-k<l),if_pos hk]
  simp only [show ∀ j : ℕ, j+k≠i by intro; omega,ite_false,sum_const_zero,if_neg hk]

theorem edge_eq (hi : i ∈ range l) (k g : ℕ) (f : ℕ → ℕ) :
    (edge l i k g f:ℝ) = ∑ j ∈ range l, arc l k g 1 i j * f j := by
  simp only [edge,Nat.cast_add,Nat.cast_mul,side_eq hi,arc,one_mul,add_mul,sum_add_distrib,
    ← mul_assoc]
  simp [tail,chk,ite_mul,mul_ite,hi,← mul_assoc]
  <;> ring

theorem link_eq (hi : i ∈ range a.l) (f : ℕ → ℕ) :
    (link a i f:ℝ) = 1000 * ∑ j ∈ range a.l, a.s.edges a.l 1 i j * f j := by
  simp only [link,cs_def,Nat.cast_sum,Nat.cast_mul,edge_eq hi,Spec.edges,Spec.v,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

def term (a : Card) (i j : ℕ) :=
  (if i=j then 1000*scale else 0) + fee a i j + link a i (fun k => view a k j)

theorem bill_eq (hi : i ∈ range a.l) (T : ℕ) :
    bill a i T = ∑ j ∈ range a.l, term a i j*T^j := by
  simp only [bill,memo_eq,term,cs_def,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,hi,ite_true]
  congr 1
  apply Nat.cast_injective (R:=ℝ)
  simp only [Nat.cast_sum,Nat.cast_mul,link_eq hi,row,cs_def,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem unique {f g : ℕ → ℕ} (hf : ∑ i ∈ range l, f i < radix-1)
    (hg : ∑ i ∈ range l, g i < radix-1)
    (he : ∑ i ∈ range l, f i*radix^i = ∑ i ∈ range l, g i*radix^i)
    (hj : j ∈ range l) : f j = g j := by
  have hh (k : ℕ) : ∑ i ∈ range l with i < k, f i = ∑ i ∈ range l with i < k, g i := by
    rw [← only_low (range l) f (fun i => i) hf k,← only_low (range l) g (fun i => i) hg k]
    exact congrArg (fun x => low radix x k) he
  have step (u : ℕ → ℕ) :
      ∑ i ∈ range l with i < j+1, u i = (∑ i ∈ range l with i < j, u i) + u j := by
    rw [sum_filter,sum_filter,← sum_ite_eq_of_mem (range l) j u hj,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  have h := hh (j+1)
  rw [step,step,hh j] at h
  exact Nat.add_left_cancel h

theorem specified (hp : passes a = true) : a.s.Fit a.l ∧ ∀ i ∈ range a.l, ok a i = true := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine ⟨⟨hp.1.1,hp.1.2⟩,?_⟩
  suffices ∀ n, all a n = true → ∀ i ∈ range n, ok a i = true from this _ hp.2
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [all,Bool.and_eq_true]
    rintro ⟨hn,hm⟩ i hi
    rw [mem_range_succ_iff] at hi
    rcases hi.eq_or_lt with h|h
    · exact h.symm ▸ hn
    exact ih hm i (mem_range.mpr h)

theorem coeff (hi : i ∈ range a.l) (hk : ok a i = true) (hj : j ∈ range a.l) :
    a.s.base * view a i j = term a i j := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,row,bill_eq hi,cs_def,one_pow,mul_one] at hk
  apply unique (f:=fun j => a.s.base * view a i j) (g:=term a i) _ hk.1.1.2 _ hj
  · rw [← mul_sum]; exact hk.1.1.1
  simp only [mul_assoc,← mul_sum]
  exact hk.1.2

def table (a : Card) : Kernel := fun i j => (view a i j:ℝ)/scale

theorem upper (hp : passes a = true) : Over a.l a.s.C (a.s.edges a.l 1) (table a) := by
  intro i hi j hj
  have hh := congrArg (Nat.cast (R:=ℝ)) (coeff hi ((specified hp).2 i hi) hj)
  simp only [term,Nat.cast_add,Nat.cast_mul,link_eq hi,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_ofNat] at hh
  unfold Spec.C table chk
  have hs : 0 < (scale:ℝ) := by unfold scale; positivity
  simp only [← mul_div_assoc,← sum_div]
  rw [← sub_div]
  split_ifs at * <;> field_simp <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) (fee a i j)]

theorem table_sym (a : Card) : sym (table a) := by
  intro i j
  rw [table,table,view,view,min_comm i j,max_comm i j]

theorem table_nn (a : Card) (i j : ℕ) : 0 ≤ table a i j := by unfold table; positivity

theorem table_good (hp : passes a = true) (f : ℕ → ℂ) :
    0 ≤ form a.l (table a) f := by
  let w (i : ℕ) := ‖f i‖^2
  let Z (i j : ℕ) := (w j+w i)/2
  have hmain (i : ℕ) (hi : i ∈ range a.l) :
      0 ≤ ∑ j ∈ range a.l, table a i j * (br (f j) (f i) + Z i j) -
        ∑ j ∈ range a.l, table a i j * w i := by
    have hk := (specified hp).2 i hi
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,row,cs_def,one_pow,mul_one] at hk
    have hd : ∑ j ∈ range a.l, table a i j ≤ 2 * table a i i := by
      simp only [table,← sum_div,← mul_div_assoc,← Nat.cast_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hk.2
    apply sub_nonneg.mpr
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
    apply le_trans _ (single_le_sum (f:=fun j => table a i j * (br (f j) (f i)+Z i j))
      (fun j _ => mul_nonneg (table_nn ..)
        (by unfold Z w; linarith only [neg_le_abs (br (f j) (f i)),br_le (f j) (f i)])) hi)
    rw [br_sq]; unfold Z w; exact le_of_eq (by ring)
  have he : (∑ i ∈ range a.l, ∑ j ∈ range a.l, table a i j * w j) =
      ∑ i ∈ range a.l, ∑ j ∈ range a.l, table a i j * w i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [table_sym a i j]
  have hh := sum_nonneg hmain
  simp only [Z,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div,sum_sub_distrib,he] at hh
  rw [form_eq]
  linarith only [hh]
end
end DigitCover.Rim.Guide

namespace DigitCover.Rim.Guide
open Finset Abacus
open scoped ComplexConjugate
variable {T b r n c m : ℕ} {H : ℂ → ℂ} {a : Card}

theorem around (hb : 0 < b) (i j : ℕ) :
    root b i^j = root b i^(j % b) := by
  conv => lhs; rw [← Nat.mod_add_div j b,pow_add,pow_mul,root_order hb,one_pow,mul_one]

theorem folded_tally (hb : 0 < b) (hc : Encoded T r n c H) (hn : n < T-1) :
    (∑ j ∈ range b, H (root b j)).re ≤
      b * (charge T (r % b) n (c % (T^b-1)) b:ℝ) := by
  obtain ⟨ι,S,w,f,rfl,rfl,h⟩ := hc
  let g : ι → ℕ := fun i => f i % b
  have hp : 1 < T := by omega
  have hm : (∑ i ∈ S, w i*T^f i) % (T^b-1) = ∑ i ∈ S, w i*T^g i := by
    have he : (∑ i ∈ S, w i*T^f i) ≡ (∑ i ∈ S, w i*T^g i) [MOD T^b-1] := by
      apply Nat.ModEq.sum
      intro i _
      apply Nat.ModEq.mul_left
      conv => lhs; rw [← Nat.mod_add_div (f i) b,pow_add,pow_mul]
      simpa only [one_pow,mul_one,g] using
        ((Nat.modEq_sub (one_le_pow₀ hp.le : 1 ≤ T^b)).pow (f i / b)).mul_left (T^g i)
    apply Eq.trans he
    apply Nat.mod_eq_of_lt
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have hu : ∑ i ∈ S, w i*T^g i ≤ (∑ i ∈ S, w i)*T^d := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_lt_succ (Nat.mod_lt _ hb)))
    have hh := Nat.mul_le_mul_right (T^d) (show (∑ i ∈ S, w i)+2 ≤ T by omega)
    rw [Nat.add_mul] at hh
    rw [pow_succ']
    have : 0 < T^d := by positivity
    omega
  have he (j : ℕ) : H (root b j) = ∑ i ∈ S, w i * tone b j ((g i:ℤ)-(r % b:ℕ)) := by
    simp only [← test_root,← mul_assoc,← sum_mul,g,← around hb,h _ (show ‖root b j‖ = 1 from e_norm' _)]
    rw [mul_right_comm,Complex.mul_conj',norm_pow,show ‖root b j‖ = 1 from e_norm' _]
    norm_num
  simp_rw [he]
  rw [sum_comm,Complex.re_sum,hm,sum_all S w g hn,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun i _ => counted hb le_rfl _ _ _

def poly (a : Card) (T : ℕ) :=
  codeSum (fun i => codeSum (fun j => view a i j*T^(2*(a.l-i+j))) a.l) a.l
def big := 2^700
def due (a : Card) (b : ℕ) :=
  charge big ((2*a.l*17) % b) ((poly a 1)^17) ((poly a big)^17 % (big^b-1)) b
def permit (a : Card) (b m : ℕ) :=
  decide ((poly a 1)^17 < big-1) &&
  decide ((b^17 * due a b)^29*b^15 ≤ (m*(a.l*scale))^493)

noncomputable section
def wave (a : Card) (z : ℂ) :=
  ∑ i ∈ range a.l, ∑ j ∈ range a.l, (view a i j:ℂ)*((z^2)^j * conj ((z^2)^i))

theorem packed_wave (a : Card) (T : ℕ) : Encoded T (2*a.l) (poly a 1) (poly a T) (wave a) := by
  refine ⟨ℕ × ℕ,range a.l ×ˢ range a.l,fun p => view a p.1 p.2,fun p => 2*(a.l-p.1+p.2),
    by simp [sum_product,poly,cs_def],by simp [sum_product,poly,cs_def],?_⟩
  intro z hz
  simp only [wave,sum_product,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  have he : z^(2*a.l) = z^(2*(a.l-i))*(z^2)^i := by
    rw [← pow_mul,← pow_add,← Nat.left_distrib,Nat.sub_add_cancel (mem_range.mp hi).le]
  have ht := Complex.mul_conj' ((z^2)^i)
  rw [norm_pow,norm_pow,hz] at ht
  norm_num at ht
  rw [he,Nat.left_distrib,pow_add,pow_mul z 2 j,map_pow,map_pow]
  linear_combination -(view a i j:ℂ) * z^(2*(a.l-i)) * (z^2)^j * ht

theorem wave_eq {z : ℂ} {f : ℕ → ℂ} (hg : Path.Geometric f (z^2)) :
    wave a z = ((scale:ℂ) * ↑(form a.l (table a) f)) := by
  have he (i j : ℕ) : (z^2)^j * conj ((z^2)^i) = f j * conj (f i) := by
    have hh (k : ℕ) : f k = f 0*(z^2)^k := by simpa using Plan.advance hg 0 k
    have ht := Complex.mul_conj' (f 0)
    rw [hg.mag] at ht
    norm_num at ht
    rw [hh j,hh i,map_mul,mul_mul_mul_comm,ht,one_mul]
  let F (i j : ℕ) := (view a i j:ℂ)*(f j * conj (f i))
  have ha : wave a z = ∑ i ∈ range a.l, ∑ j ∈ range a.l, F i j := by
    simp only [wave,F,he]
  have hb : wave a z = ∑ i ∈ range a.l, ∑ j ∈ range a.l, conj (F i j) := by
    rw [ha,sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [F,view,map_mul,map_natCast,starRingEnd_self_apply,min_comm j i,max_comm j i]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul,ha,← ha,hb]
  conv => lhs; lhs; rw [← hb,ha]
  rw [← sum_add_distrib,form_eq]
  simp only [Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hs : (scale:ℂ) ≠ 0 := by norm_num [scale]
  rw [Complex.add_conj]
  simp only [F,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,table,br]
  push_cast
  field_simp

theorem pay (hp : permit a b m = true) (hb : 0 < b) :
    (b:ℝ)^17 * (b*due a b:ℝ) ≤
      (m:ℝ)^17 * (b:ℝ)^(14/29:ℝ) * ((a.l*scale:ℕ):ℝ)^17 := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq] at hp
  have h : ((b:ℝ)^17*due a b)^29 * (b:ℝ)^15 ≤ ((m:ℝ)*((a.l*scale:ℕ):ℝ))^493 := by
    exact_mod_cast hp.2
  have hb' : (0:ℝ) < b := by positivity
  have hv : ((b:ℝ)^17*due a b)*(b:ℝ)^(15/29:ℝ) ≤ ((m:ℝ)*((a.l*scale:ℕ):ℝ))^17 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 29 ≠ 0)).mp
    rw [mul_pow,← Real.rpow_mul_natCast hb'.le,show (15/29:ℝ)*↑(29:ℕ)=↑(15:ℕ) by norm_num,
      Real.rpow_natCast,← pow_mul]
    exact h
  have h' := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hb'.le (14/29:ℝ))
  rw [mul_assoc _ ((b:ℝ)^(15/29:ℝ)),← Real.rpow_add hb',show (15/29:ℝ)+14/29=1 by norm_num,
    Real.rpow_one,mul_pow] at h'
  exact le_trans (le_of_eq (by ring)) (h'.trans_eq (by ring))

theorem price {p : Site} (hp : permit a b p.m = true) (hb : 0 < b) (hl : 0 < a.l)
    (r : ℕ) :
    (b:ℝ)^17 * (∑ i ∈ range b, (form a.l (table a) (Strip.series p b 2 i r) /
      (a.l:ℝ))^17) ≤ (p.m:ℝ)^17 * (b:ℝ)^(14/29:ℝ) := by
  have h := folded_tally hb ((packed_wave a big).pow 17)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1)
  change (∑ i ∈ range b, (wave a (root b i))^17).re ≤ (b:ℝ)*due a b at h
  simp_rw [fun i => wave_eq (a:=a) (root_geom hb p i r)] at h
  simp only [mul_pow,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.ofReal_re,← mul_sum] at h
  apply le_of_mul_le_mul_right _ (show 0 < ((a.l*scale:ℕ):ℝ)^17 by
    unfold scale; positivity)
  apply le_trans _ (pay hp hb)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b:ℝ)^17))
  simp only [div_pow,← sum_div,Nat.cast_mul,mul_pow]
  have hl' : (a.l:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

end
end DigitCover.Rim.Guide

namespace DigitCover.Rim.Guide
noncomputable section
open Finset Strip Abacus Abacus.Plan
open scoped ComplexConjugate
variable {s : Spec} {p : Site} {b r l t u : ℕ} {V : Kernel} {a : Card}
theorem live (h : s.Fit l) (hx : Exact l s.C (s.edges l (-1)) V) (ht : t ≤ u) (hu : u ≤ l)
    (hg : t = 0 ∨ l ≤ u ∨ t+s.gap = u) (f : ℕ → ℂ) :
    Path.cut l t u f ≤ form l V f := by
  let q := signal t u (mean (range t) f) (mean (Ico u l) f)
  have hp : dot l q q = Path.cut l t u f := by
    rw [dot_self]
    unfold q
    rw [two_parts ht hu _ _ (fun _ z => ‖z‖^2) (by simp),sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,(mean_pair _ _).2,(mean_pair _ _).2,Path.cut]
  have hf : dot l f q = Path.cut l t u f := by
    unfold dot q br
    rw [← Complex.re_sum,two_parts ht hu _ _ (fun j z => f j * conj z) (by simp),Complex.add_re,
      (mean_pair _ _).1,(mean_pair _ _).1,Path.cut]
  have he : s.C*dot l q q - form l (s.edges l (-1)) q ≤ dot l q q := Spec.contact h ht hu hg _ _
  exact le_trans (by rw [hf]; linarith only [hp,he]) ((Spec.ready h).lower hx q f)

structure Meets (A B : Layer) (p : Site) (b r : ℕ) : Prop where
  full : ∀ f : ℕ → ℂ,
    (∀ k ∈ range A.slots, (∑ i ∈ range (len 2 r p.m), f i * A.col i k) = 0) →
    ∀ i ∈ range (len 2 r p.m), f i = 0
  abs : ∀ i ∈ range (len 2 r p.m), ∀ j ∈ range (len 2 r p.m),
    ‖A.entry i j‖ ≤ ‖B.entry i j‖
  pos : ∀ i ∈ range (len 2 r p.m), ∀ j ∈ range (len 2 r p.m),
    B.entry i j = (‖B.entry i j‖:ℂ)
  ctl : ∀ j (f : ℕ → ℂ), Path.cut (len 2 r p.m) (lo p.m 2 r j) (hi p.m b 2 r j) f ≤
      A.cost (len 2 r p.m) f
  price : (b:ℝ)^17 *
      (∑ i ∈ range b, (B.cost (len 2 r p.m) (series p b 2 i r) / (len 2 r p.m:ℝ))^17) ≤
        (p.m:ℝ)^17 * (b:ℝ)^(14/29:ℝ)


def Success (b m r : ℕ) := ∃ a : Card, a.l = len 2 r m ∧ m+2*a.s.gap = b ∧
  passes a = true ∧ permit a b m = true

theorem layers (hp : Regular p b 2) (hr : r ∈ range 2)
    (hs : Success b p.m r) : ∃ A B, Meets A B p b r := by
  obtain ⟨a,hl,hg,ht,hc⟩ := hs
  have hfit := (specified ht).1
  have hh := Spec.ready hfit
  obtain ⟨V,hsym,he⟩ := hh.invert
  obtain ⟨A⟩ := rows_exist hsym (hh.zero he)
  obtain ⟨B⟩ := rows_exist (table_sym a) (table_good ht)
  refine ⟨wrap A,wrap B,?_,?_,?_,?_,?_⟩
  · intro f hf i hi
    rw [← hl] at hi
    apply hh.full he f _ i hi
    rw [← A.total]
    rw [← hl] at hf
    simp only [wrap] at hf
    exact sum_eq_zero (fun k hk => by rw [hf k hk]; simp)
  · intro i hi j hj
    rw [← hl] at hi hj
    simp only [Layer.entry,wrap,A.eq i hi j hj,B.eq i hi j hj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (table_nn a i j)]
    exact hh.compare he (upper ht) i hi j hj
  · intro i hi j hj
    rw [← hl] at hi hj
    simp only [Layer.entry,wrap,B.eq i hi j hj,Complex.norm_real,Real.norm_of_nonneg (table_nn a i j)]
  · intro j f
    obtain ⟨ht,hu,_⟩ := bounds hp hr j
    rw [Layer.cost,wrap,← hl,A.total]
    apply live hfit he ht (by omega)
    rw [mem_range] at hr
    unfold lo hi len
    unfold len at hl
    omega
  have hlp : 0 < len 2 r p.m := lt_of_lt_of_le (by decide) (len_lo hp hr)
  rw [← hl] at hlp ⊢
  simp only [Layer.cost,wrap,B.total]
  exact price hc (lt_of_lt_of_le (by decide) hp.size) hlp r

def issued := ∀ b : ℕ, 141 ≤ b → b < 165 → Odd b →
  ∀ m : ℕ, m = b-2 ∨ m = b → ∀ r ∈ range 2, Success b m r

theorem both (hx : issued) (hp : Regular p b 2) (ho : Odd b) (hl : 141 ≤ b) (ht : b < 165)
    (hm : p.m = b-2 ∨ p.m = b) :
    ∃ A B : ℕ → Layer, ∀ r ∈ range 2, Meets (A r) (B r) p b r := by
  have he (r : ℕ) : ∃ A B, r ∈ range 2 → Meets A B p b r := by
    by_cases hr : r ∈ range 2
    · obtain ⟨A,B,h⟩ := layers hp hr (hx b hl ht ho p.m hm r hr)
      exact ⟨A,B,fun _ => h⟩
    exact ⟨⟨0,0⟩,⟨0,0⟩,fun h => (hr h).elim⟩
  choose A B h using he
  exact ⟨A,B,h⟩

variable {x y : ℕ} {A B : ℕ → Layer}
def valid (A B : ℕ → Layer) (p : Site) (b : ℕ) :=
  ∀ r ∈ range 2, Meets (A r) (B r) p b r

theorem bank_full (hp : Regular p b 2) (hs : valid A B p b) : Frame.full (bank p A) := by
  intro f hf y hy
  obtain ⟨hr,hi,he⟩ := coord hp hy
  have hu := (hs _ hr).full (fun j => f (pt p 2 (which p 2 y) j))
    (fun k hk => (bank_row hp A f hr k).symm.trans
      (hf ⟨_,k⟩ (mem_sigma.mpr ⟨hr,hk⟩))) (pos p 2 y) hi
  rwa [he] at hu

theorem bank_gram (hp : Regular p b 2) (hs : valid A B p b) : positiveGram (bank p B) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  rw [bank_entry hp B hx]
  split
  · rename_i he
    have hy' := (coord hp hy).2.1
    rw [he] at hy'
    exact (hs _ (coord hp hx).1).pos _ (coord hp hx).2.1 _ hy'
  simp

theorem bank_abs (hp : Regular p b 2) (hs : valid A B p b) :
    ∀ t ∈ p.right ×ˢ p.right, ‖gram (bank p A).outputs (bank p A).coef t‖ ≤
      ‖gram (bank p B).outputs (bank p B).coef t‖ := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  rw [bank_entry hp A hx,bank_entry hp B hx]
  split
  · rename_i he
    have hy' := (coord hp hy).2.1
    rw [he] at hy'
    exact (hs _ (coord hp hx).1).abs _ (coord hp hx).2.1 _ hy'
  exact le_rfl

theorem bank_control (hp : Regular p b 2) (hs : valid A B p b) (j : ℕ) :
    Frame.controls (bank p A) p 2 (Frame.group p b 2 j) := by
  intro f
  apply le_trans (b:=∑ t ∈ range 2 ×ˢ (univ : Finset Bool), score p b 2 j f t)
  · apply sum_le_sum_of_injOn (index p 2) (index_inj hp j)
    · exact image_subset_iff.mpr fun z hz => mem_product.mpr
        ⟨sid_mem hp (mem_filter.mp hz).1,mem_univ _⟩
    · exact fun z hz => (cell_eq hp hz f).le
    · intro t _ _
      unfold score Path.cell
      positivity
  rw [bank_total hp,sum_product]
  apply sum_le_sum
  intro r hr
  simpa only [Fintype.sum_bool,score,sector,ite_true,Bool.false_eq_true,ite_false,
    Path.cut,add_comm] using (hs r hr).ctl j (fun i => f (pt p 2 r i))

theorem bank_line (hp : Regular p b 2) (B : ℕ → Layer) (i : ℕ) :
    (∑ k ∈ (bank p B).outputs, ‖∑ y ∈ p.right, tone b i y * (bank p B).coef y k‖^2)^17 ≤
      (p.m:ℝ)^16 * ∑ r ∈ range 2, (len 2 r p.m:ℝ) * (amount p b B r i)^17 := by
  change (∑ k ∈ (bank p B).outputs, ‖Frame.row (bank p B) (fun y => tone b i y) k‖^2)^17 ≤ _
  rw [bank_total hp]
  have he (r : ℕ) (hr : r ∈ range 2) :
      (B r).cost (len 2 r p.m) (series p b 2 i r) = (len 2 r p.m:ℝ) * amount p b B r i := by
    have hl : 0 < len 2 r p.m := lt_of_lt_of_le (by decide) (len_lo hp hr)
    rw [amount,mul_div_cancel₀ _ (by positivity : (len 2 r p.m:ℝ) ≠ 0)]
  have hh := mean_pow_bound (range 2) (fun r => (len 2 r p.m:ℝ)) (fun r => amount p b B r i)
    (by intros; positivity) (by intros; unfold amount Layer.cost; positivity) 16
  rw [← Nat.cast_sum,Strip.widths hp] at hh
  rw [← sum_congr rfl he] at hh
  exact hh

theorem bank_price (hp : Regular p b 2) (hs : valid A B p b) :
    (b:ℝ)^17 * testPrice b 17 (bank p B) ≤
      ((p.left.card:ℝ)*p.right.card)^17 * (b:ℝ)^(14/29:ℝ) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range b) fun i _ => bank_line hp B i) (by positivity : (0:ℝ) ≤ (b:ℝ)^17))
  rw [← mul_sum,sum_comm,mul_left_comm]
  apply le_trans (b:=(p.m:ℝ)^16 * ∑ r ∈ range 2, (len 2 r p.m:ℝ) *
      ((p.m:ℝ)^17 * (b:ℝ)^(14/29:ℝ)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs r hr).price (by positivity)
  simp only [Site.left,Site.right,ite_eq_right hp.free,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [← sum_mul,← Nat.cast_sum,Strip.widths hp]
  exact le_of_eq (by ring)

theorem get (hx : issued) (hp : Regular p b 2) (ho : Odd b) (hl : 141 ≤ b) (ht : b < 165)
    (hm : p.m = b-2 ∨ p.m = b) :
    ∃ c : Channel Slot, c.Admissible p b 2 17 ∧ Fine.tariff b 17 c p := by
  obtain ⟨A,B,hs⟩ := both hx hp ho hl ht hm
  exact transfer (by omega) (by decide) hp.good hp.free (bank p A) (bank p B) rfl rfl
    rfl rfl (bank_abs hp hs) (bank_full hp hs) (bank_gram hp hs)
    (fun j _ => bank_control hp hs j) (bank_price hp hs)

end
end DigitCover.Rim.Guide
