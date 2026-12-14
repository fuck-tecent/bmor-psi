import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestSample

/-!
Scale-adaptive improvement of CrestHigh, CrestLoom and CrestSample.
At broad-parent width R, use m≤ J fine slices and local threshold Jr/m.
The true edge fee contains R/m⁴, not just 8/m⁴. It stays within the
old budget when R·J⁴ ≤ 8m⁴; this permits smaller m near the terminal width.
The final estimate, including the pruning threshold, remains unchanged.
-/

/- CrestProfile2 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

variable {ι : Type*} {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i i' k l n : ℕ}

variable {K m : ℕ} {h H : ℝ}

structure Aligned (R h r : ℝ) (m J : ℕ) : Prop where
  positive : 0< m
  below : m≤ J
  flat : R*(J:ℝ)^4≤ 8*(m:ℝ)^4
  height : m*h=J*r

structure Profile (A V ε r : ℝ) (J K : ℕ) : Prop where
  tall : 0< r
  pieces : 0< J
  area : 10^11*A ≤ J*r^2
  length : 1≤ V*stepWidth K
  choose : ∀ R,stepWidth K≤ R → R≤ 8 → ∃ m : ℕ,0< m ∧ m≤ J ∧ R*(J:ℝ)^4≤ 8*(m:ℝ)^4 ∧
    ε*m^3≤ R^3 ∧ (m:ℝ)^3≤ V*R

theorem Profile.split (ht : 0< r) (hm : 0< m) (hl : m≤ J)
    (ha : 10^11*A≤ J*r^2) (hv : 1≤ V) (hw : 0≤ H)
    (he : ε*J^3≤ H^3) (hr : (J:ℝ)^3≤ V*H)
    (hf : H*(J:ℝ)^4≤ 8*(m:ℝ)^4)
    (hg : ε*m^3≤ stepWidth K^3) (hn : (m:ℝ)^3≤ V*stepWidth K) :
    Profile A V ε r J K := by
  have hJ := hm.trans_le hl
  have h1 : (1:ℝ)≤ m := by exact_mod_cast hm
  refine ⟨ht,hJ,ha,(one_le_pow₀ h1).trans hn,?_⟩
  intro R hR hu
  rcases le_total R H with ht|ht
  · exact ⟨m,hm,hl,(mul_le_mul_of_nonneg_right ht (by positivity)).trans hf,
      hg.trans (pow_le_pow_left₀ (stepWidth_pos K).le hR 3),
      hn.trans (mul_le_mul_of_nonneg_left hR (by positivity))⟩
  exact ⟨J,hJ,le_rfl,mul_le_mul_of_nonneg_right hu (by positivity),
    he.trans (pow_le_pow_left₀ hw ht _),hr.trans (mul_le_mul_of_nonneg_left ht (by positivity))⟩

theorem Profile.pick (e : Profile A V ε r J K) (ha : 1≤ A)
    (hn : n ∈ range K) :
    ∃ m : ℕ,∃ h δ : ℝ,
      Scale A V ε (stepWidth (n+1)) δ h m ∧ Aligned (stepWidth (n+1)) h r m J := by
  let R := stepWidth (n+1)
  have hR : 0< R := stepWidth_pos _
  have hu : R≤ 8 := (stepWidth_anti (show 1≤ n+1 by omega)).trans (by norm_num [stepWidth])
  have hk : stepWidth K≤ R := stepWidth_anti (show n+1≤ K from mem_range.mp hn)
  obtain ⟨m,hm,hl,hf,he,hv⟩ := e.choose R hk hu
  have hJ := e.pieces
  have hr := e.tall
  refine ⟨m,J*r/m,R/m,⟨div_pos hR (by positivity),hu,hm,rfl,?_,?_,?_,by positivity⟩,
    ⟨hm,hl,hf,mul_div_cancel₀ _ (by positivity)⟩⟩
  · rw [div_pow,le_div_iff₀ (by positivity)];exact he
  · change 1≤ V*(R/m)^3/R^2
    field_simp;exact hv
  · have h1 : (m:ℝ)≤ J := Nat.cast_le.mpr hl
    have h2 : R*m≤ 8*(J:ℝ) := mul_le_mul hu h1 (by positivity) (by norm_num)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0≤ A by positivity),
      mul_le_mul_of_nonneg_right e.area (Nat.cast_nonneg (α:=ℝ) J),
      show 0≤ A*J by positivity]

theorem aligned_pool (q : Quilt g j N P ν s w A V ε) (e : Scale A V ε R δ h m)
    (c : Aligned R h r m J) (hr : 0< r) :
    m*fee P ν (tariff A R δ h) ≤ 10^42*pool P ν A r J := by
  have hm := e.parent
  have hh := e.threshold
  have hM := e.inside
  have hJ := hM.trans_le c.below
  have ha := q.area
  have ht := tariff_nn (R:=R) (r:=h) q.area e.positive
  have h1 : (m:ℝ)*(4*A*tariff A R δ h) =
      (4*10^20*R^2)*(A^3/(m*h^2))+(4*10^40*R)*(A^2/m^4) := by
    rw [tariff,e.span]
    field_simp
  have h2 : R^2*(A^3/(m*h^2)) ≤ 8^2*(A^3/(J*r^2)) := by
    have hmh : (m:ℝ)*h^2 ≥ J*r^2 := by
      have hq : r≤ h := le_of_mul_le_mul_left (by
        rw [c.height]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c.below) hr.le)
        (show 0<(m:ℝ) by positivity)
      rw [sq h,sq r,←mul_assoc,←mul_assoc,c.height]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ hm.le e.upper 2)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hmh) (by positivity) (by norm_num)
  have h3 : R*(A^2/m^4) ≤ 8*(A^2/J^4) := by
    field_simp
    linarith only [c.flat]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q.size ht) (Nat.cast_nonneg m)
  have h5 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c.below : (m:ℝ)≤ J)
    (Nat.cast_nonneg (α:=ℝ) (residual P ν).card)
  unfold fee pool
  linarith only [h1,h2,h3,h4,h5,show 0≤ A^3/(J*r^2) by positivity,
    show 0≤ A^2/J^4 by positivity,show 0≤(J:ℝ)*(residual P ν).card by positivity]


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CrestAdapt -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

variable {ι : Type*} {g : Plane X Code} {j : Jet Code} {N : Grade} {P : Finset ι}
    {ν : ι → Code} {s : ι → ℝ} {w : ι → ℂ}
    {A V ε R δ r : ℝ} {J i i' k l n : ℕ}

variable {m K : ℕ} {b : ℝ}

theorem Patch.adapt {q : Quilt g j N P ν s w A V ε} {e : Scale A V ε R δ b m}
    (p : Patch q e) (c : Aligned R b r m J) (hr : 0< r) (n : ℕ) :
    (∑ ij ∈ coupled n,∑ z ∈ g.P,‖p.stack ij.1 z * conj (p.stack ij.2 z)‖^2) ≤
      10^81*g.P.card*pool P ν A r J := by
  let B := bins P s R δ
  let H := tariff A R δ b
  let F := fun k => fee (cup P s δ k) ν H
  let G := fun i => ∑ k ∈ B i, F k
  have ht : 0≤ H := tariff_nn q.area e.positive
  have hg (i) : 0≤ G i := sum_nonneg fun _ _ => fee_nn _ _ ht
  have hd : Set.PairwiseDisjoint (↑(east (n+1)) : Set ℕ) B := by
    refine pairwiseDisjoint_iff.mpr ?_
    intro i hi k hk h
    obtain ⟨l,hl⟩ := h
    obtain ⟨ha,hb⟩ := mem_inter.mp hl
    exact (bins_div q.slope e.parent e.inside e.span ha).symm.trans
      (bins_div q.slope e.parent e.inside e.span hb)
  have h1 : (∑ i ∈ east (n+1),G i) ≤ fee P ν H := by
    unfold G
    rw [←sum_biUnion hd]
    exact fee_sum P ν s δ ht _
  have h2 := coupled_sum G hg n
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤ 4))
  have h4 : m*fee P ν H ≤ 10^42*pool P ν A r J := aligned_pool q e c hr
  have h5 := pool_nn P ν q.area r J
  have he (ij) (hij : ij ∈ coupled n) :
      (∑ z ∈ g.P,‖p.stack ij.1 z * conj (p.stack ij.2 z)‖^2) ≤
      10^38*g.P.card*m*(G ij.1+G ij.2) := p.broad hij
  refine le_trans (sum_le_sum he) ?_
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h3
    (show 0≤(g.P.card:ℝ)*m by positivity),
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) g.P.card),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) g.P.card) h5]

theorem Quilt.adapt (q : Quilt g j N P ν s w A V ε)
    (e : Profile A V ε r J K) :
    (∑ z ∈ g.P,atHeight (height r J K) (g.packet P ν w z)) ≤
      10^86 * ((K:ℝ)+1)^5*g.P.card*pledge P ν A r J K := by
  have hg := pledge_nn P ν q.area r J K
  rcases P.eq_empty_or_nonempty with h|h
  · have hc := e.tall
    have hd := e.pieces
    have hz : 0< height r J K := by unfold height liftCost;positivity
    simp only [h,Plane.packet,sum_empty,atHeight,norm_zero,not_le.mpr hz,ite_false,sum_const_zero] at hg ⊢
    exact mul_nonneg (by positivity) hg
  let f := fun n i => g.packet (cup P s (stepWidth n) i) ν w
  have hv (n) (hn : n ∈ range K) :
      ∃ m : ℕ,∃ b δ : ℝ,
        Scale A V ε (stepWidth (n+1)) δ b m ∧ Aligned (stepWidth (n+1)) b r m J :=
    e.pick q.area hn
  choose p₀ p₁ p₂ hx hy using hv
  let p := fun n (hn : n ∈ range K) => q.patch (hx n hn) h
  let H := fun n => if hn : n ∈ range K then (p n hn).stack else (0 : ℕ → X → ℂ)
  have hf (z) (_ : z ∈ g.P) (n) (_ : n ∈ range K) (i) (_ : i ∈ east n) :
      f n i z=f (n+1) (2*i) z+f (n+1) (2*i+1) z :=
    cup_fork q.slope i n (fun x => w x*g.tone (ν x) z)
  have hh (z) (_ : z ∈ g.P) (n) (hn : n ∈ range K) (i) (_ : i ∈ east (n+1)) :
      ‖f (n+1) i z-H n i z‖≤ height r J K/liftCost K := by
    have hw : 0< liftCost K := by unfold liftCost;positivity
    rw [height,mul_div_cancel_right₀ _ hw.ne']
    simp only [H,dite_eq_left hn]
    refine ((p n hn).low i z).trans_eq ?_
    rw [mul_assoc,mul_assoc,(hy n hn).height]
  have h1 := high_sum (f:=f) (h:=H) K hf hh
  have h2 : f 0 0=g.packet P ν w := by unfold f; rw [cup_start q.bounds]
  rw [h2] at h1
  have h3 (n) (hn : n ∈ range K) :
      (∑ ij ∈ coupled n,∑ z ∈ g.P,‖H n ij.1 z * conj (H n ij.2 z)‖^2) ≤
      10^81*g.P.card*pool P ν A r J := by
    simp only [H,dite_eq_left hn]
    exact (p n hn).adapt (hy n hn) e.tall n
  have h4 := sum_le_sum h3
  rw [sum_const,nsmul_eq_mul,card_range] at h4
  have hJ : (1:ℝ)≤ J := by exact_mod_cast e.pieces
  have h5 := q.terminal (stepWidth_pos K) e.length K
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h5 h4) (by positivity)).trans ?_)
  have h6 : (residual P ν).card ≤ pool P ν A r J := by
    have ha := q.area
    exact (le_mul_of_one_le_left (by positivity) hJ).trans
      (le_add_of_nonneg_left (by positivity))
  have hb : 0≤ A^2*stepWidth K := mul_nonneg (sq_nonneg _) (stepWidth_pos K).le
  have h7 : A^2*stepWidth K + (residual P ν).card ≤ pledge P ν A r J K := add_le_add le_rfl h6
  have h8 : pool P ν A r J ≤ pledge P ν A r J K := le_add_of_nonneg_left hb
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h7 (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity)) (by positivity)))
      (by positivity)) ?_
  rw [liftCost]
  calc
    _ = (4^4*(10^12+K*10^81))*(((K:ℝ)+1)^4*g.P.card*pledge P ν A r J K) := by ring
    _ ≤ (10^86*((K:ℝ)+1))*(((K:ℝ)+1)^4*g.P.card*pledge P ν A r J K) :=
      mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) K]) (by positivity)
    _ = _ := by ring



end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ProfileApply -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}
variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck} {u v d t : ι → ℝ}

theorem adapted {w : Ray → ℂ} (hi : i ∈ range a.W) (hb : ∀ x ∈ P,a.Box x)
    (hw : ∀ x ∈ P,‖w x‖≤ 1) (e : Profile a.area a.L (1/(a.S:ℝ)) r J K) :
    (∑ z ∈ a.net.P,atHeight (level r J K) (a.turn P i w z)) ≤
      10^103*((K:ℝ)+1)^5*a.net.P.card*pledge P (a.label i) a.area r J K := by
  have he (z) (_ : z ∈ a.net.P) :
      atHeight (level r J K) (a.turn P i w z) ≤ 1025^4*
      ∑ k ∈ rings,atHeight (height r J K) (a.turn (a.disk P i k) i w z) := by
    rw [all_rings hi hb]
    exact atHeight_radial _ _
  have hk (k) (_ : k ∈ rings) : (∑ z ∈ a.net.P,
      atHeight (height r J K) (a.turn (a.disk P i k) i w z)) ≤
      10^86*((K:ℝ)+1)^5*a.net.P.card*pledge P (a.label i) a.area r J K :=
    ((quilt hi hb hw k).adapt e).trans
      (mul_le_mul_of_nonneg_left (pledge_mono (filter_subset _ _)) (by positivity))
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hk) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,rings,card_range]
  push_cast
  have hp : 0≤ pledge P (a.label i) a.area r J K := pledge_nn _ _ a.area_pos _ _ _
  linarith only [show 0≤((K:ℝ)+1)^5*a.net.P.card*pledge P (a.label i) a.area r J K by positivity]


theorem rip_adapt (hb : ∀ x ∈ P,a.Box x) (h : Bow.Zoom a.M a.Z B)
    (e : Profile a.area a.L (1/(a.S:ℝ)) r J K) {w : ℕ → Ray → ℂ}
    (hw : ∀ i,∀ x ∈ P,‖w i x‖≤ 1) :
    (∑ i ∈ range a.W,∑ z ∈ a.net.P,
      atHeight (level r J K) (a.turn P i (w i) z)) ≤ a.rip B r J K := by
  refine (sum_le_sum fun i hi => adapted hi hb (hw i) e).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_pledge hb h r J K) (by positivity)).trans ?_
  rw [net_card,rip,area]
  have hp := a.price_nn h.gain.le r J K
  linarith only [show 0≤((K:ℝ)+1)^5*a.M*a.L*a.Z*a.S*a.W*a.price B r J K by positivity]


theorem level_adapt (e : Profile a.area a.L (1/(a.S:ℝ)) r J K) : 0< level r J K := by
  have h := e.tall
  have hh := e.pieces
  unfold level height liftCost
  positivity

theorem bill_adapt (e : Profile a.area a.L (1/(a.S:ℝ)) r J K) (I : Finset ι)
    (ht : 0≤ T) : 0≤ bill I r J K T := by
  have hh := level_adapt e
  unfold bill
  positivity

theorem discrete_adapt (hb : ∀ x ∈ P,a.Box x) (h : Bow.Zoom a.M a.Z B)
    (e : Profile a.area a.L (1/(a.S:ℝ)) r J K)
    (hm : ∀ y ∈ I,tag ξ κ y ∈ a.sample)
    (ht : 0≤ T)
    (hc : (I.card:ℝ)^2 * repeats I a.sample (tag ξ κ) * a.rip B r J K ≤ T^4) :
    ColumnCap I P ξ (a.pull ξ κ) (bill I r J K T) := by
  intro w hw
  let L := level r J K
  let U := fun v : ℕ × Deck => a.turn P v.1 (w v.1) v.2
  let V := fun v => atHeight L (U v)
  let F := fun y => ‖U (tag ξ κ y)‖
  let G := fun y => if L≤ F y then F y else 0
  have hn (v) (_ : v ∈ a.sample) : 0≤ V v := by unfold V atHeight; split <;> positivity
  have h1 (y) (_ : y ∈ I) : (G y)^4 ≤ V (tag ξ κ y) := by
    unfold G V atHeight F
    split <;> simp
  have h2 := sampling_4 hm h1 hn
  have h3 : ∑ v ∈ a.sample,V v ≤ a.rip B r J K := by
    rw [sample,sum_product]
    exact rip_adapt hb h e hw
  have h4 : ∑ y ∈ I,G y ≤ T :=
    le_of_pow_le_pow_left₀ (by decide : 4≠(0:ℕ)) ht
      (h2.trans ((mul_le_mul_of_nonneg_left h3 (by unfold repeats;positivity)).trans hc))
  have h5 (y) (_ : y ∈ I) : ‖∑ x ∈ P,a.pull ξ κ y x*w (ξ y) x‖ ≤ L+G y := by
    have he : (∑ x ∈ P,a.pull ξ κ y x*w (ξ y) x) = U (tag ξ κ y) := by
      refine sum_congr rfl fun x _ => ?_
      exact mul_comm _ _
    rw [he]
    change F y ≤ L+G y
    have hp : 0< L := level_adapt e
    unfold G
    split <;> linarith
  refine (sum_le_sum h5).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl h4


variable {f : ι → ℝ}
theorem Values.adapt (v' : Values a I P f d) (h : Bow.Zoom a.M a.Z B)
    (e' : Profile a.area a.L (1/(a.S:ℝ)) r J K) (ht : 0≤ T)
    (hc : (I.card:ℝ)^2 * repeats I a.sample (a.stamp f d u v) * a.rip B r J K ≤ T^4) :
    ColumnCap I P (a.block f)
      (fun j x => e (d j*tilt a.M a.L (f j) x)*hRay (u j) (v j) x)
      (bill I r J K T*Real.exp 168) := by
  apply v'.columns (bill_adapt e' I ht)
  exact discrete_adapt v'.box h e' (fun _ _ => a.encoded _ _ _ _ _ (a.cell_mem _)) ht hc


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
