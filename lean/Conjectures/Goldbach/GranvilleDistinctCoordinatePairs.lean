import Mathlib

private lemma granvilleStarts : (by
  classical
  exact ∀ (N c : ℝ) (H Y : ℕ),
    0 < c → c ≤ 1 → 2 ≤ N → 5 ≤ H →
    let x := N ^ (2 : ℕ)
    let S := (Finset.Icc (Nat.ceil (c*N / (3 * (H : ℝ))))
      (Nat.floor (c*N / (2 * (H : ℝ))))).filter (fun m => m ∈ Nat.smoothNumbers Y)
    let I := Finset.Icc (Nat.ceil (2 * (H : ℝ) * N / c)) (Nat.floor (4 * (H : ℝ) * N / c))
    let J := fun m : ℕ =>
      let a := Nat.ceil (x / (m : ℝ))
      Finset.Ico a (a + H)
    (∀ m ∈ S, (J m).card = H ∧ J m ⊆ I ∧
      ∀ n ∈ J m, |x / (n : ℝ) - (m : ℝ)| ≤ 1 / (H : ℝ) ∧
        ∀ i ∈ Finset.Icc 1 H,
          x < ((m * (n + i) : ℕ) : ℝ) ∧ ((m * (n + i) : ℕ) : ℝ) ≤ x + c*N) ∧
      Set.PairwiseDisjoint (S : Set ℕ) J) := by
  classical
  intro N c H Y cp cu hN hH x S I J
  have np : 0 < N := by linarith
  have hp : (5:ℝ) ≤ H := by exact_mod_cast hH
  have hp' : (0:ℝ) < H := by linarith
  have aux (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ J m) :
      n ∈ I ∧ |x / (n:ℝ) - m| ≤ 1 / (H:ℝ) ∧ ∀ i ∈ Finset.Icc 1 H,
        x < ((m*(n+i):ℕ):ℝ) ∧ ((m*(n+i):ℕ):ℝ) ≤ x + c*N := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have ml := Nat.ceil_le.mp lo
    have mu := (Nat.le_floor_iff (by positivity : 0 ≤ c*N/(2*(H:ℝ)))).mp hi
    have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) ml
    have ml' := (div_le_iff₀ (by positivity : (0:ℝ) < 3*H)).mp ml
    have mu' := (le_div_iff₀ (by positivity : (0:ℝ) < 2*H)).mp mu
    obtain ⟨low,high⟩ := Finset.mem_Ico.mp hn
    have nl : x/(m:ℝ) ≤ n := Nat.ceil_le.mp low
    have nu : (n:ℝ) < x/(m:ℝ) + H := by
      have q := Nat.ceil_lt_add_one (by positivity : 0 ≤ x/(m:ℝ))
      have r : (n:ℝ)+1 ≤ (Nat.ceil (x/(m:ℝ)):ℝ)+H := by exact_mod_cast high
      linarith
    have xl := (div_le_iff₀ mp).mp nl
    have xu := (lt_div_iff₀ mp).mp (show (n:ℝ)-H < x/m by linarith)
    have left : 2*(H:ℝ)*N/c ≤ n := by
      apply le_trans _ nl
      rw [le_div_iff₀ mp,div_mul_eq_mul_div,div_le_iff₀ cp]
      unfold x
      nlinarith [mul_le_mul_of_nonneg_right mu' np.le]
    have right : (n:ℝ) ≤ 4*H*N/c := by
      have hh : x/(m:ℝ) ≤ 3*H*N/c := by
        rw [div_le_iff₀ mp,div_mul_eq_mul_div,le_div_iff₀ cp]
        unfold x
        nlinarith [mul_le_mul_of_nonneg_right ml' np.le]
      apply nu.le.trans
      apply (add_le_add hh (le_refl (H:ℝ))).trans
      rw [div_add' _ _ _ cp.ne',div_le_div_iff_of_pos_right cp]
      nlinarith
    have pn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) left
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr left,Nat.le_floor right⟩,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ pn).mpr (by nlinarith))),neg_sub,
        sub_le_iff_le_add',← sub_le_iff_le_add, le_div_iff₀ pn]
      rw [sub_mul,div_mul_eq_mul_div,one_mul]
      have q : (m:ℝ)*H ≤ n/(H:ℝ) := by
        rw [le_div_iff₀ hp']
        have q := (div_le_iff₀ cp).mp left
        have w : 2*(H:ℝ)*N ≤ n := q.trans (by nlinarith)
        have z : (m:ℝ)*(2*H) ≤ N := mu'.trans (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_right z hp'.le]
      nlinarith
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
    have ai : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have bi : (i:ℝ) ≤ H := by exact_mod_cast b
    push_cast
    constructor
    · nlinarith [mul_pos mp ai]
    nlinarith [mul_le_mul_of_nonneg_left bi mp.le]
  constructor
  · intro m hm
    refine ⟨?_,fun n hn => (aux m hm n hn).1,fun n hn => (aux m hm n hn).2⟩
    simp [J]
  intro m hm k hk ne
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  obtain ⟨a,b⟩ := abs_le.mp (aux m hm n hn).2.1
  obtain ⟨c,d⟩ := abs_le.mp (aux k hk n hn').2.1
  have bound : 1/(H:ℝ) ≤ 1/5 := by rw [div_le_div_iff₀ hp' (by norm_num)];linarith
  rcases lt_or_gt_of_ne ne with l|l
  · have : (m:ℝ)+1 ≤ k := by exact_mod_cast l
    linarith
  have : (k:ℝ)+1 ≤ m := by exact_mod_cast l
  linarith



lemma granCoordMass (c d : ℝ) (H : ℕ) (s : ℝ → ℕ → Prop) [∀ N, DecidablePred (s N)]
    (hc : 0 < c) (hd : 0 < d) (hH : 5 ≤ H)
    (density : ∀ (a b : ℝ), 0 < a → a < b →
      Filter.Tendsto (fun N : ℝ =>
        ((((Finset.Icc ⌈a * N⌉₊ ⌊b * N⌋₊).filter (s N)).card : ℝ) / N))
        Filter.atTop (nhds ((b - a) * d))) :
    ∀ᶠ N : ℝ in Filter.atTop,
      d*c*N/8 ≤ (H:ℝ)*(((Finset.Icc ⌈c*N/(3*H)⌉₊ ⌊c*N/(2*H)⌋₊).filter (s N)).card:ℝ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have gap : c/(3*H) < c/(2*H) := by
    apply div_lt_div_of_pos_left hc (by positivity)
    linarith
  have lim := density _ _ (by positivity) gap
  have low : d*c/(8*H) < (c/(2*H) - c/(3*H))*d := by
    field_simp
    nlinarith [mul_pos hc hd]
  filter_upwards [lim.eventually (lt_mem_nhds low),Filter.eventually_gt_atTop (0:ℝ)] with N h hn
  change d*c/(8*H) <
    (((Finset.Icc ⌈c/(3*H)*N⌉₊ ⌊c/(2*H)*N⌋₊).filter (s N)).card:ℝ)/N at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at h
  have v := (div_lt_div_iff₀ (by positivity) hn).mp h
  linarith

lemma granPlateau (H : ℕ) (hH : 5 ≤ H) (t : ℝ) (m : ℕ) (h : |t-(m:ℝ)| ≤ 1/(H:ℝ)) :
    max (0 : ℝ) (min 1 (2 - H * |t - ((⌊t + 1 / 2⌋ : ℤ) : ℝ)|)) = 1 := by
  have hp : (5:ℝ) ≤ H := by exact_mod_cast hH
  have hh : (0:ℝ) < H := by linarith
  have b : 1/(H:ℝ) < 1/2 := (div_lt_iff₀ hh).mpr (by linarith)
  have l := abs_le.mp h
  have e : ⌊t+1/2⌋ = (m:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have a := (le_div_iff₀ hh).mp h
  rw [e,Int.cast_natCast,min_eq_left (by linarith),max_eq_right (by norm_num)]




theorem Conjectures.Goldbach.GranvilleDistinctCoordinatePairs : (by
  classical
  exact ∀ (α c d : ℝ), 0 < α → 0 < c → c ≤ 1 → 0 < d →
    let s := fun (N : ℝ) (u : ℕ) => u ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1)
    let W := fun (H : ℕ) (t : ℝ) =>
      max (0 : ℝ) (min 1 (2 - H * |t - ((⌊t + 1 / 2⌋ : ℤ) : ℝ)|))
    let E := fun (H : ℕ) (N : ℝ) =>
      ∑ n ∈ Finset.Icc ⌈2 * H * N / c⌉₊ ⌊4 * H * N / c⌋₊,
        W H (N ^ 2 / (n : ℝ)) *
          ((∑ i ∈ Finset.Icc 1 H, (if s N (n + i) then (1 : ℝ) else 0)) / (H : ℝ) - d) ^ 2
    (∀ (a b : ℝ), 0 < a → a < b →
      Filter.Tendsto (fun N : ℝ =>
        ((((Finset.Icc ⌈a * N⌉₊ ⌊b * N⌋₊).filter (s N)).card : ℝ) / N))
        Filter.atTop (nhds ((b - a) * d))) →
    (∀ η : ℝ, 0 < η → ∃ H : ℕ, 5 ≤ H ∧ ∀ᶠ N : ℝ in Filter.atTop, E H N ≤ η * N) →
    ∃ (H : ℕ) (B κ : ℝ), 5 ≤ H ∧ 0 < B ∧ 0 < κ ∧
      ∀ᶠ N : ℝ in Filter.atTop,
        ∃ P : Finset (ℕ × ℕ),
          κ * N ≤ (P.card : ℝ) ∧
          Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
          ∀ z ∈ P,
            1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * N ∧ (z.2 : ℝ) ≤ B * N ∧
            c * N / (3 * H) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ c * N / (2 * H) ∧
            z.1 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
            z.2 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
            N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c * N) := by
  classical
  intro α c d _ cp cu dp s W E density energy
  obtain ⟨H,hH,upper⟩ := energy (c*d^3/48) (by positivity)
  have hr : (5:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  refine ⟨H,5*H/c,d*c/(12*H),hH,by positivity,by positivity,?_⟩
  filter_upwards [upper,granCoordMass c d H s cp dp hH density,
    Filter.eventually_ge_atTop (2:ℝ)] with N en mass hN
  have np : 0 < N := by linarith
  let S := (Finset.Icc ⌈c*N/(3*H)⌉₊ ⌊c*N/(2*H)⌋₊).filter (s N)
  let I := Finset.Icc ⌈2*H*N/c⌉₊ ⌊4*H*N/c⌋₊
  let J (m : ℕ) := Finset.Ico ⌈N^2/(m:ℝ)⌉₊ (⌈N^2/(m:ℝ)⌉₊ + H)
  let A := fun n : ℕ => (∑ i ∈ Finset.Icc 1 H,
    (if s N (n+i) then (1:ℝ) else 0))/(H:ℝ)
  let V := fun n : ℕ => W H (N^2/(n:ℝ))*(A n-d)^2
  let R (m v : ℕ) := s N v ∧ N < (v:ℝ) ∧ (v:ℝ) ≤ 5*H/c*N ∧
    N^2 < (m:ℝ)*v ∧ (m:ℝ)*v ≤ N^2+c*N
  let G := S.filter fun m => ∃ v, R m v
  let T := S \ G
  obtain ⟨starts,disj⟩ := granvilleStarts N c H (⌊N^(2*α)⌋₊+1) cp cu hN hH
  have sub : T ⊆ S := Finset.sdiff_subset
  have block (m : ℕ) (hm : m ∈ T) (n : ℕ) (hn : n ∈ J m) : V n = d^2 := by
    obtain ⟨near,range⟩ := (starts m (sub hm)).2.2 n hn
    have w : W H (N^2/(n:ℝ)) = 1 := granPlateau H hH _ m near
    have empty : A n = 0 := by
      unfold A
      rw [Finset.sum_eq_zero,zero_div]
      intro i hi
      apply ite_eq_right
      intro h
      apply (Finset.mem_sdiff.mp hm).2
      have q : n ∈ I := (starts m (sub hm)).2.1 hn
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp q
      have l := (div_le_iff₀ cp).mp (Nat.ceil_le.mp a)
      have u := (le_div_iff₀ cp).mp ((Nat.le_floor_iff (by positivity : 0 ≤ 4*H*N/c)).mp b)
      have r := range i hi
      rw [Nat.cast_mul] at r
      refine Finset.mem_filter.mpr ⟨sub hm,n+i,h,?_,?_,r⟩
      · rw [Nat.cast_add]
        nlinarith [mul_le_mul_of_nonneg_right cu (Nat.cast_nonneg (α:=ℝ) n)]
      have y : (i:ℝ) ≤ H := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      rw [Nat.cast_add,div_mul_eq_mul_div,le_div_iff₀ cp]
      nlinarith [mul_le_mul_of_nonneg_right cu (Nat.cast_nonneg (α:=ℝ) i)]
    unfold V
    rw [w,empty,zero_sub,neg_sq,one_mul]
  have bound : (T.card:ℝ)*(H*d^2) ≤ c*d^3/48*N := by
    have dj : Set.PairwiseDisjoint (T : Set ℕ) J := fun _ a _ b => disj (sub a) (sub b)
    have inc : T.biUnion J ⊆ I := by
      intro n hn
      obtain ⟨m,hm,hn⟩ := Finset.mem_biUnion.mp hn
      exact (starts m (sub hm)).2.1 hn
    calc
      _ = ∑ n ∈ T.biUnion J, V n := by
        rw [Finset.sum_biUnion dj]
        have sum (m : ℕ) (hm : m ∈ T) : ∑ n ∈ J m, V n = (H:ℝ)*d^2 := by
          rw [Finset.sum_congr rfl (block m hm),Finset.sum_const,nsmul_eq_mul,
            show (J m).card = H from (starts m (sub hm)).1]
        rw [Finset.sum_congr rfl sum,Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ I, V n := Finset.sum_le_sum_of_subset_of_nonneg inc
        (fun n _ _ => mul_nonneg (le_max_left _ _) (sq_nonneg _))
      _ ≤ _ := en
  have size : d*c/(12*H)*N ≤ (G.card:ℝ) := by
    have eq : (T.card:ℝ) + G.card = S.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (show G ⊆ S from Finset.filter_subset _ _)
    change d*c*N/8 ≤ (H:ℝ)*S.card at mass
    rw [← eq] at mass
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
    linarith only [bound,mul_le_mul_of_nonneg_right mass (sq_nonneg d),
      show 0 < c*d^3*N by positivity]
  have ex (m : ℕ) (hm : m ∈ G) : ∃ v, R m v := (Finset.mem_filter.mp hm).2
  choose! v hv using ex
  let p (m : ℕ) := (m,v m)
  refine ⟨G.image p,?_,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective p from
      fun a b e => congrArg Prod.fst e)]
    exact size
  · intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg p (show a=b from e)
  · have sep (a b : ℕ) (ha : a ∈ G) (hb : b ∈ G) (e : v a = v b) : b ≤ a := by
      by_contra! lt
      have u : (a:ℝ)+1 ≤ b := by exact_mod_cast lt
      obtain ⟨_,l,_,q,_⟩ := hv a ha
      have t := (hv b hb).2.2.2.2
      rw [← e] at t
      nlinarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (v a))]
    intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg p (le_antisymm (sep b a hb ha e.symm) (sep a b ha hb e))
  intro z hz
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨sm,sv⟩ := Finset.mem_filter.mp (show m ∈ S from (Finset.mem_filter.mp hm).1)
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp sm
  have ml := Nat.ceil_le.mp a
  have mu := (Nat.le_floor_iff (by positivity : 0 ≤ c*N/(2*(H:ℝ)))).mp b
  obtain ⟨s2,l,u,q,t⟩ := hv m hm
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) ml
  have vp : (0:ℝ) < v m := np.trans l
  refine ⟨?_,?_,?_,u,ml,mu,sv,s2,q,t⟩
  · exact_mod_cast (show 0 < m by exact_mod_cast mp)
  · exact_mod_cast (show 0 < v m by exact_mod_cast vp)
  apply le_trans _ (l.le.trans u)
  have mb := (le_div_iff₀ (by positivity : (0:ℝ)<2*H)).mp mu
  change (m:ℝ) ≤ N
  nlinarith
