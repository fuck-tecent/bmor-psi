import Conjectures.Tfc.Route255.Linearize

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

private noncomputable def centerFromInt : List Int → List Int → List ℝ
  | p :: ps, q :: qs => ((p : ℝ) / (q : ℝ)) :: centerFromInt ps qs
  | _, _ => []

private lemma centerFromInt_length : ∀ (ps qs : List Int),
    ps.length = qs.length → (centerFromInt ps qs).length = ps.length := by
  intro ps
  induction ps with
  | nil => intro qs h; cases qs <;> simp [centerFromInt] at h ⊢
  | cons p ps ih =>
    intro qs h
    cases qs with
    | nil => simp at h
    | cons q qs =>
      dsimp only [centerFromInt]
      simp [ih qs (by simpa using h)]

private lemma centerFromInt_get : ∀ (ps qs : List Int),
    ps.length = qs.length → ∀ j : ℕ, j < ps.length →
      (centerFromInt ps qs)[j]?.getD 0 =
        (Route255Banach.getListI ps j : ℝ) / (Route255Banach.getListI qs j : ℝ) := by
  intro ps
  induction ps with
  | nil => intro qs _ j hj; simp at hj
  | cons p ps ih =>
    intro qs h j hj
    cases qs with
    | nil => simp at h
    | cons q qs =>
      dsimp only [centerFromInt]
      cases j with
      | zero => simp [Route255Banach.getListI]
      | succ j => simpa [Route255Banach.getListI] using ih qs (by simpa using h) j (by simpa using hj)

private def allPosList : List Int → Bool
  | [] => true
  | q :: qs => decide ((0 : Int) < q) && allPosList qs

private lemma allPosList_sound : ∀ (qs : List Int), allPosList qs = true →
    ∀ j : ℕ, j < qs.length → (0 : Int) < Route255Banach.getListI qs j := by
  intro qs
  induction qs with
  | nil => intro _ j hj; simp at hj
  | cons q qs ih =>
    intro h j hj
    dsimp only [allPosList] at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa [Route255Banach.getListI] using h.1
    | succ j => simpa [Route255Banach.getListI] using ih h.2 j (by simpa using hj)

private lemma cert_centerDen_pos : allPosList Route255CertData.centerDen = true := by decide

set_option maxRecDepth 2048 in
private lemma cert_centerNum_len : Route255CertData.centerNum.length = 128 := by decide

set_option maxRecDepth 2048 in
private lemma cert_centerDen_len : Route255CertData.centerDen.length = 128 := by decide

private lemma bStar_center_dist_eq (cs : List ℝ)
    (heq : cs = centerFromInt Route255CertData.centerNum Route255CertData.centerDen) :
    (∑' j : ℕ, |Route255Cert.bStar j - cs[j]?.getD 0|) ≤ 1 / 100 := by
  rw [heq]
  have hlen : (centerFromInt Route255CertData.centerNum Route255CertData.centerDen).length = 128 := by
    rw [centerFromInt_length _ _ (by rw [cert_centerNum_len, cert_centerDen_len]), cert_centerNum_len]
  have hcent : ∀ j : Fin 128,
      (centerFromInt Route255CertData.centerNum Route255CertData.centerDen)[j.val]?.getD 0 =
        (Route255Banach.getListI Route255CertData.centerNum j.val : ℝ) /
        (Route255Banach.getListI Route255CertData.centerDen j.val : ℝ) := fun j =>
    centerFromInt_get _ _ (by rw [cert_centerNum_len, cert_centerDen_len]) j.val
      (by rw [cert_centerNum_len]; exact j.isLt)
  have hden_pos : ∀ j : Fin 128, (0 : Int) < Route255Banach.getListI Route255CertData.centerDen j.val := fun j =>
    allPosList_sound _ cert_centerDen_pos j.val (by rw [cert_centerDen_len]; exact j.isLt)
  exact Route255Cert.bStar_center_dist _ hlen hcent hden_pos

set_option maxRecDepth 2048 in
theorem Conjectures.Tfc.Route255 : (by
    classical
    exact
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    let center : List ℝ := [
      (4882782977154399/18014398509481984),(6559404431568189/18014398509481984),(2535049082749351/9007199254740992),(8754621887065353/72057594037927936),
      (-7838393011972609/576460752303423488),(-2649856278363743/36028797018963968),(-4698310099258485/72057594037927936),(-923929279852399/36028797018963968),
      (1347504980297953/144115188075855872),(6615697128070297/288230376151711744),(2526348053385053/144115188075855872),(5451660847726289/1152921504606846976),
      (-5757593792878825/1152921504606846976),(-8719203663686281/1152921504606846976),(-5423230408399285/1152921504606846976),(-7844125733828401/18446744073709551616),
      (5131614851621295/2305843009213693952),(5653217711290445/2305843009213693952),(5428919106339681/4611686018427387904),(-2045112618602781/9223372036854775808),
      (-4113175609352767/4611686018427387904),(-3517156813901055/4611686018427387904),(-4617660663041115/18446744073709551616),(865218486307699/4611686018427387904),
      (6112053142332295/18446744073709551616),(8235454269318983/36893488147419103232),(594310902333989/18446744073709551616),(-3566266228705605/36893488147419103232),
      (-4258106447666021/36893488147419103232),(-1100334995992975/18446744073709551616),(1051137314210197/147573952589676412928),(385113553512691/9223372036854775808),
      (5569412215303935/147573952589676412928),(8020986460986147/590295810358705651712),(-4914056791170013/590295810358705651712),(-4802717079166491/295147905179352825856),
      (-1695591138680187/147573952589676412928),(-302569165753251/147573952589676412928),(1371570503650829/295147905179352825856),(1732159090235657/295147905179352825856),
      (469907321437493/147573952589676412928),(-4351975167267063/18889465931478580854784),(-4947418228369089/2361183241434822606848),(-1164818138983421/590295810358705651712),
      (-7161191151324221/9444732965739290427392),(3716529066941225/9444732965739290427392),(7941569030070863/9444732965739290427392),(5816300155019389/9444732965739290427392),
      (4784757018464319/37778931862957161709568),(-8842840198334319/37778931862957161709568),(-1465046515770227/4722366482869645213696),(-6613206128870631/37778931862957161709568),
      (7231470292742049/1208925819614629174706176),(8235005237893581/75557863725914323419136),(4018117706871191/37778931862957161709568),(6511975156887985/151115727451828646838272),
      (-5792154735744009/302231454903657293676544),(-6756207571800093/151115727451828646838272),(-638609673680803/18889465931478580854784),(-2345058985731461/302231454903657293676544),
      (7314146704909245/604462909807314587353088),(317065112127249/18889465931478580854784),(5925573334794467/604462909807314587353088),(-5034504291097195/618970019642690137449562112),
      (-7003263625301383/1208925819614629174706176),(-7064218354324039/1208925819614629174706176),(-2997710025800143/1208925819614629174706176),(1144618127165729/1208925819614629174706176),
      (731614195755883/302231454903657293676544),(4558627265610247/2417851639229258349412352),(572936556996003/1208925819614629174706176),(-1536747905217341/2417851639229258349412352),
      (-4459576389088767/4835703278458516698824704),(-5376557570426831/9671406556917033397649408),(-5054636622499393/309485009821345068724781056),(6040827658050471/19342813113834066795298816),
      (393209331226891/1208925819614629174706176),(5567914840989741/38685626227668133590597632),(-3637174470647467/77371252455336267181195264),(-5133599402537079/38685626227668133590597632),
      (-8225387689260717/77371252455336267181195264),(-8945616923522217/309485009821345068724781056),(2609620678315689/77371252455336267181195264),(7925781152771965/154742504910672534362390528),
      (1230599718808563/38685626227668133590597632),(4515190434286577/2475880078570760549798248448),(-5262068138426075/309485009821345068724781056),(-5655946771920865/309485009821345068724781056),
      (-5203399055329291/618970019642690137449562112),(5767483339445169/2475880078570760549798248448),(4542905413668533/618970019642690137449562112),(7480920525081913/1237940039285380274899124224),
      (8721419641065437/4951760157141521099596496896),(-8921743545397907/4951760157141521099596496896),(-7099217338661557/2475880078570760549798248448),(-4536704231666001/2475880078570760549798248448),
      (-6063598595595237/39614081257132168796771975168),(288498756594303/309485009821345068724781056),(5120594406840215/4951760157141521099596496896),(1221344021461173/2475880078570760549798248448),
      (-4534586407826821/39614081257132168796771975168),(-252924251994887/618970019642690137449562112),(-3422787103441805/9903520314283042199192993792),(-8496291467188013/79228162514264337593543950336),
      (957064751565661/9903520314283042199192993792),(6397263677285839/39614081257132168796771975168),(2101249616782237/19807040628566084398385987584),(7283883783603933/633825300114114700748351602688),
      (-8139821470858003/158456325028528675187087900672),(-2330524306363807/39614081257132168796771975168),(-2301428208819981/79228162514264337593543950336),(7020060470692871/1267650600228229401496703205376),
      (1811473758123091/79228162514264337593543950336),(98341775894427/4951760157141521099596496896),(4134949786802025/633825300114114700748351602688),(-6586003720733677/1267650600228229401496703205376),
      (-1447904526832541/158456325028528675187087900672),(-7814467548224219/1267650600228229401496703205376),(-8221090909468805/10141204801825835211973625643008),(7208820408545713/2535301200456458802993406410752),
      (8517593131377649/2535301200456458802993406410752),(4330768499164173/2535301200456458802993406410752),(-5500726368105671/20282409603651670423947251286016),(-408781377803727/316912650057057350374175801344),
      (-5760301811098039/5070602400912917605986812821504),(-7387280674957101/20282409603651670423947251286016),(6737870249636107/20282409603651670423947251286016),(5837644085254497/10141204801825835211973625643008)];
    ∃ (b : ℕ → ℝ) (y : Field), Summable (fun j => |b j|) ∧
      (∑' j : ℕ, |b j-center[j]?.getD 0|) ≤ 1/100 ∧
      (∀ t : I, 0 < y t ∧ y t = ∑' j : ℕ, b j*U j t/((j:ℝ)+1)) ∧
      let W := fun t : I => y t+(v t)^4*(y t)^5;
      let c : Fin 5 → ℝ := fun i => cf W i;
      (∀ l : ℕ, ((l:ℝ)+1)*cf W l = cf (fun t => 5*v t*(y t)^3) l) ∧
      (∀ t : I, |v t*W t| < 2 ∧ |(1-v t)*W t| < 119/250) ∧
      (∀ t : I, field 5 c t = W t) ∧ c ≠ 0 ∧ residual 5 c = 0 ∧
      (∑ i : Fin 5, (c i)^2) < (62/25)^2 ∧
      (∃ d : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ), HasFDerivAt (residual 5) d.toContinuousLinearMap c) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin 5 → ℝ, dist z c < ε → residual 5 z = 0 → z = c)) := by
  classical
  dsimp only
  have hW : (fun t : Route255Helpers.ISet =>
      Route255Cert.yStarField t + (Route255Helpers.vFun t) ^ 4 * (Route255Cert.yStarField t) ^ 5) =
      (Route255Cert.WStarField : Route255Helpers.ISet → ℝ) :=
    funext fun t => (Route255Cert.WStar_eq t).symm
  have hc : (fun i : Fin 5 => Route255Helpers.cfFun
      (fun t : Route255Helpers.ISet =>
        Route255Cert.yStarField t + (Route255Helpers.vFun t) ^ 4 * (Route255Cert.yStarField t) ^ 5) i) =
      Route255Cert.cStar := by
    ext i; rw [hW]; rfl
  refine ⟨Route255Cert.bStar, Route255Cert.yStarField, Route255Cert.isL1_bStar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine bStar_center_dist_eq _ ?_
    dsimp only [centerFromInt, Route255CertData.centerNum, Route255CertData.centerDen]
    simp only [Int.cast_neg, Int.cast_ofNat]
  · intro t
    exact ⟨Route255Cert.yStar_pos t, Route255Cert.yStar_eq_tsum t⟩
  · intro l
    change ((l : ℝ) + 1) * Route255Helpers.cfFun (fun t : Route255Helpers.ISet =>
      Route255Cert.yStarField t + (Route255Helpers.vFun t) ^ 4 * (Route255Cert.yStarField t) ^ 5) l = _
    rw [hW]
    exact Route255Cert.WStar_eq_cf l
  · intro t
    rw [← Route255Cert.WStar_eq t]
    exact Route255Cert.WStar_box t
  · intro t
    change Route255Helpers.field5 _ t = _
    rw [hc, Route255Cert.field5_cStar, Route255Cert.WStar_eq t]
  · rw [hc]
    exact Route255Cert.cStar_ne_zero
  · change Route255Helpers.residual5 _ = 0
    rw [hc]
    exact Route255Cert.residual5_cStar
  · change (∑ i : Fin 5, ((fun i : Fin 5 => Route255Helpers.cfFun
        (fun t : Route255Helpers.ISet =>
          Route255Cert.yStarField t + (Route255Helpers.vFun t) ^ 4 * (Route255Cert.yStarField t) ^ 5) i) i) ^ 2) < _
    rw [hc]
    exact Route255Cert.cStar_norm_sq_lt
  · change ∃ d : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ), HasFDerivAt Route255Helpers.residual5 d.toContinuousLinearMap _
    rw [hc]
    exact Route255Linearize.exists_deriv_equiv_residual5
  · change ∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin 5 → ℝ, dist z _ < ε → Route255Helpers.residual5 z = 0 → z = _
    rw [hc]
    exact Route255Linearize.exists_isolated_cStar
