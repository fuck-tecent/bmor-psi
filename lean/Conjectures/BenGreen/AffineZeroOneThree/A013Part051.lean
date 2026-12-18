import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct110xyxylllllrrr : Tree :=
  (.bis 0 3 (single5 y2m4 y2mj y2mw y2n0 y2mi) (.bis 0 3 (single5 y2n0 y2mj y2mw y2mz y2mi) (single5 y2mz y2mj y2mw y2me y2mi)))

theorem ct110xyxylllllrrrProof : Seen true (((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 2 4).sub 1 4) := by
  refine ⟨ct110xyxylllllrrr, ?_⟩
  decide +kernel

private def ct110xyxyllllrl : Tree :=
  (.bis 0 3 (single5 0 y2m4 y2lv y2ml y2mi) (.bis 1 3 (single5 y2ml y2m4 y2lv y2n0 y2mi) (.bis 0 3 (single5 y2ml y2n0 y2lv y2mk y2mi) (.bis 2 3 (single5 y2mk y2n0 y2lv y2mr y2mi) (.bis 1 3 (single5 y2mk y2n0 y2mr y2mz y2mi) (single5 y2mk y2mz y2mr y2me y2mi))))))

theorem ct110xyxyllllrlProof : Seen true (((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 1 2).sub 1 0) := by
  refine ⟨ct110xyxyllllrl, ?_⟩
  decide +kernel

private def ct110xyxyllllrr : Tree :=
  (.bis 1 4 (.bis 0 3 (.bis 0 1 (single5 y2m4 y2m3 y2lv y2n0 y2mw) (.bis 1 4 (.bis 1 3 (single5 y2m3 y2le y2lv y2n1 y2mx) (single5 y2m3 y2n1 y2lv y2n0 y2mx)) (single5 y2m3 y2mx y2lv y2n0 y2mw))) (.bis 2 3 (.bis 1 4 (.bis 0 1 (single5 y2n0 y2n1 y2lv y2mr y2mx) (single5 y2n1 y2le y2lv y2mr y2mx)) (single5 y2n0 y2mx y2lv y2mr y2mw)) (.bis 1 4 (.bis 0 1 (.bis 0 3 (single5 y2n0 y2n1 y2mr y2mz y2mx) (single5 y2mz y2n1 y2mr y2me y2mx)) (single5 y2n1 y2le y2mr y2me y2mx)) (.bis 0 3 (single5 y2n0 y2mx y2mr y2mz y2mw) (single5 y2mz y2mx y2mr y2me y2mw))))) (.bis 0 3 (single5 y2m4 y2mw y2lv y2n0 y2mi) (.bis 2 3 (single5 y2n0 y2mw y2lv y2mr y2mi) (.bis 0 3 (single5 y2n0 y2mw y2mr y2mz y2mi) (single5 y2mz y2mw y2mr y2me y2mi)))))

theorem ct110xyxyllllrrProof : Seen true (((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 1 2).sub 0 1) := by
  refine ⟨ct110xyxyllllrr, ?_⟩
  decide +kernel

private def ct110xyxylllr : Tree :=
  (.bis 0 1 (single5 0 y2ml y2lv y2mh y2mi) (.bis 0 1 (single5 y2ml y2mk y2lv y2mh y2mi) (.bis 1 2 (single5 y2mk y2me y2mr y2mh y2mi) (single5 y2mk y2mr y2lv y2mh y2mi))))

theorem ct110xyxylllrProof : Seen true (((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 1 3) := by
  refine ⟨ct110xyxylllr, ?_⟩
  decide +kernel

private def ct110xyxyllrll : Tree :=
  (.bis 2 4 (.bis 0 2 (.bis 0 1 (single5 y2mi y2mj y2mw y2me y2ms) (.bis 1 2 (single5 y2mj 0 y2my y2me y2ms) (single5 y2mj y2my y2mw y2me y2ms))) (.bis 0 1 (.bis 2 4 (.bis 0 2 (single5 y2mw y2my y2mx y2me y2mt) (single5 y2mx y2my y2le y2me y2mt)) (single5 y2mw y2my y2mt y2me y2ms)) (.bis 2 4 (single5 y2my 0 y2le y2me y2mt) (single5 y2my 0 y2mt y2me y2ms)))) (.bis 0 1 (single5 y2mi y2mj y2ms y2me y2mg) (single5 y2mj 0 y2ms y2me y2mg)))

theorem ct110xyxyllrllProof : Seen true ((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4).sub 3 1).sub 2 1) := by
  refine ⟨ct110xyxyllrll, ?_⟩
  decide +kernel

private def ct110xyxyllrlr : Tree :=
  (.bis 2 4 (.bis 0 1 (.bis 2 3 (single5 y2mi y2mw y2lv y2mr y2mq) (single5 y2mi y2mw y2mr y2me y2mq)) (.bis 1 4 (.bis 2 3 (.bis 0 1 (single5 y2mw y2mx y2lv y2mr y2mv) (single5 y2mx y2le y2lv y2mr y2mv)) (.bis 0 1 (single5 y2mw y2mx y2mr y2me y2mv) (single5 y2mx y2le y2mr y2me y2mv))) (.bis 2 3 (single5 y2mw y2mv y2lv y2mr y2mq) (single5 y2mw y2mv y2mr y2me y2mq)))) (.bis 1 4 (.bis 0 1 (single5 y2mi y2mw y2mq y2me y2ms) (.bis 1 4 (.bis 1 2 (.bis 0 1 (single5 y2mw y2mx y2mv y2me y2mt) (single5 y2mx y2le y2mv y2me y2mt)) (single5 y2mw y2mv y2mq y2me y2mt)) (single5 y2mw y2mt y2mq y2me y2ms))) (single5 y2mi y2ms y2mq y2me y2mg)))

theorem ct110xyxyllrlrProof : Seen true ((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4).sub 3 1).sub 1 2) := by
  refine ⟨ct110xyxyllrlr, ?_⟩
  decide +kernel

private def ct110xyxyllrr : Tree :=
  (.bis 2 4 (.bis 1 2 (single5 y2mi y2me y2mr y2mh y2mq) (single5 y2mi y2mr y2lv y2mh y2mq)) (single5 y2mi y2me y2mq y2mh y2mg))

theorem ct110xyxyllrrProof : Seen true (((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4).sub 1 3) := by
  refine ⟨ct110xyxyllrr, ?_⟩
  decide +kernel

private def ct110xyxylrl : Tree :=
  (.bis 1 3 (.bis 0 1 (.bis 1 4 (.bis 0 3 (single5 y2lv y2le y2lh y2mr y2mu) (single5 y2mr y2le y2lh y2me y2mu)) (.bis 0 3 (single5 y2lv y2mu y2lh y2mr y2mo) (single5 y2mr y2mu y2lh y2me y2mo))) (.bis 1 2 (.bis 0 4 (single5 y2le 0 y2lg y2me y2mu) (single5 y2mu 0 y2lg y2me y2mo)) (.bis 0 4 (single5 y2le y2lg y2lh y2me y2mu) (single5 y2mu y2lg y2lh y2me y2mo)))) (.bis 2 3 (.bis 0 1 (single5 y2lv y2mr y2lh y2mp y2mo) (single5 y2mr y2me y2lh y2mp y2mo)) (.bis 0 1 (single5 y2lv y2mr y2mp y2mh y2mo) (single5 y2mr y2me y2mp y2mh y2mo))))

theorem ct110xyxylrlProof : Seen true ((((rootSlice true true false .xyxy).sub 3 0).sub 0 2).sub 4 2) := by
  refine ⟨ct110xyxylrl, ?_⟩
  decide +kernel

end Affine013.Cert
