import Conjectures.Goldbach.R20RingRelationLatticeRank.Part114

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

def sum_260 := combineReports sum_245 sum_259
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_260 : ReportFamily HighOK highMeasure 7488 928 sum_260 :=
  ReportFamily.append sumProof_245 sumProof_259 (by decide +kernel)

def sum_261 := combineReports (upperReportField c8448.val) (upperReportField c8480.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_261 : ReportFamily HighOK highMeasure 8448 64 sum_261 :=
  ReportFamily.append s8448 s8480 (by decide +kernel)

def sum_262 := combineReports (upperReportField c8416.val) sum_261
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_262 : ReportFamily HighOK highMeasure 8416 96 sum_262 :=
  ReportFamily.append s8416 sumProof_261 (by decide +kernel)

def sum_263 := combineReports (upperReportField c8512.val) (upperReportField c8544.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_263 : ReportFamily HighOK highMeasure 8512 64 sum_263 :=
  ReportFamily.append s8512 s8544 (by decide +kernel)

def sum_264 := combineReports (upperReportField c8576.val) (upperReportField c8608.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_264 : ReportFamily HighOK highMeasure 8576 64 sum_264 :=
  ReportFamily.append s8576 s8608 (by decide +kernel)

def sum_265 := combineReports sum_263 sum_264
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_265 : ReportFamily HighOK highMeasure 8512 128 sum_265 :=
  ReportFamily.append sumProof_263 sumProof_264 (by decide +kernel)

def sum_266 := combineReports sum_262 sum_265
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_266 : ReportFamily HighOK highMeasure 8416 224 sum_266 :=
  ReportFamily.append sumProof_262 sumProof_265 (by decide +kernel)

def sum_267 := combineReports (upperReportField c8672.val) (upperReportField c8704.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_267 : ReportFamily HighOK highMeasure 8672 64 sum_267 :=
  ReportFamily.append s8672 s8704 (by decide +kernel)

def sum_268 := combineReports (upperReportField c8640.val) sum_267
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_268 : ReportFamily HighOK highMeasure 8640 96 sum_268 :=
  ReportFamily.append s8640 sumProof_267 (by decide +kernel)

def sum_269 := combineReports (upperReportField c8736.val) (upperReportField c8768.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_269 : ReportFamily HighOK highMeasure 8736 64 sum_269 :=
  ReportFamily.append s8736 s8768 (by decide +kernel)

def sum_270 := combineReports (upperReportField c8800.val) (upperReportField c8832.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_270 : ReportFamily HighOK highMeasure 8800 64 sum_270 :=
  ReportFamily.append s8800 s8832 (by decide +kernel)

def sum_271 := combineReports sum_269 sum_270
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_271 : ReportFamily HighOK highMeasure 8736 128 sum_271 :=
  ReportFamily.append sumProof_269 sumProof_270 (by decide +kernel)

def sum_272 := combineReports sum_268 sum_271
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_272 : ReportFamily HighOK highMeasure 8640 224 sum_272 :=
  ReportFamily.append sumProof_268 sumProof_271 (by decide +kernel)

def sum_273 := combineReports sum_266 sum_272
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_273 : ReportFamily HighOK highMeasure 8416 448 sum_273 :=
  ReportFamily.append sumProof_266 sumProof_272 (by decide +kernel)

def sum_274 := combineReports (upperReportField c8896.val) (upperReportField c8928.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_274 : ReportFamily HighOK highMeasure 8896 64 sum_274 :=
  ReportFamily.append s8896 s8928 (by decide +kernel)

def sum_275 := combineReports (upperReportField c8864.val) sum_274
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_275 : ReportFamily HighOK highMeasure 8864 96 sum_275 :=
  ReportFamily.append s8864 sumProof_274 (by decide +kernel)

def sum_276 := combineReports (upperReportField c8960.val) (upperReportField c8992.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_276 : ReportFamily HighOK highMeasure 8960 64 sum_276 :=
  ReportFamily.append s8960 s8992 (by decide +kernel)

def sum_277 := combineReports (upperReportField c9024.val) (upperReportField c9056.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_277 : ReportFamily HighOK highMeasure 9024 64 sum_277 :=
  ReportFamily.append s9024 s9056 (by decide +kernel)

def sum_278 := combineReports sum_276 sum_277
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_278 : ReportFamily HighOK highMeasure 8960 128 sum_278 :=
  ReportFamily.append sumProof_276 sumProof_277 (by decide +kernel)

def sum_279 := combineReports sum_275 sum_278
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_279 : ReportFamily HighOK highMeasure 8864 224 sum_279 :=
  ReportFamily.append sumProof_275 sumProof_278 (by decide +kernel)

def sum_280 := combineReports (upperReportField c9088.val) (upperReportField c9120.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_280 : ReportFamily HighOK highMeasure 9088 64 sum_280 :=
  ReportFamily.append s9088 s9120 (by decide +kernel)

def sum_281 := combineReports (upperReportField c9152.val) (upperReportField c9184.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_281 : ReportFamily HighOK highMeasure 9152 64 sum_281 :=
  ReportFamily.append s9152 s9184 (by decide +kernel)

def sum_282 := combineReports sum_280 sum_281
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_282 : ReportFamily HighOK highMeasure 9088 128 sum_282 :=
  ReportFamily.append sumProof_280 sumProof_281 (by decide +kernel)

def sum_283 := combineReports (upperReportField c9216.val) (upperReportField c9248.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_283 : ReportFamily HighOK highMeasure 9216 64 sum_283 :=
  ReportFamily.append s9216 s9248 (by decide +kernel)

def sum_284 := combineReports (upperReportField c9280.val) (upperReportField c9312.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_284 : ReportFamily HighOK highMeasure 9280 64 sum_284 :=
  ReportFamily.append s9280 s9312 (by decide +kernel)

def sum_285 := combineReports sum_283 sum_284
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_285 : ReportFamily HighOK highMeasure 9216 128 sum_285 :=
  ReportFamily.append sumProof_283 sumProof_284 (by decide +kernel)

def sum_286 := combineReports sum_282 sum_285
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_286 : ReportFamily HighOK highMeasure 9088 256 sum_286 :=
  ReportFamily.append sumProof_282 sumProof_285 (by decide +kernel)

def sum_287 := combineReports sum_279 sum_286
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_287 : ReportFamily HighOK highMeasure 8864 480 sum_287 :=
  ReportFamily.append sumProof_279 sumProof_286 (by decide +kernel)

def sum_288 := combineReports sum_273 sum_287
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_288 : ReportFamily HighOK highMeasure 8416 928 sum_288 :=
  ReportFamily.append sumProof_273 sumProof_287 (by decide +kernel)

def sum_289 := combineReports sum_260 sum_288
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_289 : ReportFamily HighOK highMeasure 7488 1856 sum_289 :=
  ReportFamily.append sumProof_260 sumProof_288 (by decide +kernel)

def sum_290 := combineReports (upperReportField c9376.val) (upperReportField c9408.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_290 : ReportFamily HighOK highMeasure 9376 64 sum_290 :=
  ReportFamily.append s9376 s9408 (by decide +kernel)

def sum_291 := combineReports (upperReportField c9344.val) sum_290
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_291 : ReportFamily HighOK highMeasure 9344 96 sum_291 :=
  ReportFamily.append s9344 sumProof_290 (by decide +kernel)

def sum_292 := combineReports (upperReportField c9440.val) (upperReportField c9472.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_292 : ReportFamily HighOK highMeasure 9440 64 sum_292 :=
  ReportFamily.append s9440 s9472 (by decide +kernel)

def sum_293 := combineReports (upperReportField c9504.val) (upperReportField c9536.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_293 : ReportFamily HighOK highMeasure 9504 64 sum_293 :=
  ReportFamily.append s9504 s9536 (by decide +kernel)

def sum_294 := combineReports sum_292 sum_293
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_294 : ReportFamily HighOK highMeasure 9440 128 sum_294 :=
  ReportFamily.append sumProof_292 sumProof_293 (by decide +kernel)

def sum_295 := combineReports sum_291 sum_294
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_295 : ReportFamily HighOK highMeasure 9344 224 sum_295 :=
  ReportFamily.append sumProof_291 sumProof_294 (by decide +kernel)

def sum_296 := combineReports (upperReportField c9600.val) (upperReportField c9632.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_296 : ReportFamily HighOK highMeasure 9600 64 sum_296 :=
  ReportFamily.append s9600 s9632 (by decide +kernel)

def sum_297 := combineReports (upperReportField c9568.val) sum_296
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_297 : ReportFamily HighOK highMeasure 9568 96 sum_297 :=
  ReportFamily.append s9568 sumProof_296 (by decide +kernel)

def sum_298 := combineReports (upperReportField c9664.val) (upperReportField c9696.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_298 : ReportFamily HighOK highMeasure 9664 64 sum_298 :=
  ReportFamily.append s9664 s9696 (by decide +kernel)

def sum_299 := combineReports (upperReportField c9728.val) (upperReportField c9760.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_299 : ReportFamily HighOK highMeasure 9728 64 sum_299 :=
  ReportFamily.append s9728 s9760 (by decide +kernel)

def sum_300 := combineReports sum_298 sum_299
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_300 : ReportFamily HighOK highMeasure 9664 128 sum_300 :=
  ReportFamily.append sumProof_298 sumProof_299 (by decide +kernel)

def sum_301 := combineReports sum_297 sum_300
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_301 : ReportFamily HighOK highMeasure 9568 224 sum_301 :=
  ReportFamily.append sumProof_297 sumProof_300 (by decide +kernel)

def sum_302 := combineReports sum_295 sum_301
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_302 : ReportFamily HighOK highMeasure 9344 448 sum_302 :=
  ReportFamily.append sumProof_295 sumProof_301 (by decide +kernel)

def sum_303 := combineReports (upperReportField c9824.val) (upperReportField c9856.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_303 : ReportFamily HighOK highMeasure 9824 64 sum_303 :=
  ReportFamily.append s9824 s9856 (by decide +kernel)

def sum_304 := combineReports (upperReportField c9792.val) sum_303
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_304 : ReportFamily HighOK highMeasure 9792 96 sum_304 :=
  ReportFamily.append s9792 sumProof_303 (by decide +kernel)

def sum_305 := combineReports (upperReportField c9888.val) (upperReportField c9920.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_305 : ReportFamily HighOK highMeasure 9888 64 sum_305 :=
  ReportFamily.append s9888 s9920 (by decide +kernel)

def sum_306 := combineReports (upperReportField c9952.val) (upperReportField c9984.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_306 : ReportFamily HighOK highMeasure 9952 64 sum_306 :=
  ReportFamily.append s9952 s9984 (by decide +kernel)

def sum_307 := combineReports sum_305 sum_306
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_307 : ReportFamily HighOK highMeasure 9888 128 sum_307 :=
  ReportFamily.append sumProof_305 sumProof_306 (by decide +kernel)

def sum_308 := combineReports sum_304 sum_307
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_308 : ReportFamily HighOK highMeasure 9792 224 sum_308 :=
  ReportFamily.append sumProof_304 sumProof_307 (by decide +kernel)

def sum_309 := combineReports (upperReportField c10016.val) (upperReportField c10048.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_309 : ReportFamily HighOK highMeasure 10016 64 sum_309 :=
  ReportFamily.append s10016 s10048 (by decide +kernel)

def sum_310 := combineReports (upperReportField c10080.val) (upperReportField c10112.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_310 : ReportFamily HighOK highMeasure 10080 64 sum_310 :=
  ReportFamily.append s10080 s10112 (by decide +kernel)

def sum_311 := combineReports sum_309 sum_310
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_311 : ReportFamily HighOK highMeasure 10016 128 sum_311 :=
  ReportFamily.append sumProof_309 sumProof_310 (by decide +kernel)

def sum_312 := combineReports (upperReportField c10144.val) (upperReportField c10176.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_312 : ReportFamily HighOK highMeasure 10144 64 sum_312 :=
  ReportFamily.append s10144 s10176 (by decide +kernel)

def sum_313 := combineReports (upperReportField c10208.val) (upperReportField c10240.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_313 : ReportFamily HighOK highMeasure 10208 64 sum_313 :=
  ReportFamily.append s10208 s10240 (by decide +kernel)

def sum_314 := combineReports sum_312 sum_313
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_314 : ReportFamily HighOK highMeasure 10144 128 sum_314 :=
  ReportFamily.append sumProof_312 sumProof_313 (by decide +kernel)

def sum_315 := combineReports sum_311 sum_314
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_315 : ReportFamily HighOK highMeasure 10016 256 sum_315 :=
  ReportFamily.append sumProof_311 sumProof_314 (by decide +kernel)

def sum_316 := combineReports sum_308 sum_315
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_316 : ReportFamily HighOK highMeasure 9792 480 sum_316 :=
  ReportFamily.append sumProof_308 sumProof_315 (by decide +kernel)

def sum_317 := combineReports sum_302 sum_316
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_317 : ReportFamily HighOK highMeasure 9344 928 sum_317 :=
  ReportFamily.append sumProof_302 sumProof_316 (by decide +kernel)

def sum_318 := combineReports (upperReportField c10304.val) (upperReportField c10336.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_318 : ReportFamily HighOK highMeasure 10304 64 sum_318 :=
  ReportFamily.append s10304 s10336 (by decide +kernel)

def sum_319 := combineReports (upperReportField c10272.val) sum_318
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_319 : ReportFamily HighOK highMeasure 10272 96 sum_319 :=
  ReportFamily.append s10272 sumProof_318 (by decide +kernel)

def sum_320 := combineReports (upperReportField c10368.val) (upperReportField c10400.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_320 : ReportFamily HighOK highMeasure 10368 64 sum_320 :=
  ReportFamily.append s10368 s10400 (by decide +kernel)

def sum_321 := combineReports (upperReportField c10432.val) (upperReportField c10464.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_321 : ReportFamily HighOK highMeasure 10432 64 sum_321 :=
  ReportFamily.append s10432 s10464 (by decide +kernel)

def sum_322 := combineReports sum_320 sum_321
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_322 : ReportFamily HighOK highMeasure 10368 128 sum_322 :=
  ReportFamily.append sumProof_320 sumProof_321 (by decide +kernel)

def sum_323 := combineReports sum_319 sum_322
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_323 : ReportFamily HighOK highMeasure 10272 224 sum_323 :=
  ReportFamily.append sumProof_319 sumProof_322 (by decide +kernel)

def sum_324 := combineReports (upperReportField c10496.val) (upperReportField c10528.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_324 : ReportFamily HighOK highMeasure 10496 64 sum_324 :=
  ReportFamily.append s10496 s10528 (by decide +kernel)

def sum_325 := combineReports (upperReportField c10560.val) (upperReportField c10592.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_325 : ReportFamily HighOK highMeasure 10560 64 sum_325 :=
  ReportFamily.append s10560 s10592 (by decide +kernel)

def sum_326 := combineReports sum_324 sum_325
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_326 : ReportFamily HighOK highMeasure 10496 128 sum_326 :=
  ReportFamily.append sumProof_324 sumProof_325 (by decide +kernel)

def sum_327 := combineReports (upperReportField c10624.val) (upperReportField c10656.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_327 : ReportFamily HighOK highMeasure 10624 64 sum_327 :=
  ReportFamily.append s10624 s10656 (by decide +kernel)

def sum_328 := combineReports (upperReportField c10688.val) (upperReportField c10720.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_328 : ReportFamily HighOK highMeasure 10688 64 sum_328 :=
  ReportFamily.append s10688 s10720 (by decide +kernel)

def sum_329 := combineReports sum_327 sum_328
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_329 : ReportFamily HighOK highMeasure 10624 128 sum_329 :=
  ReportFamily.append sumProof_327 sumProof_328 (by decide +kernel)

def sum_330 := combineReports sum_326 sum_329
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_330 : ReportFamily HighOK highMeasure 10496 256 sum_330 :=
  ReportFamily.append sumProof_326 sumProof_329 (by decide +kernel)

def sum_331 := combineReports sum_323 sum_330
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_331 : ReportFamily HighOK highMeasure 10272 480 sum_331 :=
  ReportFamily.append sumProof_323 sumProof_330 (by decide +kernel)

def sum_332 := combineReports (upperReportField c10784.val) (upperReportField c10816.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_332 : ReportFamily HighOK highMeasure 10784 64 sum_332 :=
  ReportFamily.append s10784 s10816 (by decide +kernel)

def sum_333 := combineReports (upperReportField c10752.val) sum_332
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_333 : ReportFamily HighOK highMeasure 10752 96 sum_333 :=
  ReportFamily.append s10752 sumProof_332 (by decide +kernel)

def sum_334 := combineReports (upperReportField c10848.val) (upperReportField c10880.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_334 : ReportFamily HighOK highMeasure 10848 64 sum_334 :=
  ReportFamily.append s10848 s10880 (by decide +kernel)

def sum_335 := combineReports (upperReportField c10912.val) (upperReportField c10944.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_335 : ReportFamily HighOK highMeasure 10912 64 sum_335 :=
  ReportFamily.append s10912 s10944 (by decide +kernel)

def sum_336 := combineReports sum_334 sum_335
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_336 : ReportFamily HighOK highMeasure 10848 128 sum_336 :=
  ReportFamily.append sumProof_334 sumProof_335 (by decide +kernel)

def sum_337 := combineReports sum_333 sum_336
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_337 : ReportFamily HighOK highMeasure 10752 224 sum_337 :=
  ReportFamily.append sumProof_333 sumProof_336 (by decide +kernel)

def sum_338 := combineReports (upperReportField c10976.val) (upperReportField c11008.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_338 : ReportFamily HighOK highMeasure 10976 64 sum_338 :=
  ReportFamily.append s10976 s11008 (by decide +kernel)

def sum_339 := combineReports (upperReportField c11040.val) (upperReportField c11072.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_339 : ReportFamily HighOK highMeasure 11040 64 sum_339 :=
  ReportFamily.append s11040 s11072 (by decide +kernel)

def sum_340 := combineReports sum_338 sum_339
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_340 : ReportFamily HighOK highMeasure 10976 128 sum_340 :=
  ReportFamily.append sumProof_338 sumProof_339 (by decide +kernel)

def sum_341 := combineReports (upperReportField c11104.val) (upperReportField c11136.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_341 : ReportFamily HighOK highMeasure 11104 64 sum_341 :=
  ReportFamily.append s11104 s11136 (by decide +kernel)

def sum_342 := combineReports (upperReportField c11168.val) (upperReportField c11200.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_342 : ReportFamily HighOK highMeasure 11168 64 sum_342 :=
  ReportFamily.append s11168 s11200 (by decide +kernel)

def sum_343 := combineReports sum_341 sum_342
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_343 : ReportFamily HighOK highMeasure 11104 128 sum_343 :=
  ReportFamily.append sumProof_341 sumProof_342 (by decide +kernel)

def sum_344 := combineReports sum_340 sum_343
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_344 : ReportFamily HighOK highMeasure 10976 256 sum_344 :=
  ReportFamily.append sumProof_340 sumProof_343 (by decide +kernel)

def sum_345 := combineReports sum_337 sum_344
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_345 : ReportFamily HighOK highMeasure 10752 480 sum_345 :=
  ReportFamily.append sumProof_337 sumProof_344 (by decide +kernel)

def sum_346 := combineReports sum_331 sum_345
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_346 : ReportFamily HighOK highMeasure 10272 960 sum_346 :=
  ReportFamily.append sumProof_331 sumProof_345 (by decide +kernel)

def sum_347 := combineReports sum_317 sum_346
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_347 : ReportFamily HighOK highMeasure 9344 1888 sum_347 :=
  ReportFamily.append sumProof_317 sumProof_346 (by decide +kernel)

def sum_348 := combineReports sum_289 sum_347
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_348 : ReportFamily HighOK highMeasure 7488 3744 sum_348 :=
  ReportFamily.append sumProof_289 sumProof_347 (by decide +kernel)

def sum_349 := combineReports (upperReportField c11264.val) (upperReportField c11296.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_349 : ReportFamily HighOK highMeasure 11264 64 sum_349 :=
  ReportFamily.append s11264 s11296 (by decide +kernel)

def sum_350 := combineReports (upperReportField c11232.val) sum_349
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_350 : ReportFamily HighOK highMeasure 11232 96 sum_350 :=
  ReportFamily.append s11232 sumProof_349 (by decide +kernel)

def sum_351 := combineReports (upperReportField c11328.val) (upperReportField c11360.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_351 : ReportFamily HighOK highMeasure 11328 64 sum_351 :=
  ReportFamily.append s11328 s11360 (by decide +kernel)

def sum_352 := combineReports (upperReportField c11392.val) (upperReportField c11424.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_352 : ReportFamily HighOK highMeasure 11392 64 sum_352 :=
  ReportFamily.append s11392 s11424 (by decide +kernel)

def sum_353 := combineReports sum_351 sum_352
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_353 : ReportFamily HighOK highMeasure 11328 128 sum_353 :=
  ReportFamily.append sumProof_351 sumProof_352 (by decide +kernel)

def sum_354 := combineReports sum_350 sum_353
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_354 : ReportFamily HighOK highMeasure 11232 224 sum_354 :=
  ReportFamily.append sumProof_350 sumProof_353 (by decide +kernel)

def sum_355 := combineReports (upperReportField c11488.val) (upperReportField c11520.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_355 : ReportFamily HighOK highMeasure 11488 64 sum_355 :=
  ReportFamily.append s11488 s11520 (by decide +kernel)

def sum_356 := combineReports (upperReportField c11456.val) sum_355
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_356 : ReportFamily HighOK highMeasure 11456 96 sum_356 :=
  ReportFamily.append s11456 sumProof_355 (by decide +kernel)

def sum_357 := combineReports (upperReportField c11552.val) (upperReportField c11584.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_357 : ReportFamily HighOK highMeasure 11552 64 sum_357 :=
  ReportFamily.append s11552 s11584 (by decide +kernel)

def sum_358 := combineReports (upperReportField c11616.val) (upperReportField c11648.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_358 : ReportFamily HighOK highMeasure 11616 64 sum_358 :=
  ReportFamily.append s11616 s11648 (by decide +kernel)

def sum_359 := combineReports sum_357 sum_358
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_359 : ReportFamily HighOK highMeasure 11552 128 sum_359 :=
  ReportFamily.append sumProof_357 sumProof_358 (by decide +kernel)

def sum_360 := combineReports sum_356 sum_359
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_360 : ReportFamily HighOK highMeasure 11456 224 sum_360 :=
  ReportFamily.append sumProof_356 sumProof_359 (by decide +kernel)

def sum_361 := combineReports sum_354 sum_360
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_361 : ReportFamily HighOK highMeasure 11232 448 sum_361 :=
  ReportFamily.append sumProof_354 sumProof_360 (by decide +kernel)

def sum_362 := combineReports (upperReportField c11712.val) (upperReportField c11744.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_362 : ReportFamily HighOK highMeasure 11712 64 sum_362 :=
  ReportFamily.append s11712 s11744 (by decide +kernel)

def sum_363 := combineReports (upperReportField c11680.val) sum_362
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_363 : ReportFamily HighOK highMeasure 11680 96 sum_363 :=
  ReportFamily.append s11680 sumProof_362 (by decide +kernel)

def sum_364 := combineReports (upperReportField c11776.val) (upperReportField c11808.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_364 : ReportFamily HighOK highMeasure 11776 64 sum_364 :=
  ReportFamily.append s11776 s11808 (by decide +kernel)

def sum_365 := combineReports (upperReportField c11840.val) (upperReportField c11872.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_365 : ReportFamily HighOK highMeasure 11840 64 sum_365 :=
  ReportFamily.append s11840 s11872 (by decide +kernel)

def sum_366 := combineReports sum_364 sum_365
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_366 : ReportFamily HighOK highMeasure 11776 128 sum_366 :=
  ReportFamily.append sumProof_364 sumProof_365 (by decide +kernel)

def sum_367 := combineReports sum_363 sum_366
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_367 : ReportFamily HighOK highMeasure 11680 224 sum_367 :=
  ReportFamily.append sumProof_363 sumProof_366 (by decide +kernel)

def sum_368 := combineReports (upperReportField c11904.val) (upperReportField c11936.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_368 : ReportFamily HighOK highMeasure 11904 64 sum_368 :=
  ReportFamily.append s11904 s11936 (by decide +kernel)

def sum_369 := combineReports (upperReportField c11968.val) (upperReportField c12000.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_369 : ReportFamily HighOK highMeasure 11968 64 sum_369 :=
  ReportFamily.append s11968 s12000 (by decide +kernel)

def sum_370 := combineReports sum_368 sum_369
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_370 : ReportFamily HighOK highMeasure 11904 128 sum_370 :=
  ReportFamily.append sumProof_368 sumProof_369 (by decide +kernel)

def sum_371 := combineReports (upperReportField c12032.val) (upperReportField c12064.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_371 : ReportFamily HighOK highMeasure 12032 64 sum_371 :=
  ReportFamily.append s12032 s12064 (by decide +kernel)

def sum_372 := combineReports (upperReportField c12096.val) (upperReportField c12128.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_372 : ReportFamily HighOK highMeasure 12096 64 sum_372 :=
  ReportFamily.append s12096 s12128 (by decide +kernel)

def sum_373 := combineReports sum_371 sum_372
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_373 : ReportFamily HighOK highMeasure 12032 128 sum_373 :=
  ReportFamily.append sumProof_371 sumProof_372 (by decide +kernel)

def sum_374 := combineReports sum_370 sum_373
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_374 : ReportFamily HighOK highMeasure 11904 256 sum_374 :=
  ReportFamily.append sumProof_370 sumProof_373 (by decide +kernel)

def sum_375 := combineReports sum_367 sum_374
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_375 : ReportFamily HighOK highMeasure 11680 480 sum_375 :=
  ReportFamily.append sumProof_367 sumProof_374 (by decide +kernel)

def sum_376 := combineReports sum_361 sum_375
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_376 : ReportFamily HighOK highMeasure 11232 928 sum_376 :=
  ReportFamily.append sumProof_361 sumProof_375 (by decide +kernel)

def sum_377 := combineReports (upperReportField c12192.val) (upperReportField c12224.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_377 : ReportFamily HighOK highMeasure 12192 64 sum_377 :=
  ReportFamily.append s12192 s12224 (by decide +kernel)

def sum_378 := combineReports (upperReportField c12160.val) sum_377
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_378 : ReportFamily HighOK highMeasure 12160 96 sum_378 :=
  ReportFamily.append s12160 sumProof_377 (by decide +kernel)

def sum_379 := combineReports (upperReportField c12256.val) (upperReportField c12288.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_379 : ReportFamily HighOK highMeasure 12256 64 sum_379 :=
  ReportFamily.append s12256 s12288 (by decide +kernel)

def sum_380 := combineReports (upperReportField c12320.val) (upperReportField c12352.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_380 : ReportFamily HighOK highMeasure 12320 64 sum_380 :=
  ReportFamily.append s12320 s12352 (by decide +kernel)

def sum_381 := combineReports sum_379 sum_380
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_381 : ReportFamily HighOK highMeasure 12256 128 sum_381 :=
  ReportFamily.append sumProof_379 sumProof_380 (by decide +kernel)

def sum_382 := combineReports sum_378 sum_381
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_382 : ReportFamily HighOK highMeasure 12160 224 sum_382 :=
  ReportFamily.append sumProof_378 sumProof_381 (by decide +kernel)

def sum_383 := combineReports (upperReportField c12384.val) (upperReportField c12416.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_383 : ReportFamily HighOK highMeasure 12384 64 sum_383 :=
  ReportFamily.append s12384 s12416 (by decide +kernel)

def sum_384 := combineReports (upperReportField c12448.val) (upperReportField c12480.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_384 : ReportFamily HighOK highMeasure 12448 64 sum_384 :=
  ReportFamily.append s12448 s12480 (by decide +kernel)

def sum_385 := combineReports sum_383 sum_384
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_385 : ReportFamily HighOK highMeasure 12384 128 sum_385 :=
  ReportFamily.append sumProof_383 sumProof_384 (by decide +kernel)

def sum_386 := combineReports (upperReportField c12512.val) (upperReportField c12544.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_386 : ReportFamily HighOK highMeasure 12512 64 sum_386 :=
  ReportFamily.append s12512 s12544 (by decide +kernel)

def sum_387 := combineReports (upperReportField c12576.val) (upperReportField c12608.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_387 : ReportFamily HighOK highMeasure 12576 64 sum_387 :=
  ReportFamily.append s12576 s12608 (by decide +kernel)

def sum_388 := combineReports sum_386 sum_387
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_388 : ReportFamily HighOK highMeasure 12512 128 sum_388 :=
  ReportFamily.append sumProof_386 sumProof_387 (by decide +kernel)

def sum_389 := combineReports sum_385 sum_388
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_389 : ReportFamily HighOK highMeasure 12384 256 sum_389 :=
  ReportFamily.append sumProof_385 sumProof_388 (by decide +kernel)

def sum_390 := combineReports sum_382 sum_389
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_390 : ReportFamily HighOK highMeasure 12160 480 sum_390 :=
  ReportFamily.append sumProof_382 sumProof_389 (by decide +kernel)

def sum_391 := combineReports (upperReportField c12672.val) (upperReportField c12704.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_391 : ReportFamily HighOK highMeasure 12672 64 sum_391 :=
  ReportFamily.append s12672 s12704 (by decide +kernel)

def sum_392 := combineReports (upperReportField c12640.val) sum_391
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_392 : ReportFamily HighOK highMeasure 12640 96 sum_392 :=
  ReportFamily.append s12640 sumProof_391 (by decide +kernel)

def sum_393 := combineReports (upperReportField c12736.val) (upperReportField c12768.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_393 : ReportFamily HighOK highMeasure 12736 64 sum_393 :=
  ReportFamily.append s12736 s12768 (by decide +kernel)

def sum_394 := combineReports (upperReportField c12800.val) (upperReportField c12832.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_394 : ReportFamily HighOK highMeasure 12800 64 sum_394 :=
  ReportFamily.append s12800 s12832 (by decide +kernel)

def sum_395 := combineReports sum_393 sum_394
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_395 : ReportFamily HighOK highMeasure 12736 128 sum_395 :=
  ReportFamily.append sumProof_393 sumProof_394 (by decide +kernel)

def sum_396 := combineReports sum_392 sum_395
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_396 : ReportFamily HighOK highMeasure 12640 224 sum_396 :=
  ReportFamily.append sumProof_392 sumProof_395 (by decide +kernel)

def sum_397 := combineReports (upperReportField c12864.val) (upperReportField c12896.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_397 : ReportFamily HighOK highMeasure 12864 64 sum_397 :=
  ReportFamily.append s12864 s12896 (by decide +kernel)

def sum_398 := combineReports (upperReportField c12928.val) (upperReportField c12960.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_398 : ReportFamily HighOK highMeasure 12928 64 sum_398 :=
  ReportFamily.append s12928 s12960 (by decide +kernel)

def sum_399 := combineReports sum_397 sum_398
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_399 : ReportFamily HighOK highMeasure 12864 128 sum_399 :=
  ReportFamily.append sumProof_397 sumProof_398 (by decide +kernel)

def sum_400 := combineReports (upperReportField c12992.val) (upperReportField c13024.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_400 : ReportFamily HighOK highMeasure 12992 64 sum_400 :=
  ReportFamily.append s12992 s13024 (by decide +kernel)

def sum_401 := combineReports (upperReportField c13056.val) (upperReportField c13088.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_401 : ReportFamily HighOK highMeasure 13056 64 sum_401 :=
  ReportFamily.append s13056 s13088 (by decide +kernel)

def sum_402 := combineReports sum_400 sum_401
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_402 : ReportFamily HighOK highMeasure 12992 128 sum_402 :=
  ReportFamily.append sumProof_400 sumProof_401 (by decide +kernel)

def sum_403 := combineReports sum_399 sum_402
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_403 : ReportFamily HighOK highMeasure 12864 256 sum_403 :=
  ReportFamily.append sumProof_399 sumProof_402 (by decide +kernel)

def sum_404 := combineReports sum_396 sum_403
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_404 : ReportFamily HighOK highMeasure 12640 480 sum_404 :=
  ReportFamily.append sumProof_396 sumProof_403 (by decide +kernel)

def sum_405 := combineReports sum_390 sum_404
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_405 : ReportFamily HighOK highMeasure 12160 960 sum_405 :=
  ReportFamily.append sumProof_390 sumProof_404 (by decide +kernel)

def sum_406 := combineReports sum_376 sum_405
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_406 : ReportFamily HighOK highMeasure 11232 1888 sum_406 :=
  ReportFamily.append sumProof_376 sumProof_405 (by decide +kernel)

def sum_407 := combineReports (upperReportField c13152.val) (upperReportField c13184.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_407 : ReportFamily HighOK highMeasure 13152 64 sum_407 :=
  ReportFamily.append s13152 s13184 (by decide +kernel)

def sum_408 := combineReports (upperReportField c13120.val) sum_407
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_408 : ReportFamily HighOK highMeasure 13120 96 sum_408 :=
  ReportFamily.append s13120 sumProof_407 (by decide +kernel)

def sum_409 := combineReports (upperReportField c13216.val) (upperReportField c13248.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_409 : ReportFamily HighOK highMeasure 13216 64 sum_409 :=
  ReportFamily.append s13216 s13248 (by decide +kernel)

def sum_410 := combineReports (upperReportField c13280.val) (upperReportField c13312.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_410 : ReportFamily HighOK highMeasure 13280 64 sum_410 :=
  ReportFamily.append s13280 s13312 (by decide +kernel)

def sum_411 := combineReports sum_409 sum_410
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_411 : ReportFamily HighOK highMeasure 13216 128 sum_411 :=
  ReportFamily.append sumProof_409 sumProof_410 (by decide +kernel)

def sum_412 := combineReports sum_408 sum_411
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_412 : ReportFamily HighOK highMeasure 13120 224 sum_412 :=
  ReportFamily.append sumProof_408 sumProof_411 (by decide +kernel)

def sum_413 := combineReports (upperReportField c13376.val) (upperReportField c13408.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_413 : ReportFamily HighOK highMeasure 13376 64 sum_413 :=
  ReportFamily.append s13376 s13408 (by decide +kernel)

def sum_414 := combineReports (upperReportField c13344.val) sum_413
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_414 : ReportFamily HighOK highMeasure 13344 96 sum_414 :=
  ReportFamily.append s13344 sumProof_413 (by decide +kernel)

def sum_415 := combineReports (upperReportField c13440.val) (upperReportField c13472.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_415 : ReportFamily HighOK highMeasure 13440 64 sum_415 :=
  ReportFamily.append s13440 s13472 (by decide +kernel)

def sum_416 := combineReports (upperReportField c13504.val) (upperReportField c13536.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_416 : ReportFamily HighOK highMeasure 13504 64 sum_416 :=
  ReportFamily.append s13504 s13536 (by decide +kernel)

def sum_417 := combineReports sum_415 sum_416
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_417 : ReportFamily HighOK highMeasure 13440 128 sum_417 :=
  ReportFamily.append sumProof_415 sumProof_416 (by decide +kernel)

def sum_418 := combineReports sum_414 sum_417
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_418 : ReportFamily HighOK highMeasure 13344 224 sum_418 :=
  ReportFamily.append sumProof_414 sumProof_417 (by decide +kernel)

def sum_419 := combineReports sum_412 sum_418
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_419 : ReportFamily HighOK highMeasure 13120 448 sum_419 :=
  ReportFamily.append sumProof_412 sumProof_418 (by decide +kernel)

def sum_420 := combineReports (upperReportField c13600.val) (upperReportField c13632.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_420 : ReportFamily HighOK highMeasure 13600 64 sum_420 :=
  ReportFamily.append s13600 s13632 (by decide +kernel)

def sum_421 := combineReports (upperReportField c13568.val) sum_420
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_421 : ReportFamily HighOK highMeasure 13568 96 sum_421 :=
  ReportFamily.append s13568 sumProof_420 (by decide +kernel)

def sum_422 := combineReports (upperReportField c13664.val) (upperReportField c13696.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_422 : ReportFamily HighOK highMeasure 13664 64 sum_422 :=
  ReportFamily.append s13664 s13696 (by decide +kernel)

def sum_423 := combineReports (upperReportField c13728.val) (upperReportField c13760.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_423 : ReportFamily HighOK highMeasure 13728 64 sum_423 :=
  ReportFamily.append s13728 s13760 (by decide +kernel)

def sum_424 := combineReports sum_422 sum_423
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_424 : ReportFamily HighOK highMeasure 13664 128 sum_424 :=
  ReportFamily.append sumProof_422 sumProof_423 (by decide +kernel)

def sum_425 := combineReports sum_421 sum_424
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_425 : ReportFamily HighOK highMeasure 13568 224 sum_425 :=
  ReportFamily.append sumProof_421 sumProof_424 (by decide +kernel)

def sum_426 := combineReports (upperReportField c13792.val) (upperReportField c13824.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_426 : ReportFamily HighOK highMeasure 13792 64 sum_426 :=
  ReportFamily.append s13792 s13824 (by decide +kernel)

def sum_427 := combineReports (upperReportField c13856.val) (upperReportField c13888.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_427 : ReportFamily HighOK highMeasure 13856 64 sum_427 :=
  ReportFamily.append s13856 s13888 (by decide +kernel)

def sum_428 := combineReports sum_426 sum_427
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_428 : ReportFamily HighOK highMeasure 13792 128 sum_428 :=
  ReportFamily.append sumProof_426 sumProof_427 (by decide +kernel)

def sum_429 := combineReports (upperReportField c13920.val) (upperReportField c13952.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_429 : ReportFamily HighOK highMeasure 13920 64 sum_429 :=
  ReportFamily.append s13920 s13952 (by decide +kernel)

def sum_430 := combineReports (upperReportField c13984.val) (upperReportField c14016.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_430 : ReportFamily HighOK highMeasure 13984 64 sum_430 :=
  ReportFamily.append s13984 s14016 (by decide +kernel)

def sum_431 := combineReports sum_429 sum_430
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_431 : ReportFamily HighOK highMeasure 13920 128 sum_431 :=
  ReportFamily.append sumProof_429 sumProof_430 (by decide +kernel)

def sum_432 := combineReports sum_428 sum_431
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_432 : ReportFamily HighOK highMeasure 13792 256 sum_432 :=
  ReportFamily.append sumProof_428 sumProof_431 (by decide +kernel)

def sum_433 := combineReports sum_425 sum_432
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_433 : ReportFamily HighOK highMeasure 13568 480 sum_433 :=
  ReportFamily.append sumProof_425 sumProof_432 (by decide +kernel)

def sum_434 := combineReports sum_419 sum_433
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_434 : ReportFamily HighOK highMeasure 13120 928 sum_434 :=
  ReportFamily.append sumProof_419 sumProof_433 (by decide +kernel)

def sum_435 := combineReports (upperReportField c14080.val) (upperReportField c14112.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_435 : ReportFamily HighOK highMeasure 14080 64 sum_435 :=
  ReportFamily.append s14080 s14112 (by decide +kernel)

def sum_436 := combineReports (upperReportField c14048.val) sum_435
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_436 : ReportFamily HighOK highMeasure 14048 96 sum_436 :=
  ReportFamily.append s14048 sumProof_435 (by decide +kernel)

def sum_437 := combineReports (upperReportField c14144.val) (upperReportField c14176.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_437 : ReportFamily HighOK highMeasure 14144 64 sum_437 :=
  ReportFamily.append s14144 s14176 (by decide +kernel)

def sum_438 := combineReports (upperReportField c14208.val) (upperReportField c14240.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_438 : ReportFamily HighOK highMeasure 14208 64 sum_438 :=
  ReportFamily.append s14208 s14240 (by decide +kernel)

def sum_439 := combineReports sum_437 sum_438
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_439 : ReportFamily HighOK highMeasure 14144 128 sum_439 :=
  ReportFamily.append sumProof_437 sumProof_438 (by decide +kernel)

def sum_440 := combineReports sum_436 sum_439
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_440 : ReportFamily HighOK highMeasure 14048 224 sum_440 :=
  ReportFamily.append sumProof_436 sumProof_439 (by decide +kernel)

def sum_441 := combineReports (upperReportField c14272.val) (upperReportField c14304.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_441 : ReportFamily HighOK highMeasure 14272 64 sum_441 :=
  ReportFamily.append s14272 s14304 (by decide +kernel)

def sum_442 := combineReports (upperReportField c14336.val) (upperReportField c14368.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_442 : ReportFamily HighOK highMeasure 14336 64 sum_442 :=
  ReportFamily.append s14336 s14368 (by decide +kernel)

def sum_443 := combineReports sum_441 sum_442
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_443 : ReportFamily HighOK highMeasure 14272 128 sum_443 :=
  ReportFamily.append sumProof_441 sumProof_442 (by decide +kernel)

def sum_444 := combineReports (upperReportField c14400.val) (upperReportField c14432.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_444 : ReportFamily HighOK highMeasure 14400 64 sum_444 :=
  ReportFamily.append s14400 s14432 (by decide +kernel)

def sum_445 := combineReports (upperReportField c14464.val) (upperReportField c14496.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_445 : ReportFamily HighOK highMeasure 14464 64 sum_445 :=
  ReportFamily.append s14464 s14496 (by decide +kernel)

def sum_446 := combineReports sum_444 sum_445
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_446 : ReportFamily HighOK highMeasure 14400 128 sum_446 :=
  ReportFamily.append sumProof_444 sumProof_445 (by decide +kernel)

def sum_447 := combineReports sum_443 sum_446
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_447 : ReportFamily HighOK highMeasure 14272 256 sum_447 :=
  ReportFamily.append sumProof_443 sumProof_446 (by decide +kernel)

def sum_448 := combineReports sum_440 sum_447
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_448 : ReportFamily HighOK highMeasure 14048 480 sum_448 :=
  ReportFamily.append sumProof_440 sumProof_447 (by decide +kernel)

def sum_449 := combineReports (upperReportField c14560.val) (upperReportField c14592.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_449 : ReportFamily HighOK highMeasure 14560 64 sum_449 :=
  ReportFamily.append s14560 s14592 (by decide +kernel)

def sum_450 := combineReports (upperReportField c14528.val) sum_449
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_450 : ReportFamily HighOK highMeasure 14528 96 sum_450 :=
  ReportFamily.append s14528 sumProof_449 (by decide +kernel)

def sum_451 := combineReports (upperReportField c14624.val) (upperReportField c14656.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_451 : ReportFamily HighOK highMeasure 14624 64 sum_451 :=
  ReportFamily.append s14624 s14656 (by decide +kernel)

def sum_452 := combineReports (upperReportField c14688.val) (upperReportField c14720.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_452 : ReportFamily HighOK highMeasure 14688 64 sum_452 :=
  ReportFamily.append s14688 s14720 (by decide +kernel)

def sum_453 := combineReports sum_451 sum_452
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_453 : ReportFamily HighOK highMeasure 14624 128 sum_453 :=
  ReportFamily.append sumProof_451 sumProof_452 (by decide +kernel)

def sum_454 := combineReports sum_450 sum_453
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_454 : ReportFamily HighOK highMeasure 14528 224 sum_454 :=
  ReportFamily.append sumProof_450 sumProof_453 (by decide +kernel)

def sum_455 := combineReports (upperReportField c14752.val) (upperReportField c14784.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_455 : ReportFamily HighOK highMeasure 14752 64 sum_455 :=
  ReportFamily.append s14752 s14784 (by decide +kernel)

def sum_456 := combineReports (upperReportField c14816.val) (upperReportField c14848.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_456 : ReportFamily HighOK highMeasure 14816 64 sum_456 :=
  ReportFamily.append s14816 s14848 (by decide +kernel)

def sum_457 := combineReports sum_455 sum_456
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_457 : ReportFamily HighOK highMeasure 14752 128 sum_457 :=
  ReportFamily.append sumProof_455 sumProof_456 (by decide +kernel)

def sum_458 := combineReports (upperReportField c14880.val) (upperReportField c14912.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_458 : ReportFamily HighOK highMeasure 14880 64 sum_458 :=
  ReportFamily.append s14880 s14912 (by decide +kernel)

def sum_459 := combineReports (upperReportField c14944.val) (upperReportField c14976.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_459 : ReportFamily HighOK highMeasure 14944 64 sum_459 :=
  ReportFamily.append s14944 s14976 (by decide +kernel)

def sum_460 := combineReports sum_458 sum_459
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_460 : ReportFamily HighOK highMeasure 14880 128 sum_460 :=
  ReportFamily.append sumProof_458 sumProof_459 (by decide +kernel)

def sum_461 := combineReports sum_457 sum_460
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_461 : ReportFamily HighOK highMeasure 14752 256 sum_461 :=
  ReportFamily.append sumProof_457 sumProof_460 (by decide +kernel)

def sum_462 := combineReports sum_454 sum_461
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_462 : ReportFamily HighOK highMeasure 14528 480 sum_462 :=
  ReportFamily.append sumProof_454 sumProof_461 (by decide +kernel)

def sum_463 := combineReports sum_448 sum_462
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_463 : ReportFamily HighOK highMeasure 14048 960 sum_463 :=
  ReportFamily.append sumProof_448 sumProof_462 (by decide +kernel)

def sum_464 := combineReports sum_434 sum_463
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_464 : ReportFamily HighOK highMeasure 13120 1888 sum_464 :=
  ReportFamily.append sumProof_434 sumProof_463 (by decide +kernel)

def sum_465 := combineReports sum_406 sum_464
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_465 : ReportFamily HighOK highMeasure 11232 3776 sum_465 :=
  ReportFamily.append sumProof_406 sumProof_464 (by decide +kernel)

def sum_466 := combineReports sum_348 sum_465
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_466 : ReportFamily HighOK highMeasure 7488 7520 sum_466 :=
  ReportFamily.append sumProof_348 sumProof_465 (by decide +kernel)

def sum_467 := combineReports sum_232 sum_466
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_467 : ReportFamily HighOK highMeasure 0 15008 sum_467 :=
  ReportFamily.append sumProof_232 sumProof_466 (by decide +kernel)

def sum_468 := combineReports (upperReportField c15040.val) (upperReportField c15072.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_468 : ReportFamily HighOK highMeasure 15040 64 sum_468 :=
  ReportFamily.append s15040 s15072 (by decide +kernel)

def sum_469 := combineReports (upperReportField c15008.val) sum_468
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_469 : ReportFamily HighOK highMeasure 15008 96 sum_469 :=
  ReportFamily.append s15008 sumProof_468 (by decide +kernel)

def sum_470 := combineReports (upperReportField c15104.val) (upperReportField c15136.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_470 : ReportFamily HighOK highMeasure 15104 64 sum_470 :=
  ReportFamily.append s15104 s15136 (by decide +kernel)

def sum_471 := combineReports (upperReportField c15168.val) (upperReportField c15200.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_471 : ReportFamily HighOK highMeasure 15168 64 sum_471 :=
  ReportFamily.append s15168 s15200 (by decide +kernel)

def sum_472 := combineReports sum_470 sum_471
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_472 : ReportFamily HighOK highMeasure 15104 128 sum_472 :=
  ReportFamily.append sumProof_470 sumProof_471 (by decide +kernel)

def sum_473 := combineReports sum_469 sum_472
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_473 : ReportFamily HighOK highMeasure 15008 224 sum_473 :=
  ReportFamily.append sumProof_469 sumProof_472 (by decide +kernel)

def sum_474 := combineReports (upperReportField c15264.val) (upperReportField c15296.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_474 : ReportFamily HighOK highMeasure 15264 64 sum_474 :=
  ReportFamily.append s15264 s15296 (by decide +kernel)

def sum_475 := combineReports (upperReportField c15232.val) sum_474
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_475 : ReportFamily HighOK highMeasure 15232 96 sum_475 :=
  ReportFamily.append s15232 sumProof_474 (by decide +kernel)

def sum_476 := combineReports (upperReportField c15328.val) (upperReportField c15360.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_476 : ReportFamily HighOK highMeasure 15328 64 sum_476 :=
  ReportFamily.append s15328 s15360 (by decide +kernel)

def sum_477 := combineReports (upperReportField c15392.val) (upperReportField c15424.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_477 : ReportFamily HighOK highMeasure 15392 64 sum_477 :=
  ReportFamily.append s15392 s15424 (by decide +kernel)

def sum_478 := combineReports sum_476 sum_477
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_478 : ReportFamily HighOK highMeasure 15328 128 sum_478 :=
  ReportFamily.append sumProof_476 sumProof_477 (by decide +kernel)

def sum_479 := combineReports sum_475 sum_478
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_479 : ReportFamily HighOK highMeasure 15232 224 sum_479 :=
  ReportFamily.append sumProof_475 sumProof_478 (by decide +kernel)

def sum_480 := combineReports sum_473 sum_479
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_480 : ReportFamily HighOK highMeasure 15008 448 sum_480 :=
  ReportFamily.append sumProof_473 sumProof_479 (by decide +kernel)

def sum_481 := combineReports (upperReportField c15488.val) (upperReportField c15520.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_481 : ReportFamily HighOK highMeasure 15488 64 sum_481 :=
  ReportFamily.append s15488 s15520 (by decide +kernel)

def sum_482 := combineReports (upperReportField c15456.val) sum_481
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_482 : ReportFamily HighOK highMeasure 15456 96 sum_482 :=
  ReportFamily.append s15456 sumProof_481 (by decide +kernel)

def sum_483 := combineReports (upperReportField c15552.val) (upperReportField c15584.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_483 : ReportFamily HighOK highMeasure 15552 64 sum_483 :=
  ReportFamily.append s15552 s15584 (by decide +kernel)

def sum_484 := combineReports (upperReportField c15616.val) (upperReportField c15648.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_484 : ReportFamily HighOK highMeasure 15616 64 sum_484 :=
  ReportFamily.append s15616 s15648 (by decide +kernel)

def sum_485 := combineReports sum_483 sum_484
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_485 : ReportFamily HighOK highMeasure 15552 128 sum_485 :=
  ReportFamily.append sumProof_483 sumProof_484 (by decide +kernel)

def sum_486 := combineReports sum_482 sum_485
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_486 : ReportFamily HighOK highMeasure 15456 224 sum_486 :=
  ReportFamily.append sumProof_482 sumProof_485 (by decide +kernel)

def sum_487 := combineReports (upperReportField c15680.val) (upperReportField c15712.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_487 : ReportFamily HighOK highMeasure 15680 64 sum_487 :=
  ReportFamily.append s15680 s15712 (by decide +kernel)

def sum_488 := combineReports (upperReportField c15744.val) (upperReportField c15776.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_488 : ReportFamily HighOK highMeasure 15744 64 sum_488 :=
  ReportFamily.append s15744 s15776 (by decide +kernel)

def sum_489 := combineReports sum_487 sum_488
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_489 : ReportFamily HighOK highMeasure 15680 128 sum_489 :=
  ReportFamily.append sumProof_487 sumProof_488 (by decide +kernel)

def sum_490 := combineReports (upperReportField c15808.val) (upperReportField c15840.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_490 : ReportFamily HighOK highMeasure 15808 64 sum_490 :=
  ReportFamily.append s15808 s15840 (by decide +kernel)

def sum_491 := combineReports (upperReportField c15872.val) (upperReportField c15904.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_491 : ReportFamily HighOK highMeasure 15872 64 sum_491 :=
  ReportFamily.append s15872 s15904 (by decide +kernel)

def sum_492 := combineReports sum_490 sum_491
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_492 : ReportFamily HighOK highMeasure 15808 128 sum_492 :=
  ReportFamily.append sumProof_490 sumProof_491 (by decide +kernel)

def sum_493 := combineReports sum_489 sum_492
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_493 : ReportFamily HighOK highMeasure 15680 256 sum_493 :=
  ReportFamily.append sumProof_489 sumProof_492 (by decide +kernel)

def sum_494 := combineReports sum_486 sum_493
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_494 : ReportFamily HighOK highMeasure 15456 480 sum_494 :=
  ReportFamily.append sumProof_486 sumProof_493 (by decide +kernel)

def sum_495 := combineReports sum_480 sum_494
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_495 : ReportFamily HighOK highMeasure 15008 928 sum_495 :=
  ReportFamily.append sumProof_480 sumProof_494 (by decide +kernel)

def sum_496 := combineReports (upperReportField c15968.val) (upperReportField c16000.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_496 : ReportFamily HighOK highMeasure 15968 64 sum_496 :=
  ReportFamily.append s15968 s16000 (by decide +kernel)

def sum_497 := combineReports (upperReportField c15936.val) sum_496
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_497 : ReportFamily HighOK highMeasure 15936 96 sum_497 :=
  ReportFamily.append s15936 sumProof_496 (by decide +kernel)

def sum_498 := combineReports (upperReportField c16032.val) (upperReportField c16064.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_498 : ReportFamily HighOK highMeasure 16032 64 sum_498 :=
  ReportFamily.append s16032 s16064 (by decide +kernel)

def sum_499 := combineReports (upperReportField c16096.val) (upperReportField c16128.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_499 : ReportFamily HighOK highMeasure 16096 64 sum_499 :=
  ReportFamily.append s16096 s16128 (by decide +kernel)

def sum_500 := combineReports sum_498 sum_499
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_500 : ReportFamily HighOK highMeasure 16032 128 sum_500 :=
  ReportFamily.append sumProof_498 sumProof_499 (by decide +kernel)

def sum_501 := combineReports sum_497 sum_500
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_501 : ReportFamily HighOK highMeasure 15936 224 sum_501 :=
  ReportFamily.append sumProof_497 sumProof_500 (by decide +kernel)

def sum_502 := combineReports (upperReportField c16192.val) (upperReportField c16224.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_502 : ReportFamily HighOK highMeasure 16192 64 sum_502 :=
  ReportFamily.append s16192 s16224 (by decide +kernel)

def sum_503 := combineReports (upperReportField c16160.val) sum_502
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_503 : ReportFamily HighOK highMeasure 16160 96 sum_503 :=
  ReportFamily.append s16160 sumProof_502 (by decide +kernel)

def sum_504 := combineReports (upperReportField c16256.val) (upperReportField c16288.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_504 : ReportFamily HighOK highMeasure 16256 64 sum_504 :=
  ReportFamily.append s16256 s16288 (by decide +kernel)

def sum_505 := combineReports (upperReportField c16320.val) (upperReportField c16352.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_505 : ReportFamily HighOK highMeasure 16320 64 sum_505 :=
  ReportFamily.append s16320 s16352 (by decide +kernel)

def sum_506 := combineReports sum_504 sum_505
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_506 : ReportFamily HighOK highMeasure 16256 128 sum_506 :=
  ReportFamily.append sumProof_504 sumProof_505 (by decide +kernel)

def sum_507 := combineReports sum_503 sum_506
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_507 : ReportFamily HighOK highMeasure 16160 224 sum_507 :=
  ReportFamily.append sumProof_503 sumProof_506 (by decide +kernel)

def sum_508 := combineReports sum_501 sum_507
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_508 : ReportFamily HighOK highMeasure 15936 448 sum_508 :=
  ReportFamily.append sumProof_501 sumProof_507 (by decide +kernel)

def sum_509 := combineReports (upperReportField c16416.val) (upperReportField c16448.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_509 : ReportFamily HighOK highMeasure 16416 64 sum_509 :=
  ReportFamily.append s16416 s16448 (by decide +kernel)

def sum_510 := combineReports (upperReportField c16384.val) sum_509
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_510 : ReportFamily HighOK highMeasure 16384 96 sum_510 :=
  ReportFamily.append s16384 sumProof_509 (by decide +kernel)

def sum_511 := combineReports (upperReportField c16480.val) (upperReportField c16512.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_511 : ReportFamily HighOK highMeasure 16480 64 sum_511 :=
  ReportFamily.append s16480 s16512 (by decide +kernel)

def sum_512 := combineReports (upperReportField c16544.val) (upperReportField c16576.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_512 : ReportFamily HighOK highMeasure 16544 64 sum_512 :=
  ReportFamily.append s16544 s16576 (by decide +kernel)

def sum_513 := combineReports sum_511 sum_512
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_513 : ReportFamily HighOK highMeasure 16480 128 sum_513 :=
  ReportFamily.append sumProof_511 sumProof_512 (by decide +kernel)

def sum_514 := combineReports sum_510 sum_513
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_514 : ReportFamily HighOK highMeasure 16384 224 sum_514 :=
  ReportFamily.append sumProof_510 sumProof_513 (by decide +kernel)

def sum_515 := combineReports (upperReportField c16608.val) (upperReportField c16640.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_515 : ReportFamily HighOK highMeasure 16608 64 sum_515 :=
  ReportFamily.append s16608 s16640 (by decide +kernel)

def sum_516 := combineReports (upperReportField c16672.val) (upperReportField c16704.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_516 : ReportFamily HighOK highMeasure 16672 64 sum_516 :=
  ReportFamily.append s16672 s16704 (by decide +kernel)

def sum_517 := combineReports sum_515 sum_516
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_517 : ReportFamily HighOK highMeasure 16608 128 sum_517 :=
  ReportFamily.append sumProof_515 sumProof_516 (by decide +kernel)

def sum_518 := combineReports (upperReportField c16736.val) (upperReportField c16768.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_518 : ReportFamily HighOK highMeasure 16736 64 sum_518 :=
  ReportFamily.append s16736 s16768 (by decide +kernel)

def sum_519 := combineReports (upperReportField c16800.val) (upperReportField c16832.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_519 : ReportFamily HighOK highMeasure 16800 64 sum_519 :=
  ReportFamily.append s16800 s16832 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end
