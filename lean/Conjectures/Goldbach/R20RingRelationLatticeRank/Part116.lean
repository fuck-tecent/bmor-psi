import Conjectures.Goldbach.R20RingRelationLatticeRank.Part069
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part094
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part100
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part111
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part115

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

def sum_520 := combineReports sum_518 sum_519
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_520 : ReportFamily HighOK highMeasure 16736 128 sum_520 :=
  ReportFamily.append sumProof_518 sumProof_519 (by decide +kernel)

def sum_521 := combineReports sum_517 sum_520
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_521 : ReportFamily HighOK highMeasure 16608 256 sum_521 :=
  ReportFamily.append sumProof_517 sumProof_520 (by decide +kernel)

def sum_522 := combineReports sum_514 sum_521
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_522 : ReportFamily HighOK highMeasure 16384 480 sum_522 :=
  ReportFamily.append sumProof_514 sumProof_521 (by decide +kernel)

def sum_523 := combineReports sum_508 sum_522
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_523 : ReportFamily HighOK highMeasure 15936 928 sum_523 :=
  ReportFamily.append sumProof_508 sumProof_522 (by decide +kernel)

def sum_524 := combineReports sum_495 sum_523
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_524 : ReportFamily HighOK highMeasure 15008 1856 sum_524 :=
  ReportFamily.append sumProof_495 sumProof_523 (by decide +kernel)

def sum_525 := combineReports (upperReportField c16896.val) (upperReportField c16928.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_525 : ReportFamily HighOK highMeasure 16896 64 sum_525 :=
  ReportFamily.append s16896 s16928 (by decide +kernel)

def sum_526 := combineReports (upperReportField c16864.val) sum_525
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_526 : ReportFamily HighOK highMeasure 16864 96 sum_526 :=
  ReportFamily.append s16864 sumProof_525 (by decide +kernel)

def sum_527 := combineReports (upperReportField c16960.val) (upperReportField c16992.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_527 : ReportFamily HighOK highMeasure 16960 64 sum_527 :=
  ReportFamily.append s16960 s16992 (by decide +kernel)

def sum_528 := combineReports (upperReportField c17024.val) (upperReportField c17056.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_528 : ReportFamily HighOK highMeasure 17024 64 sum_528 :=
  ReportFamily.append s17024 s17056 (by decide +kernel)

def sum_529 := combineReports sum_527 sum_528
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_529 : ReportFamily HighOK highMeasure 16960 128 sum_529 :=
  ReportFamily.append sumProof_527 sumProof_528 (by decide +kernel)

def sum_530 := combineReports sum_526 sum_529
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_530 : ReportFamily HighOK highMeasure 16864 224 sum_530 :=
  ReportFamily.append sumProof_526 sumProof_529 (by decide +kernel)

def sum_531 := combineReports (upperReportField c17120.val) (upperReportField c17152.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_531 : ReportFamily HighOK highMeasure 17120 64 sum_531 :=
  ReportFamily.append s17120 s17152 (by decide +kernel)

def sum_532 := combineReports (upperReportField c17088.val) sum_531
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_532 : ReportFamily HighOK highMeasure 17088 96 sum_532 :=
  ReportFamily.append s17088 sumProof_531 (by decide +kernel)

def sum_533 := combineReports (upperReportField c17184.val) (upperReportField c17216.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_533 : ReportFamily HighOK highMeasure 17184 64 sum_533 :=
  ReportFamily.append s17184 s17216 (by decide +kernel)

def sum_534 := combineReports (upperReportField c17248.val) (upperReportField c17280.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_534 : ReportFamily HighOK highMeasure 17248 64 sum_534 :=
  ReportFamily.append s17248 s17280 (by decide +kernel)

def sum_535 := combineReports sum_533 sum_534
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_535 : ReportFamily HighOK highMeasure 17184 128 sum_535 :=
  ReportFamily.append sumProof_533 sumProof_534 (by decide +kernel)

def sum_536 := combineReports sum_532 sum_535
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_536 : ReportFamily HighOK highMeasure 17088 224 sum_536 :=
  ReportFamily.append sumProof_532 sumProof_535 (by decide +kernel)

def sum_537 := combineReports sum_530 sum_536
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_537 : ReportFamily HighOK highMeasure 16864 448 sum_537 :=
  ReportFamily.append sumProof_530 sumProof_536 (by decide +kernel)

def sum_538 := combineReports (upperReportField c17344.val) (upperReportField c17376.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_538 : ReportFamily HighOK highMeasure 17344 64 sum_538 :=
  ReportFamily.append s17344 s17376 (by decide +kernel)

def sum_539 := combineReports (upperReportField c17312.val) sum_538
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_539 : ReportFamily HighOK highMeasure 17312 96 sum_539 :=
  ReportFamily.append s17312 sumProof_538 (by decide +kernel)

def sum_540 := combineReports (upperReportField c17408.val) (upperReportField c17440.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_540 : ReportFamily HighOK highMeasure 17408 64 sum_540 :=
  ReportFamily.append s17408 s17440 (by decide +kernel)

def sum_541 := combineReports (upperReportField c17472.val) (upperReportField c17504.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_541 : ReportFamily HighOK highMeasure 17472 64 sum_541 :=
  ReportFamily.append s17472 s17504 (by decide +kernel)

def sum_542 := combineReports sum_540 sum_541
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_542 : ReportFamily HighOK highMeasure 17408 128 sum_542 :=
  ReportFamily.append sumProof_540 sumProof_541 (by decide +kernel)

def sum_543 := combineReports sum_539 sum_542
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_543 : ReportFamily HighOK highMeasure 17312 224 sum_543 :=
  ReportFamily.append sumProof_539 sumProof_542 (by decide +kernel)

def sum_544 := combineReports (upperReportField c17536.val) (upperReportField c17568.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_544 : ReportFamily HighOK highMeasure 17536 64 sum_544 :=
  ReportFamily.append s17536 s17568 (by decide +kernel)

def sum_545 := combineReports (upperReportField c17600.val) (upperReportField c17632.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_545 : ReportFamily HighOK highMeasure 17600 64 sum_545 :=
  ReportFamily.append s17600 s17632 (by decide +kernel)

def sum_546 := combineReports sum_544 sum_545
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_546 : ReportFamily HighOK highMeasure 17536 128 sum_546 :=
  ReportFamily.append sumProof_544 sumProof_545 (by decide +kernel)

def sum_547 := combineReports (upperReportField c17664.val) (upperReportField c17696.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_547 : ReportFamily HighOK highMeasure 17664 64 sum_547 :=
  ReportFamily.append s17664 s17696 (by decide +kernel)

def sum_548 := combineReports (upperReportField c17728.val) (upperReportField c17760.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_548 : ReportFamily HighOK highMeasure 17728 64 sum_548 :=
  ReportFamily.append s17728 s17760 (by decide +kernel)

def sum_549 := combineReports sum_547 sum_548
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_549 : ReportFamily HighOK highMeasure 17664 128 sum_549 :=
  ReportFamily.append sumProof_547 sumProof_548 (by decide +kernel)

def sum_550 := combineReports sum_546 sum_549
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_550 : ReportFamily HighOK highMeasure 17536 256 sum_550 :=
  ReportFamily.append sumProof_546 sumProof_549 (by decide +kernel)

def sum_551 := combineReports sum_543 sum_550
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_551 : ReportFamily HighOK highMeasure 17312 480 sum_551 :=
  ReportFamily.append sumProof_543 sumProof_550 (by decide +kernel)

def sum_552 := combineReports sum_537 sum_551
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_552 : ReportFamily HighOK highMeasure 16864 928 sum_552 :=
  ReportFamily.append sumProof_537 sumProof_551 (by decide +kernel)

def sum_553 := combineReports (upperReportField c17824.val) (upperReportField c17856.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_553 : ReportFamily HighOK highMeasure 17824 64 sum_553 :=
  ReportFamily.append s17824 s17856 (by decide +kernel)

def sum_554 := combineReports (upperReportField c17792.val) sum_553
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_554 : ReportFamily HighOK highMeasure 17792 96 sum_554 :=
  ReportFamily.append s17792 sumProof_553 (by decide +kernel)

def sum_555 := combineReports (upperReportField c17888.val) (upperReportField c17920.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_555 : ReportFamily HighOK highMeasure 17888 64 sum_555 :=
  ReportFamily.append s17888 s17920 (by decide +kernel)

def sum_556 := combineReports (upperReportField c17952.val) (upperReportField c17984.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_556 : ReportFamily HighOK highMeasure 17952 64 sum_556 :=
  ReportFamily.append s17952 s17984 (by decide +kernel)

def sum_557 := combineReports sum_555 sum_556
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_557 : ReportFamily HighOK highMeasure 17888 128 sum_557 :=
  ReportFamily.append sumProof_555 sumProof_556 (by decide +kernel)

def sum_558 := combineReports sum_554 sum_557
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_558 : ReportFamily HighOK highMeasure 17792 224 sum_558 :=
  ReportFamily.append sumProof_554 sumProof_557 (by decide +kernel)

def sum_559 := combineReports (upperReportField c18016.val) (upperReportField c18048.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_559 : ReportFamily HighOK highMeasure 18016 64 sum_559 :=
  ReportFamily.append s18016 s18048 (by decide +kernel)

def sum_560 := combineReports (upperReportField c18080.val) (upperReportField c18112.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_560 : ReportFamily HighOK highMeasure 18080 64 sum_560 :=
  ReportFamily.append s18080 s18112 (by decide +kernel)

def sum_561 := combineReports sum_559 sum_560
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_561 : ReportFamily HighOK highMeasure 18016 128 sum_561 :=
  ReportFamily.append sumProof_559 sumProof_560 (by decide +kernel)

def sum_562 := combineReports (upperReportField c18144.val) (upperReportField c18176.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_562 : ReportFamily HighOK highMeasure 18144 64 sum_562 :=
  ReportFamily.append s18144 s18176 (by decide +kernel)

def sum_563 := combineReports (upperReportField c18208.val) (upperReportField c18240.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_563 : ReportFamily HighOK highMeasure 18208 64 sum_563 :=
  ReportFamily.append s18208 s18240 (by decide +kernel)

def sum_564 := combineReports sum_562 sum_563
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_564 : ReportFamily HighOK highMeasure 18144 128 sum_564 :=
  ReportFamily.append sumProof_562 sumProof_563 (by decide +kernel)

def sum_565 := combineReports sum_561 sum_564
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_565 : ReportFamily HighOK highMeasure 18016 256 sum_565 :=
  ReportFamily.append sumProof_561 sumProof_564 (by decide +kernel)

def sum_566 := combineReports sum_558 sum_565
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_566 : ReportFamily HighOK highMeasure 17792 480 sum_566 :=
  ReportFamily.append sumProof_558 sumProof_565 (by decide +kernel)

def sum_567 := combineReports (upperReportField c18304.val) (upperReportField c18336.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_567 : ReportFamily HighOK highMeasure 18304 64 sum_567 :=
  ReportFamily.append s18304 s18336 (by decide +kernel)

def sum_568 := combineReports (upperReportField c18272.val) sum_567
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_568 : ReportFamily HighOK highMeasure 18272 96 sum_568 :=
  ReportFamily.append s18272 sumProof_567 (by decide +kernel)

def sum_569 := combineReports (upperReportField c18368.val) (upperReportField c18400.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_569 : ReportFamily HighOK highMeasure 18368 64 sum_569 :=
  ReportFamily.append s18368 s18400 (by decide +kernel)

def sum_570 := combineReports (upperReportField c18432.val) (upperReportField c18464.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_570 : ReportFamily HighOK highMeasure 18432 64 sum_570 :=
  ReportFamily.append s18432 s18464 (by decide +kernel)

def sum_571 := combineReports sum_569 sum_570
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_571 : ReportFamily HighOK highMeasure 18368 128 sum_571 :=
  ReportFamily.append sumProof_569 sumProof_570 (by decide +kernel)

def sum_572 := combineReports sum_568 sum_571
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_572 : ReportFamily HighOK highMeasure 18272 224 sum_572 :=
  ReportFamily.append sumProof_568 sumProof_571 (by decide +kernel)

def sum_573 := combineReports (upperReportField c18496.val) (upperReportField c18528.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_573 : ReportFamily HighOK highMeasure 18496 64 sum_573 :=
  ReportFamily.append s18496 s18528 (by decide +kernel)

def sum_574 := combineReports (upperReportField c18560.val) (upperReportField c18592.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_574 : ReportFamily HighOK highMeasure 18560 64 sum_574 :=
  ReportFamily.append s18560 s18592 (by decide +kernel)

def sum_575 := combineReports sum_573 sum_574
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_575 : ReportFamily HighOK highMeasure 18496 128 sum_575 :=
  ReportFamily.append sumProof_573 sumProof_574 (by decide +kernel)

def sum_576 := combineReports (upperReportField c18624.val) (upperReportField c18656.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_576 : ReportFamily HighOK highMeasure 18624 64 sum_576 :=
  ReportFamily.append s18624 s18656 (by decide +kernel)

def sum_577 := combineReports (upperReportField c18688.val) (upperReportField c18720.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_577 : ReportFamily HighOK highMeasure 18688 64 sum_577 :=
  ReportFamily.append s18688 s18720 (by decide +kernel)

def sum_578 := combineReports sum_576 sum_577
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_578 : ReportFamily HighOK highMeasure 18624 128 sum_578 :=
  ReportFamily.append sumProof_576 sumProof_577 (by decide +kernel)

def sum_579 := combineReports sum_575 sum_578
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_579 : ReportFamily HighOK highMeasure 18496 256 sum_579 :=
  ReportFamily.append sumProof_575 sumProof_578 (by decide +kernel)

def sum_580 := combineReports sum_572 sum_579
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_580 : ReportFamily HighOK highMeasure 18272 480 sum_580 :=
  ReportFamily.append sumProof_572 sumProof_579 (by decide +kernel)

def sum_581 := combineReports sum_566 sum_580
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_581 : ReportFamily HighOK highMeasure 17792 960 sum_581 :=
  ReportFamily.append sumProof_566 sumProof_580 (by decide +kernel)

def sum_582 := combineReports sum_552 sum_581
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_582 : ReportFamily HighOK highMeasure 16864 1888 sum_582 :=
  ReportFamily.append sumProof_552 sumProof_581 (by decide +kernel)

def sum_583 := combineReports sum_524 sum_582
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_583 : ReportFamily HighOK highMeasure 15008 3744 sum_583 :=
  ReportFamily.append sumProof_524 sumProof_582 (by decide +kernel)

def sum_584 := combineReports (upperReportField c18784.val) (upperReportField c18816.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_584 : ReportFamily HighOK highMeasure 18784 64 sum_584 :=
  ReportFamily.append s18784 s18816 (by decide +kernel)

def sum_585 := combineReports (upperReportField c18752.val) sum_584
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_585 : ReportFamily HighOK highMeasure 18752 96 sum_585 :=
  ReportFamily.append s18752 sumProof_584 (by decide +kernel)

def sum_586 := combineReports (upperReportField c18848.val) (upperReportField c18880.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_586 : ReportFamily HighOK highMeasure 18848 64 sum_586 :=
  ReportFamily.append s18848 s18880 (by decide +kernel)

def sum_587 := combineReports (upperReportField c18912.val) (upperReportField c18944.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_587 : ReportFamily HighOK highMeasure 18912 64 sum_587 :=
  ReportFamily.append s18912 s18944 (by decide +kernel)

def sum_588 := combineReports sum_586 sum_587
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_588 : ReportFamily HighOK highMeasure 18848 128 sum_588 :=
  ReportFamily.append sumProof_586 sumProof_587 (by decide +kernel)

def sum_589 := combineReports sum_585 sum_588
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_589 : ReportFamily HighOK highMeasure 18752 224 sum_589 :=
  ReportFamily.append sumProof_585 sumProof_588 (by decide +kernel)

def sum_590 := combineReports (upperReportField c19008.val) (upperReportField c19040.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_590 : ReportFamily HighOK highMeasure 19008 64 sum_590 :=
  ReportFamily.append s19008 s19040 (by decide +kernel)

def sum_591 := combineReports (upperReportField c18976.val) sum_590
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_591 : ReportFamily HighOK highMeasure 18976 96 sum_591 :=
  ReportFamily.append s18976 sumProof_590 (by decide +kernel)

def sum_592 := combineReports (upperReportField c19072.val) (upperReportField c19104.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_592 : ReportFamily HighOK highMeasure 19072 64 sum_592 :=
  ReportFamily.append s19072 s19104 (by decide +kernel)

def sum_593 := combineReports (upperReportField c19136.val) (upperReportField c19168.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_593 : ReportFamily HighOK highMeasure 19136 64 sum_593 :=
  ReportFamily.append s19136 s19168 (by decide +kernel)

def sum_594 := combineReports sum_592 sum_593
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_594 : ReportFamily HighOK highMeasure 19072 128 sum_594 :=
  ReportFamily.append sumProof_592 sumProof_593 (by decide +kernel)

def sum_595 := combineReports sum_591 sum_594
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_595 : ReportFamily HighOK highMeasure 18976 224 sum_595 :=
  ReportFamily.append sumProof_591 sumProof_594 (by decide +kernel)

def sum_596 := combineReports sum_589 sum_595
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_596 : ReportFamily HighOK highMeasure 18752 448 sum_596 :=
  ReportFamily.append sumProof_589 sumProof_595 (by decide +kernel)

def sum_597 := combineReports (upperReportField c19232.val) (upperReportField c19264.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_597 : ReportFamily HighOK highMeasure 19232 64 sum_597 :=
  ReportFamily.append s19232 s19264 (by decide +kernel)

def sum_598 := combineReports (upperReportField c19200.val) sum_597
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_598 : ReportFamily HighOK highMeasure 19200 96 sum_598 :=
  ReportFamily.append s19200 sumProof_597 (by decide +kernel)

def sum_599 := combineReports (upperReportField c19296.val) (upperReportField c19328.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_599 : ReportFamily HighOK highMeasure 19296 64 sum_599 :=
  ReportFamily.append s19296 s19328 (by decide +kernel)

def sum_600 := combineReports (upperReportField c19360.val) (upperReportField c19392.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_600 : ReportFamily HighOK highMeasure 19360 64 sum_600 :=
  ReportFamily.append s19360 s19392 (by decide +kernel)

def sum_601 := combineReports sum_599 sum_600
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_601 : ReportFamily HighOK highMeasure 19296 128 sum_601 :=
  ReportFamily.append sumProof_599 sumProof_600 (by decide +kernel)

def sum_602 := combineReports sum_598 sum_601
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_602 : ReportFamily HighOK highMeasure 19200 224 sum_602 :=
  ReportFamily.append sumProof_598 sumProof_601 (by decide +kernel)

def sum_603 := combineReports (upperReportField c19424.val) (upperReportField c19456.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_603 : ReportFamily HighOK highMeasure 19424 64 sum_603 :=
  ReportFamily.append s19424 s19456 (by decide +kernel)

def sum_604 := combineReports (upperReportField c19488.val) (upperReportField c19520.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_604 : ReportFamily HighOK highMeasure 19488 64 sum_604 :=
  ReportFamily.append s19488 s19520 (by decide +kernel)

def sum_605 := combineReports sum_603 sum_604
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_605 : ReportFamily HighOK highMeasure 19424 128 sum_605 :=
  ReportFamily.append sumProof_603 sumProof_604 (by decide +kernel)

def sum_606 := combineReports (upperReportField c19552.val) (upperReportField c19584.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_606 : ReportFamily HighOK highMeasure 19552 64 sum_606 :=
  ReportFamily.append s19552 s19584 (by decide +kernel)

def sum_607 := combineReports (upperReportField c19616.val) (upperReportField c19648.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_607 : ReportFamily HighOK highMeasure 19616 64 sum_607 :=
  ReportFamily.append s19616 s19648 (by decide +kernel)

def sum_608 := combineReports sum_606 sum_607
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_608 : ReportFamily HighOK highMeasure 19552 128 sum_608 :=
  ReportFamily.append sumProof_606 sumProof_607 (by decide +kernel)

def sum_609 := combineReports sum_605 sum_608
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_609 : ReportFamily HighOK highMeasure 19424 256 sum_609 :=
  ReportFamily.append sumProof_605 sumProof_608 (by decide +kernel)

def sum_610 := combineReports sum_602 sum_609
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_610 : ReportFamily HighOK highMeasure 19200 480 sum_610 :=
  ReportFamily.append sumProof_602 sumProof_609 (by decide +kernel)

def sum_611 := combineReports sum_596 sum_610
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_611 : ReportFamily HighOK highMeasure 18752 928 sum_611 :=
  ReportFamily.append sumProof_596 sumProof_610 (by decide +kernel)

def sum_612 := combineReports (upperReportField c19712.val) (upperReportField c19744.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_612 : ReportFamily HighOK highMeasure 19712 64 sum_612 :=
  ReportFamily.append s19712 s19744 (by decide +kernel)

def sum_613 := combineReports (upperReportField c19680.val) sum_612
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_613 : ReportFamily HighOK highMeasure 19680 96 sum_613 :=
  ReportFamily.append s19680 sumProof_612 (by decide +kernel)

def sum_614 := combineReports (upperReportField c19776.val) (upperReportField c19808.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_614 : ReportFamily HighOK highMeasure 19776 64 sum_614 :=
  ReportFamily.append s19776 s19808 (by decide +kernel)

def sum_615 := combineReports (upperReportField c19840.val) (upperReportField c19872.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_615 : ReportFamily HighOK highMeasure 19840 64 sum_615 :=
  ReportFamily.append s19840 s19872 (by decide +kernel)

def sum_616 := combineReports sum_614 sum_615
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_616 : ReportFamily HighOK highMeasure 19776 128 sum_616 :=
  ReportFamily.append sumProof_614 sumProof_615 (by decide +kernel)

def sum_617 := combineReports sum_613 sum_616
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_617 : ReportFamily HighOK highMeasure 19680 224 sum_617 :=
  ReportFamily.append sumProof_613 sumProof_616 (by decide +kernel)

def sum_618 := combineReports (upperReportField c19936.val) (upperReportField c19968.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_618 : ReportFamily HighOK highMeasure 19936 64 sum_618 :=
  ReportFamily.append s19936 s19968 (by decide +kernel)

def sum_619 := combineReports (upperReportField c19904.val) sum_618
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_619 : ReportFamily HighOK highMeasure 19904 96 sum_619 :=
  ReportFamily.append s19904 sumProof_618 (by decide +kernel)

def sum_620 := combineReports (upperReportField c20000.val) (upperReportField c20032.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_620 : ReportFamily HighOK highMeasure 20000 64 sum_620 :=
  ReportFamily.append s20000 s20032 (by decide +kernel)

def sum_621 := combineReports (upperReportField c20064.val) (upperReportField c20096.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_621 : ReportFamily HighOK highMeasure 20064 64 sum_621 :=
  ReportFamily.append s20064 s20096 (by decide +kernel)

def sum_622 := combineReports sum_620 sum_621
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_622 : ReportFamily HighOK highMeasure 20000 128 sum_622 :=
  ReportFamily.append sumProof_620 sumProof_621 (by decide +kernel)

def sum_623 := combineReports sum_619 sum_622
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_623 : ReportFamily HighOK highMeasure 19904 224 sum_623 :=
  ReportFamily.append sumProof_619 sumProof_622 (by decide +kernel)

def sum_624 := combineReports sum_617 sum_623
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_624 : ReportFamily HighOK highMeasure 19680 448 sum_624 :=
  ReportFamily.append sumProof_617 sumProof_623 (by decide +kernel)

def sum_625 := combineReports (upperReportField c20160.val) (upperReportField c20192.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_625 : ReportFamily HighOK highMeasure 20160 64 sum_625 :=
  ReportFamily.append s20160 s20192 (by decide +kernel)

def sum_626 := combineReports (upperReportField c20128.val) sum_625
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_626 : ReportFamily HighOK highMeasure 20128 96 sum_626 :=
  ReportFamily.append s20128 sumProof_625 (by decide +kernel)

def sum_627 := combineReports (upperReportField c20224.val) (upperReportField c20256.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_627 : ReportFamily HighOK highMeasure 20224 64 sum_627 :=
  ReportFamily.append s20224 s20256 (by decide +kernel)

def sum_628 := combineReports (upperReportField c20288.val) (upperReportField c20320.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_628 : ReportFamily HighOK highMeasure 20288 64 sum_628 :=
  ReportFamily.append s20288 s20320 (by decide +kernel)

def sum_629 := combineReports sum_627 sum_628
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_629 : ReportFamily HighOK highMeasure 20224 128 sum_629 :=
  ReportFamily.append sumProof_627 sumProof_628 (by decide +kernel)

def sum_630 := combineReports sum_626 sum_629
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_630 : ReportFamily HighOK highMeasure 20128 224 sum_630 :=
  ReportFamily.append sumProof_626 sumProof_629 (by decide +kernel)

def sum_631 := combineReports (upperReportField c20352.val) (upperReportField c20384.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_631 : ReportFamily HighOK highMeasure 20352 64 sum_631 :=
  ReportFamily.append s20352 s20384 (by decide +kernel)

def sum_632 := combineReports (upperReportField c20416.val) (upperReportField c20448.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_632 : ReportFamily HighOK highMeasure 20416 64 sum_632 :=
  ReportFamily.append s20416 s20448 (by decide +kernel)

def sum_633 := combineReports sum_631 sum_632
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_633 : ReportFamily HighOK highMeasure 20352 128 sum_633 :=
  ReportFamily.append sumProof_631 sumProof_632 (by decide +kernel)

def sum_634 := combineReports (upperReportField c20480.val) (upperReportField c20512.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_634 : ReportFamily HighOK highMeasure 20480 64 sum_634 :=
  ReportFamily.append s20480 s20512 (by decide +kernel)

def sum_635 := combineReports (upperReportField c20544.val) (upperReportField c20576.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_635 : ReportFamily HighOK highMeasure 20544 64 sum_635 :=
  ReportFamily.append s20544 s20576 (by decide +kernel)

def sum_636 := combineReports sum_634 sum_635
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_636 : ReportFamily HighOK highMeasure 20480 128 sum_636 :=
  ReportFamily.append sumProof_634 sumProof_635 (by decide +kernel)

def sum_637 := combineReports sum_633 sum_636
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_637 : ReportFamily HighOK highMeasure 20352 256 sum_637 :=
  ReportFamily.append sumProof_633 sumProof_636 (by decide +kernel)

def sum_638 := combineReports sum_630 sum_637
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_638 : ReportFamily HighOK highMeasure 20128 480 sum_638 :=
  ReportFamily.append sumProof_630 sumProof_637 (by decide +kernel)

def sum_639 := combineReports sum_624 sum_638
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_639 : ReportFamily HighOK highMeasure 19680 928 sum_639 :=
  ReportFamily.append sumProof_624 sumProof_638 (by decide +kernel)

def sum_640 := combineReports sum_611 sum_639
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_640 : ReportFamily HighOK highMeasure 18752 1856 sum_640 :=
  ReportFamily.append sumProof_611 sumProof_639 (by decide +kernel)

def sum_641 := combineReports (upperReportField c20640.val) (upperReportField c20672.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_641 : ReportFamily HighOK highMeasure 20640 64 sum_641 :=
  ReportFamily.append s20640 s20672 (by decide +kernel)

def sum_642 := combineReports (upperReportField c20608.val) sum_641
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_642 : ReportFamily HighOK highMeasure 20608 96 sum_642 :=
  ReportFamily.append s20608 sumProof_641 (by decide +kernel)

def sum_643 := combineReports (upperReportField c20704.val) (upperReportField c20736.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_643 : ReportFamily HighOK highMeasure 20704 64 sum_643 :=
  ReportFamily.append s20704 s20736 (by decide +kernel)

def sum_644 := combineReports (upperReportField c20768.val) (upperReportField c20800.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_644 : ReportFamily HighOK highMeasure 20768 64 sum_644 :=
  ReportFamily.append s20768 s20800 (by decide +kernel)

def sum_645 := combineReports sum_643 sum_644
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_645 : ReportFamily HighOK highMeasure 20704 128 sum_645 :=
  ReportFamily.append sumProof_643 sumProof_644 (by decide +kernel)

def sum_646 := combineReports sum_642 sum_645
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_646 : ReportFamily HighOK highMeasure 20608 224 sum_646 :=
  ReportFamily.append sumProof_642 sumProof_645 (by decide +kernel)

def sum_647 := combineReports (upperReportField c20864.val) (upperReportField c20896.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_647 : ReportFamily HighOK highMeasure 20864 64 sum_647 :=
  ReportFamily.append s20864 s20896 (by decide +kernel)

def sum_648 := combineReports (upperReportField c20832.val) sum_647
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_648 : ReportFamily HighOK highMeasure 20832 96 sum_648 :=
  ReportFamily.append s20832 sumProof_647 (by decide +kernel)

def sum_649 := combineReports (upperReportField c20928.val) (upperReportField c20960.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_649 : ReportFamily HighOK highMeasure 20928 64 sum_649 :=
  ReportFamily.append s20928 s20960 (by decide +kernel)

def sum_650 := combineReports (upperReportField c20992.val) (upperReportField c21024.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_650 : ReportFamily HighOK highMeasure 20992 64 sum_650 :=
  ReportFamily.append s20992 s21024 (by decide +kernel)

def sum_651 := combineReports sum_649 sum_650
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_651 : ReportFamily HighOK highMeasure 20928 128 sum_651 :=
  ReportFamily.append sumProof_649 sumProof_650 (by decide +kernel)

def sum_652 := combineReports sum_648 sum_651
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_652 : ReportFamily HighOK highMeasure 20832 224 sum_652 :=
  ReportFamily.append sumProof_648 sumProof_651 (by decide +kernel)

def sum_653 := combineReports sum_646 sum_652
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_653 : ReportFamily HighOK highMeasure 20608 448 sum_653 :=
  ReportFamily.append sumProof_646 sumProof_652 (by decide +kernel)

def sum_654 := combineReports (upperReportField c21088.val) (upperReportField c21120.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_654 : ReportFamily HighOK highMeasure 21088 64 sum_654 :=
  ReportFamily.append s21088 s21120 (by decide +kernel)

def sum_655 := combineReports (upperReportField c21056.val) sum_654
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_655 : ReportFamily HighOK highMeasure 21056 96 sum_655 :=
  ReportFamily.append s21056 sumProof_654 (by decide +kernel)

def sum_656 := combineReports (upperReportField c21152.val) (upperReportField c21184.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_656 : ReportFamily HighOK highMeasure 21152 64 sum_656 :=
  ReportFamily.append s21152 s21184 (by decide +kernel)

def sum_657 := combineReports (upperReportField c21216.val) (upperReportField c21248.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_657 : ReportFamily HighOK highMeasure 21216 64 sum_657 :=
  ReportFamily.append s21216 s21248 (by decide +kernel)

def sum_658 := combineReports sum_656 sum_657
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_658 : ReportFamily HighOK highMeasure 21152 128 sum_658 :=
  ReportFamily.append sumProof_656 sumProof_657 (by decide +kernel)

def sum_659 := combineReports sum_655 sum_658
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_659 : ReportFamily HighOK highMeasure 21056 224 sum_659 :=
  ReportFamily.append sumProof_655 sumProof_658 (by decide +kernel)

def sum_660 := combineReports (upperReportField c21280.val) (upperReportField c21312.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_660 : ReportFamily HighOK highMeasure 21280 64 sum_660 :=
  ReportFamily.append s21280 s21312 (by decide +kernel)

def sum_661 := combineReports (upperReportField c21344.val) (upperReportField c21376.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_661 : ReportFamily HighOK highMeasure 21344 64 sum_661 :=
  ReportFamily.append s21344 s21376 (by decide +kernel)

def sum_662 := combineReports sum_660 sum_661
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_662 : ReportFamily HighOK highMeasure 21280 128 sum_662 :=
  ReportFamily.append sumProof_660 sumProof_661 (by decide +kernel)

def sum_663 := combineReports (upperReportField c21408.val) (upperReportField c21440.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_663 : ReportFamily HighOK highMeasure 21408 64 sum_663 :=
  ReportFamily.append s21408 s21440 (by decide +kernel)

def sum_664 := combineReports (upperReportField c21472.val) (upperReportField c21504.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_664 : ReportFamily HighOK highMeasure 21472 64 sum_664 :=
  ReportFamily.append s21472 s21504 (by decide +kernel)

def sum_665 := combineReports sum_663 sum_664
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_665 : ReportFamily HighOK highMeasure 21408 128 sum_665 :=
  ReportFamily.append sumProof_663 sumProof_664 (by decide +kernel)

def sum_666 := combineReports sum_662 sum_665
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_666 : ReportFamily HighOK highMeasure 21280 256 sum_666 :=
  ReportFamily.append sumProof_662 sumProof_665 (by decide +kernel)

def sum_667 := combineReports sum_659 sum_666
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_667 : ReportFamily HighOK highMeasure 21056 480 sum_667 :=
  ReportFamily.append sumProof_659 sumProof_666 (by decide +kernel)

def sum_668 := combineReports sum_653 sum_667
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_668 : ReportFamily HighOK highMeasure 20608 928 sum_668 :=
  ReportFamily.append sumProof_653 sumProof_667 (by decide +kernel)

def sum_669 := combineReports (upperReportField c21568.val) (upperReportField c21600.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_669 : ReportFamily HighOK highMeasure 21568 64 sum_669 :=
  ReportFamily.append s21568 s21600 (by decide +kernel)

def sum_670 := combineReports (upperReportField c21536.val) sum_669
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_670 : ReportFamily HighOK highMeasure 21536 96 sum_670 :=
  ReportFamily.append s21536 sumProof_669 (by decide +kernel)

def sum_671 := combineReports (upperReportField c21632.val) (upperReportField c21664.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_671 : ReportFamily HighOK highMeasure 21632 64 sum_671 :=
  ReportFamily.append s21632 s21664 (by decide +kernel)

def sum_672 := combineReports (upperReportField c21696.val) (upperReportField c21728.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_672 : ReportFamily HighOK highMeasure 21696 64 sum_672 :=
  ReportFamily.append s21696 s21728 (by decide +kernel)

def sum_673 := combineReports sum_671 sum_672
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_673 : ReportFamily HighOK highMeasure 21632 128 sum_673 :=
  ReportFamily.append sumProof_671 sumProof_672 (by decide +kernel)

def sum_674 := combineReports sum_670 sum_673
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_674 : ReportFamily HighOK highMeasure 21536 224 sum_674 :=
  ReportFamily.append sumProof_670 sumProof_673 (by decide +kernel)

def sum_675 := combineReports (upperReportField c21760.val) (upperReportField c21792.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_675 : ReportFamily HighOK highMeasure 21760 64 sum_675 :=
  ReportFamily.append s21760 s21792 (by decide +kernel)

def sum_676 := combineReports (upperReportField c21824.val) (upperReportField c21856.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_676 : ReportFamily HighOK highMeasure 21824 64 sum_676 :=
  ReportFamily.append s21824 s21856 (by decide +kernel)

def sum_677 := combineReports sum_675 sum_676
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_677 : ReportFamily HighOK highMeasure 21760 128 sum_677 :=
  ReportFamily.append sumProof_675 sumProof_676 (by decide +kernel)

def sum_678 := combineReports (upperReportField c21888.val) (upperReportField c21920.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_678 : ReportFamily HighOK highMeasure 21888 64 sum_678 :=
  ReportFamily.append s21888 s21920 (by decide +kernel)

def sum_679 := combineReports (upperReportField c21952.val) (upperReportField c21984.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_679 : ReportFamily HighOK highMeasure 21952 64 sum_679 :=
  ReportFamily.append s21952 s21984 (by decide +kernel)

def sum_680 := combineReports sum_678 sum_679
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_680 : ReportFamily HighOK highMeasure 21888 128 sum_680 :=
  ReportFamily.append sumProof_678 sumProof_679 (by decide +kernel)

def sum_681 := combineReports sum_677 sum_680
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_681 : ReportFamily HighOK highMeasure 21760 256 sum_681 :=
  ReportFamily.append sumProof_677 sumProof_680 (by decide +kernel)

def sum_682 := combineReports sum_674 sum_681
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_682 : ReportFamily HighOK highMeasure 21536 480 sum_682 :=
  ReportFamily.append sumProof_674 sumProof_681 (by decide +kernel)

def sum_683 := combineReports (upperReportField c22048.val) (upperReportField c22080.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_683 : ReportFamily HighOK highMeasure 22048 64 sum_683 :=
  ReportFamily.append s22048 s22080 (by decide +kernel)

def sum_684 := combineReports (upperReportField c22016.val) sum_683
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_684 : ReportFamily HighOK highMeasure 22016 96 sum_684 :=
  ReportFamily.append s22016 sumProof_683 (by decide +kernel)

def sum_685 := combineReports (upperReportField c22112.val) (upperReportField c22144.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_685 : ReportFamily HighOK highMeasure 22112 64 sum_685 :=
  ReportFamily.append s22112 s22144 (by decide +kernel)

def sum_686 := combineReports (upperReportField c22176.val) (upperReportField c22208.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_686 : ReportFamily HighOK highMeasure 22176 64 sum_686 :=
  ReportFamily.append s22176 s22208 (by decide +kernel)

def sum_687 := combineReports sum_685 sum_686
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_687 : ReportFamily HighOK highMeasure 22112 128 sum_687 :=
  ReportFamily.append sumProof_685 sumProof_686 (by decide +kernel)

def sum_688 := combineReports sum_684 sum_687
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_688 : ReportFamily HighOK highMeasure 22016 224 sum_688 :=
  ReportFamily.append sumProof_684 sumProof_687 (by decide +kernel)

def sum_689 := combineReports (upperReportField c22240.val) (upperReportField c22272.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_689 : ReportFamily HighOK highMeasure 22240 64 sum_689 :=
  ReportFamily.append s22240 s22272 (by decide +kernel)

def sum_690 := combineReports (upperReportField c22304.val) (upperReportField c22336.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_690 : ReportFamily HighOK highMeasure 22304 64 sum_690 :=
  ReportFamily.append s22304 s22336 (by decide +kernel)

def sum_691 := combineReports sum_689 sum_690
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_691 : ReportFamily HighOK highMeasure 22240 128 sum_691 :=
  ReportFamily.append sumProof_689 sumProof_690 (by decide +kernel)

def sum_692 := combineReports (upperReportField c22368.val) (upperReportField c22400.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_692 : ReportFamily HighOK highMeasure 22368 64 sum_692 :=
  ReportFamily.append s22368 s22400 (by decide +kernel)

def sum_693 := combineReports (upperReportField c22432.val) (upperReportField c22464.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_693 : ReportFamily HighOK highMeasure 22432 64 sum_693 :=
  ReportFamily.append s22432 s22464 (by decide +kernel)

def sum_694 := combineReports sum_692 sum_693
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_694 : ReportFamily HighOK highMeasure 22368 128 sum_694 :=
  ReportFamily.append sumProof_692 sumProof_693 (by decide +kernel)

def sum_695 := combineReports sum_691 sum_694
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_695 : ReportFamily HighOK highMeasure 22240 256 sum_695 :=
  ReportFamily.append sumProof_691 sumProof_694 (by decide +kernel)

def sum_696 := combineReports sum_688 sum_695
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_696 : ReportFamily HighOK highMeasure 22016 480 sum_696 :=
  ReportFamily.append sumProof_688 sumProof_695 (by decide +kernel)

def sum_697 := combineReports sum_682 sum_696
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_697 : ReportFamily HighOK highMeasure 21536 960 sum_697 :=
  ReportFamily.append sumProof_682 sumProof_696 (by decide +kernel)

def sum_698 := combineReports sum_668 sum_697
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_698 : ReportFamily HighOK highMeasure 20608 1888 sum_698 :=
  ReportFamily.append sumProof_668 sumProof_697 (by decide +kernel)

def sum_699 := combineReports sum_640 sum_698
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_699 : ReportFamily HighOK highMeasure 18752 3744 sum_699 :=
  ReportFamily.append sumProof_640 sumProof_698 (by decide +kernel)

def sum_700 := combineReports sum_583 sum_699
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_700 : ReportFamily HighOK highMeasure 15008 7488 sum_700 :=
  ReportFamily.append sumProof_583 sumProof_699 (by decide +kernel)

def sum_701 := combineReports (upperReportField c22528.val) (upperReportField c22560.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_701 : ReportFamily HighOK highMeasure 22528 64 sum_701 :=
  ReportFamily.append s22528 s22560 (by decide +kernel)

def sum_702 := combineReports (upperReportField c22496.val) sum_701
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_702 : ReportFamily HighOK highMeasure 22496 96 sum_702 :=
  ReportFamily.append s22496 sumProof_701 (by decide +kernel)

def sum_703 := combineReports (upperReportField c22592.val) (upperReportField c22624.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_703 : ReportFamily HighOK highMeasure 22592 64 sum_703 :=
  ReportFamily.append s22592 s22624 (by decide +kernel)

def sum_704 := combineReports (upperReportField c22656.val) (upperReportField c22688.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_704 : ReportFamily HighOK highMeasure 22656 64 sum_704 :=
  ReportFamily.append s22656 s22688 (by decide +kernel)

def sum_705 := combineReports sum_703 sum_704
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_705 : ReportFamily HighOK highMeasure 22592 128 sum_705 :=
  ReportFamily.append sumProof_703 sumProof_704 (by decide +kernel)

def sum_706 := combineReports sum_702 sum_705
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_706 : ReportFamily HighOK highMeasure 22496 224 sum_706 :=
  ReportFamily.append sumProof_702 sumProof_705 (by decide +kernel)

def sum_707 := combineReports (upperReportField c22752.val) (upperReportField c22784.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_707 : ReportFamily HighOK highMeasure 22752 64 sum_707 :=
  ReportFamily.append s22752 s22784 (by decide +kernel)

def sum_708 := combineReports (upperReportField c22720.val) sum_707
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_708 : ReportFamily HighOK highMeasure 22720 96 sum_708 :=
  ReportFamily.append s22720 sumProof_707 (by decide +kernel)

def sum_709 := combineReports (upperReportField c22816.val) (upperReportField c22848.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_709 : ReportFamily HighOK highMeasure 22816 64 sum_709 :=
  ReportFamily.append s22816 s22848 (by decide +kernel)

def sum_710 := combineReports (upperReportField c22880.val) (upperReportField c22912.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_710 : ReportFamily HighOK highMeasure 22880 64 sum_710 :=
  ReportFamily.append s22880 s22912 (by decide +kernel)

def sum_711 := combineReports sum_709 sum_710
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_711 : ReportFamily HighOK highMeasure 22816 128 sum_711 :=
  ReportFamily.append sumProof_709 sumProof_710 (by decide +kernel)

def sum_712 := combineReports sum_708 sum_711
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_712 : ReportFamily HighOK highMeasure 22720 224 sum_712 :=
  ReportFamily.append sumProof_708 sumProof_711 (by decide +kernel)

def sum_713 := combineReports sum_706 sum_712
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_713 : ReportFamily HighOK highMeasure 22496 448 sum_713 :=
  ReportFamily.append sumProof_706 sumProof_712 (by decide +kernel)

def sum_714 := combineReports (upperReportField c22976.val) (upperReportField c23008.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_714 : ReportFamily HighOK highMeasure 22976 64 sum_714 :=
  ReportFamily.append s22976 s23008 (by decide +kernel)

def sum_715 := combineReports (upperReportField c22944.val) sum_714
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_715 : ReportFamily HighOK highMeasure 22944 96 sum_715 :=
  ReportFamily.append s22944 sumProof_714 (by decide +kernel)

def sum_716 := combineReports (upperReportField c23040.val) (upperReportField c23072.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_716 : ReportFamily HighOK highMeasure 23040 64 sum_716 :=
  ReportFamily.append s23040 s23072 (by decide +kernel)

def sum_717 := combineReports (upperReportField c23104.val) (upperReportField c23136.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_717 : ReportFamily HighOK highMeasure 23104 64 sum_717 :=
  ReportFamily.append s23104 s23136 (by decide +kernel)

def sum_718 := combineReports sum_716 sum_717
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_718 : ReportFamily HighOK highMeasure 23040 128 sum_718 :=
  ReportFamily.append sumProof_716 sumProof_717 (by decide +kernel)

def sum_719 := combineReports sum_715 sum_718
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_719 : ReportFamily HighOK highMeasure 22944 224 sum_719 :=
  ReportFamily.append sumProof_715 sumProof_718 (by decide +kernel)

def sum_720 := combineReports (upperReportField c23168.val) (upperReportField c23200.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_720 : ReportFamily HighOK highMeasure 23168 64 sum_720 :=
  ReportFamily.append s23168 s23200 (by decide +kernel)

def sum_721 := combineReports (upperReportField c23232.val) (upperReportField c23264.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_721 : ReportFamily HighOK highMeasure 23232 64 sum_721 :=
  ReportFamily.append s23232 s23264 (by decide +kernel)

def sum_722 := combineReports sum_720 sum_721
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_722 : ReportFamily HighOK highMeasure 23168 128 sum_722 :=
  ReportFamily.append sumProof_720 sumProof_721 (by decide +kernel)

def sum_723 := combineReports (upperReportField c23296.val) (upperReportField c23328.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_723 : ReportFamily HighOK highMeasure 23296 64 sum_723 :=
  ReportFamily.append s23296 s23328 (by decide +kernel)

def sum_724 := combineReports (upperReportField c23360.val) (upperReportField c23392.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_724 : ReportFamily HighOK highMeasure 23360 64 sum_724 :=
  ReportFamily.append s23360 s23392 (by decide +kernel)

def sum_725 := combineReports sum_723 sum_724
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_725 : ReportFamily HighOK highMeasure 23296 128 sum_725 :=
  ReportFamily.append sumProof_723 sumProof_724 (by decide +kernel)

def sum_726 := combineReports sum_722 sum_725
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_726 : ReportFamily HighOK highMeasure 23168 256 sum_726 :=
  ReportFamily.append sumProof_722 sumProof_725 (by decide +kernel)

def sum_727 := combineReports sum_719 sum_726
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_727 : ReportFamily HighOK highMeasure 22944 480 sum_727 :=
  ReportFamily.append sumProof_719 sumProof_726 (by decide +kernel)

def sum_728 := combineReports sum_713 sum_727
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_728 : ReportFamily HighOK highMeasure 22496 928 sum_728 :=
  ReportFamily.append sumProof_713 sumProof_727 (by decide +kernel)

def sum_729 := combineReports (upperReportField c23456.val) (upperReportField c23488.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_729 : ReportFamily HighOK highMeasure 23456 64 sum_729 :=
  ReportFamily.append s23456 s23488 (by decide +kernel)

def sum_730 := combineReports (upperReportField c23424.val) sum_729
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_730 : ReportFamily HighOK highMeasure 23424 96 sum_730 :=
  ReportFamily.append s23424 sumProof_729 (by decide +kernel)

def sum_731 := combineReports (upperReportField c23520.val) (upperReportField c23552.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_731 : ReportFamily HighOK highMeasure 23520 64 sum_731 :=
  ReportFamily.append s23520 s23552 (by decide +kernel)

def sum_732 := combineReports (upperReportField c23584.val) (upperReportField c23616.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_732 : ReportFamily HighOK highMeasure 23584 64 sum_732 :=
  ReportFamily.append s23584 s23616 (by decide +kernel)

def sum_733 := combineReports sum_731 sum_732
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_733 : ReportFamily HighOK highMeasure 23520 128 sum_733 :=
  ReportFamily.append sumProof_731 sumProof_732 (by decide +kernel)

def sum_734 := combineReports sum_730 sum_733
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_734 : ReportFamily HighOK highMeasure 23424 224 sum_734 :=
  ReportFamily.append sumProof_730 sumProof_733 (by decide +kernel)

def sum_735 := combineReports (upperReportField c23680.val) (upperReportField c23712.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_735 : ReportFamily HighOK highMeasure 23680 64 sum_735 :=
  ReportFamily.append s23680 s23712 (by decide +kernel)

def sum_736 := combineReports (upperReportField c23648.val) sum_735
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_736 : ReportFamily HighOK highMeasure 23648 96 sum_736 :=
  ReportFamily.append s23648 sumProof_735 (by decide +kernel)

def sum_737 := combineReports (upperReportField c23744.val) (upperReportField c23776.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_737 : ReportFamily HighOK highMeasure 23744 64 sum_737 :=
  ReportFamily.append s23744 s23776 (by decide +kernel)

def sum_738 := combineReports (upperReportField c23808.val) (upperReportField c23840.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_738 : ReportFamily HighOK highMeasure 23808 64 sum_738 :=
  ReportFamily.append s23808 s23840 (by decide +kernel)

def sum_739 := combineReports sum_737 sum_738
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_739 : ReportFamily HighOK highMeasure 23744 128 sum_739 :=
  ReportFamily.append sumProof_737 sumProof_738 (by decide +kernel)

def sum_740 := combineReports sum_736 sum_739
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_740 : ReportFamily HighOK highMeasure 23648 224 sum_740 :=
  ReportFamily.append sumProof_736 sumProof_739 (by decide +kernel)

def sum_741 := combineReports sum_734 sum_740
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_741 : ReportFamily HighOK highMeasure 23424 448 sum_741 :=
  ReportFamily.append sumProof_734 sumProof_740 (by decide +kernel)

def sum_742 := combineReports (upperReportField c23904.val) (upperReportField c23936.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_742 : ReportFamily HighOK highMeasure 23904 64 sum_742 :=
  ReportFamily.append s23904 s23936 (by decide +kernel)

def sum_743 := combineReports (upperReportField c23872.val) sum_742
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_743 : ReportFamily HighOK highMeasure 23872 96 sum_743 :=
  ReportFamily.append s23872 sumProof_742 (by decide +kernel)

def sum_744 := combineReports (upperReportField c23968.val) (upperReportField c24000.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_744 : ReportFamily HighOK highMeasure 23968 64 sum_744 :=
  ReportFamily.append s23968 s24000 (by decide +kernel)

def sum_745 := combineReports (upperReportField c24032.val) (upperReportField c24064.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_745 : ReportFamily HighOK highMeasure 24032 64 sum_745 :=
  ReportFamily.append s24032 s24064 (by decide +kernel)

def sum_746 := combineReports sum_744 sum_745
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_746 : ReportFamily HighOK highMeasure 23968 128 sum_746 :=
  ReportFamily.append sumProof_744 sumProof_745 (by decide +kernel)

def sum_747 := combineReports sum_743 sum_746
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_747 : ReportFamily HighOK highMeasure 23872 224 sum_747 :=
  ReportFamily.append sumProof_743 sumProof_746 (by decide +kernel)

def sum_748 := combineReports (upperReportField c24096.val) (upperReportField c24128.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_748 : ReportFamily HighOK highMeasure 24096 64 sum_748 :=
  ReportFamily.append s24096 s24128 (by decide +kernel)

def sum_749 := combineReports (upperReportField c24160.val) (upperReportField c24192.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_749 : ReportFamily HighOK highMeasure 24160 64 sum_749 :=
  ReportFamily.append s24160 s24192 (by decide +kernel)

def sum_750 := combineReports sum_748 sum_749
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_750 : ReportFamily HighOK highMeasure 24096 128 sum_750 :=
  ReportFamily.append sumProof_748 sumProof_749 (by decide +kernel)

def sum_751 := combineReports (upperReportField c24224.val) (upperReportField c24256.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_751 : ReportFamily HighOK highMeasure 24224 64 sum_751 :=
  ReportFamily.append s24224 s24256 (by decide +kernel)

def sum_752 := combineReports (upperReportField c24288.val) (upperReportField c24320.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_752 : ReportFamily HighOK highMeasure 24288 64 sum_752 :=
  ReportFamily.append s24288 s24320 (by decide +kernel)

def sum_753 := combineReports sum_751 sum_752
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_753 : ReportFamily HighOK highMeasure 24224 128 sum_753 :=
  ReportFamily.append sumProof_751 sumProof_752 (by decide +kernel)

def sum_754 := combineReports sum_750 sum_753
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_754 : ReportFamily HighOK highMeasure 24096 256 sum_754 :=
  ReportFamily.append sumProof_750 sumProof_753 (by decide +kernel)

def sum_755 := combineReports sum_747 sum_754
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_755 : ReportFamily HighOK highMeasure 23872 480 sum_755 :=
  ReportFamily.append sumProof_747 sumProof_754 (by decide +kernel)

def sum_756 := combineReports sum_741 sum_755
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_756 : ReportFamily HighOK highMeasure 23424 928 sum_756 :=
  ReportFamily.append sumProof_741 sumProof_755 (by decide +kernel)

def sum_757 := combineReports sum_728 sum_756
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_757 : ReportFamily HighOK highMeasure 22496 1856 sum_757 :=
  ReportFamily.append sumProof_728 sumProof_756 (by decide +kernel)

def sum_758 := combineReports (upperReportField c24384.val) (upperReportField c24416.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_758 : ReportFamily HighOK highMeasure 24384 64 sum_758 :=
  ReportFamily.append s24384 s24416 (by decide +kernel)

def sum_759 := combineReports (upperReportField c24352.val) sum_758
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_759 : ReportFamily HighOK highMeasure 24352 96 sum_759 :=
  ReportFamily.append s24352 sumProof_758 (by decide +kernel)

def sum_760 := combineReports (upperReportField c24448.val) (upperReportField c24480.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_760 : ReportFamily HighOK highMeasure 24448 64 sum_760 :=
  ReportFamily.append s24448 s24480 (by decide +kernel)

def sum_761 := combineReports (upperReportField c24512.val) (upperReportField c24544.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_761 : ReportFamily HighOK highMeasure 24512 64 sum_761 :=
  ReportFamily.append s24512 s24544 (by decide +kernel)

def sum_762 := combineReports sum_760 sum_761
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_762 : ReportFamily HighOK highMeasure 24448 128 sum_762 :=
  ReportFamily.append sumProof_760 sumProof_761 (by decide +kernel)

def sum_763 := combineReports sum_759 sum_762
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_763 : ReportFamily HighOK highMeasure 24352 224 sum_763 :=
  ReportFamily.append sumProof_759 sumProof_762 (by decide +kernel)

def sum_764 := combineReports (upperReportField c24608.val) (upperReportField c24640.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_764 : ReportFamily HighOK highMeasure 24608 64 sum_764 :=
  ReportFamily.append s24608 s24640 (by decide +kernel)

def sum_765 := combineReports (upperReportField c24576.val) sum_764
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_765 : ReportFamily HighOK highMeasure 24576 96 sum_765 :=
  ReportFamily.append s24576 sumProof_764 (by decide +kernel)

def sum_766 := combineReports (upperReportField c24672.val) (upperReportField c24704.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_766 : ReportFamily HighOK highMeasure 24672 64 sum_766 :=
  ReportFamily.append s24672 s24704 (by decide +kernel)

def sum_767 := combineReports (upperReportField c24736.val) (upperReportField c24768.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_767 : ReportFamily HighOK highMeasure 24736 64 sum_767 :=
  ReportFamily.append s24736 s24768 (by decide +kernel)

def sum_768 := combineReports sum_766 sum_767
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_768 : ReportFamily HighOK highMeasure 24672 128 sum_768 :=
  ReportFamily.append sumProof_766 sumProof_767 (by decide +kernel)

def sum_769 := combineReports sum_765 sum_768
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_769 : ReportFamily HighOK highMeasure 24576 224 sum_769 :=
  ReportFamily.append sumProof_765 sumProof_768 (by decide +kernel)

def sum_770 := combineReports sum_763 sum_769
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_770 : ReportFamily HighOK highMeasure 24352 448 sum_770 :=
  ReportFamily.append sumProof_763 sumProof_769 (by decide +kernel)

def sum_771 := combineReports (upperReportField c24832.val) (upperReportField c24864.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_771 : ReportFamily HighOK highMeasure 24832 64 sum_771 :=
  ReportFamily.append s24832 s24864 (by decide +kernel)

def sum_772 := combineReports (upperReportField c24800.val) sum_771
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_772 : ReportFamily HighOK highMeasure 24800 96 sum_772 :=
  ReportFamily.append s24800 sumProof_771 (by decide +kernel)

def sum_773 := combineReports (upperReportField c24896.val) (upperReportField c24928.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_773 : ReportFamily HighOK highMeasure 24896 64 sum_773 :=
  ReportFamily.append s24896 s24928 (by decide +kernel)

def sum_774 := combineReports (upperReportField c24960.val) (upperReportField c24992.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_774 : ReportFamily HighOK highMeasure 24960 64 sum_774 :=
  ReportFamily.append s24960 s24992 (by decide +kernel)

def sum_775 := combineReports sum_773 sum_774
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_775 : ReportFamily HighOK highMeasure 24896 128 sum_775 :=
  ReportFamily.append sumProof_773 sumProof_774 (by decide +kernel)

def sum_776 := combineReports sum_772 sum_775
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_776 : ReportFamily HighOK highMeasure 24800 224 sum_776 :=
  ReportFamily.append sumProof_772 sumProof_775 (by decide +kernel)

def sum_777 := combineReports (upperReportField c25024.val) (upperReportField c25056.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_777 : ReportFamily HighOK highMeasure 25024 64 sum_777 :=
  ReportFamily.append s25024 s25056 (by decide +kernel)

def sum_778 := combineReports (upperReportField c25088.val) (upperReportField c25120.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_778 : ReportFamily HighOK highMeasure 25088 64 sum_778 :=
  ReportFamily.append s25088 s25120 (by decide +kernel)

def sum_779 := combineReports sum_777 sum_778
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_779 : ReportFamily HighOK highMeasure 25024 128 sum_779 :=
  ReportFamily.append sumProof_777 sumProof_778 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

def sum_780 := combineReports (upperReportField c25152.val) (upperReportField c25184.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_780 : ReportFamily HighOK highMeasure 25152 64 sum_780 :=
  ReportFamily.append s25152 s25184 (by decide +kernel)

def sum_781 := combineReports (upperReportField c25216.val) (upperReportField c25248.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_781 : ReportFamily HighOK highMeasure 25216 64 sum_781 :=
  ReportFamily.append s25216 s25248 (by decide +kernel)

def sum_782 := combineReports sum_780 sum_781
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_782 : ReportFamily HighOK highMeasure 25152 128 sum_782 :=
  ReportFamily.append sumProof_780 sumProof_781 (by decide +kernel)

def sum_783 := combineReports sum_779 sum_782
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_783 : ReportFamily HighOK highMeasure 25024 256 sum_783 :=
  ReportFamily.append sumProof_779 sumProof_782 (by decide +kernel)

def sum_784 := combineReports sum_776 sum_783
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_784 : ReportFamily HighOK highMeasure 24800 480 sum_784 :=
  ReportFamily.append sumProof_776 sumProof_783 (by decide +kernel)

def sum_785 := combineReports sum_770 sum_784
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_785 : ReportFamily HighOK highMeasure 24352 928 sum_785 :=
  ReportFamily.append sumProof_770 sumProof_784 (by decide +kernel)

def sum_786 := combineReports (upperReportField c25312.val) (upperReportField c25344.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_786 : ReportFamily HighOK highMeasure 25312 64 sum_786 :=
  ReportFamily.append s25312 s25344 (by decide +kernel)

def sum_787 := combineReports (upperReportField c25280.val) sum_786
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_787 : ReportFamily HighOK highMeasure 25280 96 sum_787 :=
  ReportFamily.append s25280 sumProof_786 (by decide +kernel)

def sum_788 := combineReports (upperReportField c25376.val) (upperReportField c25408.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_788 : ReportFamily HighOK highMeasure 25376 64 sum_788 :=
  ReportFamily.append s25376 s25408 (by decide +kernel)

def sum_789 := combineReports (upperReportField c25440.val) (upperReportField c25472.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_789 : ReportFamily HighOK highMeasure 25440 64 sum_789 :=
  ReportFamily.append s25440 s25472 (by decide +kernel)

def sum_790 := combineReports sum_788 sum_789
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_790 : ReportFamily HighOK highMeasure 25376 128 sum_790 :=
  ReportFamily.append sumProof_788 sumProof_789 (by decide +kernel)

def sum_791 := combineReports sum_787 sum_790
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_791 : ReportFamily HighOK highMeasure 25280 224 sum_791 :=
  ReportFamily.append sumProof_787 sumProof_790 (by decide +kernel)

def sum_792 := combineReports (upperReportField c25504.val) (upperReportField c25536.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_792 : ReportFamily HighOK highMeasure 25504 64 sum_792 :=
  ReportFamily.append s25504 s25536 (by decide +kernel)

def sum_793 := combineReports (upperReportField c25568.val) (upperReportField c25600.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_793 : ReportFamily HighOK highMeasure 25568 64 sum_793 :=
  ReportFamily.append s25568 s25600 (by decide +kernel)

def sum_794 := combineReports sum_792 sum_793
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_794 : ReportFamily HighOK highMeasure 25504 128 sum_794 :=
  ReportFamily.append sumProof_792 sumProof_793 (by decide +kernel)

def sum_795 := combineReports (upperReportField c25632.val) (upperReportField c25664.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_795 : ReportFamily HighOK highMeasure 25632 64 sum_795 :=
  ReportFamily.append s25632 s25664 (by decide +kernel)

def sum_796 := combineReports (upperReportField c25696.val) (upperReportField c25728.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_796 : ReportFamily HighOK highMeasure 25696 64 sum_796 :=
  ReportFamily.append s25696 s25728 (by decide +kernel)

def sum_797 := combineReports sum_795 sum_796
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_797 : ReportFamily HighOK highMeasure 25632 128 sum_797 :=
  ReportFamily.append sumProof_795 sumProof_796 (by decide +kernel)

def sum_798 := combineReports sum_794 sum_797
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_798 : ReportFamily HighOK highMeasure 25504 256 sum_798 :=
  ReportFamily.append sumProof_794 sumProof_797 (by decide +kernel)

def sum_799 := combineReports sum_791 sum_798
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_799 : ReportFamily HighOK highMeasure 25280 480 sum_799 :=
  ReportFamily.append sumProof_791 sumProof_798 (by decide +kernel)

def sum_800 := combineReports (upperReportField c25792.val) (upperReportField c25824.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_800 : ReportFamily HighOK highMeasure 25792 64 sum_800 :=
  ReportFamily.append s25792 s25824 (by decide +kernel)

def sum_801 := combineReports (upperReportField c25760.val) sum_800
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_801 : ReportFamily HighOK highMeasure 25760 96 sum_801 :=
  ReportFamily.append s25760 sumProof_800 (by decide +kernel)

def sum_802 := combineReports (upperReportField c25856.val) (upperReportField c25888.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_802 : ReportFamily HighOK highMeasure 25856 64 sum_802 :=
  ReportFamily.append s25856 s25888 (by decide +kernel)

def sum_803 := combineReports (upperReportField c25920.val) (upperReportField c25952.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_803 : ReportFamily HighOK highMeasure 25920 64 sum_803 :=
  ReportFamily.append s25920 s25952 (by decide +kernel)

def sum_804 := combineReports sum_802 sum_803
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_804 : ReportFamily HighOK highMeasure 25856 128 sum_804 :=
  ReportFamily.append sumProof_802 sumProof_803 (by decide +kernel)

def sum_805 := combineReports sum_801 sum_804
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_805 : ReportFamily HighOK highMeasure 25760 224 sum_805 :=
  ReportFamily.append sumProof_801 sumProof_804 (by decide +kernel)

def sum_806 := combineReports (upperReportField c25984.val) (upperReportField c26016.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_806 : ReportFamily HighOK highMeasure 25984 64 sum_806 :=
  ReportFamily.append s25984 s26016 (by decide +kernel)

def sum_807 := combineReports (upperReportField c26048.val) (upperReportField c26080.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_807 : ReportFamily HighOK highMeasure 26048 64 sum_807 :=
  ReportFamily.append s26048 s26080 (by decide +kernel)

def sum_808 := combineReports sum_806 sum_807
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_808 : ReportFamily HighOK highMeasure 25984 128 sum_808 :=
  ReportFamily.append sumProof_806 sumProof_807 (by decide +kernel)

def sum_809 := combineReports (upperReportField c26112.val) (upperReportField c26144.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_809 : ReportFamily HighOK highMeasure 26112 64 sum_809 :=
  ReportFamily.append s26112 s26144 (by decide +kernel)

def sum_810 := combineReports (upperReportField c26176.val) (upperReportField c26208.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_810 : ReportFamily HighOK highMeasure 26176 64 sum_810 :=
  ReportFamily.append s26176 s26208 (by decide +kernel)

def sum_811 := combineReports sum_809 sum_810
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_811 : ReportFamily HighOK highMeasure 26112 128 sum_811 :=
  ReportFamily.append sumProof_809 sumProof_810 (by decide +kernel)

def sum_812 := combineReports sum_808 sum_811
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_812 : ReportFamily HighOK highMeasure 25984 256 sum_812 :=
  ReportFamily.append sumProof_808 sumProof_811 (by decide +kernel)

def sum_813 := combineReports sum_805 sum_812
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_813 : ReportFamily HighOK highMeasure 25760 480 sum_813 :=
  ReportFamily.append sumProof_805 sumProof_812 (by decide +kernel)

def sum_814 := combineReports sum_799 sum_813
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_814 : ReportFamily HighOK highMeasure 25280 960 sum_814 :=
  ReportFamily.append sumProof_799 sumProof_813 (by decide +kernel)

def sum_815 := combineReports sum_785 sum_814
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_815 : ReportFamily HighOK highMeasure 24352 1888 sum_815 :=
  ReportFamily.append sumProof_785 sumProof_814 (by decide +kernel)

def sum_816 := combineReports sum_757 sum_815
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_816 : ReportFamily HighOK highMeasure 22496 3744 sum_816 :=
  ReportFamily.append sumProof_757 sumProof_815 (by decide +kernel)

def sum_817 := combineReports (upperReportField c26272.val) (upperReportField c26304.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_817 : ReportFamily HighOK highMeasure 26272 64 sum_817 :=
  ReportFamily.append s26272 s26304 (by decide +kernel)

def sum_818 := combineReports (upperReportField c26240.val) sum_817
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_818 : ReportFamily HighOK highMeasure 26240 96 sum_818 :=
  ReportFamily.append s26240 sumProof_817 (by decide +kernel)

def sum_819 := combineReports (upperReportField c26336.val) (upperReportField c26368.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_819 : ReportFamily HighOK highMeasure 26336 64 sum_819 :=
  ReportFamily.append s26336 s26368 (by decide +kernel)

def sum_820 := combineReports (upperReportField c26400.val) (upperReportField c26432.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_820 : ReportFamily HighOK highMeasure 26400 64 sum_820 :=
  ReportFamily.append s26400 s26432 (by decide +kernel)

def sum_821 := combineReports sum_819 sum_820
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_821 : ReportFamily HighOK highMeasure 26336 128 sum_821 :=
  ReportFamily.append sumProof_819 sumProof_820 (by decide +kernel)

def sum_822 := combineReports sum_818 sum_821
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_822 : ReportFamily HighOK highMeasure 26240 224 sum_822 :=
  ReportFamily.append sumProof_818 sumProof_821 (by decide +kernel)

def sum_823 := combineReports (upperReportField c26496.val) (upperReportField c26528.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_823 : ReportFamily HighOK highMeasure 26496 64 sum_823 :=
  ReportFamily.append s26496 s26528 (by decide +kernel)

def sum_824 := combineReports (upperReportField c26464.val) sum_823
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_824 : ReportFamily HighOK highMeasure 26464 96 sum_824 :=
  ReportFamily.append s26464 sumProof_823 (by decide +kernel)

def sum_825 := combineReports (upperReportField c26560.val) (upperReportField c26592.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_825 : ReportFamily HighOK highMeasure 26560 64 sum_825 :=
  ReportFamily.append s26560 s26592 (by decide +kernel)

def sum_826 := combineReports (upperReportField c26624.val) (upperReportField c26656.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_826 : ReportFamily HighOK highMeasure 26624 64 sum_826 :=
  ReportFamily.append s26624 s26656 (by decide +kernel)

def sum_827 := combineReports sum_825 sum_826
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_827 : ReportFamily HighOK highMeasure 26560 128 sum_827 :=
  ReportFamily.append sumProof_825 sumProof_826 (by decide +kernel)

def sum_828 := combineReports sum_824 sum_827
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_828 : ReportFamily HighOK highMeasure 26464 224 sum_828 :=
  ReportFamily.append sumProof_824 sumProof_827 (by decide +kernel)

def sum_829 := combineReports sum_822 sum_828
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_829 : ReportFamily HighOK highMeasure 26240 448 sum_829 :=
  ReportFamily.append sumProof_822 sumProof_828 (by decide +kernel)

def sum_830 := combineReports (upperReportField c26720.val) (upperReportField c26752.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_830 : ReportFamily HighOK highMeasure 26720 64 sum_830 :=
  ReportFamily.append s26720 s26752 (by decide +kernel)

def sum_831 := combineReports (upperReportField c26688.val) sum_830
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_831 : ReportFamily HighOK highMeasure 26688 96 sum_831 :=
  ReportFamily.append s26688 sumProof_830 (by decide +kernel)

def sum_832 := combineReports (upperReportField c26784.val) (upperReportField c26816.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_832 : ReportFamily HighOK highMeasure 26784 64 sum_832 :=
  ReportFamily.append s26784 s26816 (by decide +kernel)

def sum_833 := combineReports (upperReportField c26848.val) (upperReportField c26880.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_833 : ReportFamily HighOK highMeasure 26848 64 sum_833 :=
  ReportFamily.append s26848 s26880 (by decide +kernel)

def sum_834 := combineReports sum_832 sum_833
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_834 : ReportFamily HighOK highMeasure 26784 128 sum_834 :=
  ReportFamily.append sumProof_832 sumProof_833 (by decide +kernel)

def sum_835 := combineReports sum_831 sum_834
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_835 : ReportFamily HighOK highMeasure 26688 224 sum_835 :=
  ReportFamily.append sumProof_831 sumProof_834 (by decide +kernel)

def sum_836 := combineReports (upperReportField c26912.val) (upperReportField c26944.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_836 : ReportFamily HighOK highMeasure 26912 64 sum_836 :=
  ReportFamily.append s26912 s26944 (by decide +kernel)

def sum_837 := combineReports (upperReportField c26976.val) (upperReportField c27008.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_837 : ReportFamily HighOK highMeasure 26976 64 sum_837 :=
  ReportFamily.append s26976 s27008 (by decide +kernel)

def sum_838 := combineReports sum_836 sum_837
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_838 : ReportFamily HighOK highMeasure 26912 128 sum_838 :=
  ReportFamily.append sumProof_836 sumProof_837 (by decide +kernel)

def sum_839 := combineReports (upperReportField c27040.val) (upperReportField c27072.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_839 : ReportFamily HighOK highMeasure 27040 64 sum_839 :=
  ReportFamily.append s27040 s27072 (by decide +kernel)

def sum_840 := combineReports (upperReportField c27104.val) (upperReportField c27136.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_840 : ReportFamily HighOK highMeasure 27104 64 sum_840 :=
  ReportFamily.append s27104 s27136 (by decide +kernel)

def sum_841 := combineReports sum_839 sum_840
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_841 : ReportFamily HighOK highMeasure 27040 128 sum_841 :=
  ReportFamily.append sumProof_839 sumProof_840 (by decide +kernel)

def sum_842 := combineReports sum_838 sum_841
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_842 : ReportFamily HighOK highMeasure 26912 256 sum_842 :=
  ReportFamily.append sumProof_838 sumProof_841 (by decide +kernel)

def sum_843 := combineReports sum_835 sum_842
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_843 : ReportFamily HighOK highMeasure 26688 480 sum_843 :=
  ReportFamily.append sumProof_835 sumProof_842 (by decide +kernel)

def sum_844 := combineReports sum_829 sum_843
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_844 : ReportFamily HighOK highMeasure 26240 928 sum_844 :=
  ReportFamily.append sumProof_829 sumProof_843 (by decide +kernel)

def sum_845 := combineReports (upperReportField c27200.val) (upperReportField c27232.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_845 : ReportFamily HighOK highMeasure 27200 64 sum_845 :=
  ReportFamily.append s27200 s27232 (by decide +kernel)

def sum_846 := combineReports (upperReportField c27168.val) sum_845
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_846 : ReportFamily HighOK highMeasure 27168 96 sum_846 :=
  ReportFamily.append s27168 sumProof_845 (by decide +kernel)

def sum_847 := combineReports (upperReportField c27264.val) (upperReportField c27296.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_847 : ReportFamily HighOK highMeasure 27264 64 sum_847 :=
  ReportFamily.append s27264 s27296 (by decide +kernel)

def sum_848 := combineReports (upperReportField c27328.val) (upperReportField c27360.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_848 : ReportFamily HighOK highMeasure 27328 64 sum_848 :=
  ReportFamily.append s27328 s27360 (by decide +kernel)

def sum_849 := combineReports sum_847 sum_848
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_849 : ReportFamily HighOK highMeasure 27264 128 sum_849 :=
  ReportFamily.append sumProof_847 sumProof_848 (by decide +kernel)

def sum_850 := combineReports sum_846 sum_849
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_850 : ReportFamily HighOK highMeasure 27168 224 sum_850 :=
  ReportFamily.append sumProof_846 sumProof_849 (by decide +kernel)

def sum_851 := combineReports (upperReportField c27392.val) (upperReportField c27424.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_851 : ReportFamily HighOK highMeasure 27392 64 sum_851 :=
  ReportFamily.append s27392 s27424 (by decide +kernel)

def sum_852 := combineReports (upperReportField c27456.val) (upperReportField c27488.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_852 : ReportFamily HighOK highMeasure 27456 64 sum_852 :=
  ReportFamily.append s27456 s27488 (by decide +kernel)

def sum_853 := combineReports sum_851 sum_852
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_853 : ReportFamily HighOK highMeasure 27392 128 sum_853 :=
  ReportFamily.append sumProof_851 sumProof_852 (by decide +kernel)

def sum_854 := combineReports (upperReportField c27520.val) (upperReportField c27552.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_854 : ReportFamily HighOK highMeasure 27520 64 sum_854 :=
  ReportFamily.append s27520 s27552 (by decide +kernel)

def sum_855 := combineReports (upperReportField c27584.val) (upperReportField c27616.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_855 : ReportFamily HighOK highMeasure 27584 64 sum_855 :=
  ReportFamily.append s27584 s27616 (by decide +kernel)

def sum_856 := combineReports sum_854 sum_855
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_856 : ReportFamily HighOK highMeasure 27520 128 sum_856 :=
  ReportFamily.append sumProof_854 sumProof_855 (by decide +kernel)

def sum_857 := combineReports sum_853 sum_856
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_857 : ReportFamily HighOK highMeasure 27392 256 sum_857 :=
  ReportFamily.append sumProof_853 sumProof_856 (by decide +kernel)

def sum_858 := combineReports sum_850 sum_857
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_858 : ReportFamily HighOK highMeasure 27168 480 sum_858 :=
  ReportFamily.append sumProof_850 sumProof_857 (by decide +kernel)

def sum_859 := combineReports (upperReportField c27680.val) (upperReportField c27712.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_859 : ReportFamily HighOK highMeasure 27680 64 sum_859 :=
  ReportFamily.append s27680 s27712 (by decide +kernel)

def sum_860 := combineReports (upperReportField c27648.val) sum_859
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_860 : ReportFamily HighOK highMeasure 27648 96 sum_860 :=
  ReportFamily.append s27648 sumProof_859 (by decide +kernel)

def sum_861 := combineReports (upperReportField c27744.val) (upperReportField c27776.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_861 : ReportFamily HighOK highMeasure 27744 64 sum_861 :=
  ReportFamily.append s27744 s27776 (by decide +kernel)

def sum_862 := combineReports (upperReportField c27808.val) (upperReportField c27840.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_862 : ReportFamily HighOK highMeasure 27808 64 sum_862 :=
  ReportFamily.append s27808 s27840 (by decide +kernel)

def sum_863 := combineReports sum_861 sum_862
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_863 : ReportFamily HighOK highMeasure 27744 128 sum_863 :=
  ReportFamily.append sumProof_861 sumProof_862 (by decide +kernel)

def sum_864 := combineReports sum_860 sum_863
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_864 : ReportFamily HighOK highMeasure 27648 224 sum_864 :=
  ReportFamily.append sumProof_860 sumProof_863 (by decide +kernel)

def sum_865 := combineReports (upperReportField c27872.val) (upperReportField c27904.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_865 : ReportFamily HighOK highMeasure 27872 64 sum_865 :=
  ReportFamily.append s27872 s27904 (by decide +kernel)

def sum_866 := combineReports (upperReportField c27936.val) (upperReportField c27968.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_866 : ReportFamily HighOK highMeasure 27936 64 sum_866 :=
  ReportFamily.append s27936 s27968 (by decide +kernel)

def sum_867 := combineReports sum_865 sum_866
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_867 : ReportFamily HighOK highMeasure 27872 128 sum_867 :=
  ReportFamily.append sumProof_865 sumProof_866 (by decide +kernel)

def sum_868 := combineReports (upperReportField c28000.val) (upperReportField c28032.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_868 : ReportFamily HighOK highMeasure 28000 64 sum_868 :=
  ReportFamily.append s28000 s28032 (by decide +kernel)

def sum_869 := combineReports (upperReportField c28064.val) (upperReportField c28096.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_869 : ReportFamily HighOK highMeasure 28064 64 sum_869 :=
  ReportFamily.append s28064 s28096 (by decide +kernel)

def sum_870 := combineReports sum_868 sum_869
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_870 : ReportFamily HighOK highMeasure 28000 128 sum_870 :=
  ReportFamily.append sumProof_868 sumProof_869 (by decide +kernel)

def sum_871 := combineReports sum_867 sum_870
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_871 : ReportFamily HighOK highMeasure 27872 256 sum_871 :=
  ReportFamily.append sumProof_867 sumProof_870 (by decide +kernel)

def sum_872 := combineReports sum_864 sum_871
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_872 : ReportFamily HighOK highMeasure 27648 480 sum_872 :=
  ReportFamily.append sumProof_864 sumProof_871 (by decide +kernel)

def sum_873 := combineReports sum_858 sum_872
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_873 : ReportFamily HighOK highMeasure 27168 960 sum_873 :=
  ReportFamily.append sumProof_858 sumProof_872 (by decide +kernel)

def sum_874 := combineReports sum_844 sum_873
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_874 : ReportFamily HighOK highMeasure 26240 1888 sum_874 :=
  ReportFamily.append sumProof_844 sumProof_873 (by decide +kernel)

def sum_875 := combineReports (upperReportField c28160.val) (upperReportField c28192.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_875 : ReportFamily HighOK highMeasure 28160 64 sum_875 :=
  ReportFamily.append s28160 s28192 (by decide +kernel)

def sum_876 := combineReports (upperReportField c28128.val) sum_875
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_876 : ReportFamily HighOK highMeasure 28128 96 sum_876 :=
  ReportFamily.append s28128 sumProof_875 (by decide +kernel)

def sum_877 := combineReports (upperReportField c28224.val) (upperReportField c28256.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_877 : ReportFamily HighOK highMeasure 28224 64 sum_877 :=
  ReportFamily.append s28224 s28256 (by decide +kernel)

def sum_878 := combineReports (upperReportField c28288.val) (upperReportField c28320.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_878 : ReportFamily HighOK highMeasure 28288 64 sum_878 :=
  ReportFamily.append s28288 s28320 (by decide +kernel)

def sum_879 := combineReports sum_877 sum_878
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_879 : ReportFamily HighOK highMeasure 28224 128 sum_879 :=
  ReportFamily.append sumProof_877 sumProof_878 (by decide +kernel)

def sum_880 := combineReports sum_876 sum_879
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_880 : ReportFamily HighOK highMeasure 28128 224 sum_880 :=
  ReportFamily.append sumProof_876 sumProof_879 (by decide +kernel)

def sum_881 := combineReports (upperReportField c28384.val) (upperReportField c28416.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_881 : ReportFamily HighOK highMeasure 28384 64 sum_881 :=
  ReportFamily.append s28384 s28416 (by decide +kernel)

def sum_882 := combineReports (upperReportField c28352.val) sum_881
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_882 : ReportFamily HighOK highMeasure 28352 96 sum_882 :=
  ReportFamily.append s28352 sumProof_881 (by decide +kernel)

def sum_883 := combineReports (upperReportField c28448.val) (upperReportField c28480.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_883 : ReportFamily HighOK highMeasure 28448 64 sum_883 :=
  ReportFamily.append s28448 s28480 (by decide +kernel)

def sum_884 := combineReports (upperReportField c28512.val) (upperReportField c28544.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_884 : ReportFamily HighOK highMeasure 28512 64 sum_884 :=
  ReportFamily.append s28512 s28544 (by decide +kernel)

def sum_885 := combineReports sum_883 sum_884
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_885 : ReportFamily HighOK highMeasure 28448 128 sum_885 :=
  ReportFamily.append sumProof_883 sumProof_884 (by decide +kernel)

def sum_886 := combineReports sum_882 sum_885
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_886 : ReportFamily HighOK highMeasure 28352 224 sum_886 :=
  ReportFamily.append sumProof_882 sumProof_885 (by decide +kernel)

def sum_887 := combineReports sum_880 sum_886
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_887 : ReportFamily HighOK highMeasure 28128 448 sum_887 :=
  ReportFamily.append sumProof_880 sumProof_886 (by decide +kernel)

def sum_888 := combineReports (upperReportField c28608.val) (upperReportField c28640.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_888 : ReportFamily HighOK highMeasure 28608 64 sum_888 :=
  ReportFamily.append s28608 s28640 (by decide +kernel)

def sum_889 := combineReports (upperReportField c28576.val) sum_888
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_889 : ReportFamily HighOK highMeasure 28576 96 sum_889 :=
  ReportFamily.append s28576 sumProof_888 (by decide +kernel)

def sum_890 := combineReports (upperReportField c28672.val) (upperReportField c28704.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_890 : ReportFamily HighOK highMeasure 28672 64 sum_890 :=
  ReportFamily.append s28672 s28704 (by decide +kernel)

def sum_891 := combineReports (upperReportField c28736.val) (upperReportField c28768.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_891 : ReportFamily HighOK highMeasure 28736 64 sum_891 :=
  ReportFamily.append s28736 s28768 (by decide +kernel)

def sum_892 := combineReports sum_890 sum_891
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_892 : ReportFamily HighOK highMeasure 28672 128 sum_892 :=
  ReportFamily.append sumProof_890 sumProof_891 (by decide +kernel)

def sum_893 := combineReports sum_889 sum_892
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_893 : ReportFamily HighOK highMeasure 28576 224 sum_893 :=
  ReportFamily.append sumProof_889 sumProof_892 (by decide +kernel)

def sum_894 := combineReports (upperReportField c28800.val) (upperReportField c28832.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_894 : ReportFamily HighOK highMeasure 28800 64 sum_894 :=
  ReportFamily.append s28800 s28832 (by decide +kernel)

def sum_895 := combineReports (upperReportField c28864.val) (upperReportField c28896.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_895 : ReportFamily HighOK highMeasure 28864 64 sum_895 :=
  ReportFamily.append s28864 s28896 (by decide +kernel)

def sum_896 := combineReports sum_894 sum_895
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_896 : ReportFamily HighOK highMeasure 28800 128 sum_896 :=
  ReportFamily.append sumProof_894 sumProof_895 (by decide +kernel)

def sum_897 := combineReports (upperReportField c28928.val) (upperReportField c28960.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_897 : ReportFamily HighOK highMeasure 28928 64 sum_897 :=
  ReportFamily.append s28928 s28960 (by decide +kernel)

def sum_898 := combineReports (upperReportField c28992.val) (upperReportField c29024.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_898 : ReportFamily HighOK highMeasure 28992 64 sum_898 :=
  ReportFamily.append s28992 s29024 (by decide +kernel)

def sum_899 := combineReports sum_897 sum_898
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_899 : ReportFamily HighOK highMeasure 28928 128 sum_899 :=
  ReportFamily.append sumProof_897 sumProof_898 (by decide +kernel)

def sum_900 := combineReports sum_896 sum_899
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_900 : ReportFamily HighOK highMeasure 28800 256 sum_900 :=
  ReportFamily.append sumProof_896 sumProof_899 (by decide +kernel)

def sum_901 := combineReports sum_893 sum_900
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_901 : ReportFamily HighOK highMeasure 28576 480 sum_901 :=
  ReportFamily.append sumProof_893 sumProof_900 (by decide +kernel)

def sum_902 := combineReports sum_887 sum_901
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_902 : ReportFamily HighOK highMeasure 28128 928 sum_902 :=
  ReportFamily.append sumProof_887 sumProof_901 (by decide +kernel)

def sum_903 := combineReports (upperReportField c29088.val) (upperReportField c29120.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_903 : ReportFamily HighOK highMeasure 29088 64 sum_903 :=
  ReportFamily.append s29088 s29120 (by decide +kernel)

def sum_904 := combineReports (upperReportField c29056.val) sum_903
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_904 : ReportFamily HighOK highMeasure 29056 96 sum_904 :=
  ReportFamily.append s29056 sumProof_903 (by decide +kernel)

def sum_905 := combineReports (upperReportField c29152.val) (upperReportField c29184.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_905 : ReportFamily HighOK highMeasure 29152 64 sum_905 :=
  ReportFamily.append s29152 s29184 (by decide +kernel)

def sum_906 := combineReports (upperReportField c29216.val) (upperReportField c29248.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_906 : ReportFamily HighOK highMeasure 29216 64 sum_906 :=
  ReportFamily.append s29216 s29248 (by decide +kernel)

def sum_907 := combineReports sum_905 sum_906
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_907 : ReportFamily HighOK highMeasure 29152 128 sum_907 :=
  ReportFamily.append sumProof_905 sumProof_906 (by decide +kernel)

def sum_908 := combineReports sum_904 sum_907
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_908 : ReportFamily HighOK highMeasure 29056 224 sum_908 :=
  ReportFamily.append sumProof_904 sumProof_907 (by decide +kernel)

def sum_909 := combineReports (upperReportField c29280.val) (upperReportField c29312.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_909 : ReportFamily HighOK highMeasure 29280 64 sum_909 :=
  ReportFamily.append s29280 s29312 (by decide +kernel)

def sum_910 := combineReports (upperReportField c29344.val) (upperReportField c29376.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_910 : ReportFamily HighOK highMeasure 29344 64 sum_910 :=
  ReportFamily.append s29344 s29376 (by decide +kernel)

def sum_911 := combineReports sum_909 sum_910
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_911 : ReportFamily HighOK highMeasure 29280 128 sum_911 :=
  ReportFamily.append sumProof_909 sumProof_910 (by decide +kernel)

def sum_912 := combineReports (upperReportField c29408.val) (upperReportField c29440.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_912 : ReportFamily HighOK highMeasure 29408 64 sum_912 :=
  ReportFamily.append s29408 s29440 (by decide +kernel)

def sum_913 := combineReports (upperReportField c29472.val) (upperReportField c29504.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_913 : ReportFamily HighOK highMeasure 29472 64 sum_913 :=
  ReportFamily.append s29472 s29504 (by decide +kernel)

def sum_914 := combineReports sum_912 sum_913
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_914 : ReportFamily HighOK highMeasure 29408 128 sum_914 :=
  ReportFamily.append sumProof_912 sumProof_913 (by decide +kernel)

def sum_915 := combineReports sum_911 sum_914
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_915 : ReportFamily HighOK highMeasure 29280 256 sum_915 :=
  ReportFamily.append sumProof_911 sumProof_914 (by decide +kernel)

def sum_916 := combineReports sum_908 sum_915
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_916 : ReportFamily HighOK highMeasure 29056 480 sum_916 :=
  ReportFamily.append sumProof_908 sumProof_915 (by decide +kernel)

def sum_917 := combineReports (upperReportField c29568.val) (upperReportField c29600.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_917 : ReportFamily HighOK highMeasure 29568 64 sum_917 :=
  ReportFamily.append s29568 s29600 (by decide +kernel)

def sum_918 := combineReports (upperReportField c29536.val) sum_917
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_918 : ReportFamily HighOK highMeasure 29536 96 sum_918 :=
  ReportFamily.append s29536 sumProof_917 (by decide +kernel)

def sum_919 := combineReports (upperReportField c29632.val) (upperReportField c29664.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_919 : ReportFamily HighOK highMeasure 29632 64 sum_919 :=
  ReportFamily.append s29632 s29664 (by decide +kernel)

def sum_920 := combineReports (upperReportField c29696.val) (upperReportField c29728.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_920 : ReportFamily HighOK highMeasure 29696 64 sum_920 :=
  ReportFamily.append s29696 s29728 (by decide +kernel)

def sum_921 := combineReports sum_919 sum_920
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_921 : ReportFamily HighOK highMeasure 29632 128 sum_921 :=
  ReportFamily.append sumProof_919 sumProof_920 (by decide +kernel)

def sum_922 := combineReports sum_918 sum_921
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_922 : ReportFamily HighOK highMeasure 29536 224 sum_922 :=
  ReportFamily.append sumProof_918 sumProof_921 (by decide +kernel)

def sum_923 := combineReports (upperReportField c29760.val) (upperReportField c29792.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_923 : ReportFamily HighOK highMeasure 29760 64 sum_923 :=
  ReportFamily.append s29760 s29792 (by decide +kernel)

def sum_924 := combineReports (upperReportField c29824.val) (upperReportField c29856.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_924 : ReportFamily HighOK highMeasure 29824 64 sum_924 :=
  ReportFamily.append s29824 s29856 (by decide +kernel)

def sum_925 := combineReports sum_923 sum_924
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_925 : ReportFamily HighOK highMeasure 29760 128 sum_925 :=
  ReportFamily.append sumProof_923 sumProof_924 (by decide +kernel)

def sum_926 := combineReports (upperReportField c29888.val) (upperReportField c29920.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_926 : ReportFamily HighOK highMeasure 29888 64 sum_926 :=
  ReportFamily.append s29888 s29920 (by decide +kernel)

def sum_927 := combineReports (upperReportField c29952.val) (upperReportField c29984.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_927 : ReportFamily HighOK highMeasure 29952 48 sum_927 :=
  ReportFamily.append s29952 s29984 (by decide +kernel)

def sum_928 := combineReports sum_926 sum_927
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_928 : ReportFamily HighOK highMeasure 29888 112 sum_928 :=
  ReportFamily.append sumProof_926 sumProof_927 (by decide +kernel)

def sum_929 := combineReports sum_925 sum_928
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_929 : ReportFamily HighOK highMeasure 29760 240 sum_929 :=
  ReportFamily.append sumProof_925 sumProof_928 (by decide +kernel)

def sum_930 := combineReports sum_922 sum_929
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_930 : ReportFamily HighOK highMeasure 29536 464 sum_930 :=
  ReportFamily.append sumProof_922 sumProof_929 (by decide +kernel)

def sum_931 := combineReports sum_916 sum_930
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_931 : ReportFamily HighOK highMeasure 29056 944 sum_931 :=
  ReportFamily.append sumProof_916 sumProof_930 (by decide +kernel)

def sum_932 := combineReports sum_902 sum_931
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_932 : ReportFamily HighOK highMeasure 28128 1872 sum_932 :=
  ReportFamily.append sumProof_902 sumProof_931 (by decide +kernel)

def sum_933 := combineReports sum_874 sum_932
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_933 : ReportFamily HighOK highMeasure 26240 3760 sum_933 :=
  ReportFamily.append sumProof_874 sumProof_932 (by decide +kernel)

def sum_934 := combineReports sum_816 sum_933
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_934 : ReportFamily HighOK highMeasure 22496 7504 sum_934 :=
  ReportFamily.append sumProof_816 sumProof_933 (by decide +kernel)

def sum_935 := combineReports sum_700 sum_934
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_935 : ReportFamily HighOK highMeasure 15008 14992 sum_935 :=
  ReportFamily.append sumProof_700 sumProof_934 (by decide +kernel)

def sum_936 := combineReports sum_467 sum_935
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sumProof_936 : ReportFamily HighOK highMeasure 0 30000 sum_936 :=
  ReportFamily.append sumProof_467 sumProof_935 (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.Certificate

open Finset

theorem verified_differences {d : ℕ} (hd : 0 < d) (he : Even d) (hmax : d ≤ 20000) :
    ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ 3 ≤ a ∧ c ≤ 40000 ∧ c = a+d := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨a,ha⟩ := (join (join coverR20Gap0 coverR20Gap1) coverR20Gap2)
    (k-1) (by omega) (by omega)
  simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at ha
  have sound := primeCheck_sound coverR20Div1000
    (join (join coverR20Div100000 coverR20Div100001) coverR20Div100002)
  exact ⟨a,_,sound a ha.1.2,sound _ ha.2,ha.1.1.1,ha.1.1.2,by omega⟩

theorem witness_of_nearby_prime {p b : ℕ} (hp : 40000 < p) (pp : p.Prime) (pb : b.Prime)
    (hb : 3 ≤ b) (hlt : b < p) (hd : p-b ≤ 20000) : witnessed (support p) p := by
  have he : Even (p-b) := by
    obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := pb.odd_of_ne_two (by omega)
    exact ⟨u-v,by omega⟩
  obtain ⟨a,c,pa,pc,ha,hc,e⟩ := verified_differences (by omega : 0 < p-b) he hd
  have mem {v : ℕ} (pr : v.Prime) (h3 : 3 ≤ v) (hm : v < p) : v ∈ support p :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,hm.le⟩,pr,pr.odd_of_ne_two (by omega)⟩
  exact ⟨a,mem pa ha (by omega),b,mem pb hb hlt,c,mem pc (by omega) (by omega),
    by omega,hlt,by omega,by omega⟩

theorem rank_from_gap_bound {B : ℕ} (gaps_bounded : ∀ p : ℕ, 100000000 < p → p ≤ B → p.Prime →
    ∃ b : ℕ, b.Prime ∧ b < p ∧ p-b ≤ 20000) (m : ℕ) (hm : 5 ≤ m) (hB : m ≤ B) : rankGoal m := by
  apply rank_of_triangles hm
  intro p hp
  obtain ⟨h5,hp⟩ := mem_erase.mp hp
  obtain ⟨h3,hp⟩ := mem_erase.mp hp
  obtain ⟨hpm,pp,op⟩ := mem_filter.mp hp
  obtain ⟨hp3,hpM⟩ := mem_Icc.mp hpm
  have w : witnessed (support p) p := by
    by_cases hh : p ≤ 100000000
    · obtain ⟨k,hk⟩ := op
      exact verified_witnesses p (by omega) hh pp
    · obtain ⟨b,pb,hbp,hd⟩ := gaps_bounded p (by omega) (hpM.trans hB) pp
      exact witness_of_nearby_prime (by omega) pp pb (by omega) hbp hd
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := w
  exact ⟨a,support_mono hpM ha,b,support_mono hpM hb,c,support_mono hpM hc,h⟩

end PrimeRelations.Certificate
end

section
namespace PrimeRelations

open Finset
open scoped Classical

private theorem rank_of_prefix {m : ℕ} (hm : 5 ≤ m) (all : ∀ p : ℕ, 7 ≤ p → p ≤ m →
    p.Prime → witnessed (support p) p) : rankGoal m := by
  apply rank_of_triangles hm
  intro p hp
  obtain ⟨h5,hp⟩ := mem_erase.mp hp
  obtain ⟨h3,hp⟩ := mem_erase.mp hp
  obtain ⟨hb,pp,⟨k,hk⟩⟩ := mem_filter.mp hp
  obtain ⟨hl,hh⟩ := mem_Icc.mp hb
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := all p (by omega) hh pp
  exact ⟨a,support_mono hh ha,b,support_mono hh hb,c,support_mono hh hc,h⟩

theorem rank_at_first_exception {p : ℕ} (h7 : 7 ≤ p) (pp : p.Prime)
    (missing : ¬ witnessed (support p) p)
    (prev : ∀ q : ℕ, 7 ≤ q → q < p → q.Prime → witnessed (support q) q) :
    (∀ m : ℕ, 5 ≤ m → m < p → rankGoal m) ∧
    Module.rank ℤ (lattice (support p)) = (((support p).card-3 : ℕ) : Cardinal) ∧ ¬ rankGoal p := by
  have earlier (m : ℕ) (hm : 5 ≤ m) (hh : m < p) : rankGoal m :=
    rank_of_prefix hm (fun q hq hqm => prev q hq (lt_of_le_of_lt hqm hh))
  have top : p ∈ support p := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,
    pp,pp.odd_of_ne_two (by omega)⟩
  have erase : (support p).erase p = support (p-1) := by
    ext q
    simp only [support,mem_erase,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hne,⟨hl,hh⟩,hq⟩
      exact ⟨⟨hl,by omega⟩,hq⟩
    · rintro ⟨⟨hl,hh⟩,hq⟩
      exact ⟨by omega,⟨hl,by omega⟩,hq⟩
  have card := card_erase_of_mem top
  rw [erase] at card
  have eqL := erase_isolated (fun _ (h : _ ∈ support p) => (mem_Icc.mp (mem_filter.mp h).1).2) missing
  rw [erase] at eqL
  have := earlier (p-1) (by omega) (by omega)
  change Module.rank ℤ (lattice (support (p-1))) = _ at this
  have eqR : Module.rank ℤ (lattice (support p)) = (((support p).card-3 : ℕ) : Cardinal) := by
    rw [eqL,this]
    exact_mod_cast (by omega : (support (p-1)).card-2 = (support p).card-3)
  have sub : {3,5,p} ⊆ support p := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
    · exact top
  have size : 3 ≤ (support p).card := by
    simpa [show 3 ≠ p by omega,show 5 ≠ p by omega] using card_le_card sub
  refine ⟨earlier,eqR,fun hp => ?_⟩
  change Module.rank ℤ (lattice (support p)) = _ at hp
  have bad : (support p).card-3 = (support p).card-2 := by exact_mod_cast eqR.symm.trans hp
  omega

theorem obstruction_below_failure {m : ℕ} (hm : 5 ≤ m) (fail : ¬ rankGoal m) :
    ∃ p ≤ m, 100000000 < p ∧ p.Prime ∧ ¬ witnessed (support p) p ∧
      (∀ b : ℕ, b.Prime → b < p → 20000 < p-b) ∧
      (∀ n : ℕ, 5 ≤ n → n < p → rankGoal n) ∧
      Module.rank ℤ (lattice (support p)) = (((support p).card-3 : ℕ) : Cardinal) ∧ ¬ rankGoal p := by
  classical
  have ex : ∃ p : ℕ, 7 ≤ p ∧ p ≤ m ∧ p.Prime ∧ ¬ witnessed (support p) p := by
    by_contra! noex
    exact fail (rank_of_prefix hm noex)
  let p := Nat.find ex
  obtain ⟨h7,hpm,pp,missing⟩ := Nat.find_spec ex
  have prev : ∀ q : ℕ, 7 ≤ q → q < p → q.Prime → witnessed (support q) q := by
    intro q hq hh pq
    by_contra miss
    exact Nat.find_min ex hh ⟨hq,le_trans hh.le hpm,pq,miss⟩
  have high : 100000000 < p := by
    by_contra! small
    exact missing (Certificate.verified_witnesses p h7 small pp)
  refine ⟨p,hpm,high,pp,missing,?_,rank_at_first_exception h7 pp missing prev⟩
  intro b pb hh
  by_contra! gap
  exact missing (Certificate.witness_of_nearby_prime (by omega) pp pb (by omega) hh gap)

theorem unresolved_above_verified (j : ℕ) :
    (unresolved (2^(26+j))).card ≤ j*(j+51) := by
  induction j with
  | zero =>
    have empty : unresolved (2^26) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hs,h7,missing⟩ := mem_filter.mp hp
      obtain ⟨hi,pp,_⟩ := mem_filter.mp hs
      exact missing (Certificate.verified_witnesses p h7
        ((mem_Icc.mp hi).2.trans (by decide : 2^26 ≤ 100000000)) pp)
    change (unresolved (2^26)).card ≤ 0
    rw [empty,card_empty]
  | succ j ih =>
    have step := unresolved_step (26+j)
    change (unresolved (2^(26+j+1))).card ≤ (j+1)*(j+1+51)
    nlinarith

end PrimeRelations
end

section
namespace PrimeRelations

open Finset MeasureTheory

def ShortGapPairTable (width : ℕ := 1700000000000) (anchor : ℕ := 10000) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ width → Even d →
    ∃ a : ℕ, a.Prime ∧ 3 ≤ a ∧ a ≤ anchor ∧ (a+d).Prime

theorem ShortGapPairTable.weaken {width anchor width' anchor' : ℕ}
    (table : ShortGapPairTable width anchor) (hw : width' ≤ width) (ha : anchor ≤ anchor') :
    ShortGapPairTable width' anchor' := by
  intro d hd hwidth heven
  obtain ⟨a, pa, a3, bound, pc⟩ := table d hd (hwidth.trans hw) heven
  exact ⟨a, pa, a3, bound.trans ha, pc⟩

private theorem log_bound20 {p : ℕ} (positive : 0 < p) (top : p ≤ 10^20) :
    Real.log (p : ℝ) ≤ 461/10 := by
  have large : (p : ℝ)^4 ≤ (2 : ℝ)^266 := by
    have le : p^4 ≤ (10^20)^4 := Nat.pow_le_pow_left top 4
    exact_mod_cast le.trans (by decide +kernel : (10^20 : ℕ)^4 ≤ 2^266)
  have hp : (0 : ℝ) < p := by exact_mod_cast positive
  have logs := Real.log_le_log (pow_pos hp 4) large
  rw [Real.log_pow, Real.log_pow] at logs
  norm_num only [Nat.cast_ofNat] at logs
  linarith only [logs, Real.log_two_lt_d9]

private theorem inv_log_integrable {a b : ℝ} (start : 1<a) (ab : a≤b) :
    IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ab]
  apply continuousOn_const.div
  · apply Real.continuousOn_log.mono
    intro t ht
    exact ne_of_gt (by linarith [ht.1] : 0<t)
  · intro t ht
    exact (Real.log_pos (lt_of_lt_of_le start ht.1)).ne'

private theorem short_gap_count {K : ℝ} (estimate : piEstimate K)
    {p u : ℕ} (start : 10000 < u) (width : p = u + 1700000000000) (top : p ≤ 10^20) :
    Nat.primeCounting u + 1 < Nat.primeCounting p := by
  have ur : (2 : ℝ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
  have upr : (u : ℝ) ≤ p := by exact_mod_cast (by omega : u ≤ p)
  have lp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have bound := log_bound20 (p := p) (by omega) top
  have sq : Real.sqrt (p : ℝ) ≤ 10000000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast top⟩
  have logu := Real.log_le_log (by linarith : (0:ℝ)<u) upr
  have Eu : Real.sqrt u * Real.log u ≤ (10000000000 : ℝ) * (461/10) := by
    gcongr
    · exact (Real.sqrt_le_sqrt upr).trans sq
    · exact logu.trans bound
  have Ep : Real.sqrt p * Real.log p ≤ (10000000000 : ℝ) * (461/10) := by
    gcongr
  have scale : 0 < 8 * Real.pi := by positivity
  have residual (n : ℕ) (small : Real.sqrt n * Real.log n ≤ (10000000000 : ℝ) * (461/10)) :
      Real.sqrt n * Real.log n / (8*Real.pi) ≤ 18360000000 := by
    apply (div_le_iff₀ scale).mpr
    nlinarith only [small,Real.pi_gt_d4]
  have fu := (abs_le.mp (estimate u (by omega))).2.trans (residual u Eu)
  have fp := (neg_le_neg (residual p Ep)).trans (abs_le.mp (estimate p (by omega))).1
  have adjacent := intervalIntegral.integral_add_adjacent_intervals
    (inv_log_integrable (by norm_num : (1:ℝ)<2) ur)
    (inv_log_integrable (by linarith : (1:ℝ)<u) upr)
  have lower : ((p:ℝ)-u)/Real.log p ≤ ∫ t in (u:ℝ)..(p:ℝ), 1/Real.log t := by
    have mono := intervalIntegral.integral_mono_on (μ:=volume) upr
      (continuous_const.intervalIntegrable ..) (inv_log_integrable (by linarith) upr)
      (fun t ht => one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1]))
        (Real.log_le_log (by linarith [ht.1]) ht.2))
    simpa [div_eq_mul_inv] using mono
  have widthR : (p : ℝ) = u+1700000000000 := by exact_mod_cast width
  have gain : 36720000001 < ((p:ℝ)-u)/Real.log p := by
    apply (lt_div_iff₀ lp).mpr
    linarith
  have result : (Nat.primeCounting u : ℝ) + 1 < Nat.primeCounting p := by
    linarith only [fu,fp,adjacent,lower,gain]
  exact_mod_cast result

theorem predecessor_short_gap20 (grh : DirichletLNonvanishingRightOfHalf) {p : ℕ}
    (lo : 100000000 < p) (hi : p ≤ 10^20) :
    ∃ b : ℕ, b.Prime ∧ 50000 < b ∧ b < p ∧ p-b ≤ 1700000000000 := by
  by_cases small : p ≤ 1700000050021
  · exact ⟨50021, by norm_num, by omega, by omega, by omega⟩
  let u := p-1700000000000
  have up : u < p := by dsimp [u]; omega
  have start : 50000 < u := by dsimp [u]; omega
  obtain ⟨K,estimate⟩ := desk_pi_estimate grh
  have count := short_gap_count (p := p) (u := u) estimate (by omega) (by dsimp [u]; omega) hi
  by_contra! no
  have sub : p.primesLE \ u.primesLE ⊆ {p} := by
    intro b hb
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hb
    obtain ⟨bp,pb⟩ := Nat.mem_primesLE.mp hp
    have ub : u < b := lt_of_not_ge (fun e => hn (Nat.mem_primesLE.mpr ⟨e,pb⟩))
    apply mem_singleton.mpr
    by_contra ne
    have := no b pb (lt_trans start ub) (lt_of_le_of_ne bp ne)
    dsimp [u] at ub
    omega
  have size := card_le_card sub
  rw [card_sdiff_of_subset (Nat.primesLE_mono up.le), card_singleton,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at size
  omega

theorem witnessed_through_short_gap20 (grh : DirichletLNonvanishingRightOfHalf)
    (table : ShortGapPairTable 1700000000000 50000)
    {p : ℕ} (lo : 7 ≤ p) (hi : p ≤ 10^20) (pp : p.Prime) :
    witnessed (support p) p := by
  by_cases small : p ≤ 100000000
  · exact Certificate.verified_witnesses p lo small pp
  obtain ⟨b,pb,hb,bp,gap⟩ := predecessor_short_gap20 grh (by omega) hi
  have op := pp.odd_of_ne_two (by omega)
  have ob := pb.odd_of_ne_two (by omega)
  have even : Even (p-b) := by
    obtain ⟨j,hj⟩ := op
    obtain ⟨k,hk⟩ := ob
    exact ⟨j-k,by omega⟩
  obtain ⟨a,pa,a3,ab,pc⟩ := table (p-b) (by omega) gap even
  have inSupport {q : ℕ} (prime : q.Prime) (h3 : 3 ≤ q) (less : q < p) : q ∈ support p :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,less.le⟩,prime,prime.odd_of_ne_two (by omega)⟩
  exact ⟨a,inSupport pa a3 (by omega),b,inSupport pb (by omega) bp,
    a+(p-b),inSupport pc (by omega) (by omega),by omega,bp,by omega,by omega⟩

theorem rank_through_short_gap20 (grh : DirichletLNonvanishingRightOfHalf)
    (table : ShortGapPairTable 1700000000000 50000)
    {m : ℕ} (lo : 5 ≤ m) (hi : m ≤ 10^20) : rankGoal m := by
  by_contra fail
  obtain ⟨p,pm,pl,pp,missing,_⟩ := obstruction_below_failure lo fail
  exact missing (witnessed_through_short_gap20 grh table (by omega) (pm.trans hi) pp)

end PrimeRelations
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxRecDepth 65536 in
theorem family : ReportFamily HighOK highMeasure 0 30000 upperTotals.val := by
  rw [upperTotals.property]
  exact sumProof_936

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end
