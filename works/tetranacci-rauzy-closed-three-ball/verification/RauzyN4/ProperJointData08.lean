import RauzyN4.OriginalProperJointContraction
import RauzyN4.CofaceChildFaces08

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ProperJoints.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def proper_0488 : Data Cofaces.Table.row_0488.expanded where
  classifier := Faces.Finite.childFaces_0488
  kinds := [.single,.single,.single,.arc 46,.arc 60,.single,.point,.single,.arc 38,.point,.arc 66,.point,.point,.arc 57,.point]
  checked := by decide +kernel

def proper_0489 : Data Cofaces.Table.row_0489.expanded where
  classifier := Faces.Finite.childFaces_0489
  kinds := [.single,.single,.single,.point,.single,.arc 8,.single,.arc 46,.arc 60,.single,.point,.arc 62,.single,.arc 10,.arc 65,.point,.arc 56,.point,.point,.point,.point,.point,.single,.arc 38,.point,.point,.arc 66,.point,.point,.arc 57,.point,.point,.arc 67,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0490 : Data Cofaces.Table.row_0490.expanded where
  classifier := Faces.Finite.childFaces_0490
  kinds := [.single,.single,.arc 26,.single,.arc 28,.point,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0491 : Data Cofaces.Table.row_0491.expanded where
  classifier := Faces.Finite.childFaces_0491
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.arc 7,.point,.point,.single,.point,.arc 8,.point,.arc 59,.point,.point,.point,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def proper_0492 : Data Cofaces.Table.row_0492.expanded where
  classifier := Faces.Finite.childFaces_0492
  kinds := [.single,.single,.arc 26,.single,.arc 28,.point,.point,.single,.point,.arc 31,.point,.arc 32,.point,.point,.point,.single,.arc 7,.point,.point,.single,.point,.arc 8,.point,.arc 59,.point,.point,.point,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def proper_0493 : Data Cofaces.Table.row_0493.expanded where
  classifier := Faces.Finite.childFaces_0493
  kinds := [.single,.single,.single,.arc 8,.single,.arc 35,.point,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def proper_0494 : Data Cofaces.Table.row_0494.expanded where
  classifier := Faces.Finite.childFaces_0494
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.single,.arc 7,.point,.point,.single,.point,.arc 8,.point,.arc 59,.point,.point,.point,.single,.arc 35,.arc 60,.point,.point,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def proper_0495 : Data Cofaces.Table.row_0495.expanded where
  classifier := Faces.Finite.childFaces_0495
  kinds := [.single,.single,.arc 26,.single,.single,.arc 7,.single,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0496 : Data Cofaces.Table.row_0496.expanded where
  classifier := Faces.Finite.childFaces_0496
  kinds := [.single,.single,.arc 55,.single,.arc 35,.point,.point,.single,.point,.point,.point,.arc 64,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0497 : Data Cofaces.Table.row_0497.expanded where
  classifier := Faces.Finite.childFaces_0497
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 7,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0498 : Data Cofaces.Table.row_0498.expanded where
  classifier := Faces.Finite.childFaces_0498
  kinds := [.single,.single,.arc 26,.single,.arc 50,.single,.point,.arc 55,.point,.single,.arc 7,.single,.arc 35,.point,.point,.single,.point,.point,.point,.arc 64,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0499 : Data Cofaces.Table.row_0499.expanded where
  classifier := Faces.Finite.childFaces_0499
  kinds := [.single,.single,.point,.single,.arc 51,.arc 55,.point,.single,.arc 35,.point,.point,.single,.point,.point,.point,.arc 64,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0500 : Data Cofaces.Table.row_0500.expanded where
  classifier := Faces.Finite.childFaces_0500
  kinds := [.single,.single,.arc 26,.single,.arc 28,.point,.point,.single,.arc 50,.point,.point,.single,.arc 7,.single,.arc 35]
  checked := by decide +kernel

def proper_0501 : Data Cofaces.Table.row_0501.expanded where
  classifier := Faces.Finite.childFaces_0501
  kinds := [.single,.single,.arc 26,.single,.arc 28,.point,.point,.single,.point,.arc 51,.point,.single,.arc 7,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0502 : Data Cofaces.Table.row_0502.expanded where
  classifier := Faces.Finite.childFaces_0502
  kinds := [.single,.single,.arc 26,.single,.arc 28,.point,.point,.single,.arc 50,.point,.point,.single,.point,.arc 51,.point,.arc 55,.point,.point,.point,.single,.arc 7,.single,.arc 35,.point,.point,.single,.point,.point,.point,.arc 64,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0503 : Data Cofaces.Table.row_0503.expanded where
  classifier := Faces.Finite.childFaces_0503
  kinds := [.single,.single,.arc 26,.single,.single,.arc 55,.single,.arc 7,.single,.arc 35,.point,.point,.arc 60,.single,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0504 : Data Cofaces.Table.row_0504.expanded where
  classifier := Faces.Finite.childFaces_0504
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.single,.arc 7,.point,.point,.single,.point,.arc 8,.point,.arc 59,.point,.point,.point,.single,.point,.point,.arc 62,.point,.single,.arc 10,.arc 56,.point,.point,.point,.single,.arc 38,.point,.arc 57,.point,.point,.arc 67,.point,.point,.point]
  checked := by decide +kernel

def proper_0505 : Data Cofaces.Table.row_0505.expanded where
  classifier := Faces.Finite.childFaces_0505
  kinds := [.single,.single,.single,.arc 55,.single,.arc 8,.single,.arc 35,.point,.point,.point,.single,.point,.point,.point,.arc 62,.arc 64,.point,.point,.point,.point,.single,.arc 10,.arc 56,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point,.arc 67,.point,.point,.point]
  checked := by decide +kernel

def proper_0506 : Data Cofaces.Table.row_0506.expanded where
  classifier := Faces.Finite.childFaces_0506
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.single,.arc 55,.single,.arc 7,.point,.point,.single,.point,.arc 8,.point,.arc 59,.point,.point,.point,.single,.arc 35,.point,.point,.arc 60,.point,.point,.single,.point,.point,.point,.point,.arc 62,.point,.arc 64,.point,.point,.point,.point,.point,.point,.single,.arc 10,.arc 56,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point,.arc 67,.point,.point,.point]
  checked := by decide +kernel

def proper_0507 : Data Cofaces.Table.row_0507.expanded where
  classifier := Faces.Finite.childFaces_0507
  kinds := [.single,.single,.single,.point,.arc 35]
  checked := by decide +kernel

def proper_0508 : Data Cofaces.Table.row_0508.expanded where
  classifier := Faces.Finite.childFaces_0508
  kinds := [.single,.single,.single,.arc 62,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point]
  checked := by decide +kernel

def proper_0509 : Data Cofaces.Table.row_0509.expanded where
  classifier := Faces.Finite.childFaces_0509
  kinds := [.single,.single,.single,.arc 55,.single,.point,.arc 35,.point,.point,.single,.arc 62,.point,.point,.point,.arc 64,.point,.point,.point,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0510 : Data Cofaces.Table.row_0510.expanded where
  classifier := Faces.Finite.childFaces_0510
  kinds := [.single,.single,.single,.arc 35,.point]
  checked := by decide +kernel

def proper_0511 : Data Cofaces.Table.row_0511.expanded where
  classifier := Faces.Finite.childFaces_0511
  kinds := [.single,.single,.single,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0512 : Data Cofaces.Table.row_0512.expanded where
  classifier := Faces.Finite.childFaces_0512
  kinds := [.single,.single,.single,.arc 55,.single,.arc 35,.point,.point,.point,.single,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0513 : Data Cofaces.Table.row_0513.expanded where
  classifier := Faces.Finite.childFaces_0513
  kinds := [.single,.single,.single,.arc 50,.single,.point,.arc 35,.point,.point]
  checked := by decide +kernel

def proper_0514 : Data Cofaces.Table.row_0514.expanded where
  classifier := Faces.Finite.childFaces_0514
  kinds := [.single,.single,.arc 50,.single,.single,.arc 62,.point,.point,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point]
  checked := by decide +kernel

def proper_0515 : Data Cofaces.Table.row_0515.expanded where
  classifier := Faces.Finite.childFaces_0515
  kinds := [.single,.single,.single,.arc 50,.single,.arc 55,.single,.point,.arc 35,.point,.point,.point,.point,.single,.arc 62,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0516 : Data Cofaces.Table.row_0516.expanded where
  classifier := Faces.Finite.childFaces_0516
  kinds := [.single,.single,.single,.arc 60,.arc 46,.single,.arc 62,.point,.single,.arc 67,.arc 38,.arc 66,.point,.point,.arc 57,.point,.point]
  checked := by decide +kernel

def proper_0517 : Data Cofaces.Table.row_0517.expanded where
  classifier := Faces.Finite.childFaces_0517
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0518 : Data Cofaces.Table.row_0518.expanded where
  classifier := Faces.Finite.childFaces_0518
  kinds := [.single,.single,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0519 : Data Cofaces.Table.row_0519.expanded where
  classifier := Faces.Finite.childFaces_0519
  kinds := [.single,.single,.point,.single,.arc 51,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0520 : Data Cofaces.Table.row_0520.expanded where
  classifier := Faces.Finite.childFaces_0520
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0521 : Data Cofaces.Table.row_0521.expanded where
  classifier := Faces.Finite.childFaces_0521
  kinds := [.single,.single,.point,.single,.point,.arc 50,.point]
  checked := by decide +kernel

def proper_0522 : Data Cofaces.Table.row_0522.expanded where
  classifier := Faces.Finite.childFaces_0522
  kinds := [.single,.single,.point,.single,.arc 51,.arc 45,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0523 : Data Cofaces.Table.row_0523.expanded where
  classifier := Faces.Finite.childFaces_0523
  kinds := [.single,.single,.arc 50,.single,.point,.arc 45,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0524 : Data Cofaces.Table.row_0524.expanded where
  classifier := Faces.Finite.childFaces_0524
  kinds := [.single,.single,.point,.single,.point,.arc 50,.point,.single,.arc 51,.point,.point,.arc 45,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0525 : Data Cofaces.Table.row_0525.expanded where
  classifier := Faces.Finite.childFaces_0525
  kinds := [.single,.single,.point,.single,.single,.arc 60,.point,.point,.arc 35]
  checked := by decide +kernel

def proper_0526 : Data Cofaces.Table.row_0526.expanded where
  classifier := Faces.Finite.childFaces_0526
  kinds := [.single,.single,.point,.single,.single,.point,.arc 62,.point,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point]
  checked := by decide +kernel

def proper_0527 : Data Cofaces.Table.row_0527.expanded where
  classifier := Faces.Finite.childFaces_0527
  kinds := [.single,.single,.point,.single,.single,.arc 55,.single,.arc 60,.point,.point,.arc 35,.point,.point,.single,.point,.arc 62,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0528 : Data Cofaces.Table.row_0528.expanded where
  classifier := Faces.Finite.childFaces_0528
  kinds := [.single,.single,.single,.point,.single,.point,.arc 35,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0529 : Data Cofaces.Table.row_0529.expanded where
  classifier := Faces.Finite.childFaces_0529
  kinds := [.single,.single,.single,.point,.single,.arc 62,.point,.point,.point,.single,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0530 : Data Cofaces.Table.row_0530.expanded where
  classifier := Faces.Finite.childFaces_0530
  kinds := [.single,.single,.single,.arc 55,.single,.point,.single,.point,.arc 35,.point,.point,.point,.point,.single,.arc 62,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0531 : Data Cofaces.Table.row_0531.expanded where
  classifier := Faces.Finite.childFaces_0531
  kinds := [.single,.single,.point,.single,.single,.arc 51,.point,.point,.single,.arc 60,.point,.point,.arc 35,.point,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0532 : Data Cofaces.Table.row_0532.expanded where
  classifier := Faces.Finite.childFaces_0532
  kinds := [.single,.single,.point,.single,.single,.arc 51,.point,.point,.single,.point,.arc 62,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0533 : Data Cofaces.Table.row_0533.expanded where
  classifier := Faces.Finite.childFaces_0533
  kinds := [.single,.single,.point,.single,.single,.arc 55,.single,.arc 51,.point,.point,.single,.arc 60,.point,.point,.arc 35,.point,.point,.point,.point,.point,.point,.single,.point,.arc 62,.point,.point,.point,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0534 : Data Cofaces.Table.row_0534.expanded where
  classifier := Faces.Finite.childFaces_0534
  kinds := [.single,.single,.single,.point,.single,.arc 60,.arc 35,.point,.point]
  checked := by decide +kernel

def proper_0535 : Data Cofaces.Table.row_0535.expanded where
  classifier := Faces.Finite.childFaces_0535
  kinds := [.single,.single,.point,.single,.single,.point,.point,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0536 : Data Cofaces.Table.row_0536.expanded where
  classifier := Faces.Finite.childFaces_0536
  kinds := [.single,.single,.single,.point,.single,.arc 55,.single,.arc 60,.arc 35,.point,.point,.point,.point,.single,.point,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0537 : Data Cofaces.Table.row_0537.expanded where
  classifier := Faces.Finite.childFaces_0537
  kinds := [.single,.single,.point,.single,.single,.point,.arc 50,.point,.single,.arc 60,.point,.point,.arc 35,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0538 : Data Cofaces.Table.row_0538.expanded where
  classifier := Faces.Finite.childFaces_0538
  kinds := [.single,.single,.point,.single,.point,.arc 50,.point,.single,.single,.point,.arc 62,.point,.point,.point,.point,.point,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point]
  checked := by decide +kernel

def proper_0539 : Data Cofaces.Table.row_0539.expanded where
  classifier := Faces.Finite.childFaces_0539
  kinds := [.single,.single,.point,.single,.single,.point,.arc 50,.point,.single,.arc 55,.single,.arc 60,.point,.point,.arc 35,.point,.point,.point,.point,.point,.point,.single,.point,.arc 62,.point,.point,.point,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0540 : Data Cofaces.Table.row_0540.expanded where
  classifier := Faces.Finite.childFaces_0540
  kinds := [.single,.single,.single,.arc 45,.single,.arc 35,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0541 : Data Cofaces.Table.row_0541.expanded where
  classifier := Faces.Finite.childFaces_0541
  kinds := [.single,.single,.single,.arc 45,.single,.point,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0542 : Data Cofaces.Table.row_0542.expanded where
  classifier := Faces.Finite.childFaces_0542
  kinds := [.single,.single,.single,.arc 55,.single,.arc 45,.single,.arc 35,.point,.point,.point,.point,.point,.single,.point,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.single,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0543 : Data Cofaces.Table.row_0543.expanded where
  classifier := Faces.Finite.childFaces_0543
  kinds := [.single,.single,.single,.point,.single,.arc 51,.arc 45,.point,.single,.arc 60,.arc 35,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0544 : Data Cofaces.Table.row_0544.expanded where
  classifier := Faces.Finite.childFaces_0544
  kinds := [.single,.single,.point,.single,.single,.arc 51,.arc 45,.point,.single,.point,.point,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0545 : Data Cofaces.Table.row_0545.expanded where
  classifier := Faces.Finite.childFaces_0545
  kinds := [.single,.single,.single,.point,.single,.arc 55,.single,.arc 51,.arc 45,.point,.single,.arc 60,.arc 35,.point,.point,.point,.point,.point,.point,.point,.point,.single,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.single,.point,.single,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0546 : Data Cofaces.Table.row_0546.expanded where
  classifier := Faces.Finite.childFaces_0546
  kinds := [.single,.single,.single,.arc 50,.single,.point,.arc 45,.point,.single,.point,.arc 35,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0547 : Data Cofaces.Table.row_0547.expanded where
  classifier := Faces.Finite.childFaces_0547
  kinds := [.single,.single,.arc 50,.single,.single,.point,.arc 45,.point,.single,.arc 62,.point,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 67,.arc 38,.arc 57,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def proper_0548 : Data Cofaces.Table.row_0548.expanded where
  classifier := Faces.Finite.childFaces_0548
  kinds := [.single,.single,.single,.arc 50,.single,.arc 55,.single,.point,.arc 45,.point,.single,.point,.arc 35,.point,.point,.point,.point,.point,.point,.point,.point,.single,.arc 62,.point,.point,.point,.point,.point,.point,.point,.point,.point,.arc 64,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.single,.point,.single,.arc 67,.point,.arc 38,.point,.point,.point,.point,.point,.arc 57,.point,.point,.point,.point,.point,.point,.point,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.ProperJoints.Table
