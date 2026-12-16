import RauzyN4.OriginalProperJointContraction
import RauzyN4.CofaceChildFaces10

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ProperJoints.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def proper_0610 : Data Cofaces.Table.row_0610.expanded where
  classifier := Faces.Finite.childFaces_0610
  kinds := [.single,.single,.point,.single,.point,.arc 40,.point]
  checked := by decide +kernel

def proper_0611 : Data Cofaces.Table.row_0611.expanded where
  classifier := Faces.Finite.childFaces_0611
  kinds := [.single,.single,.arc 40,.single,.arc 60,.point,.point]
  checked := by decide +kernel

def proper_0612 : Data Cofaces.Table.row_0612.expanded where
  classifier := Faces.Finite.childFaces_0612
  kinds := [.single,.single,.point,.single,.point,.arc 40,.point,.single,.arc 18,.arc 60,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0613 : Data Cofaces.Table.row_0613.expanded where
  classifier := Faces.Finite.childFaces_0613
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.point,.point,.point,.single,.arc 7,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0614 : Data Cofaces.Table.row_0614.expanded where
  classifier := Faces.Finite.childFaces_0614
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 7,.point,.point,.single,.point,.arc 60,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0615 : Data Cofaces.Table.row_0615.expanded where
  classifier := Faces.Finite.childFaces_0615
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.point,.point,.point,.single,.arc 7,.point,.point,.point,.point,.point,.point,.single,.point,.arc 18,.point,.arc 60,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0616 : Data Cofaces.Table.row_0616.expanded where
  classifier := Faces.Finite.childFaces_0616
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.point,.point,.point,.single,.point,.point,.point,.arc 40,.point,.point,.point,.single,.arc 7,.point,.point,.point,.point,.point,.point,.arc 61,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0617 : Data Cofaces.Table.row_0617.expanded where
  classifier := Faces.Finite.childFaces_0617
  kinds := [.single,.single,.arc 26,.single,.point,.single,.point,.arc 40,.point,.single,.arc 7,.point,.point,.arc 61,.point,.point,.point,.single,.point,.arc 60,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0618 : Data Cofaces.Table.row_0618.expanded where
  classifier := Faces.Finite.childFaces_0618
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.point,.point,.point,.single,.point,.point,.point,.arc 40,.point,.point,.point,.single,.arc 7,.point,.point,.point,.point,.point,.point,.arc 61,.point,.point,.point,.point,.point,.point,.point,.single,.point,.arc 18,.point,.arc 60,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0619 : Data Cofaces.Table.row_0619.expanded where
  classifier := Faces.Finite.childFaces_0619
  kinds := [.single,.single,.arc 26,.single,.single,.point,.arc 48,.single,.arc 7,.arc 60,.arc 61,.point,.point]
  checked := by decide +kernel

def proper_0620 : Data Cofaces.Table.row_0620.expanded where
  classifier := Faces.Finite.childFaces_0620
  kinds := [.single,.single,.single,.point,.arc 60,.single,.arc 8,.arc 62,.single,.arc 10,.arc 67,.arc 65,.point,.point,.arc 56,.point,.point]
  checked := by decide +kernel

def proper_0621 : Data Cofaces.Table.row_0621.expanded where
  classifier := Faces.Finite.childFaces_0621
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0622 : Data Cofaces.Table.row_0622.expanded where
  classifier := Faces.Finite.childFaces_0622
  kinds := [.single,.single,.arc 22,.single,.point,.arc 51,.point]
  checked := by decide +kernel

def proper_0623 : Data Cofaces.Table.row_0623.expanded where
  classifier := Faces.Finite.childFaces_0623
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0624 : Data Cofaces.Table.row_0624.expanded where
  classifier := Faces.Finite.childFaces_0624
  kinds := [.single,.single,.arc 26,.single,.single,.arc 7,.point]
  checked := by decide +kernel

def proper_0625 : Data Cofaces.Table.row_0625.expanded where
  classifier := Faces.Finite.childFaces_0625
  kinds := [.single,.single,.arc 26,.single,.single,.point,.single,.arc 7,.arc 60,.point,.point]
  checked := by decide +kernel

def proper_0626 : Data Cofaces.Table.row_0626.expanded where
  classifier := Faces.Finite.childFaces_0626
  kinds := [.single,.single,.single,.arc 8,.point,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def proper_0627 : Data Cofaces.Table.row_0627.expanded where
  classifier := Faces.Finite.childFaces_0627
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.single,.arc 7,.point,.point,.arc 60,.single,.point,.arc 8,.point,.point,.arc 59,.point,.point,.point,.point,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def proper_0628 : Data Cofaces.Table.row_0628.expanded where
  classifier := Faces.Finite.childFaces_0628
  kinds := [.single,.single,.single,.point,.single,.arc 8,.point,.arc 62,.point,.single,.arc 10,.arc 67,.arc 56,.point,.point]
  checked := by decide +kernel

def proper_0629 : Data Cofaces.Table.row_0629.expanded where
  classifier := Faces.Finite.childFaces_0629
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.single,.arc 7,.point,.point,.point,.single,.point,.arc 8,.point,.arc 62,.arc 59,.point,.point,.point,.point,.single,.arc 10,.arc 67,.arc 56,.point,.point]
  checked := by decide +kernel

def proper_0630 : Data Cofaces.Table.row_0630.expanded where
  classifier := Faces.Finite.childFaces_0630
  kinds := [.single,.single,.arc 26,.single,.point,.arc 31,.point,.single,.single,.point,.single,.arc 7,.point,.point,.arc 60,.point,.point,.single,.point,.arc 8,.point,.point,.arc 62,.point,.arc 59,.point,.point,.point,.point,.point,.point,.single,.arc 10,.arc 67,.arc 56,.point,.point]
  checked := by decide +kernel

def proper_0631 : Data Cofaces.Table.row_0631.expanded where
  classifier := Faces.Finite.childFaces_0631
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0632 : Data Cofaces.Table.row_0632.expanded where
  classifier := Faces.Finite.childFaces_0632
  kinds := [.single,.single,.arc 51,.single,.point,.point,.point]
  checked := by decide +kernel

def proper_0633 : Data Cofaces.Table.row_0633.expanded where
  classifier := Faces.Finite.childFaces_0633
  kinds := [.single,.single,.arc 26,.single,.arc 50,.single,.arc 7]
  checked := by decide +kernel

def proper_0634 : Data Cofaces.Table.row_0634.expanded where
  classifier := Faces.Finite.childFaces_0634
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0635 : Data Cofaces.Table.row_0635.expanded where
  classifier := Faces.Finite.childFaces_0635
  kinds := [.single,.single,.arc 26,.single,.arc 50,.single,.point,.arc 48,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0636 : Data Cofaces.Table.row_0636.expanded where
  classifier := Faces.Finite.childFaces_0636
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0637 : Data Cofaces.Table.row_0637.expanded where
  classifier := Faces.Finite.childFaces_0637
  kinds := [.single,.single,.arc 53]
  checked := by decide +kernel

def proper_0638 : Data Cofaces.Table.row_0638.expanded where
  classifier := Faces.Finite.childFaces_0638
  kinds := [.single,.single,.point,.single,.arc 53,.arc 48,.point]
  checked := by decide +kernel

def proper_0639 : Data Cofaces.Table.row_0639.expanded where
  classifier := Faces.Finite.childFaces_0639
  kinds := [.single,.single,.arc 50]
  checked := by decide +kernel

def proper_0640 : Data Cofaces.Table.row_0640.expanded where
  classifier := Faces.Finite.childFaces_0640
  kinds := [.single,.single,.arc 50,.single,.arc 53,.arc 40,.point]
  checked := by decide +kernel

def proper_0641 : Data Cofaces.Table.row_0641.expanded where
  classifier := Faces.Finite.childFaces_0641
  kinds := [.single,.single,.point,.single,.arc 26,.single,.arc 50,.point,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0642 : Data Cofaces.Table.row_0642.expanded where
  classifier := Faces.Finite.childFaces_0642
  kinds := [.single,.single,.point,.single,.arc 26,.single,.point,.arc 53,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0643 : Data Cofaces.Table.row_0643.expanded where
  classifier := Faces.Finite.childFaces_0643
  kinds := [.single,.single,.point,.single,.arc 26,.single,.arc 50,.point,.point,.single,.point,.arc 53,.point,.arc 48,.point,.point,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0644 : Data Cofaces.Table.row_0644.expanded where
  classifier := Faces.Finite.childFaces_0644
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0645 : Data Cofaces.Table.row_0645.expanded where
  classifier := Faces.Finite.childFaces_0645
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0646 : Data Cofaces.Table.row_0646.expanded where
  classifier := Faces.Finite.childFaces_0646
  kinds := [.single,.single,.point,.single,.point,.arc 48,.point]
  checked := by decide +kernel

def proper_0647 : Data Cofaces.Table.row_0647.expanded where
  classifier := Faces.Finite.childFaces_0647
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0648 : Data Cofaces.Table.row_0648.expanded where
  classifier := Faces.Finite.childFaces_0648
  kinds := [.single,.single,.arc 14,.single,.point,.point,.point]
  checked := by decide +kernel

def proper_0649 : Data Cofaces.Table.row_0649.expanded where
  classifier := Faces.Finite.childFaces_0649
  kinds := [.single,.single,.point]
  checked := by decide +kernel

def proper_0650 : Data Cofaces.Table.row_0650.expanded where
  classifier := Faces.Finite.childFaces_0650
  kinds := [.single,.single,.arc 14,.single,.point,.point,.point]
  checked := by decide +kernel

def proper_0651 : Data Cofaces.Table.row_0651.expanded where
  classifier := Faces.Finite.childFaces_0651
  kinds := [.single,.single,.point,.single,.point,.arc 48,.point]
  checked := by decide +kernel

def proper_0652 : Data Cofaces.Table.row_0652.expanded where
  classifier := Faces.Finite.childFaces_0652
  kinds := [.single,.single,.arc 14,.single,.point,.point,.point,.single,.point,.point,.point,.arc 48,.point,.point,.point]
  checked := by decide +kernel

def proper_0653 : Data Cofaces.Table.row_0653.expanded where
  classifier := Faces.Finite.childFaces_0653
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.arc 50,.point,.point,.single,.arc 7,.point,.point]
  checked := by decide +kernel

def proper_0654 : Data Cofaces.Table.row_0654.expanded where
  classifier := Faces.Finite.childFaces_0654
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.point,.point,.point,.single,.arc 7,.point,.point]
  checked := by decide +kernel

def proper_0655 : Data Cofaces.Table.row_0655.expanded where
  classifier := Faces.Finite.childFaces_0655
  kinds := [.single,.single,.arc 26,.single,.arc 27,.arc 30,.point,.single,.arc 50,.point,.point,.single,.point,.point,.point,.arc 48,.point,.point,.point,.single,.arc 7,.point,.point]
  checked := by decide +kernel

def proper_0656 : Data Cofaces.Table.row_0656.expanded where
  classifier := Faces.Finite.childFaces_0656
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 50,.point,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0657 : Data Cofaces.Table.row_0657.expanded where
  classifier := Faces.Finite.childFaces_0657
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 27,.arc 30,.point,.arc 14,.point,.single,.arc 50,.point,.point,.point,.point,.point,.point,.single,.arc 7,.point,.point]
  checked := by decide +kernel

def proper_0658 : Data Cofaces.Table.row_0658.expanded where
  classifier := Faces.Finite.childFaces_0658
  kinds := [.single,.single,.arc 26,.single,.point,.single,.point,.point,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0659 : Data Cofaces.Table.row_0659.expanded where
  classifier := Faces.Finite.childFaces_0659
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 27,.arc 30,.point,.arc 14,.point,.single,.point,.point,.point,.point,.point,.point,.point,.single,.arc 7,.point,.point]
  checked := by decide +kernel

def proper_0660 : Data Cofaces.Table.row_0660.expanded where
  classifier := Faces.Finite.childFaces_0660
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 50,.point,.point,.single,.point,.point,.point,.arc 48,.point,.point,.point,.single,.arc 7]
  checked := by decide +kernel

def proper_0661 : Data Cofaces.Table.row_0661.expanded where
  classifier := Faces.Finite.childFaces_0661
  kinds := [.single,.single,.arc 26,.single,.point,.single,.arc 27,.arc 30,.point,.arc 14,.point,.single,.arc 50,.point,.point,.point,.point,.point,.point,.single,.point,.point,.point,.point,.point,.point,.point,.arc 48,.point,.point,.point,.point,.point,.point,.point,.single,.arc 7,.point,.point]
  checked := by decide +kernel

def proper_0662 : Data Cofaces.Table.row_0662.expanded where
  classifier := Faces.Finite.childFaces_0662
  kinds := [.single,.single,.point,.single,.point,.point,.point]
  checked := by decide +kernel

def proper_0663 : Data Cofaces.Table.row_0663.expanded where
  classifier := Faces.Finite.childFaces_0663
  kinds := [.single,.single,.point,.single,.arc 53,.point,.point]
  checked := by decide +kernel

def proper_0664 : Data Cofaces.Table.row_0664.expanded where
  classifier := Faces.Finite.childFaces_0664
  kinds := [.single,.single,.point,.single,.point,.point,.point,.single,.arc 53,.point,.point,.arc 48,.point,.point,.point]
  checked := by decide +kernel

def proper_0665 : Data Cofaces.Table.row_0665.expanded where
  classifier := Faces.Finite.childFaces_0665
  kinds := [.single,.single,.arc 26,.single,.point,.point,.point]
  checked := by decide +kernel

def proper_0666 : Data Cofaces.Table.row_0666.expanded where
  classifier := Faces.Finite.childFaces_0666
  kinds := [.single,.single,.arc 26,.single,.point,.arc 14,.point,.single,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0667 : Data Cofaces.Table.row_0667.expanded where
  classifier := Faces.Finite.childFaces_0667
  kinds := [.single,.single,.arc 26,.single,.arc 53,.point,.point]
  checked := by decide +kernel

def proper_0668 : Data Cofaces.Table.row_0668.expanded where
  classifier := Faces.Finite.childFaces_0668
  kinds := [.single,.single,.arc 26,.single,.point,.arc 14,.point,.single,.arc 53,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

def proper_0669 : Data Cofaces.Table.row_0669.expanded where
  classifier := Faces.Finite.childFaces_0669
  kinds := [.single,.single,.arc 26,.single,.point,.point,.point,.single,.arc 53,.point,.point,.arc 48,.point,.point,.point]
  checked := by decide +kernel

def proper_0670 : Data Cofaces.Table.row_0670.expanded where
  classifier := Faces.Finite.childFaces_0670
  kinds := [.single,.single,.arc 26,.single,.point,.arc 14,.point,.single,.point,.point,.point,.point,.point,.point,.point,.single,.arc 53,.point,.point,.point,.point,.point,.point,.arc 48,.point,.point,.point,.point,.point,.point,.point]
  checked := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.ProperJoints.Table
