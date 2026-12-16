import RauzyN4.BinaryCarryBase

noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem binary_reject_0 : ¬CarrySurvives (![-3,-1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1 : ¬CarrySurvives (![-3,-1,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_2 : ¬CarrySurvives (![-3,-1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_3 : ¬CarrySurvives (![1,-3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_0

  · simpa [signedStep] using binary_reject_1

  · simpa [signedStep] using binary_reject_2

theorem binary_reject_4 : ¬CarrySurvives (![-3,-1,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_5 : ¬CarrySurvives (![-3,-1,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_6 : ¬CarrySurvives (![-3,-1,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_7 : ¬CarrySurvives (![1,-3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_4

  · simpa [signedStep] using binary_reject_5

  · simpa [signedStep] using binary_reject_6

theorem binary_reject_8 : ¬CarrySurvives (![1,1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_3

  · simpa [signedStep] using binary_reject_7

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_9 : ¬CarrySurvives (![-3,0,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_10 : ¬CarrySurvives (![-3,0,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_11 : ¬CarrySurvives (![-3,0,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_12 : ¬CarrySurvives (![1,-3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_9

  · simpa [signedStep] using binary_reject_10

  · simpa [signedStep] using binary_reject_11

theorem binary_reject_13 : ¬CarrySurvives (![-3,0,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_14 : ¬CarrySurvives (![-3,0,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_15 : ¬CarrySurvives (![-3,0,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_16 : ¬CarrySurvives (![1,-3,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_13

  · simpa [signedStep] using binary_reject_14

  · simpa [signedStep] using binary_reject_15

theorem binary_reject_17 : ¬CarrySurvives (![-3,0,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_18 : ¬CarrySurvives (![-3,0,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_19 : ¬CarrySurvives (![-3,0,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_20 : ¬CarrySurvives (![1,-3,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_17

  · simpa [signedStep] using binary_reject_18

  · simpa [signedStep] using binary_reject_19

theorem binary_reject_21 : ¬CarrySurvives (![1,1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_12

  · simpa [signedStep] using binary_reject_16

  · simpa [signedStep] using binary_reject_20

theorem binary_reject_22 : ¬CarrySurvives (![-3,1,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_23 : ¬CarrySurvives (![-3,1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_24 : ¬CarrySurvives (![-3,1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_25 : ¬CarrySurvives (![1,-3,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_22

  · simpa [signedStep] using binary_reject_23

  · simpa [signedStep] using binary_reject_24

theorem binary_reject_26 : ¬CarrySurvives (![-3,1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_27 : ¬CarrySurvives (![-3,1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_28 : ¬CarrySurvives (![-3,1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_29 : ¬CarrySurvives (![1,-3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_26

  · simpa [signedStep] using binary_reject_27

  · simpa [signedStep] using binary_reject_28

theorem binary_reject_30 : ¬CarrySurvives (![-3,1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_31 : ¬CarrySurvives (![-3,1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_32 : ¬CarrySurvives (![-3,1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_33 : ¬CarrySurvives (![1,-3,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_30

  · simpa [signedStep] using binary_reject_31

  · simpa [signedStep] using binary_reject_32

theorem binary_reject_34 : ¬CarrySurvives (![1,1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_25

  · simpa [signedStep] using binary_reject_29

  · simpa [signedStep] using binary_reject_33

theorem binary_reject_35 : ¬CarrySurvives (![-1,1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_8

  · simpa [signedStep] using binary_reject_21

  · simpa [signedStep] using binary_reject_34

theorem binary_reject_36 : ¬CarrySurvives (![3,1,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_37 : ¬CarrySurvives (![3,1,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_38 : ¬CarrySurvives (![3,1,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_39 : ¬CarrySurvives (![-2,3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_36

  · simpa [signedStep] using binary_reject_37

  · simpa [signedStep] using binary_reject_38

theorem binary_reject_40 : ¬CarrySurvives (![3,1,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_41 : ¬CarrySurvives (![3,1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_42 : ¬CarrySurvives (![3,1,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_43 : ¬CarrySurvives (![-2,3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_40

  · simpa [signedStep] using binary_reject_41

  · simpa [signedStep] using binary_reject_42

theorem binary_reject_44 : ¬CarrySurvives (![-2,-2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_39

  · simpa [signedStep] using binary_reject_43

theorem binary_reject_45 : ¬CarrySurvives (![3,2,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_46 : ¬CarrySurvives (![3,2,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_47 : ¬CarrySurvives (![3,2,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_48 : ¬CarrySurvives (![-2,3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_45

  · simpa [signedStep] using binary_reject_46

  · simpa [signedStep] using binary_reject_47

theorem binary_reject_49 : ¬CarrySurvives (![-2,-2,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_48

theorem binary_reject_50 : ¬CarrySurvives (![-2,-2,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_51 : ¬CarrySurvives (![1,-2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_44

  · simpa [signedStep] using binary_reject_49

  · simpa [signedStep] using binary_reject_50

theorem binary_reject_52 : ¬CarrySurvives (![4,0,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_53 : ¬CarrySurvives (![4,0,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_54 : ¬CarrySurvives (![4,0,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_55 : ¬CarrySurvives (![-2,4,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_52

  · simpa [signedStep] using binary_reject_53

  · simpa [signedStep] using binary_reject_54

theorem binary_reject_56 : ¬CarrySurvives (![4,0,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_57 : ¬CarrySurvives (![4,0,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_58 : ¬CarrySurvives (![4,0,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_59 : ¬CarrySurvives (![-2,4,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_56

  · simpa [signedStep] using binary_reject_57

  · simpa [signedStep] using binary_reject_58

theorem binary_reject_60 : ¬CarrySurvives (![-2,-2,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_55

  · simpa [signedStep] using binary_reject_59

theorem binary_reject_61 : ¬CarrySurvives (![4,1,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_62 : ¬CarrySurvives (![4,1,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_63 : ¬CarrySurvives (![4,1,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_64 : ¬CarrySurvives (![-2,4,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_61

  · simpa [signedStep] using binary_reject_62

  · simpa [signedStep] using binary_reject_63

theorem binary_reject_65 : ¬CarrySurvives (![-2,-2,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_64

theorem binary_reject_66 : ¬CarrySurvives (![-2,-2,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_67 : ¬CarrySurvives (![1,-2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_60

  · simpa [signedStep] using binary_reject_65

  · simpa [signedStep] using binary_reject_66

theorem binary_reject_68 : ¬CarrySurvives (![1,1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_51

  · simpa [signedStep] using binary_reject_67

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_69 : ¬CarrySurvives (![2,1,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_70 : ¬CarrySurvives (![-4,0,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_71 : ¬CarrySurvives (![-4,0,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_72 : ¬CarrySurvives (![-4,0,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_73 : ¬CarrySurvives (![1,-4,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_70

  · simpa [signedStep] using binary_reject_71

  · simpa [signedStep] using binary_reject_72

theorem binary_reject_74 : ¬CarrySurvives (![2,1,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_73

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_75 : ¬CarrySurvives (![-4,1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_76 : ¬CarrySurvives (![-4,1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_77 : ¬CarrySurvives (![-4,1,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_78 : ¬CarrySurvives (![1,-4,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_75

  · simpa [signedStep] using binary_reject_76

  · simpa [signedStep] using binary_reject_77

theorem binary_reject_79 : ¬CarrySurvives (![-4,1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_80 : ¬CarrySurvives (![-4,1,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_81 : ¬CarrySurvives (![-4,1,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_82 : ¬CarrySurvives (![1,-4,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_79

  · simpa [signedStep] using binary_reject_80

  · simpa [signedStep] using binary_reject_81

theorem binary_reject_83 : ¬CarrySurvives (![2,1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_78

  · simpa [signedStep] using binary_reject_82

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_84 : ¬CarrySurvives (![-1,2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_69

  · simpa [signedStep] using binary_reject_74

  · simpa [signedStep] using binary_reject_83

theorem binary_reject_85 : ¬CarrySurvives (![2,1,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_86 : ¬CarrySurvives (![2,1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_7

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_87 : ¬CarrySurvives (![2,1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_16

  · simpa [signedStep] using binary_reject_20

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_88 : ¬CarrySurvives (![-1,2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_85

  · simpa [signedStep] using binary_reject_86

  · simpa [signedStep] using binary_reject_87

theorem binary_reject_89 : ¬CarrySurvives (![-2,-1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_84

  · simpa [signedStep] using binary_reject_88

theorem binary_reject_90 : ¬CarrySurvives (![2,2,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_91 : ¬CarrySurvives (![-4,-1,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_92 : ¬CarrySurvives (![-4,-1,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_93 : ¬CarrySurvives (![-4,-1,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_94 : ¬CarrySurvives (![2,-4,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_91

  · simpa [signedStep] using binary_reject_92

  · simpa [signedStep] using binary_reject_93

theorem binary_reject_95 : ¬CarrySurvives (![2,2,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_94

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_96 : ¬CarrySurvives (![-4,0,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_97 : ¬CarrySurvives (![-4,0,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_98 : ¬CarrySurvives (![-4,0,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_99 : ¬CarrySurvives (![2,-4,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_96

  · simpa [signedStep] using binary_reject_97

  · simpa [signedStep] using binary_reject_98

theorem binary_reject_100 : ¬CarrySurvives (![-4,0,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_101 : ¬CarrySurvives (![2,-4,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_71

  · simpa [signedStep] using binary_reject_72

  · simpa [signedStep] using binary_reject_100

theorem binary_reject_102 : ¬CarrySurvives (![2,2,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_99

  · simpa [signedStep] using binary_reject_101

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_103 : ¬CarrySurvives (![-1,2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_90

  · simpa [signedStep] using binary_reject_95

  · simpa [signedStep] using binary_reject_102

theorem binary_reject_104 : ¬CarrySurvives (![-2,-1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_103

theorem binary_reject_105 : ¬CarrySurvives (![-2,-1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_106 : ¬CarrySurvives (![1,-2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_89

  · simpa [signedStep] using binary_reject_104

  · simpa [signedStep] using binary_reject_105

theorem binary_reject_107 : ¬CarrySurvives (![3,0,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_108 : ¬CarrySurvives (![3,0,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_109 : ¬CarrySurvives (![3,0,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_110 : ¬CarrySurvives (![-1,3,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_107

  · simpa [signedStep] using binary_reject_108

  · simpa [signedStep] using binary_reject_109

theorem binary_reject_111 : ¬CarrySurvives (![3,0,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_112 : ¬CarrySurvives (![3,0,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_113 : ¬CarrySurvives (![3,0,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_114 : ¬CarrySurvives (![-1,3,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_111

  · simpa [signedStep] using binary_reject_112

  · simpa [signedStep] using binary_reject_113

theorem binary_reject_115 : ¬CarrySurvives (![-2,-1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_110

  · simpa [signedStep] using binary_reject_114

theorem binary_reject_116 : ¬CarrySurvives (![3,1,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_117 : ¬CarrySurvives (![-1,3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_37

  · simpa [signedStep] using binary_reject_38

  · simpa [signedStep] using binary_reject_116

theorem binary_reject_118 : ¬CarrySurvives (![-2,-1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_117

theorem binary_reject_119 : ¬CarrySurvives (![-2,-1,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_120 : ¬CarrySurvives (![1,-2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_115

  · simpa [signedStep] using binary_reject_118

  · simpa [signedStep] using binary_reject_119

theorem binary_reject_121 : ¬CarrySurvives (![4,-1,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_122 : ¬CarrySurvives (![4,-1,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_123 : ¬CarrySurvives (![4,-1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_124 : ¬CarrySurvives (![-1,4,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_121

  · simpa [signedStep] using binary_reject_122

  · simpa [signedStep] using binary_reject_123

theorem binary_reject_125 : ¬CarrySurvives (![4,-1,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_126 : ¬CarrySurvives (![4,-1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_127 : ¬CarrySurvives (![4,-1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_128 : ¬CarrySurvives (![-1,4,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_125

  · simpa [signedStep] using binary_reject_126

  · simpa [signedStep] using binary_reject_127

theorem binary_reject_129 : ¬CarrySurvives (![-2,-1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_124

  · simpa [signedStep] using binary_reject_128

theorem binary_reject_130 : ¬CarrySurvives (![4,0,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_131 : ¬CarrySurvives (![-1,4,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_53

  · simpa [signedStep] using binary_reject_54

  · simpa [signedStep] using binary_reject_130

theorem binary_reject_132 : ¬CarrySurvives (![-2,-1,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_131

theorem binary_reject_133 : ¬CarrySurvives (![-2,-1,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_134 : ¬CarrySurvives (![1,-2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_129

  · simpa [signedStep] using binary_reject_132

  · simpa [signedStep] using binary_reject_133

theorem binary_reject_135 : ¬CarrySurvives (![1,1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_106

  · simpa [signedStep] using binary_reject_120

  · simpa [signedStep] using binary_reject_134

theorem binary_reject_136 : ¬CarrySurvives (![-4,1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_137 : ¬CarrySurvives (![-4,1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_138 : ¬CarrySurvives (![-4,1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_139 : ¬CarrySurvives (![1,-4,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_136

  · simpa [signedStep] using binary_reject_137

  · simpa [signedStep] using binary_reject_138

theorem binary_reject_140 : ¬CarrySurvives (![1,1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_139

  · simpa [signedStep] using binary_reject_78

  · simpa [signedStep] using binary_reject_82

theorem binary_reject_141 : ¬CarrySurvives (![-4,2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_142 : ¬CarrySurvives (![-4,2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_143 : ¬CarrySurvives (![-4,2,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_144 : ¬CarrySurvives (![1,-4,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_141

  · simpa [signedStep] using binary_reject_142

  · simpa [signedStep] using binary_reject_143

theorem binary_reject_145 : ¬CarrySurvives (![-4,2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_146 : ¬CarrySurvives (![-4,2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_147 : ¬CarrySurvives (![-4,2,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_148 : ¬CarrySurvives (![1,-4,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_145

  · simpa [signedStep] using binary_reject_146

  · simpa [signedStep] using binary_reject_147

theorem binary_reject_149 : ¬CarrySurvives (![-4,2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_150 : ¬CarrySurvives (![-4,2,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_151 : ¬CarrySurvives (![-4,2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_152 : ¬CarrySurvives (![1,-4,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_149

  · simpa [signedStep] using binary_reject_150

  · simpa [signedStep] using binary_reject_151

theorem binary_reject_153 : ¬CarrySurvives (![1,1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_144

  · simpa [signedStep] using binary_reject_148

  · simpa [signedStep] using binary_reject_152

theorem binary_reject_154 : ¬CarrySurvives (![-4,3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_155 : ¬CarrySurvives (![-4,3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_156 : ¬CarrySurvives (![-4,3,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_157 : ¬CarrySurvives (![1,-4,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_154

  · simpa [signedStep] using binary_reject_155

  · simpa [signedStep] using binary_reject_156

theorem binary_reject_158 : ¬CarrySurvives (![-4,3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_159 : ¬CarrySurvives (![-4,3,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_160 : ¬CarrySurvives (![-4,3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_161 : ¬CarrySurvives (![1,-4,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_158

  · simpa [signedStep] using binary_reject_159

  · simpa [signedStep] using binary_reject_160

theorem binary_reject_162 : ¬CarrySurvives (![-4,3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_163 : ¬CarrySurvives (![-4,3,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_164 : ¬CarrySurvives (![-4,3,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_165 : ¬CarrySurvives (![1,-4,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_162

  · simpa [signedStep] using binary_reject_163

  · simpa [signedStep] using binary_reject_164

theorem binary_reject_166 : ¬CarrySurvives (![1,1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_157

  · simpa [signedStep] using binary_reject_161

  · simpa [signedStep] using binary_reject_165

theorem binary_reject_167 : ¬CarrySurvives (![0,1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_140

  · simpa [signedStep] using binary_reject_153

  · simpa [signedStep] using binary_reject_166

theorem binary_reject_168 : ¬CarrySurvives (![-3,2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_169 : ¬CarrySurvives (![-3,2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_170 : ¬CarrySurvives (![-3,2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_171 : ¬CarrySurvives (![1,-3,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_168

  · simpa [signedStep] using binary_reject_169

  · simpa [signedStep] using binary_reject_170

theorem binary_reject_172 : ¬CarrySurvives (![-3,2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_173 : ¬CarrySurvives (![-3,2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_174 : ¬CarrySurvives (![-3,2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_175 : ¬CarrySurvives (![1,-3,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_172

  · simpa [signedStep] using binary_reject_173

  · simpa [signedStep] using binary_reject_174

theorem binary_reject_176 : ¬CarrySurvives (![-3,2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_177 : ¬CarrySurvives (![-3,2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_178 : ¬CarrySurvives (![-3,2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_179 : ¬CarrySurvives (![1,-3,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_176

  · simpa [signedStep] using binary_reject_177

  · simpa [signedStep] using binary_reject_178

theorem binary_reject_180 : ¬CarrySurvives (![1,1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_171

  · simpa [signedStep] using binary_reject_175

  · simpa [signedStep] using binary_reject_179

theorem binary_reject_181 : ¬CarrySurvives (![0,1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_21

  · simpa [signedStep] using binary_reject_34

  · simpa [signedStep] using binary_reject_180

theorem binary_reject_182 : ¬CarrySurvives (![-2,0,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_167

  · simpa [signedStep] using binary_reject_181

theorem binary_reject_183 : ¬CarrySurvives (![-4,0,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_184 : ¬CarrySurvives (![-4,0,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_185 : ¬CarrySurvives (![2,-4,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_183

  · simpa [signedStep] using binary_reject_184

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_186 : ¬CarrySurvives (![1,2,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_185

  · simpa [signedStep] using binary_reject_99

  · simpa [signedStep] using binary_reject_101

theorem binary_reject_187 : ¬CarrySurvives (![-4,1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_188 : ¬CarrySurvives (![-4,1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_189 : ¬CarrySurvives (![2,-4,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_187

  · simpa [signedStep] using binary_reject_188

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_190 : ¬CarrySurvives (![-4,1,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_191 : ¬CarrySurvives (![2,-4,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_137

  · simpa [signedStep] using binary_reject_138

  · simpa [signedStep] using binary_reject_190

theorem binary_reject_192 : ¬CarrySurvives (![-4,1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_193 : ¬CarrySurvives (![2,-4,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_76

  · simpa [signedStep] using binary_reject_77

  · simpa [signedStep] using binary_reject_192

theorem binary_reject_194 : ¬CarrySurvives (![1,2,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_189

  · simpa [signedStep] using binary_reject_191

  · simpa [signedStep] using binary_reject_193

theorem binary_reject_195 : ¬CarrySurvives (![-4,2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_196 : ¬CarrySurvives (![-4,2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_197 : ¬CarrySurvives (![2,-4,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_195

  · simpa [signedStep] using binary_reject_196

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_198 : ¬CarrySurvives (![-4,2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_199 : ¬CarrySurvives (![2,-4,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_142

  · simpa [signedStep] using binary_reject_143

  · simpa [signedStep] using binary_reject_198

theorem binary_reject_200 : ¬CarrySurvives (![-4,2,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_201 : ¬CarrySurvives (![2,-4,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_146

  · simpa [signedStep] using binary_reject_147

  · simpa [signedStep] using binary_reject_200

theorem binary_reject_202 : ¬CarrySurvives (![1,2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_197

  · simpa [signedStep] using binary_reject_199

  · simpa [signedStep] using binary_reject_201

theorem binary_reject_203 : ¬CarrySurvives (![0,1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_186

  · simpa [signedStep] using binary_reject_194

  · simpa [signedStep] using binary_reject_202

theorem binary_reject_204 : ¬CarrySurvives (![-2,0,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_203

theorem binary_reject_205 : ¬CarrySurvives (![-2,0,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_206 : ¬CarrySurvives (![1,-2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_182

  · simpa [signedStep] using binary_reject_204

  · simpa [signedStep] using binary_reject_205

theorem binary_reject_207 : ¬CarrySurvives (![-4,1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_208 : ¬CarrySurvives (![0,-4,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_207

  · simpa [signedStep] using binary_reject_79

  · simpa [signedStep] using binary_reject_80

theorem binary_reject_209 : ¬CarrySurvives (![2,0,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_208

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_210 : ¬CarrySurvives (![-4,2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_211 : ¬CarrySurvives (![0,-4,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_210

  · simpa [signedStep] using binary_reject_149

  · simpa [signedStep] using binary_reject_150

theorem binary_reject_212 : ¬CarrySurvives (![-4,2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_213 : ¬CarrySurvives (![-4,2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_214 : ¬CarrySurvives (![-4,2,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_215 : ¬CarrySurvives (![0,-4,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_212

  · simpa [signedStep] using binary_reject_213

  · simpa [signedStep] using binary_reject_214

theorem binary_reject_216 : ¬CarrySurvives (![2,0,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_211

  · simpa [signedStep] using binary_reject_215

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_217 : ¬CarrySurvives (![-4,3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_218 : ¬CarrySurvives (![0,-4,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_217

  · simpa [signedStep] using binary_reject_162

  · simpa [signedStep] using binary_reject_163

theorem binary_reject_219 : ¬CarrySurvives (![-4,3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_220 : ¬CarrySurvives (![-4,3,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_221 : ¬CarrySurvives (![-4,3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_222 : ¬CarrySurvives (![0,-4,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_219

  · simpa [signedStep] using binary_reject_220

  · simpa [signedStep] using binary_reject_221

theorem binary_reject_223 : ¬CarrySurvives (![-4,3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_224 : ¬CarrySurvives (![-4,3,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_225 : ¬CarrySurvives (![-4,3,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_226 : ¬CarrySurvives (![0,-4,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_223

  · simpa [signedStep] using binary_reject_224

  · simpa [signedStep] using binary_reject_225

theorem binary_reject_227 : ¬CarrySurvives (![2,0,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_218

  · simpa [signedStep] using binary_reject_222

  · simpa [signedStep] using binary_reject_226

theorem binary_reject_228 : ¬CarrySurvives (![0,2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_209

  · simpa [signedStep] using binary_reject_216

  · simpa [signedStep] using binary_reject_227

theorem binary_reject_229 : ¬CarrySurvives (![4,-2,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_230 : ¬CarrySurvives (![4,-2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_231 : ¬CarrySurvives (![4,-2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_232 : ¬CarrySurvives (![0,4,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_229

  · simpa [signedStep] using binary_reject_230

  · simpa [signedStep] using binary_reject_231

theorem binary_reject_233 : ¬CarrySurvives (![-3,0,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_232

theorem binary_reject_234 : ¬CarrySurvives (![0,-3,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_233

  · simpa [signedStep] using binary_reject_17

  · simpa [signedStep] using binary_reject_18

theorem binary_reject_235 : ¬CarrySurvives (![2,0,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_234

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_236 : ¬CarrySurvives (![3,-2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_237 : ¬CarrySurvives (![-2,-4,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_238 : ¬CarrySurvives (![3,-2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_237

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_239 : ¬CarrySurvives (![1,3,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_236

  · simpa [signedStep] using binary_reject_238

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_240 : ¬CarrySurvives (![-3,1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_239

theorem binary_reject_241 : ¬CarrySurvives (![0,-3,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_240

  · simpa [signedStep] using binary_reject_30

  · simpa [signedStep] using binary_reject_31

theorem binary_reject_242 : ¬CarrySurvives (![4,-3,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_243 : ¬CarrySurvives (![4,-3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_244 : ¬CarrySurvives (![1,4,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_242

  · simpa [signedStep] using binary_reject_243

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_245 : ¬CarrySurvives (![-3,1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_244

theorem binary_reject_246 : ¬CarrySurvives (![-3,1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_247 : ¬CarrySurvives (![-3,1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_248 : ¬CarrySurvives (![0,-3,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_245

  · simpa [signedStep] using binary_reject_246

  · simpa [signedStep] using binary_reject_247

theorem binary_reject_249 : ¬CarrySurvives (![2,0,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_241

  · simpa [signedStep] using binary_reject_248

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_250 : ¬CarrySurvives (![2,2,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_251 : ¬CarrySurvives (![-3,2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_250

theorem binary_reject_252 : ¬CarrySurvives (![0,-3,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_251

  · simpa [signedStep] using binary_reject_176

  · simpa [signedStep] using binary_reject_177

theorem binary_reject_253 : ¬CarrySurvives (![2,3,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_254 : ¬CarrySurvives (![-3,2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_253

theorem binary_reject_255 : ¬CarrySurvives (![-3,2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_256 : ¬CarrySurvives (![-3,2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_257 : ¬CarrySurvives (![0,-3,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_254

  · simpa [signedStep] using binary_reject_255

  · simpa [signedStep] using binary_reject_256

theorem binary_reject_258 : ¬CarrySurvives (![2,4,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_259 : ¬CarrySurvives (![-3,2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_258

theorem binary_reject_260 : ¬CarrySurvives (![-3,2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_261 : ¬CarrySurvives (![-3,2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_262 : ¬CarrySurvives (![0,-3,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_259

  · simpa [signedStep] using binary_reject_260

  · simpa [signedStep] using binary_reject_261

theorem binary_reject_263 : ¬CarrySurvives (![2,0,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_252

  · simpa [signedStep] using binary_reject_257

  · simpa [signedStep] using binary_reject_262

theorem binary_reject_264 : ¬CarrySurvives (![0,2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_235

  · simpa [signedStep] using binary_reject_249

  · simpa [signedStep] using binary_reject_263

theorem binary_reject_265 : ¬CarrySurvives (![-2,0,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_228

  · simpa [signedStep] using binary_reject_264

theorem binary_reject_266 : ¬CarrySurvives (![-4,2,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_267 : ¬CarrySurvives (![1,-4,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_213

  · simpa [signedStep] using binary_reject_214

  · simpa [signedStep] using binary_reject_266

theorem binary_reject_268 : ¬CarrySurvives (![2,1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_148

  · simpa [signedStep] using binary_reject_152

  · simpa [signedStep] using binary_reject_267

theorem binary_reject_269 : ¬CarrySurvives (![0,2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_74

  · simpa [signedStep] using binary_reject_83

  · simpa [signedStep] using binary_reject_268

theorem binary_reject_270 : ¬CarrySurvives (![-2,0,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_269

theorem binary_reject_271 : ¬CarrySurvives (![-2,0,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_272 : ¬CarrySurvives (![1,-2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_265

  · simpa [signedStep] using binary_reject_270

  · simpa [signedStep] using binary_reject_271

theorem binary_reject_273 : ¬CarrySurvives (![3,-1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_274 : ¬CarrySurvives (![3,-1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_275 : ¬CarrySurvives (![-1,-4,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_223

  · simpa [signedStep] using binary_reject_224

theorem binary_reject_276 : ¬CarrySurvives (![3,-1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_275

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_277 : ¬CarrySurvives (![0,3,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_273

  · simpa [signedStep] using binary_reject_274

  · simpa [signedStep] using binary_reject_276

theorem binary_reject_278 : ¬CarrySurvives (![3,-1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_279 : ¬CarrySurvives (![3,-1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_280 : ¬CarrySurvives (![-1,-3,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_259

  · simpa [signedStep] using binary_reject_260

theorem binary_reject_281 : ¬CarrySurvives (![3,-1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_280

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_282 : ¬CarrySurvives (![0,3,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_278

  · simpa [signedStep] using binary_reject_279

  · simpa [signedStep] using binary_reject_281

theorem binary_reject_283 : ¬CarrySurvives (![-2,0,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_277

  · simpa [signedStep] using binary_reject_282

theorem binary_reject_284 : ¬CarrySurvives (![3,0,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_215

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_285 : ¬CarrySurvives (![0,3,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_108

  · simpa [signedStep] using binary_reject_109

  · simpa [signedStep] using binary_reject_284

theorem binary_reject_286 : ¬CarrySurvives (![-2,0,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_285

theorem binary_reject_287 : ¬CarrySurvives (![-2,0,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_288 : ¬CarrySurvives (![1,-2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_283

  · simpa [signedStep] using binary_reject_286

  · simpa [signedStep] using binary_reject_287

theorem binary_reject_289 : ¬CarrySurvives (![1,1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_206

  · simpa [signedStep] using binary_reject_272

  · simpa [signedStep] using binary_reject_288

theorem binary_reject_290 : ¬CarrySurvives (![-1,1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_68

  · simpa [signedStep] using binary_reject_135

  · simpa [signedStep] using binary_reject_289

theorem binary_reject_291 : ¬CarrySurvives (![-4,4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_292 : ¬CarrySurvives (![-4,4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_293 : ¬CarrySurvives (![-4,4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_294 : ¬CarrySurvives (![0,-4,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_291

  · simpa [signedStep] using binary_reject_292

  · simpa [signedStep] using binary_reject_293

theorem binary_reject_295 : ¬CarrySurvives (![-4,4,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_296 : ¬CarrySurvives (![-4,4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_297 : ¬CarrySurvives (![-4,4,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_298 : ¬CarrySurvives (![0,-4,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_295

  · simpa [signedStep] using binary_reject_296

  · simpa [signedStep] using binary_reject_297

theorem binary_reject_299 : ¬CarrySurvives (![-4,4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_300 : ¬CarrySurvives (![-4,4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_301 : ¬CarrySurvives (![-4,4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_302 : ¬CarrySurvives (![0,-4,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_299

  · simpa [signedStep] using binary_reject_300

  · simpa [signedStep] using binary_reject_301

theorem binary_reject_303 : ¬CarrySurvives (![0,0,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_294

  · simpa [signedStep] using binary_reject_298

  · simpa [signedStep] using binary_reject_302

theorem binary_reject_304 : ¬CarrySurvives (![1,0,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_303

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_305 : ¬CarrySurvives (![3,-1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_306 : ¬CarrySurvives (![-3,3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_305

theorem binary_reject_307 : ¬CarrySurvives (![-3,3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_308 : ¬CarrySurvives (![-3,3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_309 : ¬CarrySurvives (![0,-3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_306

  · simpa [signedStep] using binary_reject_307

  · simpa [signedStep] using binary_reject_308

theorem binary_reject_310 : ¬CarrySurvives (![3,0,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_311 : ¬CarrySurvives (![-3,3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_310

theorem binary_reject_312 : ¬CarrySurvives (![-3,3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_313 : ¬CarrySurvives (![-3,3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_314 : ¬CarrySurvives (![0,-3,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_311

  · simpa [signedStep] using binary_reject_312

  · simpa [signedStep] using binary_reject_313

theorem binary_reject_315 : ¬CarrySurvives (![3,1,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_316 : ¬CarrySurvives (![-3,3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_315

theorem binary_reject_317 : ¬CarrySurvives (![-3,3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_318 : ¬CarrySurvives (![-3,3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_319 : ¬CarrySurvives (![0,-3,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_316

  · simpa [signedStep] using binary_reject_317

  · simpa [signedStep] using binary_reject_318

theorem binary_reject_320 : ¬CarrySurvives (![0,0,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_309

  · simpa [signedStep] using binary_reject_314

  · simpa [signedStep] using binary_reject_319

theorem binary_reject_321 : ¬CarrySurvives (![4,-2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_322 : ¬CarrySurvives (![-3,4,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_321

theorem binary_reject_323 : ¬CarrySurvives (![-3,4,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_324 : ¬CarrySurvives (![-3,4,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_325 : ¬CarrySurvives (![0,-3,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_322

  · simpa [signedStep] using binary_reject_323

  · simpa [signedStep] using binary_reject_324

theorem binary_reject_326 : ¬CarrySurvives (![4,-1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_327 : ¬CarrySurvives (![-3,4,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_326

theorem binary_reject_328 : ¬CarrySurvives (![-3,4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_329 : ¬CarrySurvives (![-3,4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_330 : ¬CarrySurvives (![0,-3,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_327

  · simpa [signedStep] using binary_reject_328

  · simpa [signedStep] using binary_reject_329

theorem binary_reject_331 : ¬CarrySurvives (![4,0,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_332 : ¬CarrySurvives (![-3,4,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_331

theorem binary_reject_333 : ¬CarrySurvives (![-3,4,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_334 : ¬CarrySurvives (![-3,4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_335 : ¬CarrySurvives (![0,-3,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_332

  · simpa [signedStep] using binary_reject_333

  · simpa [signedStep] using binary_reject_334

theorem binary_reject_336 : ¬CarrySurvives (![0,0,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_325

  · simpa [signedStep] using binary_reject_330

  · simpa [signedStep] using binary_reject_335

theorem binary_reject_337 : ¬CarrySurvives (![1,0,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_320

  · simpa [signedStep] using binary_reject_336

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_338 : ¬CarrySurvives (![2,-1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_339 : ¬CarrySurvives (![2,-1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_340 : ¬CarrySurvives (![4,-4,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_341 : ¬CarrySurvives (![4,-4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_342 : ¬CarrySurvives (![4,-4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_343 : ¬CarrySurvives (![-2,4,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_340

  · simpa [signedStep] using binary_reject_341

  · simpa [signedStep] using binary_reject_342

theorem binary_reject_344 : ¬CarrySurvives (![4,-4,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_345 : ¬CarrySurvives (![4,-4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_346 : ¬CarrySurvives (![-2,4,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_344

  · simpa [signedStep] using binary_reject_345

theorem binary_reject_347 : ¬CarrySurvives (![4,-4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_348 : ¬CarrySurvives (![-2,4,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_347

theorem binary_reject_349 : ¬CarrySurvives (![0,-2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_343

  · simpa [signedStep] using binary_reject_346

  · simpa [signedStep] using binary_reject_348

theorem binary_reject_350 : ¬CarrySurvives (![4,-3,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_351 : ¬CarrySurvives (![4,-3,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_352 : ¬CarrySurvives (![4,-3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_353 : ¬CarrySurvives (![-2,4,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_350

  · simpa [signedStep] using binary_reject_351

  · simpa [signedStep] using binary_reject_352

theorem binary_reject_354 : ¬CarrySurvives (![4,-3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_355 : ¬CarrySurvives (![4,-3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_356 : ¬CarrySurvives (![-2,4,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_354

  · simpa [signedStep] using binary_reject_355

theorem binary_reject_357 : ¬CarrySurvives (![4,-3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_358 : ¬CarrySurvives (![-2,4,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_357

theorem binary_reject_359 : ¬CarrySurvives (![0,-2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_353

  · simpa [signedStep] using binary_reject_356

  · simpa [signedStep] using binary_reject_358

theorem binary_reject_360 : ¬CarrySurvives (![4,-2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_361 : ¬CarrySurvives (![4,-2,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_362 : ¬CarrySurvives (![4,-2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_363 : ¬CarrySurvives (![-2,4,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_360

  · simpa [signedStep] using binary_reject_361

  · simpa [signedStep] using binary_reject_362

theorem binary_reject_364 : ¬CarrySurvives (![4,-2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_365 : ¬CarrySurvives (![-2,4,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_321

  · simpa [signedStep] using binary_reject_364

theorem binary_reject_366 : ¬CarrySurvives (![4,-2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_367 : ¬CarrySurvives (![-2,4,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_366

theorem binary_reject_368 : ¬CarrySurvives (![0,-2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_363

  · simpa [signedStep] using binary_reject_365

  · simpa [signedStep] using binary_reject_367

theorem binary_reject_369 : ¬CarrySurvives (![-1,0,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_349

  · simpa [signedStep] using binary_reject_359

  · simpa [signedStep] using binary_reject_368

theorem binary_reject_370 : ¬CarrySurvives (![2,-1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_369

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_371 : ¬CarrySurvives (![-2,2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_338

  · simpa [signedStep] using binary_reject_339

  · simpa [signedStep] using binary_reject_370

theorem binary_reject_372 : ¬CarrySurvives (![2,-1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_373 : ¬CarrySurvives (![-3,4,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_374 : ¬CarrySurvives (![-3,4,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_375 : ¬CarrySurvives (![1,-3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_373

  · simpa [signedStep] using binary_reject_374

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_376 : ¬CarrySurvives (![-3,4,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_377 : ¬CarrySurvives (![-3,4,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_378 : ¬CarrySurvives (![-3,4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_379 : ¬CarrySurvives (![1,-3,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_376

  · simpa [signedStep] using binary_reject_377

  · simpa [signedStep] using binary_reject_378

theorem binary_reject_380 : ¬CarrySurvives (![-3,4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_381 : ¬CarrySurvives (![1,-3,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_323

  · simpa [signedStep] using binary_reject_324

  · simpa [signedStep] using binary_reject_380

theorem binary_reject_382 : ¬CarrySurvives (![-1,1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_375

  · simpa [signedStep] using binary_reject_379

  · simpa [signedStep] using binary_reject_381

theorem binary_reject_383 : ¬CarrySurvives (![2,-1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_382

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_384 : ¬CarrySurvives (![-2,2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_372

  · simpa [signedStep] using binary_reject_383

theorem binary_reject_385 : ¬CarrySurvives (![2,-4,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_386 : ¬CarrySurvives (![-4,4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_387 : ¬CarrySurvives (![2,-4,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_386

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_388 : ¬CarrySurvives (![-4,4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_389 : ¬CarrySurvives (![-4,4,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_390 : ¬CarrySurvives (![2,-4,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_388

  · simpa [signedStep] using binary_reject_389

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_391 : ¬CarrySurvives (![-1,2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_385

  · simpa [signedStep] using binary_reject_387

  · simpa [signedStep] using binary_reject_390

theorem binary_reject_392 : ¬CarrySurvives (![2,-1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_391

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_393 : ¬CarrySurvives (![-2,2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_392

theorem binary_reject_394 : ¬CarrySurvives (![0,-2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_371

  · simpa [signedStep] using binary_reject_384

  · simpa [signedStep] using binary_reject_393

theorem binary_reject_395 : ¬CarrySurvives (![2,0,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_396 : ¬CarrySurvives (![2,0,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_397 : ¬CarrySurvives (![4,-2,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_398 : ¬CarrySurvives (![4,-2,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_399 : ¬CarrySurvives (![4,-2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_400 : ¬CarrySurvives (![-2,4,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_397

  · simpa [signedStep] using binary_reject_398

  · simpa [signedStep] using binary_reject_399

theorem binary_reject_401 : ¬CarrySurvives (![-1,-2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_400

  · simpa [signedStep] using binary_reject_363

  · simpa [signedStep] using binary_reject_365

theorem binary_reject_402 : ¬CarrySurvives (![4,-1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_403 : ¬CarrySurvives (![-2,4,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_402

  · simpa [signedStep] using binary_reject_125

  · simpa [signedStep] using binary_reject_126

theorem binary_reject_404 : ¬CarrySurvives (![4,-1,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_405 : ¬CarrySurvives (![4,-1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_406 : ¬CarrySurvives (![4,-1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_407 : ¬CarrySurvives (![-2,4,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_404

  · simpa [signedStep] using binary_reject_405

  · simpa [signedStep] using binary_reject_406

theorem binary_reject_408 : ¬CarrySurvives (![4,-1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_409 : ¬CarrySurvives (![-2,4,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_326

  · simpa [signedStep] using binary_reject_408

theorem binary_reject_410 : ¬CarrySurvives (![-1,-2,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_403

  · simpa [signedStep] using binary_reject_407

  · simpa [signedStep] using binary_reject_409

theorem binary_reject_411 : ¬CarrySurvives (![4,0,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_412 : ¬CarrySurvives (![-2,4,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_331

  · simpa [signedStep] using binary_reject_411

theorem binary_reject_413 : ¬CarrySurvives (![-1,-2,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_55

  · simpa [signedStep] using binary_reject_59

  · simpa [signedStep] using binary_reject_412

theorem binary_reject_414 : ¬CarrySurvives (![0,-1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_401

  · simpa [signedStep] using binary_reject_410

  · simpa [signedStep] using binary_reject_413

theorem binary_reject_415 : ¬CarrySurvives (![2,0,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_414

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_416 : ¬CarrySurvives (![-2,2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_395

  · simpa [signedStep] using binary_reject_396

  · simpa [signedStep] using binary_reject_415

theorem binary_reject_417 : ¬CarrySurvives (![2,0,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_418 : ¬CarrySurvives (![2,0,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_336

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_419 : ¬CarrySurvives (![-2,2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_417

  · simpa [signedStep] using binary_reject_418

theorem binary_reject_420 : ¬CarrySurvives (![-4,4,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_421 : ¬CarrySurvives (![1,-4,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_420

  · simpa [signedStep] using binary_reject_388

  · simpa [signedStep] using binary_reject_389

theorem binary_reject_422 : ¬CarrySurvives (![-4,4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_423 : ¬CarrySurvives (![1,-4,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_292

  · simpa [signedStep] using binary_reject_293

  · simpa [signedStep] using binary_reject_422

theorem binary_reject_424 : ¬CarrySurvives (![-4,4,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_425 : ¬CarrySurvives (![1,-4,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_296

  · simpa [signedStep] using binary_reject_297

  · simpa [signedStep] using binary_reject_424

theorem binary_reject_426 : ¬CarrySurvives (![0,1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_421

  · simpa [signedStep] using binary_reject_423

  · simpa [signedStep] using binary_reject_425

theorem binary_reject_427 : ¬CarrySurvives (![2,0,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_426

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_428 : ¬CarrySurvives (![-2,2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_427

theorem binary_reject_429 : ¬CarrySurvives (![0,-2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_416

  · simpa [signedStep] using binary_reject_419

  · simpa [signedStep] using binary_reject_428

theorem binary_reject_430 : ¬CarrySurvives (![2,1,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_431 : ¬CarrySurvives (![2,1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_432 : ¬CarrySurvives (![2,1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_67

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_433 : ¬CarrySurvives (![-2,2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_430

  · simpa [signedStep] using binary_reject_431

  · simpa [signedStep] using binary_reject_432

theorem binary_reject_434 : ¬CarrySurvives (![2,1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_435 : ¬CarrySurvives (![-3,4,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_56

  · simpa [signedStep] using binary_reject_57

theorem binary_reject_436 : ¬CarrySurvives (![-1,-3,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_435

  · simpa [signedStep] using binary_reject_332

  · simpa [signedStep] using binary_reject_333

theorem binary_reject_437 : ¬CarrySurvives (![-3,4,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_61

  · simpa [signedStep] using binary_reject_62

theorem binary_reject_438 : ¬CarrySurvives (![4,1,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_439 : ¬CarrySurvives (![-3,4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_438

theorem binary_reject_440 : ¬CarrySurvives (![-3,4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_441 : ¬CarrySurvives (![-1,-3,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_437

  · simpa [signedStep] using binary_reject_439

  · simpa [signedStep] using binary_reject_440

theorem binary_reject_442 : ¬CarrySurvives (![4,2,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_443 : ¬CarrySurvives (![-3,4,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_442

theorem binary_reject_444 : ¬CarrySurvives (![-3,4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_445 : ¬CarrySurvives (![-1,-3,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_443

  · simpa [signedStep] using binary_reject_444

theorem binary_reject_446 : ¬CarrySurvives (![1,-1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_436

  · simpa [signedStep] using binary_reject_441

  · simpa [signedStep] using binary_reject_445

theorem binary_reject_447 : ¬CarrySurvives (![2,1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_446

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_448 : ¬CarrySurvives (![-2,2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_434

  · simpa [signedStep] using binary_reject_447

theorem binary_reject_449 : ¬CarrySurvives (![-4,4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_450 : ¬CarrySurvives (![-4,4,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_451 : ¬CarrySurvives (![-4,4,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_452 : ¬CarrySurvives (![0,-4,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_449

  · simpa [signedStep] using binary_reject_450

  · simpa [signedStep] using binary_reject_451

theorem binary_reject_453 : ¬CarrySurvives (![1,0,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_298

  · simpa [signedStep] using binary_reject_302

  · simpa [signedStep] using binary_reject_452

theorem binary_reject_454 : ¬CarrySurvives (![2,1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_453

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_455 : ¬CarrySurvives (![-2,2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_454

theorem binary_reject_456 : ¬CarrySurvives (![0,-2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_433

  · simpa [signedStep] using binary_reject_448

  · simpa [signedStep] using binary_reject_455

theorem binary_reject_457 : ¬CarrySurvives (![0,0,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_394

  · simpa [signedStep] using binary_reject_429

  · simpa [signedStep] using binary_reject_456

theorem binary_reject_458 : ¬CarrySurvives (![3,-2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_459 : ¬CarrySurvives (![3,-2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_460 : ¬CarrySurvives (![3,-2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_461 : ¬CarrySurvives (![-2,3,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_458

  · simpa [signedStep] using binary_reject_459

  · simpa [signedStep] using binary_reject_460

theorem binary_reject_462 : ¬CarrySurvives (![3,-2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_463 : ¬CarrySurvives (![3,-2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_464 : ¬CarrySurvives (![-2,3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_462

  · simpa [signedStep] using binary_reject_463

theorem binary_reject_465 : ¬CarrySurvives (![3,-2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_466 : ¬CarrySurvives (![-2,3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_465

theorem binary_reject_467 : ¬CarrySurvives (![0,-2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_461

  · simpa [signedStep] using binary_reject_464

  · simpa [signedStep] using binary_reject_466

theorem binary_reject_468 : ¬CarrySurvives (![3,-1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_469 : ¬CarrySurvives (![3,-1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_470 : ¬CarrySurvives (![3,-1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_471 : ¬CarrySurvives (![-2,3,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_468

  · simpa [signedStep] using binary_reject_469

  · simpa [signedStep] using binary_reject_470

theorem binary_reject_472 : ¬CarrySurvives (![3,-1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_473 : ¬CarrySurvives (![-2,3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_305

  · simpa [signedStep] using binary_reject_472

theorem binary_reject_474 : ¬CarrySurvives (![3,-1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_475 : ¬CarrySurvives (![-2,3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_474

theorem binary_reject_476 : ¬CarrySurvives (![0,-2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_471

  · simpa [signedStep] using binary_reject_473

  · simpa [signedStep] using binary_reject_475

theorem binary_reject_477 : ¬CarrySurvives (![3,0,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_478 : ¬CarrySurvives (![3,0,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_479 : ¬CarrySurvives (![3,0,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_480 : ¬CarrySurvives (![-2,3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_477

  · simpa [signedStep] using binary_reject_478

  · simpa [signedStep] using binary_reject_479

theorem binary_reject_481 : ¬CarrySurvives (![3,0,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_482 : ¬CarrySurvives (![-2,3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_310

  · simpa [signedStep] using binary_reject_481

theorem binary_reject_483 : ¬CarrySurvives (![3,0,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_484 : ¬CarrySurvives (![-2,3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_483

theorem binary_reject_485 : ¬CarrySurvives (![0,-2,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_480

  · simpa [signedStep] using binary_reject_482

  · simpa [signedStep] using binary_reject_484

theorem binary_reject_486 : ¬CarrySurvives (![0,0,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_467

  · simpa [signedStep] using binary_reject_476

  · simpa [signedStep] using binary_reject_485

theorem binary_reject_487 : ¬CarrySurvives (![4,-1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_488 : ¬CarrySurvives (![-2,4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_487

theorem binary_reject_489 : ¬CarrySurvives (![0,-2,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_407

  · simpa [signedStep] using binary_reject_409

  · simpa [signedStep] using binary_reject_488

theorem binary_reject_490 : ¬CarrySurvives (![0,0,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_359

  · simpa [signedStep] using binary_reject_368

  · simpa [signedStep] using binary_reject_489

theorem binary_reject_491 : ¬CarrySurvives (![1,0,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_457

  · simpa [signedStep] using binary_reject_486

  · simpa [signedStep] using binary_reject_490

theorem binary_reject_492 : ¬CarrySurvives (![-2,1,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_304

  · simpa [signedStep] using binary_reject_337

  · simpa [signedStep] using binary_reject_491

theorem binary_reject_493 : ¬CarrySurvives (![-4,3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_494 : ¬CarrySurvives (![-4,3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_495 : ¬CarrySurvives (![-4,3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_496 : ¬CarrySurvives (![1,-4,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_493

  · simpa [signedStep] using binary_reject_494

  · simpa [signedStep] using binary_reject_495

theorem binary_reject_497 : ¬CarrySurvives (![0,1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_496

  · simpa [signedStep] using binary_reject_157

  · simpa [signedStep] using binary_reject_161

theorem binary_reject_498 : ¬CarrySurvives (![1,0,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_497

  · simpa [signedStep] using binary_reject_426

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_499 : ¬CarrySurvives (![-3,2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_500 : ¬CarrySurvives (![-3,2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_501 : ¬CarrySurvives (![-3,2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_502 : ¬CarrySurvives (![1,-3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_499

  · simpa [signedStep] using binary_reject_500

  · simpa [signedStep] using binary_reject_501

theorem binary_reject_503 : ¬CarrySurvives (![0,1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_502

  · simpa [signedStep] using binary_reject_171

  · simpa [signedStep] using binary_reject_175

theorem binary_reject_504 : ¬CarrySurvives (![-3,3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_505 : ¬CarrySurvives (![-3,3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_506 : ¬CarrySurvives (![-3,3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_507 : ¬CarrySurvives (![1,-3,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_504

  · simpa [signedStep] using binary_reject_505

  · simpa [signedStep] using binary_reject_506

theorem binary_reject_508 : ¬CarrySurvives (![-3,3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_509 : ¬CarrySurvives (![1,-3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_307

  · simpa [signedStep] using binary_reject_308

  · simpa [signedStep] using binary_reject_508

theorem binary_reject_510 : ¬CarrySurvives (![-3,3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_511 : ¬CarrySurvives (![1,-3,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_312

  · simpa [signedStep] using binary_reject_313

  · simpa [signedStep] using binary_reject_510

theorem binary_reject_512 : ¬CarrySurvives (![0,1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_507

  · simpa [signedStep] using binary_reject_509

  · simpa [signedStep] using binary_reject_511

theorem binary_reject_513 : ¬CarrySurvives (![-3,4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_514 : ¬CarrySurvives (![1,-3,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_328

  · simpa [signedStep] using binary_reject_329

  · simpa [signedStep] using binary_reject_513

theorem binary_reject_515 : ¬CarrySurvives (![0,1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_379

  · simpa [signedStep] using binary_reject_381

  · simpa [signedStep] using binary_reject_514

theorem binary_reject_516 : ¬CarrySurvives (![1,0,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_503

  · simpa [signedStep] using binary_reject_512

  · simpa [signedStep] using binary_reject_515

theorem binary_reject_517 : ¬CarrySurvives (![-2,1,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_498

  · simpa [signedStep] using binary_reject_516

theorem binary_reject_518 : ¬CarrySurvives (![-4,2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_519 : ¬CarrySurvives (![2,-4,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_518

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_520 : ¬CarrySurvives (![0,2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_519

  · simpa [signedStep] using binary_reject_197

  · simpa [signedStep] using binary_reject_199

theorem binary_reject_521 : ¬CarrySurvives (![-4,3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_522 : ¬CarrySurvives (![2,-4,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_521

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_523 : ¬CarrySurvives (![2,-4,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_494

  · simpa [signedStep] using binary_reject_495

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_524 : ¬CarrySurvives (![-4,3,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_525 : ¬CarrySurvives (![2,-4,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_155

  · simpa [signedStep] using binary_reject_156

  · simpa [signedStep] using binary_reject_524

theorem binary_reject_526 : ¬CarrySurvives (![0,2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_522

  · simpa [signedStep] using binary_reject_523

  · simpa [signedStep] using binary_reject_525

theorem binary_reject_527 : ¬CarrySurvives (![-4,4,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_528 : ¬CarrySurvives (![2,-4,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_293

  · simpa [signedStep] using binary_reject_422

  · simpa [signedStep] using binary_reject_527

theorem binary_reject_529 : ¬CarrySurvives (![0,2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_387

  · simpa [signedStep] using binary_reject_390

  · simpa [signedStep] using binary_reject_528

theorem binary_reject_530 : ¬CarrySurvives (![1,0,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_520

  · simpa [signedStep] using binary_reject_526

  · simpa [signedStep] using binary_reject_529

theorem binary_reject_531 : ¬CarrySurvives (![-2,1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_530

theorem binary_reject_532 : ¬CarrySurvives (![0,-2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_492

  · simpa [signedStep] using binary_reject_517

  · simpa [signedStep] using binary_reject_531

theorem binary_reject_533 : ¬CarrySurvives (![-4,4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_534 : ¬CarrySurvives (![-1,-4,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_533

  · simpa [signedStep] using binary_reject_299

  · simpa [signedStep] using binary_reject_300

theorem binary_reject_535 : ¬CarrySurvives (![-4,4,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_536 : ¬CarrySurvives (![-1,-4,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_535

  · simpa [signedStep] using binary_reject_449

  · simpa [signedStep] using binary_reject_450

theorem binary_reject_537 : ¬CarrySurvives (![-4,4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_538 : ¬CarrySurvives (![-4,4,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_539 : ¬CarrySurvives (![-1,-4,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_537

  · simpa [signedStep] using binary_reject_538

theorem binary_reject_540 : ¬CarrySurvives (![1,-1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_534

  · simpa [signedStep] using binary_reject_536

  · simpa [signedStep] using binary_reject_539

theorem binary_reject_541 : ¬CarrySurvives (![1,1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_540

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_542 : ¬CarrySurvives (![-3,3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_40

  · simpa [signedStep] using binary_reject_41

theorem binary_reject_543 : ¬CarrySurvives (![-1,-3,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_542

  · simpa [signedStep] using binary_reject_316

  · simpa [signedStep] using binary_reject_317

theorem binary_reject_544 : ¬CarrySurvives (![-3,3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_45

  · simpa [signedStep] using binary_reject_46

theorem binary_reject_545 : ¬CarrySurvives (![3,2,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_546 : ¬CarrySurvives (![-3,3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_545

theorem binary_reject_547 : ¬CarrySurvives (![-3,3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_548 : ¬CarrySurvives (![-1,-3,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_544

  · simpa [signedStep] using binary_reject_546

  · simpa [signedStep] using binary_reject_547

theorem binary_reject_549 : ¬CarrySurvives (![3,3,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_550 : ¬CarrySurvives (![-3,3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_549

theorem binary_reject_551 : ¬CarrySurvives (![-3,3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_552 : ¬CarrySurvives (![-1,-3,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_550

  · simpa [signedStep] using binary_reject_551

theorem binary_reject_553 : ¬CarrySurvives (![1,-1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_543

  · simpa [signedStep] using binary_reject_548

  · simpa [signedStep] using binary_reject_552

theorem binary_reject_554 : ¬CarrySurvives (![1,1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_553

  · simpa [signedStep] using binary_reject_446

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_555 : ¬CarrySurvives (![2,1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_556 : ¬CarrySurvives (![-2,2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_555

  · simpa [signedStep] using binary_reject_85

  · simpa [signedStep] using binary_reject_86

theorem binary_reject_557 : ¬CarrySurvives (![-1,-2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_556

  · simpa [signedStep] using binary_reject_433

  · simpa [signedStep] using binary_reject_448

theorem binary_reject_558 : ¬CarrySurvives (![2,2,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_559 : ¬CarrySurvives (![-2,2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_558

  · simpa [signedStep] using binary_reject_90

  · simpa [signedStep] using binary_reject_95

theorem binary_reject_560 : ¬CarrySurvives (![2,2,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_561 : ¬CarrySurvives (![2,2,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_562 : ¬CarrySurvives (![-3,-2,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_563 : ¬CarrySurvives (![-3,-2,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_564 : ¬CarrySurvives (![-3,-2,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_565 : ¬CarrySurvives (![2,-3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_562

  · simpa [signedStep] using binary_reject_563

  · simpa [signedStep] using binary_reject_564

theorem binary_reject_566 : ¬CarrySurvives (![2,2,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_565

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_567 : ¬CarrySurvives (![-2,2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_560

  · simpa [signedStep] using binary_reject_561

  · simpa [signedStep] using binary_reject_566

theorem binary_reject_568 : ¬CarrySurvives (![-2,-3,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_443

theorem binary_reject_569 : ¬CarrySurvives (![-2,-3,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_570 : ¬CarrySurvives (![-2,-3,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_571 : ¬CarrySurvives (![2,-2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_568

  · simpa [signedStep] using binary_reject_569

  · simpa [signedStep] using binary_reject_570

theorem binary_reject_572 : ¬CarrySurvives (![2,2,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_571

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_573 : ¬CarrySurvives (![-2,2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_250

  · simpa [signedStep] using binary_reject_572

theorem binary_reject_574 : ¬CarrySurvives (![-1,-2,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_559

  · simpa [signedStep] using binary_reject_567

  · simpa [signedStep] using binary_reject_573

theorem binary_reject_575 : ¬CarrySurvives (![2,3,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_576 : ¬CarrySurvives (![2,3,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_577 : ¬CarrySurvives (![-4,-2,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_578 : ¬CarrySurvives (![3,-4,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_577

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_579 : ¬CarrySurvives (![2,3,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_578

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_580 : ¬CarrySurvives (![-2,2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_575

  · simpa [signedStep] using binary_reject_576

  · simpa [signedStep] using binary_reject_579

theorem binary_reject_581 : ¬CarrySurvives (![-3,-3,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_582 : ¬CarrySurvives (![3,-3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_581

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_583 : ¬CarrySurvives (![2,3,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_582

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_584 : ¬CarrySurvives (![-2,2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_253

  · simpa [signedStep] using binary_reject_583

theorem binary_reject_585 : ¬CarrySurvives (![-1,-2,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_580

  · simpa [signedStep] using binary_reject_584

theorem binary_reject_586 : ¬CarrySurvives (![1,-1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_557

  · simpa [signedStep] using binary_reject_574

  · simpa [signedStep] using binary_reject_585

theorem binary_reject_587 : ¬CarrySurvives (![3,0,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_588 : ¬CarrySurvives (![-2,3,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_587

  · simpa [signedStep] using binary_reject_111

  · simpa [signedStep] using binary_reject_112

theorem binary_reject_589 : ¬CarrySurvives (![-1,-2,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_588

  · simpa [signedStep] using binary_reject_480

  · simpa [signedStep] using binary_reject_482

theorem binary_reject_590 : ¬CarrySurvives (![3,1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_591 : ¬CarrySurvives (![-2,3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_315

  · simpa [signedStep] using binary_reject_590

theorem binary_reject_592 : ¬CarrySurvives (![-1,-2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_39

  · simpa [signedStep] using binary_reject_43

  · simpa [signedStep] using binary_reject_591

theorem binary_reject_593 : ¬CarrySurvives (![3,2,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_594 : ¬CarrySurvives (![-2,3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_545

  · simpa [signedStep] using binary_reject_593

theorem binary_reject_595 : ¬CarrySurvives (![-1,-2,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_48

  · simpa [signedStep] using binary_reject_594

theorem binary_reject_596 : ¬CarrySurvives (![1,-1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_589

  · simpa [signedStep] using binary_reject_592

  · simpa [signedStep] using binary_reject_595

theorem binary_reject_597 : ¬CarrySurvives (![4,1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_598 : ¬CarrySurvives (![-2,4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_438

  · simpa [signedStep] using binary_reject_597

theorem binary_reject_599 : ¬CarrySurvives (![-1,-2,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_64

  · simpa [signedStep] using binary_reject_598

theorem binary_reject_600 : ¬CarrySurvives (![1,-1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_410

  · simpa [signedStep] using binary_reject_413

  · simpa [signedStep] using binary_reject_599

theorem binary_reject_601 : ¬CarrySurvives (![1,1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_586

  · simpa [signedStep] using binary_reject_596

  · simpa [signedStep] using binary_reject_600

theorem binary_reject_602 : ¬CarrySurvives (![-2,1,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_541

  · simpa [signedStep] using binary_reject_554

  · simpa [signedStep] using binary_reject_601

theorem binary_reject_603 : ¬CarrySurvives (![-4,3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_604 : ¬CarrySurvives (![0,-4,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_603

  · simpa [signedStep] using binary_reject_158

  · simpa [signedStep] using binary_reject_159

theorem binary_reject_605 : ¬CarrySurvives (![1,0,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_604

  · simpa [signedStep] using binary_reject_218

  · simpa [signedStep] using binary_reject_222

theorem binary_reject_606 : ¬CarrySurvives (![1,1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_605

  · simpa [signedStep] using binary_reject_453

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_607 : ¬CarrySurvives (![-3,2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_434

theorem binary_reject_608 : ¬CarrySurvives (![0,-3,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_607

  · simpa [signedStep] using binary_reject_172

  · simpa [signedStep] using binary_reject_173

theorem binary_reject_609 : ¬CarrySurvives (![1,0,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_608

  · simpa [signedStep] using binary_reject_252

  · simpa [signedStep] using binary_reject_257

theorem binary_reject_610 : ¬CarrySurvives (![-3,3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_611 : ¬CarrySurvives (![0,-3,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_546

  · simpa [signedStep] using binary_reject_547

  · simpa [signedStep] using binary_reject_610

theorem binary_reject_612 : ¬CarrySurvives (![1,0,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_314

  · simpa [signedStep] using binary_reject_319

  · simpa [signedStep] using binary_reject_611

theorem binary_reject_613 : ¬CarrySurvives (![-3,4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_614 : ¬CarrySurvives (![0,-3,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_439

  · simpa [signedStep] using binary_reject_440

  · simpa [signedStep] using binary_reject_613

theorem binary_reject_615 : ¬CarrySurvives (![1,0,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_330

  · simpa [signedStep] using binary_reject_335

  · simpa [signedStep] using binary_reject_614

theorem binary_reject_616 : ¬CarrySurvives (![1,1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_609

  · simpa [signedStep] using binary_reject_612

  · simpa [signedStep] using binary_reject_615

theorem binary_reject_617 : ¬CarrySurvives (![-2,1,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_606

  · simpa [signedStep] using binary_reject_616

theorem binary_reject_618 : ¬CarrySurvives (![-4,4,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_619 : ¬CarrySurvives (![1,-4,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_300

  · simpa [signedStep] using binary_reject_301

  · simpa [signedStep] using binary_reject_618

theorem binary_reject_620 : ¬CarrySurvives (![1,1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_423

  · simpa [signedStep] using binary_reject_425

  · simpa [signedStep] using binary_reject_619

theorem binary_reject_621 : ¬CarrySurvives (![1,1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_153

  · simpa [signedStep] using binary_reject_166

  · simpa [signedStep] using binary_reject_620

theorem binary_reject_622 : ¬CarrySurvives (![-2,1,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_621

theorem binary_reject_623 : ¬CarrySurvives (![0,-2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_602

  · simpa [signedStep] using binary_reject_617

  · simpa [signedStep] using binary_reject_622

theorem binary_reject_624 : ¬CarrySurvives (![-2,-4,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_537

theorem binary_reject_625 : ¬CarrySurvives (![2,-2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_624

  · simpa [signedStep] using binary_reject_237

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_626 : ¬CarrySurvives (![1,2,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_625

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_627 : ¬CarrySurvives (![-2,-3,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_550

theorem binary_reject_628 : ¬CarrySurvives (![-2,-3,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_629 : ¬CarrySurvives (![2,-2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_627

  · simpa [signedStep] using binary_reject_628

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_630 : ¬CarrySurvives (![1,2,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_629

  · simpa [signedStep] using binary_reject_571

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_631 : ¬CarrySurvives (![-2,-2,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_580

theorem binary_reject_632 : ¬CarrySurvives (![-2,-2,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_633 : ¬CarrySurvives (![2,-2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_631

  · simpa [signedStep] using binary_reject_632

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_634 : ¬CarrySurvives (![-2,-2,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_635 : ¬CarrySurvives (![2,-2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_49

  · simpa [signedStep] using binary_reject_50

  · simpa [signedStep] using binary_reject_634

theorem binary_reject_636 : ¬CarrySurvives (![-2,-2,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_637 : ¬CarrySurvives (![2,-2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_65

  · simpa [signedStep] using binary_reject_66

  · simpa [signedStep] using binary_reject_636

theorem binary_reject_638 : ¬CarrySurvives (![1,2,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_633

  · simpa [signedStep] using binary_reject_635

  · simpa [signedStep] using binary_reject_637

theorem binary_reject_639 : ¬CarrySurvives (![-2,1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_626

  · simpa [signedStep] using binary_reject_630

  · simpa [signedStep] using binary_reject_638

theorem binary_reject_640 : ¬CarrySurvives (![-4,3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_641 : ¬CarrySurvives (![-1,-4,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_640

  · simpa [signedStep] using binary_reject_219

  · simpa [signedStep] using binary_reject_220

theorem binary_reject_642 : ¬CarrySurvives (![2,-1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_641

  · simpa [signedStep] using binary_reject_275

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_643 : ¬CarrySurvives (![-4,4,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_644 : ¬CarrySurvives (![-1,-4,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_643

theorem binary_reject_645 : ¬CarrySurvives (![2,-1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_536

  · simpa [signedStep] using binary_reject_539

  · simpa [signedStep] using binary_reject_644

theorem binary_reject_646 : ¬CarrySurvives (![1,2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_642

  · simpa [signedStep] using binary_reject_645

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_647 : ¬CarrySurvives (![-3,2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_575

  · simpa [signedStep] using binary_reject_576

theorem binary_reject_648 : ¬CarrySurvives (![-1,-3,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_647

  · simpa [signedStep] using binary_reject_254

  · simpa [signedStep] using binary_reject_255

theorem binary_reject_649 : ¬CarrySurvives (![2,-1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_648

  · simpa [signedStep] using binary_reject_280

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_650 : ¬CarrySurvives (![-3,3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_651 : ¬CarrySurvives (![-1,-3,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_650

theorem binary_reject_652 : ¬CarrySurvives (![2,-1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_548

  · simpa [signedStep] using binary_reject_552

  · simpa [signedStep] using binary_reject_651

theorem binary_reject_653 : ¬CarrySurvives (![-3,4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_654 : ¬CarrySurvives (![-1,-3,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_653

theorem binary_reject_655 : ¬CarrySurvives (![2,-1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_441

  · simpa [signedStep] using binary_reject_445

  · simpa [signedStep] using binary_reject_654

theorem binary_reject_656 : ¬CarrySurvives (![1,2,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_649

  · simpa [signedStep] using binary_reject_652

  · simpa [signedStep] using binary_reject_655

theorem binary_reject_657 : ¬CarrySurvives (![-2,1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_646

  · simpa [signedStep] using binary_reject_656

theorem binary_reject_658 : ¬CarrySurvives (![-4,4,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_659 : ¬CarrySurvives (![0,-4,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_537

  · simpa [signedStep] using binary_reject_538

  · simpa [signedStep] using binary_reject_658

theorem binary_reject_660 : ¬CarrySurvives (![2,0,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_302

  · simpa [signedStep] using binary_reject_452

  · simpa [signedStep] using binary_reject_659

theorem binary_reject_661 : ¬CarrySurvives (![1,2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_216

  · simpa [signedStep] using binary_reject_227

  · simpa [signedStep] using binary_reject_660

theorem binary_reject_662 : ¬CarrySurvives (![-2,1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_661

theorem binary_reject_663 : ¬CarrySurvives (![0,-2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_639

  · simpa [signedStep] using binary_reject_657

  · simpa [signedStep] using binary_reject_662

theorem binary_reject_664 : ¬CarrySurvives (![0,0,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_532

  · simpa [signedStep] using binary_reject_623

  · simpa [signedStep] using binary_reject_663

theorem binary_reject_665 : ¬CarrySurvives (![0,0,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_664

  · simpa [signedStep] using binary_reject_457

  · simpa [signedStep] using binary_reject_486

theorem binary_reject_666 : ¬CarrySurvives (![-3,1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_667 : ¬CarrySurvives (![-3,1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_668 : ¬CarrySurvives (![-3,1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_669 : ¬CarrySurvives (![1,-3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_666

  · simpa [signedStep] using binary_reject_667

  · simpa [signedStep] using binary_reject_668

theorem binary_reject_670 : ¬CarrySurvives (![0,1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_669

  · simpa [signedStep] using binary_reject_25

  · simpa [signedStep] using binary_reject_29

theorem binary_reject_671 : ¬CarrySurvives (![0,0,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_670

  · simpa [signedStep] using binary_reject_503

  · simpa [signedStep] using binary_reject_512

theorem binary_reject_672 : ¬CarrySurvives (![-4,1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_673 : ¬CarrySurvives (![2,-4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_672

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_674 : ¬CarrySurvives (![0,2,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_673

  · simpa [signedStep] using binary_reject_189

  · simpa [signedStep] using binary_reject_191

theorem binary_reject_675 : ¬CarrySurvives (![0,0,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_674

  · simpa [signedStep] using binary_reject_520

  · simpa [signedStep] using binary_reject_526

theorem binary_reject_676 : ¬CarrySurvives (![-3,0,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_677 : ¬CarrySurvives (![2,-3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_676

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_678 : ¬CarrySurvives (![-3,0,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_679 : ¬CarrySurvives (![-3,0,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_680 : ¬CarrySurvives (![2,-3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_678

  · simpa [signedStep] using binary_reject_679

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_681 : ¬CarrySurvives (![-3,0,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_682 : ¬CarrySurvives (![2,-3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_10

  · simpa [signedStep] using binary_reject_11

  · simpa [signedStep] using binary_reject_681

theorem binary_reject_683 : ¬CarrySurvives (![0,2,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_677

  · simpa [signedStep] using binary_reject_680

  · simpa [signedStep] using binary_reject_682

theorem binary_reject_684 : ¬CarrySurvives (![-3,1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_685 : ¬CarrySurvives (![2,-3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_684

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_686 : ¬CarrySurvives (![2,-3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_667

  · simpa [signedStep] using binary_reject_668

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_687 : ¬CarrySurvives (![-3,1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_688 : ¬CarrySurvives (![2,-3,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_23

  · simpa [signedStep] using binary_reject_24

  · simpa [signedStep] using binary_reject_687

theorem binary_reject_689 : ¬CarrySurvives (![0,2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_685

  · simpa [signedStep] using binary_reject_686

  · simpa [signedStep] using binary_reject_688

theorem binary_reject_690 : ¬CarrySurvives (![-3,2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_691 : ¬CarrySurvives (![2,-3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_690

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_692 : ¬CarrySurvives (![2,-3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_500

  · simpa [signedStep] using binary_reject_501

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_693 : ¬CarrySurvives (![-3,2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_694 : ¬CarrySurvives (![2,-3,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_169

  · simpa [signedStep] using binary_reject_170

  · simpa [signedStep] using binary_reject_693

theorem binary_reject_695 : ¬CarrySurvives (![0,2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_691

  · simpa [signedStep] using binary_reject_692

  · simpa [signedStep] using binary_reject_694

theorem binary_reject_696 : ¬CarrySurvives (![0,0,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_683

  · simpa [signedStep] using binary_reject_689

  · simpa [signedStep] using binary_reject_695

theorem binary_reject_697 : ¬CarrySurvives (![-2,0,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_675

  · simpa [signedStep] using binary_reject_696

theorem binary_reject_698 : ¬CarrySurvives (![3,-4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_699 : ¬CarrySurvives (![3,-4,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_700 : ¬CarrySurvives (![3,-4,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_184

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_701 : ¬CarrySurvives (![0,3,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_698

  · simpa [signedStep] using binary_reject_699

  · simpa [signedStep] using binary_reject_700

theorem binary_reject_702 : ¬CarrySurvives (![3,-4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_703 : ¬CarrySurvives (![3,-4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_704 : ¬CarrySurvives (![3,-4,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_188

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_705 : ¬CarrySurvives (![0,3,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_702

  · simpa [signedStep] using binary_reject_703

  · simpa [signedStep] using binary_reject_704

theorem binary_reject_706 : ¬CarrySurvives (![3,-4,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_707 : ¬CarrySurvives (![3,-4,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_708 : ¬CarrySurvives (![3,-4,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_196

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_709 : ¬CarrySurvives (![0,3,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_706

  · simpa [signedStep] using binary_reject_707

  · simpa [signedStep] using binary_reject_708

theorem binary_reject_710 : ¬CarrySurvives (![0,0,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_701

  · simpa [signedStep] using binary_reject_705

  · simpa [signedStep] using binary_reject_709

theorem binary_reject_711 : ¬CarrySurvives (![-2,0,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_710

theorem binary_reject_712 : ¬CarrySurvives (![-2,0,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_713 : ¬CarrySurvives (![1,-2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_697

  · simpa [signedStep] using binary_reject_711

  · simpa [signedStep] using binary_reject_712

theorem binary_reject_714 : ¬CarrySurvives (![0,1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_713

  · simpa [signedStep] using binary_reject_206

  · simpa [signedStep] using binary_reject_272

theorem binary_reject_715 : ¬CarrySurvives (![2,-4,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_716 : ¬CarrySurvives (![-1,2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_715

  · simpa [signedStep] using binary_reject_522

  · simpa [signedStep] using binary_reject_523

theorem binary_reject_717 : ¬CarrySurvives (![1,-1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_716

  · simpa [signedStep] using binary_reject_391

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_718 : ¬CarrySurvives (![2,-3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_719 : ¬CarrySurvives (![-1,2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_718

  · simpa [signedStep] using binary_reject_691

  · simpa [signedStep] using binary_reject_692

theorem binary_reject_720 : ¬CarrySurvives (![2,-3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_721 : ¬CarrySurvives (![-3,3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_722 : ¬CarrySurvives (![2,-3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_721

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_723 : ¬CarrySurvives (![2,-3,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_505

  · simpa [signedStep] using binary_reject_506

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_724 : ¬CarrySurvives (![-1,2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_720

  · simpa [signedStep] using binary_reject_722

  · simpa [signedStep] using binary_reject_723

theorem binary_reject_725 : ¬CarrySurvives (![2,-3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_374

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_726 : ¬CarrySurvives (![2,-3,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_377

  · simpa [signedStep] using binary_reject_378

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_727 : ¬CarrySurvives (![-1,2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_725

  · simpa [signedStep] using binary_reject_726

theorem binary_reject_728 : ¬CarrySurvives (![1,-1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_719

  · simpa [signedStep] using binary_reject_724

  · simpa [signedStep] using binary_reject_727

theorem binary_reject_729 : ¬CarrySurvives (![-2,1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_717

  · simpa [signedStep] using binary_reject_728

theorem binary_reject_730 : ¬CarrySurvives (![3,-4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_731 : ¬CarrySurvives (![-1,3,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_730

  · simpa [signedStep] using binary_reject_706

  · simpa [signedStep] using binary_reject_707

theorem binary_reject_732 : ¬CarrySurvives (![3,-4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_733 : ¬CarrySurvives (![3,-4,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_734 : ¬CarrySurvives (![3,-4,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_735 : ¬CarrySurvives (![-1,3,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_732

  · simpa [signedStep] using binary_reject_733

  · simpa [signedStep] using binary_reject_734

theorem binary_reject_736 : ¬CarrySurvives (![3,-4,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_737 : ¬CarrySurvives (![3,-4,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_738 : ¬CarrySurvives (![-1,3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_736

  · simpa [signedStep] using binary_reject_737

theorem binary_reject_739 : ¬CarrySurvives (![1,-1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_731

  · simpa [signedStep] using binary_reject_735

  · simpa [signedStep] using binary_reject_738

theorem binary_reject_740 : ¬CarrySurvives (![-2,1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_739

theorem binary_reject_741 : ¬CarrySurvives (![-2,1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_742 : ¬CarrySurvives (![1,-2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_729

  · simpa [signedStep] using binary_reject_740

  · simpa [signedStep] using binary_reject_741

theorem binary_reject_743 : ¬CarrySurvives (![-2,1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_744 : ¬CarrySurvives (![1,-2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_517

  · simpa [signedStep] using binary_reject_531

  · simpa [signedStep] using binary_reject_743

theorem binary_reject_745 : ¬CarrySurvives (![-2,1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_746 : ¬CarrySurvives (![1,-2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_617

  · simpa [signedStep] using binary_reject_622

  · simpa [signedStep] using binary_reject_745

theorem binary_reject_747 : ¬CarrySurvives (![0,1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_742

  · simpa [signedStep] using binary_reject_744

  · simpa [signedStep] using binary_reject_746

theorem binary_reject_748 : ¬CarrySurvives (![2,-2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_749 : ¬CarrySurvives (![-2,2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_725

theorem binary_reject_750 : ¬CarrySurvives (![2,-2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_749

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_751 : ¬CarrySurvives (![-2,2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_748

  · simpa [signedStep] using binary_reject_750

theorem binary_reject_752 : ¬CarrySurvives (![-2,3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_736

theorem binary_reject_753 : ¬CarrySurvives (![2,-2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_752

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_754 : ¬CarrySurvives (![-2,2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_753

theorem binary_reject_755 : ¬CarrySurvives (![-2,2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_756 : ¬CarrySurvives (![1,-2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_751

  · simpa [signedStep] using binary_reject_754

  · simpa [signedStep] using binary_reject_755

theorem binary_reject_757 : ¬CarrySurvives (![-2,2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_758 : ¬CarrySurvives (![1,-2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_384

  · simpa [signedStep] using binary_reject_393

  · simpa [signedStep] using binary_reject_757

theorem binary_reject_759 : ¬CarrySurvives (![-2,2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_760 : ¬CarrySurvives (![1,-2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_419

  · simpa [signedStep] using binary_reject_428

  · simpa [signedStep] using binary_reject_759

theorem binary_reject_761 : ¬CarrySurvives (![0,1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_756

  · simpa [signedStep] using binary_reject_758

  · simpa [signedStep] using binary_reject_760

theorem binary_reject_762 : ¬CarrySurvives (![0,0,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_714

  · simpa [signedStep] using binary_reject_747

  · simpa [signedStep] using binary_reject_761

theorem binary_reject_763 : ¬CarrySurvives (![-3,-3,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_764 : ¬CarrySurvives (![2,-3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_763

  · simpa [signedStep] using binary_reject_581

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_765 : ¬CarrySurvives (![1,2,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_764

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_766 : ¬CarrySurvives (![-3,-2,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_767 : ¬CarrySurvives (![-3,-2,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_768 : ¬CarrySurvives (![2,-3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_766

  · simpa [signedStep] using binary_reject_767

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_769 : ¬CarrySurvives (![1,2,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_768

  · simpa [signedStep] using binary_reject_565

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_770 : ¬CarrySurvives (![-3,-1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_771 : ¬CarrySurvives (![-3,-1,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_772 : ¬CarrySurvives (![2,-3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_770

  · simpa [signedStep] using binary_reject_771

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_773 : ¬CarrySurvives (![-3,-1,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_774 : ¬CarrySurvives (![2,-3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1

  · simpa [signedStep] using binary_reject_2

  · simpa [signedStep] using binary_reject_773

theorem binary_reject_775 : ¬CarrySurvives (![-3,-1,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_776 : ¬CarrySurvives (![2,-3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_5

  · simpa [signedStep] using binary_reject_6

  · simpa [signedStep] using binary_reject_775

theorem binary_reject_777 : ¬CarrySurvives (![1,2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_772

  · simpa [signedStep] using binary_reject_774

  · simpa [signedStep] using binary_reject_776

theorem binary_reject_778 : ¬CarrySurvives (![-2,1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_765

  · simpa [signedStep] using binary_reject_769

  · simpa [signedStep] using binary_reject_777

theorem binary_reject_779 : ¬CarrySurvives (![-1,-2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_778

  · simpa [signedStep] using binary_reject_639

  · simpa [signedStep] using binary_reject_657

theorem binary_reject_780 : ¬CarrySurvives (![3,-4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_781 : ¬CarrySurvives (![1,3,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_780

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_782 : ¬CarrySurvives (![3,-4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_783 : ¬CarrySurvives (![1,3,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_782

  · simpa [signedStep] using binary_reject_578

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_784 : ¬CarrySurvives (![3,-4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_785 : ¬CarrySurvives (![-4,-1,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_786 : ¬CarrySurvives (![3,-4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_785

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_787 : ¬CarrySurvives (![3,-4,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_92

  · simpa [signedStep] using binary_reject_93

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_788 : ¬CarrySurvives (![1,3,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_784

  · simpa [signedStep] using binary_reject_786

  · simpa [signedStep] using binary_reject_787

theorem binary_reject_789 : ¬CarrySurvives (![-2,1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_781

  · simpa [signedStep] using binary_reject_783

  · simpa [signedStep] using binary_reject_788

theorem binary_reject_790 : ¬CarrySurvives (![3,-3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_791 : ¬CarrySurvives (![1,3,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_790

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_792 : ¬CarrySurvives (![3,-3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_793 : ¬CarrySurvives (![1,3,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_792

  · simpa [signedStep] using binary_reject_582

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_794 : ¬CarrySurvives (![3,-3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_795 : ¬CarrySurvives (![3,-3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_767

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_796 : ¬CarrySurvives (![3,-3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_563

  · simpa [signedStep] using binary_reject_564

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_797 : ¬CarrySurvives (![1,3,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_794

  · simpa [signedStep] using binary_reject_795

  · simpa [signedStep] using binary_reject_796

theorem binary_reject_798 : ¬CarrySurvives (![-2,1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_791

  · simpa [signedStep] using binary_reject_793

  · simpa [signedStep] using binary_reject_797

theorem binary_reject_799 : ¬CarrySurvives (![3,-2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_800 : ¬CarrySurvives (![3,-2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_628

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_801 : ¬CarrySurvives (![3,-2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_569

  · simpa [signedStep] using binary_reject_570

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_802 : ¬CarrySurvives (![1,3,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_799

  · simpa [signedStep] using binary_reject_800

  · simpa [signedStep] using binary_reject_801

theorem binary_reject_803 : ¬CarrySurvives (![-2,1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_239

  · simpa [signedStep] using binary_reject_802

theorem binary_reject_804 : ¬CarrySurvives (![-1,-2,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_789

  · simpa [signedStep] using binary_reject_798

  · simpa [signedStep] using binary_reject_803

theorem binary_reject_805 : ¬CarrySurvives (![4,-4,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_806 : ¬CarrySurvives (![1,4,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_805

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_807 : ¬CarrySurvives (![4,-4,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_808 : ¬CarrySurvives (![4,-4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_809 : ¬CarrySurvives (![1,4,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_807

  · simpa [signedStep] using binary_reject_808

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_810 : ¬CarrySurvives (![4,-4,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_811 : ¬CarrySurvives (![4,-4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_812 : ¬CarrySurvives (![4,-4,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_813 : ¬CarrySurvives (![1,4,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_810

  · simpa [signedStep] using binary_reject_811

  · simpa [signedStep] using binary_reject_812

theorem binary_reject_814 : ¬CarrySurvives (![-2,1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_806

  · simpa [signedStep] using binary_reject_809

  · simpa [signedStep] using binary_reject_813

theorem binary_reject_815 : ¬CarrySurvives (![4,-3,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_816 : ¬CarrySurvives (![4,-3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_817 : ¬CarrySurvives (![4,-3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_818 : ¬CarrySurvives (![1,4,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_815

  · simpa [signedStep] using binary_reject_816

  · simpa [signedStep] using binary_reject_817

theorem binary_reject_819 : ¬CarrySurvives (![-2,1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_244

  · simpa [signedStep] using binary_reject_818

theorem binary_reject_820 : ¬CarrySurvives (![-1,-2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_814

  · simpa [signedStep] using binary_reject_819

theorem binary_reject_821 : ¬CarrySurvives (![1,-1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_779

  · simpa [signedStep] using binary_reject_804

  · simpa [signedStep] using binary_reject_820

theorem binary_reject_822 : ¬CarrySurvives (![0,1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_821

  · simpa [signedStep] using binary_reject_586

  · simpa [signedStep] using binary_reject_596

theorem binary_reject_823 : ¬CarrySurvives (![-3,1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_646

theorem binary_reject_824 : ¬CarrySurvives (![0,-3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_823

  · simpa [signedStep] using binary_reject_26

  · simpa [signedStep] using binary_reject_27

theorem binary_reject_825 : ¬CarrySurvives (![1,0,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_824

  · simpa [signedStep] using binary_reject_241

  · simpa [signedStep] using binary_reject_248

theorem binary_reject_826 : ¬CarrySurvives (![0,1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_825

  · simpa [signedStep] using binary_reject_609

  · simpa [signedStep] using binary_reject_612

theorem binary_reject_827 : ¬CarrySurvives (![-4,2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_828 : ¬CarrySurvives (![-1,-4,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_827

  · simpa [signedStep] using binary_reject_212

  · simpa [signedStep] using binary_reject_213

theorem binary_reject_829 : ¬CarrySurvives (![2,-1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_828

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_830 : ¬CarrySurvives (![0,2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_829

  · simpa [signedStep] using binary_reject_642

  · simpa [signedStep] using binary_reject_645

theorem binary_reject_831 : ¬CarrySurvives (![-3,1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_806

  · simpa [signedStep] using binary_reject_809

theorem binary_reject_832 : ¬CarrySurvives (![-1,-3,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_831

  · simpa [signedStep] using binary_reject_245

  · simpa [signedStep] using binary_reject_246

theorem binary_reject_833 : ¬CarrySurvives (![2,-1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_832

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_834 : ¬CarrySurvives (![0,2,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_833

  · simpa [signedStep] using binary_reject_649

  · simpa [signedStep] using binary_reject_652

theorem binary_reject_835 : ¬CarrySurvives (![4,-4,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_836 : ¬CarrySurvives (![0,4,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_835

  · simpa [signedStep] using binary_reject_807

  · simpa [signedStep] using binary_reject_808

theorem binary_reject_837 : ¬CarrySurvives (![4,-4,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_838 : ¬CarrySurvives (![0,4,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_837

  · simpa [signedStep] using binary_reject_810

  · simpa [signedStep] using binary_reject_811

theorem binary_reject_839 : ¬CarrySurvives (![4,-4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_840 : ¬CarrySurvives (![4,-4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_841 : ¬CarrySurvives (![4,-4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_842 : ¬CarrySurvives (![0,4,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_839

  · simpa [signedStep] using binary_reject_840

  · simpa [signedStep] using binary_reject_841

theorem binary_reject_843 : ¬CarrySurvives (![-2,0,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_836

  · simpa [signedStep] using binary_reject_838

  · simpa [signedStep] using binary_reject_842

theorem binary_reject_844 : ¬CarrySurvives (![4,-3,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_845 : ¬CarrySurvives (![0,4,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_844

  · simpa [signedStep] using binary_reject_242

  · simpa [signedStep] using binary_reject_243

theorem binary_reject_846 : ¬CarrySurvives (![4,-3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_847 : ¬CarrySurvives (![0,4,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_846

  · simpa [signedStep] using binary_reject_815

  · simpa [signedStep] using binary_reject_816

theorem binary_reject_848 : ¬CarrySurvives (![4,-3,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_849 : ¬CarrySurvives (![4,-3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_850 : ¬CarrySurvives (![4,-3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_851 : ¬CarrySurvives (![0,4,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_848

  · simpa [signedStep] using binary_reject_849

  · simpa [signedStep] using binary_reject_850

theorem binary_reject_852 : ¬CarrySurvives (![-2,0,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_845

  · simpa [signedStep] using binary_reject_847

  · simpa [signedStep] using binary_reject_851

theorem binary_reject_853 : ¬CarrySurvives (![4,-2,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_854 : ¬CarrySurvives (![4,-2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_855 : ¬CarrySurvives (![4,-2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_856 : ¬CarrySurvives (![0,4,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_853

  · simpa [signedStep] using binary_reject_854

  · simpa [signedStep] using binary_reject_855

theorem binary_reject_857 : ¬CarrySurvives (![-2,0,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_232

  · simpa [signedStep] using binary_reject_856

theorem binary_reject_858 : ¬CarrySurvives (![-1,-2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_843

  · simpa [signedStep] using binary_reject_852

  · simpa [signedStep] using binary_reject_857

theorem binary_reject_859 : ¬CarrySurvives (![2,-1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_858

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_860 : ¬CarrySurvives (![2,-1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_804

  · simpa [signedStep] using binary_reject_820

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_861 : ¬CarrySurvives (![2,4,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_808

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_862 : ¬CarrySurvives (![-2,2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_258

  · simpa [signedStep] using binary_reject_861

theorem binary_reject_863 : ¬CarrySurvives (![-1,-2,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_862

theorem binary_reject_864 : ¬CarrySurvives (![2,-1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_574

  · simpa [signedStep] using binary_reject_585

  · simpa [signedStep] using binary_reject_863

theorem binary_reject_865 : ¬CarrySurvives (![0,2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_859

  · simpa [signedStep] using binary_reject_860

  · simpa [signedStep] using binary_reject_864

theorem binary_reject_866 : ¬CarrySurvives (![-2,0,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_830

  · simpa [signedStep] using binary_reject_834

  · simpa [signedStep] using binary_reject_865

theorem binary_reject_867 : ¬CarrySurvives (![0,-2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_866

  · simpa [signedStep] using binary_reject_265

  · simpa [signedStep] using binary_reject_270

theorem binary_reject_868 : ¬CarrySurvives (![3,-2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_869 : ¬CarrySurvives (![0,3,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_868

  · simpa [signedStep] using binary_reject_236

  · simpa [signedStep] using binary_reject_238

theorem binary_reject_870 : ¬CarrySurvives (![3,-2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_871 : ¬CarrySurvives (![0,3,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_870

  · simpa [signedStep] using binary_reject_799

  · simpa [signedStep] using binary_reject_800

theorem binary_reject_872 : ¬CarrySurvives (![3,-2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_873 : ¬CarrySurvives (![3,-2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_874 : ¬CarrySurvives (![3,-2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_632

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_875 : ¬CarrySurvives (![0,3,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_872

  · simpa [signedStep] using binary_reject_873

  · simpa [signedStep] using binary_reject_874

theorem binary_reject_876 : ¬CarrySurvives (![-2,0,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_869

  · simpa [signedStep] using binary_reject_871

  · simpa [signedStep] using binary_reject_875

theorem binary_reject_877 : ¬CarrySurvives (![0,-2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_876

  · simpa [signedStep] using binary_reject_283

  · simpa [signedStep] using binary_reject_286

theorem binary_reject_878 : ¬CarrySurvives (![4,-1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_879 : ¬CarrySurvives (![0,4,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_122

  · simpa [signedStep] using binary_reject_123

  · simpa [signedStep] using binary_reject_878

theorem binary_reject_880 : ¬CarrySurvives (![-2,0,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_879

theorem binary_reject_881 : ¬CarrySurvives (![0,-2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_852

  · simpa [signedStep] using binary_reject_857

  · simpa [signedStep] using binary_reject_880

theorem binary_reject_882 : ¬CarrySurvives (![1,0,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_867

  · simpa [signedStep] using binary_reject_877

  · simpa [signedStep] using binary_reject_881

theorem binary_reject_883 : ¬CarrySurvives (![3,-1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_539

  · simpa [signedStep] using binary_reject_644

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_884 : ¬CarrySurvives (![1,3,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_274

  · simpa [signedStep] using binary_reject_276

  · simpa [signedStep] using binary_reject_883

theorem binary_reject_885 : ¬CarrySurvives (![-2,1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_884

theorem binary_reject_886 : ¬CarrySurvives (![0,-2,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_798

  · simpa [signedStep] using binary_reject_803

  · simpa [signedStep] using binary_reject_885

theorem binary_reject_887 : ¬CarrySurvives (![1,0,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_623

  · simpa [signedStep] using binary_reject_663

  · simpa [signedStep] using binary_reject_886

theorem binary_reject_888 : ¬CarrySurvives (![2,2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_645

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_889 : ¬CarrySurvives (![-2,2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_888

theorem binary_reject_890 : ¬CarrySurvives (![0,-2,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_567

  · simpa [signedStep] using binary_reject_573

  · simpa [signedStep] using binary_reject_889

theorem binary_reject_891 : ¬CarrySurvives (![1,0,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_429

  · simpa [signedStep] using binary_reject_456

  · simpa [signedStep] using binary_reject_890

theorem binary_reject_892 : ¬CarrySurvives (![0,1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_882

  · simpa [signedStep] using binary_reject_887

  · simpa [signedStep] using binary_reject_891

theorem binary_reject_893 : ¬CarrySurvives (![3,-3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_894 : ¬CarrySurvives (![3,-3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_895 : ¬CarrySurvives (![3,-3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_896 : ¬CarrySurvives (![-2,3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_893

  · simpa [signedStep] using binary_reject_894

  · simpa [signedStep] using binary_reject_895

theorem binary_reject_897 : ¬CarrySurvives (![3,-3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_898 : ¬CarrySurvives (![3,-3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_899 : ¬CarrySurvives (![-2,3,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_897

  · simpa [signedStep] using binary_reject_898

theorem binary_reject_900 : ¬CarrySurvives (![3,-3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_901 : ¬CarrySurvives (![-2,3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_900

theorem binary_reject_902 : ¬CarrySurvives (![0,-2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_896

  · simpa [signedStep] using binary_reject_899

  · simpa [signedStep] using binary_reject_901

theorem binary_reject_903 : ¬CarrySurvives (![-1,0,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_902

  · simpa [signedStep] using binary_reject_467

  · simpa [signedStep] using binary_reject_476

theorem binary_reject_904 : ¬CarrySurvives (![1,-1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_903

  · simpa [signedStep] using binary_reject_369

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_905 : ¬CarrySurvives (![2,-3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_906 : ¬CarrySurvives (![-1,2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_905

  · simpa [signedStep] using binary_reject_685

  · simpa [signedStep] using binary_reject_686

theorem binary_reject_907 : ¬CarrySurvives (![0,-1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_906

  · simpa [signedStep] using binary_reject_719

  · simpa [signedStep] using binary_reject_724

theorem binary_reject_908 : ¬CarrySurvives (![2,-2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_909 : ¬CarrySurvives (![4,-4,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_910 : ¬CarrySurvives (![4,-4,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_911 : ¬CarrySurvives (![4,-4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_912 : ¬CarrySurvives (![-1,4,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_909

  · simpa [signedStep] using binary_reject_910

  · simpa [signedStep] using binary_reject_911

theorem binary_reject_913 : ¬CarrySurvives (![4,-4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_914 : ¬CarrySurvives (![-1,4,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_341

  · simpa [signedStep] using binary_reject_342

  · simpa [signedStep] using binary_reject_913

theorem binary_reject_915 : ¬CarrySurvives (![4,-4,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_916 : ¬CarrySurvives (![-1,4,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_344

  · simpa [signedStep] using binary_reject_345

  · simpa [signedStep] using binary_reject_915

theorem binary_reject_917 : ¬CarrySurvives (![0,-1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_912

  · simpa [signedStep] using binary_reject_914

  · simpa [signedStep] using binary_reject_916

theorem binary_reject_918 : ¬CarrySurvives (![-2,0,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_917

theorem binary_reject_919 : ¬CarrySurvives (![2,-2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_918

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_920 : ¬CarrySurvives (![2,-2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_711

  · simpa [signedStep] using binary_reject_712

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_921 : ¬CarrySurvives (![-1,2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_908

  · simpa [signedStep] using binary_reject_919

  · simpa [signedStep] using binary_reject_920

theorem binary_reject_922 : ¬CarrySurvives (![2,-2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_923 : ¬CarrySurvives (![-2,4,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_924 : ¬CarrySurvives (![1,-2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_346

  · simpa [signedStep] using binary_reject_348

  · simpa [signedStep] using binary_reject_923

theorem binary_reject_925 : ¬CarrySurvives (![-2,1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_924

theorem binary_reject_926 : ¬CarrySurvives (![2,-2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_925

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_927 : ¬CarrySurvives (![2,-2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_740

  · simpa [signedStep] using binary_reject_741

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_928 : ¬CarrySurvives (![-1,2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_922

  · simpa [signedStep] using binary_reject_926

  · simpa [signedStep] using binary_reject_927

theorem binary_reject_929 : ¬CarrySurvives (![2,-2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_754

  · simpa [signedStep] using binary_reject_755

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_930 : ¬CarrySurvives (![-1,2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_748

  · simpa [signedStep] using binary_reject_750

  · simpa [signedStep] using binary_reject_929

theorem binary_reject_931 : ¬CarrySurvives (![0,-1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_921

  · simpa [signedStep] using binary_reject_928

  · simpa [signedStep] using binary_reject_930

theorem binary_reject_932 : ¬CarrySurvives (![2,-1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_933 : ¬CarrySurvives (![4,-4,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_934 : ¬CarrySurvives (![-1,4,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_933

  · simpa [signedStep] using binary_reject_839

  · simpa [signedStep] using binary_reject_840

theorem binary_reject_935 : ¬CarrySurvives (![-1,-1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_934

  · simpa [signedStep] using binary_reject_912

  · simpa [signedStep] using binary_reject_914

theorem binary_reject_936 : ¬CarrySurvives (![4,-3,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_937 : ¬CarrySurvives (![-1,4,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_936

  · simpa [signedStep] using binary_reject_848

  · simpa [signedStep] using binary_reject_849

theorem binary_reject_938 : ¬CarrySurvives (![4,-3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_939 : ¬CarrySurvives (![4,-3,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_940 : ¬CarrySurvives (![4,-3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_941 : ¬CarrySurvives (![-1,4,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_938

  · simpa [signedStep] using binary_reject_939

  · simpa [signedStep] using binary_reject_940

theorem binary_reject_942 : ¬CarrySurvives (![4,-3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_943 : ¬CarrySurvives (![-1,4,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_351

  · simpa [signedStep] using binary_reject_352

  · simpa [signedStep] using binary_reject_942

theorem binary_reject_944 : ¬CarrySurvives (![-1,-1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_937

  · simpa [signedStep] using binary_reject_941

  · simpa [signedStep] using binary_reject_943

theorem binary_reject_945 : ¬CarrySurvives (![4,-2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_946 : ¬CarrySurvives (![-1,4,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_945

  · simpa [signedStep] using binary_reject_853

  · simpa [signedStep] using binary_reject_854

theorem binary_reject_947 : ¬CarrySurvives (![4,-2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_948 : ¬CarrySurvives (![-1,4,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_398

  · simpa [signedStep] using binary_reject_399

  · simpa [signedStep] using binary_reject_947

theorem binary_reject_949 : ¬CarrySurvives (![4,-2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_950 : ¬CarrySurvives (![-1,4,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_361

  · simpa [signedStep] using binary_reject_362

  · simpa [signedStep] using binary_reject_949

theorem binary_reject_951 : ¬CarrySurvives (![-1,-1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_946

  · simpa [signedStep] using binary_reject_948

  · simpa [signedStep] using binary_reject_950

theorem binary_reject_952 : ¬CarrySurvives (![-1,-1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_935

  · simpa [signedStep] using binary_reject_944

  · simpa [signedStep] using binary_reject_951

theorem binary_reject_953 : ¬CarrySurvives (![2,-1,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_952

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_954 : ¬CarrySurvives (![3,-4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_955 : ¬CarrySurvives (![0,3,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_954

  · simpa [signedStep] using binary_reject_784

  · simpa [signedStep] using binary_reject_786

theorem binary_reject_956 : ¬CarrySurvives (![-1,0,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_955

  · simpa [signedStep] using binary_reject_701

  · simpa [signedStep] using binary_reject_705

theorem binary_reject_957 : ¬CarrySurvives (![3,-3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_958 : ¬CarrySurvives (![0,3,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_957

  · simpa [signedStep] using binary_reject_794

  · simpa [signedStep] using binary_reject_795

theorem binary_reject_959 : ¬CarrySurvives (![3,-3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_960 : ¬CarrySurvives (![3,-3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_961 : ¬CarrySurvives (![3,-3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_771

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_962 : ¬CarrySurvives (![0,3,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_959

  · simpa [signedStep] using binary_reject_960

  · simpa [signedStep] using binary_reject_961

theorem binary_reject_963 : ¬CarrySurvives (![3,-3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_964 : ¬CarrySurvives (![3,-3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_965 : ¬CarrySurvives (![3,-3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_679

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_966 : ¬CarrySurvives (![0,3,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_963

  · simpa [signedStep] using binary_reject_964

  · simpa [signedStep] using binary_reject_965

theorem binary_reject_967 : ¬CarrySurvives (![-1,0,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_958

  · simpa [signedStep] using binary_reject_962

  · simpa [signedStep] using binary_reject_966

theorem binary_reject_968 : ¬CarrySurvives (![3,-2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_969 : ¬CarrySurvives (![3,-2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_970 : ¬CarrySurvives (![-2,-1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_971 : ¬CarrySurvives (![3,-2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_970

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_972 : ¬CarrySurvives (![0,3,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_968

  · simpa [signedStep] using binary_reject_969

  · simpa [signedStep] using binary_reject_971

theorem binary_reject_973 : ¬CarrySurvives (![-1,0,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_871

  · simpa [signedStep] using binary_reject_875

  · simpa [signedStep] using binary_reject_972

theorem binary_reject_974 : ¬CarrySurvives (![-1,-1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_956

  · simpa [signedStep] using binary_reject_967

  · simpa [signedStep] using binary_reject_973

theorem binary_reject_975 : ¬CarrySurvives (![4,-4,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_976 : ¬CarrySurvives (![0,4,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_910

  · simpa [signedStep] using binary_reject_911

  · simpa [signedStep] using binary_reject_975

theorem binary_reject_977 : ¬CarrySurvives (![-1,0,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_838

  · simpa [signedStep] using binary_reject_842

  · simpa [signedStep] using binary_reject_976

theorem binary_reject_978 : ¬CarrySurvives (![4,-3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_979 : ¬CarrySurvives (![0,4,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_939

  · simpa [signedStep] using binary_reject_940

  · simpa [signedStep] using binary_reject_978

theorem binary_reject_980 : ¬CarrySurvives (![-1,0,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_847

  · simpa [signedStep] using binary_reject_851

  · simpa [signedStep] using binary_reject_979

theorem binary_reject_981 : ¬CarrySurvives (![-1,-1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_977

  · simpa [signedStep] using binary_reject_980

theorem binary_reject_982 : ¬CarrySurvives (![2,-1,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_974

  · simpa [signedStep] using binary_reject_981

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_983 : ¬CarrySurvives (![-1,2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_932

  · simpa [signedStep] using binary_reject_953

  · simpa [signedStep] using binary_reject_982

theorem binary_reject_984 : ¬CarrySurvives (![3,-4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_985 : ¬CarrySurvives (![-1,3,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_984

  · simpa [signedStep] using binary_reject_702

  · simpa [signedStep] using binary_reject_703

theorem binary_reject_986 : ¬CarrySurvives (![0,-1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_985

  · simpa [signedStep] using binary_reject_731

  · simpa [signedStep] using binary_reject_735

theorem binary_reject_987 : ¬CarrySurvives (![3,-3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_988 : ¬CarrySurvives (![-1,3,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_987

  · simpa [signedStep] using binary_reject_963

  · simpa [signedStep] using binary_reject_964

theorem binary_reject_989 : ¬CarrySurvives (![3,-3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_990 : ¬CarrySurvives (![-1,3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_894

  · simpa [signedStep] using binary_reject_895

  · simpa [signedStep] using binary_reject_989

theorem binary_reject_991 : ¬CarrySurvives (![3,-3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_992 : ¬CarrySurvives (![-1,3,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_897

  · simpa [signedStep] using binary_reject_898

  · simpa [signedStep] using binary_reject_991

theorem binary_reject_993 : ¬CarrySurvives (![0,-1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_988

  · simpa [signedStep] using binary_reject_990

  · simpa [signedStep] using binary_reject_992

theorem binary_reject_994 : ¬CarrySurvives (![3,-2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_995 : ¬CarrySurvives (![-1,3,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_994

  · simpa [signedStep] using binary_reject_968

  · simpa [signedStep] using binary_reject_969

theorem binary_reject_996 : ¬CarrySurvives (![3,-2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_997 : ¬CarrySurvives (![-1,3,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_459

  · simpa [signedStep] using binary_reject_460

  · simpa [signedStep] using binary_reject_996

theorem binary_reject_998 : ¬CarrySurvives (![3,-2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_999 : ¬CarrySurvives (![-1,3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_462

  · simpa [signedStep] using binary_reject_463

  · simpa [signedStep] using binary_reject_998

theorem binary_reject_1000 : ¬CarrySurvives (![0,-1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_995

  · simpa [signedStep] using binary_reject_997

  · simpa [signedStep] using binary_reject_999

theorem binary_reject_1001 : ¬CarrySurvives (![-1,0,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_986

  · simpa [signedStep] using binary_reject_993

  · simpa [signedStep] using binary_reject_1000

theorem binary_reject_1002 : ¬CarrySurvives (![4,-3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1003 : ¬CarrySurvives (![-1,4,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_354

  · simpa [signedStep] using binary_reject_355

  · simpa [signedStep] using binary_reject_1002

theorem binary_reject_1004 : ¬CarrySurvives (![0,-1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_941

  · simpa [signedStep] using binary_reject_943

  · simpa [signedStep] using binary_reject_1003

theorem binary_reject_1005 : ¬CarrySurvives (![-1,0,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_917

  · simpa [signedStep] using binary_reject_1004

theorem binary_reject_1006 : ¬CarrySurvives (![2,-1,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1001

  · simpa [signedStep] using binary_reject_1005

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1007 : ¬CarrySurvives (![-1,2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_339

  · simpa [signedStep] using binary_reject_370

  · simpa [signedStep] using binary_reject_1006

theorem binary_reject_1008 : ¬CarrySurvives (![-2,3,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_732

  · simpa [signedStep] using binary_reject_733

theorem binary_reject_1009 : ¬CarrySurvives (![1,-2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1008

  · simpa [signedStep] using binary_reject_752

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1010 : ¬CarrySurvives (![-2,3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1011 : ¬CarrySurvives (![1,-2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_899

  · simpa [signedStep] using binary_reject_901

  · simpa [signedStep] using binary_reject_1010

theorem binary_reject_1012 : ¬CarrySurvives (![-2,3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1013 : ¬CarrySurvives (![1,-2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_464

  · simpa [signedStep] using binary_reject_466

  · simpa [signedStep] using binary_reject_1012

theorem binary_reject_1014 : ¬CarrySurvives (![-1,1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1009

  · simpa [signedStep] using binary_reject_1011

  · simpa [signedStep] using binary_reject_1013

theorem binary_reject_1015 : ¬CarrySurvives (![-2,4,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1016 : ¬CarrySurvives (![1,-2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_356

  · simpa [signedStep] using binary_reject_358

  · simpa [signedStep] using binary_reject_1015

theorem binary_reject_1017 : ¬CarrySurvives (![-1,1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_924

  · simpa [signedStep] using binary_reject_1016

theorem binary_reject_1018 : ¬CarrySurvives (![2,-1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1014

  · simpa [signedStep] using binary_reject_1017

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1019 : ¬CarrySurvives (![-1,2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_372

  · simpa [signedStep] using binary_reject_383

  · simpa [signedStep] using binary_reject_1018

theorem binary_reject_1020 : ¬CarrySurvives (![0,-1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_983

  · simpa [signedStep] using binary_reject_1007

  · simpa [signedStep] using binary_reject_1019

theorem binary_reject_1021 : ¬CarrySurvives (![-1,0,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_907

  · simpa [signedStep] using binary_reject_931

  · simpa [signedStep] using binary_reject_1020

theorem binary_reject_1022 : ¬CarrySurvives (![1,-1,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1021

  · simpa [signedStep] using binary_reject_1001

  · simpa [signedStep] using binary_reject_1005

theorem binary_reject_1023 : ¬CarrySurvives (![-3,3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1024 : ¬CarrySurvives (![1,-3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1023

  · simpa [signedStep] using binary_reject_721

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1025 : ¬CarrySurvives (![-1,1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1024

  · simpa [signedStep] using binary_reject_507

  · simpa [signedStep] using binary_reject_509

theorem binary_reject_1026 : ¬CarrySurvives (![1,-1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1025

  · simpa [signedStep] using binary_reject_382

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1027 : ¬CarrySurvives (![-2,2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_720

  · simpa [signedStep] using binary_reject_722

theorem binary_reject_1028 : ¬CarrySurvives (![1,-2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1027

  · simpa [signedStep] using binary_reject_749

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1029 : ¬CarrySurvives (![-1,1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1028

  · simpa [signedStep] using binary_reject_756

  · simpa [signedStep] using binary_reject_758

theorem binary_reject_1030 : ¬CarrySurvives (![1,-1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1029

  · simpa [signedStep] using binary_reject_1014

  · simpa [signedStep] using binary_reject_1017

theorem binary_reject_1031 : ¬CarrySurvives (![3,-1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1032 : ¬CarrySurvives (![3,-1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1033 : ¬CarrySurvives (![3,-1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1034 : ¬CarrySurvives (![-2,3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1031

  · simpa [signedStep] using binary_reject_1032

  · simpa [signedStep] using binary_reject_1033

theorem binary_reject_1035 : ¬CarrySurvives (![-1,-2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1034

  · simpa [signedStep] using binary_reject_471

  · simpa [signedStep] using binary_reject_473

theorem binary_reject_1036 : ¬CarrySurvives (![0,-1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1035

  · simpa [signedStep] using binary_reject_589

  · simpa [signedStep] using binary_reject_592

theorem binary_reject_1037 : ¬CarrySurvives (![1,0,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1036

  · simpa [signedStep] using binary_reject_414

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1038 : ¬CarrySurvives (![2,-1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1039 : ¬CarrySurvives (![-1,2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1038

  · simpa [signedStep] using binary_reject_859

  · simpa [signedStep] using binary_reject_860

theorem binary_reject_1040 : ¬CarrySurvives (![-1,-1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1039

  · simpa [signedStep] using binary_reject_983

  · simpa [signedStep] using binary_reject_1007

theorem binary_reject_1041 : ¬CarrySurvives (![2,0,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1042 : ¬CarrySurvives (![-1,2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1041

  · simpa [signedStep] using binary_reject_235

  · simpa [signedStep] using binary_reject_249

theorem binary_reject_1043 : ¬CarrySurvives (![2,0,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1044 : ¬CarrySurvives (![4,-2,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1045 : ¬CarrySurvives (![-1,4,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1044

  · simpa [signedStep] using binary_reject_229

  · simpa [signedStep] using binary_reject_230

theorem binary_reject_1046 : ¬CarrySurvives (![-2,-1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1045

  · simpa [signedStep] using binary_reject_946

  · simpa [signedStep] using binary_reject_948

theorem binary_reject_1047 : ¬CarrySurvives (![0,-2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1046

  · simpa [signedStep] using binary_reject_129

  · simpa [signedStep] using binary_reject_132

theorem binary_reject_1048 : ¬CarrySurvives (![2,0,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1047

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1049 : ¬CarrySurvives (![2,0,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_877

  · simpa [signedStep] using binary_reject_881

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1050 : ¬CarrySurvives (![-1,2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1043

  · simpa [signedStep] using binary_reject_1048

  · simpa [signedStep] using binary_reject_1049

theorem binary_reject_1051 : ¬CarrySurvives (![3,-2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1052 : ¬CarrySurvives (![-1,3,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1051

  · simpa [signedStep] using binary_reject_872

  · simpa [signedStep] using binary_reject_873

theorem binary_reject_1053 : ¬CarrySurvives (![-1,-1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1052

  · simpa [signedStep] using binary_reject_995

  · simpa [signedStep] using binary_reject_997

theorem binary_reject_1054 : ¬CarrySurvives (![3,-1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1055 : ¬CarrySurvives (![-1,3,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1054

  · simpa [signedStep] using binary_reject_278

  · simpa [signedStep] using binary_reject_279

theorem binary_reject_1056 : ¬CarrySurvives (![3,-1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1057 : ¬CarrySurvives (![-1,3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1032

  · simpa [signedStep] using binary_reject_1033

  · simpa [signedStep] using binary_reject_1056

theorem binary_reject_1058 : ¬CarrySurvives (![3,-1,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1059 : ¬CarrySurvives (![-1,3,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_469

  · simpa [signedStep] using binary_reject_470

  · simpa [signedStep] using binary_reject_1058

theorem binary_reject_1060 : ¬CarrySurvives (![-1,-1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1055

  · simpa [signedStep] using binary_reject_1057

  · simpa [signedStep] using binary_reject_1059

theorem binary_reject_1061 : ¬CarrySurvives (![3,0,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1062 : ¬CarrySurvives (![-1,3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_478

  · simpa [signedStep] using binary_reject_479

  · simpa [signedStep] using binary_reject_1061

theorem binary_reject_1063 : ¬CarrySurvives (![-1,-1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_110

  · simpa [signedStep] using binary_reject_114

  · simpa [signedStep] using binary_reject_1062

theorem binary_reject_1064 : ¬CarrySurvives (![0,-1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1053

  · simpa [signedStep] using binary_reject_1060

  · simpa [signedStep] using binary_reject_1063

theorem binary_reject_1065 : ¬CarrySurvives (![4,-1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1066 : ¬CarrySurvives (![-1,4,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_405

  · simpa [signedStep] using binary_reject_406

  · simpa [signedStep] using binary_reject_1065

theorem binary_reject_1067 : ¬CarrySurvives (![-1,-1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_124

  · simpa [signedStep] using binary_reject_128

  · simpa [signedStep] using binary_reject_1066

theorem binary_reject_1068 : ¬CarrySurvives (![0,-1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_944

  · simpa [signedStep] using binary_reject_951

  · simpa [signedStep] using binary_reject_1067

theorem binary_reject_1069 : ¬CarrySurvives (![2,0,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1064

  · simpa [signedStep] using binary_reject_1068

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1070 : ¬CarrySurvives (![-1,2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_396

  · simpa [signedStep] using binary_reject_415

  · simpa [signedStep] using binary_reject_1069

theorem binary_reject_1071 : ¬CarrySurvives (![-1,-1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1042

  · simpa [signedStep] using binary_reject_1050

  · simpa [signedStep] using binary_reject_1070

theorem binary_reject_1072 : ¬CarrySurvives (![2,1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_120

  · simpa [signedStep] using binary_reject_134

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1073 : ¬CarrySurvives (![-1,2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_431

  · simpa [signedStep] using binary_reject_432

  · simpa [signedStep] using binary_reject_1072

theorem binary_reject_1074 : ¬CarrySurvives (![-1,-1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_84

  · simpa [signedStep] using binary_reject_88

  · simpa [signedStep] using binary_reject_1073

theorem binary_reject_1075 : ¬CarrySurvives (![0,-1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1040

  · simpa [signedStep] using binary_reject_1071

  · simpa [signedStep] using binary_reject_1074

theorem binary_reject_1076 : ¬CarrySurvives (![1,0,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1075

  · simpa [signedStep] using binary_reject_1064

  · simpa [signedStep] using binary_reject_1068

theorem binary_reject_1077 : ¬CarrySurvives (![-2,-1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_977

theorem binary_reject_1078 : ¬CarrySurvives (![2,-2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1077

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1079 : ¬CarrySurvives (![3,-4,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_97

  · simpa [signedStep] using binary_reject_98

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1080 : ¬CarrySurvives (![1,3,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_699

  · simpa [signedStep] using binary_reject_700

  · simpa [signedStep] using binary_reject_1079

theorem binary_reject_1081 : ¬CarrySurvives (![-1,1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_783

  · simpa [signedStep] using binary_reject_788

  · simpa [signedStep] using binary_reject_1080

theorem binary_reject_1082 : ¬CarrySurvives (![-2,-1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1081

theorem binary_reject_1083 : ¬CarrySurvives (![2,-2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1082

  · simpa [signedStep] using binary_reject_970

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1084 : ¬CarrySurvives (![-2,-1,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1085 : ¬CarrySurvives (![2,-2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_104

  · simpa [signedStep] using binary_reject_105

  · simpa [signedStep] using binary_reject_1084

theorem binary_reject_1086 : ¬CarrySurvives (![0,2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1078

  · simpa [signedStep] using binary_reject_1083

  · simpa [signedStep] using binary_reject_1085

theorem binary_reject_1087 : ¬CarrySurvives (![-2,0,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1088 : ¬CarrySurvives (![2,-2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_204

  · simpa [signedStep] using binary_reject_205

  · simpa [signedStep] using binary_reject_1087

theorem binary_reject_1089 : ¬CarrySurvives (![0,2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_919

  · simpa [signedStep] using binary_reject_920

  · simpa [signedStep] using binary_reject_1088

theorem binary_reject_1090 : ¬CarrySurvives (![-2,1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1091 : ¬CarrySurvives (![2,-2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_531

  · simpa [signedStep] using binary_reject_743

  · simpa [signedStep] using binary_reject_1090

theorem binary_reject_1092 : ¬CarrySurvives (![0,2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_926

  · simpa [signedStep] using binary_reject_927

  · simpa [signedStep] using binary_reject_1091

theorem binary_reject_1093 : ¬CarrySurvives (![0,0,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1086

  · simpa [signedStep] using binary_reject_1089

  · simpa [signedStep] using binary_reject_1092

theorem binary_reject_1094 : ¬CarrySurvives (![-1,0,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_675

  · simpa [signedStep] using binary_reject_696

  · simpa [signedStep] using binary_reject_1093

theorem binary_reject_1095 : ¬CarrySurvives (![-2,1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1096 : ¬CarrySurvives (![1,-2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_657

  · simpa [signedStep] using binary_reject_662

  · simpa [signedStep] using binary_reject_1095

theorem binary_reject_1097 : ¬CarrySurvives (![1,1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_744

  · simpa [signedStep] using binary_reject_746

  · simpa [signedStep] using binary_reject_1096

theorem binary_reject_1098 : ¬CarrySurvives (![0,1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_135

  · simpa [signedStep] using binary_reject_289

  · simpa [signedStep] using binary_reject_1097

theorem binary_reject_1099 : ¬CarrySurvives (![-1,0,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_167

  · simpa [signedStep] using binary_reject_181

  · simpa [signedStep] using binary_reject_1098

theorem binary_reject_1100 : ¬CarrySurvives (![2,-2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_901

  · simpa [signedStep] using binary_reject_1010

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1101 : ¬CarrySurvives (![-1,2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_753

  · simpa [signedStep] using binary_reject_1100

theorem binary_reject_1102 : ¬CarrySurvives (![1,-1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_928

  · simpa [signedStep] using binary_reject_930

  · simpa [signedStep] using binary_reject_1101

theorem binary_reject_1103 : ¬CarrySurvives (![-1,1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_717

  · simpa [signedStep] using binary_reject_728

  · simpa [signedStep] using binary_reject_1102

theorem binary_reject_1104 : ¬CarrySurvives (![-2,3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1105 : ¬CarrySurvives (![1,-2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_473

  · simpa [signedStep] using binary_reject_475

  · simpa [signedStep] using binary_reject_1104

theorem binary_reject_1106 : ¬CarrySurvives (![0,1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1011

  · simpa [signedStep] using binary_reject_1013

  · simpa [signedStep] using binary_reject_1105

theorem binary_reject_1107 : ¬CarrySurvives (![1,0,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_747

  · simpa [signedStep] using binary_reject_761

  · simpa [signedStep] using binary_reject_1106

theorem binary_reject_1108 : ¬CarrySurvives (![-1,1,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_498

  · simpa [signedStep] using binary_reject_516

  · simpa [signedStep] using binary_reject_1107

theorem binary_reject_1109 : ¬CarrySurvives (![3,1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1110 : ¬CarrySurvives (![-2,3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1109

theorem binary_reject_1111 : ¬CarrySurvives (![0,-2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_43

  · simpa [signedStep] using binary_reject_591

  · simpa [signedStep] using binary_reject_1110

theorem binary_reject_1112 : ¬CarrySurvives (![1,0,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_476

  · simpa [signedStep] using binary_reject_485

  · simpa [signedStep] using binary_reject_1111

theorem binary_reject_1113 : ¬CarrySurvives (![1,1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_887

  · simpa [signedStep] using binary_reject_891

  · simpa [signedStep] using binary_reject_1112

theorem binary_reject_1114 : ¬CarrySurvives (![-1,1,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_606

  · simpa [signedStep] using binary_reject_616

  · simpa [signedStep] using binary_reject_1113

theorem binary_reject_1115 : ¬CarrySurvives (![-2,-2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_814

theorem binary_reject_1116 : ¬CarrySurvives (![2,-2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1115

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1117 : ¬CarrySurvives (![0,2,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1116

  · simpa [signedStep] using binary_reject_633

  · simpa [signedStep] using binary_reject_635

theorem binary_reject_1118 : ¬CarrySurvives (![-1,0,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1117

  · simpa [signedStep] using binary_reject_1086

  · simpa [signedStep] using binary_reject_1089

theorem binary_reject_1119 : ¬CarrySurvives (![-4,-1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1120 : ¬CarrySurvives (![2,-4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1119

  · simpa [signedStep] using binary_reject_785

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1121 : ¬CarrySurvives (![1,2,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1120

  · simpa [signedStep] using binary_reject_94

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1122 : ¬CarrySurvives (![-1,1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1121

  · simpa [signedStep] using binary_reject_186

  · simpa [signedStep] using binary_reject_194

theorem binary_reject_1123 : ¬CarrySurvives (![-3,0,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1124 : ¬CarrySurvives (![2,-3,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_14

  · simpa [signedStep] using binary_reject_15

  · simpa [signedStep] using binary_reject_1123

theorem binary_reject_1125 : ¬CarrySurvives (![1,2,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_680

  · simpa [signedStep] using binary_reject_682

  · simpa [signedStep] using binary_reject_1124

theorem binary_reject_1126 : ¬CarrySurvives (![-1,1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_769

  · simpa [signedStep] using binary_reject_777

  · simpa [signedStep] using binary_reject_1125

theorem binary_reject_1127 : ¬CarrySurvives (![-2,-1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1128 : ¬CarrySurvives (![2,-2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_118

  · simpa [signedStep] using binary_reject_119

  · simpa [signedStep] using binary_reject_1127

theorem binary_reject_1129 : ¬CarrySurvives (![1,2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1083

  · simpa [signedStep] using binary_reject_1085

  · simpa [signedStep] using binary_reject_1128

theorem binary_reject_1130 : ¬CarrySurvives (![-1,1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_630

  · simpa [signedStep] using binary_reject_638

  · simpa [signedStep] using binary_reject_1129

theorem binary_reject_1131 : ¬CarrySurvives (![-1,-1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1122

  · simpa [signedStep] using binary_reject_1126

  · simpa [signedStep] using binary_reject_1130

theorem binary_reject_1132 : ¬CarrySurvives (![3,-3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_2

  · simpa [signedStep] using binary_reject_773

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1133 : ¬CarrySurvives (![1,3,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_960

  · simpa [signedStep] using binary_reject_961

  · simpa [signedStep] using binary_reject_1132

theorem binary_reject_1134 : ¬CarrySurvives (![-1,1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_793

  · simpa [signedStep] using binary_reject_797

  · simpa [signedStep] using binary_reject_1133

theorem binary_reject_1135 : ¬CarrySurvives (![-1,-1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1081

  · simpa [signedStep] using binary_reject_1134

theorem binary_reject_1136 : ¬CarrySurvives (![4,-4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1137 : ¬CarrySurvives (![1,4,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_840

  · simpa [signedStep] using binary_reject_841

  · simpa [signedStep] using binary_reject_1136

theorem binary_reject_1138 : ¬CarrySurvives (![-1,1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_809

  · simpa [signedStep] using binary_reject_813

  · simpa [signedStep] using binary_reject_1137

theorem binary_reject_1139 : ¬CarrySurvives (![-1,-1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1138

theorem binary_reject_1140 : ¬CarrySurvives (![2,-1,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1131

  · simpa [signedStep] using binary_reject_1135

  · simpa [signedStep] using binary_reject_1139

theorem binary_reject_1141 : ¬CarrySurvives (![0,2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_953

  · simpa [signedStep] using binary_reject_982

  · simpa [signedStep] using binary_reject_1140

theorem binary_reject_1142 : ¬CarrySurvives (![-1,0,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_834

  · simpa [signedStep] using binary_reject_865

  · simpa [signedStep] using binary_reject_1141

theorem binary_reject_1143 : ¬CarrySurvives (![4,-2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1144 : ¬CarrySurvives (![1,4,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_230

  · simpa [signedStep] using binary_reject_231

  · simpa [signedStep] using binary_reject_1143

theorem binary_reject_1145 : ¬CarrySurvives (![-2,1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1144

theorem binary_reject_1146 : ¬CarrySurvives (![0,-2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_814

  · simpa [signedStep] using binary_reject_819

  · simpa [signedStep] using binary_reject_1145

theorem binary_reject_1147 : ¬CarrySurvives (![2,0,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_663

  · simpa [signedStep] using binary_reject_886

  · simpa [signedStep] using binary_reject_1146

theorem binary_reject_1148 : ¬CarrySurvives (![0,2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1048

  · simpa [signedStep] using binary_reject_1049

  · simpa [signedStep] using binary_reject_1147

theorem binary_reject_1149 : ¬CarrySurvives (![-1,0,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_228

  · simpa [signedStep] using binary_reject_264

  · simpa [signedStep] using binary_reject_1148

theorem binary_reject_1150 : ¬CarrySurvives (![0,-1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1118

  · simpa [signedStep] using binary_reject_1142

  · simpa [signedStep] using binary_reject_1149

theorem binary_reject_1151 : ¬CarrySurvives (![2,0,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_486

  · simpa [signedStep] using binary_reject_490

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1152 : ¬CarrySurvives (![-1,2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_417

  · simpa [signedStep] using binary_reject_418

  · simpa [signedStep] using binary_reject_1151

theorem binary_reject_1153 : ¬CarrySurvives (![0,-1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1050

  · simpa [signedStep] using binary_reject_1070

  · simpa [signedStep] using binary_reject_1152

theorem binary_reject_1154 : ¬CarrySurvives (![0,0,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_931

  · simpa [signedStep] using binary_reject_1020

  · simpa [signedStep] using binary_reject_1153

theorem binary_reject_1155 : ¬CarrySurvives (![-3,-1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1156 : ¬CarrySurvives (![2,-3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1155

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1157 : ¬CarrySurvives (![0,2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1156

  · simpa [signedStep] using binary_reject_772

  · simpa [signedStep] using binary_reject_774

theorem binary_reject_1158 : ¬CarrySurvives (![-1,0,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1157

  · simpa [signedStep] using binary_reject_683

  · simpa [signedStep] using binary_reject_689

theorem binary_reject_1159 : ¬CarrySurvives (![-1,-1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1158

  · simpa [signedStep] using binary_reject_1118

  · simpa [signedStep] using binary_reject_1142

theorem binary_reject_1160 : ¬CarrySurvives (![1,-1,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1159

  · simpa [signedStep] using binary_reject_974

  · simpa [signedStep] using binary_reject_981

theorem binary_reject_1161 : ¬CarrySurvives (![2,2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_774

  · simpa [signedStep] using binary_reject_776

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1162 : ¬CarrySurvives (![-1,2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_561

  · simpa [signedStep] using binary_reject_566

  · simpa [signedStep] using binary_reject_1161

theorem binary_reject_1163 : ¬CarrySurvives (![-1,-1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_103

  · simpa [signedStep] using binary_reject_1162

theorem binary_reject_1164 : ¬CarrySurvives (![1,-1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1071

  · simpa [signedStep] using binary_reject_1074

  · simpa [signedStep] using binary_reject_1163

theorem binary_reject_1165 : ¬CarrySurvives (![3,-3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_668

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1166 : ¬CarrySurvives (![0,3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_895

  · simpa [signedStep] using binary_reject_989

  · simpa [signedStep] using binary_reject_1165

theorem binary_reject_1167 : ¬CarrySurvives (![0,0,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_962

  · simpa [signedStep] using binary_reject_966

  · simpa [signedStep] using binary_reject_1166

theorem binary_reject_1168 : ¬CarrySurvives (![-1,0,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_710

  · simpa [signedStep] using binary_reject_1167

theorem binary_reject_1169 : ¬CarrySurvives (![-3,1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1170 : ¬CarrySurvives (![2,-3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_27

  · simpa [signedStep] using binary_reject_28

  · simpa [signedStep] using binary_reject_1169

theorem binary_reject_1171 : ¬CarrySurvives (![1,2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_686

  · simpa [signedStep] using binary_reject_688

  · simpa [signedStep] using binary_reject_1170

theorem binary_reject_1172 : ¬CarrySurvives (![0,1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_777

  · simpa [signedStep] using binary_reject_1125

  · simpa [signedStep] using binary_reject_1171

theorem binary_reject_1173 : ¬CarrySurvives (![-1,0,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_203

  · simpa [signedStep] using binary_reject_1172

theorem binary_reject_1174 : ¬CarrySurvives (![3,-3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1175 : ¬CarrySurvives (![-1,3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_900

  · simpa [signedStep] using binary_reject_1174

theorem binary_reject_1176 : ¬CarrySurvives (![1,-1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_990

  · simpa [signedStep] using binary_reject_992

  · simpa [signedStep] using binary_reject_1175

theorem binary_reject_1177 : ¬CarrySurvives (![-1,1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_739

  · simpa [signedStep] using binary_reject_1176

theorem binary_reject_1178 : ¬CarrySurvives (![-3,3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1179 : ¬CarrySurvives (![2,-3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_308

  · simpa [signedStep] using binary_reject_508

  · simpa [signedStep] using binary_reject_1178

theorem binary_reject_1180 : ¬CarrySurvives (![0,2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_722

  · simpa [signedStep] using binary_reject_723

  · simpa [signedStep] using binary_reject_1179

theorem binary_reject_1181 : ¬CarrySurvives (![1,0,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_689

  · simpa [signedStep] using binary_reject_695

  · simpa [signedStep] using binary_reject_1180

theorem binary_reject_1182 : ¬CarrySurvives (![-1,1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_530

  · simpa [signedStep] using binary_reject_1181

theorem binary_reject_1183 : ¬CarrySurvives (![3,-1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_820

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1184 : ¬CarrySurvives (![0,3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1033

  · simpa [signedStep] using binary_reject_1056

  · simpa [signedStep] using binary_reject_1183

theorem binary_reject_1185 : ¬CarrySurvives (![-1,0,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_277

  · simpa [signedStep] using binary_reject_282

  · simpa [signedStep] using binary_reject_1184

theorem binary_reject_1186 : ¬CarrySurvives (![0,-1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_967

  · simpa [signedStep] using binary_reject_973

  · simpa [signedStep] using binary_reject_1185

theorem binary_reject_1187 : ¬CarrySurvives (![3,3,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1188 : ¬CarrySurvives (![-2,3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_549

  · simpa [signedStep] using binary_reject_1187

theorem binary_reject_1189 : ¬CarrySurvives (![-1,-2,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1188

theorem binary_reject_1190 : ¬CarrySurvives (![2,-1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_592

  · simpa [signedStep] using binary_reject_595

  · simpa [signedStep] using binary_reject_1189

theorem binary_reject_1191 : ¬CarrySurvives (![1,2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_860

  · simpa [signedStep] using binary_reject_864

  · simpa [signedStep] using binary_reject_1190

theorem binary_reject_1192 : ¬CarrySurvives (![-1,1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_646

  · simpa [signedStep] using binary_reject_656

  · simpa [signedStep] using binary_reject_1191

theorem binary_reject_1193 : ¬CarrySurvives (![0,-1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1126

  · simpa [signedStep] using binary_reject_1130

  · simpa [signedStep] using binary_reject_1192

theorem binary_reject_1194 : ¬CarrySurvives (![3,-1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1195 : ¬CarrySurvives (![-1,3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_305

  · simpa [signedStep] using binary_reject_472

  · simpa [signedStep] using binary_reject_1194

theorem binary_reject_1196 : ¬CarrySurvives (![0,-1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1057

  · simpa [signedStep] using binary_reject_1059

  · simpa [signedStep] using binary_reject_1195

theorem binary_reject_1197 : ¬CarrySurvives (![0,0,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_993

  · simpa [signedStep] using binary_reject_1000

  · simpa [signedStep] using binary_reject_1196

theorem binary_reject_1198 : ¬CarrySurvives (![4,-4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1199 : ¬CarrySurvives (![0,4,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_342

  · simpa [signedStep] using binary_reject_913

  · simpa [signedStep] using binary_reject_1198

theorem binary_reject_1200 : ¬CarrySurvives (![0,0,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_842

  · simpa [signedStep] using binary_reject_976

  · simpa [signedStep] using binary_reject_1199

theorem binary_reject_1201 : ¬CarrySurvives (![-1,0,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_1200

theorem binary_reject_1202 : ¬CarrySurvives (![2,-1,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1094

  · simpa [signedStep] using binary_reject_1168

  · simpa [signedStep] using binary_reject_1201

theorem binary_reject_1203 : ¬CarrySurvives (![0,2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_370

  · simpa [signedStep] using binary_reject_1006

  · simpa [signedStep] using binary_reject_1202

theorem binary_reject_1204 : ¬CarrySurvives (![0,0,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_865

  · simpa [signedStep] using binary_reject_1141

  · simpa [signedStep] using binary_reject_1203

theorem binary_reject_1205 : ¬CarrySurvives (![0,0,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_696

  · simpa [signedStep] using binary_reject_1093

  · simpa [signedStep] using binary_reject_1204

theorem binary_reject_1206 : ¬CarrySurvives (![3,1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem binary_reject_1207 : ¬CarrySurvives (![-1,3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_41

  · simpa [signedStep] using binary_reject_42

  · simpa [signedStep] using binary_reject_1206

theorem binary_reject_1208 : ¬CarrySurvives (![-1,-1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using binary_reject_117

  · simpa [signedStep] using binary_reject_1207

theorem binary_reject_1209 : ¬CarrySurvives (![1,-1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using binary_reject_1060

  · simpa [signedStep] using binary_reject_1063

  · simpa [signedStep] using binary_reject_1208

theorem binary_live_successor {q : Z4} (hq : q ∈ binaryCarries) (i : Fin 3)
    (hs : CarrySurvives (signedStep q i)) : signedStep q i ∈ binaryCarries := by
  simp only [binaryCarries,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · fin_cases i

    · exact (binary_reject_35 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_290 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_665 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_671 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_762 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_822 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_826 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_892 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_904 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1022 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_1026 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1030 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_1037 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1076 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_337 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_491 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (binary_reject_554 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_601 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1094 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1099 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1103 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1108 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · exact (binary_reject_290 (by simpa [signedStep] using hs)).elim

    · decide

    · exact (binary_reject_1114 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1150 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · decide

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1154 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_762 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · decide

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_892 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_1160 (by simpa [signedStep] using hs)).elim

    · decide

    · exact (binary_reject_1164 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · exact (binary_reject_1022 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_1030 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_1076 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (binary_reject_491 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · decide

    · exact (binary_reject_1131 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1135 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1094 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1168 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1099 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1173 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1103 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1177 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1108 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1182 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1150 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1186 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1193 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1154 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1197 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (binary_reject_1205 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (binary_reject_1164 (by simpa [signedStep] using hs)).elim

    · exact (binary_reject_1209 (by simpa [signedStep] using hs)).elim

theorem binary_forbidden_0 : ¬CarrySurvives (![-1,0,1,1]) := binary_reject_1099

theorem binary_forbidden_1 : ¬CarrySurvives (![-1,1,0,1]) := binary_reject_1108

theorem binary_forbidden_2 : ¬CarrySurvives (![1,0,-1,-1]) := binary_reject_1076

theorem binary_forbidden_3 : ¬CarrySurvives (![1,-1,0,-1]) := binary_reject_1022

end RauzyN4
