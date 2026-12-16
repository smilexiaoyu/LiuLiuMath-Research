import RauzyN4.LiveCarryBase

noncomputable section
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

theorem carry_reject_0 : ¬CarrySurvives (![-3,-1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1 : ¬CarrySurvives (![-3,-1,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_2 : ¬CarrySurvives (![-3,-1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_3 : ¬CarrySurvives (![1,-3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_0

  · simpa [signedStep] using carry_reject_1

  · simpa [signedStep] using carry_reject_2

theorem carry_reject_4 : ¬CarrySurvives (![-3,-1,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_5 : ¬CarrySurvives (![-3,-1,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_6 : ¬CarrySurvives (![-3,-1,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_7 : ¬CarrySurvives (![1,-3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_4

  · simpa [signedStep] using carry_reject_5

  · simpa [signedStep] using carry_reject_6

theorem carry_reject_8 : ¬CarrySurvives (![1,1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_3

  · simpa [signedStep] using carry_reject_7

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_9 : ¬CarrySurvives (![-3,0,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_10 : ¬CarrySurvives (![-3,0,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_11 : ¬CarrySurvives (![-3,0,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_12 : ¬CarrySurvives (![1,-3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_9

  · simpa [signedStep] using carry_reject_10

  · simpa [signedStep] using carry_reject_11

theorem carry_reject_13 : ¬CarrySurvives (![-3,0,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_14 : ¬CarrySurvives (![-3,0,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_15 : ¬CarrySurvives (![-3,0,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_16 : ¬CarrySurvives (![1,-3,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_13

  · simpa [signedStep] using carry_reject_14

  · simpa [signedStep] using carry_reject_15

theorem carry_reject_17 : ¬CarrySurvives (![-3,0,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_18 : ¬CarrySurvives (![-3,0,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_19 : ¬CarrySurvives (![-3,0,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_20 : ¬CarrySurvives (![1,-3,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_17

  · simpa [signedStep] using carry_reject_18

  · simpa [signedStep] using carry_reject_19

theorem carry_reject_21 : ¬CarrySurvives (![1,1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_12

  · simpa [signedStep] using carry_reject_16

  · simpa [signedStep] using carry_reject_20

theorem carry_reject_22 : ¬CarrySurvives (![-3,1,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_23 : ¬CarrySurvives (![-3,1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_24 : ¬CarrySurvives (![-3,1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_25 : ¬CarrySurvives (![1,-3,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_22

  · simpa [signedStep] using carry_reject_23

  · simpa [signedStep] using carry_reject_24

theorem carry_reject_26 : ¬CarrySurvives (![-3,1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_27 : ¬CarrySurvives (![-3,1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_28 : ¬CarrySurvives (![-3,1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_29 : ¬CarrySurvives (![1,-3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_26

  · simpa [signedStep] using carry_reject_27

  · simpa [signedStep] using carry_reject_28

theorem carry_reject_30 : ¬CarrySurvives (![-3,1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_31 : ¬CarrySurvives (![-3,1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_32 : ¬CarrySurvives (![-3,1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_33 : ¬CarrySurvives (![1,-3,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_30

  · simpa [signedStep] using carry_reject_31

  · simpa [signedStep] using carry_reject_32

theorem carry_reject_34 : ¬CarrySurvives (![1,1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_25

  · simpa [signedStep] using carry_reject_29

  · simpa [signedStep] using carry_reject_33

theorem carry_reject_35 : ¬CarrySurvives (![-1,1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_8

  · simpa [signedStep] using carry_reject_21

  · simpa [signedStep] using carry_reject_34

theorem carry_reject_36 : ¬CarrySurvives (![3,1,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_37 : ¬CarrySurvives (![3,1,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_38 : ¬CarrySurvives (![3,1,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_39 : ¬CarrySurvives (![-2,3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_36

  · simpa [signedStep] using carry_reject_37

  · simpa [signedStep] using carry_reject_38

theorem carry_reject_40 : ¬CarrySurvives (![3,1,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_41 : ¬CarrySurvives (![3,1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_42 : ¬CarrySurvives (![3,1,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_43 : ¬CarrySurvives (![-2,3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_40

  · simpa [signedStep] using carry_reject_41

  · simpa [signedStep] using carry_reject_42

theorem carry_reject_44 : ¬CarrySurvives (![-2,-2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_39

  · simpa [signedStep] using carry_reject_43

theorem carry_reject_45 : ¬CarrySurvives (![3,2,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_46 : ¬CarrySurvives (![3,2,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_47 : ¬CarrySurvives (![3,2,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_48 : ¬CarrySurvives (![-2,3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_45

  · simpa [signedStep] using carry_reject_46

  · simpa [signedStep] using carry_reject_47

theorem carry_reject_49 : ¬CarrySurvives (![-2,-2,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_48

theorem carry_reject_50 : ¬CarrySurvives (![-2,-2,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_51 : ¬CarrySurvives (![1,-2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_44

  · simpa [signedStep] using carry_reject_49

  · simpa [signedStep] using carry_reject_50

theorem carry_reject_52 : ¬CarrySurvives (![4,0,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_53 : ¬CarrySurvives (![4,0,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_54 : ¬CarrySurvives (![4,0,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_55 : ¬CarrySurvives (![-2,4,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_52

  · simpa [signedStep] using carry_reject_53

  · simpa [signedStep] using carry_reject_54

theorem carry_reject_56 : ¬CarrySurvives (![4,0,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_57 : ¬CarrySurvives (![4,0,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_58 : ¬CarrySurvives (![4,0,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_59 : ¬CarrySurvives (![-2,4,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_56

  · simpa [signedStep] using carry_reject_57

  · simpa [signedStep] using carry_reject_58

theorem carry_reject_60 : ¬CarrySurvives (![-2,-2,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_55

  · simpa [signedStep] using carry_reject_59

theorem carry_reject_61 : ¬CarrySurvives (![4,1,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_62 : ¬CarrySurvives (![4,1,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_63 : ¬CarrySurvives (![4,1,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_64 : ¬CarrySurvives (![-2,4,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_61

  · simpa [signedStep] using carry_reject_62

  · simpa [signedStep] using carry_reject_63

theorem carry_reject_65 : ¬CarrySurvives (![-2,-2,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_64

theorem carry_reject_66 : ¬CarrySurvives (![-2,-2,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_67 : ¬CarrySurvives (![1,-2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_60

  · simpa [signedStep] using carry_reject_65

  · simpa [signedStep] using carry_reject_66

theorem carry_reject_68 : ¬CarrySurvives (![1,1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_51

  · simpa [signedStep] using carry_reject_67

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_69 : ¬CarrySurvives (![2,1,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_70 : ¬CarrySurvives (![-4,0,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_71 : ¬CarrySurvives (![-4,0,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_72 : ¬CarrySurvives (![-4,0,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_73 : ¬CarrySurvives (![1,-4,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_70

  · simpa [signedStep] using carry_reject_71

  · simpa [signedStep] using carry_reject_72

theorem carry_reject_74 : ¬CarrySurvives (![2,1,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_73

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_75 : ¬CarrySurvives (![-4,1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_76 : ¬CarrySurvives (![-4,1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_77 : ¬CarrySurvives (![-4,1,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_78 : ¬CarrySurvives (![1,-4,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_75

  · simpa [signedStep] using carry_reject_76

  · simpa [signedStep] using carry_reject_77

theorem carry_reject_79 : ¬CarrySurvives (![-4,1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_80 : ¬CarrySurvives (![-4,1,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_81 : ¬CarrySurvives (![-4,1,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_82 : ¬CarrySurvives (![1,-4,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_79

  · simpa [signedStep] using carry_reject_80

  · simpa [signedStep] using carry_reject_81

theorem carry_reject_83 : ¬CarrySurvives (![2,1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_78

  · simpa [signedStep] using carry_reject_82

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_84 : ¬CarrySurvives (![-1,2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_69

  · simpa [signedStep] using carry_reject_74

  · simpa [signedStep] using carry_reject_83

theorem carry_reject_85 : ¬CarrySurvives (![2,1,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_86 : ¬CarrySurvives (![2,1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_7

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_87 : ¬CarrySurvives (![2,1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_16

  · simpa [signedStep] using carry_reject_20

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_88 : ¬CarrySurvives (![-1,2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_85

  · simpa [signedStep] using carry_reject_86

  · simpa [signedStep] using carry_reject_87

theorem carry_reject_89 : ¬CarrySurvives (![-2,-1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_84

  · simpa [signedStep] using carry_reject_88

theorem carry_reject_90 : ¬CarrySurvives (![2,2,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_91 : ¬CarrySurvives (![-4,-1,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_92 : ¬CarrySurvives (![-4,-1,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_93 : ¬CarrySurvives (![-4,-1,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_94 : ¬CarrySurvives (![2,-4,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_91

  · simpa [signedStep] using carry_reject_92

  · simpa [signedStep] using carry_reject_93

theorem carry_reject_95 : ¬CarrySurvives (![2,2,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_94

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_96 : ¬CarrySurvives (![-4,0,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_97 : ¬CarrySurvives (![-4,0,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_98 : ¬CarrySurvives (![-4,0,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_99 : ¬CarrySurvives (![2,-4,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_96

  · simpa [signedStep] using carry_reject_97

  · simpa [signedStep] using carry_reject_98

theorem carry_reject_100 : ¬CarrySurvives (![-4,0,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_101 : ¬CarrySurvives (![2,-4,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_71

  · simpa [signedStep] using carry_reject_72

  · simpa [signedStep] using carry_reject_100

theorem carry_reject_102 : ¬CarrySurvives (![2,2,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_99

  · simpa [signedStep] using carry_reject_101

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_103 : ¬CarrySurvives (![-1,2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_90

  · simpa [signedStep] using carry_reject_95

  · simpa [signedStep] using carry_reject_102

theorem carry_reject_104 : ¬CarrySurvives (![-2,-1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_103

theorem carry_reject_105 : ¬CarrySurvives (![-2,-1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_106 : ¬CarrySurvives (![1,-2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_89

  · simpa [signedStep] using carry_reject_104

  · simpa [signedStep] using carry_reject_105

theorem carry_reject_107 : ¬CarrySurvives (![3,0,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_108 : ¬CarrySurvives (![3,0,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_109 : ¬CarrySurvives (![3,0,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_110 : ¬CarrySurvives (![-1,3,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_107

  · simpa [signedStep] using carry_reject_108

  · simpa [signedStep] using carry_reject_109

theorem carry_reject_111 : ¬CarrySurvives (![3,0,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_112 : ¬CarrySurvives (![3,0,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_113 : ¬CarrySurvives (![3,0,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_114 : ¬CarrySurvives (![-1,3,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_111

  · simpa [signedStep] using carry_reject_112

  · simpa [signedStep] using carry_reject_113

theorem carry_reject_115 : ¬CarrySurvives (![-2,-1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_110

  · simpa [signedStep] using carry_reject_114

theorem carry_reject_116 : ¬CarrySurvives (![3,1,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_117 : ¬CarrySurvives (![-1,3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_37

  · simpa [signedStep] using carry_reject_38

  · simpa [signedStep] using carry_reject_116

theorem carry_reject_118 : ¬CarrySurvives (![-2,-1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_117

theorem carry_reject_119 : ¬CarrySurvives (![-2,-1,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_120 : ¬CarrySurvives (![1,-2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_115

  · simpa [signedStep] using carry_reject_118

  · simpa [signedStep] using carry_reject_119

theorem carry_reject_121 : ¬CarrySurvives (![4,-1,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_122 : ¬CarrySurvives (![4,-1,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_123 : ¬CarrySurvives (![4,-1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_124 : ¬CarrySurvives (![-1,4,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_121

  · simpa [signedStep] using carry_reject_122

  · simpa [signedStep] using carry_reject_123

theorem carry_reject_125 : ¬CarrySurvives (![4,-1,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_126 : ¬CarrySurvives (![4,-1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_127 : ¬CarrySurvives (![4,-1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_128 : ¬CarrySurvives (![-1,4,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_125

  · simpa [signedStep] using carry_reject_126

  · simpa [signedStep] using carry_reject_127

theorem carry_reject_129 : ¬CarrySurvives (![-2,-1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_124

  · simpa [signedStep] using carry_reject_128

theorem carry_reject_130 : ¬CarrySurvives (![4,0,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_131 : ¬CarrySurvives (![-1,4,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_53

  · simpa [signedStep] using carry_reject_54

  · simpa [signedStep] using carry_reject_130

theorem carry_reject_132 : ¬CarrySurvives (![-2,-1,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_131

theorem carry_reject_133 : ¬CarrySurvives (![-2,-1,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_134 : ¬CarrySurvives (![1,-2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_129

  · simpa [signedStep] using carry_reject_132

  · simpa [signedStep] using carry_reject_133

theorem carry_reject_135 : ¬CarrySurvives (![1,1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_106

  · simpa [signedStep] using carry_reject_120

  · simpa [signedStep] using carry_reject_134

theorem carry_reject_136 : ¬CarrySurvives (![-4,1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_137 : ¬CarrySurvives (![-4,1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_138 : ¬CarrySurvives (![-4,1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_139 : ¬CarrySurvives (![1,-4,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_136

  · simpa [signedStep] using carry_reject_137

  · simpa [signedStep] using carry_reject_138

theorem carry_reject_140 : ¬CarrySurvives (![1,1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_139

  · simpa [signedStep] using carry_reject_78

  · simpa [signedStep] using carry_reject_82

theorem carry_reject_141 : ¬CarrySurvives (![-4,2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_142 : ¬CarrySurvives (![-4,2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_143 : ¬CarrySurvives (![-4,2,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_144 : ¬CarrySurvives (![1,-4,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_141

  · simpa [signedStep] using carry_reject_142

  · simpa [signedStep] using carry_reject_143

theorem carry_reject_145 : ¬CarrySurvives (![-4,2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_146 : ¬CarrySurvives (![-4,2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_147 : ¬CarrySurvives (![-4,2,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_148 : ¬CarrySurvives (![1,-4,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_145

  · simpa [signedStep] using carry_reject_146

  · simpa [signedStep] using carry_reject_147

theorem carry_reject_149 : ¬CarrySurvives (![-4,2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_150 : ¬CarrySurvives (![-4,2,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_151 : ¬CarrySurvives (![-4,2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_152 : ¬CarrySurvives (![1,-4,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_149

  · simpa [signedStep] using carry_reject_150

  · simpa [signedStep] using carry_reject_151

theorem carry_reject_153 : ¬CarrySurvives (![1,1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_144

  · simpa [signedStep] using carry_reject_148

  · simpa [signedStep] using carry_reject_152

theorem carry_reject_154 : ¬CarrySurvives (![-4,3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_155 : ¬CarrySurvives (![-4,3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_156 : ¬CarrySurvives (![-4,3,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_157 : ¬CarrySurvives (![1,-4,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_154

  · simpa [signedStep] using carry_reject_155

  · simpa [signedStep] using carry_reject_156

theorem carry_reject_158 : ¬CarrySurvives (![-4,3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_159 : ¬CarrySurvives (![-4,3,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_160 : ¬CarrySurvives (![-4,3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_161 : ¬CarrySurvives (![1,-4,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_158

  · simpa [signedStep] using carry_reject_159

  · simpa [signedStep] using carry_reject_160

theorem carry_reject_162 : ¬CarrySurvives (![-4,3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_163 : ¬CarrySurvives (![-4,3,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_164 : ¬CarrySurvives (![-4,3,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_165 : ¬CarrySurvives (![1,-4,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_162

  · simpa [signedStep] using carry_reject_163

  · simpa [signedStep] using carry_reject_164

theorem carry_reject_166 : ¬CarrySurvives (![1,1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_157

  · simpa [signedStep] using carry_reject_161

  · simpa [signedStep] using carry_reject_165

theorem carry_reject_167 : ¬CarrySurvives (![0,1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_140

  · simpa [signedStep] using carry_reject_153

  · simpa [signedStep] using carry_reject_166

theorem carry_reject_168 : ¬CarrySurvives (![-3,2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_169 : ¬CarrySurvives (![-3,2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_170 : ¬CarrySurvives (![-3,2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_171 : ¬CarrySurvives (![1,-3,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_168

  · simpa [signedStep] using carry_reject_169

  · simpa [signedStep] using carry_reject_170

theorem carry_reject_172 : ¬CarrySurvives (![-3,2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_173 : ¬CarrySurvives (![-3,2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_174 : ¬CarrySurvives (![-3,2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_175 : ¬CarrySurvives (![1,-3,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_172

  · simpa [signedStep] using carry_reject_173

  · simpa [signedStep] using carry_reject_174

theorem carry_reject_176 : ¬CarrySurvives (![-3,2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_177 : ¬CarrySurvives (![-3,2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_178 : ¬CarrySurvives (![-3,2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_179 : ¬CarrySurvives (![1,-3,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_176

  · simpa [signedStep] using carry_reject_177

  · simpa [signedStep] using carry_reject_178

theorem carry_reject_180 : ¬CarrySurvives (![1,1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_171

  · simpa [signedStep] using carry_reject_175

  · simpa [signedStep] using carry_reject_179

theorem carry_reject_181 : ¬CarrySurvives (![0,1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_21

  · simpa [signedStep] using carry_reject_34

  · simpa [signedStep] using carry_reject_180

theorem carry_reject_182 : ¬CarrySurvives (![-2,0,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_167

  · simpa [signedStep] using carry_reject_181

theorem carry_reject_183 : ¬CarrySurvives (![-4,0,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_184 : ¬CarrySurvives (![-4,0,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_185 : ¬CarrySurvives (![2,-4,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_183

  · simpa [signedStep] using carry_reject_184

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_186 : ¬CarrySurvives (![1,2,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_185

  · simpa [signedStep] using carry_reject_99

  · simpa [signedStep] using carry_reject_101

theorem carry_reject_187 : ¬CarrySurvives (![-4,1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_188 : ¬CarrySurvives (![-4,1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_189 : ¬CarrySurvives (![2,-4,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_187

  · simpa [signedStep] using carry_reject_188

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_190 : ¬CarrySurvives (![-4,1,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_191 : ¬CarrySurvives (![2,-4,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_137

  · simpa [signedStep] using carry_reject_138

  · simpa [signedStep] using carry_reject_190

theorem carry_reject_192 : ¬CarrySurvives (![-4,1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_193 : ¬CarrySurvives (![2,-4,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_76

  · simpa [signedStep] using carry_reject_77

  · simpa [signedStep] using carry_reject_192

theorem carry_reject_194 : ¬CarrySurvives (![1,2,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_189

  · simpa [signedStep] using carry_reject_191

  · simpa [signedStep] using carry_reject_193

theorem carry_reject_195 : ¬CarrySurvives (![-4,2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_196 : ¬CarrySurvives (![-4,2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_197 : ¬CarrySurvives (![2,-4,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_195

  · simpa [signedStep] using carry_reject_196

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_198 : ¬CarrySurvives (![-4,2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_199 : ¬CarrySurvives (![2,-4,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_142

  · simpa [signedStep] using carry_reject_143

  · simpa [signedStep] using carry_reject_198

theorem carry_reject_200 : ¬CarrySurvives (![-4,2,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_201 : ¬CarrySurvives (![2,-4,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_146

  · simpa [signedStep] using carry_reject_147

  · simpa [signedStep] using carry_reject_200

theorem carry_reject_202 : ¬CarrySurvives (![1,2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_197

  · simpa [signedStep] using carry_reject_199

  · simpa [signedStep] using carry_reject_201

theorem carry_reject_203 : ¬CarrySurvives (![0,1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_186

  · simpa [signedStep] using carry_reject_194

  · simpa [signedStep] using carry_reject_202

theorem carry_reject_204 : ¬CarrySurvives (![-2,0,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_203

theorem carry_reject_205 : ¬CarrySurvives (![-2,0,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_206 : ¬CarrySurvives (![1,-2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_182

  · simpa [signedStep] using carry_reject_204

  · simpa [signedStep] using carry_reject_205

theorem carry_reject_207 : ¬CarrySurvives (![-4,1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_208 : ¬CarrySurvives (![0,-4,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_207

  · simpa [signedStep] using carry_reject_79

  · simpa [signedStep] using carry_reject_80

theorem carry_reject_209 : ¬CarrySurvives (![2,0,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_208

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_210 : ¬CarrySurvives (![-4,2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_211 : ¬CarrySurvives (![0,-4,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_210

  · simpa [signedStep] using carry_reject_149

  · simpa [signedStep] using carry_reject_150

theorem carry_reject_212 : ¬CarrySurvives (![-4,2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_213 : ¬CarrySurvives (![-4,2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_214 : ¬CarrySurvives (![-4,2,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_215 : ¬CarrySurvives (![0,-4,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_212

  · simpa [signedStep] using carry_reject_213

  · simpa [signedStep] using carry_reject_214

theorem carry_reject_216 : ¬CarrySurvives (![2,0,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_211

  · simpa [signedStep] using carry_reject_215

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_217 : ¬CarrySurvives (![-4,3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_218 : ¬CarrySurvives (![0,-4,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_217

  · simpa [signedStep] using carry_reject_162

  · simpa [signedStep] using carry_reject_163

theorem carry_reject_219 : ¬CarrySurvives (![-4,3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_220 : ¬CarrySurvives (![-4,3,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_221 : ¬CarrySurvives (![-4,3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_222 : ¬CarrySurvives (![0,-4,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_219

  · simpa [signedStep] using carry_reject_220

  · simpa [signedStep] using carry_reject_221

theorem carry_reject_223 : ¬CarrySurvives (![-4,3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_224 : ¬CarrySurvives (![-4,3,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_225 : ¬CarrySurvives (![-4,3,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_226 : ¬CarrySurvives (![0,-4,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_223

  · simpa [signedStep] using carry_reject_224

  · simpa [signedStep] using carry_reject_225

theorem carry_reject_227 : ¬CarrySurvives (![2,0,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_218

  · simpa [signedStep] using carry_reject_222

  · simpa [signedStep] using carry_reject_226

theorem carry_reject_228 : ¬CarrySurvives (![0,2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_209

  · simpa [signedStep] using carry_reject_216

  · simpa [signedStep] using carry_reject_227

theorem carry_reject_229 : ¬CarrySurvives (![4,-2,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_230 : ¬CarrySurvives (![4,-2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_231 : ¬CarrySurvives (![4,-2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_232 : ¬CarrySurvives (![0,4,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_229

  · simpa [signedStep] using carry_reject_230

  · simpa [signedStep] using carry_reject_231

theorem carry_reject_233 : ¬CarrySurvives (![-3,0,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_232

theorem carry_reject_234 : ¬CarrySurvives (![0,-3,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_233

  · simpa [signedStep] using carry_reject_17

  · simpa [signedStep] using carry_reject_18

theorem carry_reject_235 : ¬CarrySurvives (![2,0,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_234

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_236 : ¬CarrySurvives (![3,-2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_237 : ¬CarrySurvives (![-2,-4,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_238 : ¬CarrySurvives (![3,-2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_237

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_239 : ¬CarrySurvives (![1,3,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_236

  · simpa [signedStep] using carry_reject_238

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_240 : ¬CarrySurvives (![-3,1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_239

theorem carry_reject_241 : ¬CarrySurvives (![0,-3,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_240

  · simpa [signedStep] using carry_reject_30

  · simpa [signedStep] using carry_reject_31

theorem carry_reject_242 : ¬CarrySurvives (![4,-3,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_243 : ¬CarrySurvives (![4,-3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_244 : ¬CarrySurvives (![1,4,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_242

  · simpa [signedStep] using carry_reject_243

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_245 : ¬CarrySurvives (![-3,1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_244

theorem carry_reject_246 : ¬CarrySurvives (![-3,1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_247 : ¬CarrySurvives (![-3,1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_248 : ¬CarrySurvives (![0,-3,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_245

  · simpa [signedStep] using carry_reject_246

  · simpa [signedStep] using carry_reject_247

theorem carry_reject_249 : ¬CarrySurvives (![2,0,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_241

  · simpa [signedStep] using carry_reject_248

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_250 : ¬CarrySurvives (![2,2,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_251 : ¬CarrySurvives (![-3,2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_250

theorem carry_reject_252 : ¬CarrySurvives (![0,-3,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_251

  · simpa [signedStep] using carry_reject_176

  · simpa [signedStep] using carry_reject_177

theorem carry_reject_253 : ¬CarrySurvives (![2,3,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_254 : ¬CarrySurvives (![-3,2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_253

theorem carry_reject_255 : ¬CarrySurvives (![-3,2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_256 : ¬CarrySurvives (![-3,2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_257 : ¬CarrySurvives (![0,-3,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_254

  · simpa [signedStep] using carry_reject_255

  · simpa [signedStep] using carry_reject_256

theorem carry_reject_258 : ¬CarrySurvives (![2,4,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_259 : ¬CarrySurvives (![-3,2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_258

theorem carry_reject_260 : ¬CarrySurvives (![-3,2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_261 : ¬CarrySurvives (![-3,2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_262 : ¬CarrySurvives (![0,-3,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_259

  · simpa [signedStep] using carry_reject_260

  · simpa [signedStep] using carry_reject_261

theorem carry_reject_263 : ¬CarrySurvives (![2,0,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_252

  · simpa [signedStep] using carry_reject_257

  · simpa [signedStep] using carry_reject_262

theorem carry_reject_264 : ¬CarrySurvives (![0,2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_235

  · simpa [signedStep] using carry_reject_249

  · simpa [signedStep] using carry_reject_263

theorem carry_reject_265 : ¬CarrySurvives (![-2,0,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_228

  · simpa [signedStep] using carry_reject_264

theorem carry_reject_266 : ¬CarrySurvives (![-4,2,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_267 : ¬CarrySurvives (![1,-4,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_213

  · simpa [signedStep] using carry_reject_214

  · simpa [signedStep] using carry_reject_266

theorem carry_reject_268 : ¬CarrySurvives (![2,1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_148

  · simpa [signedStep] using carry_reject_152

  · simpa [signedStep] using carry_reject_267

theorem carry_reject_269 : ¬CarrySurvives (![0,2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_74

  · simpa [signedStep] using carry_reject_83

  · simpa [signedStep] using carry_reject_268

theorem carry_reject_270 : ¬CarrySurvives (![-2,0,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_269

theorem carry_reject_271 : ¬CarrySurvives (![-2,0,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_272 : ¬CarrySurvives (![1,-2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_265

  · simpa [signedStep] using carry_reject_270

  · simpa [signedStep] using carry_reject_271

theorem carry_reject_273 : ¬CarrySurvives (![3,-1,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_274 : ¬CarrySurvives (![3,-1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_275 : ¬CarrySurvives (![-1,-4,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_223

  · simpa [signedStep] using carry_reject_224

theorem carry_reject_276 : ¬CarrySurvives (![3,-1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_275

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_277 : ¬CarrySurvives (![0,3,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_273

  · simpa [signedStep] using carry_reject_274

  · simpa [signedStep] using carry_reject_276

theorem carry_reject_278 : ¬CarrySurvives (![3,-1,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_279 : ¬CarrySurvives (![3,-1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_280 : ¬CarrySurvives (![-1,-3,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_259

  · simpa [signedStep] using carry_reject_260

theorem carry_reject_281 : ¬CarrySurvives (![3,-1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_280

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_282 : ¬CarrySurvives (![0,3,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_278

  · simpa [signedStep] using carry_reject_279

  · simpa [signedStep] using carry_reject_281

theorem carry_reject_283 : ¬CarrySurvives (![-2,0,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_277

  · simpa [signedStep] using carry_reject_282

theorem carry_reject_284 : ¬CarrySurvives (![3,0,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_215

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_285 : ¬CarrySurvives (![0,3,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_108

  · simpa [signedStep] using carry_reject_109

  · simpa [signedStep] using carry_reject_284

theorem carry_reject_286 : ¬CarrySurvives (![-2,0,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_285

theorem carry_reject_287 : ¬CarrySurvives (![-2,0,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_288 : ¬CarrySurvives (![1,-2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_283

  · simpa [signedStep] using carry_reject_286

  · simpa [signedStep] using carry_reject_287

theorem carry_reject_289 : ¬CarrySurvives (![1,1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_206

  · simpa [signedStep] using carry_reject_272

  · simpa [signedStep] using carry_reject_288

theorem carry_reject_290 : ¬CarrySurvives (![-1,1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_68

  · simpa [signedStep] using carry_reject_135

  · simpa [signedStep] using carry_reject_289

theorem carry_reject_291 : ¬CarrySurvives (![-3,1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_292 : ¬CarrySurvives (![-3,1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_293 : ¬CarrySurvives (![-3,1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_294 : ¬CarrySurvives (![1,-3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_291

  · simpa [signedStep] using carry_reject_292

  · simpa [signedStep] using carry_reject_293

theorem carry_reject_295 : ¬CarrySurvives (![0,1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_294

  · simpa [signedStep] using carry_reject_25

  · simpa [signedStep] using carry_reject_29

theorem carry_reject_296 : ¬CarrySurvives (![-3,2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_297 : ¬CarrySurvives (![-3,2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_298 : ¬CarrySurvives (![-3,2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_299 : ¬CarrySurvives (![1,-3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_296

  · simpa [signedStep] using carry_reject_297

  · simpa [signedStep] using carry_reject_298

theorem carry_reject_300 : ¬CarrySurvives (![0,1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_299

  · simpa [signedStep] using carry_reject_171

  · simpa [signedStep] using carry_reject_175

theorem carry_reject_301 : ¬CarrySurvives (![-3,3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_302 : ¬CarrySurvives (![-3,3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_303 : ¬CarrySurvives (![-3,3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_304 : ¬CarrySurvives (![1,-3,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_301

  · simpa [signedStep] using carry_reject_302

  · simpa [signedStep] using carry_reject_303

theorem carry_reject_305 : ¬CarrySurvives (![-3,3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_306 : ¬CarrySurvives (![-3,3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_307 : ¬CarrySurvives (![-3,3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_308 : ¬CarrySurvives (![1,-3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_305

  · simpa [signedStep] using carry_reject_306

  · simpa [signedStep] using carry_reject_307

theorem carry_reject_309 : ¬CarrySurvives (![-3,3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_310 : ¬CarrySurvives (![-3,3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_311 : ¬CarrySurvives (![-3,3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_312 : ¬CarrySurvives (![1,-3,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_309

  · simpa [signedStep] using carry_reject_310

  · simpa [signedStep] using carry_reject_311

theorem carry_reject_313 : ¬CarrySurvives (![0,1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_304

  · simpa [signedStep] using carry_reject_308

  · simpa [signedStep] using carry_reject_312

theorem carry_reject_314 : ¬CarrySurvives (![0,0,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_295

  · simpa [signedStep] using carry_reject_300

  · simpa [signedStep] using carry_reject_313

theorem carry_reject_315 : ¬CarrySurvives (![-4,1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_316 : ¬CarrySurvives (![2,-4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_315

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_317 : ¬CarrySurvives (![0,2,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_316

  · simpa [signedStep] using carry_reject_189

  · simpa [signedStep] using carry_reject_191

theorem carry_reject_318 : ¬CarrySurvives (![-4,2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_319 : ¬CarrySurvives (![2,-4,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_318

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_320 : ¬CarrySurvives (![0,2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_319

  · simpa [signedStep] using carry_reject_197

  · simpa [signedStep] using carry_reject_199

theorem carry_reject_321 : ¬CarrySurvives (![-4,3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_322 : ¬CarrySurvives (![2,-4,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_321

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_323 : ¬CarrySurvives (![-4,3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_324 : ¬CarrySurvives (![-4,3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_325 : ¬CarrySurvives (![2,-4,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_323

  · simpa [signedStep] using carry_reject_324

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_326 : ¬CarrySurvives (![-4,3,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_327 : ¬CarrySurvives (![2,-4,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_155

  · simpa [signedStep] using carry_reject_156

  · simpa [signedStep] using carry_reject_326

theorem carry_reject_328 : ¬CarrySurvives (![0,2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_322

  · simpa [signedStep] using carry_reject_325

  · simpa [signedStep] using carry_reject_327

theorem carry_reject_329 : ¬CarrySurvives (![0,0,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_317

  · simpa [signedStep] using carry_reject_320

  · simpa [signedStep] using carry_reject_328

theorem carry_reject_330 : ¬CarrySurvives (![-3,0,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_331 : ¬CarrySurvives (![2,-3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_330

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_332 : ¬CarrySurvives (![-3,0,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_333 : ¬CarrySurvives (![-3,0,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_334 : ¬CarrySurvives (![2,-3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_332

  · simpa [signedStep] using carry_reject_333

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_335 : ¬CarrySurvives (![-3,0,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_336 : ¬CarrySurvives (![2,-3,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_10

  · simpa [signedStep] using carry_reject_11

  · simpa [signedStep] using carry_reject_335

theorem carry_reject_337 : ¬CarrySurvives (![0,2,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_331

  · simpa [signedStep] using carry_reject_334

  · simpa [signedStep] using carry_reject_336

theorem carry_reject_338 : ¬CarrySurvives (![-3,1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_339 : ¬CarrySurvives (![2,-3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_338

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_340 : ¬CarrySurvives (![2,-3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_292

  · simpa [signedStep] using carry_reject_293

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_341 : ¬CarrySurvives (![-3,1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_342 : ¬CarrySurvives (![2,-3,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_23

  · simpa [signedStep] using carry_reject_24

  · simpa [signedStep] using carry_reject_341

theorem carry_reject_343 : ¬CarrySurvives (![0,2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_339

  · simpa [signedStep] using carry_reject_340

  · simpa [signedStep] using carry_reject_342

theorem carry_reject_344 : ¬CarrySurvives (![-3,2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_345 : ¬CarrySurvives (![2,-3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_344

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_346 : ¬CarrySurvives (![2,-3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_297

  · simpa [signedStep] using carry_reject_298

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_347 : ¬CarrySurvives (![-3,2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_348 : ¬CarrySurvives (![2,-3,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_169

  · simpa [signedStep] using carry_reject_170

  · simpa [signedStep] using carry_reject_347

theorem carry_reject_349 : ¬CarrySurvives (![0,2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_345

  · simpa [signedStep] using carry_reject_346

  · simpa [signedStep] using carry_reject_348

theorem carry_reject_350 : ¬CarrySurvives (![0,0,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_337

  · simpa [signedStep] using carry_reject_343

  · simpa [signedStep] using carry_reject_349

theorem carry_reject_351 : ¬CarrySurvives (![-2,0,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_329

  · simpa [signedStep] using carry_reject_350

theorem carry_reject_352 : ¬CarrySurvives (![3,-4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_353 : ¬CarrySurvives (![3,-4,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_354 : ¬CarrySurvives (![3,-4,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_184

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_355 : ¬CarrySurvives (![0,3,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_352

  · simpa [signedStep] using carry_reject_353

  · simpa [signedStep] using carry_reject_354

theorem carry_reject_356 : ¬CarrySurvives (![3,-4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_357 : ¬CarrySurvives (![3,-4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_358 : ¬CarrySurvives (![3,-4,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_188

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_359 : ¬CarrySurvives (![0,3,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_356

  · simpa [signedStep] using carry_reject_357

  · simpa [signedStep] using carry_reject_358

theorem carry_reject_360 : ¬CarrySurvives (![3,-4,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_361 : ¬CarrySurvives (![3,-4,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_362 : ¬CarrySurvives (![3,-4,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_196

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_363 : ¬CarrySurvives (![0,3,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_360

  · simpa [signedStep] using carry_reject_361

  · simpa [signedStep] using carry_reject_362

theorem carry_reject_364 : ¬CarrySurvives (![0,0,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_355

  · simpa [signedStep] using carry_reject_359

  · simpa [signedStep] using carry_reject_363

theorem carry_reject_365 : ¬CarrySurvives (![-2,0,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_364

theorem carry_reject_366 : ¬CarrySurvives (![-2,0,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_367 : ¬CarrySurvives (![1,-2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_351

  · simpa [signedStep] using carry_reject_365

  · simpa [signedStep] using carry_reject_366

theorem carry_reject_368 : ¬CarrySurvives (![0,1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_367

  · simpa [signedStep] using carry_reject_206

  · simpa [signedStep] using carry_reject_272

theorem carry_reject_369 : ¬CarrySurvives (![2,-4,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_370 : ¬CarrySurvives (![-1,2,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_369

  · simpa [signedStep] using carry_reject_322

  · simpa [signedStep] using carry_reject_325

theorem carry_reject_371 : ¬CarrySurvives (![2,-4,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_372 : ¬CarrySurvives (![-4,4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_373 : ¬CarrySurvives (![2,-4,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_372

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_374 : ¬CarrySurvives (![-4,4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_375 : ¬CarrySurvives (![-4,4,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_376 : ¬CarrySurvives (![2,-4,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_374

  · simpa [signedStep] using carry_reject_375

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_377 : ¬CarrySurvives (![-1,2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_371

  · simpa [signedStep] using carry_reject_373

  · simpa [signedStep] using carry_reject_376

theorem carry_reject_378 : ¬CarrySurvives (![1,-1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_370

  · simpa [signedStep] using carry_reject_377

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_379 : ¬CarrySurvives (![2,-3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_380 : ¬CarrySurvives (![-1,2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_379

  · simpa [signedStep] using carry_reject_345

  · simpa [signedStep] using carry_reject_346

theorem carry_reject_381 : ¬CarrySurvives (![2,-3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_382 : ¬CarrySurvives (![-3,3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_383 : ¬CarrySurvives (![2,-3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_382

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_384 : ¬CarrySurvives (![2,-3,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_302

  · simpa [signedStep] using carry_reject_303

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_385 : ¬CarrySurvives (![-1,2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_381

  · simpa [signedStep] using carry_reject_383

  · simpa [signedStep] using carry_reject_384

theorem carry_reject_386 : ¬CarrySurvives (![-3,4,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_387 : ¬CarrySurvives (![2,-3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_386

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_388 : ¬CarrySurvives (![-3,4,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_389 : ¬CarrySurvives (![-3,4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_390 : ¬CarrySurvives (![2,-3,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_388

  · simpa [signedStep] using carry_reject_389

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_391 : ¬CarrySurvives (![-1,2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_387

  · simpa [signedStep] using carry_reject_390

theorem carry_reject_392 : ¬CarrySurvives (![1,-1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_380

  · simpa [signedStep] using carry_reject_385

  · simpa [signedStep] using carry_reject_391

theorem carry_reject_393 : ¬CarrySurvives (![-2,1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_378

  · simpa [signedStep] using carry_reject_392

theorem carry_reject_394 : ¬CarrySurvives (![3,-4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_395 : ¬CarrySurvives (![-1,3,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_394

  · simpa [signedStep] using carry_reject_360

  · simpa [signedStep] using carry_reject_361

theorem carry_reject_396 : ¬CarrySurvives (![3,-4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_397 : ¬CarrySurvives (![3,-4,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_398 : ¬CarrySurvives (![3,-4,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_399 : ¬CarrySurvives (![-1,3,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_396

  · simpa [signedStep] using carry_reject_397

  · simpa [signedStep] using carry_reject_398

theorem carry_reject_400 : ¬CarrySurvives (![3,-4,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_401 : ¬CarrySurvives (![3,-4,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_402 : ¬CarrySurvives (![-1,3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_400

  · simpa [signedStep] using carry_reject_401

theorem carry_reject_403 : ¬CarrySurvives (![1,-1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_395

  · simpa [signedStep] using carry_reject_399

  · simpa [signedStep] using carry_reject_402

theorem carry_reject_404 : ¬CarrySurvives (![-2,1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_403

theorem carry_reject_405 : ¬CarrySurvives (![-2,1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_406 : ¬CarrySurvives (![1,-2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_393

  · simpa [signedStep] using carry_reject_404

  · simpa [signedStep] using carry_reject_405

theorem carry_reject_407 : ¬CarrySurvives (![-4,3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_408 : ¬CarrySurvives (![1,-4,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_407

  · simpa [signedStep] using carry_reject_323

  · simpa [signedStep] using carry_reject_324

theorem carry_reject_409 : ¬CarrySurvives (![0,1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_408

  · simpa [signedStep] using carry_reject_157

  · simpa [signedStep] using carry_reject_161

theorem carry_reject_410 : ¬CarrySurvives (![-4,4,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_411 : ¬CarrySurvives (![1,-4,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_410

  · simpa [signedStep] using carry_reject_374

  · simpa [signedStep] using carry_reject_375

theorem carry_reject_412 : ¬CarrySurvives (![-4,4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_413 : ¬CarrySurvives (![-4,4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_414 : ¬CarrySurvives (![-4,4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_415 : ¬CarrySurvives (![1,-4,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_412

  · simpa [signedStep] using carry_reject_413

  · simpa [signedStep] using carry_reject_414

theorem carry_reject_416 : ¬CarrySurvives (![-4,4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_417 : ¬CarrySurvives (![-4,4,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_418 : ¬CarrySurvives (![-4,4,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_419 : ¬CarrySurvives (![1,-4,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_416

  · simpa [signedStep] using carry_reject_417

  · simpa [signedStep] using carry_reject_418

theorem carry_reject_420 : ¬CarrySurvives (![0,1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_411

  · simpa [signedStep] using carry_reject_415

  · simpa [signedStep] using carry_reject_419

theorem carry_reject_421 : ¬CarrySurvives (![1,0,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_409

  · simpa [signedStep] using carry_reject_420

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_422 : ¬CarrySurvives (![-3,4,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_423 : ¬CarrySurvives (![1,-3,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_422

  · simpa [signedStep] using carry_reject_388

  · simpa [signedStep] using carry_reject_389

theorem carry_reject_424 : ¬CarrySurvives (![-3,4,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_425 : ¬CarrySurvives (![-3,4,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_426 : ¬CarrySurvives (![-3,4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_427 : ¬CarrySurvives (![1,-3,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_424

  · simpa [signedStep] using carry_reject_425

  · simpa [signedStep] using carry_reject_426

theorem carry_reject_428 : ¬CarrySurvives (![-3,4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_429 : ¬CarrySurvives (![-3,4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_430 : ¬CarrySurvives (![-3,4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_431 : ¬CarrySurvives (![1,-3,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_428

  · simpa [signedStep] using carry_reject_429

  · simpa [signedStep] using carry_reject_430

theorem carry_reject_432 : ¬CarrySurvives (![0,1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_423

  · simpa [signedStep] using carry_reject_427

  · simpa [signedStep] using carry_reject_431

theorem carry_reject_433 : ¬CarrySurvives (![1,0,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_300

  · simpa [signedStep] using carry_reject_313

  · simpa [signedStep] using carry_reject_432

theorem carry_reject_434 : ¬CarrySurvives (![-2,1,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_421

  · simpa [signedStep] using carry_reject_433

theorem carry_reject_435 : ¬CarrySurvives (![-4,4,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_436 : ¬CarrySurvives (![2,-4,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_413

  · simpa [signedStep] using carry_reject_414

  · simpa [signedStep] using carry_reject_435

theorem carry_reject_437 : ¬CarrySurvives (![0,2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_373

  · simpa [signedStep] using carry_reject_376

  · simpa [signedStep] using carry_reject_436

theorem carry_reject_438 : ¬CarrySurvives (![1,0,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_320

  · simpa [signedStep] using carry_reject_328

  · simpa [signedStep] using carry_reject_437

theorem carry_reject_439 : ¬CarrySurvives (![-2,1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_438

theorem carry_reject_440 : ¬CarrySurvives (![-2,1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_441 : ¬CarrySurvives (![1,-2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_434

  · simpa [signedStep] using carry_reject_439

  · simpa [signedStep] using carry_reject_440

theorem carry_reject_442 : ¬CarrySurvives (![-4,3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_443 : ¬CarrySurvives (![0,-4,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_442

  · simpa [signedStep] using carry_reject_158

  · simpa [signedStep] using carry_reject_159

theorem carry_reject_444 : ¬CarrySurvives (![1,0,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_443

  · simpa [signedStep] using carry_reject_218

  · simpa [signedStep] using carry_reject_222

theorem carry_reject_445 : ¬CarrySurvives (![-4,4,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_446 : ¬CarrySurvives (![0,-4,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_445

  · simpa [signedStep] using carry_reject_416

  · simpa [signedStep] using carry_reject_417

theorem carry_reject_447 : ¬CarrySurvives (![-4,4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_448 : ¬CarrySurvives (![-4,4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_449 : ¬CarrySurvives (![-4,4,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_450 : ¬CarrySurvives (![0,-4,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_447

  · simpa [signedStep] using carry_reject_448

  · simpa [signedStep] using carry_reject_449

theorem carry_reject_451 : ¬CarrySurvives (![-4,4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_452 : ¬CarrySurvives (![-4,4,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_453 : ¬CarrySurvives (![-4,4,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_454 : ¬CarrySurvives (![0,-4,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_451

  · simpa [signedStep] using carry_reject_452

  · simpa [signedStep] using carry_reject_453

theorem carry_reject_455 : ¬CarrySurvives (![1,0,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_446

  · simpa [signedStep] using carry_reject_450

  · simpa [signedStep] using carry_reject_454

theorem carry_reject_456 : ¬CarrySurvives (![1,1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_444

  · simpa [signedStep] using carry_reject_455

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_457 : ¬CarrySurvives (![2,1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_458 : ¬CarrySurvives (![-3,2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_457

theorem carry_reject_459 : ¬CarrySurvives (![0,-3,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_458

  · simpa [signedStep] using carry_reject_172

  · simpa [signedStep] using carry_reject_173

theorem carry_reject_460 : ¬CarrySurvives (![1,0,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_459

  · simpa [signedStep] using carry_reject_252

  · simpa [signedStep] using carry_reject_257

theorem carry_reject_461 : ¬CarrySurvives (![3,0,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_462 : ¬CarrySurvives (![-3,3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_461

theorem carry_reject_463 : ¬CarrySurvives (![0,-3,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_462

  · simpa [signedStep] using carry_reject_309

  · simpa [signedStep] using carry_reject_310

theorem carry_reject_464 : ¬CarrySurvives (![3,1,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_465 : ¬CarrySurvives (![-3,3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_464

theorem carry_reject_466 : ¬CarrySurvives (![-3,3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_467 : ¬CarrySurvives (![-3,3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_468 : ¬CarrySurvives (![0,-3,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_465

  · simpa [signedStep] using carry_reject_466

  · simpa [signedStep] using carry_reject_467

theorem carry_reject_469 : ¬CarrySurvives (![3,2,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_470 : ¬CarrySurvives (![-3,3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_469

theorem carry_reject_471 : ¬CarrySurvives (![-3,3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_472 : ¬CarrySurvives (![-3,3,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_473 : ¬CarrySurvives (![0,-3,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_470

  · simpa [signedStep] using carry_reject_471

  · simpa [signedStep] using carry_reject_472

theorem carry_reject_474 : ¬CarrySurvives (![1,0,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_463

  · simpa [signedStep] using carry_reject_468

  · simpa [signedStep] using carry_reject_473

theorem carry_reject_475 : ¬CarrySurvives (![4,-1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_476 : ¬CarrySurvives (![-3,4,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_475

theorem carry_reject_477 : ¬CarrySurvives (![0,-3,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_476

  · simpa [signedStep] using carry_reject_428

  · simpa [signedStep] using carry_reject_429

theorem carry_reject_478 : ¬CarrySurvives (![4,0,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_479 : ¬CarrySurvives (![-3,4,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_478

theorem carry_reject_480 : ¬CarrySurvives (![-3,4,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_481 : ¬CarrySurvives (![-3,4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_482 : ¬CarrySurvives (![0,-3,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_479

  · simpa [signedStep] using carry_reject_480

  · simpa [signedStep] using carry_reject_481

theorem carry_reject_483 : ¬CarrySurvives (![4,1,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_484 : ¬CarrySurvives (![-3,4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_483

theorem carry_reject_485 : ¬CarrySurvives (![-3,4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_486 : ¬CarrySurvives (![-3,4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_487 : ¬CarrySurvives (![0,-3,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_484

  · simpa [signedStep] using carry_reject_485

  · simpa [signedStep] using carry_reject_486

theorem carry_reject_488 : ¬CarrySurvives (![1,0,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_477

  · simpa [signedStep] using carry_reject_482

  · simpa [signedStep] using carry_reject_487

theorem carry_reject_489 : ¬CarrySurvives (![1,1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_460

  · simpa [signedStep] using carry_reject_474

  · simpa [signedStep] using carry_reject_488

theorem carry_reject_490 : ¬CarrySurvives (![-2,1,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_456

  · simpa [signedStep] using carry_reject_489

theorem carry_reject_491 : ¬CarrySurvives (![-4,4,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_492 : ¬CarrySurvives (![1,-4,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_448

  · simpa [signedStep] using carry_reject_449

  · simpa [signedStep] using carry_reject_491

theorem carry_reject_493 : ¬CarrySurvives (![1,1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_415

  · simpa [signedStep] using carry_reject_419

  · simpa [signedStep] using carry_reject_492

theorem carry_reject_494 : ¬CarrySurvives (![1,1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_153

  · simpa [signedStep] using carry_reject_166

  · simpa [signedStep] using carry_reject_493

theorem carry_reject_495 : ¬CarrySurvives (![-2,1,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_494

theorem carry_reject_496 : ¬CarrySurvives (![-2,1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_497 : ¬CarrySurvives (![1,-2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_490

  · simpa [signedStep] using carry_reject_495

  · simpa [signedStep] using carry_reject_496

theorem carry_reject_498 : ¬CarrySurvives (![0,1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_406

  · simpa [signedStep] using carry_reject_441

  · simpa [signedStep] using carry_reject_497

theorem carry_reject_499 : ¬CarrySurvives (![2,-2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_500 : ¬CarrySurvives (![-2,2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_387

theorem carry_reject_501 : ¬CarrySurvives (![2,-2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_500

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_502 : ¬CarrySurvives (![-2,2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_499

  · simpa [signedStep] using carry_reject_501

theorem carry_reject_503 : ¬CarrySurvives (![-2,3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_400

theorem carry_reject_504 : ¬CarrySurvives (![2,-2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_503

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_505 : ¬CarrySurvives (![-2,2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_504

theorem carry_reject_506 : ¬CarrySurvives (![-2,2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_507 : ¬CarrySurvives (![1,-2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_502

  · simpa [signedStep] using carry_reject_505

  · simpa [signedStep] using carry_reject_506

theorem carry_reject_508 : ¬CarrySurvives (![2,-1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_509 : ¬CarrySurvives (![-3,4,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_510 : ¬CarrySurvives (![1,-3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_509

  · simpa [signedStep] using carry_reject_386

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_511 : ¬CarrySurvives (![-1,1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_510

  · simpa [signedStep] using carry_reject_423

  · simpa [signedStep] using carry_reject_427

theorem carry_reject_512 : ¬CarrySurvives (![2,-1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_511

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_513 : ¬CarrySurvives (![-2,2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_508

  · simpa [signedStep] using carry_reject_512

theorem carry_reject_514 : ¬CarrySurvives (![2,-1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_377

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_515 : ¬CarrySurvives (![-2,2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_514

theorem carry_reject_516 : ¬CarrySurvives (![-2,2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_517 : ¬CarrySurvives (![1,-2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_513

  · simpa [signedStep] using carry_reject_515

  · simpa [signedStep] using carry_reject_516

theorem carry_reject_518 : ¬CarrySurvives (![2,0,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_519 : ¬CarrySurvives (![4,-2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_520 : ¬CarrySurvives (![-3,4,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_519

theorem carry_reject_521 : ¬CarrySurvives (![0,-3,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_520

  · simpa [signedStep] using carry_reject_424

  · simpa [signedStep] using carry_reject_425

theorem carry_reject_522 : ¬CarrySurvives (![0,0,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_521

  · simpa [signedStep] using carry_reject_477

  · simpa [signedStep] using carry_reject_482

theorem carry_reject_523 : ¬CarrySurvives (![2,0,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_522

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_524 : ¬CarrySurvives (![-2,2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_518

  · simpa [signedStep] using carry_reject_523

theorem carry_reject_525 : ¬CarrySurvives (![2,0,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_420

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_526 : ¬CarrySurvives (![-2,2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_525

theorem carry_reject_527 : ¬CarrySurvives (![-2,2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_528 : ¬CarrySurvives (![1,-2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_524

  · simpa [signedStep] using carry_reject_526

  · simpa [signedStep] using carry_reject_527

theorem carry_reject_529 : ¬CarrySurvives (![0,1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_507

  · simpa [signedStep] using carry_reject_517

  · simpa [signedStep] using carry_reject_528

theorem carry_reject_530 : ¬CarrySurvives (![0,0,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_368

  · simpa [signedStep] using carry_reject_498

  · simpa [signedStep] using carry_reject_529

theorem carry_reject_531 : ¬CarrySurvives (![-3,-3,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_532 : ¬CarrySurvives (![-3,-3,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_533 : ¬CarrySurvives (![2,-3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_531

  · simpa [signedStep] using carry_reject_532

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_534 : ¬CarrySurvives (![1,2,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_533

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_535 : ¬CarrySurvives (![-3,-2,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_536 : ¬CarrySurvives (![-3,-2,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_537 : ¬CarrySurvives (![2,-3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_535

  · simpa [signedStep] using carry_reject_536

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_538 : ¬CarrySurvives (![-3,-2,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_539 : ¬CarrySurvives (![-3,-2,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_540 : ¬CarrySurvives (![-3,-2,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_541 : ¬CarrySurvives (![2,-3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_538

  · simpa [signedStep] using carry_reject_539

  · simpa [signedStep] using carry_reject_540

theorem carry_reject_542 : ¬CarrySurvives (![1,2,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_537

  · simpa [signedStep] using carry_reject_541

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_543 : ¬CarrySurvives (![-3,-1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_544 : ¬CarrySurvives (![-3,-1,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_545 : ¬CarrySurvives (![2,-3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_543

  · simpa [signedStep] using carry_reject_544

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_546 : ¬CarrySurvives (![-3,-1,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_547 : ¬CarrySurvives (![2,-3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1

  · simpa [signedStep] using carry_reject_2

  · simpa [signedStep] using carry_reject_546

theorem carry_reject_548 : ¬CarrySurvives (![-3,-1,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_549 : ¬CarrySurvives (![2,-3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_5

  · simpa [signedStep] using carry_reject_6

  · simpa [signedStep] using carry_reject_548

theorem carry_reject_550 : ¬CarrySurvives (![1,2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_545

  · simpa [signedStep] using carry_reject_547

  · simpa [signedStep] using carry_reject_549

theorem carry_reject_551 : ¬CarrySurvives (![-2,1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_534

  · simpa [signedStep] using carry_reject_542

  · simpa [signedStep] using carry_reject_550

theorem carry_reject_552 : ¬CarrySurvives (![-4,4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_553 : ¬CarrySurvives (![-2,-4,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_552

theorem carry_reject_554 : ¬CarrySurvives (![2,-2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_553

  · simpa [signedStep] using carry_reject_237

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_555 : ¬CarrySurvives (![1,2,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_554

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_556 : ¬CarrySurvives (![3,3,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_557 : ¬CarrySurvives (![-3,3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_556

theorem carry_reject_558 : ¬CarrySurvives (![-2,-3,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_557

theorem carry_reject_559 : ¬CarrySurvives (![-2,-3,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_560 : ¬CarrySurvives (![2,-2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_558

  · simpa [signedStep] using carry_reject_559

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_561 : ¬CarrySurvives (![4,2,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_562 : ¬CarrySurvives (![-3,4,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_561

theorem carry_reject_563 : ¬CarrySurvives (![-2,-3,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_562

theorem carry_reject_564 : ¬CarrySurvives (![-2,-3,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_565 : ¬CarrySurvives (![-2,-3,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_566 : ¬CarrySurvives (![2,-2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_563

  · simpa [signedStep] using carry_reject_564

  · simpa [signedStep] using carry_reject_565

theorem carry_reject_567 : ¬CarrySurvives (![1,2,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_560

  · simpa [signedStep] using carry_reject_566

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_568 : ¬CarrySurvives (![2,3,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_569 : ¬CarrySurvives (![2,3,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_570 : ¬CarrySurvives (![-4,-2,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_571 : ¬CarrySurvives (![3,-4,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_570

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_572 : ¬CarrySurvives (![2,3,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_571

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_573 : ¬CarrySurvives (![-2,2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_568

  · simpa [signedStep] using carry_reject_569

  · simpa [signedStep] using carry_reject_572

theorem carry_reject_574 : ¬CarrySurvives (![-2,-2,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_573

theorem carry_reject_575 : ¬CarrySurvives (![-2,-2,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_576 : ¬CarrySurvives (![2,-2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_574

  · simpa [signedStep] using carry_reject_575

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_577 : ¬CarrySurvives (![-2,-2,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_578 : ¬CarrySurvives (![2,-2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_49

  · simpa [signedStep] using carry_reject_50

  · simpa [signedStep] using carry_reject_577

theorem carry_reject_579 : ¬CarrySurvives (![-2,-2,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_580 : ¬CarrySurvives (![2,-2,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_65

  · simpa [signedStep] using carry_reject_66

  · simpa [signedStep] using carry_reject_579

theorem carry_reject_581 : ¬CarrySurvives (![1,2,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_576

  · simpa [signedStep] using carry_reject_578

  · simpa [signedStep] using carry_reject_580

theorem carry_reject_582 : ¬CarrySurvives (![-2,1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_555

  · simpa [signedStep] using carry_reject_567

  · simpa [signedStep] using carry_reject_581

theorem carry_reject_583 : ¬CarrySurvives (![-4,3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_584 : ¬CarrySurvives (![-1,-4,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_583

  · simpa [signedStep] using carry_reject_219

  · simpa [signedStep] using carry_reject_220

theorem carry_reject_585 : ¬CarrySurvives (![2,-1,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_584

  · simpa [signedStep] using carry_reject_275

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_586 : ¬CarrySurvives (![-4,4,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_587 : ¬CarrySurvives (![-1,-4,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_586

  · simpa [signedStep] using carry_reject_451

  · simpa [signedStep] using carry_reject_452

theorem carry_reject_588 : ¬CarrySurvives (![-4,4,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_589 : ¬CarrySurvives (![-1,-4,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_552

  · simpa [signedStep] using carry_reject_588

theorem carry_reject_590 : ¬CarrySurvives (![-4,4,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_591 : ¬CarrySurvives (![-1,-4,4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_590

theorem carry_reject_592 : ¬CarrySurvives (![2,-1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_587

  · simpa [signedStep] using carry_reject_589

  · simpa [signedStep] using carry_reject_591

theorem carry_reject_593 : ¬CarrySurvives (![1,2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_585

  · simpa [signedStep] using carry_reject_592

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_594 : ¬CarrySurvives (![-3,2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_568

  · simpa [signedStep] using carry_reject_569

theorem carry_reject_595 : ¬CarrySurvives (![-1,-3,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_594

  · simpa [signedStep] using carry_reject_254

  · simpa [signedStep] using carry_reject_255

theorem carry_reject_596 : ¬CarrySurvives (![2,-1,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_595

  · simpa [signedStep] using carry_reject_280

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_597 : ¬CarrySurvives (![-3,3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_45

  · simpa [signedStep] using carry_reject_46

theorem carry_reject_598 : ¬CarrySurvives (![-1,-3,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_597

  · simpa [signedStep] using carry_reject_470

  · simpa [signedStep] using carry_reject_471

theorem carry_reject_599 : ¬CarrySurvives (![-3,3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_600 : ¬CarrySurvives (![-1,-3,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_557

  · simpa [signedStep] using carry_reject_599

theorem carry_reject_601 : ¬CarrySurvives (![-3,3,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_602 : ¬CarrySurvives (![-1,-3,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_601

theorem carry_reject_603 : ¬CarrySurvives (![2,-1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_598

  · simpa [signedStep] using carry_reject_600

  · simpa [signedStep] using carry_reject_602

theorem carry_reject_604 : ¬CarrySurvives (![-3,4,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_61

  · simpa [signedStep] using carry_reject_62

theorem carry_reject_605 : ¬CarrySurvives (![-1,-3,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_604

  · simpa [signedStep] using carry_reject_484

  · simpa [signedStep] using carry_reject_485

theorem carry_reject_606 : ¬CarrySurvives (![-3,4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_607 : ¬CarrySurvives (![-1,-3,4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_562

  · simpa [signedStep] using carry_reject_606

theorem carry_reject_608 : ¬CarrySurvives (![-3,4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_609 : ¬CarrySurvives (![-1,-3,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_608

theorem carry_reject_610 : ¬CarrySurvives (![2,-1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_605

  · simpa [signedStep] using carry_reject_607

  · simpa [signedStep] using carry_reject_609

theorem carry_reject_611 : ¬CarrySurvives (![1,2,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_596

  · simpa [signedStep] using carry_reject_603

  · simpa [signedStep] using carry_reject_610

theorem carry_reject_612 : ¬CarrySurvives (![-2,1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_593

  · simpa [signedStep] using carry_reject_611

theorem carry_reject_613 : ¬CarrySurvives (![-1,-2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_551

  · simpa [signedStep] using carry_reject_582

  · simpa [signedStep] using carry_reject_612

theorem carry_reject_614 : ¬CarrySurvives (![3,-4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_615 : ¬CarrySurvives (![1,3,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_614

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_616 : ¬CarrySurvives (![3,-4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_617 : ¬CarrySurvives (![1,3,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_616

  · simpa [signedStep] using carry_reject_571

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_618 : ¬CarrySurvives (![3,-4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_619 : ¬CarrySurvives (![-4,-1,3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_620 : ¬CarrySurvives (![3,-4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_619

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_621 : ¬CarrySurvives (![3,-4,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_92

  · simpa [signedStep] using carry_reject_93

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_622 : ¬CarrySurvives (![1,3,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_618

  · simpa [signedStep] using carry_reject_620

  · simpa [signedStep] using carry_reject_621

theorem carry_reject_623 : ¬CarrySurvives (![-2,1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_615

  · simpa [signedStep] using carry_reject_617

  · simpa [signedStep] using carry_reject_622

theorem carry_reject_624 : ¬CarrySurvives (![3,-3,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_625 : ¬CarrySurvives (![1,3,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_624

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_626 : ¬CarrySurvives (![3,-3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_627 : ¬CarrySurvives (![3,-3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_532

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_628 : ¬CarrySurvives (![1,3,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_626

  · simpa [signedStep] using carry_reject_627

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_629 : ¬CarrySurvives (![3,-3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_630 : ¬CarrySurvives (![3,-3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_536

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_631 : ¬CarrySurvives (![3,-3,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_539

  · simpa [signedStep] using carry_reject_540

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_632 : ¬CarrySurvives (![1,3,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_629

  · simpa [signedStep] using carry_reject_630

  · simpa [signedStep] using carry_reject_631

theorem carry_reject_633 : ¬CarrySurvives (![-2,1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_625

  · simpa [signedStep] using carry_reject_628

  · simpa [signedStep] using carry_reject_632

theorem carry_reject_634 : ¬CarrySurvives (![3,-2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_635 : ¬CarrySurvives (![3,-2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_559

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_636 : ¬CarrySurvives (![3,-2,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_564

  · simpa [signedStep] using carry_reject_565

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_637 : ¬CarrySurvives (![1,3,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_634

  · simpa [signedStep] using carry_reject_635

  · simpa [signedStep] using carry_reject_636

theorem carry_reject_638 : ¬CarrySurvives (![-2,1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_239

  · simpa [signedStep] using carry_reject_637

theorem carry_reject_639 : ¬CarrySurvives (![-1,-2,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_623

  · simpa [signedStep] using carry_reject_633

  · simpa [signedStep] using carry_reject_638

theorem carry_reject_640 : ¬CarrySurvives (![4,-4,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_641 : ¬CarrySurvives (![1,4,-4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_640

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_642 : ¬CarrySurvives (![4,-4,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_643 : ¬CarrySurvives (![4,-4,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_644 : ¬CarrySurvives (![1,4,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_642

  · simpa [signedStep] using carry_reject_643

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_645 : ¬CarrySurvives (![4,-4,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_646 : ¬CarrySurvives (![4,-4,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_647 : ¬CarrySurvives (![4,-4,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_648 : ¬CarrySurvives (![1,4,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_645

  · simpa [signedStep] using carry_reject_646

  · simpa [signedStep] using carry_reject_647

theorem carry_reject_649 : ¬CarrySurvives (![-2,1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_641

  · simpa [signedStep] using carry_reject_644

  · simpa [signedStep] using carry_reject_648

theorem carry_reject_650 : ¬CarrySurvives (![4,-3,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_651 : ¬CarrySurvives (![4,-3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_652 : ¬CarrySurvives (![4,-3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_653 : ¬CarrySurvives (![1,4,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_650

  · simpa [signedStep] using carry_reject_651

  · simpa [signedStep] using carry_reject_652

theorem carry_reject_654 : ¬CarrySurvives (![-2,1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_244

  · simpa [signedStep] using carry_reject_653

theorem carry_reject_655 : ¬CarrySurvives (![-1,-2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_649

  · simpa [signedStep] using carry_reject_654

theorem carry_reject_656 : ¬CarrySurvives (![1,-1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_613

  · simpa [signedStep] using carry_reject_639

  · simpa [signedStep] using carry_reject_655

theorem carry_reject_657 : ¬CarrySurvives (![2,1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_658 : ¬CarrySurvives (![-2,2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_657

  · simpa [signedStep] using carry_reject_85

  · simpa [signedStep] using carry_reject_86

theorem carry_reject_659 : ¬CarrySurvives (![2,1,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_660 : ¬CarrySurvives (![2,1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_661 : ¬CarrySurvives (![2,1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_67

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_662 : ¬CarrySurvives (![-2,2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_659

  · simpa [signedStep] using carry_reject_660

  · simpa [signedStep] using carry_reject_661

theorem carry_reject_663 : ¬CarrySurvives (![-3,4,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_56

  · simpa [signedStep] using carry_reject_57

theorem carry_reject_664 : ¬CarrySurvives (![-1,-3,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_663

  · simpa [signedStep] using carry_reject_479

  · simpa [signedStep] using carry_reject_480

theorem carry_reject_665 : ¬CarrySurvives (![1,-1,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_664

  · simpa [signedStep] using carry_reject_605

  · simpa [signedStep] using carry_reject_607

theorem carry_reject_666 : ¬CarrySurvives (![2,1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_665

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_667 : ¬CarrySurvives (![-2,2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_457

  · simpa [signedStep] using carry_reject_666

theorem carry_reject_668 : ¬CarrySurvives (![-1,-2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_658

  · simpa [signedStep] using carry_reject_662

  · simpa [signedStep] using carry_reject_667

theorem carry_reject_669 : ¬CarrySurvives (![2,2,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_670 : ¬CarrySurvives (![-2,2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_669

  · simpa [signedStep] using carry_reject_90

  · simpa [signedStep] using carry_reject_95

theorem carry_reject_671 : ¬CarrySurvives (![2,2,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_672 : ¬CarrySurvives (![2,2,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_673 : ¬CarrySurvives (![2,2,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_541

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_674 : ¬CarrySurvives (![-2,2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_671

  · simpa [signedStep] using carry_reject_672

  · simpa [signedStep] using carry_reject_673

theorem carry_reject_675 : ¬CarrySurvives (![2,2,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_566

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_676 : ¬CarrySurvives (![-2,2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_250

  · simpa [signedStep] using carry_reject_675

theorem carry_reject_677 : ¬CarrySurvives (![-1,-2,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_670

  · simpa [signedStep] using carry_reject_674

  · simpa [signedStep] using carry_reject_676

theorem carry_reject_678 : ¬CarrySurvives (![2,3,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_627

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_679 : ¬CarrySurvives (![-2,2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_253

  · simpa [signedStep] using carry_reject_678

theorem carry_reject_680 : ¬CarrySurvives (![-1,-2,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_573

  · simpa [signedStep] using carry_reject_679

theorem carry_reject_681 : ¬CarrySurvives (![1,-1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_668

  · simpa [signedStep] using carry_reject_677

  · simpa [signedStep] using carry_reject_680

theorem carry_reject_682 : ¬CarrySurvives (![3,0,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_683 : ¬CarrySurvives (![-2,3,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_682

  · simpa [signedStep] using carry_reject_111

  · simpa [signedStep] using carry_reject_112

theorem carry_reject_684 : ¬CarrySurvives (![3,0,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_685 : ¬CarrySurvives (![3,0,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_686 : ¬CarrySurvives (![3,0,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_687 : ¬CarrySurvives (![-2,3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_684

  · simpa [signedStep] using carry_reject_685

  · simpa [signedStep] using carry_reject_686

theorem carry_reject_688 : ¬CarrySurvives (![3,0,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_689 : ¬CarrySurvives (![-2,3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_461

  · simpa [signedStep] using carry_reject_688

theorem carry_reject_690 : ¬CarrySurvives (![-1,-2,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_683

  · simpa [signedStep] using carry_reject_687

  · simpa [signedStep] using carry_reject_689

theorem carry_reject_691 : ¬CarrySurvives (![3,1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_692 : ¬CarrySurvives (![-2,3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_464

  · simpa [signedStep] using carry_reject_691

theorem carry_reject_693 : ¬CarrySurvives (![-1,-2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_39

  · simpa [signedStep] using carry_reject_43

  · simpa [signedStep] using carry_reject_692

theorem carry_reject_694 : ¬CarrySurvives (![3,2,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_695 : ¬CarrySurvives (![-2,3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_469

  · simpa [signedStep] using carry_reject_694

theorem carry_reject_696 : ¬CarrySurvives (![-1,-2,3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_48

  · simpa [signedStep] using carry_reject_695

theorem carry_reject_697 : ¬CarrySurvives (![1,-1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_690

  · simpa [signedStep] using carry_reject_693

  · simpa [signedStep] using carry_reject_696

theorem carry_reject_698 : ¬CarrySurvives (![0,1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_656

  · simpa [signedStep] using carry_reject_681

  · simpa [signedStep] using carry_reject_697

theorem carry_reject_699 : ¬CarrySurvives (![-3,1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_593

theorem carry_reject_700 : ¬CarrySurvives (![0,-3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_699

  · simpa [signedStep] using carry_reject_26

  · simpa [signedStep] using carry_reject_27

theorem carry_reject_701 : ¬CarrySurvives (![1,0,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_700

  · simpa [signedStep] using carry_reject_241

  · simpa [signedStep] using carry_reject_248

theorem carry_reject_702 : ¬CarrySurvives (![0,1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_701

  · simpa [signedStep] using carry_reject_460

  · simpa [signedStep] using carry_reject_474

theorem carry_reject_703 : ¬CarrySurvives (![-4,2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_704 : ¬CarrySurvives (![-1,-4,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_703

  · simpa [signedStep] using carry_reject_212

  · simpa [signedStep] using carry_reject_213

theorem carry_reject_705 : ¬CarrySurvives (![2,-1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_704

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_706 : ¬CarrySurvives (![0,2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_705

  · simpa [signedStep] using carry_reject_585

  · simpa [signedStep] using carry_reject_592

theorem carry_reject_707 : ¬CarrySurvives (![-3,1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_641

  · simpa [signedStep] using carry_reject_644

theorem carry_reject_708 : ¬CarrySurvives (![-1,-3,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_707

  · simpa [signedStep] using carry_reject_245

  · simpa [signedStep] using carry_reject_246

theorem carry_reject_709 : ¬CarrySurvives (![2,-1,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_708

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_710 : ¬CarrySurvives (![0,2,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_709

  · simpa [signedStep] using carry_reject_596

  · simpa [signedStep] using carry_reject_603

theorem carry_reject_711 : ¬CarrySurvives (![4,-4,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_712 : ¬CarrySurvives (![0,4,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_711

  · simpa [signedStep] using carry_reject_642

  · simpa [signedStep] using carry_reject_643

theorem carry_reject_713 : ¬CarrySurvives (![4,-4,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_714 : ¬CarrySurvives (![0,4,-4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_713

  · simpa [signedStep] using carry_reject_645

  · simpa [signedStep] using carry_reject_646

theorem carry_reject_715 : ¬CarrySurvives (![4,-4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_716 : ¬CarrySurvives (![4,-4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_717 : ¬CarrySurvives (![4,-4,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_718 : ¬CarrySurvives (![0,4,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_715

  · simpa [signedStep] using carry_reject_716

  · simpa [signedStep] using carry_reject_717

theorem carry_reject_719 : ¬CarrySurvives (![-2,0,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_712

  · simpa [signedStep] using carry_reject_714

  · simpa [signedStep] using carry_reject_718

theorem carry_reject_720 : ¬CarrySurvives (![4,-3,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_721 : ¬CarrySurvives (![0,4,-3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_720

  · simpa [signedStep] using carry_reject_242

  · simpa [signedStep] using carry_reject_243

theorem carry_reject_722 : ¬CarrySurvives (![4,-3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_723 : ¬CarrySurvives (![0,4,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_722

  · simpa [signedStep] using carry_reject_650

  · simpa [signedStep] using carry_reject_651

theorem carry_reject_724 : ¬CarrySurvives (![4,-3,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_725 : ¬CarrySurvives (![4,-3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_726 : ¬CarrySurvives (![4,-3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_727 : ¬CarrySurvives (![0,4,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_724

  · simpa [signedStep] using carry_reject_725

  · simpa [signedStep] using carry_reject_726

theorem carry_reject_728 : ¬CarrySurvives (![-2,0,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_721

  · simpa [signedStep] using carry_reject_723

  · simpa [signedStep] using carry_reject_727

theorem carry_reject_729 : ¬CarrySurvives (![4,-2,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_730 : ¬CarrySurvives (![4,-2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_731 : ¬CarrySurvives (![4,-2,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_732 : ¬CarrySurvives (![0,4,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_729

  · simpa [signedStep] using carry_reject_730

  · simpa [signedStep] using carry_reject_731

theorem carry_reject_733 : ¬CarrySurvives (![-2,0,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_232

  · simpa [signedStep] using carry_reject_732

theorem carry_reject_734 : ¬CarrySurvives (![-1,-2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_719

  · simpa [signedStep] using carry_reject_728

  · simpa [signedStep] using carry_reject_733

theorem carry_reject_735 : ¬CarrySurvives (![2,-1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_734

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_736 : ¬CarrySurvives (![2,-1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_639

  · simpa [signedStep] using carry_reject_655

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_737 : ¬CarrySurvives (![2,4,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_643

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_738 : ¬CarrySurvives (![-2,2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_258

  · simpa [signedStep] using carry_reject_737

theorem carry_reject_739 : ¬CarrySurvives (![-1,-2,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_738

theorem carry_reject_740 : ¬CarrySurvives (![2,-1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_677

  · simpa [signedStep] using carry_reject_680

  · simpa [signedStep] using carry_reject_739

theorem carry_reject_741 : ¬CarrySurvives (![0,2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_735

  · simpa [signedStep] using carry_reject_736

  · simpa [signedStep] using carry_reject_740

theorem carry_reject_742 : ¬CarrySurvives (![-2,0,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_706

  · simpa [signedStep] using carry_reject_710

  · simpa [signedStep] using carry_reject_741

theorem carry_reject_743 : ¬CarrySurvives (![0,-2,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_742

  · simpa [signedStep] using carry_reject_265

  · simpa [signedStep] using carry_reject_270

theorem carry_reject_744 : ¬CarrySurvives (![3,-2,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_745 : ¬CarrySurvives (![0,3,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_744

  · simpa [signedStep] using carry_reject_236

  · simpa [signedStep] using carry_reject_238

theorem carry_reject_746 : ¬CarrySurvives (![3,-2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_747 : ¬CarrySurvives (![0,3,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_746

  · simpa [signedStep] using carry_reject_634

  · simpa [signedStep] using carry_reject_635

theorem carry_reject_748 : ¬CarrySurvives (![3,-2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_749 : ¬CarrySurvives (![3,-2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_750 : ¬CarrySurvives (![3,-2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_575

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_751 : ¬CarrySurvives (![0,3,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_748

  · simpa [signedStep] using carry_reject_749

  · simpa [signedStep] using carry_reject_750

theorem carry_reject_752 : ¬CarrySurvives (![-2,0,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_745

  · simpa [signedStep] using carry_reject_747

  · simpa [signedStep] using carry_reject_751

theorem carry_reject_753 : ¬CarrySurvives (![0,-2,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_752

  · simpa [signedStep] using carry_reject_283

  · simpa [signedStep] using carry_reject_286

theorem carry_reject_754 : ¬CarrySurvives (![4,-1,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_755 : ¬CarrySurvives (![0,4,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_122

  · simpa [signedStep] using carry_reject_123

  · simpa [signedStep] using carry_reject_754

theorem carry_reject_756 : ¬CarrySurvives (![-2,0,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_755

theorem carry_reject_757 : ¬CarrySurvives (![0,-2,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_728

  · simpa [signedStep] using carry_reject_733

  · simpa [signedStep] using carry_reject_756

theorem carry_reject_758 : ¬CarrySurvives (![1,0,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_743

  · simpa [signedStep] using carry_reject_753

  · simpa [signedStep] using carry_reject_757

theorem carry_reject_759 : ¬CarrySurvives (![-4,4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_760 : ¬CarrySurvives (![-1,-4,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_759

  · simpa [signedStep] using carry_reject_447

  · simpa [signedStep] using carry_reject_448

theorem carry_reject_761 : ¬CarrySurvives (![1,-1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_760

  · simpa [signedStep] using carry_reject_587

  · simpa [signedStep] using carry_reject_589

theorem carry_reject_762 : ¬CarrySurvives (![1,1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_761

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_763 : ¬CarrySurvives (![-3,3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_40

  · simpa [signedStep] using carry_reject_41

theorem carry_reject_764 : ¬CarrySurvives (![-1,-3,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_763

  · simpa [signedStep] using carry_reject_465

  · simpa [signedStep] using carry_reject_466

theorem carry_reject_765 : ¬CarrySurvives (![1,-1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_764

  · simpa [signedStep] using carry_reject_598

  · simpa [signedStep] using carry_reject_600

theorem carry_reject_766 : ¬CarrySurvives (![1,1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_765

  · simpa [signedStep] using carry_reject_665

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_767 : ¬CarrySurvives (![4,-1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_768 : ¬CarrySurvives (![-2,4,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_767

  · simpa [signedStep] using carry_reject_125

  · simpa [signedStep] using carry_reject_126

theorem carry_reject_769 : ¬CarrySurvives (![4,-1,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_770 : ¬CarrySurvives (![4,-1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_771 : ¬CarrySurvives (![4,-1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_772 : ¬CarrySurvives (![-2,4,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_769

  · simpa [signedStep] using carry_reject_770

  · simpa [signedStep] using carry_reject_771

theorem carry_reject_773 : ¬CarrySurvives (![4,-1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_774 : ¬CarrySurvives (![-2,4,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_475

  · simpa [signedStep] using carry_reject_773

theorem carry_reject_775 : ¬CarrySurvives (![-1,-2,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_768

  · simpa [signedStep] using carry_reject_772

  · simpa [signedStep] using carry_reject_774

theorem carry_reject_776 : ¬CarrySurvives (![4,0,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_777 : ¬CarrySurvives (![-2,4,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_478

  · simpa [signedStep] using carry_reject_776

theorem carry_reject_778 : ¬CarrySurvives (![-1,-2,4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_55

  · simpa [signedStep] using carry_reject_59

  · simpa [signedStep] using carry_reject_777

theorem carry_reject_779 : ¬CarrySurvives (![4,1,-3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_780 : ¬CarrySurvives (![-2,4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_483

  · simpa [signedStep] using carry_reject_779

theorem carry_reject_781 : ¬CarrySurvives (![-1,-2,4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_64

  · simpa [signedStep] using carry_reject_780

theorem carry_reject_782 : ¬CarrySurvives (![1,-1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_775

  · simpa [signedStep] using carry_reject_778

  · simpa [signedStep] using carry_reject_781

theorem carry_reject_783 : ¬CarrySurvives (![1,1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_681

  · simpa [signedStep] using carry_reject_697

  · simpa [signedStep] using carry_reject_782

theorem carry_reject_784 : ¬CarrySurvives (![-2,1,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_762

  · simpa [signedStep] using carry_reject_766

  · simpa [signedStep] using carry_reject_783

theorem carry_reject_785 : ¬CarrySurvives (![0,-2,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_784

  · simpa [signedStep] using carry_reject_490

  · simpa [signedStep] using carry_reject_495

theorem carry_reject_786 : ¬CarrySurvives (![-4,4,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_787 : ¬CarrySurvives (![0,-4,4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_552

  · simpa [signedStep] using carry_reject_588

  · simpa [signedStep] using carry_reject_786

theorem carry_reject_788 : ¬CarrySurvives (![2,0,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_450

  · simpa [signedStep] using carry_reject_454

  · simpa [signedStep] using carry_reject_787

theorem carry_reject_789 : ¬CarrySurvives (![1,2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_216

  · simpa [signedStep] using carry_reject_227

  · simpa [signedStep] using carry_reject_788

theorem carry_reject_790 : ¬CarrySurvives (![-2,1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_789

theorem carry_reject_791 : ¬CarrySurvives (![0,-2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_582

  · simpa [signedStep] using carry_reject_612

  · simpa [signedStep] using carry_reject_790

theorem carry_reject_792 : ¬CarrySurvives (![3,-1,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_589

  · simpa [signedStep] using carry_reject_591

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_793 : ¬CarrySurvives (![1,3,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_274

  · simpa [signedStep] using carry_reject_276

  · simpa [signedStep] using carry_reject_792

theorem carry_reject_794 : ¬CarrySurvives (![-2,1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_793

theorem carry_reject_795 : ¬CarrySurvives (![0,-2,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_633

  · simpa [signedStep] using carry_reject_638

  · simpa [signedStep] using carry_reject_794

theorem carry_reject_796 : ¬CarrySurvives (![1,0,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_785

  · simpa [signedStep] using carry_reject_791

  · simpa [signedStep] using carry_reject_795

theorem carry_reject_797 : ¬CarrySurvives (![2,0,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_798 : ¬CarrySurvives (![2,0,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_799 : ¬CarrySurvives (![4,-2,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_800 : ¬CarrySurvives (![4,-2,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_801 : ¬CarrySurvives (![4,-2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_802 : ¬CarrySurvives (![-2,4,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_799

  · simpa [signedStep] using carry_reject_800

  · simpa [signedStep] using carry_reject_801

theorem carry_reject_803 : ¬CarrySurvives (![4,-2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_804 : ¬CarrySurvives (![4,-2,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_805 : ¬CarrySurvives (![4,-2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_806 : ¬CarrySurvives (![-2,4,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_803

  · simpa [signedStep] using carry_reject_804

  · simpa [signedStep] using carry_reject_805

theorem carry_reject_807 : ¬CarrySurvives (![4,-2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_808 : ¬CarrySurvives (![-2,4,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_519

  · simpa [signedStep] using carry_reject_807

theorem carry_reject_809 : ¬CarrySurvives (![-1,-2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_802

  · simpa [signedStep] using carry_reject_806

  · simpa [signedStep] using carry_reject_808

theorem carry_reject_810 : ¬CarrySurvives (![0,-1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_809

  · simpa [signedStep] using carry_reject_775

  · simpa [signedStep] using carry_reject_778

theorem carry_reject_811 : ¬CarrySurvives (![2,0,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_810

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_812 : ¬CarrySurvives (![-2,2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_797

  · simpa [signedStep] using carry_reject_798

  · simpa [signedStep] using carry_reject_811

theorem carry_reject_813 : ¬CarrySurvives (![0,-2,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_812

  · simpa [signedStep] using carry_reject_524

  · simpa [signedStep] using carry_reject_526

theorem carry_reject_814 : ¬CarrySurvives (![2,1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_455

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_815 : ¬CarrySurvives (![-2,2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_814

theorem carry_reject_816 : ¬CarrySurvives (![0,-2,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_662

  · simpa [signedStep] using carry_reject_667

  · simpa [signedStep] using carry_reject_815

theorem carry_reject_817 : ¬CarrySurvives (![2,2,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_592

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_818 : ¬CarrySurvives (![-2,2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_817

theorem carry_reject_819 : ¬CarrySurvives (![0,-2,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_674

  · simpa [signedStep] using carry_reject_676

  · simpa [signedStep] using carry_reject_818

theorem carry_reject_820 : ¬CarrySurvives (![1,0,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_813

  · simpa [signedStep] using carry_reject_816

  · simpa [signedStep] using carry_reject_819

theorem carry_reject_821 : ¬CarrySurvives (![0,1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_758

  · simpa [signedStep] using carry_reject_796

  · simpa [signedStep] using carry_reject_820

theorem carry_reject_822 : ¬CarrySurvives (![3,-3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_823 : ¬CarrySurvives (![3,-3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_824 : ¬CarrySurvives (![3,-3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_825 : ¬CarrySurvives (![-2,3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_822

  · simpa [signedStep] using carry_reject_823

  · simpa [signedStep] using carry_reject_824

theorem carry_reject_826 : ¬CarrySurvives (![3,-3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_827 : ¬CarrySurvives (![3,-3,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_828 : ¬CarrySurvives (![-2,3,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_826

  · simpa [signedStep] using carry_reject_827

theorem carry_reject_829 : ¬CarrySurvives (![3,-3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_830 : ¬CarrySurvives (![-2,3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_829

theorem carry_reject_831 : ¬CarrySurvives (![0,-2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_825

  · simpa [signedStep] using carry_reject_828

  · simpa [signedStep] using carry_reject_830

theorem carry_reject_832 : ¬CarrySurvives (![3,-2,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_833 : ¬CarrySurvives (![3,-2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_834 : ¬CarrySurvives (![3,-2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_835 : ¬CarrySurvives (![-2,3,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_832

  · simpa [signedStep] using carry_reject_833

  · simpa [signedStep] using carry_reject_834

theorem carry_reject_836 : ¬CarrySurvives (![3,-2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_837 : ¬CarrySurvives (![3,-2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_838 : ¬CarrySurvives (![-2,3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_836

  · simpa [signedStep] using carry_reject_837

theorem carry_reject_839 : ¬CarrySurvives (![3,-2,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_840 : ¬CarrySurvives (![-2,3,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_839

theorem carry_reject_841 : ¬CarrySurvives (![0,-2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_835

  · simpa [signedStep] using carry_reject_838

  · simpa [signedStep] using carry_reject_840

theorem carry_reject_842 : ¬CarrySurvives (![3,-1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_843 : ¬CarrySurvives (![3,-1,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_844 : ¬CarrySurvives (![3,-1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_845 : ¬CarrySurvives (![-2,3,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_842

  · simpa [signedStep] using carry_reject_843

  · simpa [signedStep] using carry_reject_844

theorem carry_reject_846 : ¬CarrySurvives (![3,-1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_847 : ¬CarrySurvives (![3,-1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_848 : ¬CarrySurvives (![-2,3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_846

  · simpa [signedStep] using carry_reject_847

theorem carry_reject_849 : ¬CarrySurvives (![3,-1,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_850 : ¬CarrySurvives (![-2,3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_849

theorem carry_reject_851 : ¬CarrySurvives (![0,-2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_845

  · simpa [signedStep] using carry_reject_848

  · simpa [signedStep] using carry_reject_850

theorem carry_reject_852 : ¬CarrySurvives (![-1,0,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_831

  · simpa [signedStep] using carry_reject_841

  · simpa [signedStep] using carry_reject_851

theorem carry_reject_853 : ¬CarrySurvives (![4,-4,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_854 : ¬CarrySurvives (![4,-4,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_855 : ¬CarrySurvives (![4,-4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_856 : ¬CarrySurvives (![-2,4,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_853

  · simpa [signedStep] using carry_reject_854

  · simpa [signedStep] using carry_reject_855

theorem carry_reject_857 : ¬CarrySurvives (![4,-4,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_858 : ¬CarrySurvives (![4,-4,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_859 : ¬CarrySurvives (![-2,4,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_857

  · simpa [signedStep] using carry_reject_858

theorem carry_reject_860 : ¬CarrySurvives (![4,-4,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_861 : ¬CarrySurvives (![-2,4,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_860

theorem carry_reject_862 : ¬CarrySurvives (![0,-2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_856

  · simpa [signedStep] using carry_reject_859

  · simpa [signedStep] using carry_reject_861

theorem carry_reject_863 : ¬CarrySurvives (![4,-3,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_864 : ¬CarrySurvives (![4,-3,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_865 : ¬CarrySurvives (![4,-3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_866 : ¬CarrySurvives (![-2,4,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_863

  · simpa [signedStep] using carry_reject_864

  · simpa [signedStep] using carry_reject_865

theorem carry_reject_867 : ¬CarrySurvives (![4,-3,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_868 : ¬CarrySurvives (![4,-3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_869 : ¬CarrySurvives (![-2,4,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_867

  · simpa [signedStep] using carry_reject_868

theorem carry_reject_870 : ¬CarrySurvives (![4,-3,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_871 : ¬CarrySurvives (![-2,4,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_870

theorem carry_reject_872 : ¬CarrySurvives (![0,-2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_866

  · simpa [signedStep] using carry_reject_869

  · simpa [signedStep] using carry_reject_871

theorem carry_reject_873 : ¬CarrySurvives (![4,-2,1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_874 : ¬CarrySurvives (![-2,4,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_873

theorem carry_reject_875 : ¬CarrySurvives (![0,-2,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_806

  · simpa [signedStep] using carry_reject_808

  · simpa [signedStep] using carry_reject_874

theorem carry_reject_876 : ¬CarrySurvives (![-1,0,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_862

  · simpa [signedStep] using carry_reject_872

  · simpa [signedStep] using carry_reject_875

theorem carry_reject_877 : ¬CarrySurvives (![1,-1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_852

  · simpa [signedStep] using carry_reject_876

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_878 : ¬CarrySurvives (![2,-3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_879 : ¬CarrySurvives (![-1,2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_878

  · simpa [signedStep] using carry_reject_339

  · simpa [signedStep] using carry_reject_340

theorem carry_reject_880 : ¬CarrySurvives (![0,-1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_879

  · simpa [signedStep] using carry_reject_380

  · simpa [signedStep] using carry_reject_385

theorem carry_reject_881 : ¬CarrySurvives (![2,-2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_882 : ¬CarrySurvives (![4,-4,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_883 : ¬CarrySurvives (![4,-4,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_884 : ¬CarrySurvives (![4,-4,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_885 : ¬CarrySurvives (![-1,4,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_882

  · simpa [signedStep] using carry_reject_883

  · simpa [signedStep] using carry_reject_884

theorem carry_reject_886 : ¬CarrySurvives (![4,-4,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_887 : ¬CarrySurvives (![-1,4,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_854

  · simpa [signedStep] using carry_reject_855

  · simpa [signedStep] using carry_reject_886

theorem carry_reject_888 : ¬CarrySurvives (![4,-4,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_889 : ¬CarrySurvives (![-1,4,-4,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_857

  · simpa [signedStep] using carry_reject_858

  · simpa [signedStep] using carry_reject_888

theorem carry_reject_890 : ¬CarrySurvives (![0,-1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_885

  · simpa [signedStep] using carry_reject_887

  · simpa [signedStep] using carry_reject_889

theorem carry_reject_891 : ¬CarrySurvives (![-2,0,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_890

theorem carry_reject_892 : ¬CarrySurvives (![2,-2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_891

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_893 : ¬CarrySurvives (![2,-2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_365

  · simpa [signedStep] using carry_reject_366

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_894 : ¬CarrySurvives (![-1,2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_881

  · simpa [signedStep] using carry_reject_892

  · simpa [signedStep] using carry_reject_893

theorem carry_reject_895 : ¬CarrySurvives (![2,-2,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_896 : ¬CarrySurvives (![-2,4,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_897 : ¬CarrySurvives (![1,-2,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_859

  · simpa [signedStep] using carry_reject_861

  · simpa [signedStep] using carry_reject_896

theorem carry_reject_898 : ¬CarrySurvives (![-2,1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_897

theorem carry_reject_899 : ¬CarrySurvives (![2,-2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_898

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_900 : ¬CarrySurvives (![2,-2,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_404

  · simpa [signedStep] using carry_reject_405

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_901 : ¬CarrySurvives (![-1,2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_895

  · simpa [signedStep] using carry_reject_899

  · simpa [signedStep] using carry_reject_900

theorem carry_reject_902 : ¬CarrySurvives (![2,-2,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_505

  · simpa [signedStep] using carry_reject_506

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_903 : ¬CarrySurvives (![-1,2,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_499

  · simpa [signedStep] using carry_reject_501

  · simpa [signedStep] using carry_reject_902

theorem carry_reject_904 : ¬CarrySurvives (![0,-1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_894

  · simpa [signedStep] using carry_reject_901

  · simpa [signedStep] using carry_reject_903

theorem carry_reject_905 : ¬CarrySurvives (![2,-1,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_906 : ¬CarrySurvives (![4,-4,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_907 : ¬CarrySurvives (![-1,4,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_906

  · simpa [signedStep] using carry_reject_715

  · simpa [signedStep] using carry_reject_716

theorem carry_reject_908 : ¬CarrySurvives (![-1,-1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_907

  · simpa [signedStep] using carry_reject_885

  · simpa [signedStep] using carry_reject_887

theorem carry_reject_909 : ¬CarrySurvives (![4,-3,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_910 : ¬CarrySurvives (![-1,4,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_909

  · simpa [signedStep] using carry_reject_724

  · simpa [signedStep] using carry_reject_725

theorem carry_reject_911 : ¬CarrySurvives (![4,-3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_912 : ¬CarrySurvives (![4,-3,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_913 : ¬CarrySurvives (![4,-3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_914 : ¬CarrySurvives (![-1,4,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_911

  · simpa [signedStep] using carry_reject_912

  · simpa [signedStep] using carry_reject_913

theorem carry_reject_915 : ¬CarrySurvives (![4,-3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_916 : ¬CarrySurvives (![-1,4,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_864

  · simpa [signedStep] using carry_reject_865

  · simpa [signedStep] using carry_reject_915

theorem carry_reject_917 : ¬CarrySurvives (![-1,-1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_910

  · simpa [signedStep] using carry_reject_914

  · simpa [signedStep] using carry_reject_916

theorem carry_reject_918 : ¬CarrySurvives (![4,-2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_919 : ¬CarrySurvives (![-1,4,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_918

  · simpa [signedStep] using carry_reject_729

  · simpa [signedStep] using carry_reject_730

theorem carry_reject_920 : ¬CarrySurvives (![4,-2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_921 : ¬CarrySurvives (![-1,4,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_800

  · simpa [signedStep] using carry_reject_801

  · simpa [signedStep] using carry_reject_920

theorem carry_reject_922 : ¬CarrySurvives (![4,-2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_923 : ¬CarrySurvives (![-1,4,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_804

  · simpa [signedStep] using carry_reject_805

  · simpa [signedStep] using carry_reject_922

theorem carry_reject_924 : ¬CarrySurvives (![-1,-1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_919

  · simpa [signedStep] using carry_reject_921

  · simpa [signedStep] using carry_reject_923

theorem carry_reject_925 : ¬CarrySurvives (![-1,-1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_908

  · simpa [signedStep] using carry_reject_917

  · simpa [signedStep] using carry_reject_924

theorem carry_reject_926 : ¬CarrySurvives (![2,-1,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_925

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_927 : ¬CarrySurvives (![3,-4,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_928 : ¬CarrySurvives (![0,3,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_927

  · simpa [signedStep] using carry_reject_618

  · simpa [signedStep] using carry_reject_620

theorem carry_reject_929 : ¬CarrySurvives (![-1,0,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_928

  · simpa [signedStep] using carry_reject_355

  · simpa [signedStep] using carry_reject_359

theorem carry_reject_930 : ¬CarrySurvives (![3,-3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_931 : ¬CarrySurvives (![0,3,-3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_930

  · simpa [signedStep] using carry_reject_629

  · simpa [signedStep] using carry_reject_630

theorem carry_reject_932 : ¬CarrySurvives (![3,-3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_933 : ¬CarrySurvives (![3,-3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_934 : ¬CarrySurvives (![3,-3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_544

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_935 : ¬CarrySurvives (![0,3,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_932

  · simpa [signedStep] using carry_reject_933

  · simpa [signedStep] using carry_reject_934

theorem carry_reject_936 : ¬CarrySurvives (![3,-3,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_937 : ¬CarrySurvives (![3,-3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_938 : ¬CarrySurvives (![3,-3,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_333

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_939 : ¬CarrySurvives (![0,3,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_936

  · simpa [signedStep] using carry_reject_937

  · simpa [signedStep] using carry_reject_938

theorem carry_reject_940 : ¬CarrySurvives (![-1,0,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_931

  · simpa [signedStep] using carry_reject_935

  · simpa [signedStep] using carry_reject_939

theorem carry_reject_941 : ¬CarrySurvives (![3,-2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_942 : ¬CarrySurvives (![3,-2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_943 : ¬CarrySurvives (![-2,-1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_944 : ¬CarrySurvives (![3,-2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_943

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_945 : ¬CarrySurvives (![0,3,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_941

  · simpa [signedStep] using carry_reject_942

  · simpa [signedStep] using carry_reject_944

theorem carry_reject_946 : ¬CarrySurvives (![-1,0,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_747

  · simpa [signedStep] using carry_reject_751

  · simpa [signedStep] using carry_reject_945

theorem carry_reject_947 : ¬CarrySurvives (![-1,-1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_929

  · simpa [signedStep] using carry_reject_940

  · simpa [signedStep] using carry_reject_946

theorem carry_reject_948 : ¬CarrySurvives (![4,-4,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_949 : ¬CarrySurvives (![0,4,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_883

  · simpa [signedStep] using carry_reject_884

  · simpa [signedStep] using carry_reject_948

theorem carry_reject_950 : ¬CarrySurvives (![-1,0,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_714

  · simpa [signedStep] using carry_reject_718

  · simpa [signedStep] using carry_reject_949

theorem carry_reject_951 : ¬CarrySurvives (![4,-3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_952 : ¬CarrySurvives (![0,4,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_912

  · simpa [signedStep] using carry_reject_913

  · simpa [signedStep] using carry_reject_951

theorem carry_reject_953 : ¬CarrySurvives (![-1,0,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_723

  · simpa [signedStep] using carry_reject_727

  · simpa [signedStep] using carry_reject_952

theorem carry_reject_954 : ¬CarrySurvives (![-1,-1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_950

  · simpa [signedStep] using carry_reject_953

theorem carry_reject_955 : ¬CarrySurvives (![2,-1,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_947

  · simpa [signedStep] using carry_reject_954

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_956 : ¬CarrySurvives (![-1,2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_905

  · simpa [signedStep] using carry_reject_926

  · simpa [signedStep] using carry_reject_955

theorem carry_reject_957 : ¬CarrySurvives (![2,-1,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_958 : ¬CarrySurvives (![2,-1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_876

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_959 : ¬CarrySurvives (![3,-4,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_960 : ¬CarrySurvives (![-1,3,-4,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_959

  · simpa [signedStep] using carry_reject_356

  · simpa [signedStep] using carry_reject_357

theorem carry_reject_961 : ¬CarrySurvives (![0,-1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_960

  · simpa [signedStep] using carry_reject_395

  · simpa [signedStep] using carry_reject_399

theorem carry_reject_962 : ¬CarrySurvives (![3,-3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_963 : ¬CarrySurvives (![-1,3,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_962

  · simpa [signedStep] using carry_reject_936

  · simpa [signedStep] using carry_reject_937

theorem carry_reject_964 : ¬CarrySurvives (![3,-3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_965 : ¬CarrySurvives (![-1,3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_823

  · simpa [signedStep] using carry_reject_824

  · simpa [signedStep] using carry_reject_964

theorem carry_reject_966 : ¬CarrySurvives (![3,-3,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_967 : ¬CarrySurvives (![-1,3,-3,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_826

  · simpa [signedStep] using carry_reject_827

  · simpa [signedStep] using carry_reject_966

theorem carry_reject_968 : ¬CarrySurvives (![0,-1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_963

  · simpa [signedStep] using carry_reject_965

  · simpa [signedStep] using carry_reject_967

theorem carry_reject_969 : ¬CarrySurvives (![3,-2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_970 : ¬CarrySurvives (![-1,3,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_969

  · simpa [signedStep] using carry_reject_941

  · simpa [signedStep] using carry_reject_942

theorem carry_reject_971 : ¬CarrySurvives (![3,-2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_972 : ¬CarrySurvives (![-1,3,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_833

  · simpa [signedStep] using carry_reject_834

  · simpa [signedStep] using carry_reject_971

theorem carry_reject_973 : ¬CarrySurvives (![3,-2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_974 : ¬CarrySurvives (![-1,3,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_836

  · simpa [signedStep] using carry_reject_837

  · simpa [signedStep] using carry_reject_973

theorem carry_reject_975 : ¬CarrySurvives (![0,-1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_970

  · simpa [signedStep] using carry_reject_972

  · simpa [signedStep] using carry_reject_974

theorem carry_reject_976 : ¬CarrySurvives (![-1,0,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_961

  · simpa [signedStep] using carry_reject_968

  · simpa [signedStep] using carry_reject_975

theorem carry_reject_977 : ¬CarrySurvives (![4,-3,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_978 : ¬CarrySurvives (![-1,4,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_867

  · simpa [signedStep] using carry_reject_868

  · simpa [signedStep] using carry_reject_977

theorem carry_reject_979 : ¬CarrySurvives (![0,-1,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_914

  · simpa [signedStep] using carry_reject_916

  · simpa [signedStep] using carry_reject_978

theorem carry_reject_980 : ¬CarrySurvives (![-1,0,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_890

  · simpa [signedStep] using carry_reject_979

theorem carry_reject_981 : ¬CarrySurvives (![2,-1,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_976

  · simpa [signedStep] using carry_reject_980

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_982 : ¬CarrySurvives (![-1,2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_957

  · simpa [signedStep] using carry_reject_958

  · simpa [signedStep] using carry_reject_981

theorem carry_reject_983 : ¬CarrySurvives (![-2,3,-4,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_396

  · simpa [signedStep] using carry_reject_397

theorem carry_reject_984 : ¬CarrySurvives (![1,-2,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_983

  · simpa [signedStep] using carry_reject_503

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_985 : ¬CarrySurvives (![-2,3,-3,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_986 : ¬CarrySurvives (![1,-2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_828

  · simpa [signedStep] using carry_reject_830

  · simpa [signedStep] using carry_reject_985

theorem carry_reject_987 : ¬CarrySurvives (![-2,3,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_988 : ¬CarrySurvives (![1,-2,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_838

  · simpa [signedStep] using carry_reject_840

  · simpa [signedStep] using carry_reject_987

theorem carry_reject_989 : ¬CarrySurvives (![-1,1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_984

  · simpa [signedStep] using carry_reject_986

  · simpa [signedStep] using carry_reject_988

theorem carry_reject_990 : ¬CarrySurvives (![-2,4,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_991 : ¬CarrySurvives (![1,-2,4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_869

  · simpa [signedStep] using carry_reject_871

  · simpa [signedStep] using carry_reject_990

theorem carry_reject_992 : ¬CarrySurvives (![-1,1,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_897

  · simpa [signedStep] using carry_reject_991

theorem carry_reject_993 : ¬CarrySurvives (![2,-1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_989

  · simpa [signedStep] using carry_reject_992

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_994 : ¬CarrySurvives (![-1,2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_508

  · simpa [signedStep] using carry_reject_512

  · simpa [signedStep] using carry_reject_993

theorem carry_reject_995 : ¬CarrySurvives (![0,-1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_956

  · simpa [signedStep] using carry_reject_982

  · simpa [signedStep] using carry_reject_994

theorem carry_reject_996 : ¬CarrySurvives (![-1,0,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_880

  · simpa [signedStep] using carry_reject_904

  · simpa [signedStep] using carry_reject_995

theorem carry_reject_997 : ¬CarrySurvives (![1,-1,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_996

  · simpa [signedStep] using carry_reject_976

  · simpa [signedStep] using carry_reject_980

theorem carry_reject_998 : ¬CarrySurvives (![-3,3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_999 : ¬CarrySurvives (![1,-3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_998

  · simpa [signedStep] using carry_reject_382

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1000 : ¬CarrySurvives (![-1,1,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_999

  · simpa [signedStep] using carry_reject_304

  · simpa [signedStep] using carry_reject_308

theorem carry_reject_1001 : ¬CarrySurvives (![1,-1,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1000

  · simpa [signedStep] using carry_reject_511

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1002 : ¬CarrySurvives (![-2,2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_381

  · simpa [signedStep] using carry_reject_383

theorem carry_reject_1003 : ¬CarrySurvives (![1,-2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1002

  · simpa [signedStep] using carry_reject_500

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1004 : ¬CarrySurvives (![-1,1,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1003

  · simpa [signedStep] using carry_reject_507

  · simpa [signedStep] using carry_reject_517

theorem carry_reject_1005 : ¬CarrySurvives (![1,-1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1004

  · simpa [signedStep] using carry_reject_989

  · simpa [signedStep] using carry_reject_992

theorem carry_reject_1006 : ¬CarrySurvives (![3,-1,-2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1007 : ¬CarrySurvives (![3,-1,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1008 : ¬CarrySurvives (![3,-1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1009 : ¬CarrySurvives (![-2,3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1006

  · simpa [signedStep] using carry_reject_1007

  · simpa [signedStep] using carry_reject_1008

theorem carry_reject_1010 : ¬CarrySurvives (![-1,-2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1009

  · simpa [signedStep] using carry_reject_845

  · simpa [signedStep] using carry_reject_848

theorem carry_reject_1011 : ¬CarrySurvives (![0,-1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1010

  · simpa [signedStep] using carry_reject_690

  · simpa [signedStep] using carry_reject_693

theorem carry_reject_1012 : ¬CarrySurvives (![1,0,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1011

  · simpa [signedStep] using carry_reject_810

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1013 : ¬CarrySurvives (![2,-1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1014 : ¬CarrySurvives (![-1,2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1013

  · simpa [signedStep] using carry_reject_735

  · simpa [signedStep] using carry_reject_736

theorem carry_reject_1015 : ¬CarrySurvives (![-1,-1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1014

  · simpa [signedStep] using carry_reject_956

  · simpa [signedStep] using carry_reject_982

theorem carry_reject_1016 : ¬CarrySurvives (![2,0,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1017 : ¬CarrySurvives (![-1,2,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1016

  · simpa [signedStep] using carry_reject_235

  · simpa [signedStep] using carry_reject_249

theorem carry_reject_1018 : ¬CarrySurvives (![2,0,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1019 : ¬CarrySurvives (![4,-2,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1020 : ¬CarrySurvives (![-1,4,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1019

  · simpa [signedStep] using carry_reject_229

  · simpa [signedStep] using carry_reject_230

theorem carry_reject_1021 : ¬CarrySurvives (![-2,-1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1020

  · simpa [signedStep] using carry_reject_919

  · simpa [signedStep] using carry_reject_921

theorem carry_reject_1022 : ¬CarrySurvives (![0,-2,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1021

  · simpa [signedStep] using carry_reject_129

  · simpa [signedStep] using carry_reject_132

theorem carry_reject_1023 : ¬CarrySurvives (![2,0,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1022

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1024 : ¬CarrySurvives (![2,0,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_753

  · simpa [signedStep] using carry_reject_757

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1025 : ¬CarrySurvives (![-1,2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1018

  · simpa [signedStep] using carry_reject_1023

  · simpa [signedStep] using carry_reject_1024

theorem carry_reject_1026 : ¬CarrySurvives (![3,-2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1027 : ¬CarrySurvives (![-1,3,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1026

  · simpa [signedStep] using carry_reject_748

  · simpa [signedStep] using carry_reject_749

theorem carry_reject_1028 : ¬CarrySurvives (![-1,-1,3,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1027

  · simpa [signedStep] using carry_reject_970

  · simpa [signedStep] using carry_reject_972

theorem carry_reject_1029 : ¬CarrySurvives (![3,-1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1030 : ¬CarrySurvives (![-1,3,-1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1029

  · simpa [signedStep] using carry_reject_278

  · simpa [signedStep] using carry_reject_279

theorem carry_reject_1031 : ¬CarrySurvives (![3,-1,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1032 : ¬CarrySurvives (![-1,3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1007

  · simpa [signedStep] using carry_reject_1008

  · simpa [signedStep] using carry_reject_1031

theorem carry_reject_1033 : ¬CarrySurvives (![3,-1,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1034 : ¬CarrySurvives (![-1,3,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_843

  · simpa [signedStep] using carry_reject_844

  · simpa [signedStep] using carry_reject_1033

theorem carry_reject_1035 : ¬CarrySurvives (![-1,-1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1030

  · simpa [signedStep] using carry_reject_1032

  · simpa [signedStep] using carry_reject_1034

theorem carry_reject_1036 : ¬CarrySurvives (![3,0,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1037 : ¬CarrySurvives (![-1,3,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_685

  · simpa [signedStep] using carry_reject_686

  · simpa [signedStep] using carry_reject_1036

theorem carry_reject_1038 : ¬CarrySurvives (![-1,-1,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_110

  · simpa [signedStep] using carry_reject_114

  · simpa [signedStep] using carry_reject_1037

theorem carry_reject_1039 : ¬CarrySurvives (![0,-1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1028

  · simpa [signedStep] using carry_reject_1035

  · simpa [signedStep] using carry_reject_1038

theorem carry_reject_1040 : ¬CarrySurvives (![4,-1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1041 : ¬CarrySurvives (![-1,4,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_770

  · simpa [signedStep] using carry_reject_771

  · simpa [signedStep] using carry_reject_1040

theorem carry_reject_1042 : ¬CarrySurvives (![-1,-1,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_124

  · simpa [signedStep] using carry_reject_128

  · simpa [signedStep] using carry_reject_1041

theorem carry_reject_1043 : ¬CarrySurvives (![0,-1,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_917

  · simpa [signedStep] using carry_reject_924

  · simpa [signedStep] using carry_reject_1042

theorem carry_reject_1044 : ¬CarrySurvives (![2,0,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1039

  · simpa [signedStep] using carry_reject_1043

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1045 : ¬CarrySurvives (![-1,2,0,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_798

  · simpa [signedStep] using carry_reject_811

  · simpa [signedStep] using carry_reject_1044

theorem carry_reject_1046 : ¬CarrySurvives (![-1,-1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1017

  · simpa [signedStep] using carry_reject_1025

  · simpa [signedStep] using carry_reject_1045

theorem carry_reject_1047 : ¬CarrySurvives (![2,1,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_120

  · simpa [signedStep] using carry_reject_134

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1048 : ¬CarrySurvives (![-1,2,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_660

  · simpa [signedStep] using carry_reject_661

  · simpa [signedStep] using carry_reject_1047

theorem carry_reject_1049 : ¬CarrySurvives (![-1,-1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_84

  · simpa [signedStep] using carry_reject_88

  · simpa [signedStep] using carry_reject_1048

theorem carry_reject_1050 : ¬CarrySurvives (![0,-1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1015

  · simpa [signedStep] using carry_reject_1046

  · simpa [signedStep] using carry_reject_1049

theorem carry_reject_1051 : ¬CarrySurvives (![1,0,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1050

  · simpa [signedStep] using carry_reject_1039

  · simpa [signedStep] using carry_reject_1043

theorem carry_reject_1052 : ¬CarrySurvives (![-3,3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_846

theorem carry_reject_1053 : ¬CarrySurvives (![0,-3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1052

  · simpa [signedStep] using carry_reject_305

  · simpa [signedStep] using carry_reject_306

theorem carry_reject_1054 : ¬CarrySurvives (![0,0,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1053

  · simpa [signedStep] using carry_reject_463

  · simpa [signedStep] using carry_reject_468

theorem carry_reject_1055 : ¬CarrySurvives (![1,0,0,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1054

  · simpa [signedStep] using carry_reject_522

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1056 : ¬CarrySurvives (![2,-1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1057 : ¬CarrySurvives (![-2,2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1056

  · simpa [signedStep] using carry_reject_957

  · simpa [signedStep] using carry_reject_958

theorem carry_reject_1058 : ¬CarrySurvives (![0,-2,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1057

  · simpa [signedStep] using carry_reject_513

  · simpa [signedStep] using carry_reject_515

theorem carry_reject_1059 : ¬CarrySurvives (![0,0,-2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1058

  · simpa [signedStep] using carry_reject_813

  · simpa [signedStep] using carry_reject_816

theorem carry_reject_1060 : ¬CarrySurvives (![3,0,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1061 : ¬CarrySurvives (![-2,3,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1060

theorem carry_reject_1062 : ¬CarrySurvives (![0,-2,3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_687

  · simpa [signedStep] using carry_reject_689

  · simpa [signedStep] using carry_reject_1061

theorem carry_reject_1063 : ¬CarrySurvives (![0,0,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_841

  · simpa [signedStep] using carry_reject_851

  · simpa [signedStep] using carry_reject_1062

theorem carry_reject_1064 : ¬CarrySurvives (![4,-1,0,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1065 : ¬CarrySurvives (![-2,4,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1064

theorem carry_reject_1066 : ¬CarrySurvives (![0,-2,4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_772

  · simpa [signedStep] using carry_reject_774

  · simpa [signedStep] using carry_reject_1065

theorem carry_reject_1067 : ¬CarrySurvives (![0,0,-2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_872

  · simpa [signedStep] using carry_reject_875

  · simpa [signedStep] using carry_reject_1066

theorem carry_reject_1068 : ¬CarrySurvives (![1,0,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1059

  · simpa [signedStep] using carry_reject_1063

  · simpa [signedStep] using carry_reject_1067

theorem carry_reject_1069 : ¬CarrySurvives (![-2,1,2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1070 : ¬CarrySurvives (![1,-2,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_612

  · simpa [signedStep] using carry_reject_790

  · simpa [signedStep] using carry_reject_1069

theorem carry_reject_1071 : ¬CarrySurvives (![1,1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_441

  · simpa [signedStep] using carry_reject_497

  · simpa [signedStep] using carry_reject_1070

theorem carry_reject_1072 : ¬CarrySurvives (![0,1,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_135

  · simpa [signedStep] using carry_reject_289

  · simpa [signedStep] using carry_reject_1071

theorem carry_reject_1073 : ¬CarrySurvives (![-1,0,1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_167

  · simpa [signedStep] using carry_reject_181

  · simpa [signedStep] using carry_reject_1072

theorem carry_reject_1074 : ¬CarrySurvives (![2,-2,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_830

  · simpa [signedStep] using carry_reject_985

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1075 : ¬CarrySurvives (![-1,2,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_504

  · simpa [signedStep] using carry_reject_1074

theorem carry_reject_1076 : ¬CarrySurvives (![1,-1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_901

  · simpa [signedStep] using carry_reject_903

  · simpa [signedStep] using carry_reject_1075

theorem carry_reject_1077 : ¬CarrySurvives (![-1,1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_378

  · simpa [signedStep] using carry_reject_392

  · simpa [signedStep] using carry_reject_1076

theorem carry_reject_1078 : ¬CarrySurvives (![-2,3,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1079 : ¬CarrySurvives (![1,-2,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_848

  · simpa [signedStep] using carry_reject_850

  · simpa [signedStep] using carry_reject_1078

theorem carry_reject_1080 : ¬CarrySurvives (![0,1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_986

  · simpa [signedStep] using carry_reject_988

  · simpa [signedStep] using carry_reject_1079

theorem carry_reject_1081 : ¬CarrySurvives (![1,0,1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_498

  · simpa [signedStep] using carry_reject_529

  · simpa [signedStep] using carry_reject_1080

theorem carry_reject_1082 : ¬CarrySurvives (![-1,1,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_421

  · simpa [signedStep] using carry_reject_433

  · simpa [signedStep] using carry_reject_1081

theorem carry_reject_1083 : ¬CarrySurvives (![3,1,-1,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1084 : ¬CarrySurvives (![-2,3,1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1083

theorem carry_reject_1085 : ¬CarrySurvives (![0,-2,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_43

  · simpa [signedStep] using carry_reject_692

  · simpa [signedStep] using carry_reject_1084

theorem carry_reject_1086 : ¬CarrySurvives (![1,0,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_851

  · simpa [signedStep] using carry_reject_1062

  · simpa [signedStep] using carry_reject_1085

theorem carry_reject_1087 : ¬CarrySurvives (![1,1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_796

  · simpa [signedStep] using carry_reject_820

  · simpa [signedStep] using carry_reject_1086

theorem carry_reject_1088 : ¬CarrySurvives (![-1,1,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_456

  · simpa [signedStep] using carry_reject_489

  · simpa [signedStep] using carry_reject_1087

theorem carry_reject_1089 : ¬CarrySurvives (![-3,-1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1090 : ¬CarrySurvives (![2,-3,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1089

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1091 : ¬CarrySurvives (![0,2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1090

  · simpa [signedStep] using carry_reject_545

  · simpa [signedStep] using carry_reject_547

theorem carry_reject_1092 : ¬CarrySurvives (![-1,0,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1091

  · simpa [signedStep] using carry_reject_337

  · simpa [signedStep] using carry_reject_343

theorem carry_reject_1093 : ¬CarrySurvives (![-2,-2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_649

theorem carry_reject_1094 : ¬CarrySurvives (![2,-2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1093

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1095 : ¬CarrySurvives (![0,2,-2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1094

  · simpa [signedStep] using carry_reject_576

  · simpa [signedStep] using carry_reject_578

theorem carry_reject_1096 : ¬CarrySurvives (![-2,-1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_950

theorem carry_reject_1097 : ¬CarrySurvives (![2,-2,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1096

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1098 : ¬CarrySurvives (![3,-4,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_97

  · simpa [signedStep] using carry_reject_98

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1099 : ¬CarrySurvives (![1,3,-4,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_353

  · simpa [signedStep] using carry_reject_354

  · simpa [signedStep] using carry_reject_1098

theorem carry_reject_1100 : ¬CarrySurvives (![-1,1,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_617

  · simpa [signedStep] using carry_reject_622

  · simpa [signedStep] using carry_reject_1099

theorem carry_reject_1101 : ¬CarrySurvives (![-2,-1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1100

theorem carry_reject_1102 : ¬CarrySurvives (![2,-2,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1101

  · simpa [signedStep] using carry_reject_943

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1103 : ¬CarrySurvives (![-2,-1,2,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1104 : ¬CarrySurvives (![2,-2,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_104

  · simpa [signedStep] using carry_reject_105

  · simpa [signedStep] using carry_reject_1103

theorem carry_reject_1105 : ¬CarrySurvives (![0,2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1097

  · simpa [signedStep] using carry_reject_1102

  · simpa [signedStep] using carry_reject_1104

theorem carry_reject_1106 : ¬CarrySurvives (![-2,0,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1107 : ¬CarrySurvives (![2,-2,0,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_204

  · simpa [signedStep] using carry_reject_205

  · simpa [signedStep] using carry_reject_1106

theorem carry_reject_1108 : ¬CarrySurvives (![0,2,-2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_892

  · simpa [signedStep] using carry_reject_893

  · simpa [signedStep] using carry_reject_1107

theorem carry_reject_1109 : ¬CarrySurvives (![-1,0,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1095

  · simpa [signedStep] using carry_reject_1105

  · simpa [signedStep] using carry_reject_1108

theorem carry_reject_1110 : ¬CarrySurvives (![-4,-1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1111 : ¬CarrySurvives (![2,-4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1110

  · simpa [signedStep] using carry_reject_619

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1112 : ¬CarrySurvives (![1,2,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1111

  · simpa [signedStep] using carry_reject_94

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1113 : ¬CarrySurvives (![-1,1,2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1112

  · simpa [signedStep] using carry_reject_186

  · simpa [signedStep] using carry_reject_194

theorem carry_reject_1114 : ¬CarrySurvives (![-3,0,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1115 : ¬CarrySurvives (![2,-3,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_14

  · simpa [signedStep] using carry_reject_15

  · simpa [signedStep] using carry_reject_1114

theorem carry_reject_1116 : ¬CarrySurvives (![1,2,-3,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_334

  · simpa [signedStep] using carry_reject_336

  · simpa [signedStep] using carry_reject_1115

theorem carry_reject_1117 : ¬CarrySurvives (![-1,1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_542

  · simpa [signedStep] using carry_reject_550

  · simpa [signedStep] using carry_reject_1116

theorem carry_reject_1118 : ¬CarrySurvives (![-2,-1,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1119 : ¬CarrySurvives (![2,-2,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_118

  · simpa [signedStep] using carry_reject_119

  · simpa [signedStep] using carry_reject_1118

theorem carry_reject_1120 : ¬CarrySurvives (![1,2,-2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1102

  · simpa [signedStep] using carry_reject_1104

  · simpa [signedStep] using carry_reject_1119

theorem carry_reject_1121 : ¬CarrySurvives (![-1,1,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_567

  · simpa [signedStep] using carry_reject_581

  · simpa [signedStep] using carry_reject_1120

theorem carry_reject_1122 : ¬CarrySurvives (![-1,-1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1113

  · simpa [signedStep] using carry_reject_1117

  · simpa [signedStep] using carry_reject_1121

theorem carry_reject_1123 : ¬CarrySurvives (![3,-3,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_2

  · simpa [signedStep] using carry_reject_546

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1124 : ¬CarrySurvives (![1,3,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_933

  · simpa [signedStep] using carry_reject_934

  · simpa [signedStep] using carry_reject_1123

theorem carry_reject_1125 : ¬CarrySurvives (![-1,1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_628

  · simpa [signedStep] using carry_reject_632

  · simpa [signedStep] using carry_reject_1124

theorem carry_reject_1126 : ¬CarrySurvives (![-1,-1,1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1100

  · simpa [signedStep] using carry_reject_1125

theorem carry_reject_1127 : ¬CarrySurvives (![4,-4,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1128 : ¬CarrySurvives (![1,4,-4,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_716

  · simpa [signedStep] using carry_reject_717

  · simpa [signedStep] using carry_reject_1127

theorem carry_reject_1129 : ¬CarrySurvives (![-1,1,4,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_644

  · simpa [signedStep] using carry_reject_648

  · simpa [signedStep] using carry_reject_1128

theorem carry_reject_1130 : ¬CarrySurvives (![-1,-1,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1129

theorem carry_reject_1131 : ¬CarrySurvives (![2,-1,-1,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1122

  · simpa [signedStep] using carry_reject_1126

  · simpa [signedStep] using carry_reject_1130

theorem carry_reject_1132 : ¬CarrySurvives (![0,2,-1,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_926

  · simpa [signedStep] using carry_reject_955

  · simpa [signedStep] using carry_reject_1131

theorem carry_reject_1133 : ¬CarrySurvives (![-1,0,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_710

  · simpa [signedStep] using carry_reject_741

  · simpa [signedStep] using carry_reject_1132

theorem carry_reject_1134 : ¬CarrySurvives (![-1,-1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1092

  · simpa [signedStep] using carry_reject_1109

  · simpa [signedStep] using carry_reject_1133

theorem carry_reject_1135 : ¬CarrySurvives (![1,-1,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1134

  · simpa [signedStep] using carry_reject_947

  · simpa [signedStep] using carry_reject_954

theorem carry_reject_1136 : ¬CarrySurvives (![2,2,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_547

  · simpa [signedStep] using carry_reject_549

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1137 : ¬CarrySurvives (![-1,2,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_672

  · simpa [signedStep] using carry_reject_673

  · simpa [signedStep] using carry_reject_1136

theorem carry_reject_1138 : ¬CarrySurvives (![-1,-1,2,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_103

  · simpa [signedStep] using carry_reject_1137

theorem carry_reject_1139 : ¬CarrySurvives (![1,-1,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1046

  · simpa [signedStep] using carry_reject_1049

  · simpa [signedStep] using carry_reject_1138

theorem carry_reject_1140 : ¬CarrySurvives (![-2,1,0,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1141 : ¬CarrySurvives (![2,-2,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_439

  · simpa [signedStep] using carry_reject_440

  · simpa [signedStep] using carry_reject_1140

theorem carry_reject_1142 : ¬CarrySurvives (![0,2,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_899

  · simpa [signedStep] using carry_reject_900

  · simpa [signedStep] using carry_reject_1141

theorem carry_reject_1143 : ¬CarrySurvives (![0,0,2,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1105

  · simpa [signedStep] using carry_reject_1108

  · simpa [signedStep] using carry_reject_1142

theorem carry_reject_1144 : ¬CarrySurvives (![-1,0,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_329

  · simpa [signedStep] using carry_reject_350

  · simpa [signedStep] using carry_reject_1143

theorem carry_reject_1145 : ¬CarrySurvives (![3,-3,1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_293

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1146 : ¬CarrySurvives (![0,3,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_824

  · simpa [signedStep] using carry_reject_964

  · simpa [signedStep] using carry_reject_1145

theorem carry_reject_1147 : ¬CarrySurvives (![0,0,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_935

  · simpa [signedStep] using carry_reject_939

  · simpa [signedStep] using carry_reject_1146

theorem carry_reject_1148 : ¬CarrySurvives (![-1,0,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_364

  · simpa [signedStep] using carry_reject_1147

theorem carry_reject_1149 : ¬CarrySurvives (![-3,1,2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1150 : ¬CarrySurvives (![2,-3,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_27

  · simpa [signedStep] using carry_reject_28

  · simpa [signedStep] using carry_reject_1149

theorem carry_reject_1151 : ¬CarrySurvives (![1,2,-3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_340

  · simpa [signedStep] using carry_reject_342

  · simpa [signedStep] using carry_reject_1150

theorem carry_reject_1152 : ¬CarrySurvives (![0,1,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_550

  · simpa [signedStep] using carry_reject_1116

  · simpa [signedStep] using carry_reject_1151

theorem carry_reject_1153 : ¬CarrySurvives (![-1,0,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_203

  · simpa [signedStep] using carry_reject_1152

theorem carry_reject_1154 : ¬CarrySurvives (![3,-3,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1155 : ¬CarrySurvives (![-1,3,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_829

  · simpa [signedStep] using carry_reject_1154

theorem carry_reject_1156 : ¬CarrySurvives (![1,-1,3,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_965

  · simpa [signedStep] using carry_reject_967

  · simpa [signedStep] using carry_reject_1155

theorem carry_reject_1157 : ¬CarrySurvives (![-1,1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_403

  · simpa [signedStep] using carry_reject_1156

theorem carry_reject_1158 : ¬CarrySurvives (![-3,3,-1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1159 : ¬CarrySurvives (![2,-3,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_306

  · simpa [signedStep] using carry_reject_307

  · simpa [signedStep] using carry_reject_1158

theorem carry_reject_1160 : ¬CarrySurvives (![0,2,-3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_383

  · simpa [signedStep] using carry_reject_384

  · simpa [signedStep] using carry_reject_1159

theorem carry_reject_1161 : ¬CarrySurvives (![1,0,2,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_343

  · simpa [signedStep] using carry_reject_349

  · simpa [signedStep] using carry_reject_1160

theorem carry_reject_1162 : ¬CarrySurvives (![-1,1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_438

  · simpa [signedStep] using carry_reject_1161

theorem carry_reject_1163 : ¬CarrySurvives (![4,-2,-4,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1164 : ¬CarrySurvives (![1,4,-2,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_230

  · simpa [signedStep] using carry_reject_231

  · simpa [signedStep] using carry_reject_1163

theorem carry_reject_1165 : ¬CarrySurvives (![-2,1,4,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1164

theorem carry_reject_1166 : ¬CarrySurvives (![0,-2,1,4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_649

  · simpa [signedStep] using carry_reject_654

  · simpa [signedStep] using carry_reject_1165

theorem carry_reject_1167 : ¬CarrySurvives (![2,0,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_791

  · simpa [signedStep] using carry_reject_795

  · simpa [signedStep] using carry_reject_1166

theorem carry_reject_1168 : ¬CarrySurvives (![0,2,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1023

  · simpa [signedStep] using carry_reject_1024

  · simpa [signedStep] using carry_reject_1167

theorem carry_reject_1169 : ¬CarrySurvives (![-1,0,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_228

  · simpa [signedStep] using carry_reject_264

  · simpa [signedStep] using carry_reject_1168

theorem carry_reject_1170 : ¬CarrySurvives (![0,-1,0,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1109

  · simpa [signedStep] using carry_reject_1133

  · simpa [signedStep] using carry_reject_1169

theorem carry_reject_1171 : ¬CarrySurvives (![3,-1,-2,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_655

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1172 : ¬CarrySurvives (![0,3,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1008

  · simpa [signedStep] using carry_reject_1031

  · simpa [signedStep] using carry_reject_1171

theorem carry_reject_1173 : ¬CarrySurvives (![-1,0,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_277

  · simpa [signedStep] using carry_reject_282

  · simpa [signedStep] using carry_reject_1172

theorem carry_reject_1174 : ¬CarrySurvives (![0,-1,0,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_940

  · simpa [signedStep] using carry_reject_946

  · simpa [signedStep] using carry_reject_1173

theorem carry_reject_1175 : ¬CarrySurvives (![3,3,-4,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1176 : ¬CarrySurvives (![-2,3,3,-4]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_556

  · simpa [signedStep] using carry_reject_1175

theorem carry_reject_1177 : ¬CarrySurvives (![-1,-2,3,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_1176

theorem carry_reject_1178 : ¬CarrySurvives (![2,-1,-2,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_693

  · simpa [signedStep] using carry_reject_696

  · simpa [signedStep] using carry_reject_1177

theorem carry_reject_1179 : ¬CarrySurvives (![1,2,-1,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_736

  · simpa [signedStep] using carry_reject_740

  · simpa [signedStep] using carry_reject_1178

theorem carry_reject_1180 : ¬CarrySurvives (![-1,1,2,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_593

  · simpa [signedStep] using carry_reject_611

  · simpa [signedStep] using carry_reject_1179

theorem carry_reject_1181 : ¬CarrySurvives (![0,-1,1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1117

  · simpa [signedStep] using carry_reject_1121

  · simpa [signedStep] using carry_reject_1180

theorem carry_reject_1182 : ¬CarrySurvives (![2,0,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1063

  · simpa [signedStep] using carry_reject_1067

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1183 : ¬CarrySurvives (![-1,2,0,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_518

  · simpa [signedStep] using carry_reject_523

  · simpa [signedStep] using carry_reject_1182

theorem carry_reject_1184 : ¬CarrySurvives (![0,-1,2,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1025

  · simpa [signedStep] using carry_reject_1045

  · simpa [signedStep] using carry_reject_1183

theorem carry_reject_1185 : ¬CarrySurvives (![0,0,-1,2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_904

  · simpa [signedStep] using carry_reject_995

  · simpa [signedStep] using carry_reject_1184

theorem carry_reject_1186 : ¬CarrySurvives (![3,-1,0,-2]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1187 : ¬CarrySurvives (![-1,3,-1,0]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_846

  · simpa [signedStep] using carry_reject_847

  · simpa [signedStep] using carry_reject_1186

theorem carry_reject_1188 : ¬CarrySurvives (![0,-1,3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1032

  · simpa [signedStep] using carry_reject_1034

  · simpa [signedStep] using carry_reject_1187

theorem carry_reject_1189 : ¬CarrySurvives (![0,0,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_968

  · simpa [signedStep] using carry_reject_975

  · simpa [signedStep] using carry_reject_1188

theorem carry_reject_1190 : ¬CarrySurvives (![3,1,-3,-1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

  · apply extinct_outside 3
    norm_num [signedStep]

theorem carry_reject_1191 : ¬CarrySurvives (![-1,3,1,-3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_41

  · simpa [signedStep] using carry_reject_42

  · simpa [signedStep] using carry_reject_1190

theorem carry_reject_1192 : ¬CarrySurvives (![-1,-1,3,1]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · apply extinct_outside 3
    norm_num [signedStep]

  · simpa [signedStep] using carry_reject_117

  · simpa [signedStep] using carry_reject_1191

theorem carry_reject_1193 : ¬CarrySurvives (![1,-1,-1,3]) := by
  apply extinct_from_children
  intro i
  fin_cases i

  · simpa [signedStep] using carry_reject_1035

  · simpa [signedStep] using carry_reject_1038

  · simpa [signedStep] using carry_reject_1192

theorem live_successor {q : Z4} (hq : q ∈ twentyEightCarries) (i : Fin 3)
    (hs : CarrySurvives (signedStep q i)) : signedStep q i ∈ twentyEightCarries := by
  simp only [twentyEightCarries,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · fin_cases i

    · exact (carry_reject_35 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_290 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_314 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_530 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_698 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (carry_reject_702 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_821 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_877 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_997 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_1001 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1005 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_1012 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1051 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_1055 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1068 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · exact (carry_reject_766 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_783 (by simpa [signedStep] using hs)).elim

    · decide

  · fin_cases i

    · decide

    · decide

    · exact (carry_reject_1073 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (carry_reject_1077 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (carry_reject_1082 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · exact (carry_reject_290 (by simpa [signedStep] using hs)).elim

    · decide

    · exact (carry_reject_1088 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · decide

  · fin_cases i

    · decide

    · decide

    · decide

  · fin_cases i

    · exact (carry_reject_1135 (by simpa [signedStep] using hs)).elim

    · decide

    · exact (carry_reject_1139 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · exact (carry_reject_997 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (carry_reject_1005 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · exact (carry_reject_1051 (by simpa [signedStep] using hs)).elim

    · decide

    · decide

  · fin_cases i

    · decide

    · exact (carry_reject_1122 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1126 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1144 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1148 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1073 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1153 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1077 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1157 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1082 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1162 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1170 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1174 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · decide

    · exact (carry_reject_1181 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1185 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1189 (by simpa [signedStep] using hs)).elim

  · fin_cases i

    · decide

    · exact (carry_reject_1139 (by simpa [signedStep] using hs)).elim

    · exact (carry_reject_1193 (by simpa [signedStep] using hs)).elim

end RauzyN4
