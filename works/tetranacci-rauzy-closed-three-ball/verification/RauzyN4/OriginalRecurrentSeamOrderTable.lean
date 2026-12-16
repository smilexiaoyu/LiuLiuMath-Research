import RauzyN4.OriginalRecurrentSeamOrderData00
import RauzyN4.OriginalRecurrentSeamOrderData01
import RauzyN4.OriginalRecurrentSeamOrderData02
import RauzyN4.OriginalRecurrentSeamOrderData03
import RauzyN4.OriginalRecurrentSeamOrderData04
import RauzyN4.OriginalRecurrentSeamOrderData05

noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite HighHitDynamics CarrierCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def plans : List Plan := plans00 ++ plans01 ++ plans02 ++ plans03 ++ plans04 ++ plans05

private theorem append_checked {A B : List Plan}
    (hA : ∀ D ∈ A, D.Checks) (hB : ∀ D ∈ B, D.Checks) :
    ∀ D ∈ A ++ B, D.Checks := by
  intro D h
  exact (List.mem_append.mp h).elim (hA D) (hB D)

theorem all_plans_checked : ∀ D ∈ plans, D.Checks :=
  append_checked (append_checked (append_checked (append_checked
    (append_checked plans00_checked plans01_checked) plans02_checked) plans03_checked)
      plans04_checked) plans05_checked

def planIds : Finset (Fin 1220) := (plans.map (fun D => D.row.id)).toFinset

theorem plan_ids_card : planIds.card = 58 := by decide +kernel
theorem plan_order_type_counts :
    (plans.filter (fun D => !D.cyclic)).length = 50 ∧
    (plans.filter (fun D => D.cyclic)).length = 8 := by decide +kernel

theorem representative_pair_counts :
    (plans.foldl (fun n D => n + D.pairs.length) 0 = 387) ∧
    (plans.foldl (fun n D => n + (D.pairs.filter
      (fun w => decide (w.row.value.common ∉ Data.singletonIds))).length) 0 = 186) ∧
    (plans.foldl (fun n D => n + (D.pairs.filter
      (fun w => decide (w.row.value.common ∈ Data.singletonIds))).length) 0 = 201) :=
  by decide +kernel

structure PhasePlan where
  row : KnownRow
  steps : Fin 4
  target : Fin 1220

def PhasePlan.Checks (D : PhasePlan) : Prop :=
  3 ≤ D.row.value.members.toFinset.card ∧
    D.row.id ∉ cutIndices ∧ fourthIndex D.row.id = D.row.id ∧
      D.target ∈ planIds ∧ (nextIndex^[D.steps.val]) D.row.id = D.target
instance (D : PhasePlan) : Decidable D.Checks := by
  unfold PhasePlan.Checks; infer_instance


def phases : List PhasePlan := [
  { row := known_0280, steps := 0, target := 280 },
  { row := known_0282, steps := 0, target := 282 },
  { row := known_0287, steps := 0, target := 287 },
  { row := known_0289, steps := 0, target := 289 },
  { row := known_0290, steps := 0, target := 290 },
  { row := known_0294, steps := 0, target := 294 },
  { row := known_0296, steps := 0, target := 296 },
  { row := known_0297, steps := 0, target := 297 },
  { row := known_0308, steps := 0, target := 308 },
  { row := known_0310, steps := 0, target := 310 },
  { row := known_0313, steps := 0, target := 313 },
  { row := known_0315, steps := 0, target := 315 },
  { row := known_0316, steps := 0, target := 316 },
  { row := known_0317, steps := 0, target := 317 },
  { row := known_0318, steps := 0, target := 318 },
  { row := known_0319, steps := 2, target := 310 },
  { row := known_0320, steps := 0, target := 320 },
  { row := known_0321, steps := 0, target := 321 },
  { row := known_0324, steps := 2, target := 315 },
  { row := known_0328, steps := 0, target := 328 },
  { row := known_0330, steps := 0, target := 330 },
  { row := known_0331, steps := 2, target := 330 },
  { row := known_0332, steps := 0, target := 332 },
  { row := known_0333, steps := 0, target := 333 },
  { row := known_0334, steps := 2, target := 313 },
  { row := known_0335, steps := 2, target := 317 },
  { row := known_0336, steps := 2, target := 316 },
  { row := known_0337, steps := 2, target := 318 },
  { row := known_0439, steps := 3, target := 280 },
  { row := known_0441, steps := 3, target := 282 },
  { row := known_0446, steps := 3, target := 287 },
  { row := known_0448, steps := 3, target := 289 },
  { row := known_0449, steps := 3, target := 290 },
  { row := known_0459, steps := 3, target := 294 },
  { row := known_0461, steps := 3, target := 296 },
  { row := known_0462, steps := 3, target := 297 },
  { row := known_0475, steps := 1, target := 308 },
  { row := known_0476, steps := 3, target := 310 },
  { row := known_0481, steps := 3, target := 313 },
  { row := known_0483, steps := 3, target := 315 },
  { row := known_0484, steps := 3, target := 316 },
  { row := known_0485, steps := 3, target := 317 },
  { row := known_0486, steps := 3, target := 318 },
  { row := known_0487, steps := 1, target := 310 },
  { row := known_0488, steps := 1, target := 320 },
  { row := known_0489, steps := 1, target := 321 },
  { row := known_0494, steps := 1, target := 315 },
  { row := known_0498, steps := 1, target := 328 },
  { row := known_0499, steps := 3, target := 330 },
  { row := known_0500, steps := 1, target := 330 },
  { row := known_0501, steps := 1, target := 332 },
  { row := known_0502, steps := 1, target := 333 },
  { row := known_0503, steps := 1, target := 313 },
  { row := known_0504, steps := 1, target := 317 },
  { row := known_0505, steps := 1, target := 316 },
  { row := known_0506, steps := 1, target := 318 },
  { row := known_0514, steps := 1, target := 287 },
  { row := known_0516, steps := 1, target := 280 },
  { row := known_0523, steps := 1, target := 289 },
  { row := known_0547, steps := 1, target := 290 },
  { row := known_0553, steps := 1, target := 282 },
  { row := known_0557, steps := 1, target := 297 },
  { row := known_0558, steps := 1, target := 294 },
  { row := known_0560, steps := 1, target := 296 },
  { row := known_0620, steps := 2, target := 280 },
  { row := known_0622, steps := 2, target := 282 },
  { row := known_0627, steps := 2, target := 287 },
  { row := known_0629, steps := 2, target := 289 },
  { row := known_0630, steps := 2, target := 290 },
  { row := known_0680, steps := 2, target := 294 },
  { row := known_0682, steps := 2, target := 296 },
  { row := known_0683, steps := 2, target := 297 },
  { row := known_0685, steps := 0, target := 685 },
  { row := known_0689, steps := 0, target := 689 },
  { row := known_0693, steps := 0, target := 693 },
  { row := known_0694, steps := 0, target := 694 },
  { row := known_0697, steps := 0, target := 697 },
  { row := known_0702, steps := 0, target := 702 },
  { row := known_0708, steps := 0, target := 708 },
  { row := known_0711, steps := 0, target := 711 },
  { row := known_0713, steps := 0, target := 713 },
  { row := known_0715, steps := 0, target := 715 },
  { row := known_0716, steps := 0, target := 716 },
  { row := known_0717, steps := 0, target := 717 },
  { row := known_0718, steps := 0, target := 718 },
  { row := known_0806, steps := 3, target := 685 },
  { row := known_0810, steps := 3, target := 689 },
  { row := known_0814, steps := 3, target := 693 },
  { row := known_0815, steps := 3, target := 694 },
  { row := known_0818, steps := 3, target := 697 },
  { row := known_0823, steps := 3, target := 702 },
  { row := known_0829, steps := 3, target := 708 },
  { row := known_0832, steps := 3, target := 711 },
  { row := known_0834, steps := 3, target := 713 },
  { row := known_0836, steps := 3, target := 715 },
  { row := known_0837, steps := 3, target := 716 },
  { row := known_0838, steps := 3, target := 717 },
  { row := known_0839, steps := 3, target := 718 },
  { row := known_0909, steps := 2, target := 685 },
  { row := known_0912, steps := 2, target := 689 },
  { row := known_0916, steps := 2, target := 693 },
  { row := known_0917, steps := 2, target := 694 },
  { row := known_0920, steps := 2, target := 697 },
  { row := known_0925, steps := 2, target := 702 },
  { row := known_0931, steps := 2, target := 708 },
  { row := known_0934, steps := 2, target := 711 },
  { row := known_0936, steps := 2, target := 713 },
  { row := known_0938, steps := 2, target := 715 },
  { row := known_0939, steps := 2, target := 716 },
  { row := known_0940, steps := 2, target := 717 },
  { row := known_0941, steps := 2, target := 718 },
  { row := known_0944, steps := 0, target := 944 },
  { row := known_0948, steps := 0, target := 948 },
  { row := known_0953, steps := 0, target := 953 },
  { row := known_0955, steps := 0, target := 955 },
  { row := known_0957, steps := 0, target := 957 },
  { row := known_0963, steps := 0, target := 963 },
  { row := known_0965, steps := 0, target := 965 },
  { row := known_0968, steps := 0, target := 968 },
  { row := known_0970, steps := 0, target := 970 },
  { row := known_0971, steps := 0, target := 971 },
  { row := known_0972, steps := 0, target := 972 },
  { row := known_0973, steps := 0, target := 973 },
  { row := known_0980, steps := 0, target := 980 },
  { row := known_0982, steps := 0, target := 982 },
  { row := known_0984, steps := 0, target := 984 },
  { row := known_0988, steps := 0, target := 988 },
  { row := known_0994, steps := 0, target := 994 },
  { row := known_0995, steps := 0, target := 995 },
  { row := known_0996, steps := 0, target := 996 },
  { row := known_0999, steps := 0, target := 999 },
  { row := known_1001, steps := 0, target := 1001 },
  { row := known_1003, steps := 0, target := 1003 },
  { row := known_1004, steps := 0, target := 1004 },
  { row := known_1005, steps := 0, target := 1005 },
  { row := known_1007, steps := 1, target := 685 },
  { row := known_1010, steps := 1, target := 689 },
  { row := known_1014, steps := 1, target := 693 },
  { row := known_1015, steps := 1, target := 694 },
  { row := known_1018, steps := 1, target := 697 },
  { row := known_1023, steps := 1, target := 702 },
  { row := known_1029, steps := 1, target := 708 },
  { row := known_1032, steps := 1, target := 711 },
  { row := known_1034, steps := 1, target := 713 },
  { row := known_1036, steps := 1, target := 715 },
  { row := known_1037, steps := 1, target := 716 },
  { row := known_1038, steps := 1, target := 717 },
  { row := known_1039, steps := 1, target := 718 },
  { row := known_1042, steps := 3, target := 944 },
  { row := known_1045, steps := 3, target := 948 },
  { row := known_1050, steps := 3, target := 953 },
  { row := known_1052, steps := 3, target := 955 },
  { row := known_1054, steps := 3, target := 957 },
  { row := known_1060, steps := 3, target := 963 },
  { row := known_1062, steps := 3, target := 965 },
  { row := known_1065, steps := 3, target := 968 },
  { row := known_1067, steps := 3, target := 970 },
  { row := known_1068, steps := 3, target := 971 },
  { row := known_1069, steps := 3, target := 972 },
  { row := known_1070, steps := 3, target := 973 },
  { row := known_1077, steps := 3, target := 980 },
  { row := known_1078, steps := 3, target := 982 },
  { row := known_1080, steps := 3, target := 984 },
  { row := known_1084, steps := 3, target := 988 },
  { row := known_1090, steps := 3, target := 994 },
  { row := known_1091, steps := 3, target := 995 },
  { row := known_1092, steps := 3, target := 996 },
  { row := known_1095, steps := 3, target := 999 },
  { row := known_1097, steps := 3, target := 1001 },
  { row := known_1099, steps := 3, target := 1003 },
  { row := known_1100, steps := 3, target := 1004 },
  { row := known_1101, steps := 3, target := 1005 },
  { row := known_1104, steps := 2, target := 944 },
  { row := known_1107, steps := 2, target := 948 },
  { row := known_1112, steps := 2, target := 953 },
  { row := known_1113, steps := 2, target := 955 },
  { row := known_1115, steps := 2, target := 957 },
  { row := known_1121, steps := 2, target := 963 },
  { row := known_1123, steps := 2, target := 965 },
  { row := known_1126, steps := 2, target := 968 },
  { row := known_1128, steps := 2, target := 970 },
  { row := known_1129, steps := 2, target := 971 },
  { row := known_1130, steps := 2, target := 972 },
  { row := known_1131, steps := 2, target := 973 },
  { row := known_1137, steps := 2, target := 980 },
  { row := known_1138, steps := 2, target := 982 },
  { row := known_1140, steps := 2, target := 984 },
  { row := known_1144, steps := 2, target := 988 },
  { row := known_1150, steps := 2, target := 994 },
  { row := known_1151, steps := 2, target := 995 },
  { row := known_1152, steps := 2, target := 996 },
  { row := known_1155, steps := 2, target := 999 },
  { row := known_1157, steps := 2, target := 1001 },
  { row := known_1159, steps := 2, target := 1003 },
  { row := known_1160, steps := 2, target := 1004 },
  { row := known_1161, steps := 2, target := 1005 },
  { row := known_1164, steps := 1, target := 944 },
  { row := known_1167, steps := 1, target := 948 },
  { row := known_1172, steps := 1, target := 953 },
  { row := known_1173, steps := 1, target := 955 },
  { row := known_1175, steps := 1, target := 957 },
  { row := known_1180, steps := 1, target := 963 },
  { row := known_1182, steps := 1, target := 965 },
  { row := known_1185, steps := 1, target := 968 },
  { row := known_1187, steps := 1, target := 970 },
  { row := known_1188, steps := 1, target := 971 },
  { row := known_1189, steps := 1, target := 972 },
  { row := known_1190, steps := 1, target := 973 },
  { row := known_1196, steps := 1, target := 980 },
  { row := known_1197, steps := 1, target := 982 },
  { row := known_1198, steps := 1, target := 984 },
  { row := known_1202, steps := 1, target := 988 },
  { row := known_1208, steps := 1, target := 994 },
  { row := known_1209, steps := 1, target := 995 },
  { row := known_1210, steps := 1, target := 996 },
  { row := known_1213, steps := 1, target := 999 },
  { row := known_1215, steps := 1, target := 1001 },
  { row := known_1217, steps := 1, target := 1003 },
  { row := known_1218, steps := 1, target := 1004 },
  { row := known_1219, steps := 1, target := 1005 }
]
theorem phases_checked : ∀ D ∈ phases, D.Checks := by decide +kernel
def phaseIds : Finset (Fin 1220) := (phases.map (fun D => D.row.id)).toFinset
theorem phase_ids_card : phaseIds.card = 220 := by decide +kernel
end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
