import RauzyN4.RootComplementTopology

/-! The A3 root-neighbor graph stays connected after removal of any single
undirected edge, with a two-edge detour proved from the exact root vectors. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def bypassFirst : Fin 12 → Fin 12 := ![1,0,0,0,1,0,1,2,2,3,5,6]

def bypassSecond : Fin 12 → Fin 12 := ![5,6,8,9,9,10,11,10,11,11,11,10]

theorem bypass_checked : ∀ r : Fin 12,bypassFirst r ≠ r ∧
    rootAt (bypassFirst r)+rootAt (bypassSecond r)=rootAt r := by decide

theorem rootFree_deleted_edge_detour (r : Fin 12) :
    JoinedIn (rootFree r) (planeLatticePoint 0) (planeLatticePoint (rootAt r)) := by
  have hne : rootAt (bypassFirst r) ≠ rootAt r := rootAt_injective.ne (bypass_checked r).1
  have h0 : SafeRootEdge r 0 (bypassFirst r) := by
    constructor
    · rintro ⟨_,he⟩
      exact hne (by simpa using he)
    · rintro ⟨he,_⟩
      exact rootAt_ne_zero r he.symm
  have h1 : SafeRootEdge r (rootAt (bypassFirst r)) (bypassSecond r) := by
    constructor
    · rintro ⟨he,_⟩
      exact rootAt_ne_zero _ he
    · rintro ⟨he,_⟩
      exact hne he
  have hp := (safe_root_edge_path r (bypassFirst r) (by decide : IsA3 0) h0).trans
    (by simpa only [zero_add] using safe_root_edge_path r (bypassSecond r) (rootAt_a3 _) h1)
  simpa only [zero_add,(bypass_checked r).2] using hp

/-- Even the removed root edge is realizable by a different genuine path. -/
theorem rootFree_all_root_edges (r s : Fin 12) {q : Z4} (hq : IsA3 q) :
    JoinedIn (rootFree r) (planeLatticePoint q) (planeLatticePoint (q+rootAt s)) := by
  classical
  by_cases hs : SafeRootEdge r q s
  · exact safe_root_edge_path r s hq hs
  · have hbad : (q=0 ∧ q+rootAt s=rootAt r) ∨ (q=rootAt r ∧ q+rootAt s=0) := by
      unfold SafeRootEdge at hs
      tauto
    rcases hbad with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [hb,ha]
      exact rootFree_deleted_edge_detour r
    · rw [hb,ha]
      exact (rootFree_deleted_edge_detour r).symm

def basisRoot : Fin 3 → Fin 12 := ![11,8,6]
def negativeBasisRoot : Fin 3 → Fin 12 := ![0,3,5]
def latticeBasis (j : Fin 3) : Z4 := rootAt (basisRoot j)

theorem negativeBasisRoot_checked : ∀ j : Fin 3,rootAt (negativeBasisRoot j)= -latticeBasis j := by decide

theorem a3_zsmul {q : Z4} (hq : IsA3 q) (n : ℤ) : IsA3 (n • q) := by
  change q 0+q 1+q 2+q 3=0 at hq
  change n*q 0+n*q 1+n*q 2+n*q 3=0
  calc
    n*q 0+n*q 1+n*q 2+n*q 3=n*(q 0+q 1+q 2+q 3) := by ring
    _=0 := by rw [hq,mul_zero]

theorem rootFree_coordinate_line (r : Fin 12) {q : Z4} (hq : IsA3 q) (j : Fin 3) (n : ℤ) :
    JoinedIn (rootFree r) (planeLatticePoint q) (planeLatticePoint (q+n • latticeBasis j)) := by
  induction n using Int.induction_on with
  | zero =>
    simp only [zero_smul,add_zero]
    exact JoinedIn.refl (latticePoint_in_rootFree r hq)
  | succ n ih =>
    have hp := rootFree_all_root_edges r (basisRoot j)
      (a3_add hq (a3_zsmul (rootAt_a3 (basisRoot j)) (n:ℤ)))
    have he : q+((n:ℤ)+1) • latticeBasis j=(q+(n:ℤ) • latticeBasis j)+rootAt (basisRoot j) := by
      rw [add_zsmul,one_zsmul]
      change q+((n:ℤ) • latticeBasis j+latticeBasis j)=_
      abel
    rw [he]
    exact ih.trans hp
  | pred n ih =>
    have hp := rootFree_all_root_edges r (negativeBasisRoot j)
      (a3_add hq (a3_zsmul (rootAt_a3 (basisRoot j)) (-(n:ℤ))))
    have he : q+(-(n:ℤ)-1) • latticeBasis j=(q+(-(n:ℤ)) • latticeBasis j)+rootAt (negativeBasisRoot j) := by
      rw [sub_zsmul,one_zsmul,negativeBasisRoot_checked]
      abel
    rw [he]
    exact ih.trans hp

theorem a3_basis_expansion {q : Z4} (hq : IsA3 q) :
    q=q 0 • latticeBasis 0+q 1 • latticeBasis 1+q 2 • latticeBasis 2 := by
  change q 0+q 1+q 2+q 3=0 at hq
  ext i
  fin_cases i <;> simp [latticeBasis,basisRoot,rootAt,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul] <;> omega

theorem rootFree_all_lattice_points (r : Fin 12) {q : Z4} (hq : IsA3 q) :
    JoinedIn (rootFree r) planeZero (planeLatticePoint q) := by
  have hp0 := rootFree_coordinate_line r (by decide : IsA3 0) 0 (q 0)
  simp only [zero_add,planeLatticePoint_zero] at hp0
  have hp1 := rootFree_coordinate_line r (a3_zsmul (rootAt_a3 (basisRoot 0)) (q 0)) 1 (q 1)
  have hp2 := rootFree_coordinate_line r
    (a3_add (a3_zsmul (rootAt_a3 (basisRoot 0)) (q 0))
      (a3_zsmul (rootAt_a3 (basisRoot 1)) (q 1))) 2 (q 2)
  rw [a3_basis_expansion hq]
  exact hp0.trans (hp1.trans hp2)

end RauzyN4
