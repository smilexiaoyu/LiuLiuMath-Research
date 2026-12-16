import RauzyN4.ClosedRimVertices

noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ClosedRimEdges
open CanonicalRim CanonicalRimStandard RimTraversal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def oArc (p : ℕ) (i : Fin p) (j k : Fin 5) : Path (oBase p) (oBase p) :=
  loopArc (oPoint p) (oBase p) (4*(i:ℝ)+(j:ℝ)) (4*(i:ℝ)+(k:ℝ))
    (oCornerBase p i j) (oCornerBase p i k)
def nArc (p : ℕ) (i : Fin p) (j k : Fin 3) : Path (nBase p) (nBase p) :=
  loopArc (nPoint p) (nBase p) (2*(i:ℝ)+(j:ℝ)) (2*(i:ℝ)+(k:ℝ))
    (nCornerBase p i j) (nCornerBase p i k)
def oClass (p : ℕ) (i : Fin p) (j k : Fin 5) : FundamentalGroup (OrientableRim p 0) (oBase p) :=
  arcClass (oPoint p) (oBase p) (4*(i:ℝ)+(j:ℝ)) (4*(i:ℝ)+(k:ℝ))
    (oCornerBase p i j) (oCornerBase p i k)
def nClass (p : ℕ) (i : Fin p) (j k : Fin 3) : FundamentalGroup (NonorientableRim p 0) (nBase p) :=
  arcClass (nPoint p) (nBase p) (2*(i:ℝ)+(j:ℝ)) (2*(i:ℝ)+(k:ℝ))
    (nCornerBase p i j) (nCornerBase p i k)

theorem oClass_concat (p : ℕ) (i : Fin p) (j k l : Fin 5) :
    oClass p i j k * oClass p i k l = oClass p i j l :=
  arcClass_concat _ _ _ _ _ _ _ _
theorem nClass_concat (p : ℕ) (i : Fin p) (j k l : Fin 3) :
    nClass p i j k * nClass p i k l = nClass p i j l :=
  arcClass_concat _ _ _ _ _ _ _ _

@[simp] theorem oArc_apply (p : ℕ) (i : Fin p) (j k : Fin 5) (t : unitInterval) :
    oArc p i j k t = oPoint p ((1-(t:ℝ))*(4*(i:ℝ)+(j:ℝ))+(t:ℝ)*(4*(i:ℝ)+(k:ℝ))) := by
  change oPoint p (AffineMap.lineMap (4*(i:ℝ)+(j:ℝ)) (4*(i:ℝ)+(k:ℝ)) (t:ℝ)) = _
  simp only [AffineMap.lineMap_apply_module,smul_eq_mul]
@[simp] theorem nArc_apply (p : ℕ) (i : Fin p) (j k : Fin 3) (t : unitInterval) :
    nArc p i j k t = nPoint p ((1-(t:ℝ))*(2*(i:ℝ)+(j:ℝ))+(t:ℝ)*(2*(i:ℝ)+(k:ℝ))) := by
  change nPoint p (AffineMap.lineMap (2*(i:ℝ)+(j:ℝ)) (2*(i:ℝ)+(k:ℝ)) (t:ℝ)) = _
  simp only [AffineMap.lineMap_apply_module,smul_eq_mul]

/-- Paired edges agree as FULL parameterized paths in the original rim. -/
theorem oNegativeA_path (p : ℕ) (i : Fin p) : oArc p i 2 3 = (oArc p i 0 1).symm := by
  apply Path.ext; funext t
  norm_num [Path.symm_apply,oArc_apply]
  have h := (oGlueA p i (unitInterval.symm t)).symm
  change oPoint p (4*(i:ℝ)+3-(1-(t:ℝ))) = oPoint p (4*(i:ℝ)+(1-(t:ℝ))) at h
  calc
    _ = oPoint p (4*(i:ℝ)+3-(1-(t:ℝ))) := congrArg (oPoint p) (by ring)
    _ = oPoint p (4*(i:ℝ)+(1-(t:ℝ))) := h
    _ = _ := congrArg (oPoint p) (by ring)


theorem oNegativeB_path (p : ℕ) (i : Fin p) : oArc p i 3 4 = (oArc p i 1 2).symm := by
  apply Path.ext; funext t
  norm_num [Path.symm_apply,oArc_apply]
  have h := (oGlueB p i (unitInterval.symm t)).symm
  change oPoint p (4*(i:ℝ)+4-(1-(t:ℝ))) = oPoint p (4*(i:ℝ)+1+(1-(t:ℝ))) at h
  calc
    _ = oPoint p (4*(i:ℝ)+4-(1-(t:ℝ))) := congrArg (oPoint p) (by ring)
    _ = oPoint p (4*(i:ℝ)+1+(1-(t:ℝ))) := h
    _ = _ := congrArg (oPoint p) (by ring)


theorem nRepeatedA_path (p : ℕ) (i : Fin p) : nArc p i 1 2 = nArc p i 0 1 := by
  apply Path.ext; funext t
  norm_num [nArc_apply]
  convert (nGlueA p i t).symm using 1 <;> congr 1 <;> ring

def aClass (p : ℕ) (i : Fin p) := oClass p i 0 1
def bClass (p : ℕ) (i : Fin p) := oClass p i 1 2
def cClass (p : ℕ) (i : Fin p) := nClass p i 0 1

theorem oNegativeA (p : ℕ) (i : Fin p) : oClass p i 2 3 = (aClass p i)⁻¹ := by
  change walkClass (oArc p i 2 3) = (walkClass (oArc p i 0 1))⁻¹
  rw [oNegativeA_path,walkClass_symm]
theorem oNegativeB (p : ℕ) (i : Fin p) : oClass p i 3 4 = (bClass p i)⁻¹ := by
  change walkClass (oArc p i 3 4) = (walkClass (oArc p i 1 2))⁻¹
  rw [oNegativeB_path,walkClass_symm]
theorem nRepeatedA (p : ℕ) (i : Fin p) : nClass p i 1 2 = cClass p i :=
  congrArg walkClass (nRepeatedA_path p i)

theorem oHandle_word (p : ℕ) (i : Fin p) : oClass p i 0 4 =
    aClass p i * bClass p i * (aClass p i)⁻¹ * (bClass p i)⁻¹ := by
  calc
    oClass p i 0 4 = oClass p i 0 3 * oClass p i 3 4 := (oClass_concat p i 0 3 4).symm
    _ = (oClass p i 0 2 * oClass p i 2 3) * oClass p i 3 4 := by simp only [oClass_concat]
    _ = ((oClass p i 0 1 * oClass p i 1 2) * oClass p i 2 3) * oClass p i 3 4 := by simp only [oClass_concat]
    _ = _ := by rw [oNegativeA,oNegativeB]; rfl

theorem nCrosscap_word (p : ℕ) (i : Fin p) : nClass p i 0 2 = cClass p i ^ 2 := by
  calc
    nClass p i 0 2 = nClass p i 0 1 * nClass p i 1 2 := (nClass_concat p i 0 1 2).symm
    _ = cClass p i ^ 2 := by rw [nRepeatedA,pow_two]; rfl

def oPrefix (p : ℕ) (j : Fin (p+1)) : FundamentalGroup (OrientableRim p 0) (oBase p) :=
  arcClass (oPoint p) (oBase p) 0 (4*(j:ℝ)) (by simpa using oVertexBase p 0 (Nat.zero_le _))
    (oVertexBase p j.val (by omega))
def nPrefix (p : ℕ) (j : Fin (p+1)) : FundamentalGroup (NonorientableRim p 0) (nBase p) :=
  arcClass (nPoint p) (nBase p) 0 (2*(j:ℝ)) (by simpa using nVertexBase p 0 (Nat.zero_le _))
    (nVertexBase p j.val (by omega))

theorem oPrefix_step (p : ℕ) (i : Fin p) :
    oPrefix p i.castSucc * oClass p i 0 4 = oPrefix p i.succ := by
  dsimp only [oPrefix,oClass]
  simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Nat.cast_zero,add_zero]
  calc
    _ = arcClass (oPoint p) (oBase p) 0 (4*(i:ℝ)+4) _ _ := arcClass_concat _ _ _ _ _ _ _ _
    _ = _ := by
      apply arcClass_pointwise; intro t; congr 1
      push_cast; ring

theorem nPrefix_step (p : ℕ) (i : Fin p) :
    nPrefix p i.castSucc * nClass p i 0 2 = nPrefix p i.succ := by
  dsimp only [nPrefix,nClass]
  simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Nat.cast_zero,add_zero]
  calc
    _ = arcClass (nPoint p) (nBase p) 0 (2*(i:ℝ)+2) _ _ := arcClass_concat _ _ _ _ _ _ _ _
    _ = _ := by
      apply arcClass_pointwise; intro t; congr 1
      push_cast; ring

end RauzyN4.ClosedRimEdges
