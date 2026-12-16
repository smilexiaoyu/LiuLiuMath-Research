import RauzyN4.IncidenceLineCompatibility

/-! Compatible original values on all elementary incidence segments. The
original edge is divided into thirds here; the abstract edgePath retains
its actual binary trans parametrization, handled separately by reparametrization. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 3000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)

def cut (k : Fin 4) : I := ⟨(k:ℝ)/3,by
  have hk : (k:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor
  · exact div_nonneg (Nat.cast_nonneg k.val) (by norm_num)
  · linarith⟩

def third (j : Fin 3) (t : I) : I := ⟨((j:ℝ)+(t:ℝ))/3,by
  have hj : (j:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg j.val) t.property.1) (by norm_num)
  · nlinarith [t.property.2]⟩

theorem third_continuous (j : Fin 3) : Continuous (third j) := by
  apply Continuous.subtype_mk
  exact (continuous_const.add continuous_subtype_val).div_const _

@[simp] theorem third_zero (j : Fin 3) : third j 0=cut j.castSucc := by apply Subtype.ext; simp [third,cut]
@[simp] theorem third_one (j : Fin 3) : third j 1=cut j.succ := by apply Subtype.ext; simp [third,cut]
@[simp] theorem cut_zero : cut 0=0 := by apply Subtype.ext; norm_num [cut]
@[simp] theorem cut_three : cut 3=1 := by apply Subtype.ext; norm_num [cut]

def nodeValue : Node (V := V) (E := E) → X
  | Sum.inl v => D.point v
  | Sum.inr (e,false) => D.edge e (cut 1)
  | Sum.inr (e,true) => D.edge e (cut 2)

theorem nodeValue_edgeNodes (e : E) (k : Fin 4) :
    nodeValue D (edgeNodes D e k)=D.edge e (cut k) := by
  fin_cases k <;> simp [edgeNodes,nodeValue]

def pieceValue (e : E) (j : Fin 3) (t : I) : X := D.edge e (third j t)

theorem pieceValue_continuous (e : E) (j : Fin 3) : Continuous (pieceValue D e j) :=
  (D.edge e).continuous.comp (third_continuous j)

@[simp] theorem pieceValue_zero (e : E) (j : Fin 3) :
    pieceValue D e j 0=nodeValue D (edgeNodes D e j.castSucc) := by
  rw [nodeValue_edgeNodes]
  exact congrArg (D.edge e) (third_zero j)

@[simp] theorem pieceValue_one (e : E) (j : Fin 3) :
    pieceValue D e j 1=nodeValue D (edgeNodes D e j.succ) := by
  rw [nodeValue_edgeNodes]
  exact congrArg (D.edge e) (third_one j)

theorem pieceValue_at_vertex (e : E) (j : Fin 3) (n : Node (V := V) (E := E)) (t : I)
    (h : leg D e j t=vertexPoint (relation D) n) : pieceValue D e j t=nodeValue D n := by
  have he := (line_eq_vertex (successive_nodes_distinct D e j) t).mp (congrArg Subtype.val h)
  rcases he with ⟨rfl,hv⟩|⟨rfl,hv⟩
  · rw [pieceValue_zero,hv]
  · rw [pieceValue_one,hv]

/-- Exact compatibility on complete overlaps, including self-loop endpoints. -/
theorem pieceValue_fiber (e f : E) (j k : Fin 3) (t u : I)
    (h : leg D e j t=leg D f k u) : pieceValue D e j t=pieceValue D f k u := by
  by_cases ht0 : t=0
  · subst t
    rw [pieceValue_zero]
    exact (pieceValue_at_vertex D f k _ u (h.symm.trans (leg D e j).source)).symm
  · by_cases ht1 : t=1
    · subst t
      rw [pieceValue_one]
      exact (pieceValue_at_vertex D f k _ u (h.symm.trans (leg D e j).target)).symm
    · obtain ⟨rfl,rfl,rfl⟩ := leg_interior_unique D e f j k ht0 ht1 h
      rfl

end RauzyN4.AbstractGraph.Incidence
