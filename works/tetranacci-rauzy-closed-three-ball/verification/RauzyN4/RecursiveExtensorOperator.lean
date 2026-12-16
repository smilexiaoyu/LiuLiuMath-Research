import RauzyN4.RecursiveExtensorSpace
import RauzyN4.FiniteClosedPasting

/-! Concrete finite extension plans. A plan anchors every original boundary
point and every pairwise overlap to prescribed CHILD boundary values.
It does not assume any child map has an original-valued extension. -/
noncomputable section
open Set Filter Topology
open scoped BoundedContinuousFunction
namespace RauzyN4.RecursiveExtensor
universe u v
set_option maxHeartbeats 5000000
variable {S : Type v} (D : Family S)
abbrev Slot := Fin 13

structure Plan (B : ℝ) (p : Problem.{u,v} D) where
  piece : Slot → Set p.Source
  closed : ∀ i,IsClosed (piece i)
  covers : (⋃ i,piece i)=univ
  child : Slot → Problem.{u,v} D
  coordinate : ∀ i,C(piece i,(child i).Source)
  shift : Slot → Z4
  shift_bound : ∀ i,‖proj (shift i)‖≤B
  subset : ∀ i,(piece i).Nonempty → branchAffine (shift i) '' D.K (child i).state ⊆ D.K p.state
  boundary : ∀ i (a : p.A) (ha : a.val∈piece i),
    ∃ b : (child i).A,coordinate i ⟨a.val,ha⟩=b.val ∧
      branchAffine (shift i) ((child i).boundary b)=p.boundary a
  overlap : ∀ i j,i≠j → ∀ x (hi : x∈piece i) (hj : x∈piece j),
    ∃ (b : (child i).A) (c : (child j).A),
      coordinate i ⟨x,hi⟩=b.val ∧ coordinate j ⟨x,hj⟩=c.val ∧
      branchAffine (shift i) ((child i).boundary b)=branchAffine (shift j) ((child j).boundary c)

namespace Plan
variable {D} {B : ℝ} {p : Problem.{u,v} D} (Q : Plan D B p)

def pieceMap (F : Space.{u,v} D) (i : Slot) : C(Q.piece i,R4) := {
  toFun x := branchAffine (Q.shift i) (F.val ⟨Q.child i,Q.coordinate i x⟩)
  continuous_toFun := continuous_const.add (continuous_H.comp
    (F.val.continuous.comp (continuous_sigmaMk.comp (Q.coordinate i).continuous))) }

theorem piece_boundary (F : Space.{u,v} D) (i : Slot) (a : p.A) (ha : a.val∈Q.piece i) :
    Q.pieceMap F i ⟨a.val,ha⟩=p.boundary a := by
  obtain ⟨b,hb,he⟩ := Q.boundary i a ha
  change branchAffine (Q.shift i) (F.val ⟨Q.child i,Q.coordinate i ⟨a.val,ha⟩⟩)=_
  rw [hb,F.property.1]
  exact he

theorem pieces_agree (F : Space.{u,v} D) :
    ∀ i j x (hi : x∈Q.piece i) (hj : x∈Q.piece j),
      Q.pieceMap F i ⟨x,hi⟩=Q.pieceMap F j ⟨x,hj⟩ := by
  intro i j x hi hj
  by_cases he : i=j
  · subst j;rfl
  · obtain ⟨b,c,hb,hc,hbc⟩ := Q.overlap i j he x hi hj
    change branchAffine (Q.shift i) (F.val ⟨Q.child i,Q.coordinate i ⟨x,hi⟩⟩)=
      branchAffine (Q.shift j) (F.val ⟨Q.child j,Q.coordinate j ⟨x,hj⟩⟩)
    rw [hb,hc,F.property.1,F.property.1]
    exact hbc

def assembled (F : Space.{u,v} D) : C(p.Source,R4) :=
  ClosedPasting.paste Q.piece Q.closed Q.covers (Q.pieceMap F) (Q.pieces_agree F)

theorem assembled_on (F : Space.{u,v} D) (i : Slot) (x : Q.piece i) :
    Q.assembled F x.val=branchAffine (Q.shift i) (F.val ⟨Q.child i,Q.coordinate i x⟩) :=
  ClosedPasting.paste_on Q.piece Q.closed Q.covers (Q.pieceMap F) (Q.pieces_agree F) i x

theorem exists_piece (x : p.Source) : ∃ i,x∈Q.piece i := by
  have hx : x∈⋃ i,Q.piece i := by rw [Q.covers];trivial
  exact mem_iUnion.mp hx

theorem assembled_bound (F : Space.{u,v} D) (x : p.Source) :
    ‖Q.assembled F x‖≤B+‖Hcontinuous‖*‖F.val‖ := by
  obtain ⟨i,hi⟩ := Q.exists_piece x
  rw [Q.assembled_on F i ⟨x,hi⟩]
  change ‖proj (Q.shift i)+H (F.val ⟨Q.child i,Q.coordinate i ⟨x,hi⟩⟩)‖≤_
  exact (norm_add_le _ _).trans (add_le_add (Q.shift_bound i)
    ((Hcontinuous.le_opNorm _).trans (mul_le_mul_of_nonneg_left (family_norm_bound D F _) (norm_nonneg _))))

theorem assembled_boundary (F : Space.{u,v} D) (a : p.A) : Q.assembled F a.val=p.boundary a := by
  obtain ⟨i,hi⟩ := Q.exists_piece a.val
  rw [Q.assembled_on F i ⟨a.val,hi⟩]
  exact Q.piece_boundary F i a hi

theorem assembled_difference (F G : Space.{u,v} D) (x : p.Source) :
    ∃ y : Domain.{u,v} D,Q.assembled F x-Q.assembled G x=H (F.val y-G.val y) := by
  obtain ⟨i,hi⟩ := Q.exists_piece x
  refine ⟨⟨Q.child i,Q.coordinate i ⟨x,hi⟩⟩,?_⟩
  rw [Q.assembled_on F i ⟨x,hi⟩,Q.assembled_on G i ⟨x,hi⟩,branchAffine_difference]

end Plan

variable {B : ℝ} (Q : ∀ p : Problem.{u,v} D,Plan D B p)

def apply (F : Space.{u,v} D) : Space.{u,v} D := by
  let g : Functions.{u,v} D := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => (Q z.1).assembled F z.2) (continuous_sigma (fun p => ((Q p).assembled F).continuous))
    (B+‖Hcontinuous‖*‖F.val‖) (fun z => (Q z.1).assembled_bound F z.2)
  refine ⟨g,?_,?_⟩
  · intro p a
    exact (Q p).assembled_boundary F a
  · intro z
    obtain ⟨i,hi⟩ := (Q z.1).exists_piece z.2
    change (Q z.1).assembled F z.2∈stablePlane
    rw [(Q z.1).assembled_on F i ⟨z.2,hi⟩]
    change total (proj ((Q z.1).shift i)+H _) = 0
    rw [total_add]
    change total (P (latticeVec ((Q z.1).shift i)))+total (H _)=0
    rw [total_P]
    exact zero_add _ |>.trans (H_mem_plane _)

theorem apply_difference (F G : Space.{u,v} D) (x : Domain.{u,v} D) :
    ∃ y : Domain.{u,v} D,(apply D Q F).val x-(apply D Q G).val x=H (F.val y-G.val y) :=
  (Q x.1).assembled_difference F G x.2

theorem iterate_difference (n : ℕ) (F G : Space.{u,v} D) (x : Domain.{u,v} D) :
    ∃ y : Domain.{u,v} D,((apply D Q)^[n] F).val x-((apply D Q)^[n] G).val x=(H^[n]) (F.val y-G.val y) := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨y,hy⟩ := apply_difference D Q ((apply D Q)^[n] F) ((apply D Q)^[n] G) x
    obtain ⟨z,hz⟩ := ih y
    exact ⟨z,by rw [hy,hz,Function.iterate_succ_apply']⟩

theorem iterate16_contracting : ContractingWith (1/9 : NNReal) ((apply D Q)^[16]) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro F G
  change dist ((apply D Q)^[16] F).val ((apply D Q)^[16] G).val ≤ (1/9:ℝ)*dist F.val G.val
  apply (BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro x
  obtain ⟨y,he⟩ := iterate_difference D Q 16 F G x
  rw [dist_eq_norm,he]
  have hz := stable_difference (F.property.2 y) (G.property.2 y)
  have hb : ‖F.val y-G.val y‖≤dist F.val G.val := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist y
  exact (H_sixteen_norm hz).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

def fixed : Space.{u,v} D := ContractingWith.fixedPoint ((apply D Q)^[16]) (iterate16_contracting D Q)

theorem fixed_one_step : apply D Q (fixed D Q)=fixed D Q := by
  have h16 : ((apply D Q)^[16]) (fixed D Q)=fixed D Q := (iterate16_contracting D Q).fixedPoint_isFixedPt
  apply (iterate16_contracting D Q).fixedPoint_unique
  change ((apply D Q)^[16]) (apply D Q (fixed D Q))=apply D Q (fixed D Q)
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',h16]

end RauzyN4.RecursiveExtensor
