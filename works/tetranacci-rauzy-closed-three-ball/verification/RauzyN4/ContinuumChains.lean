import Mathlib

/-! Finite metric chains in a connected set and controlled polygonal paths.
Intermediate polygon segments may leave the set; only the closed limit will
be used as the actual path. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Continuum
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def NearIn (S : Set E) (δ : ℝ) (x y : E) : Prop := x ∈ S ∧ y ∈ S ∧ dist x y<δ

theorem connected_near_chain {S : Set E} (hS : IsPreconnected S) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) {δ : ℝ} (hδ : 0<δ) : Relation.ReflTransGen (NearIn S δ) x y := by
  let A : Set E := {z | z ∈ S ∧ Relation.ReflTransGen (NearIn S δ) x z}
  let B : Set E := S \ A
  let U : Set E := ⋃ a : A,Metric.ball (a : E) δ
  let V : Set E := ⋃ b : B,Metric.ball (b : E) δ
  have hU : IsOpen U := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hV : IsOpen V := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hxA : x ∈ A := ⟨hx,Relation.ReflTransGen.refl⟩
  have reach_of_U {z : E} (hz : z ∈ S) (hzu : z ∈ U) : z ∈ A := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp hzu
    exact ⟨hz,a.property.2.tail ⟨a.property.1,hz,by simpa [dist_comm] using ha⟩⟩
  have avoid_of_V {z : E} (hz : z ∈ S) (hzv : z ∈ V) : z ∉ A := by
    obtain ⟨b,hb⟩ := mem_iUnion.mp hzv
    intro hza
    apply b.property.2
    exact ⟨b.property.1,hza.2.tail ⟨hz,b.property.1,hb⟩⟩
  have hc : S ⊆ U ∪ V := by
    intro z hz
    by_cases hza : z ∈ A
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z,hza⟩,by simpa using hδ⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨z,hz,hza⟩,by simpa using hδ⟩)
  by_contra hn
  have hyB : y ∈ B := ⟨hy,fun h => hn h.2⟩
  have hxu : (S ∩ U).Nonempty := ⟨x,hx,mem_iUnion.mpr ⟨⟨x,hxA⟩,by simpa using hδ⟩⟩
  have hyv : (S ∩ V).Nonempty := ⟨y,hy,mem_iUnion.mpr ⟨⟨y,hyB⟩,by simpa using hδ⟩⟩
  obtain ⟨z,hz,hzu,hzv⟩ := hS U V hU hV hc hxu hyv
  exact avoid_of_V hz hzv (reach_of_U hz hzu)

def SmallConnected (S : Set E) : Prop := ∀ ε>0,∃ δ>0,
  ∀ x ∈ S,∀ y ∈ S,dist x y<δ → ∃ C : Set E,
    C ⊆ S ∧ IsPreconnected C ∧ x ∈ C ∧ y ∈ C ∧
    ∀ a ∈ C,∀ b ∈ C,dist a b≤ε

inductive Polygon (S : Set E) (ε : ℝ) : E → E → Type _
  | edge {x y : E} (C : Set E) (hCS : C ⊆ S) (hC : IsPreconnected C)
      (hx : x ∈ C) (hy : y ∈ C) (hdiam : ∀ a ∈ C,∀ b ∈ C,dist a b≤ε) : Polygon S ε x y
  | join {x y z : E} (p : Polygon S ε x y) (q : Polygon S ε y z) : Polygon S ε x z

def Polygon.path {S : Set E} {ε : ℝ} {x y : E} : Polygon S ε x y → Path x y
  | .edge _ _ _ _ _ _ => Path.segment x y
  | .join p q => p.path.trans q.path

theorem segment_bound {x y z : E} {r : ℝ} (hx : dist x z≤r) (hy : dist y z≤r)
    (t : unitInterval) : dist (Path.segment x y t) z≤r := by
  apply (convex_closedBall z r).segment_subset hx hy
  rw [← Path.range_segment]
  exact Set.mem_range_self t

theorem trans_bound {a b c z : E} {p : Path a b} {q : Path b c} {r : ℝ}
    (hp : ∀ t,dist (p t) z≤r) (hq : ∀ t,dist (q t) z≤r) (t : unitInterval) :
    dist (p.trans q t) z≤r := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem trans_close {a b c : E} {p p' : Path a b} {q q' : Path b c} {r : ℝ}
    (hp : ∀ t,dist (p t) (p' t)≤r) (hq : ∀ t,dist (q t) (q' t)≤r) (t : unitInterval) :
    dist (p.trans q t) (p'.trans q' t)≤r := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

theorem Polygon.point_near_set {S : Set E} {ε : ℝ} {x y : E} (p : Polygon S ε x y)
    (t : unitInterval) : ∃ z ∈ S,dist (p.path t) z≤ε := by
  induction p generalizing t with
  | @edge x y C hCS hC hx hy hd =>
    exact ⟨x,hCS hx,segment_bound (by simpa using hd x hx x hx) (hd y hy x hx) t⟩
  | join p q hp hq =>
    change ∃ z ∈ S,dist (p.path.trans q.path t) z≤ε
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _

end RauzyN4.Continuum
