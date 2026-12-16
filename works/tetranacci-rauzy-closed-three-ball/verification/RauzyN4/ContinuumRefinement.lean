import RauzyN4.ContinuumChains

/-! Polygon refinement without a priori path connectivity. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Continuum
set_option maxHeartbeats 4000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polygon_of_near_chain {S C : Set E} {ε δ R : ℝ} (hε : 0<ε)
    (hCS : C ⊆ S) (hsmall : ∀ x ∈ S,∀ y ∈ S,dist x y<δ → ∃ D : Set E,
      D ⊆ S ∧ IsPreconnected D ∧ x ∈ D ∧ y ∈ D ∧ ∀ a ∈ D,∀ b ∈ D,dist a b≤ε)
    {x y z : E} (hx : x ∈ C) (hc : ∀ a ∈ C,dist a z≤R)
    (hchain : Relation.ReflTransGen (NearIn C δ) x y) :
    ∃ p : Polygon S ε x y,∀ t,dist (p.path t) z≤R := by
  induction hchain with
  | refl =>
    let p : Polygon S ε x x := .edge {x} (by simpa using hCS hx) isPreconnected_singleton
      (by simp) (by simp) (by intro a ha b hb; rcases ha with rfl; rcases hb with rfl; simpa using hε.le)
    exact ⟨p,segment_bound (hc x hx) (hc x hx)⟩
  | @tail b c hpath hstep ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨D,hDS,hD,hb,hcD,hdiam⟩ := hsmall b (hCS hstep.1) c (hCS hstep.2.1) hstep.2.2
    let q : Polygon S ε b c := .edge D hDS hD hb hcD hdiam
    refine ⟨p.join q,?_⟩
    exact trans_bound hp (segment_bound (hc b hstep.1) (hc c hstep.2.1))

theorem Polygon.exists_refinement {S : Set E} (hS : SmallConnected S) {ε R : ℝ}
    (hε : 0<ε) {x y : E} (p : Polygon S R x y) :
    ∃ q : Polygon S ε x y,∀ t,dist (q.path t) (p.path t)≤2*R := by
  obtain ⟨δ,hδ,hsmall⟩ := hS ε hε
  induction p with
  | @edge x y C hCS hC hx hy hdiam =>
    obtain ⟨q,hq⟩ := polygon_of_near_chain hε hCS hsmall hx
      (fun a ha => hdiam a ha x hx) (connected_near_chain hC hx hy hδ)
    refine ⟨q,?_⟩
    intro t
    have hold : dist (Path.segment x y t) x≤R := segment_bound (hdiam x hx x hx) (hdiam y hy x hx) t
    calc
      _ ≤ dist (q.path t) x+dist x (Path.segment x y t) := dist_triangle _ _ _
      _ ≤ 2*R := by rw [dist_comm x]; linarith [hq t]
  | join p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p'.join q',trans_close hp' hq'⟩

def Polygon.refinement {S : Set E} (hS : SmallConnected S) {ε R : ℝ}
    (hε : 0<ε) {x y : E} (p : Polygon S R x y) : Polygon S ε x y :=
  Classical.choose (p.exists_refinement hS hε)

theorem Polygon.refinement_close {S : Set E} (hS : SmallConnected S) {ε R : ℝ}
    (hε : 0<ε) {x y : E} (p : Polygon S R x y) (t : unitInterval) :
    dist ((p.refinement hS hε).path t) (p.path t)≤2*R :=
  Classical.choose_spec (p.exists_refinement hS hε) t

def scale (R : ℝ) (n : ℕ) : ℝ := R*(1/2 : ℝ)^n

theorem scale_pos {R : ℝ} (hR : 0<R) (n : ℕ) : 0<scale R n := mul_pos hR (pow_pos (by norm_num) _)

def Polygon.sequence {S : Set E} (hS : SmallConnected S) {R : ℝ} (hR : 0<R)
    {x y : E} (p : Polygon S R x y) : (n : ℕ) → Polygon S (scale R n) x y
  | 0 => by simpa [scale] using p
  | n+1 => (p.sequence hS hR n).refinement hS (scale_pos hR (n+1))

def Polygon.approximations {S : Set E} (hS : SmallConnected S) {R : ℝ} (hR : 0<R)
    {x y : E} (p : Polygon S R x y) (n : ℕ) : C(unitInterval,E) :=
  (p.sequence hS hR n).path.toContinuousMap

theorem Polygon.approximations_step {S : Set E} (hS : SmallConnected S) {R : ℝ} (hR : 0<R)
    {x y : E} (p : Polygon S R x y) (n : ℕ) :
    dist (p.approximations hS hR n) (p.approximations hS hR (n+1))≤(2*R)*(1/2 : ℝ)^n := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have h := (p.sequence hS hR n).refinement_close hS (scale_pos hR (n+1)) t
  change dist ((p.sequence hS hR n).path t) ((p.sequence hS hR (n+1)).path t)≤_
  rw [dist_comm]
  change dist (((p.sequence hS hR n).refinement hS (scale_pos hR (n+1))).path t)
      ((p.sequence hS hR n).path t)≤_
  simpa only [scale,mul_assoc] using h

theorem Polygon.approximations_cauchy {S : Set E} (hS : SmallConnected S) {R : ℝ} (hR : 0<R)
    {x y : E} (p : Polygon S R x y) : CauchySeq (p.approximations hS hR) :=
  cauchySeq_of_le_geometric (1/2) (2*R) (by norm_num) (p.approximations_step hS hR)

end RauzyN4.Continuum
