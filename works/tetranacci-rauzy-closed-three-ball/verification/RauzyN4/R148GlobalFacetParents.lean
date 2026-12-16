import RauzyN4.R148LiteralMacroVertexOracle

/-! Every valid facet on the whole original stepped surface has exactly one
parent for the seven-edge dual rule. These are literal address partitions at
every depth, with the equality height assigned to the incoming digit one. -/

noncomputable section

namespace RauzyN4.R148GlobalFacetParents

open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev FacetAddr := R148LiteralMacroVertexOracle.Address

def oldNumerator (r : Z4) (d : Bool) : Z4 :=
  ![r 0+r 1+r 2+r 3-(if d then 1 else 0),r 0,r 1,r 2]

/-- This is the original companion matrix M, with the original digit outside M. -/
theorem latticeVec_oldNumerator (r : Z4) (d : Bool) :
    latticeVec (oldNumerator r d) = M (latticeVec r) - ((if d then (1 : ℝ) else 0) • e0) := by
  funext k
  fin_cases k <;> cases d <;> simp [oldNumerator,M,total,latticeVec,e0,
    Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem step_oldNumerator (r : Z4) (e : Fin 7) :
    step (oldNumerator r (edgeDigit e)) e = r := by
  funext k
  fin_cases k <;> simp [step,carryNext,oldNumerator,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem oldNumerator_step (q : Z4) (e : Fin 7) :
    oldNumerator (step q e) (edgeDigit e) = q := by
  funext k
  fin_cases k <;> simp [step,carryNext,oldNumerator,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

def zeroEdge : Fin 4 → Fin 7 := ![0,1,2,3]
def oneEdge : Fin 4 → Fin 7 := ![4,5,6,0]

theorem zeroEdge_data : ∀ k : Fin 4,
    edgeDigit (zeroEdge k) = false ∧ edgeTarget (zeroEdge k) = k ∧ edgeSource (zeroEdge k) = 0 := by decide

theorem oneEdge_data : ∀ k : Fin 4, k ≠ 3 →
    edgeDigit (oneEdge k) = true ∧ edgeTarget (oneEdge k) = k := by decide

theorem zeroEdge_recover : ∀ e : Fin 7, edgeDigit e = false → zeroEdge (edgeTarget e) = e := by decide
theorem oneEdge_recover : ∀ e : Fin 7, edgeDigit e = true → oneEdge (edgeTarget e) = e := by decide

theorem source_zero_of_digit_zero : ∀ e : Fin 7, edgeDigit e = false → edgeSource e = 0 := by decide

theorem oneEdge_weight (e : Fin 7) (hd : edgeDigit e = true) :
    R148SteppedSurfaceProjection.weight (edgeTarget e) =
      b*(R148SteppedSurfaceProjection.weight (edgeSource e)+1) := by
  fin_cases e
  · norm_num [edgeDigit] at hd
  · norm_num [edgeDigit] at hd
  · norm_num [edgeDigit] at hd
  · norm_num [edgeDigit] at hd
  · change 1 = b*(b+b^2+b^3+1)
    calc
      1 = b^4+b^3+b^2+b := b_quartic.symm
      _ = b*(b+b^2+b^3+1) := by ring
  · change b+b^2+b^3 = b*(b+b^2+1)
    ring
  · change b+b^2 = b*(b+1)
    ring

private theorem cancel_le {x y : ℝ} (h : b*x ≤ b*y) : x ≤ y := by
  by_contra hxy
  have hk := mul_lt_mul_of_pos_left (lt_of_not_ge hxy) b_pos
  linarith

private theorem cancel_lt {x y : ℝ} (h : b*x < b*y) : x < y := by
  by_contra hxy
  have hk := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) b_pos.le
  linarith

theorem forward_zero_low (q : Z4) (e : Fin 7) (hv : ValidFacet q (edgeSource e))
    (hd : edgeDigit e = false) : height (step q e) < b := by
  have upper := hv.2
  rw [source_zero_of_digit_zero e hd] at upper
  have hu : height q < 1 := by simpa [R148SteppedSurfaceProjection.weight] using upper
  have hh := height_step q e
  rw [hd] at hh
  simp only [Bool.false_eq_true,if_false,add_zero] at hh
  calc
    height (step q e) = b*height q := hh
    _ < b*1 := mul_lt_mul_of_pos_left hu b_pos
    _ = b := mul_one _

theorem forward_one_high (q : Z4) (e : Fin 7) (hv : ValidFacet q (edgeSource e))
    (hd : edgeDigit e = true) : b ≤ height (step q e) := by
  have hh := height_step q e
  rw [hd] at hh
  simp only [if_true] at hh
  nlinarith [mul_nonneg b_pos.le hv.1]

def parentEdge (s : FacetAddr) : Fin 7 := if height s.1 < b then zeroEdge s.2 else oneEdge s.2

def parent (s : FacetAddr) : FacetAddr := (oldNumerator s.1 (edgeDigit (parentEdge s)),edgeSource (parentEdge s))

private theorem nonlast_of_high (r : Z4) (j : Fin 4) (hv : ValidFacet r j) (h : b ≤ height r) : j ≠ 3 := by
  intro hj
  subst j
  have hu : height r < b := by
    simpa [R148SteppedSurfaceProjection.weight,Matrix.cons_val_three] using hv.2
  exact (not_lt_of_ge h) hu

theorem parent_edge_target (s : FacetAddr) (hv : ValidFacet s.1 s.2) : edgeTarget (parentEdge s) = s.2 := by
  by_cases hl : height s.1 < b
  · rw [parentEdge,if_pos hl]
    exact (zeroEdge_data s.2).2.1
  · rw [parentEdge,if_neg hl]
    exact (oneEdge_data s.2 (nonlast_of_high s.1 s.2 hv (le_of_not_gt hl))).2

theorem parent_valid (s : FacetAddr) (hv : ValidFacet s.1 s.2) : ValidFacet (parent s).1 (parent s).2 := by
  by_cases hl : height s.1 < b
  · let e := zeroEdge s.2
    have ed : edgeDigit e = false := (zeroEdge_data s.2).1
    have es : edgeSource e = 0 := (zeroEdge_data s.2).2.2
    have pe : parent s = (oldNumerator s.1 false,0) := by
      change (oldNumerator s.1 (edgeDigit (parentEdge s)),edgeSource (parentEdge s)) = _
      rw [parentEdge,if_pos hl]
      change (oldNumerator s.1 (edgeDigit e),edgeSource e) = _
      rw [ed,es]
    rw [pe]
    change 0 ≤ height (oldNumerator s.1 false) ∧ height (oldNumerator s.1 false) < R148SteppedSurfaceProjection.weight 0
    have hh := height_step (oldNumerator s.1 (edgeDigit e)) e
    rw [step_oldNumerator,ed] at hh
    simp only [Bool.false_eq_true,if_false,add_zero] at hh
    constructor
    · apply cancel_le
      nlinarith [hv.1]
    · change height (oldNumerator s.1 false) < 1
      apply cancel_lt
      nlinarith
  · let e := oneEdge s.2
    have hi : b ≤ height s.1 := le_of_not_gt hl
    have d := oneEdge_data s.2 (nonlast_of_high s.1 s.2 hv hi)
    have ed : edgeDigit e = true := d.1
    have et : edgeTarget e = s.2 := d.2
    have pe : parent s = (oldNumerator s.1 true,edgeSource e) := by
      change (oldNumerator s.1 (edgeDigit (parentEdge s)),edgeSource (parentEdge s)) = _
      rw [parentEdge,if_neg hl]
      change (oldNumerator s.1 (edgeDigit e),edgeSource e) = _
      rw [ed]
    rw [pe]
    change 0 ≤ height (oldNumerator s.1 true) ∧ height (oldNumerator s.1 true) < R148SteppedSurfaceProjection.weight (edgeSource e)
    have hh := height_step (oldNumerator s.1 (edgeDigit e)) e
    rw [step_oldNumerator,ed] at hh
    simp only [if_true] at hh
    have limit := oneEdge_weight e ed
    rw [et] at limit
    have upto := hv.2
    rw [limit] at upto
    constructor
    · have hn : (1 : ℝ) ≤ height (oldNumerator s.1 true)+1 := cancel_le (by nlinarith)
      linarith
    · have hn : height (oldNumerator s.1 true)+1 < R148SteppedSurfaceProjection.weight (edgeSource e)+1 :=
        cancel_lt (by nlinarith)
      linarith

theorem parent_gives_child (s : FacetAddr) (hv : ValidFacet s.1 s.2) :
    (step (parent s).1 (parentEdge s),edgeTarget (parentEdge s)) = s := by
  change (step (oldNumerator s.1 (edgeDigit (parentEdge s))) (parentEdge s),edgeTarget (parentEdge s)) = s
  rw [step_oldNumerator,parent_edge_target s hv] <;> rfl

theorem parentEdge_of_step (q : Z4) (e : Fin 7) (hv : ValidFacet q (edgeSource e)) :
    parentEdge (step q e,edgeTarget e) = e := by
  cases hd : edgeDigit e with
  | false =>
    change (if height (step q e) < b then zeroEdge (edgeTarget e) else oneEdge (edgeTarget e)) = e
    rw [if_pos (forward_zero_low q e hv hd),zeroEdge_recover e hd]
  | true =>
    change (if height (step q e) < b then zeroEdge (edgeTarget e) else oneEdge (edgeTarget e)) = e
    rw [if_neg (not_lt_of_ge (forward_one_high q e hv hd)),oneEdge_recover e hd]

theorem parent_of_step (q : Z4) (e : Fin 7) (hv : ValidFacet q (edgeSource e)) :
    parent (step q e,edgeTarget e) = (q,edgeSource e) := by
  change (oldNumerator (step q e) (edgeDigit (parentEdge (step q e,edgeTarget e))),
    edgeSource (parentEdge (step q e,edgeTarget e))) = _
  rw [parentEdge_of_step q e hv,oldNumerator_step]

theorem unique_valid_arrow (s : FacetAddr) (hv : ValidFacet s.1 s.2) :
    ∃! p : FacetAddr × Fin 7, ValidFacet p.1.1 p.1.2 ∧ edgeSource p.2 = p.1.2 ∧
      (step p.1.1 p.2,edgeTarget p.2) = s := by
  refine ⟨(parent s,parentEdge s),⟨parent_valid s hv,rfl,parent_gives_child s hv⟩,?_⟩
  rintro ⟨⟨q,i⟩,e⟩ ⟨hq,hsrc,he⟩
  change edgeSource e = i at hsrc
  subst i
  change (step q e,edgeTarget e) = s at he
  subst s
  simp only [parent_of_step q e hq,parentEdge_of_step q e hq]

private noncomputable def ancestorFn : ℕ → FacetAddr → FacetAddr
  | 0 => fun s => s
  | n+1 => fun s => ancestorFn n (parent s)

def ancestor (s : FacetAddr) (n : ℕ) : FacetAddr := ancestorFn n s

theorem ancestor_valid (s : FacetAddr) (hv : ValidFacet s.1 s.2) (n : ℕ) :
    ValidFacet (ancestor s n).1 (ancestor s n).2 := by
  induction n generalizing s with
  | zero => exact hv
  | succ n ih => exact ih (parent s) (parent_valid s hv)

theorem ancestor_reaches (s : FacetAddr) (hv : ValidFacet s.1 s.2) (n : ℕ) :
    Descendant (ancestor s n) n s := by
  induction n generalizing s with
  | zero => exact Descendant.start
  | succ n ih =>
    have old := ih (parent s) (parent_valid s hv)
    have step' := Descendant.next old (parentEdge s) (by rfl)
    rw [parent_gives_child s hv] at step'
    exact step'

theorem ancestor_of_descendant {s t : FacetAddr} {n : ℕ} (hs : ValidFacet s.1 s.2)
    (path : Descendant s n t) : ancestor t n = s := by
  induction path with
  | start => rfl
  | @next n a prev e hsrc ih =>
    have ha := descendant_valid hs prev
    have hv : ValidFacet a.1 (edgeSource e) := by simpa only [hsrc] using ha
    change ancestor (parent (step a.1 e,edgeTarget e)) n = s
    rw [parent_of_step a.1 e hv,hsrc]
    exact ih

theorem unique_valid_root (t : FacetAddr) (hv : ValidFacet t.1 t.2) (n : ℕ) :
    ∃! s : FacetAddr, ValidFacet s.1 s.2 ∧ t ∈ tiles s n := by
  refine ⟨ancestor t n,⟨ancestor_valid t hv n,(mem_tiles_iff _ _ _).mpr (ancestor_reaches t hv n)⟩,?_⟩
  rintro s ⟨hs,ht⟩
  exact (ancestor_of_descendant hs ((mem_tiles_iff _ _ _).mp ht)).symm

theorem valid_root_tiles_disjoint {s t : FacetAddr} (hs : ValidFacet s.1 s.2)
    (ht : ValidFacet t.1 t.2) (hne : s ≠ t) (n : ℕ) : Disjoint (tiles s n) (tiles t n) := by
  apply Finset.disjoint_left.mpr
  intro a hsa hta
  exact hne ((ancestor_of_descendant hs ((mem_tiles_iff _ _ _).mp hsa)).symm.trans
    (ancestor_of_descendant ht ((mem_tiles_iff _ _ _).mp hta)))

theorem entire_surface_macro_cover (n : ℕ) (x : R4) :
    x ∈ surface ↔ ∃ s : FacetAddr, ValidFacet s.1 s.2 ∧ x ∈ macroCarrier s n := by
  constructor
  · rintro ⟨q,i,hv,hx⟩
    obtain ⟨s,hs,_⟩ := unique_valid_root (q,i) hv n
    exact ⟨s,hs.1,⟨(q,i),hs.2,hx⟩⟩
  · rintro ⟨s,hs,hx⟩
    exact macroCarrier_subset_surface hs n hx

end RauzyN4.R148GlobalFacetParents
