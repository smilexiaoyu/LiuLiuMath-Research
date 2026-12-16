import RauzyNonball.GeometryParent
import RauzyNonball.GeometryMeasure
import RauzyNonball.GeometryRegular
import RauzyNonball.ArithmeticLinear

/-! Original source ownership and local separation in the complete standard tile. -/

open scoped BigOperators Topology

namespace RauzyNonball.Geometry
open Set Function Relation MeasureTheory

noncomputable section
variable {p n : ℕ}

theorem wordState_append (z : Fin n → ℤ) (u v : List Bool) :
    wordState z (u++v) = wordState (wordState z u) v := by
  induction u generalizing z with
  | nil => rfl
  | cons b u ih => exact ih _

/-- The actual column corner is M to the inverse word length of the original
count vector; there is no change of coding convention. -/
theorem wordState_eq_arithmetic (n : ℕ) (w : List Bool) :
    wordState (0 : Fin n → ℤ) w = RauzyNonball.wordState n w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => rw [wordState_append, RauzyNonball.wordState_append_digit,← ih]; rfl

def ancestorBit (r : ℝ) (z : Fin n → ℤ) := decide (parentDigit r z = 1)

def ancestorWord (r : ℝ) : ℕ → (Fin n → ℤ) → List Bool
  | 0,_ => []
  | k+1,z => ancestorBit r ((parent r)^[k] z) :: ancestorWord r k z

@[simp] theorem length_ancestorWord (r : ℝ) (k : ℕ) (z : Fin n → ℤ) :
    (ancestorWord r k z).length = k := by
  induction k <;> simp [ancestorWord, *]

theorem iter_parent_strip {r : ℝ} (hr : r ≠ 0) (hroot : partialWeight r (p+1) = 1)
    {z : Fin (p+1) → ℤ} (hz : InStrip r z) (k : ℕ) : InStrip r ((parent r)^[k] z) := by
  cases k with
  | zero => exact hz
  | succ k => rw [iterate_succ_apply']; exact parent_mem_strip hr hroot _

theorem bitInt_ancestor {r : ℝ} (hr : 1/2 < r) {z : Fin n → ℤ} (hz : InStrip r z) :
    bitInt (ancestorBit r z) = parentDigit r z := by
  have h := parentDigit_bounds hr hz
  by_cases he : parentDigit r z = 1 <;> simp [ancestorBit,bitInt,he] <;> omega

theorem ancestorWord_endpoint {r : ℝ} (hr : 1/2 < r) (hroot : partialWeight r (p+1) = 1)
    {z : Fin (p+1) → ℤ} (hz : InStrip r z) (k : ℕ) :
    PrefixAllowed r ((parent r)^[k] z) (ancestorWord r k z) ∧
      wordState ((parent r)^[k] z) (ancestorWord r k z) = z := by
  induction k with
  | zero => exact ⟨hz,rfl⟩
  | succ k ih =>
    have ht := iter_parent_strip (by linarith : r ≠ 0) hroot hz k
    rw [iterate_succ_apply',ancestorWord,PrefixAllowed,wordState,bitInt_ancestor hr ht,parent_carry]
    exact ⟨⟨parent_mem_strip (by linarith : r ≠ 0) hroot _,ih.1⟩,ih.2⟩

theorem ancestorWord_of_allowed {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) (w : List Bool) (ha : PrefixAllowed r z w) :
    (parent r)^[w.length] (wordState z w) = z ∧ ancestorWord r w.length (wordState z w) = w := by
  induction w generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨h1,h2⟩ := ih _ ha.2
    have hh := parent_child hr hroot ha.1 (bitInt b)
    have hbit : ancestorBit r (carryStep z (bitInt b)) = b := by
      unfold ancestorBit
      rw [hh.2]
      cases b <;> rfl
    simp [List.length_cons,wordState,iterate_succ_apply',ancestorWord,h1,h2,hh.1,hbit]

@[simp] theorem parent_zero_vec (r : ℝ) : parent r (0 : Fin n → ℤ) = 0 := by
  simp [parent,parentDigit,cornerHeight,height]

theorem levelTile_eq_cylinder_of_root {z : Fin (p+1) → ℤ} (hz : InStrip (rho (p+1)) z) {h : ℕ}
    (hh : (parent (rho (p+1)))^[h] z = 0) :
    levelTile (p+1) h z = cylinder (p+1) (ancestorWord (rho (p+1)) h z) := by
  have he := ancestorWord_endpoint (half_lt_rho (Nat.succ_pos p)) (standard_root (Nat.succ_pos p)) hz h
  rw [hh] at he
  rw [cylinder_eq_pathTile _ _ he.1,length_ancestorWord,he.2]
  rfl

theorem closure_interior_pathTile (hp : 0 < p) (z : Fin (p+1) → ℤ) :
    closure (interior (pathTile (p+1) z)) = pathTile (p+1) z := by
  let n := p+1
  by_cases hz : InStrip (rho n) z
  · obtain ⟨k,hk⟩ := standard_parent_terminates hp hz
    let e := (HpowEquiv n k).toHomeomorph
    have he : e '' pathTile n z = cylinder n (ancestorWord (rho n) k z) :=
      levelTile_eq_cylinder_of_root hz hk
    apply Set.image_injective.mpr e.injective
    rw [e.image_closure,e.image_interior,he,closure_interior_cylinder hp]
  · have he : pathTile n z = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      rintro x ⟨a,ha,_⟩; exact hz (ha 0))
    change closure (interior (pathTile n z)) = pathTile n z
    simp [he]

private theorem misses_interior_of_regular_null {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {A B : Set X} (μ : Measure X) [μ.IsOpenPosMeasure] (hA : A ⊆ closure (interior A))
    (hμ : μ (A ∩ B) = 0) : Disjoint A (interior B) := by
  apply Set.disjoint_left.mpr
  intro x hx hB
  obtain ⟨y,hy,hA'⟩ := (mem_closure_iff.mp (hA hx)) _ isOpen_interior hB
  have pos := (isOpen_interior.inter isOpen_interior).measure_pos μ
    (show (interior A ∩ interior B).Nonempty from ⟨y,hA',hy⟩)
  exact pos.not_ge (measure_mono_null (inter_subset_inter interior_subset interior_subset) hμ).le

theorem pathTile_disjoint_interior (hp : 0 < p) {z w : Fin (p+1) → ℤ} (hne : z ≠ w) :
    Disjoint (pathTile (p+1) z) (interior (pathTile (p+1) w)) := by
  let n := p+1
  let r := rho n
  have hn := Nat.succ_pos p
  apply Set.disjoint_left.mpr
  intro y hyz hyw
  have hz : InStrip r z := by obtain ⟨_,ha,_⟩ := hyz; exact ha 0
  have hw : InStrip r w := by obtain ⟨_,hb,_⟩ := interior_subset hyw; exact hb 0
  obtain ⟨k,hk⟩ := standard_parent_terminates hp hz
  obtain ⟨l,hl⟩ := standard_parent_terminates hp hw
  let m := k+l
  have hzm : (parent r)^[m] z = 0 := by
    dsimp [m]; rw [Nat.add_comm k l,Function.iterate_add_apply,hk]
    exact Function.iterate_fixed (parent_zero_vec r) l
  have hwm : (parent r)^[m] w = 0 := by
    dsimp [m]; rw [Function.iterate_add_apply,hl]
    exact Function.iterate_fixed (parent_zero_vec r) k
  let U := ancestorWord r m z
  let V := ancestorWord r m w
  have hU := levelTile_eq_cylinder_of_root hz hzm
  have hV := levelTile_eq_cylinder_of_root hw hwm
  have huve : U ≠ V := by
    intro e
    have hu := (ancestorWord_endpoint (half_lt_rho hn) (standard_root hn) hz m).2
    have hv := (ancestorWord_endpoint (half_lt_rho hn) (standard_root hn) hw m).2
    rw [hzm] at hu; rw [hwm] at hv
    exact hne (hu.symm.trans ((congrArg (wordState 0) e).trans hv))
  let μ := (Module.Free.chooseBasis ℝ (Plane n)).addHaar
  have null := incompatible_cylinders_null hn μ (u := U) (v := V)
    (by simp [U,V]) huve
  have hd := misses_interior_of_regular_null μ (closure_interior_cylinder hp U).ge null
  apply Set.disjoint_left.mp hd
  · exact hU ▸ (show (H n^m) y ∈ levelTile n m z from ⟨y,hyz,rfl⟩)
  · rw [← hV]
    exact (H_pow_open n m).image_interior_subset _ ⟨y,hyw,rfl⟩

theorem level_meeting_interior_has_root (hp : 0 < p) (h : ℕ) {y : Plane (p+1)}
    (hy : y ∈ interior (fullTile (p+1))) {z : Fin (p+1) → ℤ} (hz : y ∈ levelTile (p+1) h z) :
    (parent (rho (p+1)))^[h] z = 0 := by
  obtain ⟨w,hw,he⟩ := hz
  have hs : InStrip (rho (p+1)) z := by obtain ⟨_,ha,_⟩ := hw; exact ha 0
  by_contra hne
  exact (Set.disjoint_left.mp (pathTile_disjoint_interior hp hne))
    (iterate_image_pathTile_parent hs h ⟨w,hw,he⟩) (by simpa using hy)

def depthColumn (n h : ℕ) (b : Fin h → Bool) : Set (Plane n) := cylinder n (List.ofFn b)
def depthCorner (n h : ℕ) (b : Fin h → Bool) := RauzyNonball.wordState n (List.ofFn b)

private def wordAt (n h : ℕ) (z : Fin n → ℤ) (i : Fin h) : Bool :=
  (ancestorWord (rho n) h z)[i.val]'(by simpa using i.isLt)

private theorem ofFn_wordAt (n h : ℕ) (z : Fin n → ℤ) :
    List.ofFn (wordAt n h z) = ancestorWord (rho n) h z := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [wordAt]

theorem depthColumn_cover (n h : ℕ) {y : Plane n} (hy : y ∈ fullTile n) :
    ∃ b, y ∈ depthColumn n h b := by
  obtain ⟨a,ha,he⟩ := hy
  exact ⟨fun i => a i.val,a,⟨ha,fun i => by simp⟩,he⟩

private theorem column_corner {h : ℕ} {b : Fin h → Bool} {y : Plane (p+1)}
    (hy : y ∈ depthColumn (p+1) h b) :
    y ∈ levelTile (p+1) h (depthCorner (p+1) h b) ∧
      wordAt (p+1) h (depthCorner (p+1) h b) = b := by
  let w := List.ofFn b
  obtain ⟨a,⟨ha,hpre⟩,_⟩ := (show y ∈ cylinder (p+1) w from hy)
  obtain ⟨tail,he⟩ := prefix_decompose hpre
  have hacc := (admissible_standard_iff_legal p a).mpr ha
  rw [he] at hacc
  have hp := ((admissible_prependWord _ _ _).mp hacc).1
  have hh := cylinder_eq_pathTile _ _ hp
  have hword := (ancestorWord_of_allowed (rho_spec (Nat.succ_pos p)).1 (standard_root (Nat.succ_pos p))
    _ _ hp).2
  simp only [w,List.length_ofFn,wordState_eq_arithmetic] at hh hword
  have hh' : depthColumn (p+1) h b = levelTile (p+1) h (depthCorner (p+1) h b) := hh
  refine ⟨hh' ▸ hy,?_⟩
  apply List.ofFn_injective
  rw [ofFn_wordAt]
  exact hword

/-- All original columns incident at an ambient-interior point are connected
by original columns through that point, using the source worker's literal corner. -/
theorem original_incidenceWalk (hp : 0 < p) (h : ℕ) {y : Plane (p+1)}
    (hy : y ∈ interior (fullTile (p+1))) {u v : Fin h → Bool}
    (hu : y ∈ depthColumn (p+1) h u) (hv : y ∈ depthColumn (p+1) h v) :
    Topology.IncidenceWalk (depthColumn (p+1) h)
      (fun a b => nu (depthCorner (p+1) h a - depthCorner (p+1) h b) ≤ 1) y u v := by
  let n := p+1
  obtain ⟨hu',hfu⟩ := column_corner hu
  obtain ⟨hv',hfv⟩ := column_corner hv
  have walk := full_level_incidenceWalk hp h y hu' hv'
  have classify (z : Fin n → ℤ) (hz : y ∈ levelTile n h z) :
      y ∈ depthColumn n h (wordAt n h z) ∧ depthCorner n h (wordAt n h z) = z := by
    have he := level_meeting_interior_has_root hp h hy hz
    have hs : InStrip (rho n) z := by obtain ⟨_,⟨_,ha,_⟩,_⟩ := hz; exact ha 0
    have hh := (ancestorWord_endpoint (half_lt_rho (Nat.succ_pos p)) (standard_root (Nat.succ_pos p)) hs h).2
    rw [he,wordState_eq_arithmetic] at hh
    simp only [depthColumn,depthCorner,ofFn_wordAt]
    exact ⟨levelTile_eq_cylinder_of_root hs he ▸ hz,hh⟩
  rw [← hfu,← hfv]
  apply ReflTransGen.lift (wordAt n h) _ _ _ walk
  intro a b he
  have ha := classify a he.1
  have hb := classify b he.2.1
  refine ⟨ha.1,hb.1,?_⟩
  change nu (depthCorner n h (wordAt n h a) - depthCorner n h (wordAt n h b)) ≤ 1
  rw [ha.2,hb.2]
  exact he.2.2

#print axioms wordState_eq_arithmetic
#print axioms levelTile_eq_cylinder_of_root
#print axioms ancestorWord_endpoint
#print axioms ancestorWord_of_allowed
#print axioms depthColumn_cover
#print axioms closure_interior_pathTile
#print axioms pathTile_disjoint_interior
#print axioms standard_parent_terminates
#print axioms level_meeting_interior_has_root
#print axioms original_incidenceWalk
end
end RauzyNonball.Geometry
