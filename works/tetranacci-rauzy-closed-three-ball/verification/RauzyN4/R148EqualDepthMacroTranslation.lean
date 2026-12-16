import RauzyN4.R148LiteralMacroVertexOracle

/-! Translation of equal-depth literal macros and the finite common-height strip. -/

noncomputable section

namespace RauzyN4.R148EqualDepthMacroTranslation

open Set R148SteppedSurfaceProjection R148LiteralMacroVertexOracle

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def translateRoot (t : Z4) (s : R148LiteralMacroVertexOracle.Address) : R148LiteralMacroVertexOracle.Address := (t + s.1, s.2)

/-- The integral N action without an input digit. -/
def linearStep (t : Z4) : Z4 := carryNext t false false

noncomputable def linearIter (t : Z4) : ℕ → Z4
  | 0 => t
  | n + 1 => linearStep (linearIter t n)

theorem step_add (t z : Z4) (e : Fin 7) :
    step (t + z) e = linearStep t + step z e := by
  funext k
  fin_cases k <;> simp [step, linearStep, carryNext,
    Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

theorem outgoing_translate (t : Z4) (s : R148LiteralMacroVertexOracle.Address) :
    outgoing (translateRoot t s) = (outgoing s).image (translateRoot (linearStep t)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hv⟩ := (mem_outgoing_iff _ _).mp hv
    refine Finset.mem_image.mpr ⟨(step s.1 e, Coloured.edgeTarget e), ?_, ?_⟩
    · exact (mem_outgoing_iff _ _).mpr ⟨e, he, rfl⟩
    · change (linearStep t + step s.1 e, Coloured.edgeTarget e) = v
      rw [← step_add]
      exact hv
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e, he, hw⟩ := (mem_outgoing_iff _ _).mp hw
    subst w
    refine (mem_outgoing_iff _ _).mpr ⟨e, he, ?_⟩
    simp only [translateRoot, step_add]

theorem tiles_translate (t : Z4) (s : R148LiteralMacroVertexOracle.Address) (n : ℕ) :
    tiles (translateRoot t s) n = (tiles s n).image (translateRoot (linearIter t n)) := by
  induction n with
  | zero => simp [tiles, linearIter]
  | succ n ih =>
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp hv
      rw [ih] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      rw [outgoing_translate] at huv
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp huv
      exact Finset.mem_image.mpr ⟨w', Finset.mem_biUnion.mpr ⟨w, hw, hw'⟩, rfl⟩
    · intro hv
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w, hw, hww'⟩ := Finset.mem_biUnion.mp hw'
      refine Finset.mem_biUnion.mpr ⟨translateRoot (linearIter t n) w, ?_, ?_⟩
      · rw [ih]
        exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      · rw [outgoing_translate]
        exact Finset.mem_image.mpr ⟨w', hww', rfl⟩

theorem vertices_translate (t : Z4) (s : R148LiteralMacroVertexOracle.Address) :
    vertices (translateRoot t s) = (vertices s).image (fun w => t + w) := by
  have h (bits : Fin 4 → Bool) :
      bitVertex (translateRoot t s) bits = t + bitVertex s bits := by
    funext k
    simp only [bitVertex, translateRoot, Pi.add_apply, add_assoc] <;> rfl
  ext v
  simp only [vertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, (h b).symm⟩
  · rintro ⟨w, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, h b⟩

theorem macroVertices_translate (t : Z4) (s : R148LiteralMacroVertexOracle.Address) (n : ℕ) :
    macroVertices (translateRoot t s) n =
      (macroVertices s n).image (fun w => linearIter t n + w) := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp hv
    rw [tiles_translate] at hu
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hu
    rw [vertices_translate] at huv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp huv
    exact Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨s', hs', hw⟩, rfl⟩
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨s', hs', hw⟩ := Finset.mem_biUnion.mp hw
    refine Finset.mem_biUnion.mpr ⟨translateRoot (linearIter t n) s', ?_, ?_⟩
    · rw [tiles_translate]
      exact Finset.mem_image.mpr ⟨s', hs', rfl⟩
    · rw [vertices_translate]
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩

theorem mem_macroVertices_translate (t : Z4) (s : R148LiteralMacroVertexOracle.Address) (n : ℕ) (w : Z4) :
    w ∈ macroVertices (translateRoot t s) n ↔ w - linearIter t n ∈ macroVertices s n := by
  rw [macroVertices_translate]
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hc : linearIter t n + v - linearIter t n = v := by abel
    simpa only [hc] using hv
  · intro hw
    exact Finset.mem_image.mpr ⟨w - linearIter t n, hw, by abel⟩

theorem facet_translate_mem (t q : Z4) (j : Fin 4) (x : R4) :
    x ∈ facet (t + q) j ↔ x - latticeVec t ∈ facet q j := by
  simp only [facet, mem_setOf_eq, Pi.add_apply, Int.cast_add, Pi.sub_apply, latticeVec]
  constructor <;> rintro ⟨bounds, fixed⟩ <;> constructor
  · intro k
    constructor <;> linarith [(bounds k).1, (bounds k).2]
  · linarith
  · intro k
    constructor <;> linarith [(bounds k).1, (bounds k).2]
  · linarith

theorem macroCarrier_translate_mem (t : Z4) (s : R148LiteralMacroVertexOracle.Address) (n : ℕ) (x : R4) :
    x ∈ macroCarrier (translateRoot t s) n ↔ x - latticeVec (linearIter t n) ∈ macroCarrier s n := by
  constructor
  · rintro ⟨u, hu, hx⟩
    rw [tiles_translate] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨v, hv, (facet_translate_mem _ _ _ _).mp hx⟩
  · rintro ⟨v, hv, hx⟩
    refine ⟨translateRoot (linearIter t n) v, ?_, (facet_translate_mem _ _ _ _).mpr hx⟩
    rw [tiles_translate]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

theorem projected_translate_mem (t : Z4) (s : R148LiteralMacroVertexOracle.Address) (n : ℕ) (y : R4) :
    y ∈ P '' macroCarrier (translateRoot t s) n ↔
      y - P (latticeVec (linearIter t n)) ∈ P '' macroCarrier s n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (macroCarrier_translate_mem t s n x).mp hx, P_sub _ _⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨x + latticeVec (linearIter t n), (macroCarrier_translate_mem _ _ _ _).mpr ?_, ?_⟩
    · have hc : x + latticeVec (linearIter t n) - latticeVec (linearIter t n) = x := by abel
      simpa only [hc] using hx
    · rw [P_add, he]
      abel

theorem height_neg_add (q z : Z4) : height (-q + z) = height z - height q := by
  rw [height_eq_sum (-q + z), height_eq_sum z, height_eq_sum q, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg]
  ring

/-- Every compatible finite family has a literal representative on the height-zero global surface. -/
theorem exists_valid_translate {m : ℕ} (roots : Fin (m + 1) → R148LiteralMacroVertexOracle.Address) (h : ℝ)
    (hh : ∀ i, 0 ≤ h + height (roots i).1 ∧ h + height (roots i).1 < R148SteppedSurfaceProjection.weight (roots i).2) :
    ∃ t : Z4, ∀ i, ValidFacet (translateRoot t (roots i)).1 (translateRoot t (roots i)).2 := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m + 1)))
    (fun i => height (roots i).1) Finset.univ_nonempty
  refine ⟨-(roots a).1, ?_⟩
  intro i
  change 0 ≤ height (-(roots a).1 + (roots i).1) ∧
    height (-(roots a).1 + (roots i).1) < R148SteppedSurfaceProjection.weight (roots i).2
  rw [height_neg_add]
  exact ⟨sub_nonneg.mpr (ha i (Finset.mem_univ i)), by linarith [(hh i).2, (hh a).1]⟩

theorem projected_common_translate_iff {m : ℕ} (t : Z4) (roots : Fin (m + 1) → R148LiteralMacroVertexOracle.Address) (n : ℕ) :
    (⋂ i, P '' macroCarrier (translateRoot t (roots i)) n).Nonempty ↔
      (⋂ i, P '' macroCarrier (roots i) n).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, mem_iInter.mpr fun i => (projected_translate_mem t (roots i) n y).mp (mem_iInter.mp hy i)⟩
  · rintro ⟨y, hy⟩
    refine ⟨y + P (latticeVec (linearIter t n)), mem_iInter.mpr fun i => ?_⟩
    apply (projected_translate_mem t (roots i) n _).mpr
    have hc : y + P (latticeVec (linearIter t n)) - P (latticeVec (linearIter t n)) = y := by abel
    simpa only [hc] using mem_iInter.mp hy i

theorem commonVertices_nonempty_iff {m : ℕ} (roots : Fin (m + 1) → R148LiteralMacroVertexOracle.Address) (n : ℕ) :
    (commonVertices roots (fun _ => n)).Nonempty ↔ ∃ w, ∀ i, w ∈ macroVertices (roots i) n := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hw 0, hw⟩⟩

theorem commonVertices_translate_iff {m : ℕ} (t : Z4) (roots : Fin (m + 1) → R148LiteralMacroVertexOracle.Address) (n : ℕ) :
    (commonVertices (fun i => translateRoot t (roots i)) (fun _ => n)).Nonempty ↔
      (commonVertices roots (fun _ => n)).Nonempty := by
  rw [commonVertices_nonempty_iff, commonVertices_nonempty_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, fun i => (mem_macroVertices_translate t (roots i) n w).mp (hw i)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w + linearIter t n, fun i => (mem_macroVertices_translate t (roots i) n _).mpr ?_⟩
    have hc : w + linearIter t n - linearIter t n = w := by abel
    simpa only [hc] using hw i

/-- The table interface. The roots share a real PF strip at their common depth.
The root coordinates themselves may be normalized to zero at any member. -/
theorem projected_macro_common_iff_at_height {m : ℕ} (roots : Fin (m + 1) → R148LiteralMacroVertexOracle.Address) (n : ℕ)
    (h : ℝ) (hh : ∀ i, 0 ≤ h + height (roots i).1 ∧
      h + height (roots i).1 < R148SteppedSurfaceProjection.weight (roots i).2) :
    (⋂ i, P '' macroCarrier (roots i) n).Nonempty ↔
      (commonVertices roots (fun _ => n)).Nonempty := by
  obtain ⟨t, ht⟩ := exists_valid_translate roots h hh
  exact (projected_common_translate_iff t roots n).symm.trans
    ((projected_macro_common_iff (fun i => translateRoot t (roots i)) (fun _ => n) ht).trans
      (commonVertices_translate_iff t roots n))

end RauzyN4.R148EqualDepthMacroTranslation
