import RauzyN4.OriginalExteriorCoreCertified

/-! Exact relations for the literal core inclusions at one unchanged point.
Every finite family of original ambient nullhomotopies is contained in one
later core. The whole source kernel is the supremum of the later kernels;
there is no interchange of the finite-data and stage quantifiers.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
namespace RauzyN4.BasedCoreRelations
open TerminalShellExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {U : Set stablePlane} (E : Exhaustion U) (b : U)
  (hb : ∀ i, b.val ∈ E.carrier i)

def point (i : ℕ) : E.carrier i := ⟨b.val, hb i⟩

abbrev StageGroup (i : ℕ) := FundamentalGroup ↥(E.carrier i) (point E b hb i)

def inclusion (i j : ℕ) (hij : i ≤ j) : C(↥(E.carrier i), ↥(E.carrier j)) :=
  ContinuousMap.inclusion (E.monotone_carrier hij)

def ambientInclusion (i : ℕ) : C(↥(E.carrier i), ↥U) :=
  ContinuousMap.inclusion (E.inside i)

def stageMap (i j : ℕ) (hij : i ≤ j) :
    StageGroup E b hb i →* StageGroup E b hb j :=
  FundamentalGroup.map (inclusion E i j hij) (point E b hb i)

def ambientMap (i : ℕ) : StageGroup E b hb i →* FundamentalGroup ↥U b :=
  FundamentalGroup.map (ambientInclusion E i) (point E b hb i)

@[simp] theorem stageMap_refl (i : ℕ) (g : StageGroup E b hb i) :
    stageMap E b hb i i le_rfl g = g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem stageMap_comp (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    (stageMap E b hb j k hjk).comp (stageMap E b hb i j hij) =
      stageMap E b hb i k (hij.trans hjk) := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem ambient_naturality (i j : ℕ) (hij : i ≤ j) :
    (ambientMap E b hb j).comp (stageMap E b hb i j hij) =
      ambientMap E b hb i := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem finite_relations_in_one_later_core (i : ℕ) {ι : Type*} [Finite ι]
    (p q : ι → Path (point E b hb i) (point E b hb i))
    (h : ∀ r, ((p r).map (ambientInclusion E i).continuous).Homotopic
      ((q r).map (ambientInclusion E i).continuous)) :
    ∃ j : ℕ, ∃ hij : i ≤ j, ∀ r,
      ((p r).map (inclusion E i j hij).continuous).Homotopic
        ((q r).map (inclusion E i j hij).continuous) := by
  let F (r : ι) := Classical.choice (h r)
  let S (r : ι) : Set stablePlane :=
    Set.range (fun z : I × I => (F r z).val)
  have hc (r : ι) : IsCompact (S r) :=
    isCompact_range (continuous_subtype_val.comp (F r).continuous)
  have hSU : (⋃ r, S r) ⊆ U := by
    intro x hx
    obtain ⟨r, z, rfl⟩ := Set.mem_iUnion.mp hx
    exact (F r z).property
  obtain ⟨m, hm⟩ := E.compact_cofinal (⋃ r, S r) (isCompact_iUnion hc) hSU
  let j := max i m
  have hij : i ≤ j := le_max_left _ _
  have hf (r : ι) (z : I × I) : (F r z).val ∈ E.carrier j := by
    exact E.monotone_carrier (le_max_right i m)
      (interior_subset (hm (Set.mem_iUnion.mpr ⟨r, z, rfl⟩)))
  refine ⟨j, hij, ?_⟩
  intro r
  exact ⟨{
    toFun := fun z => ⟨(F r z).val, hf r z⟩
    continuous_toFun := (continuous_subtype_val.comp (F r).continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext (congrArg (fun u : ↥U => u.val) ((F r).map_zero_left t))
    map_one_left := fun t => Subtype.ext (congrArg (fun u : ↥U => u.val) ((F r).map_one_left t))
    prop' := fun t s hs => Subtype.ext (congrArg (fun u : ↥U => u.val) ((F r).eq_fst t hs)) }⟩

theorem finite_kernel_relations (i : ℕ) (S : Set (StageGroup E b hb i))
    (hS : S.Finite) (hSK : S ⊆ (ambientMap E b hb i).ker) :
    ∃ j : ℕ, ∃ hij : i ≤ j, ∀ g ∈ S, stageMap E b hb i j hij g = 1 := by
  letI : Finite ↥S := hS.to_subtype
  have hrep (g : ↥S) : ∃ p : Path (point E b hb i) (point E b hb i),
      Path.Homotopic.Quotient.mk p = g.val :=
    Path.Homotopic.Quotient.mk_surjective g.val
  choose p hp using hrep
  have hnull (g : ↥S) : ((p g).map (ambientInclusion E i).continuous).Homotopic
      ((Path.refl (point E b hb i)).map (ambientInclusion E i).continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    change ambientMap E b hb i (Path.Homotopic.Quotient.mk (p g)) = 1
    rw [hp g]
    exact hSK g.property
  obtain ⟨j, hij, hj⟩ := finite_relations_in_one_later_core E b hb i
    p (fun _ => Path.refl (point E b hb i)) hnull
  refine ⟨j, hij, ?_⟩
  intro g hg
  have hpath := Path.Homotopic.Quotient.eq.mpr (hj ⟨g, hg⟩)
  change stageMap E b hb i j hij (Path.Homotopic.Quotient.mk (p ⟨g, hg⟩)) = 1 at hpath
  simpa only [hp ⟨g, hg⟩] using hpath

theorem kernel_iff_eventually (i : ℕ) (g : StageGroup E b hb i) :
    ambientMap E b hb i g = 1 ↔
      ∃ j : ℕ, ∃ hij : i ≤ j, stageMap E b hb i j hij g = 1 := by
  constructor
  · intro hg
    obtain ⟨j, hij, hj⟩ := finite_kernel_relations E b hb i {g}
      (Set.finite_singleton g) (by simpa using hg)
    exact ⟨j, hij, hj g (Set.mem_singleton g)⟩
  · rintro ⟨j, hij, hj⟩
    have hn := DFunLike.congr_fun (ambient_naturality E b hb i j hij) g
    change ambientMap E b hb j (stageMap E b hb i j hij g) = _ at hn
    rw [hj, map_one] at hn
    exact hn.symm

theorem equality_iff_eventually (i : ℕ) (g h : StageGroup E b hb i) :
    ambientMap E b hb i g = ambientMap E b hb i h ↔
      ∃ j : ℕ, ∃ hij : i ≤ j, stageMap E b hb i j hij g = stageMap E b hb i j hij h := by
  have he := kernel_iff_eventually E b hb i (g * h⁻¹)
  simpa only [map_mul, map_inv, mul_inv_eq_one] using he

/-- Equality concerns subgroups of ONE fixed source group. It does not
assert that any one of the later kernels equals the ambient kernel. -/
theorem kernel_eq_iSup (i : ℕ) :
    (ambientMap E b hb i).ker =
      ⨆ j : {j : ℕ // i ≤ j}, (stageMap E b hb i j.val j.property).ker := by
  apply le_antisymm
  · intro g hg
    obtain ⟨j, hij, hj⟩ := (kernel_iff_eventually E b hb i g).mp hg
    exact (le_iSup (fun j : {j : ℕ // i ≤ j} =>
      (stageMap E b hb i j.val j.property).ker) ⟨j, hij⟩) hj
  · apply iSup_le
    intro j g hg
    exact (kernel_iff_eventually E b hb i g).mpr ⟨j.val, j.property, hg⟩

end RauzyN4.BasedCoreRelations
