import RauzyN4.FrozenEndImageFillingGoal

/-! Image annihilation, with no finite-generation hypothesis on the kernel.
The original kernel is reused literally. The uniform source radius is
produced from the original closed-side geometry, before any detector. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalKernelImageDetection
open EndImageFillingGoal R148ActualEuclideanBoundarySphere
open SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The image of a perfect group is a perfect subgroup of the target. -/
theorem perfect_hom_eq_one {K G : Type*} [Group K] [Group G]
    (hK : commutator K = ⊤) (hG : NoPerfectSubgroups G) (f : K →* G) : f = 1 := by
  have hr : ⁅f.range, f.range⁆ = f.range := by
    rw [← map_commutator_eq K f, hK, ← MonoidHom.range_eq_map]
  have hb : f.range = ⊥ := hG f.range hr
  ext k
  have hk : f k ∈ f.range := ⟨k, rfl⟩
  rw [hb] at hk
  exact hk

/-- All solvable targets, not just abelian targets, satisfy the criterion. -/
theorem noPerfectSubgroups_of_solvable (G : Type*) [Group G]
    [Group.IsSolvable G] : NoPerfectSubgroups G := by
  intro H hH
  by_contra hn
  have hs := Group.IsSolvable.commutator_lt_of_ne_bot hn
  rw [hH] at hs
  exact lt_irrefl _ hs

/-- An external subgroup commutator equality is perfectness of that group. -/
theorem subgroup_perfect {G : Type*} [Group G] (H : Subgroup G)
    (hH : ⁅H, H⁆ = H) : commutator H = ⊤ := by
  apply top_unique
  intro g _
  have hg : (g : G) ∈ (commutator H).map H.subtype := by
    rw [H.map_subtype_commutator, hH]
    exact g.property
  obtain ⟨x, hx, hxg⟩ := hg
  exact (Subtype.ext hxg : x = g) ▸ hx

/-- A jointly separating family of good group detectors is sufficient.
This includes residual solvability, without requiring one finite quotient. -/
theorem noPerfectSubgroups_of_separating_family
    {G : Type*} [Group G] {I : Type*} (Q : I → Type*) [∀ i, Group (Q i)]
    (q : ∀ i, G →* Q i) (hQ : ∀ i, NoPerfectSubgroups (Q i))
    (hsep : ∀ g : G, (∀ i, q i g = 1) → g = 1) : NoPerfectSubgroups G := by
  intro H hH
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  apply hsep
  intro i
  have hz := perfect_hom_eq_one (subgroup_perfect H hH) (hQ i)
    ((q i).comp H.subtype)
  exact congrArg (fun f : H →* Q i => f ⟨g, hg⟩) hz

/-- Literal fundamental-group naturality at the actual basepoint. -/
theorem map_comp_apply {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (u : FundamentalGroup X x) :
    FundamentalGroup.map g (f x) (FundamentalGroup.map f x u) =
      FundamentalGroup.map (g.comp f) x u := by
  induction u using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- Restriction to the SAME already-proved perfect original local kernel. -/
theorem original_kernel_image_eq_one (inside : Bool) (V : Set Space3)
    (hV : IsOpen V) (a : ↥(openSide inside ∩ V))
    {G : Type*} [Group G] (hG : NoPerfectSubgroups G)
    (chi : FundamentalGroup ↥(openSide inside ∩ V) a →* G) :
    chi.comp (localKernel inside V a).subtype = 1 :=
  perfect_hom_eq_one
    (OriginalBoundaryLocalH1Certified.same_local_kernel_commutator_top inside V hV a)
    hG (chi.comp (localKernel inside V a).subtype)

theorem original_kernel_image_element (inside : Bool) (V : Set Space3)
    (hV : IsOpen V) (a : ↥(openSide inside ∩ V))
    {G : Type*} [Group G] (hG : NoPerfectSubgroups G)
    (chi : FundamentalGroup ↥(openSide inside ∩ V) a →* G)
    (g : localKernel inside V a) : chi g.val = 1 :=
  congrArg (fun f : localKernel inside V a →* G => f g)
    (original_kernel_image_eq_one inside V hV a hG chi)

/-- A whole closed-side nullhomotopy pays kernel membership for every source loop. -/
theorem source_map_mem_kernel (inside : Bool) (V : Set Space3)
    {X : Type} [TopologicalSpace X]
    (h : C(X, ↥(openSide inside ∩ V)))
    (hn : ((localInclusion inside V).comp h).Nullhomotopic)
    (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.map h x g ∈ localKernel inside V (h x) := by
  change FundamentalGroup.map (localInclusion inside V) (h x)
    (FundamentalGroup.map h x g) = 1
  rw [map_comp_apply]
  exact fundamentalGroup_map_eq_one_of_nullhomotopic _ hn x g

/-- No compactification, product end, or vanishing input on the original
side is assumed. One radius works for ALL good target detectors at once. -/
theorem uniform_small_source_detection : UniformSmallSourceDetectionGoal := by
  intro inside V hV p
  obtain ⟨delta, hd, hsmall⟩ :=
    OriginalSmallSourceKernel.original_small_source_kernel inside V hV p
  refine ⟨delta, hd, ?_⟩
  intro X _ h hdist x G _ hG chi
  have hn := (hsmall X h hdist).1
  ext g
  exact original_kernel_image_element inside V hV (h x) hG chi
    ⟨FundamentalGroup.map h x g, source_map_mem_kernel inside V h hn x g⟩

/-- Uniform nonabelian consequence for all solvable quotient detectors. -/
theorem uniform_small_source_solvable
    (inside : Bool) (V : Set Space3) (hV : IsOpen V)
    (p : ↥(closedSide inside ∩ V)) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (X : Type) [TopologicalSpace X]
        (h : C(X, ↥(openSide inside ∩ V))),
        (∀ x, dist (h x : Space3) (p : Space3) < delta) →
        ∀ (x : X) (G : Type) [Group G] [Group.IsSolvable G]
          (chi : FundamentalGroup ↥(openSide inside ∩ V) (h x) →* G),
          chi.comp (FundamentalGroup.map h x) = 1 := by
  obtain ⟨delta, hd, hkill⟩ := uniform_small_source_detection inside V hV p
  refine ⟨delta, hd, ?_⟩
  intro X _ h hdist x G _ _ chi
  exact hkill X h hdist x G (noPerfectSubgroups_of_solvable G) chi

/-- The corrected route kills the image of the original kernel under the
actual larger-neighborhood inclusion. No injectivity is requested. -/
theorem kernel_image_zero_of_factorization (inside : Bool)
    {V O : Set Space3} (hV : IsOpen V) (hVO : V ⊆ O)
    (hf : ActualGoodFactorization inside hVO) : KernelImageZero inside hVO := by
  intro a g
  obtain ⟨G, gG, hG, theta, psi, he⟩ := hf a
  letI : Group G := gG
  rw [← he]
  change psi (theta g.val) = 1
  rw [original_kernel_image_element inside V hV a hG theta g, map_one]

end RauzyN4.OriginalKernelImageDetection
