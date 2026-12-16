import RauzyN4.BasedCoreRelations

/-! The actual ambient fundamental group has the universal property of the
core system. The maps are the unchanged based inclusions. A source epimorphism
is supplied here and is discharged by the constructed generator exhaustion.
No transition is asserted surjective or injective.
-/

noncomputable section
open Set Topology Classical
namespace RauzyN4.CoreDirectedLimit
open TerminalShellExhaustion BasedCoreRelations
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {U : Set stablePlane} (E : Exhaustion U) (b : U)
  (hb : ∀ i, b.val ∈ E.carrier i)

def Compatible {G : Type*} [Group G]
    (f : ∀ i, StageGroup E b hb i →* G) : Prop :=
  ∀ i j (hij : i ≤ j), (f j).comp (stageMap E b hb i j hij) = f i

/-- A compatible family descends uniquely through the ORIGINAL ambient
inclusion maps. Compact capture of relations, rather than a stabilization
assumption, proves that the descended homomorphism is well-defined. -/
theorem ambient_universal_property
    (hs : Function.Surjective (ambientMap E b hb 0))
    {G : Type*} [Group G] (f : ∀ i, StageGroup E b hb i →* G)
    (hf : Compatible E b hb f) :
    ∃! φ : FundamentalGroup ↥U b →* G,
      ∀ i, φ.comp (ambientMap E b hb i) = f i := by
  have hk : (ambientMap E b hb 0).ker ≤ (f 0).ker := by
    intro g hg
    obtain ⟨j, h0j, hj⟩ := (kernel_iff_eventually E b hb 0 g).mp hg
    have hc := DFunLike.congr_fun (hf 0 j h0j) g
    change f j (stageMap E b hb 0 j h0j g) = f 0 g at hc
    rw [hj, map_one] at hc
    exact hc.symm
  let φ : FundamentalGroup ↥U b →* G :=
    (ambientMap E b hb 0).liftOfSurjective hs ⟨f 0, hk⟩
  have hφ (g : StageGroup E b hb 0) :
      φ (ambientMap E b hb 0 g) = f 0 g := by
    exact (ambientMap E b hb 0).liftOfRightInverse_comp_apply
      (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨f 0, hk⟩ g
  have hfac : ∀ i, φ.comp (ambientMap E b hb i) = f i := by
    intro i
    ext g
    obtain ⟨g₀, hg₀⟩ := hs (ambientMap E b hb i g)
    let h0i : 0 ≤ i := Nat.zero_le i
    have he : ambientMap E b hb i (stageMap E b hb 0 i h0i g₀) =
        ambientMap E b hb i g :=
      (DFunLike.congr_fun (ambient_naturality E b hb 0 i h0i) g₀).trans hg₀
    obtain ⟨j, hij, hj⟩ := (equality_iff_eventually E b hb i
      (stageMap E b hb 0 i h0i g₀) g).mp he
    have he_f : f i (stageMap E b hb 0 i h0i g₀) = f i g := by
      have hleft := DFunLike.congr_fun (hf i j hij) (stageMap E b hb 0 i h0i g₀)
      have hright := DFunLike.congr_fun (hf i j hij) g
      exact hleft.symm.trans ((congrArg (f j) hj).trans hright)
    have hzero := DFunLike.congr_fun (hf 0 i h0i) g₀
    change φ (ambientMap E b hb i g) = f i g
    rw [← hg₀, hφ]
    exact hzero.symm.trans he_f
  refine ⟨φ, hfac, ?_⟩
  intro ψ hψ
  ext y
  obtain ⟨g, rfl⟩ := hs y
  exact (DFunLike.congr_fun (hψ 0) g).trans (hφ g).symm

/-- If finite normal generation of the full source kernel is separately
proved, all its relations are captured at one stage. The hypothesis is
explicit; finite generation of the ambient group is not substituted. -/
theorem same_source_kernel_at_one_stage (i : ℕ)
    (hN : (ambientMap E b hb i).ker.IsFinitelyNormallyGenerated) :
    ∃ j : ℕ, ∃ hij : i ≤ j,
      (stageMap E b hb i j hij).ker = (ambientMap E b hb i).ker := by
  let J := {j : ℕ // i ≤ j}
  obtain ⟨j, hj⟩ := FinitePresentationLift.normal_kernel_captured
    (ambientMap E b hb i)
    (fun j : J => stageMap E b hb i j.val j.property)
    (fun j : J => ambientMap E b hb j.val)
    (fun j g => DFunLike.congr_fun (ambient_naturality E b hb i j.val j.property) g)
    (fun S hS hSK => by
      obtain ⟨j, hij, hj⟩ := finite_kernel_relations E b hb i S hS hSK
      exact ⟨⟨j, hij⟩, hj⟩) hN
  exact ⟨j.val, j.property, hj⟩

end RauzyN4.CoreDirectedLimit
