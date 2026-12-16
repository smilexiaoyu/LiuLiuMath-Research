import RauzyN4.PinnedLoopCompatible

/-!
A concrete mod-two cocycle choice that kills a specified closed walk.
Two independent cohomology classes supply a non-coboundary cocycle with
zero monodromy on that walk.  The resulting connected double covering
has an actual closed lift of the walk.  This does not yet assert that a
whole annular map lifts, nor that such independent classes exist in an
arbitrary original slab neighborhood.
-/

noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCocycleChoice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

private theorem xor_shuffle (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
      Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Pointwise addition of the actual edge parities. -/
def cocycleXor (ε η : SimplicialBoolCocycle K) : SimplicialBoolCocycle K := by
  refine ⟨fun a b => Bool.xor (ε.parity a b) (η.parity a b), ?_, ?_, ?_⟩
  · intro a b hab
    rw [ε.symm a b hab, η.symm a b hab]
  · intro a ha
    rw [ε.self a ha, η.self a ha]
    rfl
  · intro a b c habc
    rw [xor_shuffle, ε.cocycle a b c habc, η.cocycle a b c habc]

theorem walkMonodromy_cocycleXor (ε η : SimplicialBoolCocycle K)
    {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v) :
    (cocycleXor ε η).walkMonodromy p = ε.walkMonodromy p + η.walkMonodromy p := by
  induction p with
  | nil => simp [SimplicialBoolCocycle.walkMonodromy_nil]
  | @cons a b c hab p ih =>
      rw [SimplicialBoolCocycle.walkMonodromy_cons,
        SimplicialBoolCocycle.walkMonodromy_cons,
        SimplicialBoolCocycle.walkMonodromy_cons, ih]
      change boolZMod2 (Bool.xor (ε.parity (a : E) (b : E))
        (η.parity (a : E) (b : E))) + (ε.walkMonodromy p + η.walkMonodromy p) = _
      rw [boolZMod2_xor]
      abel

private theorem add_eq_zero_of_nonzero_mod_two (x y : ZMod 2)
    (hx : x ≠ 0) (hy : y ≠ 0) : x + y = 0 := by
  fin_cases x <;> fin_cases y <;> norm_num at *
  exact ZMod.natCast_self 2

/-- Independence is stated concretely: neither cocycle, nor their sum,
is a coboundary.  The selected cocycle is one of those three actual maps. -/
theorem exists_noncoboundary_zero_on_walk
    (ε η : SimplicialBoolCocycle K)
    (hε : ¬ ε.IsCoboundary) (hη : ¬ η.IsCoboundary)
    (hsum : ¬ (cocycleXor ε η).IsCoboundary)
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u) :
    ∃ χ : SimplicialBoolCocycle K,
      ¬ χ.IsCoboundary ∧ χ.walkMonodromy p = 0 ∧
        (χ = ε ∨ χ = η ∨ χ = cocycleXor ε η) := by
  by_cases hεp : ε.walkMonodromy p = 0
  · exact ⟨ε, hε, hεp, Or.inl rfl⟩
  by_cases hηp : η.walkMonodromy p = 0
  · exact ⟨η, hη, hηp, Or.inr (Or.inl rfl)⟩
  refine ⟨cocycleXor ε η, hsum, ?_, Or.inr (Or.inr rfl)⟩
  rw [walkMonodromy_cocycleXor]
  exact add_eq_zero_of_nonzero_mod_two _ _ hεp hηp

variable [FiniteDimensional ℝ E]

/-- Zero monodromy produces a literal closed lift, not just an assertion
that a lift ought to exist. -/
theorem exists_closed_walkLift [Finite K.faces]
    (ε : SimplicialBoolCocycle K) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hzero : ε.walkMonodromy p = 0) (s : Bool) :
    ∃ Γ : Path (⟨vertexPoint K u, s⟩ : ε.toBoolCocycle.toFiberBundleCore.TotalSpace)
      (⟨vertexPoint K u, s⟩ : ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ∀ t, ε.toBoolCocycle.toFiberBundleCore.proj (Γ t) = walkPath p t := by
  have hparity : ε.walkParity p = false := by
    apply boolZMod2_injective
    rw [ε.boolZMod2_walkParity p, hzero]
    rfl
  obtain ⟨Γ, hΓ⟩ := ε.exists_walkLift p s
  have hend : (⟨vertexPoint K u, Bool.xor s (ε.walkParity p)⟩ :
      ε.toBoolCocycle.toFiberBundleCore.TotalSpace) = ⟨vertexPoint K u, s⟩ := by
    rw [hparity, Bool.xor_false]
  exact ⟨Γ.cast rfl hend.symm, hΓ⟩

/-- The selected cocycle defines the actual connected double cover and
an actual closed lift of the prescribed generator walk. -/
theorem exists_connected_double_cover_with_closed_walkLift
    [Finite K.faces] [ConnectedSpace K.space]
    (ε η : SimplicialBoolCocycle K)
    (hε : ¬ ε.IsCoboundary) (hη : ¬ η.IsCoboundary)
    (hsum : ¬ (cocycleXor ε η).IsCoboundary)
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u) :
    ∃ χ : SimplicialBoolCocycle K,
      ConnectedSpace χ.toBoolCocycle.toFiberBundleCore.TotalSpace ∧
      IsCoveringMap χ.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x : K.space, Nat.card (χ.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ∃ Γ : Path (⟨vertexPoint K u, false⟩ : χ.toBoolCocycle.toFiberBundleCore.TotalSpace)
        (⟨vertexPoint K u, false⟩ : χ.toBoolCocycle.toFiberBundleCore.TotalSpace),
        ∀ t, χ.toBoolCocycle.toFiberBundleCore.proj (Γ t) = walkPath p t := by
  obtain ⟨χ, hχ, hp, _⟩ := exists_noncoboundary_zero_on_walk ε η hε hη hsum p
  exact ⟨χ, χ.connectedSpace_iff.mpr hχ, χ.isCoveringMap, χ.card_fiber,
    exists_closed_walkLift χ p hp false⟩

end RauzyN4.AnnularCocycleChoice
