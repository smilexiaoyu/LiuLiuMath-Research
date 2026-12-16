import RauzyN4.MixedCoreSaturationCertified

/-! Actual carried loops at one fixed ambient basepoint.

Connected subcarriers are used only to avoid choosing one preferred component.
Every such carrier lies in an actual component, and every actual component is
included. Thus all terminal component loops and all their actual ambient
connectors are retained. No ambient path or basepoint retention is assumed.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedTraceCarriedLoops

open MixedCoreGoal ActualAmbientHandleImage
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

def transportedMap {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) (x : A) {b : X} (p : Path b (f x)) :
    FundamentalGroup A x →* FundamentalGroup X b :=
  (fundamentalGroupChangeBasepoint p).toMonoidHom.comp (FundamentalGroup.map f x)

theorem transportedMap_comp {A B X : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (f : C(B, X)) (j : C(A, B)) (x : A) {b : X}
    (p : Path b (f (j x))) (γ : FundamentalGroup A x) :
    transportedMap f (j x) p (FundamentalGroup.map j x γ) =
      transportedMap (f.comp j) x p γ := by
  apply congrArg (fundamentalGroupChangeBasepoint p)
  exact Path.Homotopic.Quotient.map_comp.symm

theorem transportedMap_reanchor {A X : Type}
    [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) {x y : A} (q : Path x y) {b : X}
    (p : Path b (f x)) (γ : FundamentalGroup A y) :
    transportedMap f x p (fundamentalGroupChangeBasepoint q γ) =
      transportedMap f y (p.trans (q.map f.continuous)) γ := by
  change fundamentalGroupChangeBasepoint p
      (FundamentalGroup.map f x (fundamentalGroupChangeBasepoint q γ)) = _
  rw [← fundamentalGroupChangeBasepoint_map f q]
  exact fundamentalGroupChangeBasepoint_trans p (q.map f.continuous) _

/-- Every element records an actual connected carrier, an actual loop in it,
and an actual path from the unchanged ambient basepoint. -/
def carriedLoops (S : Set E) (hSU : S ⊆ U) (b : U) :
    Set (FundamentalGroup U b) :=
  {g | ∃ (K : Set E) (_hK : IsConnected K) (hKS : K ⊆ S) (x : K)
      (p : Path b (ContinuousMap.inclusion (hKS.trans hSU) x))
      (γ : FundamentalGroup K x),
      transportedMap (ContinuousMap.inclusion (hKS.trans hSU)) x p γ = g}

def carriedNormal (S : Set E) (hSU : S ⊆ U) (b : U) :
    Subgroup (FundamentalGroup U b) := Subgroup.normalClosure (carriedLoops S hSU b)

theorem transported_mem_carried (S : Set E) (hS : IsConnected S)
    (hSU : S ⊆ U) (b : U) (x : S)
    (p : Path b (ContinuousMap.inclusion hSU x)) (γ : FundamentalGroup S x) :
    transportedMap (ContinuousMap.inclusion hSU) x p γ ∈ carriedLoops S hSU b :=
  ⟨S, hS, Subset.rfl, x, p, γ, rfl⟩

theorem carriedLoops_mono {S T : Set E} (hST : S ⊆ T)
    (hSU : S ⊆ U) (hTU : T ⊆ U) (b : U) :
    carriedLoops S hSU b ⊆ carriedLoops T hTU b := by
  rintro g ⟨K, hK, hKS, x, p, γ, rfl⟩
  exact ⟨K, hK, hKS.trans hST, x, p, γ, rfl⟩

theorem carriedNormal_mono {S T : Set E} (hST : S ⊆ T)
    (hSU : S ⊆ U) (hTU : T ⊆ U) (b : U) :
    carriedNormal S hSU b ≤ carriedNormal T hTU b :=
  Subgroup.normalClosure_mono (carriedLoops_mono hST hSU hTU b)

/-- Every connected subcarrier is assigned to its genuine whole-core
component. This justifies retaining all component groups in carriedLoops. -/
theorem exists_actual_component_of_carried
    (C : MultiCoreIn U) (b : U) {g : FundamentalGroup U b}
    (hg : g ∈ carriedLoops C.carrier C.inside b) :
    ∃ a : ConnectedComponents C.carrier,
      g ∈ carriedLoops (connectedComponentComplex C.complex a).space
        ((ActualCoreComponents.component_subset C.complex a).trans C.inside) b := by
  obtain ⟨K, hK, hKC, x, p, γ, hγ⟩ := hg
  obtain ⟨a, ha⟩ := mem_iUnion.mp
    ((iUnion_connectedComponentComplex_space C.complex).symm.subset (hKC x.property))
  have hKA : K ⊆ (connectedComponentComplex C.complex a).space :=
    MixedCoreDiskGeometry.connected_subset_component_of_meets
      C.complex a hK hKC ⟨x.val, x.property, ha⟩
  exact ⟨a, K, hK, hKA, x, p, γ, hγ⟩

/-- A component operation retains all other carried loops in the literal
remainder. No fundamental-group decomposition is assumed here. -/
theorem carriedLoops_component_remainder
    (C : MultiCoreIn U) (a : ConnectedComponents C.carrier)
    (B : Set E) (hB : B = C.carrier \ (connectedComponentComplex C.complex a).space)
    (b : U) :
    carriedLoops C.carrier C.inside b ⊆
      carriedLoops (connectedComponentComplex C.complex a).space
        ((ActualCoreComponents.component_subset C.complex a).trans C.inside) b ∪
      carriedLoops B ((hB.subset.trans sdiff_subset).trans C.inside) b := by
  rintro g ⟨K, hK, hKC, x, p, γ, hγ⟩
  by_cases hm : (K ∩ (connectedComponentComplex C.complex a).space).Nonempty
  · have hKA : K ⊆ (connectedComponentComplex C.complex a).space :=
      MixedCoreDiskGeometry.connected_subset_component_of_meets C.complex a hK hKC hm
    exact Or.inl ⟨K, hK, hKA, x, p, γ, hγ⟩
  · have hKB : K ⊆ B := by
      intro y hy
      apply hB.symm.subset
      exact ⟨hKC hy, fun hya => hm ⟨y, hy, hya⟩⟩
    exact Or.inr ⟨K, hK, hKB, x, p, γ, hγ⟩

/-- A normally closed target subgroup ignores only the choice of ambient
connector; the based loop itself and its endpoint are unchanged. -/
theorem normal_mem_change_connector {X : Type} [TopologicalSpace X]
    {b x : X} (P : Subgroup (FundamentalGroup X b)) [P.Normal]
    (p q : Path b x) (γ : FundamentalGroup X x)
    (h : fundamentalGroupChangeBasepoint p γ ∈ P) :
    fundamentalGroupChangeBasepoint q γ ∈ P := by
  rw [fundamentalGroupChangeBasepoint_connector p q γ]
  simpa only [MulAut.conj_apply, inv_inv] using
    (Subgroup.Normal.conj_mem' (inferInstance : P.Normal)
      (fundamentalGroupChangeBasepoint p γ) h (connectorLoop p q))

/-- It suffices to control one actual anchor in a path-connected carrier.
All other carrier anchors and ambient paths are handled by actual transport
and normality, not by identifying distinct based groups. -/
theorem carriedLoops_le_of_one_anchor
    (S : Set E) (hSU : S ⊆ U) [PathConnectedSpace S]
    (b : U) (x₀ : S) (p₀ : Path b (ContinuousMap.inclusion hSU x₀))
    (P : Subgroup (FundamentalGroup U b)) [P.Normal]
    (h : ∀ γ : FundamentalGroup S x₀,
      transportedMap (ContinuousMap.inclusion hSU) x₀ p₀ γ ∈ P) :
    carriedLoops S hSU b ⊆ P := by
  rintro g ⟨K, hK, hKS, x, p, γ, rfl⟩
  let j : C(K, S) := ContinuousMap.inclusion hKS
  let f : C(S, U) := ContinuousMap.inclusion hSU
  let q : Path x₀ (j x) := PathConnectedSpace.somePath _ _
  let δ := FundamentalGroup.map j x γ
  have hh := h (fundamentalGroupChangeBasepoint q δ)
  rw [transportedMap_reanchor f q p₀ δ] at hh
  have hh' : fundamentalGroupChangeBasepoint
      (p₀.trans (q.map f.continuous)) (FundamentalGroup.map f (j x) δ) ∈ P := hh
  have hc := normal_mem_change_connector P
    (p₀.trans (q.map f.continuous)) p (FundamentalGroup.map f (j x) δ) hh'
  change transportedMap f (j x) p (FundamentalGroup.map j x γ) ∈ P at hc
  rw [transportedMap_comp f j x p γ] at hc
  exact hc

/-- If no actual connector reaches one anchor of a connected carrier, none
of that carrier's loops contributes at the fixed ambient basepoint. -/
theorem carriedLoops_empty_of_no_anchor
    (S : Set E) (hSU : S ⊆ U) [PathConnectedSpace S]
    (b : U) (x₀ : S)
    (h : ¬ Nonempty (Path b (ContinuousMap.inclusion hSU x₀))) :
    carriedLoops S hSU b = ∅ := by
  ext g
  constructor
  · rintro ⟨K, hK, hKS, x, p, γ, hγ⟩
    let y : S := ⟨x.val, hKS x.property⟩
    let q : Path y x₀ := PathConnectedSpace.somePath _ _
    exact False.elim (h ⟨p.trans (q.map (ContinuousMap.inclusion hSU).continuous)⟩)
  · intro hg
    exact False.elim hg

theorem carriedNormal_eq_top_of_surjective
    (S : Set E) (hS : IsConnected S) (hSU : S ⊆ U)
    (b : U) (x : S) (p : Path b (ContinuousMap.inclusion hSU x))
    (h : Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hSU) x)) :
    carriedNormal S hSU b = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨γ, hγ⟩ := h ((fundamentalGroupChangeBasepoint p).symm g)
  have hg := transported_mem_carried S hS hSU b x p γ
  change fundamentalGroupChangeBasepoint p
    (FundamentalGroup.map (ContinuousMap.inclusion hSU) x γ) ∈ _ at hg
  rw [hγ, MulEquiv.apply_symm_apply] at hg
  exact Subgroup.subset_normalClosure hg

end RauzyN4.MixedTraceCarriedLoops
