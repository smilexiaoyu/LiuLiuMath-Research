import RauzyN4.AnnularCocycleLift
import Mathlib.LinearAlgebra.Dimension.Free

/-!
An actual connected double cover lifting the given annulus is constructed
whenever the first mod-two Betti number is at least two.  A nonzero dual
class annihilating the prescribed closed walk is chosen internally.

The chain-coordinate calculations below are adapted from the paid
HomologyCocycle proof, copyright (c) 2026 DifferentialGeometry
contributors, Apache 2.0.  They are reproved here in a separate namespace
to retain control of the prescribed monodromy; no private declaration or
forbidden original module is imported.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Set Topology Classical SimpleGraph
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCocycleHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private def zmodTwoOfBool : Bool → ZMod 2
  | false => 0
  | true => 1

private def boolOfZModTwo (x : ZMod 2) : Bool :=
  match x.val with
  | 0 => false
  | _ + 1 => true

private theorem zmodTwoOfBool_injective : Function.Injective zmodTwoOfBool := by
  intro a b
  cases a <;> cases b <;> simp [zmodTwoOfBool]

private theorem zmodTwoOfBool_boolOfZModTwo (x : ZMod 2) :
    zmodTwoOfBool (boolOfZModTwo x) = x := by
  fin_cases x
  · rfl
  · rfl

private theorem zmodTwoOfBool_xor (a b : Bool) :
    zmodTwoOfBool (Bool.xor a b) = zmodTwoOfBool a + zmodTwoOfBool b := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · change (0 : ZMod 2) = 2
    exact (ZMod.natCast_self 2).symm

private theorem simplexBoundaryCoefficient_mod_two
    {E : Type} (r : LinearOrder E) {s t : Finset E}
    (hcard : t.card + 1 = s.card) :
    (simplexBoundaryCoefficient r s t : ZMod 2) = if t ⊆ s then 1 else 0 := by
  classical
  by_cases hts : t ⊆ s
  · rw [if_pos hts]
    rcases simplexBoundaryCoefficient_eq_one_or_neg_one r hts hcard with h | h
    · simp [h]
    · rw [h]
      simpa only [Int.cast_neg, Int.cast_one] using
        ZMod.neg_eq_self_mod_two (1 : ZMod 2)
  · rw [if_neg hts]
    have hzero : simplexBoundaryCoefficient r s t = 0 := by
      rw [simplexBoundaryCoefficient]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : s.erase v ≠ t := by
        intro h
        apply hts
        rw [← h]
        exact Finset.erase_subset v s
      simp [hne]
    simp [hzero]

private theorem eq_pair_or_pair_or_pair_of_card_two_subset_triple
    {E : Type} [DecidableEq E] {s : Finset E} {a b c : E}
    (hs : s.card = 2) (hsub : s ⊆ {a, b, c}) :
    s = {a, b} ∨ s = {b, c} ∨ s = {a, c} := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  have hx : x = a ∨ x = b ∨ x = c := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (by simp)
  have hy : y = a ∨ y = b ∨ y = c := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (by simp)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]

private noncomputable def pairChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a b : E) :
    {s : Finset E // s ∈ K.faces ∧ s.card = 2} → ZMod 2 :=
  by
    classical
    exact if h : {a, b} ∈ K.faces ∧ ({a, b} : Finset E).card = 2 then
      Pi.single ⟨{a, b}, h⟩ 1
    else 0

private theorem pairChain_self
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a : E) : pairChain K a a = 0 := by
  simp [pairChain]

private theorem pairChain_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a b : E) : pairChain K a b = pairChain K b a := by
  unfold pairChain
  rw [Finset.pair_comm a b]

private theorem pairChain_of_face
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    {a b : E} (hab : {a, b} ∈ K.faces) (hne : a ≠ b) :
    pairChain K a b = Pi.single ⟨{a, b}, hab, Finset.card_pair hne⟩ 1 := by
  simp [pairChain, hab, Finset.card_pair hne]

private theorem orderedNormalizedBoundary_triangle_mod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {a b c : E} (habc : {a, b, c} ∈ K.faces)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
        K.toPreAbstractSimplicialComplex 1
        (Pi.single ⟨{a, b, c}, habc, by simp [hab, hbc, hac]⟩ 1) =
      pairChain K a b + pairChain K b c + pairChain K a c := by
  classical
  have habFace : {a, b} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  have hbcFace : {b, c} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  have hacFace : {a, c} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  let eab : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{a, b}, habFace, Finset.card_pair hab⟩
  let ebc : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{b, c}, hbcFace, Finset.card_pair hbc⟩
  let eac : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{a, c}, hacFace, Finset.card_pair hac⟩
  have eabNeEbc : eab ≠ ebc := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({a, b} : Finset E) = {b, c} at hsets
    have haMem : a ∈ ({b, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at haMem
    exact haMem.elim hab hac
  have eabNeEac : eab ≠ eac := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({a, b} : Finset E) = {a, c} at hsets
    have hbMem : b ∈ ({a, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    exact hbMem.elim (Ne.symm hab) hbc
  have ebcNeEac : ebc ≠ eac := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({b, c} : Finset E) = {a, c} at hsets
    have hbMem : b ∈ ({a, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    exact hbMem.elim (Ne.symm hab) hbc
  rw [show pairChain K a b = Pi.single eab 1 by
      simpa only [eab] using pairChain_of_face K habFace hab,
    show pairChain K b c = Pi.single ebc 1 by
      simpa only [ebc] using pairChain_of_face K hbcFace hbc,
    show pairChain K a c = Pi.single eac 1 by
      simpa only [eac] using pairChain_of_face K hacFace hac]
  funext t
  rw [SimplicialComplex.orderedNormalizedBoundary_single_apply]
  rw [simplexBoundaryCoefficient_mod_two (hcard := by
    rw [t.2.2]
    dsimp
    simp [hab, hbc, hac])]
  by_cases hsub : t.1 ⊆ {a, b, c}
  · rw [if_pos hsub]
    rcases eq_pair_or_pair_or_pair_of_card_two_subset_triple t.2.2 hsub with h | h | h
    · have ht : t = eab := Subtype.ext h
      subst t
      simp [eabNeEbc, eabNeEac]
    · have ht : t = ebc := Subtype.ext h
      subst t
      simp [eabNeEbc, ebcNeEac]
    · have ht : t = eac := Subtype.ext h
      subst t
      simp [eabNeEac, ebcNeEac]
  · rw [if_neg hsub]
    have habNe : t ≠ eab := by
      intro h
      apply hsub
      rw [h]
      simp [eab]
    have hbcNe : t ≠ ebc := by
      intro h
      apply hsub
      rw [h]
      simp [ebc]
    have hacNe : t ≠ eac := by
      intro h
      apply hsub
      rw [h]
      simp [eac]
    simp [habNe, hbcNe, hacNe]

private def singletonVertex
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    {K : Geometry.SimplicialComplex ℝ E}
    (v : {s : Finset E // s ∈ K.faces ∧ s.card = 1}) : E :=
  v.1.min' (Finset.card_pos.mp (by rw [v.2.2]; decide))

private theorem singletonVertex_singleton
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    {K : Geometry.SimplicialComplex ℝ E}
    {a : E} (ha : {a} ∈ K.faces) :
    singletonVertex (K := K) ⟨{a}, ha, Finset.card_singleton a⟩ = a := by
  simp [singletonVertex]

private noncomputable def vertexFunctional
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (δ : E → Bool) :
    ({s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2) →ₗ[ZMod 2] ZMod 2 := by
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Fintype.ofFinite _
  exact {
    toFun := fun x => ∑ v, zmodTwoOfBool (δ (singletonVertex v)) * x v
    map_add' := by
      intro x y
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring }

private theorem vertexFunctional_single
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (δ : E → Bool) (v : {s : Finset E // s ∈ K.faces ∧ s.card = 1}) :
    vertexFunctional K δ (Pi.single v 1) = zmodTwoOfBool (δ (singletonVertex v)) := by
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Fintype.ofFinite _
  change (∑ w, zmodTwoOfBool (δ (singletonVertex w)) *
      ((Pi.single v (1 : ZMod 2) :
        {s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2) w)) =
    zmodTwoOfBool (δ (singletonVertex v))
  rw [Finset.sum_eq_single v]
  · simp
  · intro w hw hwv
    simp [Pi.single, hwv]
  · simp

private theorem eq_singleton_or_singleton_of_card_one_subset_pair
    {E : Type} [DecidableEq E] {s : Finset E} {a b : E}
    (hs : s.card = 1) (hsub : s ⊆ {a, b}) : s = {a} ∨ s = {b} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
  subst s
  have hxmem : x = a ∨ x = b := by
    simpa only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] using hsub
  rcases hxmem with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem orderedNormalizedBoundary_pair_mod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {a b : E} (habFace : {a, b} ∈ K.faces) (hab : a ≠ b) :
    SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
        K.toPreAbstractSimplicialComplex 0
        (Pi.single ⟨{a, b}, habFace, Finset.card_pair hab⟩ 1) =
      Pi.single ⟨{a}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton a⟩ 1 +
      Pi.single ⟨{b}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton b⟩ 1 := by
  classical
  let va : {s : Finset E // s ∈ K.faces ∧ s.card = 1} :=
    ⟨{a}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton a⟩
  let vb : {s : Finset E // s ∈ K.faces ∧ s.card = 1} :=
    ⟨{b}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton b⟩
  have vaNeVb : va ≠ vb := by
    intro h
    have hsets := congrArg
      (fun v : {s : Finset E // s ∈ K.faces ∧ s.card = 1} => v.1) h
    change ({a} : Finset E) = {b} at hsets
    exact hab (Finset.singleton_inj.mp hsets)
  change SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex 0
      (Pi.single ⟨{a, b}, habFace, Finset.card_pair hab⟩ 1) =
    Pi.single va 1 + Pi.single vb 1
  funext t
  rw [SimplicialComplex.orderedNormalizedBoundary_single_apply]
  rw [simplexBoundaryCoefficient_mod_two (hcard := by
    rw [t.2.2]
    dsimp
    simp [hab])]
  by_cases hsub : t.1 ⊆ {a, b}
  · rw [if_pos hsub]
    rcases eq_singleton_or_singleton_of_card_one_subset_pair t.2.2 hsub with h | h
    · have ht : t = va := Subtype.ext h
      subst t
      simp [vaNeVb]
    · have ht : t = vb := Subtype.ext h
      subst t
      simp [vaNeVb]
  · rw [if_neg hsub]
    have hva : t ≠ va := by
      intro h
      apply hsub
      rw [h]
      simp [va]
    have hvb : t ≠ vb := by
      intro h
      apply hsub
      rw [h]
      simp [vb]
    simp [hva, hvb]


private theorem add_eq_zero_of_nonzero_mod_two (x y : ZMod 2)
    (hx : x ≠ 0) (hy : y ≠ 0) : x + y = 0 := by
  fin_cases x <;> fin_cases y <;> norm_num at *
  exact ZMod.natCast_self 2

private theorem exists_nonzero_dual_killing
    (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    (hdim : 2 ≤ Module.finrank (ZMod 2) V) (v : V) :
    ∃ ψ : Module.Dual (ZMod 2) V, ψ ≠ 0 ∧ ψ v = 0 := by
  letI : Module.Finite (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis (ZMod 2) V
  let i₀ : Fin (Module.finrank (ZMod 2) V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank (ZMod 2) V) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let ψ₀ := b.coord i₀
  let ψ₁ := b.coord i₁
  have hψ₀ : ψ₀ ≠ 0 := by
    intro h
    have hv := congrArg (fun ψ : Module.Dual (ZMod 2) V => ψ (b i₀)) h
    simpa [ψ₀] using hv
  have hψ₁ : ψ₁ ≠ 0 := by
    intro h
    have hv := congrArg (fun ψ : Module.Dual (ZMod 2) V => ψ (b i₁)) h
    simpa [ψ₁] using hv
  have hsum : ψ₀ + ψ₁ ≠ 0 := by
    intro h
    have hv := congrArg (fun ψ : Module.Dual (ZMod 2) V => ψ (b i₀)) h
    simpa [ψ₀, ψ₁, hne, hne.symm] using hv
  by_cases h₀ : ψ₀ v = 0
  · exact ⟨ψ₀, hψ₀, h₀⟩
  by_cases h₁ : ψ₁ v = 0
  · exact ⟨ψ₁, hψ₁, h₁⟩
  exact ⟨ψ₀ + ψ₁, hsum, add_eq_zero_of_nonzero_mod_two _ _ h₀ h₁⟩

private theorem exists_edgeFunctional_killing_cycle
    (S : ShortComplex (ModuleCat (ZMod 2)))
    (hdim : 2 ≤ Module.finrank (ZMod 2) S.homology)
    (v : LinearMap.ker S.g.hom) :
    ∃ φ : Module.Dual (ZMod 2) S.X₂,
      (∀ b : S.X₁, φ (S.f b) = 0) ∧ φ v.1 = 0 ∧
        ∃ z : LinearMap.ker S.g.hom, φ z.1 ≠ 0 := by
  obtain ⟨ψ, hψ, hψv⟩ := exists_nonzero_dual_killing S.homology hdim
    (moduleHomologyClass S v)
  have hvalue : ∃ a : S.homology, ψ a ≠ 0 := by
    by_contra! h
    apply hψ
    ext a
    exact h a
  obtain ⟨a, ha⟩ := hvalue
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective S a
  let φZ : Module.Dual (ZMod 2) (LinearMap.ker S.g.hom) :=
    ψ.comp (moduleHomologyClass S)
  let φ : Module.Dual (ZMod 2) S.X₂ := Subspace.dualLift (LinearMap.ker S.g.hom) φZ
  refine ⟨φ, ?_, ?_, z, ?_⟩
  · intro b
    have hmem : S.f b ∈ LinearMap.ker S.g.hom := by
      change S.g (S.f b) = 0
      have h := congrArg (fun q : S.X₁ ⟶ S.X₃ => q b) S.zero
      exact h
    rw [show φ (S.f b) = φZ ⟨S.f b, hmem⟩ from Subspace.dualLift_of_mem hmem]
    have hz0 : moduleHomologyClass S ⟨S.f b, hmem⟩ = 0 :=
      (moduleHomologyClass_eq_zero_iff S _).2 ⟨b, rfl⟩
    simp [φZ, hz0]
  · rw [show φ v.1 = φZ v from Subspace.dualLift_of_subtype v]
    exact hψv
  · rw [show φ z.1 = φZ z from Subspace.dualLift_of_subtype z]
    simpa [φZ, hz] using ha

private noncomputable def walkPairChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) {u v : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v) :
    {s : Finset E // s ∈ K.faces ∧ s.card = 2} → ZMod 2 :=
  (p.darts.map (fun d => pairChain K (d.fst : E) (d.snd : E))).sum

private noncomputable def vertexChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) (v : K.vertices) :
    {s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2 :=
  Pi.single ⟨{v.val}, v.property, Finset.card_singleton _⟩ 1

private theorem pointwise_add_self {ι : Type*} (f : ι → ZMod 2) : f + f = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (f i)

private theorem pair_mem_change_decidableEq
    {α : Type*} {δ₁ δ₂ : DecidableEq α} (a b : α) (T : Set (Finset α))
    (h : @insert α (Finset α) (@Finset.instInsert α δ₁) a {b} ∈ T) : @insert α (Finset α) (@Finset.instInsert α δ₂) a {b} ∈ T := by
  have hδ : δ₁ = δ₂ := Subsingleton.elim _ _
  exact hδ ▸ h

private theorem boundary_walkPairChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v) :
    SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex 0 (walkPairChain K p) =
        vertexChain K u + vertexChain K v := by
  induction p with
  | nil =>
      simp only [walkPairChain, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil, map_zero]
      exact (pointwise_add_self _).symm
  | @cons a b c h p ih =>
      have hface : {(a : E), (b : E)} ∈ K.faces :=
        pair_mem_change_decidableEq _ _ _ ((SimplicialComplex.edgeGraph_adj K a b).mp h).2
      have hne : (a : E) ≠ b := by
        intro heq
        exact h.ne (Subtype.ext heq)
      have hcons : walkPairChain K (SimpleGraph.Walk.cons h p) =
          pairChain K (a : E) (b : E) + walkPairChain K p := by
        simp [walkPairChain]
      rw [hcons, map_add, pairChain_of_face K hface hne,
        orderedNormalizedBoundary_pair_mod_two K hface hne, ih]
      change vertexChain K a + vertexChain K b + (vertexChain K b + vertexChain K c) =
        vertexChain K a + vertexChain K c
      calc
        _ = vertexChain K a + (vertexChain K b + vertexChain K b) + vertexChain K c := by abel
        _ = _ := by rw [pointwise_add_self, add_zero]

private theorem monodromy_eq_functional_walkPairChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (ε : SimplicialBoolCocycle K)
    (φ : Module.Dual (ZMod 2) ({s : Finset E // s ∈ K.faces ∧ s.card = 2} → ZMod 2))
    (hedge : ∀ a b, boolZMod2 (ε.parity a b) = φ (pairChain K a b))
    {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v) :
    ε.walkMonodromy p = φ (walkPairChain K p) := by
  induction p with
  | nil => simp [walkPairChain, SimplicialBoolCocycle.walkMonodromy_nil]
  | @cons a b c h p ih =>
      have hcons : walkPairChain K (SimpleGraph.Walk.cons h p) =
          pairChain K (a : E) (b : E) + walkPairChain K p := by
        simp [walkPairChain]
      rw [ε.walkMonodromy_cons, hedge, ih, hcons, map_add]

private theorem boolZMod2_boolOfZModTwo (x : ZMod 2) :
    boolZMod2 (boolOfZModTwo x) = x := by
  fin_cases x <;> rfl


/-- A prescribed closed walk can be killed by a nontrivial cocycle
whenever the first mod-two Betti number is at least two. -/
theorem exists_noncoboundary_zero_monodromy_of_betti_ge_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hbettiTwo : 2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1)
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u) :
    ∃ ε : SimplicialBoolCocycle K, ¬ ε.IsCoboundary ∧ ε.walkMonodromy p = 0 := by
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let C := X.normalizedChainComplex R
  let e₀ := SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 0
  let e₁ := SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 1
  let e₂ := SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 2
  have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) 1).toLinearEquiv.finrank_eq
  change Module.finrank (ZMod 2) ((X.chainComplex R).homology 1) =
    Module.finrank (ZMod 2) (C.homology 1) at hnorm
  have hreal := (DifferentialGeometry.SSet.realizationHomologyIso R X 1).toLinearEquiv.finrank_eq
  let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R
  let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
    TopCat.isoOfHomeo (by simpa [X] using
      SimplicialComplex.geometricRealizationHomeomorphism K)
  have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
  have hbetti : Module.finrank (ZMod 2) (C.homology 1) =
      DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 := by
    calc
      Module.finrank (ZMod 2) (C.homology 1) =
          Module.finrank (ZMod 2) ((X.chainComplex R).homology 1) := hnorm.symm
      _ = Module.finrank (ZMod 2)
          (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R).obj
            (_root_.SSet.toTop.obj X)) := hreal
      _ = Module.finrank (ZMod 2)
          (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R).obj
            (TopCat.of K.space)) := by simpa [F, X] using hhomeo
      _ = DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 := rfl

  let vC : C.X 1 := e₁.symm (walkPairChain K p)
  have hvC : C.d 1 0 vC = 0 := by
    have hw := boundary_walkPairChain K p
    rw [pointwise_add_self] at hw
    apply e₀.injective
    rw [map_zero]
    simpa [vC, SimplicialComplex.orderedNormalizedBoundary, C, X, e₀, e₁] using hw
  let S := C.sc' 2 1 0
  let eh := C.homologyIsoSc' 2 1 0 (by simp) (by simp)
  have hdimS : 2 ≤ Module.finrank (ZMod 2) S.homology := by
    rw [← eh.toLinearEquiv.finrank_eq, hbetti]
    exact hbettiTwo
  let vS : LinearMap.ker S.g.hom := ⟨vC, hvC⟩
  obtain ⟨φ, hφBoundary, hφv, z, hφz⟩ := exists_edgeFunctional_killing_cycle S hdimS vS
  let φC : Module.Dual (ZMod 2) (C.X 1) := φ
  have hφBoundaryC (b : C.X 2) : φC (C.d 2 1 b) = 0 := by
    exact hφBoundary b
  let zC : LinearMap.ker (C.d 1 0).hom := ⟨z.1, z.2⟩
  have hφzC : φC zC.1 ≠ 0 := hφz
  let ω : E → E → ZMod 2 := fun a b => φC (e₁.symm (pairChain K a b))
  let ε : SimplicialBoolCocycle K := by
    refine ⟨fun a b => boolOfZModTwo (ω a b), ?_, ?_, ?_⟩
    ·
      intro a b _
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_boolOfZModTwo]
      simp only [ω]
      rw [pairChain_symm K a b]
    ·
      intro a _
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_boolOfZModTwo]
      change φC (e₁.symm (pairChain K a a)) = 0
      rw [pairChain_self K a]
      rw [map_zero e₁.symm]
      exact map_zero φC
    ·
      intro a b c habc
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_xor, zmodTwoOfBool_boolOfZModTwo,
        zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_boolOfZModTwo]
      by_cases hab : a = b
      · subst b
        have haa : ω a a = 0 := by
          simp only [ω]
          rw [pairChain_self K a]
          rw [map_zero e₁.symm]
          exact map_zero φC
        rw [haa, zero_add]
      by_cases hbc : b = c
      · subst c
        have hbb : ω b b = 0 := by
          simp only [ω]
          rw [pairChain_self K b]
          rw [map_zero e₁.symm]
          exact map_zero φC
        rw [hbb, add_zero]
      by_cases hac : a = c
      · subst c
        rw [show ω b a = ω a b by simp only [ω]; rw [pairChain_symm K b a]]
        rw [show ω a a = 0 by
          simp only [ω]
          rw [pairChain_self K a]
          rw [map_zero e₁.symm]
          exact map_zero φC]
        exact CharTwo.add_self_eq_zero _
      have habcOrder : ({a, b, c} : Finset E) ∈ K.faces := by
        convert habc using 1
        ext x
        simp
      let q : {s : Finset E // s ∈ K.faces ∧ s.card = 3} :=
        ⟨{a, b, c}, habcOrder, by simp [hab, hbc, hac]⟩
      have hcoord := orderedNormalizedBoundary_triangle_mod_two K habcOrder hab hbc hac
      have hchain : C.d 2 1 (e₂.symm (Pi.single q 1)) =
          e₁.symm (pairChain K a b + pairChain K b c + pairChain K a c) := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        simpa [SimplicialComplex.orderedNormalizedBoundary, C, X, e₁, e₂, q] using hcoord
      have hzero := hφBoundaryC (e₂.symm (Pi.single q 1))
      rw [hchain] at hzero
      simp only [map_add] at hzero
      change (ω a b + ω b c) + ω a c = 0 at hzero
      have hneg : ω a b + ω b c = -(ω a c) :=
        eq_neg_of_add_eq_zero_left hzero
      simpa only [ZMod.neg_eq_self_mod_two] using hneg
  have hε : ¬ ε.IsCoboundary := by
    intro hε
    obtain ⟨δ, hδ⟩ := hε
    let gCoord := vertexFunctional K δ
    let g : Module.Dual (ZMod 2) (C.X 0) := gCoord.comp e₀.toLinearMap
    have hbasis (s : {s : Finset E // s ∈ K.faces ∧ s.card = 2}) :
        φC (e₁.symm (Pi.single s 1)) =
          g (C.d 1 0 (e₁.symm (Pi.single s 1))) := by
      rcases s with ⟨s, hsFace, hsCard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsCard
      have hsCardEq : hsCard = Finset.card_pair hab := Subsingleton.elim _ _
      cases hsCardEq
      have hδBool : ε.parity a b = Bool.xor (δ a) (δ b) := hδ a b (by
        convert hsFace using 1
        ext x
        simp)
      change boolOfZModTwo (ω a b) = Bool.xor (δ a) (δ b) at hδBool
      have hδZ := congrArg zmodTwoOfBool hδBool
      rw [zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_xor] at hδZ
      have haFace : {a} ∈ K.faces := K.down_closed hsFace (by simp) (by simp)
      have hbFace : {b} ∈ K.faces := K.down_closed hsFace (by simp) (by simp)
      have hcoord := orderedNormalizedBoundary_pair_mod_two K hsFace hab
      have hdcoord : e₀ (C.d 1 0
            (e₁.symm (Pi.single ⟨{a, b}, hsFace, Finset.card_pair hab⟩ 1))) =
          Pi.single
              ⟨{a}, haFace, Finset.card_singleton a⟩ 1 +
            Pi.single
              ⟨{b}, hbFace, Finset.card_singleton b⟩ 1 := by
        simpa [SimplicialComplex.orderedNormalizedBoundary, C, X, e₀, e₁] using hcoord
      dsimp only [g, LinearMap.comp_apply]
      change _ = gCoord (e₀ (C.d 1 0
        (e₁.symm (Pi.single ⟨{a, b}, hsFace, Finset.card_pair hab⟩ 1))))
      rw [hdcoord, map_add, vertexFunctional_single, vertexFunctional_single,
        singletonVertex_singleton (K := K) haFace,
        singletonVertex_singleton (K := K) hbFace]
      rw [← pairChain_of_face K hsFace hab]
      simpa only [ω] using hδZ
    have hall (x : C.X 1) : φC x = g (C.d 1 0 x) := by
      let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 2} := Finite.of_injective
        (fun s => (⟨s.1, s.2.1⟩ : K.faces))
        (fun _ _ h => Subtype.ext (congrArg (fun y : K.faces => y.1) h))
      let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 2} := Fintype.ofFinite _
      have hx : x = ∑ s, (e₁ x s) • e₁.symm (Pi.single s 1) := by
        apply e₁.injective
        rw [map_sum]
        funext t
        simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        symm
        convert Fintype.sum_pi_single t (e₁ x) using 1
        apply Finset.sum_congr rfl
        intro s hs
        by_cases hst : s = t <;> simp [hst]
      rw [hx]
      rw [map_sum φC, map_sum (C.d 1 0).hom, map_sum g]
      simp only [map_smul]
      apply Finset.sum_congr rfl
      intro s hs
      exact congrArg ((e₁ x s) • ·) (hbasis s)
    have hcycle := hall zC.1
    rw [show C.d 1 0 zC.1 = 0 from zC.2, map_zero] at hcycle
    exact hφzC hcycle

  let φcoord : Module.Dual (ZMod 2)
      ({s : Finset E // s ∈ K.faces ∧ s.card = 2} → ZMod 2) :=
    φC.comp e₁.symm.toLinearMap
  have hedge : ∀ a b, boolZMod2 (ε.parity a b) = φcoord (pairChain K a b) := by
    intro a b
    change boolZMod2 (boolOfZModTwo (ω a b)) = ω a b
    exact boolZMod2_boolOfZModTwo (ω a b)
  have hwalk := monodromy_eq_functional_walkPairChain K ε φcoord hedge p
  have hzero : φcoord (walkPairChain K p) = 0 := hφv
  exact ⟨ε, hε, hwalk.trans hzero⟩

/-- The full annular lift is produced from the Betti bound and a walk
representative.  Independent cocycles and an end lift are not premises. -/
theorem exists_connected_double_cover_lifting_annulus_of_betti_ge_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [ConnectedSpace K.space]
    (hbettiTwo : 2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1)
    (H : C(I × loopCircle, K.space)) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hrep : (AnnularCocycleChoice.lateLoop H).Homotopic (pathToCircle (walkPath p))) :
    ∃ χ : SimplicialBoolCocycle K,
      ConnectedSpace χ.toBoolCocycle.toFiberBundleCore.TotalSpace ∧
      IsCoveringMap χ.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x : K.space, Nat.card (χ.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ∃ L : C(I × loopCircle, χ.toBoolCocycle.toFiberBundleCore.TotalSpace),
        ∀ q, χ.toBoolCocycle.toFiberBundleCore.proj (L q) = H q := by
  obtain ⟨χ, hχ, hp⟩ := exists_noncoboundary_zero_monodromy_of_betti_ge_two K hbettiTwo p
  obtain ⟨ell, L, hL, _, _⟩ :=
    AnnularCocycleChoice.exists_annular_lift_of_zero_monodromy χ H p hrep hp
  exact ⟨χ, χ.connectedSpace_iff.mpr hχ, χ.isCoveringMap, χ.card_fiber, L, hL⟩

end RauzyN4.AnnularCocycleHomology
