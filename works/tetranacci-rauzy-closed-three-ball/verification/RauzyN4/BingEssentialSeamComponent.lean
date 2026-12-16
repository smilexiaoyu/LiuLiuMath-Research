import RauzyN4.BingSeamLiftObstruction
import RauzyN4.BingSeamIntegerWinding

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingEssentialSeamComponent
open BingOriginalSphereRetraction

/-- One physical component, its actual restricted map, and a real lift on the universal cover. -/
structure EssentialComponent {P : Set E} (f : C(P,S2)) (h : C(S2,ℝ)) (r : ℝ)
    (j : loopCircle ≃ₜ ↥{y : S2 | h y = r}) (J : Set E) where
  subset_source : J ⊆ P
  pl : IsPLSphere 1 J
  p : loopCircle ≃ₜ J
  ρ : C(loopCircle,loopCircle)
  F : C(ℝ,ℝ)
  n : ℤ
  nonzero : n ≠ 0
  map_eq : ∀ z : loopCircle, f (Set.inclusion subset_source (p z)) = (j (ρ z)).val
  lift_eq : ∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle)
  shift_eq : ∀ t : ℝ, F (t + 1) = F t + (n : ℝ)
  onto : Function.Surjective ρ

variable {P J : Set E} {f : C(P,S2)} {h : C(S2,ℝ)} {r : ℝ}
variable {j : loopCircle ≃ₜ ↥{y : S2 | h y = r}}

/-- Equality of the two parametrized maps into the original target sphere. -/
theorem EssentialComponent.map_comp (A : EssentialComponent f h r j J) :
    f.comp ((⟨Set.inclusion A.subset_source, continuous_inclusion A.subset_source⟩ : C(J,P)).comp
      (A.p : C(loopCircle,J))) =
      (⟨fun z => (j z).val, continuous_subtype_val.comp j.continuous⟩ : C(loopCircle,S2)).comp A.ρ :=
  ContinuousMap.ext A.map_eq

/-- The map restricted to this whole physical circle alone covers the whole target level. -/
theorem EssentialComponent.range_eq (A : EssentialComponent f h r j J) :
    range (fun x : J => f (Set.inclusion A.subset_source x)) = {y : S2 | h y = r} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨t,rfl⟩ := A.p.surjective x
    change h (f (Set.inclusion A.subset_source (A.p t))) = r
    rw [A.map_eq]
    exact (j (A.ρ t)).property
  · intro hy
    obtain ⟨t,ht⟩ := A.onto (j.symm ⟨y,hy⟩)
    refine ⟨A.p t, ?_⟩
    change f (Set.inclusion A.subset_source (A.p t)) = y
    rw [A.map_eq, ht, j.apply_symm_apply]

theorem EssentialComponent.shift_unique (A : EssentialComponent f h r j J)
    (G : C(ℝ,ℝ)) (m : ℤ) (hg : ∀ t : ℝ, (G t : loopCircle) = A.ρ (t : loopCircle))
    (hm : ∀ t : ℝ, G (t + 1) = G t + (m : ℝ)) : A.n = m :=
  BingSeamIntegerWinding.integer_shift_unique A.ρ A.F G A.n m A.lift_eq hg A.shift_eq hm

/-- Select from the given physical family a component on which the target circle map has
nonzero integral winding. -/
theorem exists_essential_component {P : Set E} (f : C(P,S2)) (h : C(S2,ℝ)) (r : ℝ)
    (lo hi : S2) (hlo : h lo < r) (hhi : r < h hi) (hf : ¬ f.Nullhomotopic)
    (j : loopCircle ≃ₜ ↥{y : S2 | h y = r}) (C : Set (Set E)) (hfin : C.Finite)
    (hd : C.PairwiseDisjoint id) (hcir : ∀ J ∈ C, IsPLSphere 1 J)
    (hsum : (Subtype.val : P → E) '' {x : P | h (f x) = r} = ⋃₀ C) :
    ∃ J ∈ C, Nonempty (EssentialComponent f h r j J) := by
  classical
  let Z : Set P := {x | h (f x) = r}
  let B : Set S2 := {y | h y = r}
  let b : C(Z,B) := ⟨fun x => ⟨f x.val,x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let v : C(Z,loopCircle) := (j.symm : C(B,loopCircle)).comp b
  have hno : ¬ ∃ F : C(Z,ℝ), ∀ x, (F x : loopCircle) = v x := by
    rintro ⟨F,hF⟩
    apply BingSeamLiftObstruction.no_real_lift_on_level f h r lo hi hlo hhi hf j
    refine ⟨F, fun x => ?_⟩
    change (j (F x : loopCircle)).val = (b x).val
    rw [hF]
    exact congrArg Subtype.val (j.apply_symm_apply (b x))
  let physical : C(Z,E) := ⟨fun x => x.val.val,
    continuous_subtype_val.comp continuous_subtype_val⟩
  let pieces (i : C) : Set Z := physical ⁻¹' i.val
  have hclosed (i : C) : IsClosed (pieces i) :=
    (hcir i.val i.property).isPolyhedron.isCompact.isClosed.preimage physical.continuous
  have hdis : Pairwise (fun i k : C => Disjoint (pieces i) (pieces k)) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro x hxi hxk
    have hne : i.val ≠ k.val := fun hh => hik (Subtype.ext hh)
    exact Set.disjoint_left.mp (hd i.property k.property hne) hxi hxk
  have hcover : ⋃ i, pieces i = univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x.val.val ∈ ⋃₀ C := hsum.subset ⟨x.val, x.property, rfl⟩
    obtain ⟨J,hJ,hxJ⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨J,hJ⟩, hxJ⟩
  let : Finite C := hfin.to_subtype
  obtain ⟨i,hiNo⟩ :=
    BingSeamLiftObstruction.exists_piece_without_lift v hno pieces hclosed hdis hcover
  have hiZ (x : i.val) : x.val ∈ (Subtype.val : P → E) '' Z :=
    hsum.symm.subset (mem_sUnion_of_mem x.property i.property)
  have hiP : i.val ⊆ P := by
    intro x hx
    obtain ⟨u, -, hu⟩ := hiZ ⟨x,hx⟩
    change u.val = x at hu
    rw [← hu]
    exact u.property
  have hiLevel (x : i.val) : Set.inclusion hiP x ∈ Z := by
    obtain ⟨u, hu, huv⟩ := hiZ x
    have heq : u = Set.inclusion hiP x := Subtype.ext huv
    exact heq ▸ hu
  let k : i.val ≃ₜ pieces i := {
    toFun := fun x => ⟨⟨Set.inclusion hiP x, hiLevel x⟩, x.property⟩
    invFun := fun x => ⟨physical x.val, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_inclusion hiP).subtype_mk _).subtype_mk _
    continuous_invFun := (physical.continuous.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨p⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one (hcir i.val i.property)
  let q := p.trans k
  let w : C(pieces i,loopCircle) := v.restrict (pieces i)
  let ρ : C(loopCircle,loopCircle) := w.comp (q : C(loopCircle,pieces i))
  have hρ : ¬ ∃ G : C(loopCircle,ℝ), ∀ z, (G z : loopCircle) = ρ z := by
    rintro ⟨G,hG⟩
    apply hiNo
    refine ⟨G.comp (q.symm : C(pieces i,loopCircle)), fun x => ?_⟩
    change (G (q.symm x) : loopCircle) = w x
    rw [hG]
    exact congrArg w (q.apply_symm_apply x)
  obtain ⟨F,n,hn,hl,hs,honto⟩ := BingSeamIntegerWinding.exists_nonzero_shift_of_no_real_lift ρ hρ
  refine ⟨i.val, i.property, ⟨⟨hiP, hcir i.val i.property, p, ρ, F, n, hn, ?_, hl, hs, honto⟩⟩⟩
  intro z
  exact congrArg Subtype.val (j.apply_symm_apply (b (q z).val)).symm

end RauzyN4.BingEssentialSeamComponent
