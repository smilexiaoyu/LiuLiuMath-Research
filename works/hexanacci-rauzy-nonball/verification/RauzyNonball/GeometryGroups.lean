import RauzyNonball.GeometryColumns

/-! Explicit incident source groups and boundary absorption in the standard plane. -/

open scoped Topology
namespace RauzyNonball.Geometry
open Set
noncomputable section

variable {p n h : ℕ}

theorem closure_interior_levelTile (hp : 0 < p) (h : ℕ) (z : Fin (p+1) → ℤ) :
    closure (interior (levelTile (p+1) h z)) = levelTile (p+1) h z := by
  let e := (HpowEquiv (p+1) h).toHomeomorph
  change closure (interior (e '' pathTile (p+1) z)) = e '' pathTile (p+1) z
  rw [← e.image_interior,← e.image_closure,closure_interior_pathTile hp]

theorem levelTile_disjoint_interior (hp : 0 < p) (h : ℕ) {z w : Fin (p+1) → ℤ} (hne : z≠w) :
    Disjoint (levelTile (p+1) h z) (interior (levelTile (p+1) h w)) := by
  let e := (HpowEquiv (p+1) h).toHomeomorph
  change Disjoint (e '' pathTile (p+1) z) (interior (e '' pathTile (p+1) w))
  rw [← e.image_interior]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  exact Set.disjoint_left.mp (pathTile_disjoint_interior hp hne) ha (e.injective he ▸ hb)

/-- Every high-hinge contact has a third tile at the same point, including contacts
outside the original tile's interior. -/
theorem third_incident_levelTile (hp : 0 < p) (h : ℕ) {y : Plane (p+1)} {u v : Fin (p+1) → ℤ}
    (hu : y ∈ levelTile (p+1) h u) (hv : y ∈ levelTile (p+1) h v) (hlarge : 1 < nu (u-v)) :
    ∃ z, y ∈ levelTile (p+1) h z ∧ z ≠ u ∧ z ≠ v := by
  by_contra hno
  have stay {t} (walk : Topology.IncidenceWalk (levelTile (p+1) h)
      (fun a b => nu (a-b) ≤ 1) y u t) : t = u := by
    induction walk with
    | refl => rfl
    | @tail a b _ edge ih =>
      by_contra hbu
      have hbv : b=v := by by_contra h; exact hno ⟨b,edge.2.1,hbu,h⟩
      have hedge := edge.2.2
      rw [ih,hbv] at hedge
      exact hlarge.not_ge hedge
  have hvu := stay (full_level_incidenceWalk hp h y hu hv)
  simp [hvu,nu] at hlarge

def sourceSide (n h : ℕ) (x : Plane n) (color : (Fin h → Bool) → Bool) (c : Bool) :
    Set (Plane n) :=
  ⋃ i : {i : Fin h → Bool // x ∈ depthColumn n h i ∧ color i = c}, depthColumn n h i.val

def sourceNeighborhood (n h : ℕ) (x : Plane n) : Set (Plane n) :=
  (⋃ i : {i : Fin h → Bool // x ∉ depthColumn n h i}, depthColumn n h i.val)ᶜ

/-- The two sides are the unions of the prescribed colors among the actual
original columns incident at x. All of their local intersection is in the
frontier of the original full tile, and interior points of each side approach x. -/
theorem grouped_original_boundary_absorption (hn : 2 ≤ n) (h : ℕ) (x : Plane n)
    (color : (Fin h → Bool) → Bool)
    (cut : ∀ a b, x ∈ depthColumn n h a → x ∈ depthColumn n h b →
      nu (depthCorner n h a - depthCorner n h b) ≤ 1 → color a = color b)
    (both : ∀ c, ∃ a, x ∈ depthColumn n h a ∧ color a = c) :
    IsOpen (sourceNeighborhood n h x) ∧ x ∈ sourceNeighborhood n h x ∧
      (∀ c, IsClosed (sourceSide n h x color c) ∧ sourceSide n h x color c ⊆ fullTile n ∧
        x ∈ closure (interior (sourceSide n h x color c))) ∧
      fullTile n ∩ sourceNeighborhood n h x ⊆ sourceSide n h x color false ∪ sourceSide n h x color true ∧
      sourceNeighborhood n h x ∩ (sourceSide n h x color false ∩ sourceSide n h x color true) ⊆
        frontier (fullTile n) := by
  classical
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let n := p+1
  have hp : 0 < p := by omega
  have closed (i : Fin h → Bool) : IsClosed (depthColumn n h i) :=
    isClosed_cylinder (Nat.succ_pos p) _
  have sub (i : Fin h → Bool) : depthColumn n h i ⊆ fullTile n := cylinder_subset_fullTile _ _
  have through {y : Plane n} (hN : y ∈ sourceNeighborhood n h x) {i : Fin h → Bool}
      (hi : y ∈ depthColumn n h i) : x ∈ depthColumn n h i := by
    by_contra hx
    exact hN (mem_iUnion.mpr ⟨⟨i,hx⟩,hi⟩)
  refine ⟨(isClosed_iUnion_of_finite (fun i : {i // x ∉ depthColumn n h i} => closed i.val)).isOpen_compl,
    ?_,?_,?_,?_⟩
  · intro hbad
    obtain ⟨i,hi⟩ := mem_iUnion.mp hbad
    exact i.property hi
  · intro c
    have hc := isClosed_iUnion_of_finite (fun i : {i // x ∈ depthColumn n h i ∧ color i=c} => closed i.val)
    refine ⟨hc,?_,?_⟩
    · intro y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact sub _ hi
    · obtain ⟨i,hi,he⟩ := both c
      have hs : depthColumn n h i ⊆ sourceSide n h x color c :=
        fun _ hu => mem_iUnion.mpr ⟨⟨i,hi,he⟩,hu⟩
      exact closure_mono (interior_mono hs) ((closure_interior_cylinder hp _).ge hi)
  · rintro y ⟨hy,hN⟩
    obtain ⟨i,hi⟩ := depthColumn_cover n h hy
    have hxi := through hN hi
    cases he : color i with
    | false => exact Or.inl (mem_iUnion.mpr ⟨⟨i,hxi,he⟩,hi⟩)
    | true => exact Or.inr (mem_iUnion.mpr ⟨⟨i,hxi,he⟩,hi⟩)
  · rintro y ⟨hN,hL,hR⟩
    obtain ⟨⟨u,_,hcu⟩,hu⟩ := mem_iUnion.mp hL
    obtain ⟨⟨v,_,hcv⟩,hv⟩ := mem_iUnion.mp hR
    rw [frontier,(isClosed_fullTile (Nat.succ_pos p)).closure_eq]
    refine ⟨sub u hu,?_⟩
    intro hy
    have same {a b} (walk : Topology.IncidenceWalk (depthColumn n h)
        (fun i j => nu (depthCorner n h i - depthCorner n h j) ≤ 1) y a b) : color a = color b := by
      induction walk with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (cut _ _ (through hN edge.1) (through hN edge.2.1) edge.2.2)
    have eqc := same (original_incidenceWalk hp h hy hu hv)
    simp [hcu,hcv] at eqc

#print axioms closure_interior_levelTile
#print axioms levelTile_disjoint_interior
#print axioms third_incident_levelTile
#print axioms grouped_original_boundary_absorption
end
end RauzyNonball.Geometry
