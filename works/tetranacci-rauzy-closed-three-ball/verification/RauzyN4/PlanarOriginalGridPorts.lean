import RauzyN4.PlanarOriginalInitialPatch

/-! Choose all coordinates in the old charts with disjoint physical
ports, including ports on shared edges with different parametrizations. -/
noncomputable section
namespace RauzyN4.PlanarGridPorts

open Set PlanarMesh
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

set_option autoImplicit false

variable {F E : Type}

def nodes {m : ℕ} (G : SquareGrid m) : Set (ℝ × ℝ) :=
  {p | ∃ i : Fin m, ∃ a b : Fin (m+1),
    p = (G.columns.x a,(G.rows i).x b)}

theorem nodes_finite {m : ℕ} (G : SquareGrid m) : (nodes G).Finite := by
  let f (p : Fin m × Fin (m+1) × Fin (m+1)) := (G.columns.x p.2.1,(G.rows p.1).x p.2.2)
  exact (finite_range f).subset fun _ ⟨i,a,b,h⟩ => ⟨(i,a,b),h.symm⟩

def corners : Set (ℝ × ℝ) := ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)
def ports {m : ℕ} (q : (ℝ × ℝ) → E) (G : SquareGrid m) := q '' (nodes G \ corners)

theorem ports_finite {m : ℕ} (q : (ℝ × ℝ) → E) (G : SquareGrid m) :
    (ports q G).Finite := ((nodes_finite G).subset diff_subset).image q

private theorem in_axis {m : ℕ} (g : AxisGrid m) (a : Fin (m+1)) : g.x a ∈ Icc (0 : ℝ) 1 := by
  rw [←g.first,←g.last]
  exact ⟨g.strict.monotone (Fin.zero_le a),g.strict.monotone (Fin.le_last a)⟩

/-- All axis values used at a noncorner node include a chosen interior
coordinate. Either coordinate of every preimage of an old physical port
is therefore excluded from the parameter search. -/
theorem fresh_grid (q : (ℝ × ℝ) → E) (inj : InjOn q squareDomain)
    (old : Set E) (finite : old.Finite) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : SquareGrid m) (v : GridCuts m → ℝ), Function.Injective v ∧
      (∀ k : Fin (m-1), G.columns.x ⟨k.val+1,by have := k.isLt; omega⟩ = v (.inl k)) ∧
      (∀ i : Fin m, ∀ k : Fin (m-1), (G.rows i).x ⟨k.val+1,by have := k.isLt; omega⟩ =
        v (.inr (i,k))) ∧ Disjoint (ports q G) old := by
  classical
  let pre := squareDomain ∩ q ⁻¹' old
  have fp : pre.Finite := Finite.of_finite_image
    (finite.subset (image_subset_iff.mpr fun _ h => h.2)) (inj.mono inter_subset_left)
  let forbidden := (fp.image Prod.fst).toFinset ∪ (fp.image Prod.snd).toFinset
  obtain ⟨G,v,vi,avoid,cols,rows⟩ := choose_square_grid m (by omega) forbidden
  refine ⟨G,v,vi,cols,rows,disjoint_left.mpr ?_⟩
  rintro _ ⟨p,⟨⟨i,a,b,hp⟩,nc⟩,rfl⟩ hh
  subst p
  have hit : (G.columns.x a,(G.rows i).x b) ∈ pre :=
    ⟨⟨in_axis _ _,in_axis _ _⟩,hh⟩
  have A : G.columns.x a ∈ forbidden := Finset.mem_union_left _
    ((fp.image Prod.fst).mem_toFinset.mpr ⟨_,hit,rfl⟩)
  have B : (G.rows i).x b ∈ forbidden := Finset.mem_union_right _
    ((fp.image Prod.snd).mem_toFinset.mpr ⟨_,hit,rfl⟩)
  have interiorIndex (u : Fin (m+1)) (hu : u.val ≠ 0) (hv : u.val ≠ m) :
      ∃ k : Fin (m-1), k.val+1 = u.val := by
    have := u.isLt
    refine ⟨⟨u.val-1,by omega⟩,?_⟩
    change (u.val - 1) + 1 = u.val
    omega
  have onEnd (x : Fin (m+1)) (T : AxisGrid m) (hx : x.val=0 ∨ x.val=m) :
      T.x x ∈ ({0,1} : Set ℝ) := by
    rcases hx with z | last
    · rw [show x=0 from Fin.ext z,T.first]
      simp
    · rw [show x=Fin.last m from Fin.ext last,T.last]
      simp
  by_cases h : a.val=0 ∨ a.val=m
  · by_cases j : b.val=0 ∨ b.val=m
    · exact nc ⟨onEnd _ _ h,onEnd _ _ j⟩
    obtain ⟨k,hk⟩ := interiorIndex b (fun t => j (Or.inl t)) (fun t => j (Or.inr t))
    have e : (⟨k.val+1,by have := k.isLt; omega⟩ : Fin (m+1)) = b := Fin.ext hk
    exact avoid (.inr (i,k)) ((rows i k) ▸ (e.symm ▸ B))
  · obtain ⟨k,hk⟩ := interiorIndex a (fun t => h (Or.inl t)) (fun t => h (Or.inr t))
    have e : (⟨k.val+1,by have := k.isLt; omega⟩ : Fin (m+1)) = a := Fin.ext hk
    exact avoid (.inl k) ((cols k) ▸ (e.symm ▸ A))

def staggered {m : ℕ} (G : SquareGrid m) : Prop :=
  ∃ v : GridCuts m → ℝ, Function.Injective v ∧
    (∀ k : Fin (m-1), G.columns.x ⟨k.val+1,by have := k.isLt; omega⟩ = v (.inl k)) ∧
    ∀ i : Fin m, ∀ k : Fin (m-1), (G.rows i).x ⟨k.val+1,by have := k.isLt; omega⟩ =
      v (.inr (i,k))

theorem choose_patch_grids [Finite F] (q : F → (ℝ × ℝ) → E)
    (hi : ∀ f, InjOn (q f) squareDomain) (old : Set E) (ho : old.Finite)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G : F → SquareGrid m, (∀ f, staggered (G f) ∧ Disjoint (ports (q f) (G f)) old) ∧
      ∀ i j, i ≠ j → Disjoint (ports (q i) (G i)) (ports (q j) (G j)) := by
  classical
  letI := Fintype.ofFinite F
  have sel (s : Finset F) : ∃ G : F → SquareGrid m,
      (∀ f ∈ s, staggered (G f) ∧ Disjoint (ports (q f) (G f)) old) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ports (q i) (G i)) (ports (q j) (G j)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨G,_,_,_,_⟩ := choose_square_grid m (by omega) ∅
      exact ⟨fun _ => G,by simp,by simp⟩
    | @insert f s hout ih =>
      obtain ⟨G,hg,hpair⟩ := ih
      let used := ⋃ i : (↑s : Set F), ports (q i.val) (G i.val)
      have fu : used.Finite := Set.finite_iUnion fun i => ports_finite _ _
      obtain ⟨N,v,hv,hx,hy,hapart⟩ := fresh_grid (q f) (hi f) (old ∪ used) (ho.union fu) m hm
      let G' (i : F) := if i=f then N else G i
      have gf : G' f = N := by simp [G']
      have prev (i : F) (h : i ∈ s) : G' i = G i := by
        simp [G', show i ≠ f from fun e => hout (e ▸ h)]
      have far (i : F) (h : i ∈ s) : Disjoint (ports (q f) N) (ports (q i) (G i)) :=
        hapart.mono_right ((subset_iUnion (fun v : (↑s : Set F) => ports (q v.val) (G v.val))
          ⟨i,h⟩).trans subset_union_right)
      refine ⟨G',?_,?_⟩
      · intro i h
        rcases Finset.mem_insert.mp h with e | prev'
        · subst i
          rw [gf]
          exact ⟨⟨v,hv,hx,hy⟩,hapart.mono_right subset_union_left⟩
        · rw [prev i prev']
          exact hg i prev'
      · intro i hi' j hj ne
        rcases Finset.mem_insert.mp hi' with h | h <;> rcases Finset.mem_insert.mp hj with k | k
        · exact (ne (h.trans k.symm)).elim
        · subst i
          rw [gf,prev j k]
          exact far j k
        · subst j
          rw [gf,prev i h]
          exact (far i h).symm
        · rw [prev i h,prev j k]
          exact hpair i h j k ne
  obtain ⟨G,gr,pairs⟩ := sel Finset.univ
  exact ⟨G,fun f => gr f (Finset.mem_univ _),fun i j => pairs i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

theorem literal_target_grids (l : Bool) (c : R148CompleteMacroContexts.Context)
    (keep : Set R148WholeMacroFaces.FaceId) (m : ℕ) (hm : 2 ≤ m) :
    let T := PlanarInitialPatch.patch l c keep
    ∃ (q : T.C → (ℝ × ℝ) → BingActualCubicalCells.E3) (G : T.C → SquareGrid m),
      (∀ f, IsPLHomeomorphOn (q f) squareDomain (T.X.disk f)) ∧
      (∀ f, staggered (G f) ∧ Disjoint (ports (q f) (G f)) T.ports) ∧
      (∀ i j, i ≠ j → Disjoint (ports (q i) (G i)) (ports (q j) (G j))) ∧
      ∀ f, ∃ (ops : List RectEditData) (leaves : List (Set (ℝ × ℝ))),
        RectExecution [squareDomain] ops leaves ∧ ops.length = m*m-1 ∧ leaves.length=m*m ∧
          ∀ D ∈ leaves, ∃ i j : Fin m, D=(G f).box i j := by
  classical
  let T := PlanarInitialPatch.patch l c keep
  letI := T.fC
  letI := T.fI
  obtain ⟨chart,chartPL⟩ := (show IsPLBall 2 squareDomain from
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc zero_lt_one))
  let q (f : T.C) := (T.X.chart f) ∘ Function.invFunOn chart (stdSimplex ℝ (Fin 3))
  have hp (f : T.C) : IsPLHomeomorphOn (q f) squareDomain (T.X.disk f) :=
    chartPL.symm.trans (T.X.chart_pl f)
  have fin : T.ports.Finite :=
    (finite_range (fun p : T.I × Bool => T.X.arc p.1 (portParam p.2))).subset
      (fun _ ⟨i,b,h⟩ => ⟨(i,b),h.symm⟩)
  obtain ⟨G,old,pair⟩ := choose_patch_grids q (fun f => (hp f).bijOn.injOn) T.ports fin m hm
  exact ⟨q,G,hp,old,pair,fun f => (G f).finite_edits (by omega)⟩

end RauzyN4.PlanarGridPorts
