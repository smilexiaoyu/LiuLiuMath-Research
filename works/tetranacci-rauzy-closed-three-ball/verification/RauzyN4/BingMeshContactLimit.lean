import Mathlib

/-!
The analytic passage from complete contact reflection and shrinking whole
pair faces to the boundary properties of one specified limit map. None of
the finite geometry, mesh realization or compact-protection hypotheses is
asserted here for the original macro model; their actual producers must be
joined separately.
-/

noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.BingMeshContactLimit
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Two-sided approximation of the actual image sets, together with uniform
convergence on the same parameters, identifies the entire closed image. -/
theorem compact_image_eq_limit
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (C : Set X) (T : Set Y) (hc : IsCompact C) (ht : IsClosed T)
    (f : ℕ → X → Y) (F : X → Y) (hF : Continuous F)
    (unif : TendstoUniformly f F atTop)
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ C, ∃ y ∈ T, dist (f n x) y < ε) ∧
      (∀ y ∈ T, ∃ x ∈ C, dist (f n x) y < ε)) :
    F '' C = T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply ht.closure_eq.subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hp : 0 < ε/2 := by linarith
    obtain ⟨n,hn,hu⟩ := ((near (ε/2) hp).and
      (Metric.tendstoUniformly_iff.mp unif (ε/2) hp)).exists
    obtain ⟨y,hy,hxy⟩ := hn.1 x hx
    refine ⟨y,hy,?_⟩
    exact (dist_triangle (F x) (f n x) y).trans_lt (by linarith [hu x])
  · intro y hy
    apply ((hc.image hF).isClosed.closure_eq).subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hp : 0 < ε/2 := by linarith
    obtain ⟨n,hn,hu⟩ := ((near (ε/2) hp).and
      (Metric.tendstoUniformly_iff.mp unif (ε/2) hp)).exists
    obtain ⟨x,hx,hxy⟩ := hn.2 y hy
    refine ⟨F x,⟨x,hx,rfl⟩,?_⟩
    rw [dist_comm]
    exact (dist_triangle (F x) (f n x) y).trans_lt (by linarith [hu x])

/-- A shared target point of the two incident pairs is pulled back to a
point of BOTH entire model faces, including their lower-dimensional parts.
This is why four-body, rather than pairwise, reflection is used. -/
theorem boundary_injective_of_whole_pair_faces
    {X Y : Type*} [MetricSpace X] (B : Set X) (F : X → Y)
    (ι : ℕ → Type*) (cell : (n : ℕ) → ι n → Set X)
    (target : (n : ℕ) → ι n → Set Y)
    (maps : ∀ n i, MapsTo F (cell n i) (target n i))
    (four : ∀ n (a : Fin 4 → ι n) y, (∀ k, y ∈ target n (a k)) →
      ∃ z, ∀ k, z ∈ cell n (a k))
    (mesh : ℕ → ℝ) (small : Tendsto mesh atTop (nhds 0))
    (faces : ∀ n x, x ∈ frontier B → ∃ i j,
      x ∈ cell n i ∩ cell n j ∧
      ∀ u ∈ cell n i ∩ cell n j, ∀ v ∈ cell n i ∩ cell n j,
        dist u v ≤ mesh n) :
    InjOn F (frontier B) := by
  intro x hx y hy heq
  by_contra hne
  have hd : 0 < dist x y := dist_pos.mpr hne
  have late : ∀ᶠ n : ℕ in atTop, mesh n < dist x y / 4 :=
    small.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < dist x y / 4))
  obtain ⟨n,hn⟩ := late.exists
  obtain ⟨a,b,hxab,hab⟩ := faces n x hx
  obtain ⟨c,d,hycd,hcd⟩ := faces n y hy
  have hxc : F x ∈ target n c := heq.symm ▸ maps n c hycd.1
  have hxd : F x ∈ target n d := heq.symm ▸ maps n d hycd.2
  obtain ⟨z,hz⟩ := four n ![a,b,c,d] (F x) (by
    intro k
    fin_cases k
    · exact maps n a hxab.1
    · exact maps n b hxab.2
    · exact hxc
    · exact hxd)
  have hzab : z ∈ cell n a ∩ cell n b := ⟨hz 0,hz 1⟩
  have hzcd : z ∈ cell n c ∩ cell n d := ⟨hz 2,hz 3⟩
  have h₁ := hab x hxab z hzab
  have h₂ := hcd z hzcd y hycd
  linarith [dist_triangle x z y]

/-- Protection concerns whole closed cells containing an interior point.
An exterior cell at the same level meets the root only on its frontier.
Exact pair reflection therefore forbids an interior/boundary limit fiber. -/
theorem separated_images_of_protected_cells
    {X Y : Type*} [TopologicalSpace X] (B : Set X) (F : X → Y)
    (ι : ℕ → Type*) (cell : (n : ℕ) → ι n → Set X)
    (target : (n : ℕ) → ι n → Set Y)
    (maps : ∀ n i, MapsTo F (cell n i) (target n i))
    (pairs : ∀ n i j y, y ∈ target n i → y ∈ target n j →
      (cell n i ∩ cell n j).Nonempty)
    (protectedCells : ∀ x ∈ interior B, ∃ n i,
      x ∈ cell n i ∧ cell n i ⊆ interior B)
    (exterior : ∀ n y, y ∈ frontier B → ∃ j,
      y ∈ cell n j ∧ cell n j ∩ B ⊆ frontier B) :
    Disjoint (F '' interior B) (F '' frontier B) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,hxy⟩ ⟨z,hz,hzy⟩
  obtain ⟨n,i,hxi,hi⟩ := protectedCells x hx
  obtain ⟨j,hzj,hj⟩ := exterior n z hz
  have hyt : y ∈ target n i := hxy ▸ maps n i hxi
  have hyu : y ∈ target n j := hzy ▸ maps n j hzj
  obtain ⟨w,hwi,hwj⟩ := pairs n i j y hyt hyu
  have hwin : w ∈ interior B := hi hwi
  have hwbd : w ∈ frontier B := hj ⟨hwj,interior_subset hwin⟩
  exact hwbd.2 hwin

/-- A single ancestor anchor at every depth controls every later map on the
whole ambient space. The depth is selected before the ambient point. -/
theorem uniform_cauchy_of_anchors
    {X Y : Type*} [MetricSpace Y] (f : ℕ → X → Y)
    (radius : ℕ → ℝ) (small : Tendsto radius atTop (nhds 0))
    (anchors : ∀ j x, ∃ a : Y, ∀ n ≥ j, dist (f n x) a ≤ radius j) :
    UniformCauchySeqOn f atTop univ := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have late : ∀ᶠ j : ℕ in atTop, radius j < ε/3 :=
    small.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/3))
  obtain ⟨j,hj⟩ := late.exists
  refine ⟨j,?_⟩
  intro m hm n hn x _
  obtain ⟨a,ha⟩ := anchors j x
  have hm' := ha m hm
  have hn' : dist a (f n x) ≤ radius j := by rw [dist_comm]; exact ha n hn
  linarith [dist_triangle (f m x) a (f n x)]

/-- Starting from the identity in the normalized ambient tiling makes the
same zero-level anchors a genuine bound on displacement at infinity. -/
theorem displacement_of_zero_anchors
    {X : Type*} [MetricSpace X] (f : ℕ → X → X)
    (initial : ∀ x, f 0 x = x) (radius : ℝ)
    (anchors : ∀ x, ∃ a : X, ∀ n, dist (f n x) a ≤ radius) :
    ∀ n x, dist (f n x) x ≤ radius + radius := by
  intro n x
  obtain ⟨a,ha⟩ := anchors x
  have hzero : dist a x ≤ radius := by
    rw [dist_comm, ← initial x]
    exact ha 0
  exact (dist_triangle (f n x) a x).trans (add_le_add (ha n) hzero)

end RauzyN4.BingMeshContactLimit
