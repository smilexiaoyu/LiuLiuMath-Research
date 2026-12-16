import RauzyN4.BingActualDyadicCarriers
import RauzyN4.BingSphereSideCalibration

/-! Labelled PL spheres with permanent source parameters on growing prefixes.
Each chosen ambient parametrization also controls its own inverse near the
actual marked boundary points. The available neighbourhood radius is chosen
after the finite prefix and the parametrization. -/
noncomputable section
open Set Metric Topology Filter DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingCalibratedDenseCarriers
open BingSphereLabelBarrier (E S2)
open BingActualFixedWordThreeColor BingOriginalDenseMarks R148ActualEuclideanBoundarySphere
open BingRootDiskQuadtree (Letter node)
open BingParameterRootDisks (rootDisk)
open BingNestedLabelCarriers BingSphereSideCalibration
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
local notation "A" => sphere (0 : E) 1
local notation "B" => fixedWordBoundary

private theorem fit_stage {T : Set E} (H : E ≃ₜ E) (him : H '' A = T) (ho : T ⊆ Bᶜ)
    {m : ℕ} (q : Fin m → S2) (v : Fin m → T) (hq : Function.Injective q)
    (hv : Function.Injective v) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E ≃ₜ E, G '' A = T ∧ (∀ i, G (q i) = (v i : E)) ∧
      ∀ i, dist (G.symm (boundaryEmbedding (q i))) (q i : E) < ε := by
  obtain ⟨J,hJ,hvJ,_⟩ := BingParametrizedDenseApproximants.exists_reparametrized_ambient_sphere
    H q (fun i => (v i : E)) hq (Subtype.val_injective.comp hv)
    (fun i => him.symm ▸ (v i).property)
  have im : J '' A = T := hJ.trans him
  let p (i : Fin m) := J.symm (boundaryEmbedding (q i))
  have outside (i : Fin m) : p i ∉ A := by
    intro hi
    have ht : J (p i) ∈ T := im ▸ mem_image_of_mem J hi
    rw [show J (p i) = boundaryEmbedding (q i) from J.apply_symm_apply _] at ht
    exact ho ht (fixedWordBoundary_eq_embedding_range.symm ▸ mem_range_self _)
  obtain ⟨g,hg,hp⟩ := exists_fixed_sphere_finite_recenter p (fun i => (q i : E))
    (J.symm.injective.comp (boundaryEmbedding_injective.comp hq)) outside (fun i => (q i).property) hε
  have fix {x : E} (hx : x ∈ A) : g.symm x = x := by
    apply g.injective
    rw [g.apply_symm_apply,show g x = x from hg hx]
  have gA : g.symm '' A = A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [fix hy]
    · intro hx
      exact ⟨x,hx,fix hx⟩
  refine ⟨g.symm.trans J,?_,?_,hp⟩
  · change (J ∘ g.symm) '' A = T
    exact (Set.image_image J g.symm A).symm.trans ((congrArg (Set.image J) gA).trans im)
  · intro i
    change J (g.symm (q i : E)) = (v i : E)
    rw [fix (q i).property]
    exact hvJ i

/-- The prefix bound and desired error may be prescribed before any stage.
One address per original mark works at all later stages, where the same
fixed source parameter lies on that address and both current maps fit
three-dimensional closed balls around every active marked pair. -/
theorem exists_calibrated_dense_carriers (a : E) (ha : a ∈ Bᶜ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (K : ℕ → ℕ) :
    ∃ (T : ℕ → Set E) (G : ℕ → E ≃ₜ E) (L : ∀ n, C(T n,S2))
      (C : ∀ n r w, Carrier (L n) (node r w))
      (r : ℕ → Fin 12) (w : ℕ → ℕ → List Letter),
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, G n '' A = T n ∧ IsPLSphere 2 (T n) ∧ T n ⊆ connectedComponentIn Bᶜ a) ∧
      (∀ n r w, L n '' (C n r w).points = node r w) ∧
      (∀ n r u w, (C n r (u::w)).points ⊆ (C n r w).points) ∧
      (∀ n (x : T n), dist (x : E) (boundaryEmbedding (L n x)) < b n ∧
        ∀ i < n, dist ((G i).symm x) ((G i).symm (boundaryEmbedding (L n x))) < b n) ∧
      (∀ i, sphereParameter i ∈ rootDisk (r i) ∧ w i 0 = [] ∧
        (∀ j, (w i j).length = j) ∧ ∀ j, ∃ u, w i (j+1) = u :: w i j) ∧
      ∀ n, ∃ ρ > 0, ∀ i < max (n+1) (K n),
        (∃ x : T n, (x : E) = G n (sphereParameter i) ∧ L n x = sphereParameter i ∧
          ∀ j, x ∈ (C n (r i) (w i j)).points) ∧
        dist (G n (sphereParameter i)) (mark i : E) < b n ∧
        dist ((G n).symm (mark i : E)) (sphereParameter i : E) < b n ∧
        G n '' closedBall (sphereParameter i : E) ρ ⊆ ball (mark i : E) (b n) ∧
        (G n).symm '' closedBall (mark i : E) ρ ⊆ ball (sphereParameter i : E) (b n) := by
  let d := BingCoherentMarkedStages.budget 1
  have hd : ∀ n, 0 < d n := BingCoherentMarkedStages.budget_pos (by norm_num)
  have hz : Tendsto d atTop (𝓝 0) := (BingCoherentMarkedStages.budget_summable 1).tendsto_atTop_zero
  obtain ⟨T,H,L,C,dis,himg,side,whole,cover,sub,path,_⟩ :=
    BingActualDyadicCarriers.exists_fixed_word_dyadic_carriers a ha d hd
  choose r hr using fun i => BingParameterRootDisks.rootDisk_cover (sphereParameter i)
  choose w hw₀ hlen hstep hit using fun i => path (sphereParameter i) (r i) (hr i)
  choose X cell label close _ using hit
  let size (m : ℕ) := max (m+1) ((Finset.range (m+1)).sup K)
  have inject (m : ℕ) : Function.Injective (fun i : Fin (size m) => X i.val m) := by
    intro i j he
    apply Fin.val_injective
    apply sphereParameter_injective
    exact (label i.val m).symm.trans ((congrArg (L m) he).trans (label j.val m))
  choose J hJ exactJ nearJ using fun m => fit_stage (H m) (himg m)
    ((side m).2.trans (connectedComponentIn_subset _ _))
    (fun i : Fin (size m) => sphereParameter i.val) (fun i => X i.val m)
    (sphereParameter_injective.comp Fin.val_injective) (inject m) (hd m)
  obtain ⟨k,hk,hbnd,prior⟩ := BingLabelledInverseHistory.extract_inverse_history T J L d b hz hb whole
  refine ⟨T ∘ k,J ∘ k,fun n => L (k n),fun n => C (k n),r,w,
    fun _ _ h => dis (hk.injective.ne h),fun n => ⟨hJ (k n),side (k n)⟩,
    fun n => cover (k n),fun n => sub (k n),
    fun n x => ⟨(whole (k n) x).trans (hbnd n),prior n x⟩,
    fun i => ⟨hr i,hw₀ i,hlen i,hstep i⟩,?_⟩
  intro n
  have width : max (n+1) (K n) ≤ size (k n) := by
    apply max_le
    · exact (Nat.succ_le_succ (hk.id_le n)).trans (le_max_left _ _)
    · exact (Finset.le_sup (f := K) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.id_le n)))).trans
        (le_max_right _ _)
  let P (i : Fin (max (n+1) (K n))) := (sphereParameter i.val : E)
  let Q (i : Fin (max (n+1) (K n))) := (mark i.val : E)
  have exactAt (i : Fin (max (n+1) (K n))) : J (k n) (P i) = (X i.val (k n) : E) :=
    exactJ (k n) ⟨i.val,i.isLt.trans_le width⟩
  have forward (i : Fin (max (n+1) (K n))) : dist (J (k n) (P i)) (Q i) < b n := by
    rw [exactAt i]
    exact (close i.val (k n)).trans (hbnd n)
  have inverse (i : Fin (max (n+1) (K n))) : dist ((J (k n)).symm (Q i)) (P i) < b n :=
    (nearJ (k n) ⟨i.val,i.isLt.trans_le width⟩).trans (hbnd n)
  obtain ⟨s,hs,fs⟩ := uniform_closedBall_images (J (k n) : C(E,E)) P Q forward
  obtain ⟨t,ht,ft⟩ := uniform_closedBall_images ((J (k n)).symm : C(E,E)) Q P inverse
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro i hi
  let j : Fin (max (n+1) (K n)) := ⟨i,hi⟩
  exact ⟨⟨X i (k n),(exactAt j).symm,label i (k n),cell i (k n)⟩,forward j,inverse j,
    (image_mono (closedBall_subset_closedBall (min_le_left s t))).trans (fs j),
    (image_mono (closedBall_subset_closedBall (min_le_right s t))).trans (ft j)⟩

/-- The same fixed marks are evaluated by each map and by its own inverse.
Both tails have the displayed common summable increment bound. -/
theorem exists_summable_fixed_mark_motion (a : E) (ha : a ∈ Bᶜ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ G : ℕ → E ≃ₜ E,
      Pairwise (fun i j => Disjoint (G i '' A) (G j '' A)) ∧
      (∀ n, IsPLSphere 2 (G n '' A) ∧ G n '' A ⊆ connectedComponentIn Bᶜ a) ∧
      Summable (fun n => b n + b (n+1)) ∧
      (∀ n i, i ≤ n →
        dist (G n (sphereParameter i)) (mark i : E) < b n ∧
        dist ((G n).symm (mark i : E)) (sphereParameter i : E) < b n ∧
        dist (G n (sphereParameter i)) (G (n+1) (sphereParameter i)) < b n + b (n+1) ∧
        dist ((G n).symm (mark i : E)) ((G (n+1)).symm (mark i : E)) < b n + b (n+1)) ∧
      ∀ i (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
        dist (G n (sphereParameter i)) (mark i : E) < ε ∧
        dist ((G n).symm (mark i : E)) (sphereParameter i : E) < ε := by
  obtain ⟨T,G,_,_,_,_,dis,side,_,_,_,_,stage⟩ := exists_calibrated_dense_carriers a ha b hb (fun _ => 0)
  have close (n i : ℕ) (hi : i ≤ n) : dist (G n (sphereParameter i)) (mark i : E) < b n ∧
      dist ((G n).symm (mark i : E)) (sphereParameter i : E) < b n := by
    obtain ⟨_,_,fit⟩ := stage n
    obtain ⟨_,h,h',_,_⟩ := fit i ((Nat.lt_succ_of_le hi).trans_le (le_max_left _ _))
    exact ⟨h,h'⟩
  have join {x y z : E} {u v : ℝ} (h : dist x z < u) (h' : dist y z < v) :
      dist x y < u+v := (dist_triangle x z y).trans_lt (add_lt_add h ((dist_comm z y).trans_lt h'))
  refine ⟨G,?_,?_,hs.add (hs.comp_injective Nat.succ_injective),?_,?_⟩
  · intro i j hij
    rw [(side i).1,(side j).1]
    exact dis hij
  · intro n
    rw [(side n).1]
    exact (side n).2
  · intro n i hi
    obtain ⟨h,h'⟩ := close n i hi
    obtain ⟨t,t'⟩ := close (n+1) i (Nat.le_succ_of_le hi)
    exact ⟨h,h',join h t,join h' t'⟩
  · intro i ε hε
    filter_upwards [eventually_ge_atTop i,hs.tendsto_atTop_zero.eventually_lt_const hε] with n hi hn
    exact ⟨((close n i hi).1).trans hn,((close n i hi).2).trans hn⟩
end RauzyN4.BingCalibratedDenseCarriers

