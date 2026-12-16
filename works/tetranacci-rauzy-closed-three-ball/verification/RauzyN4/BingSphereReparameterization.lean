import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactification.OnePoint.Sphere
import RauzyN4.BingFreshSpherePoints

/-!
  Finite labelled-point reparameterization of the standard two-sphere.

  Choose a pole away from both configurations and identify `S²` with the
  one-point compactification of the pole's orthogonal plane. Planar PL point
  moves interpolate the two configurations.
-/

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped OnePoint

namespace RauzyN4.BingSphereReparameterization

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

private theorem exists_finite_homeomorph_map
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hrank : 1 < Module.rank ℝ V) :
    ∀ {k : ℕ} (a b : Fin k → V),
      Function.Injective a → Function.Injective b →
        ∃ g : V ≃ₜ V, ∀ i, g (a i) = b i := by
  classical
  intro k
  induction k with
  | zero =>
      intro a b ha hb
      refine ⟨Homeomorph.refl V, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ k ih =>
      intro a b ha hb
      let a₀ : Fin k → V := fun i => a i.castSucc
      let b₀ : Fin k → V := fun i => b i.castSucc
      have ha₀ : Function.Injective a₀ := by
        intro i j hij
        exact Fin.castSucc_injective k (ha (by simpa [a₀] using hij))
      have hb₀ : Function.Injective b₀ := by
        intro i j hij
        exact Fin.castSucc_injective k (hb (by simpa [b₀] using hij))
      obtain ⟨g, hg⟩ := ih a₀ b₀ ha₀ hb₀
      let F : Finset V := Finset.univ.image b₀
      have hu : g (a (Fin.last k)) ∉ (F : Set V) := by
        intro huF
        have huF' : g (a (Fin.last k)) ∈ Finset.univ.image b₀ := by
          simpa [F] using huF
        rcases Finset.mem_image.mp huF' with ⟨j, -, hj⟩
        have harg : a (Fin.last k) = a₀ j := by
          apply g.injective
          calc
            g (a (Fin.last k)) = b₀ j := hj.symm
            _ = g (a₀ j) := (hg j).symm
        exact Fin.castSucc_ne_last j
          ((ha (by simpa [a₀] using harg)).symm)
      have hv : b (Fin.last k) ∉ (F : Set V) := by
        intro hvF
        have hvF' : b (Fin.last k) ∈ Finset.univ.image b₀ := by
          simpa [F] using hvF
        rcases Finset.mem_image.mp hvF' with ⟨j, -, hj⟩
        exact Fin.castSucc_ne_last j (hb (by simpa [b₀] using hj))
      have hU : IsOpen ((F : Set V)ᶜ) := F.finite_toSet.isClosed.isOpen_compl
      have hconn : IsPreconnected ((F : Set V)ᶜ) :=
        (F.finite_toSet.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected
      obtain ⟨ψ, _, hψfix, hψu⟩ :=
        exists_isPLHomeomorphOn_map_point_eqOn_compl hU hconn hu hv
      refine ⟨g.trans ψ, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change ψ (g (a (Fin.last k))) = b (Fin.last k)
        exact hψu
      · change ψ (g (a₀ j)) = b₀ j
        rw [hg j]
        have hmem : b₀ j ∈ (F : Set V) := by
          exact Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        have hmem' : b₀ j ∈ (((F : Set V)ᶜ)ᶜ) := by
          simpa only [compl_compl] using hmem
        simpa using hψfix hmem'

/-- Any two injectively labelled finite point configurations on `S²` are related
by a homeomorphism. -/
theorem exists_sphere_finite_reparameterization
    {k : ℕ} (x y : Fin k → S2)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ h : S2 ≃ₜ S2, ∀ i, h (x i) = y i := by
  classical
  cases k with
  | zero =>
      refine ⟨Homeomorph.refl S2, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ k =>
      let F : Finset S2 := Finset.univ.image x ∪ Finset.univ.image y
      obtain ⟨P, -, hPF⟩ :=
        BingFreshSpherePoints.exists_fresh_parameter (x 0)
          (show (Set.univ : Set S2) ∈ 𝓝 (x 0) by simp) F
      have hPx : ∀ i, x i ≠ P := by
        intro i hi
        apply hPF
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      have hPy : ∀ i, y i ≠ P := by
        intro i hi
        apply hPF
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      let V : Submodule ℝ E3 := (ℝ ∙ (P : E3))ᗮ
      let J : OnePoint V ≃ₜ S2 :=
        onePointHyperplaneHomeoUnitSphere (v := (P : E3))
          (norm_eq_of_mem_sphere P)
      have hJinf : J ∞ = P := by
        simp [J, onePointHyperplaneHomeoUnitSphere]
      have hP0 : (P : E3) ≠ 0 := ne_zero_of_mem_unit_sphere P
      let _ : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
      have hVdim : Module.finrank ℝ V = 2 :=
        Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hP0
      have hVrank : 1 < Module.rank ℝ V := by
        rw [← Module.finrank_eq_rank, hVdim]
        norm_num
      have hxInf (i : Fin (Nat.succ k)) : J.symm (x i) ≠ ∞ := by
        intro hi
        apply hPx i
        calc
          x i = J (J.symm (x i)) := (J.apply_symm_apply _).symm
          _ = J ∞ := congrArg J hi
          _ = P := hJinf
      have hyInf (i : Fin (Nat.succ k)) : J.symm (y i) ≠ ∞ := by
        intro hi
        apply hPy i
        calc
          y i = J (J.symm (y i)) := (J.apply_symm_apply _).symm
          _ = J ∞ := congrArg J hi
          _ = P := hJinf
      choose a ha using fun i => OnePoint.ne_infty_iff_exists.mp (hxInf i)
      choose b hb using fun i => OnePoint.ne_infty_iff_exists.mp (hyInf i)
      have ha_inj : Function.Injective a := by
        intro i j hij
        apply hx
        apply J.symm.injective
        calc
          J.symm (x i) = (a i : OnePoint V) := (ha i).symm
          _ = (a j : OnePoint V) := congrArg (fun z : V => (z : OnePoint V)) hij
          _ = J.symm (x j) := ha j
      have hb_inj : Function.Injective b := by
        intro i j hij
        apply hy
        apply J.symm.injective
        calc
          J.symm (y i) = (b i : OnePoint V) := (hb i).symm
          _ = (b j : OnePoint V) := congrArg (fun z : V => (z : OnePoint V)) hij
          _ = J.symm (y j) := hb j
      obtain ⟨g, hg⟩ := exists_finite_homeomorph_map hVrank a b ha_inj hb_inj
      let H : S2 ≃ₜ S2 :=
        (J.symm.trans (Homeomorph.onePointCongr g)).trans J
      refine ⟨H, ?_⟩
      intro i
      change J (OnePoint.map g (J.symm (x i))) = y i
      rw [← ha i, OnePoint.map_some, hg i, hb i, J.apply_symm_apply]

end RauzyN4.BingSphereReparameterization

