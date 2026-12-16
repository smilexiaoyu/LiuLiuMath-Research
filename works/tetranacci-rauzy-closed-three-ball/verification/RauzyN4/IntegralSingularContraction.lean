import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Homotopy.Contractible

/-! Integral singular homology transported through actual continuous
homotopies. No finite nerve or combinatorial surrogate is substituted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ContinuousMap
namespace RauzyN4.IntegralSingular
set_option maxHeartbeats 3000000

abbrev coefficients : ModuleCat ℤ := ModuleCat.of ℤ ℤ

def chains : TopCat ⥤ ChainComplex (ModuleCat ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj coefficients

def homology (n : ℕ) : TopCat ⥤ ModuleCat ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj coefficients

theorem homotopy_map_eq {X Y : TopCat} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (homology n).map f = (homology n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor coefficients n

/-- The two maps and both inverse identities come from the supplied
continuous homotopy equivalence, by singular homotopy invariance. -/
def homotopyEquivIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (homology n).obj (TopCat.of X) ≅ (homology n).obj (TopCat.of Y) where
  hom := (homology n).map (TopCat.ofHom e.toFun)
  inv := (homology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    have H : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
        (𝟙 (TopCat.of X)) := Classical.choice e.left_inv
    exact (homotopy_map_eq H n).trans ((homology n).map_id _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    have H : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
        (𝟙 (TopCat.of Y)) := Classical.choice e.right_inv
    exact (homotopy_map_eq H n).trans ((homology n).map_id _)

def contractiblePointIso (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    (homology n).obj (TopCat.of X) ≅ (homology n).obj (TopCat.of Unit) :=
  homotopyEquivIso (Classical.choice (ContractibleSpace.hequiv_unit X)) n

theorem contractible_positive_isZero (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((homology n).obj (TopCat.of X)) := by
  have hp : IsZero ((homology n).obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) n coefficients (TopCat.of Unit) hn
  exact hp.of_iso (contractiblePointIso X n)

/-- Zeroth homology is the actual integer module, not merely a rank count. -/
def contractibleZeroIso (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    (homology 0).obj (TopCat.of X) ≅ ModuleCat.of ℤ ℤ :=
  contractiblePointIso X 0 ≪≫
    singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat ℤ) coefficients (TopCat.of Unit) ≪≫
    coproductUniqueIso (fun _ : Unit => coefficients)

end RauzyN4.IntegralSingular
