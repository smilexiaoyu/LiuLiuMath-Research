import LiuLiuMath.CRC.MinimalCRC
import LiuLiuMath.CRC.OrbitMetric

/-! # The proper model reduction requires no data about the recoded factor -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set

theorem metric_phase {Y : Type} [MetricSpace Y] [CompactSpace Y] (v : Flow ℝ Y)
    (minimal : ∀ x, DenseRange (fun t => v t x)) :
    ∃ (G : Type) (_ : MetricSpace G) (_ : CompactSpace G) (D : Phase G) (b : Flow ℝ G)
      (g : Y → G), IsMaximalEquicontinuous v b g ∧ D.move = b.toFun := by
  suffices aux : ∀ {Z : Type} [U : UniformSpace Z] [CompactSpace Z] [T2Space Z]
      {b : Flow ℝ Z} {g : Y → Z}, IsMaximalEquicontinuous v b g →
      ∃ (G : Type) (_ : MetricSpace G) (_ : CompactSpace G) (D : Phase G) (b : Flow ℝ G)
        (g : Y → G), IsMaximalEquicontinuous v b g ∧ D.move = b.toFun by
    let Z := UnitMEF.Factor v
    let : UniformSpace Z := UnitMEF.factorUniformSpace v
    let : T2Space Z := UnitMEF.factor_t2 v
    apply aux (Z := Z) (b := UnitMEF.factorFlow v) (g := UnitMEF.project v)
    exact ⟨UnitMEF.project_semiconjugacy v,UnitMEF.factor_equicontinuous v,
      fun _ _ _ _ _ _ hf he => UnitMEF.factor_universal hf he⟩
  intro Z U C H b g hg
  have sc := factor_countable hg.1.cont hg.1.surj
  obtain ⟨d,hd⟩ := compatible_metric (Z := Z)
  subst U
  have minZ (z : Z) : DenseRange (fun t => b t z) := by
    obtain ⟨x,rfl⟩ := hg.1.surj z
    have h := hg.1.surj.denseRange.comp (minimal x) hg.1.cont
    rw [show (fun t => b t (g x)) = g ∘ (fun t => v t x) from
      funext (fun t => (hg.1.semiconj t x).symm)]
    exact h
  have build : ∀ {U : UniformSpace Z} [C : @CompactSpace Z U.toTopologicalSpace]
      {b : @Flow ℝ Z _ U.toTopologicalSpace _} {g : Y → Z},
      @IsMaximalEquicontinuous Y Z _ U v b g →
      (∀ z, @DenseRange Z U.toTopologicalSpace ℝ (fun t => b t z)) →
      (f : MetricSpace Z) → f.toUniformSpace = U →
      (∀ t x y, @dist Z f.toDist (b t x) (b t y) = @dist Z f.toDist x y) →
      ∃ (G : Type) (_ : MetricSpace G) (_ : CompactSpace G) (D : Phase G) (a : Flow ℝ G)
        (p : Y → G), IsMaximalEquicontinuous v a p ∧ D.move = a.toFun := by
    intro U C b g F m f h i
    subst U
    exact ⟨Z,f,C,⟨b.toFun,b.map_add,fun t => Isometry.of_dist_eq (i t),m⟩,b,g,F,rfl⟩
  obtain ⟨e,he,hi⟩ := orbit_metric b hg.2.1
  exact build hg minZ e he hi

namespace RealSubstitution
open Suspension MeasureTheory
variable {A B Y : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nonempty B]
  [MetricSpace Y] [CompactSpace Y]
  {S : RealSubstitution A} {R : RealSubstitution B} {T : R.Charts Y}
  {u : Flow ℝ S.hull} {v : Flow ℝ Y} {c : ℕ}

/-- Sufficient geometric data. No arithmetic, degree or rank transfer is assumed. -/
theorem proper_model_crc (hρ : 1 < S.ρ) (prim : Primitive S.σ)
    (pis : S.Conjugates) [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (hc : 0 < c) (rank : HasMaximalRank u c)
    (n : ℕ) (hn : 0 < n) (expansion : R.ρ = S.ρ ^ n)
    (primitive : Primitive R.σ) (proper : ProperEnds R.σ)
    (recoding : S.hull ≃ₜ R.hull) (model : R.hull ≃ₜ Y)
    (conj : ∀ t x, model (recoding (u t x)) = v t (model (recoding x)))
    (metric : T.PatchMetric) (act : T.move = v.toFun)
    (recognize : ∀ m, ∃ p : Y ≃ₜ Y, T.inflate m = p ∧
      ∀ t x, p (v t x) = v (R.ρ^m*t) (p x))
    (lang : T.LegalPairs)
    (minimal : ∀ x, DenseRange (fun t => v t x)) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  obtain ⟨G,_,_,D,b,g,hmax,rot⟩ := metric_phase v minimal
  exact minimal_crc hρ prim pis dim hc rank n hn expansion primitive proper recoding model
    conj hmax metric act rot recognize lang minimal

end RealSubstitution
end LiuLiuMath.CRC
