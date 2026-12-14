# 最终定理完整类型

该声明无外部数学参数或额外前提。常量 `K`、`digits`、`expansion` 是复验包中具体构造的四个实际支持、实际子瓦片数字和实际二维膨胀；`Hull (rule K)` 是全部实际合法铺砌。

以下类型逐字提取自通过空目录重建的 `Formal/AFullFinal.lean`。其中 `P = ℂ` 是真实二维坐标，`Label = Fin 2 × Fin 2`。实际作用与 Borel 结构的展开核对位于 `AEndpointAudit.lean`。

```lean
theorem Aperiodic76.Concrete.aperiodic_pisot76_counterexample :
    (Fintype.card Label = 4 ∧ ∀ (i j : Label) (t : P),
      (∀ p : P, p ∈ K i ↔ p + t ∈ K j) → i = j) ∧
    (∀ i : Label, IsCompact (K i) ∧ closure (interior (K i)) = K i ∧
      (interior (K i)).Nonempty) ∧
    (∀ (i : Label) (p : P), p ∈ K i ↔
      ∃ e ∈ digits i, expansion p - e.2 ∈ K e.1) ∧
    (∀ (i : Label) (d : Tile), d ∈ digits i →
      ∀ (e : Tile), e ∈ digits i → ∀ p : P,
      p - d.2 ∈ interior (K d.1) →
      p - e.2 ∈ interior (K e.1) → d = e) ∧
    Primitive (rule K) ∧ FLC (rule K) ∧ Nonempty (Hull (rule K)) ∧
    (∀ p : P, realCoordinates (expansion p) =
      expansionMatrix *ᵥ realCoordinates p) ∧
    (expansionMatrix = Matrix.reindex jordanIndex jordanIndex
      (Matrix.blockDiagonal jordanBlocks)) ∧
    (∀ z : ℂ, (expansionMatrix.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      1 < ‖z‖) ∧
    (∀ (z : ℂ) (r : ℕ), 0 < blockMultiplicity z r →
      IsIntegral ℤ z ∧ ∀ w : ℂ, IsConjRoot ℚ z w → 1 ≤ ‖w‖ →
        blockMultiplicity w r = blockMultiplicity z r) ∧
    Irreducible ((incidence (rule K)).charpoly.map (Int.castRingHom ℚ)) ∧
    (∀ (T : Hull (rule K)) (v : ℝ × ℝ), Hull.actReal v T = T → v = 0) ∧
    (∃ μ : Measure (Hull (rule K)), IsProbabilityMeasure μ ∧
      ∀ v : ℝ × ℝ, MeasurePreserving (Hull.actReal v) μ μ) ∧
    (∀ (μ : Measure (Hull (rule K))) (_ : IsProbabilityMeasure μ)
      (hμ : ∀ v : ℝ × ℝ, MeasurePreserving (Hull.actReal v) μ μ),
      ¬ Dense (Submodule.span ℂ
        {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
          Continuous χ ∧ ∀ v : ℝ × ℝ,
            Lp.compMeasurePreserving (Hull.actReal v) (hμ v) g =
              (χ v : ℂ) • g} : Set (Lp ℂ 2 μ)))
```

内核公理回执：

```text
Aperiodic76.Concrete.aperiodic_pisot76_counterexample
depends on axioms: [propext, Classical.choice, Quot.sound]
```
