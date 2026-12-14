import LiuLiuMath.CRC.IntervalRank
import LiuLiuMath.CRC.Phase

/-! # Tiling charts and a separated fibre
A chart records actual tile occurrences. Start coordinates are arbitrary real
numbers. The lattice restriction is derived from the common-vertex test.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Set Filter Topology
variable {A Y : Type*} [TopologicalSpace Y] (S : RealSubstitution A)

/-- A physical patch with the word starting at u. -/
def Reads (occ : Y → ℝ → A → Prop) (x : Y) (u : ℝ) (w : List A) : Prop :=
  ∀ (l r : List A) a, w = l ++ a :: r → occ x (u + total S.ℓ l) a

/-- Local descriptions of a compact tiling flow and its substitution action. -/
structure Charts (Y : Type*) [TopologicalSpace Y] where
  occ : Y → ℝ → A → Prop
  center : ∀ x, ∃ u a, occ x u a ∧ u ≤ 0 ∧ 0 < u + S.ℓ a
  realizes : ∀ a, ∃ x, occ x 0 a
  next : ∀ {x u a}, occ x u a → ∃ b, occ x (u + S.ℓ a) b
  unique : ∀ {x u v a b t}, occ x u a → occ x v b →
    t ∈ Ico u (u + S.ℓ a) → t ∈ Ico v (v + S.ℓ b) → u = v ∧ a = b
  lattice : ∀ {x u v a b}, occ x u a → occ x v b → u - v ∈ S.lattice
  localMatch : ∀ {x u a}, occ x u a → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝 x, ∃ v, occ y v a ∧ |v-u| < ε
  move : ℝ → Y → Y
  moved : ∀ {x u a}, occ x u a → ∀ t, occ (move t x) (u-t) a
  inflate : ℕ → Y → Y
  expand : ∀ {x u a}, occ x u a → ∀ n, S.Reads occ (inflate n x)
    (S.ρ^n * u) (blockWord S.σ n a)

variable {S}
namespace Charts
variable (T : S.Charts Y)

lemma descendant_word (p : S.lattice × A) (n : ℕ) :
    (S.geometry.descendants p n).2 = blockWord S.σ n p.2 := by
  have h (i : A) (m : ℕ) :
      (blockWord S.σ m i).flatMap S.σ = blockWord S.σ (m+1) i := by
    induction m generalizing i with
    | zero => simp [blockWord]
    | succ m ih => simp only [blockWord,List.flatMap_assoc,ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Geometry.descendants]
    exact (congrArg (List.flatMap S.σ) ih).trans (h _ _)

lemma descendant_pos (p : S.lattice × A) (n : ℕ) :
    (S.geometry.descendants p n).1.val = S.ρ^n * p.1.val := by
  induction n with
  | zero => simp [Geometry.descendants]
  | succ n ih =>
    change S.ρ * (S.geometry.descendants p n).1.val = _
    rw [ih,pow_succ',mul_assoc]

lemma inheritTile {x : Y} {p k : S.lattice × A} {n : ℕ} {t : ℝ}
    (ho : T.occ x p.1.val p.2) (h : S.geometry.Crossing p n t k) :
    T.occ (T.inflate n x) k.1.val k.2 := by
  obtain ⟨l,r,he,hx,_⟩ := h
  rw [descendant_word] at he
  have e : k.1.val = S.ρ^n * p.1.val + total S.ℓ l := by
    rw [← hx,← descendant_pos,← S.lift_total]
    rfl
  rw [e]
  exact T.expand ho n l r _ he

/-- The part of strong regional proximality used for lattice alignment.
Each of the two specified tiles can be copied at its exact location into
new tilings that share a vertex somewhere. -/
def JointVertex (x y : Y) : Prop :=
  ∀ u a v b, T.occ x u a → T.occ y v b → ∃ x' y' w i j,
    T.occ x' u a ∧ T.occ y' v b ∧ T.occ x' w i ∧ T.occ y' w j

lemma aligned {x y : Y} (h : T.JointVertex x y) {u a v b}
    (hx : T.occ x u a) (hy : T.occ y v b) : u - v ∈ S.lattice := by
  obtain ⟨_,_,_,_,_,hu,hv,hi,hj⟩ := h _ _ _ _ hx hy
  simpa only [sub_sub_sub_cancel_right] using S.lattice.sub_mem (T.lattice hu hi) (T.lattice hv hj)

theorem lower {c : ℕ} (hc : 0 < c) (x : Fin c → Y)
    (align : ∀ i j, T.JointVertex (x i) (x j))
    (disjoint : ∀ i j n u a, T.occ (T.inflate n (x i)) u a →
      T.occ (T.inflate n (x j)) u a → i = j) : c ∈ S.geometry.widths := by
  choose u a hu hl hr using fun i => T.center (x i)
  let w := u ⟨0,hc⟩
  let K : Fin c → S.lattice × A := fun i =>
    (⟨u i - w, T.aligned (align i ⟨0,hc⟩) (hu i) (hu _)⟩,a i)
  have hmin : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, t < u i + S.ℓ (a i) :=
    eventually_all.mpr fun i => gt_mem_nhds (hr i)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hmin
  refine ⟨K,-w,δ-w,by linarith,?_⟩
  rintro t ⟨ht,ht'⟩
  constructor
  · intro i
    change u i - w ≤ t ∧ t < (u i - w) + S.ℓ (a i)
    have lt := h (show t+w ∈ Metric.ball (0:ℝ) δ by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      constructor <;> linarith) i
    exact ⟨by linarith [hl i],by linarith⟩
  · intro i j n k hi hj
    have common (l : Fin c) (hk : S.geometry.Crossing (K l) n t k) :
        T.occ (T.inflate n (x l)) (k.1.val + S.ρ^n * w) k.2 := by
      obtain ⟨p,r,he,hx,_⟩ := hk
      rw [descendant_word] at he
      have e : k.1.val + S.ρ^n * w = S.ρ^n * u l + total S.ℓ p := by
        rw [← hx,← S.lift_total]
        change (S.geometry.descendants (K l) n).1.val + S.lattice.subtype (total S.liftLength p)
          + _ = _
        rw [descendant_pos]
        change S.ρ^n * (u l-w) + _ + _ = _
        ring
      rw [e]
      exact T.expand (hu l) n p r _ he
    exact disjoint i j n _ _ (common i hi) (common j hj)

end Charts
end LiuLiuMath.CRC.RealSubstitution
